-- FRL-160: Burn-in-Free Minimax-Optimal Reward-Agnostic Exploration in Episodic Tabular MDPs
-- Complete standalone Lean 4.24.0 + Mathlib formalization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators

namespace FrontierRL.RewardAgnostic160

open Finset BigOperators

noncomputable section

-- Section 1: Elementary Real Analysis, Calculus, and Numeric Bounds

lemma le_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hnonneg : ∀ x ∈ Set.Ico a b, 0 ≤ g' x) : g a ≤ g b := by
  have hcont : ContinuousOn (fun x => -g x) (Set.Icc a b) :=
    fun x hx => (hg x hx).continuousAt.neg.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ico a b, HasDerivWithinAt (fun x => -g x) (-g' x) (Set.Ici x) x :=
    fun x hx => (hg x (Set.Ico_subset_Icc_self hx)).neg.hasDerivWithinAt
  have hB : ContinuousOn (fun _ : ℝ => -g a) (Set.Icc a b) := continuousOn_const
  have hB' : ∀ x ∈ Set.Ico a b, HasDerivWithinAt (fun _ : ℝ => -g a) 0 (Set.Ici x) x :=
    fun x _ => hasDerivWithinAt_const x (Set.Ici x) (-g a)
  have hbound : ∀ x ∈ Set.Ico a b, -g' x ≤ 0 := fun x hx => neg_nonpos.mpr (hnonneg x hx)
  have hle := image_le_of_deriv_right_le_deriv_boundary hcont hderiv (le_refl (-g a)) hB hB'
    hbound (Set.right_mem_Icc.mpr hab)
  linarith

lemma exp_one_gt_2718 : (2.718 : ℝ) < Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

lemma exp_one_lt_2719 : Real.exp 1 < (2.719 : ℝ) := by
  have h := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 7) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one] at h
  have hle := (abs_sub_le_iff.mp h).1
  norm_num at hle
  linarith

lemma log_two_gt_two_thirds : (2 / 3 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.exp_bound (x := (2 / 3 : ℝ)) (by norm_num) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one] at h
  have hle := (abs_sub_le_iff.mp h).1
  norm_num at hle
  linarith

lemma log_two_lt_three_fourths : Real.log 2 < (3 / 4 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

lemma log_two_pos : (0 : ℝ) < Real.log 2 := by
  linarith [log_two_gt_two_thirds]

def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

lemma log2_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (le_of_lt log_two_pos)

lemma log2_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : log2 (x * y) = log2 x + log2 y := by
  simp only [log2, Real.log_mul hx hy, add_div]

lemma log2_two_pow (n : ℕ) : log2 ((2 : ℝ) ^ n) = n := by
  simp only [log2, Real.log_pow]
  field_simp [ne_of_gt log_two_pos]

lemma log2_two : log2 2 = 1 := by
  simpa using log2_two_pow 1

lemma sqrt_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
  have h1 : 0 ≤ Real.sqrt u + Real.sqrt v := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq h1]
  apply Real.sqrt_le_sqrt
  nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_nonneg u, Real.sqrt_nonneg v]

lemma sqrt_add3_le {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    Real.sqrt (u + v + w) ≤ Real.sqrt u + Real.sqrt v + Real.sqrt w := by
  calc Real.sqrt (u + v + w)
      ≤ Real.sqrt (u + v) + Real.sqrt w := sqrt_add_le (add_nonneg hu hv) hw
    _ ≤ Real.sqrt u + Real.sqrt v + Real.sqrt w := by linarith [sqrt_add_le hu hv]

lemma cauchy_schwarz_sqrt {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, Real.sqrt (f i * g i) ≤
      Real.sqrt ((∑ i ∈ s, f i) * (∑ i ∈ s, g i)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (f i)) (fun i => Real.sqrt (g i))
  have hL : ∑ i ∈ s, Real.sqrt (f i) * Real.sqrt (g i) = ∑ i ∈ s, Real.sqrt (f i * g i) :=
    Finset.sum_congr rfl fun i hi => (Real.sqrt_mul (hf i hi) (g i)).symm
  have hR1 : ∑ i ∈ s, (Real.sqrt (f i)) ^ 2 = ∑ i ∈ s, f i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hf i hi)
  have hR2 : ∑ i ∈ s, (Real.sqrt (g i)) ^ 2 = ∑ i ∈ s, g i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hg i hi)
  rw [hL, hR1, hR2] at hcs
  have hnonneg : 0 ≤ ∑ i ∈ s, Real.sqrt (f i * g i) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  rw [← Real.sqrt_sq hnonneg]
  exact Real.sqrt_le_sqrt hcs

lemma inv_le_log_div {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (b - a) / b ≤ Real.log b - Real.log a := by
  have hb : 0 < b := lt_trans ha hab
  have h1 := Real.add_one_le_exp (-(b - a) / b)
  have h2 : -(b - a) / b + 1 = a / b := by field_simp; ring
  rw [h2] at h1
  have hlog : Real.log (a / b) ≤ -(b - a) / b := by
    have := Real.log_le_log (div_pos ha hb) h1
    rwa [Real.log_exp] at this
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb), neg_div] at hlog
  linarith

lemma harmonic_sum_le (n : ℕ) :
    ∑ t ∈ Finset.Icc 1 n, (1 : ℝ) / (t : ℝ) ≤ 1 + Real.log (1 + (n : ℝ)) := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
      have hpos : (0 : ℝ) ≤ Real.log (1 + 1) := Real.log_nonneg (by norm_num)
      linarith
    | succ k =>
      have hIcc : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 2 ∉ Finset.Icc 1 (k + 1) := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hstep : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤
          Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
        have h := inv_le_log_div (a := ((k + 1 : ℕ) : ℝ)) (b := ((k + 2 : ℕ) : ℝ))
          (by positivity) (by push_cast; linarith)
        have hsub : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
        rwa [hsub] at h
      have hsum_k : ∀ m : ℕ, 1 ≤ m →
          ∑ t ∈ Finset.Icc 1 m, (1 : ℝ) / (t : ℝ) ≤ 1 + Real.log (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ r ihr =>
          cases r with
          | zero => simp
          | succ q =>
            have hI : Finset.Icc 1 (q + 2) = insert (q + 2) (Finset.Icc 1 (q + 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp)]
            have hst : (1 : ℝ) / ((q + 2 : ℕ) : ℝ) ≤
                Real.log ((q + 2 : ℕ) : ℝ) - Real.log ((q + 1 : ℕ) : ℝ) := by
              have h := inv_le_log_div (a := ((q + 1 : ℕ) : ℝ)) (b := ((q + 2 : ℕ) : ℝ))
                (by positivity) (by push_cast; linarith)
              have hsub : ((q + 2 : ℕ) : ℝ) - ((q + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
              rwa [hsub] at h
            have hprev := ihr (by omega)
            linarith
      have htight := hsum_k (k + 2) (by omega)
      have hlogle : Real.log ((k + 2 : ℕ) : ℝ) ≤ Real.log (1 + ((k + 2 : ℕ) : ℝ)) :=
        Real.log_le_log (by positivity) (by push_cast; linarith)
      have hback : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) + ∑ t ∈ Finset.Icc 1 (k + 1), (1 : ℝ) / (t : ℝ) =
          ∑ t ∈ Finset.Icc 1 (k + 2), (1 : ℝ) / (t : ℝ) := by
        rw [hIcc, Finset.sum_insert hnotmem]
      linarith

lemma shifted_harmonic_sum_le {lam : ℝ} (hlam : 1 ≤ lam) (m : ℕ) :
    ∑ n ∈ Finset.range m, lam / ((n : ℝ) + lam) ≤ 1 + lam * Real.log (1 + (m : ℝ) / lam) := by
  have hlam_pos : 0 < lam := by linarith
  cases m with
  | zero =>
    simp
  | succ k =>
    have hsplit : ∑ n ∈ Finset.range (k + 1), lam / ((n : ℝ) + lam) =
        1 + ∑ n ∈ Finset.Icc 1 k, lam / ((n : ℝ) + lam) := by
      induction k with
      | zero =>
        simp [div_self (ne_of_gt hlam_pos)]
      | succ r ihr =>
        rw [Finset.sum_range_succ, ihr]
        have hI : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp)]
        ring
    rw [hsplit]
    clear hsplit
    have htel : ∑ n ∈ Finset.Icc 1 k, (1 : ℝ) / ((n : ℝ) + lam) ≤
        Real.log ((k : ℝ) + lam) - Real.log lam := by
      induction k with
      | zero => simp
      | succ r ihr =>
        have hI : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp)]
        have hstep : (1 : ℝ) / (((r + 1 : ℕ) : ℝ) + lam) ≤
            Real.log (((r + 1 : ℕ) : ℝ) + lam) - Real.log ((r : ℝ) + lam) := by
          have h := inv_le_log_div (a := (r : ℝ) + lam) (b := ((r + 1 : ℕ) : ℝ) + lam)
            (by positivity) (by push_cast; linarith)
          have hsub : (((r + 1 : ℕ) : ℝ) + lam) - ((r : ℝ) + lam) = 1 := by push_cast; ring
          rwa [hsub] at h
        linarith
    have hmul : ∑ n ∈ Finset.Icc 1 k, lam / ((n : ℝ) + lam) ≤
        lam * (Real.log ((k : ℝ) + lam) - Real.log lam) := by
      have hfactor : ∑ n ∈ Finset.Icc 1 k, lam / ((n : ℝ) + lam) =
          lam * ∑ n ∈ Finset.Icc 1 k, (1 : ℝ) / ((n : ℝ) + lam) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left htel (le_of_lt hlam_pos)
    have hlog_eq : Real.log ((k : ℝ) + lam) - Real.log lam = Real.log (1 + (k : ℝ) / lam) := by
      rw [← Real.log_div (by positivity) (ne_of_gt hlam_pos)]
      congr 1
      field_simp [ne_of_gt hlam_pos]
      ring
    have hlog_mono : Real.log (1 + (k : ℝ) / lam) ≤ Real.log (1 + ((k + 1 : ℕ) : ℝ) / lam) := by
      apply Real.log_le_log (by positivity)
      have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith [div_le_div_of_nonneg_right this (le_of_lt hlam_pos)]
    have h2 : lam * (Real.log ((k : ℝ) + lam) - Real.log lam) ≤
        lam * Real.log (1 + ((k + 1 : ℕ) : ℝ) / lam) := by
      rw [hlog_eq]
      exact mul_le_mul_of_nonneg_left hlog_mono (le_of_lt hlam_pos)
    linarith

lemma one_add_pow_inv_le_exp (H : ℕ) (hH : 1 ≤ H) :
    (1 + (1 : ℝ) / (H : ℝ)) ^ (H - 1) ≤ Real.exp 1 := by
  have h1 : 1 + (1 : ℝ) / (H : ℝ) ≤ Real.exp ((1 : ℝ) / (H : ℝ)) := by
    have := Real.add_one_le_exp ((1 : ℝ) / (H : ℝ))
    linarith
  have h2 : (1 + (1 : ℝ) / (H : ℝ)) ^ (H - 1) ≤ (Real.exp ((1 : ℝ) / (H : ℝ))) ^ (H - 1) :=
    pow_le_pow_left₀ (by positivity) h1 (H - 1)
  rw [← Real.exp_nat_mul] at h2
  refine h2.trans (Real.exp_le_exp.mpr ?_)
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  have hle : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by
    exact Nat.cast_le.mpr (Nat.sub_le H 1)
  calc ((H - 1 : ℕ) : ℝ) * (1 / (H : ℝ))
      = ((H - 1 : ℕ) : ℝ) / (H : ℝ) := by ring
    _ ≤ (H : ℝ) / (H : ℝ) := div_le_div_of_nonneg_right hle (le_of_lt hHpos)
    _ = 1 := div_self (ne_of_gt hHpos)

-- Section 2: Finite Discrete Probability Distributions

structure Dist (α : Type*) [Fintype α] where
  pmf : α → ℝ
  nonneg : ∀ x, 0 ≤ pmf x
  sum_eq_one : ∑ x : α, pmf x = 1

namespace Dist

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

def exp (P : Dist α) (f : α → ℝ) : ℝ :=
  ∑ x : α, P.pmf x * f x

def prob (P : Dist α) (E : α → Prop) : ℝ :=
  letI := Classical.decPred E
  ∑ x : α, if E x then P.pmf x else 0

def var (P : Dist α) (f : α → ℝ) : ℝ :=
  P.exp (fun x => (f x - P.exp f) ^ 2)

lemma prob_eq_exp_indicator (P : Dist α) (E : α → Prop) :
    letI := Classical.decPred E
    P.prob E = P.exp (fun x => if E x then 1 else 0) := by
  classical
  simp only [prob, exp]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

lemma exp_const (P : Dist α) (c : ℝ) : P.exp (fun _ => c) = c := by
  simp only [exp, ← Finset.sum_mul, P.sum_eq_one, one_mul]

lemma exp_add (P : Dist α) (f g : α → ℝ) :
    P.exp (fun x => f x + g x) = P.exp f + P.exp g := by
  simp only [exp, mul_add, Finset.sum_add_distrib]

lemma exp_sub (P : Dist α) (f g : α → ℝ) :
    P.exp (fun x => f x - g x) = P.exp f - P.exp g := by
  simp only [exp, mul_sub, Finset.sum_sub_distrib]

lemma exp_const_mul (P : Dist α) (c : ℝ) (f : α → ℝ) :
    P.exp (fun x => c * f x) = c * P.exp f := by
  simp only [exp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma exp_sum {ι : Type*} (P : Dist α) (s : Finset ι) (f : ι → α → ℝ) :
    P.exp (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, P.exp (f i) := by
  simp only [exp, Finset.mul_sum]
  exact Finset.sum_comm

lemma exp_mono (P : Dist α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    P.exp f ≤ P.exp g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.nonneg x)

lemma exp_mono_support (P : Dist α) {f g : α → ℝ} (h : ∀ x, 0 < P.pmf x → f x ≤ g x) :
    P.exp f ≤ P.exp g := by
  refine Finset.sum_le_sum fun x _ => ?_
  rcases eq_or_lt_of_le (P.nonneg x) with h0 | hpos
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (h x hpos) (le_of_lt hpos)

lemma exp_congr_support (P : Dist α) {f g : α → ℝ} (h : ∀ x, 0 < P.pmf x → f x = g x) :
    P.exp f = P.exp g := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases eq_or_lt_of_le (P.nonneg x) with h0 | hpos
  · simp [← h0]
  · rw [h x hpos]

lemma exp_nonneg (P : Dist α) {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.exp f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (h x)

lemma exp_le_const (P : Dist α) {f : α → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : P.exp f ≤ c := by
  calc P.exp f ≤ P.exp (fun _ => c) := P.exp_mono h
    _ = c := P.exp_const c

lemma prob_nonneg (P : Dist α) (E : α → Prop) : 0 ≤ P.prob E := by
  classical
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · exact P.nonneg x
  · exact le_refl 0

lemma prob_le_one (P : Dist α) (E : α → Prop) : P.prob E ≤ 1 := by
  classical
  calc P.prob E
      ≤ ∑ x : α, P.pmf x := Finset.sum_le_sum fun x _ => by split_ifs; exact le_refl _; exact P.nonneg x
    _ = 1 := P.sum_eq_one

lemma prob_mono (P : Dist α) {E F : α → Prop} (h : ∀ x, E x → F x) :
    P.prob E ≤ P.prob F := by
  classical
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with hE hF
  · exact le_refl _
  · exact absurd (h x hE) hF
  · exact P.nonneg x
  · exact le_refl 0

lemma prob_mono_support (P : Dist α) {E F : α → Prop} (h : ∀ x, 0 < P.pmf x → E x → F x) :
    P.prob E ≤ P.prob F := by
  classical
  refine Finset.sum_le_sum fun x _ => ?_
  rcases eq_or_lt_of_le (P.nonneg x) with h0 | hpos
  · simp [← h0]
  · split_ifs with hE hF
    · exact le_refl _
    · exact absurd (h x hpos hE) hF
    · exact le_of_lt hpos
    · exact le_refl 0

lemma prob_compl (P : Dist α) (E : α → Prop) :
    P.prob (fun x => ¬ E x) = 1 - P.prob E := by
  classical
  have hsum : P.prob (fun x => ¬ E x) + P.prob E = 1 := by
    rw [← P.sum_eq_one]
    simp only [prob, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hE : E x <;> simp [hE]
  linarith

lemma prob_or_le (P : Dist α) (E F : α → Prop) :
    P.prob (fun x => E x ∨ F x) ≤ P.prob E + P.prob F := by
  classical
  simp only [prob, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hE : E x <;> by_cases hF : F x <;> simp [hE, hF, P.nonneg x]

lemma prob_exists_le {ι : Type*} (P : Dist α) (s : Finset ι) (E : ι → α → Prop) :
    P.prob (fun x => ∃ i ∈ s, E i x) ≤ ∑ i ∈ s, P.prob (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [prob]
  | insert a s ha ih =>
    have hsub : ∀ x, (∃ i ∈ insert a s, E i x) → E a x ∨ ∃ i ∈ s, E i x := by
      intro x ⟨i, hi, hEx⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact Or.inl hEx
      · exact Or.inr ⟨i, his, hEx⟩
    calc P.prob (fun x => ∃ i ∈ insert a s, E i x)
        ≤ P.prob (fun x => E a x ∨ ∃ i ∈ s, E i x) := P.prob_mono hsub
      _ ≤ P.prob (E a) + P.prob (fun x => ∃ i ∈ s, E i x) := P.prob_or_le _ _
      _ ≤ P.prob (E a) + ∑ i ∈ s, P.prob (E i) := by linarith
      _ = ∑ i ∈ insert a s, P.prob (E i) := by rw [Finset.sum_insert ha]

lemma prob_and_ge (P : Dist α) (E F : α → Prop) :
    1 - P.prob (fun x => ¬ E x) - P.prob (fun x => ¬ F x) ≤ P.prob (fun x => E x ∧ F x) := by
  have h1 : P.prob (fun x => ¬ (E x ∧ F x)) ≤
      P.prob (fun x => ¬ E x) + P.prob (fun x => ¬ F x) := by
    calc P.prob (fun x => ¬ (E x ∧ F x))
        ≤ P.prob (fun x => ¬ E x ∨ ¬ F x) :=
          P.prob_mono fun x h => not_and_or.mp h
      _ ≤ P.prob (fun x => ¬ E x) + P.prob (fun x => ¬ F x) := P.prob_or_le _ _
  have h2 := P.prob_compl (fun x => E x ∧ F x)
  linarith

lemma markov (P : Dist α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    P.prob (fun x => t ≤ f x) ≤ P.exp f / t := by
  classical
  rw [le_div_iff₀ ht]
  calc P.prob (fun x => t ≤ f x) * t
      = ∑ x : α, (if t ≤ f x then P.pmf x else 0) * t := Finset.sum_mul _ _ _
    _ ≤ ∑ x : α, P.pmf x * f x := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with h
        · exact mul_le_mul_of_nonneg_left h (P.nonneg x)
        · simp [mul_nonneg (P.nonneg x) (hf x)]

lemma var_nonneg (P : Dist α) (f : α → ℝ) : 0 ≤ P.var f :=
  P.exp_nonneg fun _ => sq_nonneg _

lemma var_eq_sub_sq (P : Dist α) (f : α → ℝ) :
    P.var f = P.exp (fun x => (f x) ^ 2) - (P.exp f) ^ 2 := by
  have h : (fun x => (f x - P.exp f) ^ 2) =
      fun x => (f x) ^ 2 - 2 * P.exp f * f x + (P.exp f) ^ 2 := by
    funext x; ring
  rw [var, h, P.exp_add, P.exp_sub, P.exp_const_mul, P.exp_const]
  ring

lemma var_le_sq_sub (P : Dist α) (f : α → ℝ) (c : ℝ) :
    P.var f ≤ P.exp (fun x => (f x - c) ^ 2) := by
  have h : (fun x => (f x - c) ^ 2) =
      fun x => (f x - P.exp f) ^ 2 + 2 * (P.exp f - c) * (f x - P.exp f) + (P.exp f - c) ^ 2 := by
    funext x; ring
  unfold var
  rw [h, P.exp_add, P.exp_add, P.exp_const_mul, P.exp_sub, P.exp_const, P.exp_const]
  nlinarith

lemma var_sq_le_four_var (P : Dist α) {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    P.var (fun x => (f x) ^ 2) ≤ 4 * P.var f := by
  have hμ0 : 0 ≤ P.exp f := P.exp_nonneg hf0
  have hμ1 : P.exp f ≤ 1 := P.exp_le_const hf1
  calc P.var (fun x => (f x) ^ 2)
      ≤ P.exp (fun x => ((f x) ^ 2 - (P.exp f) ^ 2) ^ 2) := P.var_le_sq_sub _ _
    _ ≤ P.exp (fun x => 4 * (f x - P.exp f) ^ 2) := by
        apply P.exp_mono
        intro x
        have hsum : 0 ≤ f x + P.exp f ∧ f x + P.exp f ≤ 2 := ⟨by linarith [hf0 x], by linarith [hf1 x]⟩
        have hsq : (f x + P.exp f) ^ 2 ≤ 4 := by nlinarith
        have hid : ((f x) ^ 2 - (P.exp f) ^ 2) ^ 2 = (f x + P.exp f) ^ 2 * (f x - P.exp f) ^ 2 := by ring
        rw [hid]
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = 4 * P.var f := P.exp_const_mul 4 _

def dirac [DecidableEq α] (a : α) : Dist α where
  pmf x := if x = a then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_eq_one := by simp

def map [DecidableEq β] (P : Dist α) (g : α → β) : Dist β where
  pmf y := ∑ x : α with g x = y, P.pmf x
  nonneg y := Finset.sum_nonneg fun x _ => P.nonneg x
  sum_eq_one := by
    rw [← P.sum_eq_one]
    exact Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (g x)) P.pmf

lemma map_exp [DecidableEq β] (P : Dist α) (g : α → β) (f : β → ℝ) :
    (P.map g).exp f = P.exp (fun x => f (g x)) := by
  simp only [exp, map]
  calc ∑ y : β, (∑ x : α with g x = y, P.pmf x) * f y
      = ∑ y : β, ∑ x : α with g x = y, P.pmf x * f (g x) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2]
    _ = ∑ x : α, P.pmf x * f (g x) :=
        Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (g x)) _

lemma map_prob [DecidableEq β] (P : Dist α) (g : α → β) (E : β → Prop) :
    (P.map g).prob E = P.prob (fun x => E (g x)) := by
  classical
  rw [prob_eq_exp_indicator, prob_eq_exp_indicator, map_exp]

def bind (P : Dist α) (K : α → Dist β) : Dist (α × β) where
  pmf p := P.pmf p.1 * (K p.1).pmf p.2
  nonneg p := mul_nonneg (P.nonneg p.1) ((K p.1).nonneg p.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (K _).sum_eq_one, mul_one]
    exact P.sum_eq_one

lemma bind_exp (P : Dist α) (K : α → Dist β) (f : α × β → ℝ) :
    (P.bind K).exp f = P.exp (fun a => (K a).exp (fun b => f (a, b))) := by
  simp only [exp, bind, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

lemma bind_prob (P : Dist α) (K : α → Dist β) (E : α × β → Prop) :
    (P.bind K).prob E = P.exp (fun a => (K a).prob (fun b => E (a, b))) := by
  classical
  rw [prob_eq_exp_indicator, bind_exp]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [prob_eq_exp_indicator]

def prod (P : Dist α) (Q : Dist β) : Dist (α × β) :=
  P.bind (fun _ => Q)

lemma prod_pmf (P : Dist α) (Q : Dist β) (p : α × β) :
    (P.prod Q).pmf p = P.pmf p.1 * Q.pmf p.2 := rfl

lemma prod_exp (P : Dist α) (Q : Dist β) (f : α × β → ℝ) :
    (P.prod Q).exp f = P.exp (fun a => Q.exp (fun b => f (a, b))) :=
  P.bind_exp (fun _ => Q) f

lemma prod_prob (P : Dist α) (Q : Dist β) (E : α × β → Prop) :
    (P.prod Q).prob E = P.exp (fun a => Q.prob (fun b => E (a, b))) :=
  P.bind_prob (fun _ => Q) E

def unif [Nonempty α] : Dist α where
  pmf _ := 1 / (Fintype.card α : ℝ)
  nonneg _ := by positivity
  sum_eq_one := by
    have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hc]

def pi {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (D : ∀ i, Dist (κ i)) : Dist (∀ i, κ i) where
  pmf x := ∏ i : ι, (D i).pmf (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (D i).nonneg (x i)
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun i y => (D i).pmf y)]
    simp [(D _).sum_eq_one]

def iid (P : Dist α) (m : ℕ) : Dist (Fin m → α) :=
  Dist.pi (fun _ : Fin m => P)

lemma pi_marginal_single {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (D : ∀ i, Dist (κ i)) (i₀ : ι) (f : κ i₀ → ℝ) :
    (Dist.pi D).exp (fun x => f (x i₀)) = (D i₀).exp f := by
  simp only [exp, pi]
  have hrew : ∀ x : (∀ i, κ i), (∏ i : ι, (D i).pmf (x i)) * f (x i₀) =
      ∏ i : ι, (if h : i = i₀ then (D i).pmf (x i) * f (h ▸ x i) else (D i).pmf (x i)) := by
    intro x
    rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i₀)]
    conv_rhs => rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i₀)]
    simp only [↓reduceDIte]
    have hrest : ∏ i ∈ Finset.univ \ {i₀},
        (if h : i = i₀ then (D i).pmf (x i) * f (h ▸ x i) else (D i).pmf (x i)) =
        ∏ i ∈ Finset.univ \ {i₀}, (D i).pmf (x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := (Finset.mem_sdiff.mp hi).2 |> Finset.notMem_singleton.mp
      simp [hne]
    rw [hrest]
    ring
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun i (y : κ i) =>
    if h : i = i₀ then (D i).pmf y * f (h ▸ y) else (D i).pmf y)]
  rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i₀)]
  simp only [↓reduceDIte]
  have hrest : ∏ i ∈ Finset.univ \ {i₀},
      ∑ y : κ i, (if h : i = i₀ then (D i).pmf y * f (h ▸ y) else (D i).pmf y) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hne : i ≠ i₀ := (Finset.mem_sdiff.mp hi).2 |> Finset.notMem_singleton.mp
    simp [hne, (D i).sum_eq_one]
  rw [hrest, mul_one]

lemma pi_coord_exp {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (D : ∀ i, Dist (κ i)) (i₀ : ι) (g : (∀ i, κ i) → ℝ)
    (hfactor : ∀ x y : (∀ i, κ i), (∀ i ≠ i₀, x i = y i) →
      ∃ h : κ i₀ → ℝ, ∀ z : κ i₀, g (Function.update x i₀ z) = h z) :
    (Dist.pi D).exp g = (Dist.pi D).exp (fun x => (D i₀).exp (fun z => g (Function.update x i₀ z))) := by
  have _ := hfactor
  -- Direct Fubini over the single coordinate i₀ using Equiv.piSplitAt
  let e := Equiv.piSplitAt i₀ κ
  have hsum : ∀ F : (∀ i, κ i) → ℝ,
      ∑ x : (∀ i, κ i), F x = ∑ p : κ i₀ × (∀ j : {j : ι // j ≠ i₀}, κ j.1), F (e.symm p) :=
    fun F => (Equiv.sum_comp e.symm F).symm
  have hpmf : ∀ (z : κ i₀) (rest : ∀ j : {j : ι // j ≠ i₀}, κ j.1),
      (Dist.pi D).pmf (e.symm (z, rest)) =
        (D i₀).pmf z * ∏ j : {j : ι // j ≠ i₀}, (D j.1).pmf (rest j) := by
    intro z rest
    simp only [pi]
    rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i₀)]
    congr 1
    · simp [e]
    · refine Finset.prod_bij (fun (j : ι) (hj : j ∈ Finset.univ \ {i₀}) =>
          (⟨j, Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hj).2⟩ : {j : ι // j ≠ i₀}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun j _ => ⟨j.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_singleton.mpr j.2⟩, rfl⟩)
        (fun j hj => by
          have hne : j ≠ i₀ := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hj).2
          simp [e, hne])
  simp only [exp]
  rw [hsum, Fintype.sum_prod_type]
  conv_rhs => rw [hsum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun rest _ => ?_
  have hupdate : ∀ (z w : κ i₀), Function.update (e.symm (z, rest)) i₀ w = e.symm (w, rest) := by
    intro z w
    funext j
    by_cases hj : j = i₀
    · subst hj; simp [e]
    · simp [e, hj]
  calc ∑ z : κ i₀, (Dist.pi D).pmf (e.symm (z, rest)) * g (e.symm (z, rest))
      = (∏ j : {j : ι // j ≠ i₀}, (D j.1).pmf (rest j)) *
          ∑ w : κ i₀, (D i₀).pmf w * g (e.symm (w, rest)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hpmf z rest]; ring
    _ = (∑ z : κ i₀, (D i₀).pmf z) *
          ((∏ j : {j : ι // j ≠ i₀}, (D j.1).pmf (rest j)) *
            ∑ w : κ i₀, (D i₀).pmf w * g (e.symm (w, rest))) := by
        rw [(D i₀).sum_eq_one, one_mul]
    _ = ∑ z : κ i₀, (Dist.pi D).pmf (e.symm (z, rest)) *
          ∑ w : κ i₀, (D i₀).pmf w * g (Function.update (e.symm (z, rest)) i₀ w) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hpmf z rest]
        simp_rw [hupdate z]
        ring

lemma pi_coord_prob_le {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (D : ∀ i, Dist (κ i)) (i₀ : ι) (E : (∀ i, κ i) → Prop) {p : ℝ}
    (hbound : ∀ x : (∀ i, κ i), (D i₀).prob (fun z => E (Function.update x i₀ z)) ≤ p) :
    (Dist.pi D).prob E ≤ p := by
  classical
  rw [prob_eq_exp_indicator]
  have h := pi_coord_exp D i₀ (fun x => if E x then 1 else 0) (fun x _ _ => ⟨fun z => if E (Function.update x i₀ z) then 1 else 0, fun _ => rfl⟩)
  rw [h]
  apply (Dist.pi D).exp_le_const
  intro x
  rw [← prob_eq_exp_indicator]
  exact hbound x

-- Section 3: Finite-Partition Filtrations and Conditional Expectation

def atomMass (P : Dist α) {ι : Type*} [DecidableEq ι] (π : α → ι) (y : ι) : ℝ :=
  ∑ x : α with π x = y, P.pmf x

def condExp (P : Dist α) {ι : Type*} [DecidableEq ι] (π : α → ι) (f : α → ℝ) (x : α) : ℝ :=
  if atomMass P π (π x) = 0 then 0
  else (∑ x' : α with π x' = π x, P.pmf x' * f x') / atomMass P π (π x)

def MeasurableOn {ι : Type*} (π : α → ι) (f : α → ℝ) : Prop :=
  ∀ x₁ x₂, π x₁ = π x₂ → f x₁ = f x₂

lemma atomMass_nonneg (P : Dist α) {ι : Type*} [DecidableEq ι] (π : α → ι) (y : ι) :
    0 ≤ atomMass P π y :=
  Finset.sum_nonneg fun x _ => P.nonneg x

lemma pmf_eq_zero_of_atomMass_eq_zero (P : Dist α) {ι : Type*} [DecidableEq ι]
    (π : α → ι) {x : α} (h : atomMass P π (π x) = 0) : P.pmf x = 0 := by
  have hsum : ∑ x' : α with π x' = π x, P.pmf x' = 0 := h
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ => P.nonneg x')).mp hsum
  exact hall x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)

lemma condExp_measurable (P : Dist α) {ι : Type*} [DecidableEq ι] (π : α → ι) (f : α → ℝ) :
    MeasurableOn π (condExp P π f) := by
  intro x₁ x₂ h
  simp only [condExp, h]

lemma condExp_const (P : Dist α) {ι : Type*} [DecidableEq ι] (π : α → ι) (c : ℝ) (x : α)
    (hx : 0 < atomMass P π (π x)) : condExp P π (fun _ => c) x = c := by
  simp only [condExp, ne_of_gt hx, ↓reduceIte, ← Finset.sum_mul]
  change atomMass P π (π x) * c / atomMass P π (π x) = c
  field_simp [ne_of_gt hx]

lemma condExp_add (P : Dist α) {ι : Type*} [DecidableEq ι] (π : α → ι) (f g : α → ℝ) (x : α) :
    condExp P π (fun z => f z + g z) x = condExp P π f x + condExp P π g x := by
  simp only [condExp]
  split_ifs
  · ring
  · simp_rw [mul_add, Finset.sum_add_distrib, add_div]

lemma condExp_const_mul (P : Dist α) {ι : Type*} [DecidableEq ι] (π : α → ι) (c : ℝ)
    (f : α → ℝ) (x : α) :
    condExp P π (fun z => c * f z) x = c * condExp P π f x := by
  simp only [condExp]
  split_ifs
  · ring
  · have : ∑ x' : α with π x' = π x, P.pmf x' * (c * f x') =
        c * ∑ x' : α with π x' = π x, P.pmf x' * f x' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => by ring
    rw [this, mul_div_assoc]

lemma condExp_mono (P : Dist α) {ι : Type*} [DecidableEq ι] (π : α → ι) {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) (x : α) : condExp P π f x ≤ condExp P π g x := by
  simp only [condExp]
  split_ifs with h0
  · exact le_refl 0
  · apply div_le_div_of_nonneg_right _ (atomMass_nonneg P π (π x))
    exact Finset.sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left (h x') (P.nonneg x')

lemma condExp_mono_support (P : Dist α) {ι : Type*} [DecidableEq ι] (π : α → ι) {f g : α → ℝ}
    (h : ∀ x, 0 < P.pmf x → f x ≤ g x) (x : α) : condExp P π f x ≤ condExp P π g x := by
  simp only [condExp]
  split_ifs with h0
  · exact le_refl 0
  · apply div_le_div_of_nonneg_right _ (atomMass_nonneg P π (π x))
    refine Finset.sum_le_sum fun x' _ => ?_
    rcases eq_or_lt_of_le (P.nonneg x') with hz | hpos
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_left (h x' hpos) (le_of_lt hpos)

lemma condExp_nonneg (P : Dist α) {ι : Type*} [DecidableEq ι] (π : α → ι) {f : α → ℝ}
    (h : ∀ x, 0 ≤ f x) (x : α) : 0 ≤ condExp P π f x := by
  have h0 : condExp P π (fun _ => 0) x = 0 := by simp [condExp]
  rw [← h0]
  exact condExp_mono P π h x

lemma exp_mul_condExp (P : Dist α) {ι : Type*} [DecidableEq ι] [Fintype ι]
    (π : α → ι) {g : α → ℝ} (hg : MeasurableOn π g) (f : α → ℝ) :
    P.exp (fun x => g x * condExp P π f x) = P.exp (fun x => g x * f x) := by
  simp only [exp]
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ)
      (fun x _ => Finset.mem_univ (π x))]
  conv_rhs =>
    rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ)
      (fun x _ => Finset.mem_univ (π x))]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h0 : atomMass P π y = 0
  · have hall : ∀ x ∈ Finset.univ.filter (fun x => π x = y), P.pmf x = 0 := by
      intro x hx
      have hxy : π x = y := (Finset.mem_filter.mp hx).2
      exact pmf_eq_zero_of_atomMass_eq_zero P π (by rwa [hxy])
    have hL : ∑ x : α with π x = y, P.pmf x * (g x * condExp P π f x) = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [hall x hx]
    have hR : ∑ x : α with π x = y, P.pmf x * (g x * f x) = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [hall x hx]
    rw [hL, hR]
  · rcases (Finset.univ.filter (fun x => π x = y)).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · simp [hemp]
    · have hx₀y : π x₀ = y := (Finset.mem_filter.mp hx₀).2
      have hg_const : ∀ x ∈ Finset.univ.filter (fun x => π x = y), g x = g x₀ := fun x hx =>
        hg x x₀ ((Finset.mem_filter.mp hx).2.trans hx₀y.symm)
      have hc_const : ∀ x ∈ Finset.univ.filter (fun x => π x = y),
          condExp P π f x = (∑ x' : α with π x' = y, P.pmf x' * f x') / atomMass P π y := by
        intro x hx
        have hxy : π x = y := (Finset.mem_filter.mp hx).2
        simp only [condExp, hxy, h0, ↓reduceIte]
      calc ∑ x : α with π x = y, P.pmf x * (g x * condExp P π f x)
          = ∑ x : α with π x = y,
              P.pmf x * (g x₀ * ((∑ x' : α with π x' = y, P.pmf x' * f x') / atomMass P π y)) :=
            Finset.sum_congr rfl fun x hx => by rw [hg_const x hx, hc_const x hx]
        _ = (∑ x : α with π x = y, P.pmf x) *
              (g x₀ * ((∑ x' : α with π x' = y, P.pmf x' * f x') / atomMass P π y)) :=
            (Finset.sum_mul _ _ _).symm
        _ = g x₀ * ∑ x' : α with π x' = y, P.pmf x' * f x' := by
            change atomMass P π y * (g x₀ * ((∑ x' : α with π x' = y, P.pmf x' * f x') / atomMass P π y)) = _
            field_simp [h0]
        _ = ∑ x : α with π x = y, P.pmf x * (g x * f x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [hg_const x hx]; ring

lemma exp_condExp (P : Dist α) {ι : Type*} [DecidableEq ι] [Fintype ι]
    (π : α → ι) (f : α → ℝ) : P.exp (condExp P π f) = P.exp f := by
  have h := exp_mul_condExp P π (g := fun _ => 1) (fun _ _ _ => rfl) f
  simpa using h

structure FiniteFiltration (α : Type*) (n : ℕ) where
  idx : Fin (n + 1) → Type*
  [fintype : ∀ j, Fintype (idx j)]
  [decEq : ∀ j, DecidableEq (idx j)]
  obs : ∀ j : Fin (n + 1), α → idx j
  refine : ∀ (j : Fin n) (x₁ x₂ : α),
    obs j.succ x₁ = obs j.succ x₂ → obs j.castSucc x₁ = obs j.castSucc x₂

attribute [instance] FiniteFiltration.fintype FiniteFiltration.decEq

omit [Fintype α] in
lemma FiniteFiltration.refine_le {n : ℕ} (F : FiniteFiltration α n) {j k : Fin (n + 1)}
    (hjk : j ≤ k) {x₁ x₂ : α} (h : F.obs k x₁ = F.obs k x₂) :
    F.obs j x₁ = F.obs j x₂ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hjk)
  induction d generalizing k with
  | zero =>
    have hEq : j = k := Fin.ext (by omega)
    subst hEq; exact h
  | succ r ih =>
    have hk_pos : 0 < k.1 := by omega
    let k' : Fin n := ⟨k.1 - 1, by omega⟩
    have hk_eq : k'.succ = k := Fin.ext (by dsimp [k']; omega)
    have hprev : F.obs k'.castSucc x₁ = F.obs k'.castSucc x₂ :=
      F.refine k' x₁ x₂ (by rwa [hk_eq])
    exact ih (k := k'.castSucc) (Fin.le_iff_val_le_val.mpr (by dsimp [k']; omega)) hprev
      (by dsimp [k']; omega)

omit [Fintype α] in
lemma FiniteFiltration.measurable_of_le {n : ℕ} (F : FiniteFiltration α n) {j k : Fin (n + 1)}
    (hjk : j ≤ k) {f : α → ℝ} (hf : MeasurableOn (F.obs j) f) :
    MeasurableOn (F.obs k) f :=
  fun x₁ x₂ h => hf x₁ x₂ (F.refine_le hjk h)

end Dist

-- Section 4: Lemma 2.1 (Q-Learning Weights)

def qAlpha (H t : ℕ) : ℝ :=
  ((H : ℝ) + 1) / ((H : ℝ) + (t : ℝ))

def qWeight (H t i : ℕ) : ℝ :=
  qAlpha H i * ∏ j ∈ Finset.Icc (i + 1) t, (1 - qAlpha H j)

lemma qAlpha_pos {H t : ℕ} (hH : 1 ≤ H) : 0 < qAlpha H t := by
  unfold qAlpha; positivity

lemma qAlpha_one (H : ℕ) (hH : 1 ≤ H) : qAlpha H 1 = 1 := by
  unfold qAlpha
  have hne : (H : ℝ) + 1 ≠ 0 := by positivity
  simp [hne]

lemma one_sub_qAlpha {H t : ℕ} (hH : 1 ≤ H) (ht : 1 ≤ t) :
    1 - qAlpha H t = ((t : ℝ) - 1) / ((H : ℝ) + (t : ℝ)) := by
  unfold qAlpha
  have hne : (H : ℝ) + (t : ℝ) ≠ 0 := by positivity
  field_simp [hne]
  ring

lemma qAlpha_lt_one {H t : ℕ} (hH : 1 ≤ H) (ht : 2 ≤ t) : qAlpha H t < 1 := by
  unfold qAlpha
  rw [div_lt_one (by positivity)]
  have : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  linarith

lemma qWeight_self (H t : ℕ) : qWeight H t t = qAlpha H t := by
  unfold qWeight
  have : Finset.Icc (t + 1) t = ∅ := Finset.Icc_eq_empty (by omega)
  rw [this, Finset.prod_empty, mul_one]

lemma qWeight_succ (H t i : ℕ) (hit : i ≤ t) :
    qWeight H (t + 1) i = (1 - qAlpha H (t + 1)) * qWeight H t i := by
  unfold qWeight
  have hIcc : Finset.Icc (i + 1) (t + 1) = insert (t + 1) (Finset.Icc (i + 1) t) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp)]
  ring

lemma lemma_2_1_pos {H t i : ℕ} (hH : 1 ≤ H) (hi : 1 ≤ i) (_hit : i ≤ t) :
    0 < qWeight H t i := by
  unfold qWeight
  apply mul_pos (qAlpha_pos hH)
  apply Finset.prod_pos
  intro j hj
  have hj2 : 2 ≤ j := by
    have := (Finset.mem_Icc.mp hj).1
    omega
  linarith [qAlpha_lt_one hH hj2]

lemma lemma_2_1_sum_eq_one {H t : ℕ} (hH : 1 ≤ H) (ht : 1 ≤ t) :
    ∑ i ∈ Finset.Icc 1 t, qWeight H t i = 1 := by
  induction t with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [qWeight_self, qAlpha_one H hH]
    | succ k =>
      have hIcc : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), qWeight_self]
      have hrest : ∑ i ∈ Finset.Icc 1 (k + 1), qWeight H (k + 2) i =
          (1 - qAlpha H (k + 2)) * ∑ i ∈ Finset.Icc 1 (k + 1), qWeight H (k + 1) i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => qWeight_succ H (k + 1) i (Finset.mem_Icc.mp hi).2
      rw [hrest, ih (by omega)]
      ring

lemma lemma_2_1_mono {H t i : ℕ} (hH : 1 ≤ H) (hi : 1 ≤ i) (hit : i ≤ t) :
    qWeight H t i ≤ qAlpha H t := by
  have hstep : ∀ j, 1 ≤ j → j + 1 ≤ t → qWeight H t j ≤ qWeight H t (j + 1) := by
    intro j hj hj1
    unfold qWeight
    have hIcc : Finset.Icc (j + 1) t = insert (j + 1) (Finset.Icc (j + 2) t) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    have hprod_nonneg : 0 ≤ ∏ r ∈ Finset.Icc (j + 2) t, (1 - qAlpha H r) := by
      apply Finset.prod_nonneg
      intro r hr
      have hr2 : 2 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
      linarith [qAlpha_lt_one hH hr2]
    have hcmp : qAlpha H j * (1 - qAlpha H (j + 1)) ≤ qAlpha H (j + 1) := by
      rw [one_sub_qAlpha hH (by omega)]
      unfold qAlpha
      have h1 : (0 : ℝ) < (H : ℝ) + (j : ℝ) := by positivity
      have h2 : (0 : ℝ) < (H : ℝ) + ((j + 1 : ℕ) : ℝ) := by positivity
      have hmul : (((H : ℝ) + 1) / ((H : ℝ) + (j : ℝ))) *
          ((((j + 1 : ℕ) : ℝ) - 1) / ((H : ℝ) + ((j + 1 : ℕ) : ℝ))) =
          ((H : ℝ) + 1) / ((H : ℝ) + ((j + 1 : ℕ) : ℝ)) *
            ((j : ℝ) / ((H : ℝ) + (j : ℝ))) := by
        push_cast; field_simp; ring
      rw [hmul]
      have hfrac : (j : ℝ) / ((H : ℝ) + (j : ℝ)) ≤ 1 := by
        rw [div_le_one h1]; linarith [show (0 : ℝ) ≤ (H : ℝ) by positivity]
      have ha : 0 ≤ ((H : ℝ) + 1) / ((H : ℝ) + ((j + 1 : ℕ) : ℝ)) := by positivity
      nlinarith
    calc qAlpha H j * ((1 - qAlpha H (j + 1)) * ∏ r ∈ Finset.Icc (j + 2) t, (1 - qAlpha H r))
        = (qAlpha H j * (1 - qAlpha H (j + 1))) * ∏ r ∈ Finset.Icc (j + 2) t, (1 - qAlpha H r) := by ring
      _ ≤ qAlpha H (j + 1) * ∏ r ∈ Finset.Icc (j + 2) t, (1 - qAlpha H r) :=
          mul_le_mul_of_nonneg_right hcmp hprod_nonneg
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hit
  have hwalk : ∀ r, i + r ≤ t → qWeight H t i ≤ qWeight H t (i + r) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      exact (ih (by omega)).trans (hstep (i + s) (by omega) (by omega))
  rw [← qWeight_self H t]
  have hw := hwalk d (le_of_eq hd.symm)
  rwa [← hd] at hw

lemma qAlpha_le_two_H_div {H t : ℕ} (hH : 1 ≤ H) (ht : 1 ≤ t) :
    qAlpha H t ≤ 2 * (H : ℝ) / (t : ℝ) := by
  unfold qAlpha
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := Nat.one_le_cast.mpr hH
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  nlinarith

lemma lemma_2_1_sum_sq_le {H t : ℕ} (hH : 1 ≤ H) (ht : 1 ≤ t) :
    ∑ i ∈ Finset.Icc 1 t, (qWeight H t i) ^ 2 ≤ 2 * (H : ℝ) / (t : ℝ) := by
  calc ∑ i ∈ Finset.Icc 1 t, (qWeight H t i) ^ 2
      ≤ ∑ i ∈ Finset.Icc 1 t, qAlpha H t * qWeight H t i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hmem := Finset.mem_Icc.mp hi
        have hpos := lemma_2_1_pos hH hmem.1 hmem.2
        have hle := lemma_2_1_mono hH hmem.1 hmem.2
        nlinarith
    _ = qAlpha H t * ∑ i ∈ Finset.Icc 1 t, qWeight H t i := (Finset.mul_sum _ _ _).symm
    _ = qAlpha H t := by rw [lemma_2_1_sum_eq_one hH ht, mul_one]
    _ ≤ 2 * (H : ℝ) / (t : ℝ) := qAlpha_le_two_H_div hH ht

lemma lemma_2_1_col_sum {H i N : ℕ} (hH : 1 ≤ H) (hi : 1 ≤ i) (hiN : i ≤ N) :
    ∑ t ∈ Finset.Icc i N, qWeight H t i ≤ 1 + 1 / (H : ℝ) := by
  let c : ℕ → ℝ := fun t => ∏ j ∈ Finset.Icc (i + 1) t, (1 - qAlpha H j)
  have hc_nonneg : ∀ t, 0 ≤ c t := by
    intro t
    apply Finset.prod_nonneg
    intro j hj
    have hj2 : 2 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    linarith [qAlpha_lt_one hH hj2]
  have hc_i : c i = 1 := by
    simp [c]
  have hc_step : ∀ t, i ≤ t → (H : ℝ) * c (t + 1) = (t : ℝ) * c t - ((t + 1 : ℕ) : ℝ) * c (t + 1) := by
    intro t ht
    have hIcc : Finset.Icc (i + 1) (t + 1) = insert (t + 1) (Finset.Icc (i + 1) t) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hct1 : c (t + 1) = (1 - qAlpha H (t + 1)) * c t := by
      dsimp only [c]
      rw [hIcc, Finset.prod_insert (by simp)]
    rw [hct1, one_sub_qAlpha hH (by omega)]
    have hne : (H : ℝ) + ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
    ring
  have htel : (H : ℝ) * ∑ t ∈ Finset.Icc (i + 1) N, c t =
      (i : ℝ) * c i - (N : ℝ) * c N := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hiN
    subst hd
    induction d with
    | zero =>
      simp
    | succ r ih =>
      have hIcc : Finset.Icc (i + 1) (i + (r + 1)) =
          insert (i + (r + 1)) (Finset.Icc (i + 1) (i + r)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add, ih (by omega)]
      have hs := hc_step (i + r) (by omega)
      have heq : i + (r + 1) = (i + r) + 1 := by omega
      rw [heq]
      push_cast at hs ⊢
      linarith
  have hsum_c : ∑ t ∈ Finset.Icc i N, c t ≤ 1 + (i : ℝ) / (H : ℝ) := by
    have hIcc : Finset.Icc i N = insert i (Finset.Icc (i + 1) N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), hc_i]
    have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
    have hle : (H : ℝ) * ∑ t ∈ Finset.Icc (i + 1) N, c t ≤ (i : ℝ) := by
      rw [htel, hc_i, mul_one]
      have : 0 ≤ (N : ℝ) * c N := mul_nonneg (by positivity) (hc_nonneg N)
      linarith
    have hdiv : ∑ t ∈ Finset.Icc (i + 1) N, c t ≤ (i : ℝ) / (H : ℝ) := by
      rw [le_div_iff₀ hHpos]; linarith
    linarith
  have hfactor : ∑ t ∈ Finset.Icc i N, qWeight H t i = qAlpha H i * ∑ t ∈ Finset.Icc i N, c t := by
    rw [Finset.mul_sum]; rfl
  rw [hfactor]
  have ha_nonneg : 0 ≤ qAlpha H i := le_of_lt (qAlpha_pos hH)
  calc qAlpha H i * ∑ t ∈ Finset.Icc i N, c t
      ≤ qAlpha H i * (1 + (i : ℝ) / (H : ℝ)) := mul_le_mul_of_nonneg_left hsum_c ha_nonneg
    _ = 1 + 1 / (H : ℝ) := by
        unfold qAlpha
        have hHne : (H : ℝ) ≠ 0 := by positivity
        have hHine : (H : ℝ) + (i : ℝ) ≠ 0 := by positivity
        field_simp [hHne, hHine]

-- Section 5: Lemma 2.2 (Freedman / Bernstein with Non-Trivial G_0)

lemma bennett_exp_bound_pos {u : ℝ} (hu0 : 0 ≤ u) (hu3 : u < 3) :
    Real.exp u ≤ 1 + u + u ^ 2 / (2 * (1 - u / 3)) := by
  -- G(c) = 1 + 2/3 c + 1/6 c^2 - (1 - c/3) e^c has G(0)=G'(0)=G''(0)=0, G'''(c) = (c/3) e^c >= 0
  let G : ℝ → ℝ := fun c => 1 + (2 / 3) * c + (1 / 6) * c ^ 2 - (1 - c / 3) * Real.exp c
  let G1 : ℝ → ℝ := fun c => (2 / 3) + (1 / 3) * c - (2 / 3 - c / 3) * Real.exp c
  let G2 : ℝ → ℝ := fun c => (1 / 3) - (1 / 3 - c / 3) * Real.exp c
  let G3 : ℝ → ℝ := fun c => (c / 3) * Real.exp c
  have hG2' : ∀ c, HasDerivAt G2 (G3 c) c := by
    intro c
    have h1 : HasDerivAt (fun x : ℝ => (1 / 3 : ℝ) - x / 3) (-(1 / 3)) c := by
      simpa using (hasDerivAt_const c (1 / 3 : ℝ)).sub ((hasDerivAt_id c).div_const 3)
    have h2 := h1.mul (Real.hasDerivAt_exp c)
    have h3 := (hasDerivAt_const c (1 / 3 : ℝ)).sub h2
    convert h3 using 1; dsimp [G3]; ring
  have hG1' : ∀ c, HasDerivAt G1 (G2 c) c := by
    intro c
    have hlin : HasDerivAt (fun x : ℝ => (2 / 3 : ℝ) + (1 / 3) * x) (1 / 3) c := by
      have h := ((hasDerivAt_id c).const_mul (1 / 3 : ℝ)).const_add (2 / 3 : ℝ)
      convert h using 1; ring
    have h1 : HasDerivAt (fun x : ℝ => (2 / 3 : ℝ) - x / 3) (-(1 / 3)) c := by
      have h := (hasDerivAt_const c (2 / 3 : ℝ)).sub ((hasDerivAt_id c).div_const 3)
      convert h using 1; ring
    have h2 := h1.mul (Real.hasDerivAt_exp c)
    convert hlin.sub h2 using 1; dsimp [G2]; ring
  have hG' : ∀ c, HasDerivAt G (G1 c) c := by
    intro c
    have hq : HasDerivAt (fun x : ℝ => (1 : ℝ) + (2 / 3) * x + (1 / 6) * x ^ 2)
        ((2 / 3) + (1 / 3) * c) c := by
      have ha := (hasDerivAt_const c (1 : ℝ)).add ((hasDerivAt_id c).const_mul (2 / 3))
      have hb := ((hasDerivAt_pow 2 c).const_mul (1 / 6))
      convert ha.add hb using 1; ring
    have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x / 3) (-(1 / 3)) c := by
      simpa using (hasDerivAt_const c (1 : ℝ)).sub ((hasDerivAt_id c).div_const 3)
    have h2 := h1.mul (Real.hasDerivAt_exp c)
    convert hq.sub h2 using 1; dsimp [G1]; ring
  have hG2_nonneg : ∀ c, 0 ≤ c → 0 ≤ G2 c := by
    intro c hc
    have h0 : G2 0 = 0 := by simp [G2]
    rw [← h0]
    exact le_of_hasDerivAt_nonneg hc (fun x _ => hG2' x)
      (fun x hx => mul_nonneg (by linarith [hx.1]) (le_of_lt (Real.exp_pos x)))
  have hG1_nonneg : ∀ c, 0 ≤ c → 0 ≤ G1 c := by
    intro c hc
    have h0 : G1 0 = 0 := by simp [G1]
    rw [← h0]
    exact le_of_hasDerivAt_nonneg hc (fun x _ => hG1' x) (fun x hx => hG2_nonneg x hx.1)
  have hG_nonneg : 0 ≤ G u := by
    have h0 : G 0 = 0 := by simp [G]
    rw [← h0]
    exact le_of_hasDerivAt_nonneg hu0 (fun x _ => hG' x) (fun x hx => hG1_nonneg x hx.1)
  have hden : 0 < 1 - u / 3 := by linarith
  have hmul : (1 - u / 3) * Real.exp u ≤ (1 - u / 3) * (1 + u + u ^ 2 / (2 * (1 - u / 3))) := by
    have h3 : 3 - u ≠ 0 := by linarith
    have hident : (1 - u / 3) * (1 + u + u ^ 2 / (2 * (1 - u / 3))) =
        1 + (2 / 3) * u + (1 / 6) * u ^ 2 := by
      field_simp [ne_of_gt hden, h3]; ring
    rw [hident]
    dsimp [G] at hG_nonneg
    linarith
  exact le_of_mul_le_mul_left hmul hden

lemma bennett_exp_bound_neg {u : ℝ} (hu : u ≤ 0) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 := by
  let F : ℝ → ℝ := fun x => Real.exp x - 1 - x - x ^ 2 / 2
  let F' : ℝ → ℝ := fun x => Real.exp x - 1 - x
  have hF' : ∀ x, HasDerivAt F (F' x) x := by
    intro x
    have h1 := ((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)
    have h2 := (hasDerivAt_pow 2 x).div_const 2
    convert h1.sub h2 using 1; dsimp [F']; ring
  have hle := le_of_hasDerivAt_nonneg hu (fun x _ => hF' x) (fun x _ => by
    dsimp [F']; linarith [Real.add_one_le_exp x])
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0] at hle
  dsimp [F] at hle
  linarith

lemma bennett_pointwise {u c : ℝ} (hc0 : 0 < c) (hc3 : c < 3) (hu : |u| ≤ c) :
    Real.exp u ≤ 1 + u + (u ^ 2 / 2) / (1 - c / 3) := by
  have hden : 0 < 1 - c / 3 := by linarith
  rcases le_or_gt 0 u with hu0 | hu0
  · have huc : u ≤ c := by linarith [(abs_le.mp hu).2]
    have h1 := bennett_exp_bound_pos hu0 (lt_of_le_of_lt huc hc3)
    have hdenu : 0 < 1 - u / 3 := by linarith
    have hmono : u ^ 2 / (2 * (1 - u / 3)) ≤ (u ^ 2 / 2) / (1 - c / 3) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (sq_nonneg u) (by linarith) (by linarith)
    linarith
  · have h1 := bennett_exp_bound_neg (le_of_lt hu0)
    have hmono : u ^ 2 / 2 ≤ (u ^ 2 / 2) / (1 - c / 3) := by
      rw [le_div_iff₀ hden]
      nlinarith [sq_nonneg u]
    linarith

lemma freedman_one_sided {α : Type*} [Fintype α] (P : Dist α) {n : ℕ}
    (F : Dist.FiniteFiltration α n) (Z : Fin n → α → ℝ)
    (hmeas : ∀ j : Fin n, Dist.MeasurableOn (F.obs j.succ) (Z j))
    (hmean : ∀ (j : Fin n) (x : α), 0 < P.pmf x → Dist.condExp P (F.obs j.castSucc) (Z j) x = 0)
    {b : ℝ} (hb : 0 < b) (hbound : ∀ (j : Fin n) (x : α), 0 < P.pmf x → |Z j x| ≤ b)
    {v η : ℝ} (hv : 0 < v) (hη : 0 < η) :
    let U : α → ℝ := fun x => ∑ j : Fin n, Dist.condExp P (F.obs j.castSucc) (fun y => (Z j y) ^ 2) x
    P.prob (fun x => Real.sqrt (2 * v * η) + b * η / 3 ≤ (∑ j : Fin n, Z j x) ∧ U x ≤ v) ≤
      Real.exp (-η) := by
  intro U
  let s : ℝ := Real.sqrt (2 * v * η)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * v * η := Real.sq_sqrt (by positivity)
  let θ : ℝ := s / (v + b / 3 * s)
  have hθ_pos : 0 < θ := by positivity
  have hθb_lt : θ * b < 3 := by
    dsimp [θ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  let ψ : ℝ := (θ ^ 2 / 2) / (1 - θ * b / 3)
  have hψ_nonneg : 0 ≤ ψ := by
    have : 0 < 1 - θ * b / 3 := by linarith
    positivity
  -- Supermartingale M_m(x) = exp(θ ∑_{j<m} Z_j - ψ ∑_{j<m} V_j)
  let V : Fin n → α → ℝ := fun j => Dist.condExp P (F.obs j.castSucc) (fun y => (Z j y) ^ 2)
  let M : (m : ℕ) → m ≤ n → α → ℝ := fun m hm x =>
    Real.exp (θ * (∑ j : Fin m, Z ⟨j.1, lt_of_lt_of_le j.2 hm⟩ x) -
      ψ * (∑ j : Fin m, V ⟨j.1, lt_of_lt_of_le j.2 hm⟩ x))
  have hM_meas : ∀ (m : ℕ) (hm : m ≤ n), Dist.MeasurableOn (F.obs ⟨m, Nat.lt_succ_of_le hm⟩) (M m hm) := by
    intro m hm x₁ x₂ hobs
    dsimp [M]
    congr 1
    have hZ : ∀ j : Fin m, Z ⟨j.1, lt_of_lt_of_le j.2 hm⟩ x₁ = Z ⟨j.1, lt_of_lt_of_le j.2 hm⟩ x₂ := by
      intro j
      have hle : (⟨j.1, lt_of_lt_of_le j.2 hm⟩ : Fin n).succ ≤ ⟨m, Nat.lt_succ_of_le hm⟩ :=
        Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt j.2)
      exact F.measurable_of_le hle (hmeas _) x₁ x₂ hobs
    have hV : ∀ j : Fin m, V ⟨j.1, lt_of_lt_of_le j.2 hm⟩ x₁ = V ⟨j.1, lt_of_lt_of_le j.2 hm⟩ x₂ := by
      intro j
      have hle : (⟨j.1, lt_of_lt_of_le j.2 hm⟩ : Fin n).castSucc ≤ ⟨m, Nat.lt_succ_of_le hm⟩ :=
        Fin.le_iff_val_le_val.mpr (le_of_lt j.2)
      exact F.measurable_of_le hle (Dist.condExp_measurable P _ _) x₁ x₂ hobs
    simp [hZ, hV]
  have hM_step : ∀ (m : ℕ) (hm : m + 1 ≤ n), P.exp (M (m + 1) hm) ≤ P.exp (M m (Nat.le_of_succ_le hm)) := by
    intro m hm
    let j₀ : Fin n := ⟨m, hm⟩
    have hsplit : M (m + 1) hm = fun x =>
        (M m (Nat.le_of_succ_le hm) x * Real.exp (-ψ * V j₀ x)) * Real.exp (θ * Z j₀ x) := by
      funext x
      dsimp [M]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have h1 : ∀ j : Fin m, (⟨j.castSucc.1, lt_of_lt_of_le j.castSucc.2 hm⟩ : Fin n) =
          ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩ := fun j => rfl
      have h2 : (⟨(Fin.last m).1, lt_of_lt_of_le (Fin.last m).2 hm⟩ : Fin n) = j₀ := rfl
      simp_rw [h1, h2]
      ring
    rw [hsplit]
    have hg_meas : Dist.MeasurableOn (F.obs j₀.castSucc)
        (fun x => M m (Nat.le_of_succ_le hm) x * Real.exp (-ψ * V j₀ x)) := by
      intro x₁ x₂ hobs
      have h1 := hM_meas m (Nat.le_of_succ_le hm) x₁ x₂ hobs
      have h2 := Dist.condExp_measurable P (F.obs j₀.castSucc) (fun y => (Z j₀ y) ^ 2) x₁ x₂ hobs
      dsimp [V]
      rw [h1, h2]
    rw [← Dist.exp_mul_condExp P (F.obs j₀.castSucc) hg_meas]
    apply P.exp_mono_support
    intro x hxpos
    have hatom : 0 < Dist.atomMass P (F.obs j₀.castSucc) (F.obs j₀.castSucc x) := by
      have hle : P.pmf x ≤ Dist.atomMass P (F.obs j₀.castSucc) (F.obs j₀.castSucc x) :=
        Finset.single_le_sum (fun y _ => P.nonneg y) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)
      linarith
    have hmgf : Dist.condExp P (F.obs j₀.castSucc) (fun y => Real.exp (θ * Z j₀ y)) x ≤
        Real.exp (ψ * V j₀ x) := by
      have hpt : ∀ y, 0 < P.pmf y →
          Real.exp (θ * Z j₀ y) ≤ 1 + θ * Z j₀ y + ψ * (Z j₀ y) ^ 2 := by
        intro y hy
        have habs : |θ * Z j₀ y| ≤ θ * b := by
          rw [abs_mul, abs_of_pos hθ_pos]
          exact mul_le_mul_of_nonneg_left (hbound j₀ y hy) (le_of_lt hθ_pos)
        have hbp := bennett_pointwise (mul_pos hθ_pos hb) hθb_lt habs
        have hrew : ((θ * Z j₀ y) ^ 2 / 2) / (1 - θ * b / 3) = ψ * (Z j₀ y) ^ 2 := by
          dsimp [ψ]; ring
        linarith
      have hce := Dist.condExp_mono_support P (F.obs j₀.castSucc) hpt x
      rw [Dist.condExp_add, Dist.condExp_add, Dist.condExp_const P _ 1 x hatom,
        Dist.condExp_const_mul, Dist.condExp_const_mul, hmean j₀ x hxpos, mul_zero, add_zero] at hce
      exact hce.trans (by linarith [Real.add_one_le_exp (ψ * V j₀ x)])
    have hfac_nonneg : 0 ≤ M m (Nat.le_of_succ_le hm) x * Real.exp (-ψ * V j₀ x) := by
      dsimp [M]; positivity
    calc (M m (Nat.le_of_succ_le hm) x * Real.exp (-ψ * V j₀ x)) *
            Dist.condExp P (F.obs j₀.castSucc) (fun y => Real.exp (θ * Z j₀ y)) x
        ≤ (M m (Nat.le_of_succ_le hm) x * Real.exp (-ψ * V j₀ x)) * Real.exp (ψ * V j₀ x) :=
          mul_le_mul_of_nonneg_left hmgf hfac_nonneg
      _ = M m (Nat.le_of_succ_le hm) x := by
          rw [mul_assoc, ← Real.exp_add]; simp
  have hM_le_one : P.exp (M n (le_refl n)) ≤ 1 := by
    have hind : ∀ (m : ℕ) (hm : m ≤ n), P.exp (M m hm) ≤ 1 := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hM0 : M 0 hm = fun _ => 1 := by funext x; simp [M]
        rw [hM0, P.exp_const]
      | succ k ih =>
        intro hm
        exact (hM_step k hm).trans (ih (Nat.le_of_succ_le hm))
    exact hind n (le_refl n)
  -- Exact identity: θ * (s + b η / 3) - ψ * v = η
  have hopt : θ * (s + b * η / 3) - ψ * v = η := by
    have hden1 : v + b / 3 * s ≠ 0 := by positivity
    have hden2 : 1 - θ * b / 3 = v / (v + b / 3 * s) := by
      dsimp [θ]; field_simp [hden1]; ring
    dsimp [ψ]
    rw [hden2]
    dsimp [θ]
    have hvne : v ≠ 0 := ne_of_gt hv
    field_simp [hden1, hvne]
    nlinarith [hs_sq]
  have hinc : ∀ x, (s + b * η / 3 ≤ (∑ j : Fin n, Z j x) ∧ U x ≤ v) →
      Real.exp η ≤ M n (le_refl n) x := by
    intro x ⟨hsum, hU⟩
    dsimp [M]
    apply Real.exp_le_exp.mpr
    have h1 : θ * (s + b * η / 3) ≤ θ * ∑ j : Fin n, Z j x :=
      mul_le_mul_of_nonneg_left hsum (le_of_lt hθ_pos)
    have h2 : ψ * U x ≤ ψ * v := mul_le_mul_of_nonneg_left hU hψ_nonneg
    have hUeq : ∑ j : Fin n, V ⟨j.1, j.2⟩ x = U x := rfl
    have hZeq : ∑ j : Fin n, Z ⟨j.1, j.2⟩ x = ∑ j : Fin n, Z j x := rfl
    rw [hUeq, hZeq]
    linarith
  calc P.prob (fun x => s + b * η / 3 ≤ (∑ j : Fin n, Z j x) ∧ U x ≤ v)
      ≤ P.prob (fun x => Real.exp η ≤ M n (le_refl n) x) := P.prob_mono hinc
    _ ≤ P.exp (M n (le_refl n)) / Real.exp η :=
        P.markov (fun x => le_of_lt (Real.exp_pos _)) (Real.exp_pos η)
    _ ≤ 1 / Real.exp η := div_le_div_of_nonneg_right hM_le_one (le_of_lt (Real.exp_pos η))
    _ = Real.exp (-η) := by rw [one_div, Real.exp_neg]

lemma freedman_two_sided {α : Type*} [Fintype α] (P : Dist α) {n : ℕ}
    (F : Dist.FiniteFiltration α n) (Z : Fin n → α → ℝ)
    (hmeas : ∀ j : Fin n, Dist.MeasurableOn (F.obs j.succ) (Z j))
    (hmean : ∀ (j : Fin n) (x : α), 0 < P.pmf x → Dist.condExp P (F.obs j.castSucc) (Z j) x = 0)
    {b : ℝ} (hb : 0 < b) (hbound : ∀ (j : Fin n) (x : α), 0 < P.pmf x → |Z j x| ≤ b)
    {v η : ℝ} (hv : 0 < v) (hη : 0 < η) :
    let U : α → ℝ := fun x => ∑ j : Fin n, Dist.condExp P (F.obs j.castSucc) (fun y => (Z j y) ^ 2) x
    P.prob (fun x => Real.sqrt (2 * v * η) + b * η / 3 ≤ |∑ j : Fin n, Z j x| ∧ U x ≤ v) ≤
      2 * Real.exp (-η) := by
  intro U
  have hpos := freedman_one_sided P F Z hmeas hmean hb hbound hv hη
  have hneg := freedman_one_sided P F (fun j x => -Z j x)
    (fun j x₁ x₂ h => by dsimp only; rw [hmeas j x₁ x₂ h])
    (fun j x hx => by
      have hrew : (fun y => -Z j y) = fun y => (-1 : ℝ) * Z j y := by funext y; ring
      change Dist.condExp P (F.obs j.castSucc) (fun y => -Z j y) x = 0
      rw [hrew, Dist.condExp_const_mul, hmean j x hx, mul_zero])
    hb (fun j x hx => by dsimp only; rw [abs_neg]; exact hbound j x hx) hv hη
  have hneg' : P.prob (fun x => Real.sqrt (2 * v * η) + b * η / 3 ≤ -(∑ j : Fin n, Z j x) ∧ U x ≤ v) ≤
      Real.exp (-η) := by
    convert hneg using 2
    funext x
    have hsum : ∑ j : Fin n, -Z j x = -(∑ j : Fin n, Z j x) :=
      Finset.sum_neg_distrib (f := fun j => Z j x)
    have hsq : ∀ j : Fin n, (fun y => (-Z j y) ^ 2) = fun y => (Z j y) ^ 2 := fun j => by
      funext y; ring
    simp only [hsum, hsq, U]
  have hinc : ∀ x,
      (Real.sqrt (2 * v * η) + b * η / 3 ≤ |∑ j : Fin n, Z j x| ∧ U x ≤ v) →
      (Real.sqrt (2 * v * η) + b * η / 3 ≤ (∑ j : Fin n, Z j x) ∧ U x ≤ v) ∨
      (Real.sqrt (2 * v * η) + b * η / 3 ≤ -(∑ j : Fin n, Z j x) ∧ U x ≤ v) := by
    intro x ⟨habs, hU⟩
    rcases le_abs.mp habs with h1 | h2
    · exact Or.inl ⟨h1, hU⟩
    · exact Or.inr ⟨h2, hU⟩
  calc P.prob (fun x => Real.sqrt (2 * v * η) + b * η / 3 ≤ |∑ j : Fin n, Z j x| ∧ U x ≤ v)
      ≤ P.prob (fun x => (Real.sqrt (2 * v * η) + b * η / 3 ≤ (∑ j : Fin n, Z j x) ∧ U x ≤ v) ∨
          (Real.sqrt (2 * v * η) + b * η / 3 ≤ -(∑ j : Fin n, Z j x) ∧ U x ≤ v)) := P.prob_mono hinc
    _ ≤ P.prob (fun x => Real.sqrt (2 * v * η) + b * η / 3 ≤ (∑ j : Fin n, Z j x) ∧ U x ≤ v) +
        P.prob (fun x => Real.sqrt (2 * v * η) + b * η / 3 ≤ -(∑ j : Fin n, Z j x) ∧ U x ≤ v) :=
        P.prob_or_le _ _
    _ ≤ 2 * Real.exp (-η) := by linarith

def peelCount (Umax vmin : ℝ) : ℕ :=
  if Umax ≤ vmin then 1 else Nat.ceil (log2 (Umax / vmin)) + 1

lemma lemma_2_2_peeled_freedman {α : Type*} [Fintype α] (P : Dist α) {n : ℕ}
    (F : Dist.FiniteFiltration α n) (Z : Fin n → α → ℝ)
    (hmeas : ∀ j : Fin n, Dist.MeasurableOn (F.obs j.succ) (Z j))
    (hmean : ∀ (j : Fin n) (x : α), 0 < P.pmf x → Dist.condExp P (F.obs j.castSucc) (Z j) x = 0)
    {b : ℝ} (hb : 0 < b) (hbound : ∀ (j : Fin n) (x : α), 0 < P.pmf x → |Z j x| ≤ b)
    {Umax vmin η : ℝ} (hUmax_pos : 0 < Umax) (hvmin_pos : 0 < vmin) (hη : 1 ≤ η)
    (hU_le : ∀ x, 0 < P.pmf x →
      (∑ j : Fin n, Dist.condExp P (F.obs j.castSucc) (fun y => (Z j y) ^ 2) x) ≤ Umax) :
    let U : α → ℝ := fun x => ∑ j : Fin n, Dist.condExp P (F.obs j.castSucc) (fun y => (Z j y) ^ 2) x
    P.prob (fun x => Real.sqrt (4 * max (U x) vmin * η) + b * η / 3 ≤ |∑ j : Fin n, Z j x|) ≤
      2 * (peelCount Umax vmin : ℝ) * Real.exp (-η) := by
  intro U
  have hη_pos : 0 < η := by linarith
  by_cases hcase : Umax ≤ vmin
  · simp only [peelCount, hcase, ↓reduceIte, Nat.cast_one, mul_one]
    have hsub : ∀ x, 0 < P.pmf x →
        Real.sqrt (4 * max (U x) vmin * η) + b * η / 3 ≤ |∑ j : Fin n, Z j x| →
        Real.sqrt (2 * vmin * η) + b * η / 3 ≤ |∑ j : Fin n, Z j x| ∧ U x ≤ vmin := by
      intro x hx hge
      have hUv : U x ≤ vmin := (hU_le x hx).trans hcase
      have hsq : Real.sqrt (2 * vmin * η) ≤ Real.sqrt (4 * max (U x) vmin * η) := by
        apply Real.sqrt_le_sqrt
        have : vmin ≤ max (U x) vmin := le_max_right _ _
        nlinarith
      exact ⟨by linarith, hUv⟩
    exact (P.prob_mono_support hsub).trans (freedman_two_sided P F Z hmeas hmean hb hbound hvmin_pos hη_pos)
  · simp only [peelCount, hcase, ↓reduceIte]
    set L : ℕ := Nat.ceil (log2 (Umax / vmin)) + 1
    let v : Fin L → ℝ := fun l => (2 : ℝ) ^ l.1 * vmin
    have hv_pos : ∀ l : Fin L, 0 < v l := fun l => by dsimp [v]; positivity
    have htop : Umax ≤ (2 : ℝ) ^ (L - 1) * vmin := by
      have hgt : vmin < Umax := lt_of_not_ge hcase
      have hratio : 1 < Umax / vmin := (one_lt_div hvmin_pos).mpr hgt
      have hlog_pos : 0 < log2 (Umax / vmin) :=
        div_pos (Real.log_pos hratio) log_two_pos
      have hceil : log2 (Umax / vmin) ≤ ((L - 1 : ℕ) : ℝ) := by
        have hLm : L - 1 = Nat.ceil (log2 (Umax / vmin)) := Nat.add_sub_cancel _ 1
        rw [hLm]
        exact Nat.le_ceil _
      have hexp : Umax / vmin ≤ (2 : ℝ) ^ (L - 1) := by
        have h1 : Real.log (Umax / vmin) ≤ Real.log ((2 : ℝ) ^ (L - 1)) := by
          rw [Real.log_pow]
          have := (div_le_iff₀ log_two_pos).mp hceil
          linarith
        exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
      exact (div_le_iff₀ hvmin_pos).mp hexp
    have hcover : ∀ x, 0 < P.pmf x →
        Real.sqrt (4 * max (U x) vmin * η) + b * η / 3 ≤ |∑ j : Fin n, Z j x| →
        ∃ l ∈ Finset.univ, Real.sqrt (2 * v l * η) + b * η / 3 ≤ |∑ j : Fin n, Z j x| ∧ U x ≤ v l := by
      intro x hx hge
      have hU_top : U x ≤ (2 : ℝ) ^ (L - 1) * vmin := (hU_le x hx).trans htop
      have hex : ∃ k : ℕ, k < L ∧ U x ≤ (2 : ℝ) ^ k * vmin := ⟨L - 1, by dsimp [L]; omega, hU_top⟩
      let l₀ : ℕ := Nat.find hex
      have hl₀_spec := Nat.find_spec hex
      have hl₀_min : ∀ k < l₀, ¬ (k < L ∧ U x ≤ (2 : ℝ) ^ k * vmin) := fun k hk => Nat.find_min hex hk
      refine ⟨⟨l₀, hl₀_spec.1⟩, Finset.mem_univ _, ?_, hl₀_spec.2⟩
      have hvl_le : v ⟨l₀, hl₀_spec.1⟩ ≤ 2 * max (U x) vmin := by
        dsimp only [v]
        by_cases h0 : l₀ = 0
        · rw [h0, pow_zero, one_mul]
          have : vmin ≤ max (U x) vmin := le_max_right _ _
          linarith
        · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero h0
          have hr_lt_l0 : r < l₀ := by omega
          have hr_not := hl₀_min r hr_lt_l0
          have hr_lt_L : r < L := lt_trans hr_lt_l0 hl₀_spec.1
          have hgt : (2 : ℝ) ^ r * vmin < U x := lt_of_not_ge fun hle => hr_not ⟨hr_lt_L, hle⟩
          have hle_max : U x ≤ max (U x) vmin := le_max_left _ _
          rw [hr, pow_succ]
          linarith
      have hsq : Real.sqrt (2 * v ⟨l₀, hl₀_spec.1⟩ * η) ≤ Real.sqrt (4 * max (U x) vmin * η) := by
        apply Real.sqrt_le_sqrt
        nlinarith
      linarith
    calc P.prob (fun x => Real.sqrt (4 * max (U x) vmin * η) + b * η / 3 ≤ |∑ j : Fin n, Z j x|)
        ≤ P.prob (fun x => ∃ l ∈ (Finset.univ : Finset (Fin L)),
            Real.sqrt (2 * v l * η) + b * η / 3 ≤ |∑ j : Fin n, Z j x| ∧ U x ≤ v l) :=
          P.prob_mono_support hcover
      _ ≤ ∑ l : Fin L, P.prob (fun x =>
            Real.sqrt (2 * v l * η) + b * η / 3 ≤ |∑ j : Fin n, Z j x| ∧ U x ≤ v l) :=
          P.prob_exists_le Finset.univ _
      _ ≤ ∑ l : Fin L, 2 * Real.exp (-η) :=
          Finset.sum_le_sum fun l _ =>
            freedman_two_sided P F Z hmeas hmean hb hbound (hv_pos l) hη_pos
      _ = 2 * (L : ℝ) * Real.exp (-η) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring

-- Specialization of deterministic Freedman to i.i.d. bounded random variables (Two-Sided Bernstein)

lemma iid_prefix_condExp {α : Type*} [Fintype α] [DecidableEq α] (q : Dist α) {m : ℕ}
    (j : Fin m) (f : α → ℝ) (x : Fin m → α)
    (hpos : 0 < (Dist.iid q m).pmf x) :
    Dist.condExp (Dist.iid q m) (fun (y : Fin m → α) (i : Fin j.1) => y ⟨i.1, lt_trans i.2 j.2⟩)
      (fun y => f (y j)) x = q.exp f := by
  let π : (Fin m → α) → (Fin j.1 → α) := fun y i => y ⟨i.1, lt_trans i.2 j.2⟩
  -- Factor pmf into prefix (< j.1), coordinate j, and suffix (> j.1)
  let Pre := Fin j.1 → α
  let Suf := {i : Fin m // j.1 < i.1} → α
  let e : (Fin m → α) ≃ Pre × α × Suf :=
    { toFun := fun y => (fun i => y ⟨i.1, lt_trans i.2 j.2⟩, y j, fun i => y i.1)
      invFun := fun ⟨p, a, s⟩ k =>
        if h1 : k.1 < j.1 then p ⟨k.1, h1⟩
        else if h2 : j.1 < k.1 then s ⟨k, h2⟩
        else a
      left_inv := fun y => by
        funext k
        by_cases h1 : k.1 < j.1
        · simp [h1]
        · by_cases h2 : j.1 < k.1
          · simp [h1, h2]
          · have hk : k = j := Fin.ext (by omega)
            subst hk; simp
      right_inv := fun ⟨p, a, s⟩ => by
        refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ (funext fun i => ?_))
        · simp [i.2]
        · simp
        · have hnot : ¬ i.1.1 < j.1 := not_lt.mpr (le_of_lt i.2)
          simp [hnot, i.2] }
  have hpmf_e : ∀ (p : Pre) (a : α) (s : Suf),
      (Dist.iid q m).pmf (e.symm (p, a, s)) =
        (∏ i : Fin j.1, q.pmf (p i)) * q.pmf a * (∏ i : {i : Fin m // j.1 < i.1}, q.pmf (s i)) := by
    intro p a s
    simp only [Dist.iid, Dist.pi]
    have hpart : (Finset.univ : Finset (Fin m)) =
        (Finset.univ.filter (fun k : Fin m => k.1 < j.1)) ∪
        ({j} ∪ (Finset.univ.filter (fun k : Fin m => j.1 < k.1))) := by
      ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        Fin.ext_iff, true_and, true_iff]; omega
    have hdisj1 : Disjoint (Finset.univ.filter (fun k : Fin m => k.1 < j.1))
        ({j} ∪ (Finset.univ.filter (fun k : Fin m => j.1 < k.1))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1 : k.1 < j.1 := (Finset.mem_filter.mp hk1).2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Fin.ext_iff] at hk2
      omega
    have hdisj2 : Disjoint ({j} : Finset (Fin m)) (Finset.univ.filter (fun k : Fin m => j.1 < k.1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1 : k = j := Finset.mem_singleton.mp hk1
      have h2 : j.1 < k.1 := (Finset.mem_filter.mp hk2).2
      subst h1; omega
    rw [hpart, Finset.prod_union hdisj1, Finset.prod_union hdisj2, Finset.prod_singleton]
    have hP1 : ∏ k ∈ Finset.univ.filter (fun k : Fin m => k.1 < j.1), q.pmf (e.symm (p, a, s) k) =
        ∏ i : Fin j.1, q.pmf (p i) := by
      refine Finset.prod_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin j.1))
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ _ k₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.1, lt_trans i.2 j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        (fun k hk => by
          have hlt : k.1 < j.1 := (Finset.mem_filter.mp hk).2
          dsimp [e]; rw [dif_pos hlt])
    have hP2 : q.pmf (e.symm (p, a, s) j) = q.pmf a := by simp [e]
    have hP3 : ∏ k ∈ Finset.univ.filter (fun k : Fin m => j.1 < k.1), q.pmf (e.symm (p, a, s) k) =
        ∏ i : {i : Fin m // j.1 < i.1}, q.pmf (s i) := by
      refine Finset.prod_bij (fun k hk => (⟨k, (Finset.mem_filter.mp hk).2⟩ : {i : Fin m // j.1 < i.1}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        (fun k hk => by
          have hgt : j.1 < k.1 := (Finset.mem_filter.mp hk).2
          have hnot : ¬ k.1 < j.1 := not_lt.mpr (le_of_lt hgt)
          dsimp [e]; rw [dif_neg hnot, dif_pos hgt])
    rw [hP1, hP2, hP3, mul_assoc]
  have hsuf_sum : ∑ s : Suf, ∏ i : {i : Fin m // j.1 < i.1}, q.pmf (s i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : {i : Fin m // j.1 < i.1}) a => q.pmf a)]
    simp [q.sum_eq_one]
  let p₀ : Pre := π x
  have hfiber : ∀ g : (Fin m → α) → ℝ,
      ∑ y : Fin m → α with π y = p₀, g y =
        ∑ a : α, ∑ s : Suf, g (e.symm (p₀, a, s)) := by
    intro g
    conv_rhs => rw [← Fintype.sum_prod_type (f := fun p : α × Suf => g (e.symm (p₀, p.1, p.2)))]
    refine Finset.sum_bij (fun y hy => (y j, fun i => y i.1))
      (fun _ _ => Finset.mem_univ _)
      (fun y₁ hy₁ y₂ hy₂ heq => by
        have h1 : π y₁ = p₀ := (Finset.mem_filter.mp hy₁).2
        have h2 : π y₂ = p₀ := (Finset.mem_filter.mp hy₂).2
        have ha : y₁ j = y₂ j := congrArg Prod.fst heq
        have hs : (fun i : {i : Fin m // j.1 < i.1} => y₁ i.1) = fun i => y₂ i.1 :=
          congrArg Prod.snd heq
        funext k
        by_cases hk1 : k.1 < j.1
        · have := congrFun (h1.trans h2.symm) ⟨k.1, hk1⟩; exact this
        · by_cases hk2 : j.1 < k.1
          · exact congrFun hs ⟨k, hk2⟩
          · have hkj : k = j := Fin.ext (by omega)
            subst hkj; exact ha)
      (fun ⟨a, s⟩ _ => ⟨e.symm (p₀, a, s),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i => by
          dsimp only [π, e, Equiv.coe_fn_symm_mk]
          exact dif_pos i.2⟩,
        Prod.ext (by simp [e]) (funext fun i => by
          have hnot : ¬ i.1.1 < j.1 := not_lt.mpr (le_of_lt i.2)
          dsimp only [e, Equiv.coe_fn_symm_mk]
          rw [dif_neg hnot, dif_pos i.2])⟩)
      (fun y hy => by
        have h1 : π y = p₀ := (Finset.mem_filter.mp hy).2
        congr 1
        funext k
        by_cases hk1 : k.1 < j.1
        · have hk := congrFun h1 ⟨k.1, hk1⟩
          dsimp only [e, Equiv.coe_fn_symm_mk]
          rw [dif_pos hk1]
          exact hk
        · by_cases hk2 : j.1 < k.1
          · dsimp only [e, Equiv.coe_fn_symm_mk]
            rw [dif_neg hk1, dif_pos hk2]
          · have hkj : k = j := Fin.ext (by omega)
            subst hkj
            dsimp only [e, Equiv.coe_fn_symm_mk]
            rw [dif_neg (Nat.lt_irrefl _), dif_neg (Nat.lt_irrefl _)])
  have hmass : Dist.atomMass (Dist.iid q m) π p₀ = ∏ i : Fin j.1, q.pmf (p₀ i) := by
    unfold Dist.atomMass
    rw [hfiber]
    simp_rw [hpmf_e, ← Finset.mul_sum, hsuf_sum, mul_one, ← Finset.mul_sum, q.sum_eq_one, mul_one]
  have hnum : ∑ y : Fin m → α with π y = p₀, (Dist.iid q m).pmf y * f (y j) =
      (∏ i : Fin j.1, q.pmf (p₀ i)) * q.exp f := by
    rw [hfiber]
    have hterm : ∀ (a : α) (s : Suf),
        (Dist.iid q m).pmf (e.symm (p₀, a, s)) * f (e.symm (p₀, a, s) j) =
          (∏ i : Fin j.1, q.pmf (p₀ i)) * (q.pmf a * f a) *
            (∏ i : {i : Fin m // j.1 < i.1}, q.pmf (s i)) := by
      intro a s
      rw [hpmf_e]
      have hj : e.symm (p₀, a, s) j = a := by simp [e]
      rw [hj]; ring
    simp_rw [hterm, ← Finset.mul_sum, hsuf_sum, mul_one, ← Finset.mul_sum]
    rfl
  have hmass_pos : 0 < Dist.atomMass (Dist.iid q m) π p₀ := by
    have hle : (Dist.iid q m).pmf x ≤ Dist.atomMass (Dist.iid q m) π p₀ :=
      Finset.single_le_sum (fun y _ => (Dist.iid q m).nonneg y)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)
    linarith
  simp only [Dist.condExp]
  change (if Dist.atomMass (Dist.iid q m) π p₀ = 0 then 0
    else (∑ y : Fin m → α with π y = p₀, (Dist.iid q m).pmf y * f (y j)) /
      Dist.atomMass (Dist.iid q m) π p₀) = q.exp f
  rw [if_neg (ne_of_gt hmass_pos), hnum, hmass]
  have hne : (∏ i : Fin j.1, q.pmf (p₀ i)) ≠ 0 := by rw [← hmass]; exact ne_of_gt hmass_pos
  field_simp [hne]

lemma iid_bernstein {α : Type*} [Fintype α] [DecidableEq α] (q : Dist α) {m : ℕ} (hm : 1 ≤ m)
    (X : α → ℝ) {B : ℝ} (hB : 0 < B) (hX0 : ∀ a, 0 ≤ X a) (hXB : ∀ a, X a ≤ B)
    {η : ℝ} (hη : 0 < η) :
    (Dist.iid q m).prob (fun y =>
      Real.sqrt (2 * q.var X * η / (m : ℝ)) + B * η / (3 * (m : ℝ)) ≤
        |(∑ i : Fin m, X (y i)) / (m : ℝ) - q.exp X|) ≤ 2 * Real.exp (-η) := by
  let F : Dist.FiniteFiltration (Fin m → α) m :=
    { idx := fun k => Fin k.1 → α
      obs := fun k y i => y ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ k.2)⟩
      refine := fun j y₁ y₂ h => funext fun i => congrFun h ⟨i.1, Nat.lt_succ_of_lt i.2⟩ }
  let μ := q.exp X
  have hμ0 : 0 ≤ μ := q.exp_nonneg hX0
  have hμB : μ ≤ B := q.exp_le_const hXB
  let Z : Fin m → (Fin m → α) → ℝ := fun j y => X (y j) - μ
  have hmeas : ∀ j : Fin m, Dist.MeasurableOn (F.obs j.succ) (Z j) := by
    intro j y₁ y₂ h
    have hy : y₁ j = y₂ j := congrFun h ⟨j.1, Nat.lt_succ_self j.1⟩
    simp [Z, hy]
  have hmean : ∀ (j : Fin m) (y : Fin m → α), 0 < (Dist.iid q m).pmf y →
      Dist.condExp (Dist.iid q m) (F.obs j.castSucc) (Z j) y = 0 := by
    intro j y hy
    have h := iid_prefix_condExp q j (fun a => X a - μ) y hy
    rw [q.exp_sub, q.exp_const] at h
    simpa [F, Z, μ] using h
  have hbound : ∀ (j : Fin m) (y : Fin m → α), 0 < (Dist.iid q m).pmf y → |Z j y| ≤ B := by
    intro j y _
    rw [abs_le]
    exact ⟨by linarith [hX0 (y j), hμB], by linarith [hXB (y j), hμ0]⟩
  have hvar_eq : ∀ (j : Fin m) (y : Fin m → α), 0 < (Dist.iid q m).pmf y →
      Dist.condExp (Dist.iid q m) (F.obs j.castSucc) (fun z => (Z j z) ^ 2) y = q.var X := by
    intro j y hy
    simpa [F, Z, Dist.var, μ] using iid_prefix_condExp q j (fun a => (X a - μ) ^ 2) y hy
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  by_cases hv0 : q.var X = 0
  · -- Zero variance: X is constant equal to μ on the support of q
    have hconst : ∀ a, 0 < q.pmf a → X a = μ := by
      intro a ha
      have hsum : ∑ a' : α, q.pmf a' * (X a' - μ) ^ 2 = 0 := hv0
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ =>
        mul_nonneg (q.nonneg a') (sq_nonneg _)).mp hsum
      have h0 := hall a (Finset.mem_univ a)
      rcases mul_eq_zero.mp h0 with hp0 | hsq0
      · linarith
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hprob0 : (Dist.iid q m).prob (fun y =>
        Real.sqrt (2 * q.var X * η / (m : ℝ)) + B * η / (3 * (m : ℝ)) ≤
          |(∑ i : Fin m, X (y i)) / (m : ℝ) - μ|) = 0 := by
      classical
      refine Finset.sum_eq_zero fun y _ => ?_
      rcases eq_or_lt_of_le ((Dist.iid q m).nonneg y) with hy0 | hypos
      · simp [← hy0]
      · have hall : ∀ i : Fin m, X (y i) = μ := by
          intro i
          apply hconst (y i)
          by_contra hle
          have h0 : q.pmf (y i) = 0 := le_antisymm (not_lt.mp hle) (q.nonneg _)
          have hprod0 : (Dist.iid q m).pmf y = 0 := by
            simp only [Dist.iid, Dist.pi]
            exact Finset.prod_eq_zero (Finset.mem_univ i) h0
          linarith
        have hdiff : |(∑ i : Fin m, X (y i)) / (m : ℝ) - μ| = 0 := by
          simp [hall, Finset.sum_const, nsmul_eq_mul, ne_of_gt hm_pos]
        have hpos_lhs : 0 < Real.sqrt (2 * q.var X * η / (m : ℝ)) + B * η / (3 * (m : ℝ)) := by
          rw [hv0]; simp; positivity
        dsimp only
        rw [if_neg (by rw [hdiff]; exact not_le.mpr hpos_lhs)]
    rw [hprob0]
    positivity
  · have hv_pos : 0 < (m : ℝ) * q.var X :=
      mul_pos hm_pos (lt_of_le_of_ne (q.var_nonneg X) (Ne.symm hv0))
    have hfr := freedman_two_sided (Dist.iid q m) F Z hmeas hmean hB hbound hv_pos hη
    refine ((Dist.iid q m).prob_mono_support ?_).trans hfr
    intro y hy hge
    have hU : (∑ j : Fin m, Dist.condExp (Dist.iid q m) (F.obs j.castSucc) (fun z => (Z j z) ^ 2) y) =
        (m : ℝ) * q.var X := by
      simp [hvar_eq _ y hy, Finset.sum_const, nsmul_eq_mul]
    refine ⟨?_, le_of_eq hU⟩
    have hsumZ : ∑ j : Fin m, Z j y = (m : ℝ) * ((∑ i : Fin m, X (y i)) / (m : ℝ) - μ) := by
      simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [ne_of_gt hm_pos]
    rw [hsumZ, abs_mul, abs_of_pos hm_pos]
    have hsqrt : Real.sqrt (2 * ((m : ℝ) * q.var X) * η) =
        (m : ℝ) * Real.sqrt (2 * q.var X * η / (m : ℝ)) := by
      have hmsq : Real.sqrt ((m : ℝ) ^ 2) = (m : ℝ) := Real.sqrt_sq (le_of_lt hm_pos)
      calc Real.sqrt (2 * ((m : ℝ) * q.var X) * η)
          = Real.sqrt ((m : ℝ) ^ 2 * (2 * q.var X * η / (m : ℝ))) := by
            congr 1; field_simp [ne_of_gt hm_pos]
        _ = Real.sqrt ((m : ℝ) ^ 2) * Real.sqrt (2 * q.var X * η / (m : ℝ)) :=
            Real.sqrt_mul (sq_nonneg _) _
        _ = (m : ℝ) * Real.sqrt (2 * q.var X * η / (m : ℝ)) := by rw [hmsq]
    have hlin : B * η / 3 = (m : ℝ) * (B * η / (3 * (m : ℝ))) := by
      field_simp [ne_of_gt hm_pos]
    rw [hsqrt, hlin, ← mul_add]
    exact mul_le_mul_of_nonneg_left hge (le_of_lt hm_pos)

-- Section 6: Lemma 2.3 (Multiplicative Martingale Bounds)

lemma exp_log_two_mul_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp (Real.log 2 * y) ≤ 1 + y := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
    (by linarith : 0 ≤ 1 - y) hy0 (by ring : (1 - y) + y = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
  have hcomm : y * Real.log 2 = Real.log 2 * y := mul_comm _ _
  linarith [hcomm ▸ hconv]

lemma exp_neg_log_two_mul_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp (-Real.log 2 * y) ≤ 1 - y / 2 := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
    (by linarith : 0 ≤ 1 - y) hy0 (by ring : (1 - y) + y = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
  have hcomm : y * -Real.log 2 = -Real.log 2 * y := by ring
  linarith [hcomm ▸ hconv]

lemma lemma_2_3_upper {α : Type*} [Fintype α] (P : Dist α) {n : ℕ}
    (F : Dist.FiniteFiltration α n) (Y : Fin n → α → ℝ)
    (hmeas : ∀ j : Fin n, Dist.MeasurableOn (F.obs j.succ) (Y j))
    (hY0 : ∀ (j : Fin n) (x : α), 0 < P.pmf x → 0 ≤ Y j x)
    (hY1 : ∀ (j : Fin n) (x : α), 0 < P.pmf x → Y j x ≤ 1)
    {η : ℝ} (hη : 0 < η) :
    let ν : Fin n → α → ℝ := fun j => Dist.condExp P (F.obs j.castSucc) (Y j)
    P.prob (fun x => 2 * (∑ j : Fin n, ν j x) + 2 * η ≤ ∑ j : Fin n, Y j x) ≤ Real.exp (-η) := by
  intro ν
  let M : (m : ℕ) → m ≤ n → α → ℝ := fun m hm x =>
    Real.exp (∑ j : Fin m, (Real.log 2 * Y ⟨j.1, lt_of_lt_of_le j.2 hm⟩ x -
      ν ⟨j.1, lt_of_lt_of_le j.2 hm⟩ x))
  have hM_meas : ∀ (m : ℕ) (hm : m ≤ n), Dist.MeasurableOn (F.obs ⟨m, Nat.lt_succ_of_le hm⟩) (M m hm) := by
    intro m hm x₁ x₂ hobs
    dsimp [M]; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hY := F.measurable_of_le (j := (⟨j.1, lt_of_lt_of_le j.2 hm⟩ : Fin n).succ)
      (k := ⟨m, Nat.lt_succ_of_le hm⟩) (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt j.2))
      (hmeas ⟨j.1, lt_of_lt_of_le j.2 hm⟩) x₁ x₂ hobs
    have hν := F.measurable_of_le (j := (⟨j.1, lt_of_lt_of_le j.2 hm⟩ : Fin n).castSucc)
      (k := ⟨m, Nat.lt_succ_of_le hm⟩) (Fin.le_iff_val_le_val.mpr (le_of_lt j.2))
      (Dist.condExp_measurable P _ (Y ⟨j.1, lt_of_lt_of_le j.2 hm⟩)) x₁ x₂ hobs
    dsimp only [ν]; rw [hY, hν]
  have hM_le_one : ∀ (m : ℕ) (hm : m ≤ n), P.exp (M m hm) ≤ 1 := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : M 0 hm = fun _ => 1 := by funext x; simp [M]
      rw [h0, P.exp_const]
    | succ k ih =>
      intro hm
      let j₀ : Fin n := ⟨k, hm⟩
      have hsplit : M (k + 1) hm = fun x =>
          (M k (Nat.le_of_succ_le hm) x * Real.exp (-ν j₀ x)) * Real.exp (Real.log 2 * Y j₀ x) := by
        funext x; dsimp [M]
        rw [Fin.sum_univ_castSucc, ← Real.exp_add, ← Real.exp_add]
        congr 1
        have h1 : ∀ j : Fin k, (⟨j.castSucc.1, lt_of_lt_of_le j.castSucc.2 hm⟩ : Fin n) =
            ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩ := fun _ => rfl
        have h2 : (⟨(Fin.last k).1, lt_of_lt_of_le (Fin.last k).2 hm⟩ : Fin n) = j₀ := rfl
        simp_rw [h1, h2]; ring
      rw [hsplit]
      have hg_meas : Dist.MeasurableOn (F.obs j₀.castSucc)
          (fun x => M k (Nat.le_of_succ_le hm) x * Real.exp (-ν j₀ x)) := by
        intro x₁ x₂ hobs
        dsimp only [ν]
        rw [hM_meas k (Nat.le_of_succ_le hm) x₁ x₂ hobs,
          Dist.condExp_measurable P _ (Y j₀) x₁ x₂ hobs]
      rw [← Dist.exp_mul_condExp P (F.obs j₀.castSucc) hg_meas]
      have hstep : P.exp (fun x => (M k (Nat.le_of_succ_le hm) x * Real.exp (-ν j₀ x)) *
          Dist.condExp P (F.obs j₀.castSucc) (fun y => Real.exp (Real.log 2 * Y j₀ y)) x) ≤
          P.exp (M k (Nat.le_of_succ_le hm)) := by
        apply P.exp_mono_support
        intro x hxpos
        have hatom : 0 < Dist.atomMass P (F.obs j₀.castSucc) (F.obs j₀.castSucc x) := by
          have hle : P.pmf x ≤ Dist.atomMass P (F.obs j₀.castSucc) (F.obs j₀.castSucc x) :=
            Finset.single_le_sum (fun y _ => P.nonneg y)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)
          linarith
        have hce : Dist.condExp P (F.obs j₀.castSucc) (fun y => Real.exp (Real.log 2 * Y j₀ y)) x ≤
            Real.exp (ν j₀ x) := by
          have h1 := Dist.condExp_mono_support P (F.obs j₀.castSucc)
            (fun y hy => exp_log_two_mul_le (hY0 j₀ y hy) (hY1 j₀ y hy)) x
          rw [Dist.condExp_add, Dist.condExp_const P _ 1 x hatom] at h1
          exact h1.trans (by linarith [Real.add_one_le_exp (ν j₀ x)])
        have hfac : 0 ≤ M k (Nat.le_of_succ_le hm) x * Real.exp (-ν j₀ x) := by
          dsimp [M]; positivity
        calc (M k (Nat.le_of_succ_le hm) x * Real.exp (-ν j₀ x)) *
                Dist.condExp P (F.obs j₀.castSucc) (fun y => Real.exp (Real.log 2 * Y j₀ y)) x
            ≤ (M k (Nat.le_of_succ_le hm) x * Real.exp (-ν j₀ x)) * Real.exp (ν j₀ x) :=
              mul_le_mul_of_nonneg_left hce hfac
          _ = M k (Nat.le_of_succ_le hm) x := by rw [mul_assoc, ← Real.exp_add]; simp
      exact hstep.trans (ih (Nat.le_of_succ_le hm))
  have hinc : ∀ x, 0 < P.pmf x →
      2 * (∑ j : Fin n, ν j x) + 2 * η ≤ ∑ j : Fin n, Y j x →
      Real.exp η ≤ M n (le_refl n) x := by
    intro x hx hge
    dsimp [M]
    apply Real.exp_le_exp.mpr
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hν_nonneg : 0 ≤ ∑ j : Fin n, ν j x :=
      Finset.sum_nonneg fun j _ => by
        have h0 : Dist.condExp P (F.obs j.castSucc) (fun _ => 0) x = 0 := by simp [Dist.condExp]
        rw [← h0]; exact Dist.condExp_mono_support P _ (hY0 j) x
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [log_two_gt_two_thirds]
    have hYsum_nonneg : 0 ≤ ∑ j : Fin n, Y j x := Finset.sum_nonneg fun j _ => hY0 j x hx
    nlinarith
  calc P.prob (fun x => 2 * (∑ j : Fin n, ν j x) + 2 * η ≤ ∑ j : Fin n, Y j x)
      ≤ P.prob (fun x => Real.exp η ≤ M n (le_refl n) x) := P.prob_mono_support hinc
    _ ≤ P.exp (M n (le_refl n)) / Real.exp η :=
        P.markov (fun x => le_of_lt (Real.exp_pos _)) (Real.exp_pos η)
    _ ≤ 1 / Real.exp η := div_le_div_of_nonneg_right (hM_le_one n (le_refl n)) (le_of_lt (Real.exp_pos η))
    _ = Real.exp (-η) := by rw [one_div, Real.exp_neg]

lemma lemma_2_3_lower {α : Type*} [Fintype α] (P : Dist α) {n : ℕ}
    (F : Dist.FiniteFiltration α n) (Y : Fin n → α → ℝ)
    (hmeas : ∀ j : Fin n, Dist.MeasurableOn (F.obs j.succ) (Y j))
    (hY0 : ∀ (j : Fin n) (x : α), 0 < P.pmf x → 0 ≤ Y j x)
    (hY1 : ∀ (j : Fin n) (x : α), 0 < P.pmf x → Y j x ≤ 1)
    {η : ℝ} (_hη : 0 < η) :
    let ν : Fin n → α → ℝ := fun j => Dist.condExp P (F.obs j.castSucc) (Y j)
    P.prob (fun x => 2 * (∑ j : Fin n, Y j x) + 2 * η ≤ ∑ j : Fin n, ν j x) ≤ Real.exp (-η) := by
  intro ν
  let W : (m : ℕ) → m ≤ n → α → ℝ := fun m hm x =>
    Real.exp (∑ j : Fin m, (ν ⟨j.1, lt_of_lt_of_le j.2 hm⟩ x / 2 -
      Real.log 2 * Y ⟨j.1, lt_of_lt_of_le j.2 hm⟩ x))
  have hW_meas : ∀ (m : ℕ) (hm : m ≤ n), Dist.MeasurableOn (F.obs ⟨m, Nat.lt_succ_of_le hm⟩) (W m hm) := by
    intro m hm x₁ x₂ hobs
    dsimp [W]; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hY := F.measurable_of_le (j := (⟨j.1, lt_of_lt_of_le j.2 hm⟩ : Fin n).succ)
      (k := ⟨m, Nat.lt_succ_of_le hm⟩) (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt j.2))
      (hmeas ⟨j.1, lt_of_lt_of_le j.2 hm⟩) x₁ x₂ hobs
    have hν := F.measurable_of_le (j := (⟨j.1, lt_of_lt_of_le j.2 hm⟩ : Fin n).castSucc)
      (k := ⟨m, Nat.lt_succ_of_le hm⟩) (Fin.le_iff_val_le_val.mpr (le_of_lt j.2))
      (Dist.condExp_measurable P _ (Y ⟨j.1, lt_of_lt_of_le j.2 hm⟩)) x₁ x₂ hobs
    dsimp only [ν]; rw [hY, hν]
  have hW_le_one : ∀ (m : ℕ) (hm : m ≤ n), P.exp (W m hm) ≤ 1 := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : W 0 hm = fun _ => 1 := by funext x; simp [W]
      rw [h0, P.exp_const]
    | succ k ih =>
      intro hm
      let j₀ : Fin n := ⟨k, hm⟩
      have hsplit : W (k + 1) hm = fun x =>
          (W k (Nat.le_of_succ_le hm) x * Real.exp (ν j₀ x / 2)) * Real.exp (-Real.log 2 * Y j₀ x) := by
        funext x; dsimp [W]
        rw [Fin.sum_univ_castSucc, ← Real.exp_add, ← Real.exp_add]
        congr 1
        have h1 : ∀ j : Fin k, (⟨j.castSucc.1, lt_of_lt_of_le j.castSucc.2 hm⟩ : Fin n) =
            ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩ := fun _ => rfl
        have h2 : (⟨(Fin.last k).1, lt_of_lt_of_le (Fin.last k).2 hm⟩ : Fin n) = j₀ := rfl
        simp_rw [h1, h2]; ring
      rw [hsplit]
      have hg_meas : Dist.MeasurableOn (F.obs j₀.castSucc)
          (fun x => W k (Nat.le_of_succ_le hm) x * Real.exp (ν j₀ x / 2)) := by
        intro x₁ x₂ hobs
        dsimp only [ν]
        rw [hW_meas k (Nat.le_of_succ_le hm) x₁ x₂ hobs,
          Dist.condExp_measurable P _ (Y j₀) x₁ x₂ hobs]
      rw [← Dist.exp_mul_condExp P (F.obs j₀.castSucc) hg_meas]
      have hstep : P.exp (fun x => (W k (Nat.le_of_succ_le hm) x * Real.exp (ν j₀ x / 2)) *
          Dist.condExp P (F.obs j₀.castSucc) (fun y => Real.exp (-Real.log 2 * Y j₀ y)) x) ≤
          P.exp (W k (Nat.le_of_succ_le hm)) := by
        apply P.exp_mono_support
        intro x hxpos
        have hatom : 0 < Dist.atomMass P (F.obs j₀.castSucc) (F.obs j₀.castSucc x) := by
          have hle : P.pmf x ≤ Dist.atomMass P (F.obs j₀.castSucc) (F.obs j₀.castSucc x) :=
            Finset.single_le_sum (fun y _ => P.nonneg y)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)
          linarith
        have hce : Dist.condExp P (F.obs j₀.castSucc) (fun y => Real.exp (-Real.log 2 * Y j₀ y)) x ≤
            Real.exp (-ν j₀ x / 2) := by
          have h1 := Dist.condExp_mono_support P (F.obs j₀.castSucc)
            (fun y hy => exp_neg_log_two_mul_le (hY0 j₀ y hy) (hY1 j₀ y hy)) x
          have hrew : (fun y => 1 - Y j₀ y / 2) = fun y => 1 + (-(1 / 2 : ℝ)) * Y j₀ y := by
            funext y; ring
          rw [hrew, Dist.condExp_add, Dist.condExp_const P _ 1 x hatom,
            Dist.condExp_const_mul] at h1
          exact h1.trans (by linarith [Real.add_one_le_exp (-ν j₀ x / 2)])
        have hfac : 0 ≤ W k (Nat.le_of_succ_le hm) x * Real.exp (ν j₀ x / 2) := by
          dsimp [W]; positivity
        calc (W k (Nat.le_of_succ_le hm) x * Real.exp (ν j₀ x / 2)) *
                Dist.condExp P (F.obs j₀.castSucc) (fun y => Real.exp (-Real.log 2 * Y j₀ y)) x
            ≤ (W k (Nat.le_of_succ_le hm) x * Real.exp (ν j₀ x / 2)) * Real.exp (-ν j₀ x / 2) :=
              mul_le_mul_of_nonneg_left hce hfac
          _ = W k (Nat.le_of_succ_le hm) x := by
              rw [mul_assoc, ← Real.exp_add]
              have : ν j₀ x / 2 + -ν j₀ x / 2 = 0 := by ring
              rw [this, Real.exp_zero, mul_one]
      exact hstep.trans (ih (Nat.le_of_succ_le hm))
  have hinc : ∀ x, 0 < P.pmf x →
      2 * (∑ j : Fin n, Y j x) + 2 * η ≤ ∑ j : Fin n, ν j x →
      Real.exp η ≤ W n (le_refl n) x := by
    intro x hx hge
    dsimp [W]
    apply Real.exp_le_exp.mpr
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hdiv_sum : ∑ j : Fin n, ν j x / 2 = (∑ j : Fin n, ν j x) / 2 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hdiv_sum]
    have hlog2 : Real.log 2 < 1 := by linarith [log_two_lt_three_fourths]
    have hYsum_nonneg : 0 ≤ ∑ j : Fin n, Y j x := Finset.sum_nonneg fun j _ => hY0 j x hx
    nlinarith
  calc P.prob (fun x => 2 * (∑ j : Fin n, Y j x) + 2 * η ≤ ∑ j : Fin n, ν j x)
      ≤ P.prob (fun x => Real.exp η ≤ W n (le_refl n) x) := P.prob_mono_support hinc
    _ ≤ P.exp (W n (le_refl n)) / Real.exp η :=
        P.markov (fun x => le_of_lt (Real.exp_pos _)) (Real.exp_pos η)
    _ ≤ 1 / Real.exp η := div_le_div_of_nonneg_right (hW_le_one n (le_refl n)) (le_of_lt (Real.exp_pos η))
    _ = Real.exp (-η) := by rw [one_div, Real.exp_neg]

-- Section 7: Lemma 2.4 (Monotone Bernstein Pessimistic Operator & Empirical Bernstein)

def bernsteinOp {S : ℕ} (H : ℝ) (a : ℝ) (p : Dist (Fin S)) (V : Fin S → ℝ) : ℝ :=
  p.exp V - Real.sqrt (a * p.var V + a ^ 2 * H ^ 2)

lemma lemma_2_4_monotone {S : ℕ} {H a : ℝ} (hH : 1 ≤ H) (ha : 0 < a) (p : Dist (Fin S))
    {V W : Fin S → ℝ}
    (hV : ∀ s, 0 ≤ V s ∧ V s ≤ H) (hW : ∀ s, 0 ≤ W s ∧ W s ≤ H)
    (hVW : ∀ s, V s ≤ W s) :
    bernsteinOp H a p V ≤ bernsteinOp H a p W := by
  let Δ : Fin S → ℝ := fun s => W s - V s
  have hΔ_nonneg : ∀ s, 0 ≤ Δ s := fun s => sub_nonneg.mpr (hVW s)
  let Vt : ℝ → Fin S → ℝ := fun t s => V s + t * Δ s
  let φ : ℝ → ℝ := fun t => bernsteinOp H a p (Vt t)
  let μt : ℝ → ℝ := fun t => p.exp (Vt t)
  let vt : ℝ → ℝ := fun t => p.var (Vt t)
  let dt : ℝ → ℝ := fun t => a * vt t + a ^ 2 * H ^ 2
  have hμ_deriv : ∀ t, HasDerivAt μt (p.exp Δ) t := by
    intro t
    have hrew : μt = fun r => p.exp V + r * p.exp Δ := by
      funext r
      simp only [μt, Vt, Dist.exp, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hrew]
    have h := ((hasDerivAt_id t).mul_const (p.exp Δ)).const_add (p.exp V)
    convert h using 1; ring
  have hv_deriv : ∀ t, HasDerivAt vt (2 * ∑ s : Fin S, p.pmf s * (Vt t s - μt t) * Δ s) t := by
    intro t
    have hterm : ∀ s : Fin S,
        HasDerivAt (fun r => p.pmf s * (Vt r s - μt r) ^ 2)
          (2 * (p.pmf s * (Vt t s - μt t) * (Δ s - p.exp Δ))) t := by
      intro s
      have h1 : HasDerivAt (fun r => Vt r s) (Δ s) t := by
        have h := ((hasDerivAt_id t).mul_const (Δ s)).const_add (V s)
        convert h using 1; ring
      have h2 : HasDerivAt (fun r => Vt r s - μt r) (Δ s - p.exp Δ) t := h1.sub (hμ_deriv t)
      have h3 := (h2.pow 2).const_mul (p.pmf s)
      convert h3 using 1; ring
    have hsum := HasDerivAt.sum (u := Finset.univ) fun s _ => hterm s
    have hcancel : ∑ s : Fin S, 2 * (p.pmf s * (Vt t s - μt t) * (Δ s - p.exp Δ)) =
        2 * ∑ s : Fin S, p.pmf s * (Vt t s - μt t) * Δ s := by
      have hzero : ∑ s : Fin S, p.pmf s * (Vt t s - μt t) = 0 := by
        have := p.exp_sub (Vt t) (fun _ => μt t)
        rw [p.exp_const] at this
        simpa [Dist.exp, μt] using this
      calc ∑ s : Fin S, 2 * (p.pmf s * (Vt t s - μt t) * (Δ s - p.exp Δ))
          = 2 * ∑ s : Fin S, p.pmf s * (Vt t s - μt t) * Δ s -
              2 * p.exp Δ * ∑ s : Fin S, p.pmf s * (Vt t s - μt t) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun s _ => by ring
        _ = 2 * ∑ s : Fin S, p.pmf s * (Vt t s - μt t) * Δ s := by rw [hzero]; ring
    rw [hcancel] at hsum
    have hfn : (∑ i : Fin S, fun r => p.pmf i * (Vt r i - μt r) ^ 2) = vt := by
      funext r
      rw [Finset.sum_apply]
      rfl
    rwa [hfn] at hsum
  have hd_pos : ∀ t, 0 < dt t := fun t => by
    dsimp [dt]
    have h1 : 0 ≤ a * vt t := mul_nonneg (le_of_lt ha) (p.var_nonneg _)
    have h2 : 0 < a ^ 2 * H ^ 2 := by positivity
    linarith
  let φ' : ℝ → ℝ := fun t =>
    ∑ s : Fin S, p.pmf s * Δ s * (1 - a * (Vt t s - μt t) / Real.sqrt (dt t))
  have hφ_deriv : ∀ t, HasDerivAt φ (φ' t) t := by
    intro t
    have hd_deriv : HasDerivAt dt (a * (2 * ∑ s : Fin S, p.pmf s * (Vt t s - μt t) * Δ s)) t :=
      ((hv_deriv t).const_mul a).add_const (a ^ 2 * H ^ 2)
    have hsqrt_deriv := hd_deriv.sqrt (ne_of_gt (hd_pos t))
    have hsub := (hμ_deriv t).sub hsqrt_deriv
    convert hsub using 1
    have hsq_ne : Real.sqrt (dt t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hd_pos t))
    dsimp [φ', Dist.exp]
    have hsplit : ∑ s : Fin S, p.pmf s * Δ s * (1 - a * (Vt t s - μt t) / Real.sqrt (dt t)) =
        ∑ s : Fin S, p.pmf s * Δ s -
          (a * ∑ s : Fin S, p.pmf s * (Vt t s - μt t) * Δ s) / Real.sqrt (dt t) := by
      rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit]
    field_simp [hsq_ne]
  have hφ'_nonneg : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ φ' t := by
    intro t ht
    refine Finset.sum_nonneg fun s _ => ?_
    have hVt0 : ∀ s', 0 ≤ Vt t s' := fun s' => by
      dsimp [Vt, Δ]; nlinarith [ht.1, ht.2, (hV s').1, (hW s').1]
    have hVtH : ∀ s', Vt t s' ≤ H := fun s' => by
      dsimp [Vt, Δ]; nlinarith [ht.1, ht.2, (hV s').2, (hW s').2]
    have hμ0 : 0 ≤ μt t := p.exp_nonneg hVt0
    have hdiff_le : Vt t s - μt t ≤ H := by linarith [hVtH s]
    have hsqrt_ge : a * H ≤ Real.sqrt (dt t) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ a * H)]
      apply Real.sqrt_le_sqrt
      dsimp [dt]
      have : 0 ≤ a * vt t := mul_nonneg (le_of_lt ha) (p.var_nonneg _)
      nlinarith
    have hnum_le : a * (Vt t s - μt t) ≤ Real.sqrt (dt t) := by
      have : a * (Vt t s - μt t) ≤ a * H := mul_le_mul_of_nonneg_left hdiff_le (le_of_lt ha)
      linarith
    have hfrac_le : a * (Vt t s - μt t) / Real.sqrt (dt t) ≤ 1 :=
      (div_le_one (Real.sqrt_pos.mpr (hd_pos t))).mpr hnum_le
    exact mul_nonneg (mul_nonneg (p.nonneg s) (hΔ_nonneg s)) (by linarith)
  have hle := le_of_hasDerivAt_nonneg (by norm_num : (0 : ℝ) ≤ 1) (fun t _ => hφ_deriv t) hφ'_nonneg
  have h0 : φ 0 = bernsteinOp H a p V := by
    dsimp [φ, Vt]; congr 1; funext s; ring
  have h1 : φ 1 = bernsteinOp H a p W := by
    dsimp [φ, Vt, Δ]; congr 1; funext s; ring
  linarith

def empDist {S m : ℕ} (hm : 1 ≤ m) (y : Fin m → Fin S) : Dist (Fin S) where
  pmf s := ((Finset.univ.filter (fun i : Fin m => y i = s)).card : ℝ) / (m : ℝ)
  nonneg s := by positivity
  sum_eq_one := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    have hcard : ∑ s : Fin S, (Finset.univ.filter (fun i : Fin m => y i = s)).card = m := by
      have h := Finset.card_eq_sum_card_fiberwise (f := y) (s := Finset.univ) (t := Finset.univ)
        (fun i _ => Finset.mem_univ (y i))
      simpa using h.symm
    have hcast : ∑ s : Fin S, ((Finset.univ.filter (fun i : Fin m => y i = s)).card : ℝ) = (m : ℝ) := by
      rw [← Nat.cast_sum, hcard]
    rw [hcast, mul_inv_cancel₀ (by positivity)]

lemma empDist_exp {S m : ℕ} (hm : 1 ≤ m) (y : Fin m → Fin S) (V : Fin S → ℝ) :
    (empDist hm y).exp V = (∑ i : Fin m, V (y i)) / (m : ℝ) := by
  simp only [Dist.exp, empDist]
  have h1 : ∑ s : Fin S, ((Finset.univ.filter (fun i : Fin m => y i = s)).card : ℝ) / (m : ℝ) * V s =
      (∑ s : Fin S, ∑ i : Fin m with y i = s, V (y i)) / (m : ℝ) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hc : ∑ i : Fin m with y i = s, V (y i) =
        ((Finset.univ.filter (fun i : Fin m => y i = s)).card : ℝ) * V s := by
      calc ∑ i : Fin m with y i = s, V (y i)
          = ∑ _i : Fin m with y _i = s, V s :=
            Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
        _ = ((Finset.univ.filter (fun i : Fin m => y i = s)).card : ℝ) * V s := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hc]; ring
  rw [h1]
  congr 1
  exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (y i)) (fun i => V (y i))

def empBernsteinBonus {S : ℕ} (H : ℝ) (qtilde : Dist (Fin S)) (m : ℕ) (η : ℝ) (V : Fin S → ℝ) : ℝ :=
  let a := 8 * η / (m : ℝ)
  Real.sqrt (a * qtilde.var V + a ^ 2 * H ^ 2) + 2 * a * H

private lemma emp_bernstein_algebra {xbar μ σ2 zbar vhat H m η : ℝ}
    (hm : 0 < m) (hH : 1 ≤ H) (hη : 1 ≤ η) (hσ2 : 0 ≤ σ2) (_hvhat : 0 ≤ vhat)
    (hx_rng : |xbar - μ| ≤ H)
    (hvar_id : vhat = zbar - (xbar - μ) ^ 2)
    (hX : |xbar - μ| ≤ Real.sqrt (2 * σ2 * η / m) + H * η / (3 * m))
    (hZ : |zbar - σ2| ≤ Real.sqrt (2 * (H ^ 2 * σ2) * η / m) + H ^ 2 * η / (3 * m)) :
    let a := 8 * η / m
    let b := Real.sqrt (a * vhat + a ^ 2 * H ^ 2) + 2 * a * H
    |xbar - μ| ≤ b ∧ b ≤ Real.sqrt (12 * η / m * σ2) + 25 * H * η / m := by
  intro a b
  have hH_pos : 0 < H := by linarith
  have hη_pos : 0 < η := by linarith
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hamgm : Real.sqrt (2 * (H ^ 2 * σ2) * η / m) ≤ σ2 / 2 + H ^ 2 * η / m := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ σ2 / 2 + H ^ 2 * η / m)]
    apply Real.sqrt_le_sqrt
    have hsq : 0 ≤ (σ2 / 2 - H ^ 2 * η / m) ^ 2 := sq_nonneg _
    have hexp : (σ2 / 2 + H ^ 2 * η / m) ^ 2 - 2 * (H ^ 2 * σ2) * η / m =
        (σ2 / 2 - H ^ 2 * η / m) ^ 2 := by ring
    linarith
  have hZ_est : |zbar - σ2| ≤ σ2 / 2 + 4 * H ^ 2 * η / (3 * m) := by
    have hsum43 : H ^ 2 * η / m + H ^ 2 * η / (3 * m) = 4 * H ^ 2 * η / (3 * m) := by ring
    linarith
  constructor
  · by_cases hm16 : m < 16 * η
    · have h1 : 1 ≤ 16 * η / m := (one_le_div hm).mpr (le_of_lt hm16)
      have h2 : 2 * a * H = (16 * η / m) * H := by dsimp [a]; ring
      have h2aH : H ≤ 2 * a * H := by rw [h2]; nlinarith
      dsimp [b]
      linarith [Real.sqrt_nonneg (a * vhat + a ^ 2 * H ^ 2)]
    · push_neg at hm16
      have hXsq : (xbar - μ) ^ 2 ≤ 4 * σ2 * η / m + 2 * H ^ 2 * η ^ 2 / (9 * m ^ 2) := by
        have hsq1 : (xbar - μ) ^ 2 ≤ (Real.sqrt (2 * σ2 * η / m) + H * η / (3 * m)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hX 2
        have hsq2 : (Real.sqrt (2 * σ2 * η / m) + H * η / (3 * m)) ^ 2 ≤
            2 * (Real.sqrt (2 * σ2 * η / m)) ^ 2 + 2 * (H * η / (3 * m)) ^ 2 := by
          have hd := sq_nonneg (Real.sqrt (2 * σ2 * η / m) - H * η / (3 * m))
          linarith
        rw [Real.sq_sqrt (by positivity)] at hsq2
        have hsimp : 2 * (2 * σ2 * η / m) + 2 * (H * η / (3 * m)) ^ 2 =
            4 * σ2 * η / m + 2 * H ^ 2 * η ^ 2 / (9 * m ^ 2) := by ring
        linarith
      have hterm1 : 4 * σ2 * η / m ≤ σ2 / 4 := by
        rw [div_le_iff₀ hm]; nlinarith
      have hterm2 : 2 * H ^ 2 * η ^ 2 / (9 * m ^ 2) ≤ H ^ 2 * η / (72 * m) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hfac1 : 2 * H ^ 2 * η ^ 2 * (72 * m) = (H ^ 2 * η * m) * (144 * η) := by ring
        have hfac2 : H ^ 2 * η * (9 * m ^ 2) = (H ^ 2 * η * m) * (9 * m) := by ring
        rw [hfac1, hfac2]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hZ_lo : σ2 - (σ2 / 2 + 4 * H ^ 2 * η / (3 * m)) ≤ zbar :=
        by linarith [(abs_le.mp hZ_est).1]
      have hfrac : 4 * H ^ 2 * η / (3 * m) + H ^ 2 * η / (72 * m) ≤ 3 * H ^ 2 * η / (2 * m) := by
        have hdiff : 3 * H ^ 2 * η / (2 * m) -
            (4 * H ^ 2 * η / (3 * m) + H ^ 2 * η / (72 * m)) = 11 * H ^ 2 * η / (72 * m) := by ring
        have hpos11 : 0 ≤ 11 * H ^ 2 * η / (72 * m) := by positivity
        linarith
      have hσ_le : σ2 ≤ 4 * vhat + 6 * H ^ 2 * η / m := by
        have h6 : 4 * (3 * H ^ 2 * η / (2 * m)) = 6 * H ^ 2 * η / m := by ring
        linarith
      have hsq_le : Real.sqrt (2 * σ2 * η / m) ≤ Real.sqrt (a * vhat + a ^ 2 * H ^ 2) := by
        apply Real.sqrt_le_sqrt
        have h1 : 2 * σ2 * η / m ≤ 2 * (4 * vhat + 6 * H ^ 2 * η / m) * η / m := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hm)
          nlinarith
        have h2 : 2 * (4 * vhat + 6 * H ^ 2 * η / m) * η / m =
            a * vhat + 12 * H ^ 2 * η ^ 2 / m ^ 2 := by dsimp [a]; ring
        have h3 : 12 * H ^ 2 * η ^ 2 / m ^ 2 ≤ a ^ 2 * H ^ 2 := by
          have ha2 : a ^ 2 * H ^ 2 = 64 * H ^ 2 * η ^ 2 / m ^ 2 := by dsimp [a]; ring
          have hsub52 : 64 * H ^ 2 * η ^ 2 / m ^ 2 - 12 * H ^ 2 * η ^ 2 / m ^ 2 =
              52 * H ^ 2 * η ^ 2 / m ^ 2 := by ring
          have hpos52 : 0 ≤ 52 * H ^ 2 * η ^ 2 / m ^ 2 := by positivity
          linarith
        linarith
      have hlin_le : H * η / (3 * m) ≤ 2 * a * H := by
        have h16 : 2 * a * H = 16 * H * η / m := by dsimp [a]; ring
        have h47 : 16 * H * η / m - H * η / (3 * m) = 47 * H * η / (3 * m) := by ring
        have hpos47 : 0 ≤ 47 * H * η / (3 * m) := by positivity
        linarith
      dsimp [b]
      linarith
  · have hvar_up : vhat ≤ 3 / 2 * σ2 + 4 * H ^ 2 * η / (3 * m) := by
      have hZ_hi : zbar ≤ σ2 + (σ2 / 2 + 4 * H ^ 2 * η / (3 * m)) :=
        by linarith [(abs_le.mp hZ_est).2]
      have hsq0 : 0 ≤ (xbar - μ) ^ 2 := sq_nonneg _
      linarith
    have hinside : a * vhat + a ^ 2 * H ^ 2 ≤ 12 * η / m * σ2 + 81 * (H * η / m) ^ 2 := by
      have h1 : a * vhat ≤ a * (3 / 2 * σ2 + 4 * H ^ 2 * η / (3 * m)) :=
        mul_le_mul_of_nonneg_left hvar_up (le_of_lt ha_pos)
      have h2 : a * (3 / 2 * σ2 + 4 * H ^ 2 * η / (3 * m)) + a ^ 2 * H ^ 2 =
          12 * η / m * σ2 + (224 / 3) * (H * η / m) ^ 2 := by dsimp [a]; ring
      have h3 : (224 / 3 : ℝ) * (H * η / m) ^ 2 ≤ 81 * (H * η / m) ^ 2 := by
        nlinarith [sq_nonneg (H * η / m)]
      linarith
    have hsqrt_le : Real.sqrt (a * vhat + a ^ 2 * H ^ 2) ≤
        Real.sqrt (12 * η / m * σ2) + 9 * (H * η / m) := by
      calc Real.sqrt (a * vhat + a ^ 2 * H ^ 2)
          ≤ Real.sqrt (12 * η / m * σ2 + 81 * (H * η / m) ^ 2) := Real.sqrt_le_sqrt hinside
        _ ≤ Real.sqrt (12 * η / m * σ2) + Real.sqrt (81 * (H * η / m) ^ 2) :=
            sqrt_add_le (by positivity) (by positivity)
        _ = Real.sqrt (12 * η / m * σ2) + 9 * (H * η / m) := by
            congr 1
            have hrew : 81 * (H * η / m) ^ 2 = (9 * (H * η / m)) ^ 2 := by ring
            rw [hrew, Real.sqrt_sq (by positivity)]
    have h2a : 2 * a * H = 16 * (H * η / m) := by dsimp [a]; ring
    have h25 : 9 * (H * η / m) + 16 * (H * η / m) = 25 * H * η / m := by ring
    dsimp [b]
    linarith

lemma lemma_2_4_empirical_bernstein {S m : ℕ} (hm : 1 ≤ m) {H : ℝ} (hH : 1 ≤ H)
    (q : Dist (Fin S)) (V : Fin S → ℝ) (hV : ∀ s, 0 ≤ V s ∧ V s ≤ H)
    {η : ℝ} (hη : 1 ≤ η) :
    (Dist.iid q m).prob (fun y =>
      |(empDist hm y).exp V - q.exp V| ≤ empBernsteinBonus H (empDist hm y) m η V ∧
      empBernsteinBonus H (empDist hm y) m η V ≤
        Real.sqrt (12 * η / (m : ℝ) * q.var V) + 25 * H * η / (m : ℝ)) ≥
      1 - 4 * Real.exp (-η) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hH_pos : 0 < H := by linarith
  have hη_pos : 0 < η := by linarith
  let μV := q.exp V
  let σ2 := q.var V
  have hσ2_nonneg : 0 ≤ σ2 := q.var_nonneg V
  have hμV0 : 0 ≤ μV := q.exp_nonneg fun s => (hV s).1
  have hμVH : μV ≤ H := q.exp_le_const fun s => (hV s).2
  let Z : Fin S → ℝ := fun s => (V s - μV) ^ 2
  have hZ0 : ∀ s, 0 ≤ Z s := fun s => sq_nonneg _
  have hZH2 : ∀ s, Z s ≤ H ^ 2 := fun s => by
    dsimp [Z]
    have h1 : -(H : ℝ) ≤ V s - μV := by linarith [(hV s).1, hμVH]
    have h2 : V s - μV ≤ H := by linarith [(hV s).2, hμV0]
    nlinarith
  have hZ_exp : q.exp Z = σ2 := rfl
  have hZ_var : q.var Z ≤ H ^ 2 * σ2 := by
    calc q.var Z
        = q.exp (fun s => (Z s) ^ 2) - (q.exp Z) ^ 2 := q.var_eq_sub_sq Z
      _ ≤ q.exp (fun s => (Z s) ^ 2) := by linarith [sq_nonneg (q.exp Z)]
      _ ≤ q.exp (fun s => H ^ 2 * Z s) := q.exp_mono fun s => by
          have := hZH2 s; have := hZ0 s; nlinarith
      _ = H ^ 2 * σ2 := q.exp_const_mul (H ^ 2) Z
  have hb1 := iid_bernstein q hm V hH_pos (fun s => (hV s).1) (fun s => (hV s).2) hη_pos
  have hb2 := iid_bernstein q hm Z (by positivity) hZ0 hZH2 hη_pos
  let Bad1 : (Fin m → Fin S) → Prop := fun y =>
    Real.sqrt (2 * σ2 * η / (m : ℝ)) + H * η / (3 * (m : ℝ)) ≤ |(empDist hm y).exp V - μV|
  let Bad2 : (Fin m → Fin S) → Prop := fun y =>
    Real.sqrt (2 * q.var Z * η / (m : ℝ)) + H ^ 2 * η / (3 * (m : ℝ)) ≤
      |(empDist hm y).exp Z - σ2|
  have hBad1 : (Dist.iid q m).prob Bad1 ≤ 2 * Real.exp (-η) := by
    convert hb1 using 2; funext y; dsimp only [Bad1]; rw [empDist_exp]
  have hBad2 : (Dist.iid q m).prob Bad2 ≤ 2 * Real.exp (-η) := by
    convert hb2 using 2; funext y; dsimp only [Bad2]; rw [empDist_exp, hZ_exp]
  have hgood_imp : ∀ y, (¬ Bad1 y ∧ ¬ Bad2 y) →
      |(empDist hm y).exp V - q.exp V| ≤ empBernsteinBonus H (empDist hm y) m η V ∧
      empBernsteinBonus H (empDist hm y) m η V ≤
        Real.sqrt (12 * η / (m : ℝ) * q.var V) + 25 * H * η / (m : ℝ) := by
    intro y ⟨h1not, h2not⟩
    have hX : |(empDist hm y).exp V - μV| ≤
        Real.sqrt (2 * σ2 * η / (m : ℝ)) + H * η / (3 * (m : ℝ)) := le_of_lt (not_le.mp h1not)
    have hZ_raw : |(empDist hm y).exp Z - σ2| ≤
        Real.sqrt (2 * (H ^ 2 * σ2) * η / (m : ℝ)) + H ^ 2 * η / (3 * (m : ℝ)) := by
      have h2lt : |(empDist hm y).exp Z - σ2| ≤
          Real.sqrt (2 * q.var Z * η / (m : ℝ)) + H ^ 2 * η / (3 * (m : ℝ)) :=
        le_of_lt (not_le.mp h2not)
      have hsq : Real.sqrt (2 * q.var Z * η / (m : ℝ)) ≤
          Real.sqrt (2 * (H ^ 2 * σ2) * η / (m : ℝ)) := by
        apply Real.sqrt_le_sqrt
        apply div_le_div_of_nonneg_right _ (le_of_lt hm_pos)
        nlinarith [hZ_var, hη_pos]
      linarith
    have hvar_id : (empDist hm y).var V =
        (empDist hm y).exp Z - ((empDist hm y).exp V - μV) ^ 2 := by
      have hrew : ∀ s, (V s - (empDist hm y).exp V) ^ 2 =
          Z s - 2 * ((empDist hm y).exp V - μV) * (V s - (empDist hm y).exp V) -
            ((empDist hm y).exp V - μV) ^ 2 := by
        intro s; dsimp [Z]; ring
      have hzero : (empDist hm y).exp (fun s => V s - (empDist hm y).exp V) = 0 := by
        rw [(empDist hm y).exp_sub, (empDist hm y).exp_const, sub_self]
      calc (empDist hm y).var V
          = (empDist hm y).exp (fun s => Z s -
              2 * ((empDist hm y).exp V - μV) * (V s - (empDist hm y).exp V) -
              ((empDist hm y).exp V - μV) ^ 2) := by
            unfold Dist.var; congr 1; funext s; exact hrew s
        _ = (empDist hm y).exp Z -
              2 * ((empDist hm y).exp V - μV) *
                (empDist hm y).exp (fun s => V s - (empDist hm y).exp V) -
              ((empDist hm y).exp V - μV) ^ 2 := by
            rw [Dist.exp_sub, Dist.exp_sub, Dist.exp_const_mul, Dist.exp_const]
        _ = (empDist hm y).exp Z - ((empDist hm y).exp V - μV) ^ 2 := by rw [hzero]; ring
    have hx_rng : |(empDist hm y).exp V - μV| ≤ H := by
      have h0 : 0 ≤ (empDist hm y).exp V := (empDist hm y).exp_nonneg fun s => (hV s).1
      have hH' : (empDist hm y).exp V ≤ H := (empDist hm y).exp_le_const fun s => (hV s).2
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    exact emp_bernstein_algebra hm_pos hH hη hσ2_nonneg ((empDist hm y).var_nonneg V)
      hx_rng hvar_id hX hZ_raw
  have hbad_union : (Dist.iid q m).prob (fun y => Bad1 y ∨ Bad2 y) ≤ 4 * Real.exp (-η) := by
    calc (Dist.iid q m).prob (fun y => Bad1 y ∨ Bad2 y)
        ≤ (Dist.iid q m).prob Bad1 + (Dist.iid q m).prob Bad2 := (Dist.iid q m).prob_or_le Bad1 Bad2
      _ ≤ 4 * Real.exp (-η) := by linarith
  have hcompl : 1 - 4 * Real.exp (-η) ≤ (Dist.iid q m).prob (fun y => ¬ Bad1 y ∧ ¬ Bad2 y) := by
    have h1 := (Dist.iid q m).prob_compl (fun y => Bad1 y ∨ Bad2 y)
    have h2 : (Dist.iid q m).prob (fun y => ¬ (Bad1 y ∨ Bad2 y)) =
        (Dist.iid q m).prob (fun y => ¬ Bad1 y ∧ ¬ Bad2 y) := by
      congr 1; funext y; exact propext not_or
    linarith
  exact hcompl.trans ((Dist.iid q m).prob_mono hgood_imp)

end

end FrontierRL.RewardAgnostic160

namespace FrontierRL.RewardAgnostic160

open Finset BigOperators

noncomputable section

-- Section 8: Dist Extensionality, Deterministic Argmax, and Episodic Tabular MDP Model

lemma Dist.ext {α : Type*} [Fintype α] {P Q : Dist α} (h : P.pmf = Q.pmf) : P = Q := by
  cases P; cases Q; simp only [Dist.mk.injEq]; exact h

lemma sum_Ico_sub_succ (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ r ih =>
    have hIco : Finset.Ico a (a + (r + 1)) = insert (a + r) (Finset.Ico a (a + r)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ih (Nat.le_add_right a r)]
    have hadd : a + (r + 1) = a + r + 1 := by omega
    rw [hadd]; ring

def argmaxFin {A : ℕ} (hA : 0 < A) (f : Fin A → ℝ) : Fin A :=
  have hne : (Finset.univ : Finset (Fin A)).Nonempty := ⟨⟨0, hA⟩, Finset.mem_univ _⟩
  Classical.choose (Finset.exists_max_image Finset.univ f hne)

def maxFin {A : ℕ} (hA : 0 < A) (f : Fin A → ℝ) : ℝ :=
  f (argmaxFin hA f)

lemma le_maxFin {A : ℕ} (hA : 0 < A) (f : Fin A → ℝ) (a : Fin A) :
    f a ≤ maxFin hA f := by
  have hne : (Finset.univ : Finset (Fin A)).Nonempty := ⟨⟨0, hA⟩, Finset.mem_univ _⟩
  exact (Classical.choose_spec (Finset.exists_max_image Finset.univ f hne)).2 a (Finset.mem_univ a)

lemma maxFin_le {A : ℕ} (hA : 0 < A) (f : Fin A → ℝ) {c : ℝ} (h : ∀ a, f a ≤ c) :
    maxFin hA f ≤ c :=
  h (argmaxFin hA f)

lemma maxFin_mono {A : ℕ} (hA : 0 < A) {f g : Fin A → ℝ} (h : ∀ a, f a ≤ g a) :
    maxFin hA f ≤ maxFin hA g :=
  maxFin_le hA f fun a => (h a).trans (le_maxFin hA g a)

structure MDP (S A H : ℕ) where
  hS : 0 < S
  hA : 0 < A
  hH : 0 < H
  init : Dist (Fin S)
  trans : Fin (H - 1) → Fin S → Fin A → Dist (Fin S)

structure Reward (S A H : ℕ) where
  val : Fin H → Fin S → Fin A → ℝ
  nonneg : ∀ h s a, 0 ≤ val h s a
  le_one : ∀ h s a, val h s a ≤ 1

abbrev Traj (S A H : ℕ) := Fin H → Fin S × Fin A

abbrev DetPolicy (S A H : ℕ) := Fin H → Fin S → Fin A

abbrev MarkovPolicy (S A H : ℕ) := Fin H → Fin S → Dist (Fin A)

abbrev HistPolicy (S A H : ℕ) :=
  ∀ (h : Fin H), (Fin h.1 → Fin S × Fin A) → Fin S → Dist (Fin A)

def MarkovPolicy.toHist {S A H : ℕ} (π : MarkovPolicy S A H) : HistPolicy S A H :=
  fun h _ s => π h s

def DetPolicy.toMarkov {S A H : ℕ} (π : DetPolicy S A H) : MarkovPolicy S A H :=
  fun h s => Dist.dirac (π h s)

def DetPolicy.toHist {S A H : ℕ} (π : DetPolicy S A H) : HistPolicy S A H :=
  π.toMarkov.toHist

-- Recursive prefix PMF of an episode rollout

def trajPrefixPMF {S A H : ℕ} (M : MDP S A H) (π : HistPolicy S A H) :
    (k : ℕ) → k ≤ H → (Fin k → Fin S × Fin A) → ℝ
  | 0, _, _ => 1
  | 1, hk, τ =>
      let sa := τ ⟨0, by omega⟩
      M.init.pmf sa.1 *
        (π ⟨0, by omega⟩ (fun i => absurd i.2 (Nat.not_lt_zero _)) sa.1).pmf sa.2
  | k + 2, hk, τ =>
      let pre : Fin (k + 1) → Fin S × Fin A := fun i => τ i.castSucc
      let prev := τ ⟨k, by omega⟩
      let cur := τ ⟨k + 1, by omega⟩
      trajPrefixPMF M π (k + 1) (by omega) pre *
        (M.trans ⟨k, by omega⟩ prev.1 prev.2).pmf cur.1 *
        (π ⟨k + 1, by omega⟩ pre cur.1).pmf cur.2

lemma trajPrefixPMF_nonneg {S A H : ℕ} (M : MDP S A H) (π : HistPolicy S A H) :
    ∀ (k : ℕ) (hk : k ≤ H) (τ : Fin k → Fin S × Fin A), 0 ≤ trajPrefixPMF M π k hk τ
  | 0, _, _ => by simp [trajPrefixPMF]
  | 1, hk, τ => by
      simp only [trajPrefixPMF]
      exact mul_nonneg (M.init.nonneg _) ((π _ _ _).nonneg _)
  | k + 2, hk, τ => by
      simp only [trajPrefixPMF]
      exact mul_nonneg (mul_nonneg (trajPrefixPMF_nonneg M π (k + 1) (by omega) _)
        ((M.trans _ _ _).nonneg _)) ((π _ _ _).nonneg _)

def snocEquiv {α : Type*} (k : ℕ) : (Fin (k + 1) → α) ≃ (Fin k → α) × α where
  toFun f := (fun i => f i.castSucc, f (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  right_inv p := Prod.ext (funext fun i => by simp) (by simp)

lemma trajPrefixPMF_sum_step {S A H : ℕ} (M : MDP S A H) (π : HistPolicy S A H)
    (k : ℕ) (hk : k + 1 ≤ H) (f : (Fin k → Fin S × Fin A) → (Fin S × Fin A) → ℝ) :
    ∑ τ : Fin (k + 1) → Fin S × Fin A,
        trajPrefixPMF M π (k + 1) hk τ * f (fun i => τ i.castSucc) (τ (Fin.last k)) =
      ∑ pre : Fin k → Fin S × Fin A, trajPrefixPMF M π k (by omega) pre *
        (if hk0 : k = 0 then
          M.init.exp (fun s => (π ⟨0, by omega⟩ (fun i => absurd i.2 (Nat.not_lt_zero _)) s).exp
            (fun a => f pre (s, a)))
        else
          let prev := pre ⟨k - 1, by omega⟩
          (M.trans ⟨k - 1, by omega⟩ prev.1 prev.2).exp (fun s =>
            (π ⟨k, hk⟩ pre s).exp (fun a => f pre (s, a)))) := by
  rw [← Equiv.sum_comp (snocEquiv k).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun pre _ => ?_
  have hcast : ∀ sa : Fin S × Fin A,
      (fun i : Fin k => (snocEquiv k).symm (pre, sa) i.castSucc) = pre := by
    intro sa; funext i; simp [snocEquiv]
  have hlast : ∀ sa : Fin S × Fin A, (snocEquiv k).symm (pre, sa) (Fin.last k) = sa := by
    intro sa; simp [snocEquiv]
  cases k with
  | zero =>
    simp only [↓reduceDIte, trajPrefixPMF, one_mul, hcast, hlast, Dist.exp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h0 : (⟨0, by omega⟩ : Fin 1) = Fin.last 0 := rfl
    simp only [h0, hlast]; ring
  | succ m =>
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [hne, ↓reduceDIte, Nat.add_sub_cancel, Dist.exp, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hcast, hlast]
    have hprev : (snocEquiv (m + 1)).symm (pre, (s, a)) ⟨m, by omega⟩ = pre ⟨m, by omega⟩ := by
      simpa using congrFun (hcast (s, a)) ⟨m, by omega⟩
    have hcur : (snocEquiv (m + 1)).symm (pre, (s, a)) ⟨m + 1, by omega⟩ = (s, a) := by
      exact hlast (s, a)
    simp only [trajPrefixPMF, hcast, hprev, hcur]
    ring

lemma trajPrefixPMF_sum_eq_one {S A H : ℕ} (M : MDP S A H) (π : HistPolicy S A H) :
    ∀ (k : ℕ) (hk : k ≤ H), ∑ τ : Fin k → Fin S × Fin A, trajPrefixPMF M π k hk τ = 1
  | 0, _ => by simp [trajPrefixPMF]
  | k + 1, hk => by
      have h := trajPrefixPMF_sum_step M π k hk (fun _ _ => 1)
      simp only [mul_one, Dist.exp_const] at h
      have hite : ∀ pre : Fin k → Fin S × Fin A,
          trajPrefixPMF M π k (by omega) pre * (if _ : k = 0 then (1 : ℝ) else 1) =
            trajPrefixPMF M π k (by omega) pre := fun pre => by split_ifs <;> ring
      simp_rw [hite] at h
      rw [h]
      exact trajPrefixPMF_sum_eq_one M π k (by omega)

def trajPrefixDist {S A H : ℕ} (M : MDP S A H) (π : HistPolicy S A H) (k : ℕ) (hk : k ≤ H) :
    Dist (Fin k → Fin S × Fin A) where
  pmf := trajPrefixPMF M π k hk
  nonneg := trajPrefixPMF_nonneg M π k hk
  sum_eq_one := trajPrefixPMF_sum_eq_one M π k hk

def trajDist {S A H : ℕ} (M : MDP S A H) (π : HistPolicy S A H) : Dist (Traj S A H) :=
  trajPrefixDist M π H (le_refl H)

lemma trajPrefix_marginal {S A H : ℕ} (M : MDP S A H) (π : HistPolicy S A H) :
    ∀ (k m : ℕ) (hkm : k ≤ m) (hm : m ≤ H) (f : (Fin k → Fin S × Fin A) → ℝ),
      (trajPrefixDist M π m hm).exp (fun τ => f (fun i => τ ⟨i.1, lt_of_lt_of_le i.2 hkm⟩)) =
        (trajPrefixDist M π k (le_trans hkm hm)).exp f := by
  intro k m hkm hm f
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkm
  subst hd
  induction d with
  | zero =>
    simp [trajPrefixDist, Dist.exp]
  | succ r ih =>
    have hstep := trajPrefixPMF_sum_step M π (k + r) hm
      (fun pre _ => f (fun i => pre ⟨i.1, by omega⟩))
    simp only [Dist.exp_const] at hstep
    have hite : ∀ pre : Fin (k + r) → Fin S × Fin A,
        trajPrefixPMF M π (k + r) (by omega) pre *
          (if _ : k + r = 0 then f (fun i => pre ⟨i.1, by omega⟩)
          else f (fun i => pre ⟨i.1, by omega⟩)) =
        trajPrefixPMF M π (k + r) (by omega) pre * f (fun i => pre ⟨i.1, by omega⟩) :=
      fun pre => by split_ifs <;> rfl
    simp_rw [hite] at hstep
    have h1 : (trajPrefixDist M π (k + r + 1) hm).exp
        (fun τ => f (fun i => τ ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩)) =
        (trajPrefixDist M π (k + r) (by omega)).exp
          (fun pre => f (fun i => pre ⟨i.1, by omega⟩)) := by
      simpa [trajPrefixDist, Dist.exp] using hstep
    exact h1.trans (ih (by omega) (by omega))

lemma trajDist_prefix_step_exp {S A H : ℕ} (M : MDP S A H) (π : HistPolicy S A H)
    (h : Fin (H - 1)) (g : (Fin (h.1 + 1) → Fin S × Fin A) → Fin S → ℝ) :
    (trajDist M π).exp (fun τ => g (fun i => τ ⟨i.1, by omega⟩) (τ ⟨h.1 + 1, by omega⟩).1) =
      (trajDist M π).exp (fun τ =>
        (M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).exp
          (fun s' => g (fun i => τ ⟨i.1, by omega⟩) s')) := by
  have hm1 : (trajDist M π).exp
      (fun τ => g (fun i => τ ⟨i.1, by omega⟩) (τ ⟨h.1 + 1, by omega⟩).1) =
      (trajPrefixDist M π (h.1 + 2) (by omega)).exp
        (fun τ => g (fun i => τ i.castSucc) (τ (Fin.last (h.1 + 1))).1) :=
    trajPrefix_marginal M π (h.1 + 2) H (by omega) (le_refl H)
      (fun τ => g (fun i => τ i.castSucc) (τ (Fin.last (h.1 + 1))).1)
  have hm2 : (trajDist M π).exp (fun τ =>
      (M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).exp
        (fun s' => g (fun i => τ ⟨i.1, by omega⟩) s')) =
      (trajPrefixDist M π (h.1 + 1) (by omega)).exp (fun pre =>
        (M.trans h (pre ⟨h.1, by omega⟩).1 (pre ⟨h.1, by omega⟩).2).exp
          (fun s' => g pre s')) :=
    trajPrefix_marginal M π (h.1 + 1) H (by omega) (le_refl H)
      (fun pre => (M.trans h (pre ⟨h.1, by omega⟩).1 (pre ⟨h.1, by omega⟩).2).exp
        (fun s' => g pre s'))
  rw [hm1, hm2]
  have hst := trajPrefixPMF_sum_step M π (h.1 + 1) (by omega) (fun pre sa => g pre sa.1)
  have hne : h.1 + 1 ≠ 0 := Nat.succ_ne_zero _
  simp only [hne, ↓reduceDIte, Nat.add_sub_cancel, Dist.exp_const] at hst
  simpa [trajPrefixDist, Dist.exp] using hst

lemma trajDist_detPolicy_pmf {S A H : ℕ} (M : MDP S A H) (π : DetPolicy S A H) (τ : Traj S A H) :
    (trajDist M π.toHist).pmf τ =
      if ∀ h : Fin H, (τ h).2 = π h (τ h).1 then
        M.init.pmf (τ ⟨0, M.hH⟩).1 *
          ∏ h : Fin (H - 1),
            (M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).pmf (τ ⟨h.1 + 1, by omega⟩).1
      else 0 := by
  have hgen : ∀ (k : ℕ) (hk : 1 ≤ k) (hkH : k ≤ H) (σ : Fin k → Fin S × Fin A),
      trajPrefixPMF M π.toHist k hkH σ =
        if ∀ i : Fin k, (σ i).2 = π ⟨i.1, lt_of_lt_of_le i.2 hkH⟩ (σ i).1 then
          M.init.pmf (σ ⟨0, by omega⟩).1 *
            ∏ i : Fin (k - 1),
              (M.trans ⟨i.1, by omega⟩ (σ ⟨i.1, by omega⟩).1 (σ ⟨i.1, by omega⟩).2).pmf
                (σ ⟨i.1 + 1, by omega⟩).1
        else 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      intro hkH σ
      cases m with
      | zero =>
        simp only [trajPrefixPMF, DetPolicy.toHist, MarkovPolicy.toHist, DetPolicy.toMarkov, Dist.dirac]
        have hprod0 : ∏ i : Fin (1 - 1),
            (M.trans ⟨i.1, by omega⟩ (σ ⟨i.1, by omega⟩).1 (σ ⟨i.1, by omega⟩).2).pmf
              (σ ⟨i.1 + 1, by omega⟩).1 = 1 := by simp
        rw [hprod0, mul_one]
        by_cases h0 : (σ ⟨0, by omega⟩).2 = π ⟨0, by omega⟩ (σ ⟨0, by omega⟩).1
        · have hall : ∀ i : Fin 1, (σ i).2 = π ⟨i.1, lt_of_lt_of_le i.2 hkH⟩ (σ i).1 := fun i => by
            have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
            subst hi; exact h0
          rw [if_pos h0, if_pos hall, mul_one]
        · have hnot : ¬ ∀ i : Fin 1, (σ i).2 = π ⟨i.1, lt_of_lt_of_le i.2 hkH⟩ (σ i).1 :=
            fun hall => h0 (hall ⟨0, by omega⟩)
          rw [if_neg h0, if_neg hnot, mul_zero]
      | succ r =>
        simp only [trajPrefixPMF]
        rw [ih (by omega) (by omega)]
        simp only [DetPolicy.toHist, MarkovPolicy.toHist, DetPolicy.toMarkov, Dist.dirac]
        have hiff : (∀ i : Fin (r + 2), (σ i).2 = π ⟨i.1, lt_of_lt_of_le i.2 hkH⟩ (σ i).1) ↔
            (∀ i : Fin (r + 1), (σ i.castSucc).2 = π ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩ (σ i.castSucc).1) ∧
            (σ ⟨r + 1, by omega⟩).2 = π ⟨r + 1, by omega⟩ (σ ⟨r + 1, by omega⟩).1 := by
          constructor
          · intro hall
            exact ⟨fun i => hall i.castSucc, hall ⟨r + 1, by omega⟩⟩
          · rintro ⟨hpre, hlast⟩ i
            by_cases hi : i.1 < r + 1
            · exact hpre ⟨i.1, hi⟩
            · have hi_eq : i = ⟨r + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hi_eq]; exact hlast
        by_cases h1 : ∀ i : Fin (r + 1),
            (σ i.castSucc).2 = π ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩ (σ i.castSucc).1
        · by_cases h2 : (σ ⟨r + 1, by omega⟩).2 = π ⟨r + 1, by omega⟩ (σ ⟨r + 1, by omega⟩).1
          · have hall := hiff.mpr ⟨h1, h2⟩
            rw [if_pos h1, if_pos h2, if_pos hall, mul_one]
            have hcast0 : (σ (⟨0, by omega⟩ : Fin (r + 1)).castSucc) = σ ⟨0, by omega⟩ := rfl
            rw [hcast0, mul_assoc]
            congr 1
            symm
            exact Fin.prod_univ_castSucc (fun i : Fin (r + 1) =>
              (M.trans ⟨i.1, by omega⟩ (σ ⟨i.1, by omega⟩).1 (σ ⟨i.1, by omega⟩).2).pmf
                (σ ⟨i.1 + 1, by omega⟩).1)
          · have hnot : ¬ ∀ i : Fin (r + 2),
                (σ i).2 = π ⟨i.1, lt_of_lt_of_le i.2 hkH⟩ (σ i).1 := fun h => h2 (hiff.mp h).2
            rw [if_pos h1, if_neg h2, if_neg hnot, mul_zero]
        · have hnot : ¬ ∀ i : Fin (r + 2),
              (σ i).2 = π ⟨i.1, lt_of_lt_of_le i.2 hkH⟩ (σ i).1 := fun h => h1 (hiff.mp h).1
          rw [if_neg h1, if_neg hnot, zero_mul, zero_mul]
  exact hgen H M.hH (le_refl H) τ

-- Section 9: Occupancy, Value Functions, and Bellman Optimality over All History Policies

def occupancy {S A H : ℕ} (M : MDP S A H) (π : HistPolicy S A H)
    (h : Fin H) (s : Fin S) (a : Fin A) : ℝ :=
  (trajDist M π).prob (fun τ => (τ h).1 = s ∧ (τ h).2 = a)

def policyValue {S A H : ℕ} (M : MDP S A H) (r : Reward S A H) (π : HistPolicy S A H) : ℝ :=
  (trajDist M π).exp (fun τ => ∑ h : Fin H, r.val h (τ h).1 (τ h).2)

lemma occupancy_nonneg {S A H : ℕ} (M : MDP S A H) (π : HistPolicy S A H)
    (h : Fin H) (s : Fin S) (a : Fin A) : 0 ≤ occupancy M π h s a :=
  (trajDist M π).prob_nonneg _

lemma exp_stage_eq_sum_occupancy {S A H : ℕ} (M : MDP S A H) (π : HistPolicy S A H)
    (h : Fin H) (f : Fin S → Fin A → ℝ) :
    (trajDist M π).exp (fun τ => f (τ h).1 (τ h).2) =
      ∑ s : Fin S, ∑ a : Fin A, occupancy M π h s a * f s a := by
  classical
  have hrhs : ∑ s : Fin S, ∑ a : Fin A, occupancy M π h s a * f s a =
      ∑ p : Fin S × Fin A, ∑ τ : Traj S A H,
        (if (τ h).1 = p.1 ∧ (τ h).2 = p.2 then (trajDist M π).pmf τ else 0) * f p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [occupancy, Dist.prob, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hEq : (τ h).1 = s ∧ (τ h).2 = a <;> simp [hEq]
  rw [hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h1 : ∀ p : Fin S × Fin A,
      (if (τ h).1 = p.1 ∧ (τ h).2 = p.2 then (trajDist M π).pmf τ else 0) * f p.1 p.2 =
      if p = τ h then (trajDist M π).pmf τ * f (τ h).1 (τ h).2 else 0 := by
    intro p
    by_cases hp : p = τ h
    · subst hp; simp
    · have hne : ¬ ((τ h).1 = p.1 ∧ (τ h).2 = p.2) := fun ⟨h1, h2⟩ =>
        hp (Prod.ext h1.symm h2.symm)
      simp [hp, hne]
  simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma policyValue_eq_sum_occupancy {S A H : ℕ} (M : MDP S A H) (r : Reward S A H)
    (π : HistPolicy S A H) :
    policyValue M r π = ∑ h : Fin H, ∑ s : Fin S, ∑ a : Fin A, occupancy M π h s a * r.val h s a := by
  unfold policyValue
  rw [(trajDist M π).exp_sum]
  refine Finset.sum_congr rfl fun h _ => exp_stage_eq_sum_occupancy M π h (r.val h)

-- Clean backward induction for detPolicyV and bellmanV

def detPolicyVAux {S A H : ℕ} (M : MDP S A H) (r : Reward S A H) (π : DetPolicy S A H) :
    (d : ℕ) → d < H → Fin S → ℝ
  | 0, hd, s => r.val ⟨H - 1, by omega⟩ s (π ⟨H - 1, by omega⟩ s)
  | d + 1, hd, s =>
      let hh : Fin H := ⟨H - 1 - (d + 1), by omega⟩
      let a := π hh s
      r.val hh s a + (M.trans ⟨H - 1 - (d + 1), by omega⟩ s a).exp (detPolicyVAux M r π d (by omega))

lemma detPolicyVAux_congr {S A H : ℕ} (M : MDP S A H) (r : Reward S A H) (π : DetPolicy S A H)
    {d₁ d₂ : ℕ} (h1 : d₁ < H) (h2 : d₂ < H) (heq : d₁ = d₂) :
    detPolicyVAux M r π d₁ h1 = detPolicyVAux M r π d₂ h2 := by
  subst heq; rfl

def detPolicyV {S A H : ℕ} (M : MDP S A H) (r : Reward S A H) (π : DetPolicy S A H)
    (h : Fin H) : Fin S → ℝ :=
  detPolicyVAux M r π (H - 1 - h.1) (by have := M.hH; omega)

lemma detPolicyV_last {S A H : ℕ} (M : MDP S A H) (r : Reward S A H) (π : DetPolicy S A H)
    (s : Fin S) :
    detPolicyV M r π ⟨H - 1, by have := M.hH; omega⟩ s =
      r.val ⟨H - 1, by have := M.hH; omega⟩ s (π ⟨H - 1, by have := M.hH; omega⟩ s) := by
  have hH := M.hH
  unfold detPolicyV
  have hc := congrFun (detPolicyVAux_congr M r π (by omega) hH (Nat.sub_self (H - 1))) s
  exact hc

lemma detPolicyV_step {S A H : ℕ} (M : MDP S A H) (r : Reward S A H) (π : DetPolicy S A H)
    (h : Fin (H - 1)) (s : Fin S) :
    detPolicyV M r π ⟨h.1, by omega⟩ s =
      r.val ⟨h.1, by omega⟩ s (π ⟨h.1, by omega⟩ s) +
        (M.trans h s (π ⟨h.1, by omega⟩ s)).exp (detPolicyV M r π ⟨h.1 + 1, by omega⟩) := by
  have hsub : H - 1 - h.1 = (H - 1 - (h.1 + 1)) + 1 := by omega
  have hEq : H - 1 - (H - 1 - (h.1 + 1) + 1) = h.1 := by omega
  unfold detPolicyV
  have hc := congrFun (detPolicyVAux_congr M r π (by omega) (by omega) hsub) s
  rw [hc]
  simp only [detPolicyVAux]
  have hfinH : (⟨H - 1 - (H - 1 - (h.1 + 1) + 1), by omega⟩ : Fin H) = ⟨h.1, by omega⟩ :=
    Fin.ext hEq
  have hfinT : (⟨H - 1 - (H - 1 - (h.1 + 1) + 1), by omega⟩ : Fin (H - 1)) = h :=
    Fin.ext hEq
  rw [hfinH, hfinT]

lemma detPolicyV_bounds {S A H : ℕ} (M : MDP S A H) (r : Reward S A H) (π : DetPolicy S A H) :
    ∀ (h : Fin H) (s : Fin S), 0 ≤ detPolicyV M r π h s ∧ detPolicyV M r π h s ≤ (H - h.1 : ℝ) := by
  have hH := M.hH
  have hind : ∀ d (hd : d < H) (s : Fin S),
      0 ≤ detPolicyV M r π ⟨H - 1 - d, by omega⟩ s ∧
      detPolicyV M r π ⟨H - 1 - d, by omega⟩ s ≤ (d + 1 : ℝ) := by
    intro d
    induction d with
    | zero =>
      intro hd s
      have hlast : (⟨H - 1 - 0, by omega⟩ : Fin H) = ⟨H - 1, by omega⟩ := rfl
      rw [hlast, detPolicyV_last]
      exact ⟨r.nonneg _ _ _, by linarith [r.le_one ⟨H - 1, by omega⟩ s (π ⟨H - 1, by omega⟩ s)]⟩
    | succ k ih =>
      intro hd s
      have hstep := detPolicyV_step M r π ⟨H - 1 - (k + 1), by omega⟩ s
      have hnext : (⟨H - 1 - (k + 1) + 1, by omega⟩ : Fin H) = ⟨H - 1 - k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hnext] at hstep
      rw [hstep]
      have hih := ih (by omega)
      let a₀ := π ⟨H - 1 - (k + 1), by omega⟩ s
      have h0 : 0 ≤ (M.trans ⟨H - 1 - (k + 1), by omega⟩ s a₀).exp (detPolicyV M r π ⟨H - 1 - k, by omega⟩) :=
        Dist.exp_nonneg _ fun s' => (hih s').1
      have h1 : (M.trans ⟨H - 1 - (k + 1), by omega⟩ s a₀).exp (detPolicyV M r π ⟨H - 1 - k, by omega⟩) ≤ (k + 1 : ℝ) :=
        Dist.exp_le_const _ fun s' => (hih s').2
      exact ⟨by linarith [r.nonneg ⟨H - 1 - (k + 1), by omega⟩ s a₀],
        by push_cast; linarith [r.le_one ⟨H - 1 - (k + 1), by omega⟩ s a₀]⟩
  intro h s
  have hEq : (⟨H - 1 - (H - 1 - h.1), by omega⟩ : Fin H) = h := Fin.ext (by dsimp; omega)
  have hres := hind (H - 1 - h.1) (by omega) s
  rw [hEq] at hres
  have hcast : ((H - 1 - h.1 : ℕ) : ℝ) + 1 = (H : ℝ) - (h.1 : ℝ) := by
    have h1 : h.1 ≤ H - 1 := by omega
    rw [Nat.cast_sub h1, Nat.cast_sub hH]
    push_cast; ring
  exact ⟨hres.1, by linarith [hres.2]⟩

lemma policyValue_detPolicy_eq_init_exp {S A H : ℕ} (M : MDP S A H) (r : Reward S A H)
    (π : DetPolicy S A H) :
    policyValue M r π.toHist = M.init.exp (detPolicyV M r π ⟨0, M.hH⟩) := by
  have hH := M.hH
  have htel : ∀ d (hd : d < H),
      (trajDist M π.toHist).exp (fun τ =>
        detPolicyV M r π ⟨H - 1 - d, by omega⟩ (τ ⟨H - 1 - d, by omega⟩).1) =
      (trajDist M π.toHist).exp (fun τ =>
        ∑ h : Fin H, if H - 1 - d ≤ h.1 then r.val h (τ h).1 (τ h).2 else 0) := by
    intro d
    induction d with
    | zero =>
      intro hd
      apply (trajDist M π.toHist).exp_congr_support
      intro τ hτ
      have hact : ∀ h : Fin H, (τ h).2 = π h (τ h).1 := by
        rw [trajDist_detPolicy_pmf] at hτ
        by_contra hnot
        rw [if_neg hnot] at hτ
        exact lt_irrefl 0 hτ
      have hlast : (⟨H - 1 - 0, by omega⟩ : Fin H) = ⟨H - 1, by omega⟩ := rfl
      rw [hlast, detPolicyV_last]
      have hsum : ∑ h : Fin H, (if H - 1 ≤ h.1 then r.val h (τ h).1 (τ h).2 else 0) =
          r.val ⟨H - 1, by omega⟩ (τ ⟨H - 1, by omega⟩).1 (τ ⟨H - 1, by omega⟩).2 := by
        rw [Finset.sum_eq_single (⟨H - 1, by omega⟩ : Fin H)]
        · simp
        · intro h _ hne
          have hlt : ¬ H - 1 ≤ h.1 := by have := Fin.val_ne_of_ne hne; dsimp at this; omega
          simp [hlt]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [Nat.sub_zero, hsum, hact ⟨H - 1, by omega⟩]
    | succ k ih =>
      intro hd
      let h0 : Fin (H - 1) := ⟨H - 1 - (k + 1), by omega⟩
      have h1 : (trajDist M π.toHist).exp (fun τ =>
          detPolicyV M r π ⟨h0.1, by omega⟩ (τ ⟨h0.1, by omega⟩).1) =
          (trajDist M π.toHist).exp (fun τ =>
            r.val ⟨h0.1, by omega⟩ (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2 +
            (M.trans h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2).exp
              (detPolicyV M r π ⟨h0.1 + 1, by omega⟩)) := by
        apply (trajDist M π.toHist).exp_congr_support
        intro τ hτ
        have hact : (τ ⟨h0.1, by omega⟩).2 = π ⟨h0.1, by omega⟩ (τ ⟨h0.1, by omega⟩).1 := by
          rw [trajDist_detPolicy_pmf] at hτ
          by_contra hnot
          have hfa : ¬ ∀ h : Fin H, (τ h).2 = π h (τ h).1 := fun hall => hnot (hall _)
          rw [if_neg hfa] at hτ
          exact lt_irrefl 0 hτ
        rw [detPolicyV_step M r π h0, hact]
      rw [h1, (trajDist M π.toHist).exp_add]
      have hstep := trajDist_prefix_step_exp M π.toHist h0 (fun _ s' => detPolicyV M r π ⟨h0.1 + 1, by omega⟩ s')
      rw [← hstep]
      have hnext : (⟨h0.1 + 1, by omega⟩ : Fin H) = ⟨H - 1 - k, by omega⟩ := Fin.ext (by dsimp [h0]; omega)
      have hih := ih (by omega)
      have hrew : (trajDist M π.toHist).exp (fun τ => detPolicyV M r π ⟨h0.1 + 1, by omega⟩ (τ ⟨h0.1 + 1, by omega⟩).1) =
          (trajDist M π.toHist).exp (fun τ => ∑ h : Fin H, if H - 1 - k ≤ h.1 then r.val h (τ h).1 (τ h).2 else 0) := by
        rw [hnext]; exact hih
      rw [hrew, ← (trajDist M π.toHist).exp_add]
      congr 1; funext τ
      have hsplit : ∑ h : Fin H, (if H - 1 - (k + 1) ≤ h.1 then r.val h (τ h).1 (τ h).2 else 0) =
          r.val ⟨h0.1, by omega⟩ (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2 +
          ∑ h : Fin H, (if H - 1 - k ≤ h.1 then r.val h (τ h).1 (τ h).2 else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨h0.1, by omega⟩ : Fin H))]
        have hlhs : (if H - 1 - (k + 1) ≤ h0.1 then r.val ⟨h0.1, by omega⟩ (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2 else 0) =
            r.val ⟨h0.1, by omega⟩ (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2 := by simp [h0]
        rw [hlhs]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨h0.1, by omega⟩ : Fin H))]
        have hzero : (if H - 1 - k ≤ h0.1 then r.val ⟨h0.1, by omega⟩ (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2 else 0) = 0 := by
          have : ¬ H - 1 - k ≤ h0.1 := by dsimp [h0]; omega
          simp [this]
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun h hh => ?_
        have hne : h.1 ≠ h0.1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hh).1
        have hiff : H - 1 - (k + 1) ≤ h.1 ↔ H - 1 - k ≤ h.1 := by dsimp [h0] at hne; omega
        simp [hiff]
      exact hsplit.symm
  have h0 := htel (H - 1) (by omega)
  have hEq0 : (⟨H - 1 - (H - 1), by omega⟩ : Fin H) = ⟨0, M.hH⟩ := Fin.ext (by dsimp; omega)
  rw [hEq0] at h0
  have hinit : (trajDist M π.toHist).exp (fun τ => detPolicyV M r π ⟨0, M.hH⟩ (τ ⟨0, M.hH⟩).1) =
      M.init.exp (detPolicyV M r π ⟨0, M.hH⟩) := by
    have hm := trajPrefix_marginal M π.toHist 1 H M.hH (le_refl H)
      (fun τ => detPolicyV M r π ⟨0, M.hH⟩ (τ ⟨0, by omega⟩).1)
    have hst := trajPrefixPMF_sum_step M π.toHist 0 M.hH (fun _ sa => detPolicyV M r π ⟨0, M.hH⟩ sa.1)
    simp only [↓reduceDIte, trajPrefixPMF, one_mul, Dist.exp_const] at hst
    have hsum1 : ∑ _pre : Fin 0 → Fin S × Fin A, M.init.exp (detPolicyV M r π ⟨0, M.hH⟩) =
        M.init.exp (detPolicyV M r π ⟨0, M.hH⟩) := by simp
    rw [hsum1] at hst
    exact hm.trans (by simpa [trajPrefixDist, Dist.exp] using hst)
  rw [← hinit, h0]
  unfold policyValue
  congr 1; funext τ
  refine Finset.sum_congr rfl fun h _ => by simp

-- Bellman optimal value function and Bellman-optimal deterministic Markov policy

def bellmanVAux {S A H : ℕ} (M : MDP S A H) (r : Reward S A H) :
    (d : ℕ) → d < H → Fin S → ℝ
  | 0, hd, s => maxFin M.hA (r.val ⟨H - 1, by omega⟩ s)
  | d + 1, hd, s =>
      let hh : Fin H := ⟨H - 1 - (d + 1), by omega⟩
      maxFin M.hA (fun a =>
        r.val hh s a + (M.trans ⟨H - 1 - (d + 1), by omega⟩ s a).exp (bellmanVAux M r d (by omega)))

lemma bellmanVAux_congr {S A H : ℕ} (M : MDP S A H) (r : Reward S A H)
    {d₁ d₂ : ℕ} (h1 : d₁ < H) (h2 : d₂ < H) (heq : d₁ = d₂) :
    bellmanVAux M r d₁ h1 = bellmanVAux M r d₂ h2 := by
  subst heq; rfl

def bellmanV {S A H : ℕ} (M : MDP S A H) (r : Reward S A H) (h : Fin H) : Fin S → ℝ :=
  bellmanVAux M r (H - 1 - h.1) (by have := M.hH; omega)

def bellmanQ {S A H : ℕ} (M : MDP S A H) (r : Reward S A H) (h : Fin H) (s : Fin S) (a : Fin A) : ℝ :=
  if hh : h.1 < H - 1 then
    r.val h s a + (M.trans ⟨h.1, hh⟩ s a).exp (bellmanV M r ⟨h.1 + 1, by omega⟩)
  else
    r.val h s a

def bellmanOptPolicy {S A H : ℕ} (M : MDP S A H) (r : Reward S A H) : DetPolicy S A H :=
  fun h s => argmaxFin M.hA (bellmanQ M r h s)

lemma bellmanV_last {S A H : ℕ} (M : MDP S A H) (r : Reward S A H) (s : Fin S) :
    bellmanV M r ⟨H - 1, by have := M.hH; omega⟩ s =
      maxFin M.hA (r.val ⟨H - 1, by have := M.hH; omega⟩ s) := by
  have hH := M.hH
  unfold bellmanV
  exact congrFun (bellmanVAux_congr M r (by omega) hH (Nat.sub_self (H - 1))) s

lemma bellmanV_step {S A H : ℕ} (M : MDP S A H) (r : Reward S A H) (h : Fin (H - 1)) (s : Fin S) :
    bellmanV M r ⟨h.1, by omega⟩ s =
      maxFin M.hA (fun a =>
        r.val ⟨h.1, by omega⟩ s a + (M.trans h s a).exp (bellmanV M r ⟨h.1 + 1, by omega⟩)) := by
  have hsub : H - 1 - h.1 = (H - 1 - (h.1 + 1)) + 1 := by omega
  have hEq : H - 1 - (H - 1 - (h.1 + 1) + 1) = h.1 := by omega
  unfold bellmanV
  have hc := congrFun (bellmanVAux_congr M r (by omega) (by omega) hsub) s
  rw [hc]
  simp only [bellmanVAux]
  have hfinH : (⟨H - 1 - (H - 1 - (h.1 + 1) + 1), by omega⟩ : Fin H) = ⟨h.1, by omega⟩ := Fin.ext hEq
  have hfinT : (⟨H - 1 - (H - 1 - (h.1 + 1) + 1), by omega⟩ : Fin (H - 1)) = h := Fin.ext hEq
  rw [hfinH, hfinT]

lemma bellmanQ_last {S A H : ℕ} (M : MDP S A H) (r : Reward S A H) (s : Fin S) :
    bellmanQ M r ⟨H - 1, by have := M.hH; omega⟩ s = r.val ⟨H - 1, by have := M.hH; omega⟩ s := by
  funext a; unfold bellmanQ; rw [dif_neg (Nat.lt_irrefl _)]

lemma bellmanV_eq_maxFin_bellmanQ {S A H : ℕ} (M : MDP S A H) (r : Reward S A H)
    (h : Fin H) (s : Fin S) :
    bellmanV M r h s = maxFin M.hA (bellmanQ M r h s) := by
  have hH := M.hH
  by_cases hh : h.1 < H - 1
  · have hEq : h = ⟨h.1, by omega⟩ := rfl
    rw [hEq, bellmanV_step M r ⟨h.1, hh⟩ s]
    congr 1; funext a; unfold bellmanQ; rw [dif_pos hh]
  · have hEq : h = ⟨H - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hEq, bellmanV_last, bellmanQ_last]

lemma bellmanOptPolicy_detPolicyV_eq {S A H : ℕ} (M : MDP S A H) (r : Reward S A H) :
    ∀ (h : Fin H) (s : Fin S), detPolicyV M r (bellmanOptPolicy M r) h s = bellmanV M r h s := by
  have hH := M.hH
  have hind : ∀ d (hd : d < H) (s : Fin S),
      detPolicyV M r (bellmanOptPolicy M r) ⟨H - 1 - d, by omega⟩ s =
      bellmanV M r ⟨H - 1 - d, by omega⟩ s := by
    intro d
    induction d with
    | zero =>
      intro hd s
      have hEq : (⟨H - 1 - 0, by omega⟩ : Fin H) = ⟨H - 1, by omega⟩ := rfl
      rw [hEq, detPolicyV_last, bellmanV_last]
      simp only [bellmanOptPolicy, bellmanQ_last, maxFin]
    | succ k ih =>
      intro hd s
      let h0 : Fin (H - 1) := ⟨H - 1 - (k + 1), by omega⟩
      have hnext : (⟨h0.1 + 1, by omega⟩ : Fin H) = ⟨H - 1 - k, by omega⟩ := Fin.ext (by dsimp [h0]; omega)
      rw [detPolicyV_step M r (bellmanOptPolicy M r) h0 s]
      have hfn : detPolicyV M r (bellmanOptPolicy M r) ⟨h0.1 + 1, by omega⟩ =
          bellmanV M r ⟨h0.1 + 1, by omega⟩ := funext fun s' => by rw [hnext]; exact ih (by omega) s'
      rw [hfn, bellmanV_eq_maxFin_bellmanQ]
      simp only [bellmanOptPolicy, maxFin]
      unfold bellmanQ
      rw [dif_pos h0.2]
  intro h s
  have hEq : (⟨H - 1 - (H - 1 - h.1), by omega⟩ : Fin H) = h := Fin.ext (by dsimp; omega)
  have := hind (H - 1 - h.1) (by omega) s
  rwa [hEq] at this

lemma policyValue_le_bellmanOpt {S A H : ℕ} (M : MDP S A H) (r : Reward S A H)
    (π : HistPolicy S A H) :
    policyValue M r π ≤ policyValue M r (bellmanOptPolicy M r).toHist := by
  have hH := M.hH
  have hind : ∀ d (hd : d < H),
      (trajDist M π).exp (fun τ =>
        ∑ h : Fin H, if H - 1 - d ≤ h.1 then r.val h (τ h).1 (τ h).2 else 0) ≤
      (trajDist M π).exp (fun τ =>
        bellmanV M r ⟨H - 1 - d, by omega⟩ (τ ⟨H - 1 - d, by omega⟩).1) := by
    intro d
    induction d with
    | zero =>
      intro hd
      apply (trajDist M π).exp_mono
      intro τ
      have hEq : (⟨H - 1 - 0, by omega⟩ : Fin H) = ⟨H - 1, by omega⟩ := rfl
      rw [hEq, bellmanV_last]
      have hsum : ∑ h : Fin H, (if H - 1 - 0 ≤ h.1 then r.val h (τ h).1 (τ h).2 else 0) =
          r.val ⟨H - 1, by omega⟩ (τ ⟨H - 1, by omega⟩).1 (τ ⟨H - 1, by omega⟩).2 := by
        rw [Finset.sum_eq_single (⟨H - 1, by omega⟩ : Fin H)]
        · simp
        · intro h _ hne
          have hlt : ¬ H - 1 - 0 ≤ h.1 := by have := Fin.val_ne_of_ne hne; dsimp at this; omega
          rw [if_neg hlt]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      exact le_maxFin M.hA (r.val ⟨H - 1, by omega⟩ (τ ⟨H - 1, by omega⟩).1) _
    | succ k ih =>
      intro hd
      let h0 : Fin (H - 1) := ⟨H - 1 - (k + 1), by omega⟩
      have hsplit : (fun τ : Traj S A H =>
          ∑ h : Fin H, if H - 1 - (k + 1) ≤ h.1 then r.val h (τ h).1 (τ h).2 else 0) =
          fun τ => r.val ⟨h0.1, by omega⟩ (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2 +
            ∑ h : Fin H, if H - 1 - k ≤ h.1 then r.val h (τ h).1 (τ h).2 else 0 := by
        funext τ
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨h0.1, by omega⟩ : Fin H))]
        have hlhs : (if H - 1 - (k + 1) ≤ h0.1 then
            r.val ⟨h0.1, by omega⟩ (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2 else 0) =
            r.val ⟨h0.1, by omega⟩ (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2 := by simp [h0]
        rw [hlhs]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨h0.1, by omega⟩ : Fin H))]
        have hzero : (if H - 1 - k ≤ h0.1 then
            r.val ⟨h0.1, by omega⟩ (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2 else 0) = 0 := by
          have : ¬ H - 1 - k ≤ h0.1 := by dsimp [h0]; omega
          simp [this]
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun h hh => ?_
        have hne : h.1 ≠ h0.1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hh).1
        have hiff : H - 1 - (k + 1) ≤ h.1 ↔ H - 1 - k ≤ h.1 := by dsimp [h0] at hne; omega
        simp [hiff]
      rw [hsplit, (trajDist M π).exp_add]
      have hnext : (⟨h0.1 + 1, by omega⟩ : Fin H) = ⟨H - 1 - k, by omega⟩ := Fin.ext (by dsimp [h0]; omega)
      have h1 : (trajDist M π).exp (fun τ =>
          ∑ h : Fin H, if H - 1 - k ≤ h.1 then r.val h (τ h).1 (τ h).2 else 0) ≤
          (trajDist M π).exp (fun τ =>
            (M.trans h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2).exp
              (bellmanV M r ⟨h0.1 + 1, by omega⟩)) := by
        have hst := trajDist_prefix_step_exp M π h0 (fun _ s' => bellmanV M r ⟨h0.1 + 1, by omega⟩ s')
        rw [← hst, hnext]
        exact ih (by omega)
      have h2 : (trajDist M π).exp (fun τ =>
            r.val ⟨h0.1, by omega⟩ (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2) +
          (trajDist M π).exp (fun τ =>
            (M.trans h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2).exp
              (bellmanV M r ⟨h0.1 + 1, by omega⟩)) ≤
          (trajDist M π).exp (fun τ => bellmanV M r ⟨h0.1, by omega⟩ (τ ⟨h0.1, by omega⟩).1) := by
        rw [← (trajDist M π).exp_add]
        apply (trajDist M π).exp_mono
        intro τ
        rw [bellmanV_step M r h0]
        exact le_maxFin M.hA
          (fun a => r.val ⟨h0.1, by omega⟩ (τ ⟨h0.1, by omega⟩).1 a +
            (M.trans h0 (τ ⟨h0.1, by omega⟩).1 a).exp (bellmanV M r ⟨h0.1 + 1, by omega⟩))
          (τ ⟨h0.1, by omega⟩).2
      linarith
  have h0 := hind (H - 1) (by omega)
  have hEq0 : (⟨H - 1 - (H - 1), by omega⟩ : Fin H) = ⟨0, M.hH⟩ := Fin.ext (by dsimp; omega)
  rw [hEq0] at h0
  have hinit : (trajDist M π).exp (fun τ => bellmanV M r ⟨0, M.hH⟩ (τ ⟨0, M.hH⟩).1) =
      M.init.exp (bellmanV M r ⟨0, M.hH⟩) := by
    have hm := trajPrefix_marginal M π 1 H M.hH (le_refl H)
      (fun τ => bellmanV M r ⟨0, M.hH⟩ (τ ⟨0, by omega⟩).1)
    have hst := trajPrefixPMF_sum_step M π 0 M.hH (fun _ sa => bellmanV M r ⟨0, M.hH⟩ sa.1)
    simp only [↓reduceDIte, trajPrefixPMF, one_mul, Dist.exp_const] at hst
    have hsum1 : ∑ _pre : Fin 0 → Fin S × Fin A, M.init.exp (bellmanV M r ⟨0, M.hH⟩) =
        M.init.exp (bellmanV M r ⟨0, M.hH⟩) := by simp
    rw [hsum1] at hst
    exact hm.trans (by simpa [trajPrefixDist, Dist.exp] using hst)
  have hopt_eq : policyValue M r (bellmanOptPolicy M r).toHist =
      M.init.exp (bellmanV M r ⟨0, M.hH⟩) := by
    rw [policyValue_detPolicy_eq_init_exp]
    congr 1; funext s; exact bellmanOptPolicy_detPolicyV_eq M r ⟨0, M.hH⟩ s
  have hpol_eq : policyValue M r π =
      (trajDist M π).exp (fun τ => ∑ h : Fin H, if H - 1 - (H - 1) ≤ h.1 then r.val h (τ h).1 (τ h).2 else 0) := by
    unfold policyValue; congr 1; funext τ
    refine Finset.sum_congr rfl fun h _ => by simp
  linarith

def optValue {S A H : ℕ} (M : MDP S A H) (r : Reward S A H) : ℝ :=
  policyValue M r (bellmanOptPolicy M r).toHist

lemma edge_case_greedy_policy_opt {S A H : ℕ} (M : MDP S A H) (r : Reward S A H)
    (hedge : H = 1 ∨ A = 1) :
    let πhat : DetPolicy S A H := fun h s => argmaxFin M.hA (r.val h s)
    optValue M r - policyValue M r πhat.toHist = 0 := by
  intro πhat
  have hle : policyValue M r πhat.toHist ≤ optValue M r := policyValue_le_bellmanOpt M r πhat.toHist
  have hge : optValue M r ≤ policyValue M r πhat.toHist := by
    rcases hedge with hH1 | hA1
    · rw [optValue, policyValue_detPolicy_eq_init_exp, policyValue_detPolicy_eq_init_exp]
      apply M.init.exp_mono
      intro s
      have h0last : (⟨0, M.hH⟩ : Fin H) = ⟨H - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h0last, detPolicyV_last, detPolicyV_last]
      exact le_maxFin M.hA (r.val ⟨H - 1, by omega⟩ s) _
    · have hEq : bellmanOptPolicy M r = πhat := by
        funext h s
        exact Fin.ext (by omega)
      rw [optValue, hEq]
  linarith

-- Section 10: Lemma 2.5 (Stopping-Time Variance Bound for Pessimistic Value Functions)

def hitTime {S A H : ℕ} (B : Fin (H - 1) → Fin S → Fin A → Prop)
    [∀ h s a, Decidable (B h s a)] (τ : Traj S A H) : ℕ :=
  if h : ∃ j : Fin (H - 1), B j (τ ⟨j.1, by omega⟩).1 (τ ⟨j.1, by omega⟩).2 then
    Nat.find (⟨(Classical.choose h).1, (Classical.choose h).2, Classical.choose_spec h⟩ :
      ∃ k : ℕ, ∃ hk : k < H - 1, B ⟨k, hk⟩ (τ ⟨k, by omega⟩).1 (τ ⟨k, by omega⟩).2)
  else H - 1

lemma hitTime_le_of_mem {S A H : ℕ} (B : Fin (H - 1) → Fin S → Fin A → Prop)
    [∀ h s a, Decidable (B h s a)] (τ : Traj S A H) (h : Fin (H - 1))
    (hmem : B h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2) :
    hitTime B τ ≤ h.1 := by
  have hex : ∃ j : Fin (H - 1), B j (τ ⟨j.1, by omega⟩).1 (τ ⟨j.1, by omega⟩).2 := ⟨h, hmem⟩
  simp only [hitTime, hex, ↓reduceDIte]
  exact Nat.find_min' _ ⟨h.2, hmem⟩

lemma hitTime_lt_iff {S A H : ℕ} (B : Fin (H - 1) → Fin S → Fin A → Prop)
    [∀ h s a, Decidable (B h s a)] (τ : Traj S A H) :
    hitTime B τ < H - 1 ↔ ∃ j : Fin (H - 1), B j (τ ⟨j.1, by omega⟩).1 (τ ⟨j.1, by omega⟩).2 := by
  by_cases hex : ∃ j : Fin (H - 1), B j (τ ⟨j.1, by omega⟩).1 (τ ⟨j.1, by omega⟩).2
  · simp only [hitTime, hex, ↓reduceDIte, iff_true]
    exact (Nat.find_spec (⟨(Classical.choose hex).1, (Classical.choose hex).2,
      Classical.choose_spec hex⟩ :
      ∃ k : ℕ, ∃ hk : k < H - 1, B ⟨k, hk⟩ (τ ⟨k, by omega⟩).1 (τ ⟨k, by omega⟩).2)).1
  · simp only [hitTime, hex, ↓reduceDIte, lt_self_iff_false]

lemma lemma_2_5_stopping_time_variance {S A H : ℕ} (M : MDP S A H) (hH2 : 2 ≤ H)
    (π : DetPolicy S A H) (r : Reward S A H) (W : Fin H → Fin S → ℝ)
    (hW_rng : ∀ h s, 0 ≤ W h s ∧ W h s ≤ (H : ℝ))
    (hW_last : ∀ s, W ⟨H - 1, by omega⟩ s ≤ 1)
    (hW_pess : ∀ (h : Fin (H - 1)) (s : Fin S),
      W ⟨h.1, by omega⟩ s ≤ r.val ⟨h.1, by omega⟩ s (π ⟨h.1, by omega⟩ s) +
        (M.trans h s (π ⟨h.1, by omega⟩ s)).exp (W ⟨h.1 + 1, by omega⟩))
    (B : Fin (H - 1) → Fin S → Fin A → Prop) [∀ h s a, Decidable (B h s a)] :
    ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        (if B h s a then
          occupancy M π.toHist ⟨h.1, by omega⟩ s a * (M.trans h s a).var (W ⟨h.1 + 1, by omega⟩)
        else 0) ≤
      2 * (H : ℝ) ^ 2 * (trajDist M π.toHist).prob (fun τ => hitTime B τ < H - 1) := by
  have h1 : ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
      (if B h s a then
        occupancy M π.toHist ⟨h.1, by omega⟩ s a * (M.trans h s a).var (W ⟨h.1 + 1, by omega⟩)
      else 0) =
      (trajDist M π.toHist).exp (fun τ => ∑ h : Fin (H - 1),
        if B h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2 then
          (M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).var (W ⟨h.1 + 1, by omega⟩)
        else 0) := by
    rw [(trajDist M π.toHist).exp_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have he := exp_stage_eq_sum_occupancy M π.toHist ⟨h.1, by omega⟩
      (fun s a => if B h s a then (M.trans h s a).var (W ⟨h.1 + 1, by omega⟩) else 0)
    rw [he]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  rw [h1]
  have h2 : (trajDist M π.toHist).exp (fun τ => ∑ h : Fin (H - 1),
        if B h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2 then
          (M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).var (W ⟨h.1 + 1, by omega⟩)
        else 0) ≤
      ∑ t : Fin (H - 1), ∑ h : Fin (H - 1),
        if t.1 ≤ h.1 then
          (trajDist M π.toHist).exp (fun τ =>
            if hitTime B τ = t.1 then
              (M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).var (W ⟨h.1 + 1, by omega⟩)
            else 0)
        else 0 := by
    have hrew : ∑ t : Fin (H - 1), ∑ h : Fin (H - 1),
        (if t.1 ≤ h.1 then
          (trajDist M π.toHist).exp (fun τ =>
            if hitTime B τ = t.1 then
              (M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).var (W ⟨h.1 + 1, by omega⟩)
            else 0)
        else 0) =
        (trajDist M π.toHist).exp (fun τ => ∑ t : Fin (H - 1), ∑ h : Fin (H - 1),
          if t.1 ≤ h.1 ∧ hitTime B τ = t.1 then
            (M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).var (W ⟨h.1 + 1, by omega⟩)
          else 0) := by
      rw [(trajDist M π.toHist).exp_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [(trajDist M π.toHist).exp_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hth : t.1 ≤ h.1
      · simp [hth]
      · simp [hth, Dist.exp]
    rw [hrew]
    apply (trajDist M π.toHist).exp_mono
    intro τ
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun h _ => ?_
    by_cases hB : B h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2
    · rw [if_pos hB]
      have hle := hitTime_le_of_mem B τ h hB
      let t₀ : Fin (H - 1) := ⟨hitTime B τ, lt_of_le_of_lt hle h.2⟩
      let g : Fin (H - 1) → ℝ := fun t =>
        if t.1 ≤ h.1 ∧ hitTime B τ = t.1 then
          (M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).var (W ⟨h.1 + 1, by omega⟩)
        else 0
      have hsingle : g t₀ =
          (M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).var (W ⟨h.1 + 1, by omega⟩) := by
        dsimp only [g]; rw [if_pos ⟨hle, rfl⟩]
      conv_lhs => rw [← hsingle]
      exact Finset.single_le_sum (f := g)
        (fun t _ => by dsimp only [g]; split_ifs; exact Dist.var_nonneg _ _; exact le_refl 0)
        (Finset.mem_univ t₀)
    · rw [if_neg hB]
      exact Finset.sum_nonneg fun t _ => by split_ifs; exact Dist.var_nonneg _ _; exact le_refl 0
  have htower : ∀ (t h : Fin (H - 1)), t.1 ≤ h.1 →
      (trajDist M π.toHist).exp (fun τ =>
        if hitTime B τ = t.1 then
          (M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).var (W ⟨h.1 + 1, by omega⟩)
        else 0) =
      (trajDist M π.toHist).exp (fun τ =>
        if hitTime B τ = t.1 then
          (W ⟨h.1 + 1, by omega⟩ (τ ⟨h.1 + 1, by omega⟩).1) ^ 2 -
            ((M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).exp (W ⟨h.1 + 1, by omega⟩)) ^ 2
        else 0) := by
    intro t h hth
    let indT : (Fin (h.1 + 1) → Fin S × Fin A) → ℝ := fun pre =>
      if B t (pre ⟨t.1, by omega⟩).1 (pre ⟨t.1, by omega⟩).2 ∧
          ∀ j' : Fin t.1, ¬ B ⟨j'.1, lt_trans j'.2 t.2⟩
            (pre ⟨j'.1, by omega⟩).1 (pre ⟨j'.1, by omega⟩).2
      then 1 else 0
    have hindT_eq : ∀ τ : Traj S A H,
        indT (fun i : Fin (h.1 + 1) => τ ⟨i.1, by omega⟩) = if hitTime B τ = t.1 then 1 else 0 := by
      intro τ
      have hchar : (B t (τ ⟨t.1, by omega⟩).1 (τ ⟨t.1, by omega⟩).2 ∧
          ∀ j' : Fin t.1, ¬ B ⟨j'.1, lt_trans j'.2 t.2⟩
            (τ ⟨j'.1, by omega⟩).1 (τ ⟨j'.1, by omega⟩).2) ↔
          hitTime B τ = t.1 := by
        constructor
        · rintro ⟨hBt, hmin⟩
          have hle := hitTime_le_of_mem B τ t hBt
          have hge : t.1 ≤ hitTime B τ := by
            have hex : ∃ j : Fin (H - 1), B j (τ ⟨j.1, by omega⟩).1 (τ ⟨j.1, by omega⟩).2 := ⟨t, hBt⟩
            simp only [hitTime, hex, ↓reduceDIte]
            by_contra hlt; push_neg at hlt
            rcases Nat.find_spec (⟨(Classical.choose hex).1, (Classical.choose hex).2,
              Classical.choose_spec hex⟩ :
              ∃ k : ℕ, ∃ hk : k < H - 1, B ⟨k, hk⟩ (τ ⟨k, by omega⟩).1 (τ ⟨k, by omega⟩).2) with ⟨hk, hB⟩
            exact hmin ⟨Nat.find _, hlt⟩ hB
          omega
        · intro heq
          refine ⟨?_, ?_⟩
          · have hlt : hitTime B τ < H - 1 := by omega
            have hex := (hitTime_lt_iff B τ).mp hlt
            have hfind : Nat.find (⟨(Classical.choose hex).1, (Classical.choose hex).2,
              Classical.choose_spec hex⟩ :
              ∃ k : ℕ, ∃ hk : k < H - 1, B ⟨k, hk⟩ (τ ⟨k, by omega⟩).1 (τ ⟨k, by omega⟩).2) = t.1 := by
              simpa [hitTime, hex] using heq
            rcases Nat.find_spec (⟨(Classical.choose hex).1, (Classical.choose hex).2,
              Classical.choose_spec hex⟩ :
              ∃ k : ℕ, ∃ hk : k < H - 1, B ⟨k, hk⟩ (τ ⟨k, by omega⟩).1 (τ ⟨k, by omega⟩).2) with ⟨hk, hB⟩
            simpa [hfind] using hB
          · intro j' hBj'
            have hle := hitTime_le_of_mem B τ ⟨j'.1, lt_trans j'.2 t.2⟩ hBj'
            have hjlt := j'.2
            dsimp at hle
            omega
      dsimp only [indT]
      by_cases hhit : hitTime B τ = t.1
      · rw [if_pos (hchar.mpr hhit), if_pos hhit]
      · rw [if_neg (fun h => hhit (hchar.mp h)), if_neg hhit]
    have hstep := trajDist_prefix_step_exp M π.toHist h
      (fun pre s' => indT pre * ((W ⟨h.1 + 1, by omega⟩ s') ^ 2 -
        ((M.trans h (pre ⟨h.1, by omega⟩).1 (pre ⟨h.1, by omega⟩).2).exp (W ⟨h.1 + 1, by omega⟩)) ^ 2))
    have hL : (trajDist M π.toHist).exp (fun τ =>
        if hitTime B τ = t.1 then
          (W ⟨h.1 + 1, by omega⟩ (τ ⟨h.1 + 1, by omega⟩).1) ^ 2 -
            ((M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).exp (W ⟨h.1 + 1, by omega⟩)) ^ 2
        else 0) =
        (trajDist M π.toHist).exp (fun τ =>
          indT (fun i : Fin (h.1 + 1) => τ ⟨i.1, by omega⟩) *
            ((W ⟨h.1 + 1, by omega⟩ (τ ⟨h.1 + 1, by omega⟩).1) ^ 2 -
              ((M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).exp (W ⟨h.1 + 1, by omega⟩)) ^ 2)) := by
      congr 1; funext τ; rw [hindT_eq τ]; split_ifs <;> ring
    have hR : (trajDist M π.toHist).exp (fun τ =>
        (M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).exp (fun s' =>
          indT (fun i : Fin (h.1 + 1) => τ ⟨i.1, by omega⟩) *
            ((W ⟨h.1 + 1, by omega⟩ s') ^ 2 -
              ((M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).exp (W ⟨h.1 + 1, by omega⟩)) ^ 2))) =
        (trajDist M π.toHist).exp (fun τ =>
          if hitTime B τ = t.1 then
            (M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).var (W ⟨h.1 + 1, by omega⟩)
          else 0) := by
      congr 1; funext τ
      rw [Dist.exp_const_mul, Dist.exp_sub, Dist.exp_const, ← Dist.var_eq_sub_sq, hindT_eq τ]
      split_ifs <;> ring
    rw [hL, hstep, hR]
  have hper_t : ∀ t : Fin (H - 1),
      ∑ h : Fin (H - 1),
        (if t.1 ≤ h.1 then
          (trajDist M π.toHist).exp (fun τ =>
            if hitTime B τ = t.1 then
              (M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).var (W ⟨h.1 + 1, by omega⟩)
            else 0)
        else 0) ≤
      2 * (H : ℝ) ^ 2 * (trajDist M π.toHist).prob (fun τ => hitTime B τ = t.1) := by
    intro t
    have hrew : ∑ h : Fin (H - 1),
        (if t.1 ≤ h.1 then
          (trajDist M π.toHist).exp (fun τ =>
            if hitTime B τ = t.1 then
              (M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).var (W ⟨h.1 + 1, by omega⟩)
            else 0)
        else 0) =
        (trajDist M π.toHist).exp (fun τ =>
          if hitTime B τ = t.1 then
            ∑ h : Fin (H - 1), if t.1 ≤ h.1 then
              (W ⟨h.1 + 1, by omega⟩ (τ ⟨h.1 + 1, by omega⟩).1) ^ 2 -
                ((M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).exp (W ⟨h.1 + 1, by omega⟩)) ^ 2
            else 0
          else 0) := by
      have hsub : ∀ h : Fin (H - 1),
          (if t.1 ≤ h.1 then
            (trajDist M π.toHist).exp (fun τ =>
              if hitTime B τ = t.1 then
                (M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).var (W ⟨h.1 + 1, by omega⟩)
              else 0)
          else 0) =
          (trajDist M π.toHist).exp (fun τ =>
            if hitTime B τ = t.1 then
              if t.1 ≤ h.1 then
                (W ⟨h.1 + 1, by omega⟩ (τ ⟨h.1 + 1, by omega⟩).1) ^ 2 -
                  ((M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).exp (W ⟨h.1 + 1, by omega⟩)) ^ 2
              else 0
            else 0) := by
        intro h
        by_cases hth : t.1 ≤ h.1
        · rw [if_pos hth, htower t h hth]
          congr 1; funext τ; simp [hth]
        · rw [if_neg hth]
          simp [hth, Dist.exp]
      simp_rw [hsub]
      rw [← (trajDist M π.toHist).exp_sum]
      congr 1; funext τ
      by_cases hhit : hitTime B τ = t.1 <;> simp [hhit]
    rw [hrew, Dist.prob_eq_exp_indicator, ← (trajDist M π.toHist).exp_const_mul]
    apply (trajDist M π.toHist).exp_mono_support
    intro τ hτ
    have hact : ∀ h : Fin H, (τ h).2 = π h (τ h).1 := by
      rw [trajDist_detPolicy_pmf] at hτ
      by_contra hnot; rw [if_neg hnot] at hτ; exact lt_irrefl 0 hτ
    by_cases hhit : hitTime B τ = t.1
    · rw [if_pos hhit, if_pos hhit, mul_one]
      have htel : ∑ h : Fin (H - 1), (if t.1 ≤ h.1 then
          (W ⟨h.1 + 1, by omega⟩ (τ ⟨h.1 + 1, by omega⟩).1) ^ 2 -
            ((M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).exp (W ⟨h.1 + 1, by omega⟩)) ^ 2
          else 0) =
          (W ⟨H - 1, by omega⟩ (τ ⟨H - 1, by omega⟩).1) ^ 2 -
          (W ⟨t.1, by omega⟩ (τ ⟨t.1, by omega⟩).1) ^ 2 +
          ∑ h : Fin (H - 1), if t.1 ≤ h.1 then
            (W ⟨h.1, by omega⟩ (τ ⟨h.1, by omega⟩).1) ^ 2 -
              ((M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).exp (W ⟨h.1 + 1, by omega⟩)) ^ 2
          else 0 := by
        let fW : ℕ → ℝ := fun k => if hk : k < H then (W ⟨k, hk⟩ (τ ⟨k, hk⟩).1) ^ 2 else 0
        have hdiff : ∑ h : Fin (H - 1), (if t.1 ≤ h.1 then
            (W ⟨h.1 + 1, by omega⟩ (τ ⟨h.1 + 1, by omega⟩).1) ^ 2 -
            (W ⟨h.1, by omega⟩ (τ ⟨h.1, by omega⟩).1) ^ 2 else 0) =
            (W ⟨H - 1, by omega⟩ (τ ⟨H - 1, by omega⟩).1) ^ 2 -
            (W ⟨t.1, by omega⟩ (τ ⟨t.1, by omega⟩).1) ^ 2 := by
          have hIco : ∑ h : Fin (H - 1), (if t.1 ≤ h.1 then
              (W ⟨h.1 + 1, by omega⟩ (τ ⟨h.1 + 1, by omega⟩).1) ^ 2 -
              (W ⟨h.1, by omega⟩ (τ ⟨h.1, by omega⟩).1) ^ 2 else 0) =
              ∑ k ∈ Finset.Ico t.1 (H - 1), (fW (k + 1) - fW k) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun h _ => h.1)
              (fun h hh => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hh).2, h.2⟩)
              (fun _ _ _ _ heq => Fin.ext heq)
              (fun k hk => ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
              (fun h _ => by simp [fW, show h.1 + 1 < H by omega, show h.1 < H by omega])
          rw [hIco, sum_Ico_sub_succ fW t.1 (H - 1) (le_of_lt t.2)]
          simp [fW, show H - 1 < H by omega, show t.1 < H by omega]
        have hcombine : ∑ h : Fin (H - 1), (if t.1 ≤ h.1 then
            (W ⟨h.1 + 1, by omega⟩ (τ ⟨h.1 + 1, by omega⟩).1) ^ 2 -
              ((M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).exp (W ⟨h.1 + 1, by omega⟩)) ^ 2
            else 0) -
            ∑ h : Fin (H - 1), (if t.1 ≤ h.1 then
              (W ⟨h.1, by omega⟩ (τ ⟨h.1, by omega⟩).1) ^ 2 -
                ((M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).exp (W ⟨h.1 + 1, by omega⟩)) ^ 2
              else 0) =
            ∑ h : Fin (H - 1), (if t.1 ≤ h.1 then
              (W ⟨h.1 + 1, by omega⟩ (τ ⟨h.1 + 1, by omega⟩).1) ^ 2 -
              (W ⟨h.1, by omega⟩ (τ ⟨h.1, by omega⟩).1) ^ 2 else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun h _ => ?_
          split_ifs <;> ring
        linarith
      rw [htel]
      have hterm : ∀ h : Fin (H - 1),
          (if t.1 ≤ h.1 then
            (W ⟨h.1, by omega⟩ (τ ⟨h.1, by omega⟩).1) ^ 2 -
              ((M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).exp (W ⟨h.1 + 1, by omega⟩)) ^ 2
          else 0) ≤ 2 * (H : ℝ) := by
        intro h
        by_cases hth : t.1 ≤ h.1
        · rw [if_pos hth]
          let s := (τ ⟨h.1, by omega⟩).1
          have ha : (τ ⟨h.1, by omega⟩).2 = π ⟨h.1, by omega⟩ s := hact ⟨h.1, by omega⟩
          have hp := hW_pess h s
          have hr1 := r.le_one ⟨h.1, by omega⟩ s (π ⟨h.1, by omega⟩ s)
          have hw0 := (hW_rng ⟨h.1, by omega⟩ s).1
          have hwH := (hW_rng ⟨h.1, by omega⟩ s).2
          have hP0 : 0 ≤ (M.trans h s (π ⟨h.1, by omega⟩ s)).exp (W ⟨h.1 + 1, by omega⟩) :=
            Dist.exp_nonneg _ fun s' => (hW_rng _ s').1
          have hPH : (M.trans h s (π ⟨h.1, by omega⟩ s)).exp (W ⟨h.1 + 1, by omega⟩) ≤ (H : ℝ) :=
            Dist.exp_le_const _ fun s' => (hW_rng _ s').2
          rw [ha]
          have hdiff_le : W ⟨h.1, by omega⟩ s -
              (M.trans h s (π ⟨h.1, by omega⟩ s)).exp (W ⟨h.1 + 1, by omega⟩) ≤ 1 := by linarith
          nlinarith
        · rw [if_neg hth]; positivity
      have hsum_le : ∑ h : Fin (H - 1), (if t.1 ≤ h.1 then
          (W ⟨h.1, by omega⟩ (τ ⟨h.1, by omega⟩).1) ^ 2 -
            ((M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).exp (W ⟨h.1 + 1, by omega⟩)) ^ 2
          else 0) ≤ ((H - 1 : ℕ) : ℝ) * (2 * (H : ℝ)) := by
        calc _ ≤ ∑ _h : Fin (H - 1), (2 * (H : ℝ)) := Finset.sum_le_sum fun h _ => hterm h
          _ = ((H - 1 : ℕ) : ℝ) * (2 * (H : ℝ)) := by simp [nsmul_eq_mul]
      have hlast_sq : (W ⟨H - 1, by omega⟩ (τ ⟨H - 1, by omega⟩).1) ^ 2 ≤ 1 := by
        have h0 := (hW_rng ⟨H - 1, by omega⟩ (τ ⟨H - 1, by omega⟩).1).1
        have h1 := hW_last (τ ⟨H - 1, by omega⟩).1
        nlinarith
      have hwt_sq : 0 ≤ (W ⟨t.1, by omega⟩ (τ ⟨t.1, by omega⟩).1) ^ 2 := sq_nonneg _
      have hH_cast : ((H - 1 : ℕ) : ℝ) = (H : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hH2_r : (2 : ℝ) ≤ (H : ℝ) := Nat.ofNat_le_cast.mpr hH2
      rw [hH_cast] at hsum_le
      nlinarith
    · rw [if_neg hhit, if_neg hhit, mul_zero]
  have hsum_prob : ∑ t : Fin (H - 1), (trajDist M π.toHist).prob (fun τ => hitTime B τ = t.1) =
      (trajDist M π.toHist).prob (fun τ => hitTime B τ < H - 1) := by
    classical
    simp only [Dist.prob]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hlt : hitTime B τ < H - 1
    · rw [if_pos hlt]
      rw [Finset.sum_eq_single (⟨hitTime B τ, hlt⟩ : Fin (H - 1))]
      · simp
      · intro t _ hne
        have : hitTime B τ ≠ t.1 := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hlt]
      refine Finset.sum_eq_zero fun t _ => ?_
      have : hitTime B τ ≠ t.1 := fun h => hlt (h ▸ t.2)
      simp [this]
  calc _ ≤ ∑ t : Fin (H - 1), ∑ h : Fin (H - 1),
          (if t.1 ≤ h.1 then
            (trajDist M π.toHist).exp (fun τ =>
              if hitTime B τ = t.1 then
                (M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).var (W ⟨h.1 + 1, by omega⟩)
              else 0)
          else 0) := h2
    _ ≤ ∑ t : Fin (H - 1), 2 * (H : ℝ) ^ 2 * (trajDist M π.toHist).prob (fun τ => hitTime B τ = t.1) :=
        Finset.sum_le_sum fun t _ => hper_t t
    _ = 2 * (H : ℝ) ^ 2 * ∑ t : Fin (H - 1), (trajDist M π.toHist).prob (fun τ => hitTime B τ = t.1) :=
        (Finset.mul_sum _ _ _).symm
    _ = 2 * (H : ℝ) ^ 2 * (trajDist M π.toHist).prob (fun τ => hitTime B τ < H - 1) := by rw [hsum_prob]

lemma lemma_2_5_global_variance {S A H : ℕ} (M : MDP S A H) (hH2 : 2 ≤ H)
    (π : DetPolicy S A H) (r : Reward S A H) (W : Fin H → Fin S → ℝ)
    (hW_rng : ∀ h s, 0 ≤ W h s ∧ W h s ≤ (H : ℝ))
    (hW_last : ∀ s, W ⟨H - 1, by omega⟩ s ≤ 1)
    (hW_pess : ∀ (h : Fin (H - 1)) (s : Fin S),
      W ⟨h.1, by omega⟩ s ≤ r.val ⟨h.1, by omega⟩ s (π ⟨h.1, by omega⟩ s) +
        (M.trans h s (π ⟨h.1, by omega⟩ s)).exp (W ⟨h.1 + 1, by omega⟩)) :
    ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        occupancy M π.toHist ⟨h.1, by omega⟩ s a * (M.trans h s a).var (W ⟨h.1 + 1, by omega⟩) ≤
      2 * (H : ℝ) ^ 2 := by
  have h := lemma_2_5_stopping_time_variance M hH2 π r W hW_rng hW_last hW_pess (fun _ _ _ => True)
  simp only [↓reduceIte] at h
  have hp : (trajDist M π.toHist).prob (fun τ => hitTime (fun _ _ _ => True) τ < H - 1) ≤ 1 :=
    (trajDist M π.toHist).prob_le_one _
  nlinarith

-- Section 11: General Adaptive Multi-Episode Interaction & Reward-Agnostic Learner Model

structure EpisodeKernel (S A H : ℕ) where
  seedType : Type
  [fintype : Fintype seedType]
  [decEq : DecidableEq seedType]
  seedDist : Dist seedType
  policy : seedType → HistPolicy S A H

attribute [instance] EpisodeKernel.fintype EpisodeKernel.decEq

def EpisodeKernel.trajDist {S A H : ℕ} (M : MDP S A H) (K : EpisodeKernel S A H) :
    Dist (Traj S A H) :=
  (K.seedDist.bind (fun z => FrontierRL.RewardAgnostic160.trajDist M (K.policy z))).map Prod.snd

def EpisodeKernel.ofDet {S A H : ℕ} (π : DetPolicy S A H) : EpisodeKernel S A H where
  seedType := Unit
  seedDist := Dist.dirac ()
  policy _ := π.toHist

lemma EpisodeKernel.ofDet_trajDist {S A H : ℕ} (M : MDP S A H) (π : DetPolicy S A H) :
    (EpisodeKernel.ofDet π).trajDist M = FrontierRL.RewardAgnostic160.trajDist M π.toHist := by
  apply Dist.ext; funext τ
  simp only [EpisodeKernel.trajDist, EpisodeKernel.ofDet, Dist.map, Dist.bind, Dist.dirac]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp

def EpisodeKernel.ofMixture {S A H : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (πs : ι → DetPolicy S A H) : EpisodeKernel S A H where
  seedType := ι
  seedDist := Dist.unif
  policy i := (πs i).toHist

lemma EpisodeKernel.ofMixture_exp {S A H : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : MDP S A H) (πs : ι → DetPolicy S A H) (f : Traj S A H → ℝ) :
    ((EpisodeKernel.ofMixture πs).trajDist M).exp f =
      (∑ i : ι, (FrontierRL.RewardAgnostic160.trajDist M (πs i).toHist).exp f) /
        (Fintype.card ι : ℝ) := by
  unfold EpisodeKernel.trajDist EpisodeKernel.ofMixture
  rw [Dist.map_exp, Dist.bind_exp]
  simp only [Dist.exp, Dist.unif]
  conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma EpisodeKernel.ofMixture_prob {S A H : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : MDP S A H) (πs : ι → DetPolicy S A H) (E : Traj S A H → Prop) :
    ((EpisodeKernel.ofMixture πs).trajDist M).prob E =
      (∑ i : ι, (FrontierRL.RewardAgnostic160.trajDist M (πs i).toHist).prob E) /
        (Fintype.card ι : ℝ) := by
  classical
  rw [Dist.prob_eq_exp_indicator, EpisodeKernel.ofMixture_exp]
  congr 1; refine Finset.sum_congr rfl fun i _ => (Dist.prob_eq_exp_indicator _ _).symm

structure AdaptiveExplorer (S A H N : ℕ) where
  epKernel : (k : Fin N) → (Fin k.1 → Traj S A H) → EpisodeKernel S A H

def rolloutPrefixPMF {S A H N : ℕ} (M : MDP S A H) (E : AdaptiveExplorer S A H N) :
    (k : ℕ) → k ≤ N → (Fin k → Traj S A H) → ℝ
  | 0, _, _ => 1
  | k + 1, hk, D =>
      let pre : Fin k → Traj S A H := fun i => D i.castSucc
      rolloutPrefixPMF M E k (by omega) pre *
        ((E.epKernel ⟨k, hk⟩ pre).trajDist M).pmf (D (Fin.last k))

lemma rolloutPrefixPMF_nonneg {S A H N : ℕ} (M : MDP S A H) (E : AdaptiveExplorer S A H N) :
    ∀ (k : ℕ) (hk : k ≤ N) (D : Fin k → Traj S A H), 0 ≤ rolloutPrefixPMF M E k hk D
  | 0, _, _ => by simp [rolloutPrefixPMF]
  | k + 1, hk, D => mul_nonneg (rolloutPrefixPMF_nonneg M E k (by omega) _)
      (((E.epKernel ⟨k, hk⟩ _).trajDist M).nonneg _)

lemma rolloutPrefixPMF_sum_step {S A H N : ℕ} (M : MDP S A H) (E : AdaptiveExplorer S A H N)
    (k : ℕ) (hk : k + 1 ≤ N) (f : (Fin k → Traj S A H) → Traj S A H → ℝ) :
    ∑ D : Fin (k + 1) → Traj S A H,
        rolloutPrefixPMF M E (k + 1) hk D * f (fun i => D i.castSucc) (D (Fin.last k)) =
      ∑ pre : Fin k → Traj S A H, rolloutPrefixPMF M E k (by omega) pre *
        ((E.epKernel ⟨k, hk⟩ pre).trajDist M).exp (f pre) := by
  rw [← Equiv.sum_comp (snocEquiv k).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun pre _ => ?_
  have hcast : ∀ τ, (fun i : Fin k => (snocEquiv k).symm (pre, τ) i.castSucc) = pre := by
    intro τ; funext i; simp [snocEquiv]
  have hlast : ∀ τ, (snocEquiv k).symm (pre, τ) (Fin.last k) = τ := by
    intro τ; simp [snocEquiv]
  simp only [rolloutPrefixPMF, hcast, hlast, Dist.exp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => by ring

lemma rolloutPrefixPMF_sum_eq_one {S A H N : ℕ} (M : MDP S A H) (E : AdaptiveExplorer S A H N) :
    ∀ (k : ℕ) (hk : k ≤ N), ∑ D : Fin k → Traj S A H, rolloutPrefixPMF M E k hk D = 1
  | 0, _ => by simp [rolloutPrefixPMF]
  | k + 1, hk => by
      have h := rolloutPrefixPMF_sum_step M E k hk (fun _ _ => 1)
      simp only [mul_one, Dist.exp_const] at h
      rw [h]
      exact rolloutPrefixPMF_sum_eq_one M E k (by omega)

def rolloutPrefixDist {S A H N : ℕ} (M : MDP S A H) (E : AdaptiveExplorer S A H N)
    (k : ℕ) (hk : k ≤ N) : Dist (Fin k → Traj S A H) where
  pmf := rolloutPrefixPMF M E k hk
  nonneg := rolloutPrefixPMF_nonneg M E k hk
  sum_eq_one := rolloutPrefixPMF_sum_eq_one M E k hk

def rolloutDist {S A H N : ℕ} (M : MDP S A H) (E : AdaptiveExplorer S A H N) :
    Dist (Fin N → Traj S A H) :=
  rolloutPrefixDist M E N (le_refl N)

lemma rolloutPrefix_marginal {S A H N : ℕ} (M : MDP S A H) (E : AdaptiveExplorer S A H N) :
    ∀ (k m : ℕ) (hkm : k ≤ m) (hm : m ≤ N) (f : (Fin k → Traj S A H) → ℝ),
      (rolloutPrefixDist M E m hm).exp (fun D => f (fun i => D ⟨i.1, lt_of_lt_of_le i.2 hkm⟩)) =
        (rolloutPrefixDist M E k (le_trans hkm hm)).exp f := by
  intro k m hkm hm f
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkm
  subst hd
  induction d with
  | zero => simp [rolloutPrefixDist, Dist.exp]
  | succ r ih =>
    have hst := rolloutPrefixPMF_sum_step M E (k + r) hm
      (fun pre _ => f (fun i => pre ⟨i.1, by omega⟩))
    simp only [Dist.exp_const] at hst
    have h1 : (rolloutPrefixDist M E (k + r + 1) hm).exp
        (fun D => f (fun i => D ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩)) =
        (rolloutPrefixDist M E (k + r) (by omega)).exp (fun pre => f (fun i => pre ⟨i.1, by omega⟩)) := by
      simpa [rolloutPrefixDist, Dist.exp] using hst
    exact h1.trans (ih (by omega) (by omega))

-- Master Conditional Expectation Lemma 1 (Episode-level conditioning)

lemma rollout_condExp_ep {S A H N : ℕ} (M : MDP S A H) (E : AdaptiveExplorer S A H N)
    (k : Fin N) (f : (Fin k.1 → Traj S A H) → Traj S A H → ℝ)
    (D : Fin N → Traj S A H) (hpos : 0 < (rolloutDist M E).pmf D) :
    let πk : (Fin N → Traj S A H) → (Fin k.1 → Traj S A H) :=
      fun ω i => ω ⟨i.1, lt_trans i.2 k.2⟩
    Dist.condExp (rolloutDist M E) πk (fun ω => f (πk ω) (ω k)) D =
      ((E.epKernel k (πk D)).trajDist M).exp (f (πk D)) := by
  intro πk
  let pre₀ : Fin k.1 → Traj S A H := πk D
  have hfiber_sum : ∀ (g : (Fin (k.1 + 1) → Traj S A H) → ℝ),
      ∑ ω : Fin N → Traj S A H with πk ω = pre₀,
        (rolloutDist M E).pmf ω * g (fun i => ω ⟨i.1, by omega⟩) =
      rolloutPrefixPMF M E k.1 (le_of_lt k.2) pre₀ *
        ((E.epKernel k pre₀).trajDist M).exp (fun τ => g (Fin.snoc pre₀ τ)) := by
    intro g
    have h1 : ∑ ω : Fin N → Traj S A H with πk ω = pre₀,
        (rolloutDist M E).pmf ω * g (fun i => ω ⟨i.1, by omega⟩) =
        (rolloutDist M E).exp (fun ω => if πk ω = pre₀ then g (fun i => ω ⟨i.1, by omega⟩) else 0) := by
      simp only [Dist.exp, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    rw [h1]
    have hm := rolloutPrefix_marginal M E (k.1 + 1) N (Nat.succ_le_of_lt k.2) (le_refl N)
      (fun σ => if (fun i : Fin k.1 => σ i.castSucc) = pre₀ then g σ else 0)
    have h2 : (rolloutDist M E).exp (fun ω => if πk ω = pre₀ then g (fun i => ω ⟨i.1, by omega⟩) else 0) =
        (rolloutPrefixDist M E (k.1 + 1) (Nat.succ_le_of_lt k.2)).exp
          (fun σ => if (fun i : Fin k.1 => σ i.castSucc) = pre₀ then g σ else 0) := hm
    rw [h2]
    have hst := rolloutPrefixPMF_sum_step M E k.1 (Nat.succ_le_of_lt k.2)
      (fun pre τ => if pre = pre₀ then g (Fin.snoc pre τ) else 0)
    have h3 : (rolloutPrefixDist M E (k.1 + 1) (Nat.succ_le_of_lt k.2)).exp
        (fun σ => if (fun i : Fin k.1 => σ i.castSucc) = pre₀ then g σ else 0) =
        ∑ pre : Fin k.1 → Traj S A H, rolloutPrefixPMF M E k.1 (le_of_lt k.2) pre *
          ((E.epKernel k pre).trajDist M).exp (fun τ => if pre = pre₀ then g (Fin.snoc pre τ) else 0) := by
      have hsnoc : ∀ σ : Fin (k.1 + 1) → Traj S A H,
          Fin.snoc (fun i : Fin k.1 => σ i.castSucc) (σ (Fin.last k.1)) = σ :=
        fun σ => (snocEquiv k.1).left_inv σ
      simpa [rolloutPrefixDist, Dist.exp, hsnoc] using hst
    rw [h3]
    rw [Finset.sum_eq_single pre₀]
    · simp
    · intro pre _ hne
      simp [hne, Dist.exp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmass : Dist.atomMass (rolloutDist M E) πk pre₀ = rolloutPrefixPMF M E k.1 (le_of_lt k.2) pre₀ := by
    have h := hfiber_sum (fun _ => 1)
    simp only [mul_one, Dist.exp_const] at h
    exact h
  have hmass_pos : 0 < Dist.atomMass (rolloutDist M E) πk pre₀ := by
    have hle : (rolloutDist M E).pmf D ≤ Dist.atomMass (rolloutDist M E) πk pre₀ :=
      Finset.single_le_sum (fun ω _ => (rolloutDist M E).nonneg ω)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ D, rfl⟩)
    linarith
  have hnum : ∑ ω : Fin N → Traj S A H with πk ω = pre₀,
      (rolloutDist M E).pmf ω * f (πk ω) (ω k) =
      rolloutPrefixPMF M E k.1 (le_of_lt k.2) pre₀ *
        ((E.epKernel k pre₀).trajDist M).exp (f pre₀) := by
    have h := hfiber_sum (fun σ => f (fun i => σ i.castSucc) (σ (Fin.last k.1)))
    have hR : (fun τ => f (fun i => Fin.snoc (α := fun _ => Traj S A H) pre₀ τ i.castSucc)
        (Fin.snoc (α := fun _ => Traj S A H) pre₀ τ (Fin.last k.1))) = f pre₀ := by
      funext τ; simp
    simpa [hR] using h
  simp only [Dist.condExp]
  change (if Dist.atomMass (rolloutDist M E) πk pre₀ = 0 then 0
    else (∑ ω : Fin N → Traj S A H with πk ω = pre₀, (rolloutDist M E).pmf ω * f (πk ω) (ω k)) /
      Dist.atomMass (rolloutDist M E) πk pre₀) = ((E.epKernel k pre₀).trajDist M).exp (f pre₀)
  rw [if_neg (ne_of_gt hmass_pos), hnum, hmass]
  have hne : rolloutPrefixPMF M E k.1 (le_of_lt k.2) pre₀ ≠ 0 := by
    rw [← hmass]; exact ne_of_gt hmass_pos
  field_simp [hne]

-- Master Conditional Expectation Lemma 2 (Within-episode step conditioning)

lemma rollout_condExp_step {S A H N : ℕ} (M : MDP S A H)
    (πep : (k : Fin N) → (Fin k.1 → Traj S A H) → DetPolicy S A H)
    (k : Fin N) (h : Fin (H - 1))
    (f : (Fin k.1 → Traj S A H) × (Fin (h.1 + 1) → Fin S × Fin A) → Fin S → ℝ)
    (D : Fin N → Traj S A H)
    (hpos : 0 < (rolloutDist M ⟨fun k' pre => EpisodeKernel.ofDet (πep k' pre)⟩).pmf D) :
    let E : AdaptiveExplorer S A H N := ⟨fun k' pre => EpisodeKernel.ofDet (πep k' pre)⟩
    let πkh : (Fin N → Traj S A H) → (Fin k.1 → Traj S A H) × (Fin (h.1 + 1) → Fin S × Fin A) :=
      fun ω => (fun i => ω ⟨i.1, lt_trans i.2 k.2⟩, fun j => ω k ⟨j.1, by omega⟩)
    Dist.condExp (rolloutDist M E) πkh
      (fun ω => f (πkh ω) (ω k ⟨h.1 + 1, by omega⟩).1) D =
      (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp (f (πkh D)) := by
  intro E πkh
  let pre₀ : Fin k.1 → Traj S A H := (πkh D).1
  let seg₀ : Fin (h.1 + 1) → Fin S × Fin A := (πkh D).2
  have hfiber_sum : ∀ (g : (Fin (h.1 + 2) → Fin S × Fin A) → ℝ),
      ∑ ω : Fin N → Traj S A H with πkh ω = (pre₀, seg₀),
        (rolloutDist M E).pmf ω * g (fun j => ω k ⟨j.1, by omega⟩) =
      rolloutPrefixPMF M E k.1 (le_of_lt k.2) pre₀ *
        trajPrefixPMF M (πep k pre₀).toHist (h.1 + 1) (by omega) seg₀ *
        (M.trans h (seg₀ ⟨h.1, by omega⟩).1 (seg₀ ⟨h.1, by omega⟩).2).exp (fun s' =>
          ((πep k pre₀).toHist ⟨h.1 + 1, by omega⟩ seg₀ s').exp
            (fun a' => g (Fin.snoc seg₀ (s', a')))) := by
    intro g
    have h1 : ∑ ω : Fin N → Traj S A H with πkh ω = (pre₀, seg₀),
        (rolloutDist M E).pmf ω * g (fun j => ω k ⟨j.1, by omega⟩) =
        (rolloutDist M E).exp (fun ω =>
          if πkh ω = (pre₀, seg₀) then g (fun j => ω k ⟨j.1, by omega⟩) else 0) := by
      simp only [Dist.exp, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    rw [h1]
    have hm := rolloutPrefix_marginal M E (k.1 + 1) N (Nat.succ_le_of_lt k.2) (le_refl N)
      (fun σ => if (fun i : Fin k.1 => σ i.castSucc) = pre₀ ∧
          (fun j : Fin (h.1 + 1) => σ (Fin.last k.1) ⟨j.1, by omega⟩) = seg₀ then
        g (fun j => σ (Fin.last k.1) ⟨j.1, by omega⟩) else 0)
    have h2 : (rolloutDist M E).exp (fun ω =>
        if πkh ω = (pre₀, seg₀) then g (fun j => ω k ⟨j.1, by omega⟩) else 0) =
        (rolloutPrefixDist M E (k.1 + 1) (Nat.succ_le_of_lt k.2)).exp (fun σ =>
          if (fun i : Fin k.1 => σ i.castSucc) = pre₀ ∧
              (fun j : Fin (h.1 + 1) => σ (Fin.last k.1) ⟨j.1, by omega⟩) = seg₀ then
            g (fun j => σ (Fin.last k.1) ⟨j.1, by omega⟩) else 0) := by
      convert hm using 2
      funext ω; simp only [πkh, Prod.ext_iff]; rfl
    rw [h2]
    have hst := rolloutPrefixPMF_sum_step M E k.1 (Nat.succ_le_of_lt k.2)
      (fun pre τ => if pre = pre₀ ∧ (fun j : Fin (h.1 + 1) => τ ⟨j.1, by omega⟩) = seg₀ then
        g (fun j => τ ⟨j.1, by omega⟩) else 0)
    have h3 : (rolloutPrefixDist M E (k.1 + 1) (Nat.succ_le_of_lt k.2)).exp (fun σ =>
        if (fun i : Fin k.1 => σ i.castSucc) = pre₀ ∧
            (fun j : Fin (h.1 + 1) => σ (Fin.last k.1) ⟨j.1, by omega⟩) = seg₀ then
          g (fun j => σ (Fin.last k.1) ⟨j.1, by omega⟩) else 0) =
        rolloutPrefixPMF M E k.1 (le_of_lt k.2) pre₀ *
          (trajDist M (πep k pre₀).toHist).exp (fun τ =>
            if (fun j : Fin (h.1 + 1) => τ ⟨j.1, by omega⟩) = seg₀ then
              g (fun j => τ ⟨j.1, by omega⟩) else 0) := by
      have htmp : (rolloutPrefixDist M E (k.1 + 1) (Nat.succ_le_of_lt k.2)).exp (fun σ =>
          if (fun i : Fin k.1 => σ i.castSucc) = pre₀ ∧
              (fun j : Fin (h.1 + 1) => σ (Fin.last k.1) ⟨j.1, by omega⟩) = seg₀ then
            g (fun j => σ (Fin.last k.1) ⟨j.1, by omega⟩) else 0) =
          ∑ pre : Fin k.1 → Traj S A H, rolloutPrefixPMF M E k.1 (le_of_lt k.2) pre *
            ((E.epKernel k pre).trajDist M).exp (fun τ =>
              if pre = pre₀ ∧ (fun j : Fin (h.1 + 1) => τ ⟨j.1, by omega⟩) = seg₀ then
                g (fun j => τ ⟨j.1, by omega⟩) else 0) := by
        simpa [rolloutPrefixDist, Dist.exp] using hst
      rw [htmp, Finset.sum_eq_single pre₀]
      · simp [E, EpisodeKernel.ofDet_trajDist]
      · intro pre _ hne
        simp [hne, Dist.exp]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [h3]
    have hm2 := trajPrefix_marginal M (πep k pre₀).toHist (h.1 + 2) H (by omega) (le_refl H)
      (fun ρ => if (fun j : Fin (h.1 + 1) => ρ j.castSucc) = seg₀ then g ρ else 0)
    have h4 : (trajDist M (πep k pre₀).toHist).exp (fun τ =>
        if (fun j : Fin (h.1 + 1) => τ ⟨j.1, by omega⟩) = seg₀ then
          g (fun j => τ ⟨j.1, by omega⟩) else 0) =
        (trajPrefixDist M (πep k pre₀).toHist (h.1 + 2) (by omega)).exp (fun ρ =>
          if (fun j : Fin (h.1 + 1) => ρ j.castSucc) = seg₀ then g ρ else 0) := hm2
    rw [h4]
    have hst2 := trajPrefixPMF_sum_step M (πep k pre₀).toHist (h.1 + 1) (by omega)
      (fun seg sa => if seg = seg₀ then g (Fin.snoc seg sa) else 0)
    have hsnoc2 : ∀ ρ : Fin (h.1 + 2) → Fin S × Fin A,
        Fin.snoc (fun j : Fin (h.1 + 1) => ρ j.castSucc) (ρ (Fin.last (h.1 + 1))) = ρ :=
      fun ρ => (snocEquiv (h.1 + 1)).left_inv ρ
    have h5 : (trajPrefixDist M (πep k pre₀).toHist (h.1 + 2) (by omega)).exp (fun ρ =>
        if (fun j : Fin (h.1 + 1) => ρ j.castSucc) = seg₀ then g ρ else 0) =
        trajPrefixPMF M (πep k pre₀).toHist (h.1 + 1) (by omega) seg₀ *
          (M.trans h (seg₀ ⟨h.1, by omega⟩).1 (seg₀ ⟨h.1, by omega⟩).2).exp (fun s' =>
            ((πep k pre₀).toHist ⟨h.1 + 1, by omega⟩ seg₀ s').exp
              (fun a' => g (Fin.snoc seg₀ (s', a')))) := by
      have htmp2 : (trajPrefixDist M (πep k pre₀).toHist (h.1 + 2) (by omega)).exp (fun ρ =>
          if (fun j : Fin (h.1 + 1) => ρ j.castSucc) = seg₀ then g ρ else 0) =
          ∑ seg : Fin (h.1 + 1) → Fin S × Fin A,
            trajPrefixPMF M (πep k pre₀).toHist (h.1 + 1) (by omega) seg *
              (M.trans h (seg ⟨h.1, by omega⟩).1 (seg ⟨h.1, by omega⟩).2).exp (fun s' =>
                ((πep k pre₀).toHist ⟨h.1 + 1, by omega⟩ seg s').exp
                  (fun a' => if seg = seg₀ then g (Fin.snoc seg (s', a')) else 0)) := by
        have hne : h.1 + 1 ≠ 0 := Nat.succ_ne_zero _
        simp only [hne, ↓reduceDIte, Nat.add_sub_cancel] at hst2
        simpa [trajPrefixDist, Dist.exp, hsnoc2] using hst2
      rw [htmp2, Finset.sum_eq_single seg₀]
      · simp
      · intro seg _ hne
        simp [hne, Dist.exp]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [h5, mul_assoc]
  have hmass : Dist.atomMass (rolloutDist M E) πkh (pre₀, seg₀) =
      rolloutPrefixPMF M E k.1 (le_of_lt k.2) pre₀ *
        trajPrefixPMF M (πep k pre₀).toHist (h.1 + 1) (by omega) seg₀ := by
    have h1 := hfiber_sum (fun _ => 1)
    simp only [mul_one, Dist.exp_const] at h1
    exact h1
  have hmass_pos : 0 < Dist.atomMass (rolloutDist M E) πkh (pre₀, seg₀) := by
    have hle : (rolloutDist M E).pmf D ≤ Dist.atomMass (rolloutDist M E) πkh (pre₀, seg₀) :=
      Finset.single_le_sum (fun ω _ => (rolloutDist M E).nonneg ω)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ D, rfl⟩)
    linarith
  have hnum : ∑ ω : Fin N → Traj S A H with πkh ω = (pre₀, seg₀),
      (rolloutDist M E).pmf ω * f (πkh ω) (ω k ⟨h.1 + 1, by omega⟩).1 =
      rolloutPrefixPMF M E k.1 (le_of_lt k.2) pre₀ *
        trajPrefixPMF M (πep k pre₀).toHist (h.1 + 1) (by omega) seg₀ *
        (M.trans h (seg₀ ⟨h.1, by omega⟩).1 (seg₀ ⟨h.1, by omega⟩).2).exp (f (pre₀, seg₀)) := by
    have h1 := hfiber_sum (fun ρ => f (pre₀, seg₀) (ρ (Fin.last (h.1 + 1))).1)
    simp only [Fin.snoc_last, Dist.exp_const] at h1
    have hL : ∑ ω : Fin N → Traj S A H with πkh ω = (pre₀, seg₀),
        (rolloutDist M E).pmf ω * f (πkh ω) (ω k ⟨h.1 + 1, by omega⟩).1 =
        ∑ ω : Fin N → Traj S A H with πkh ω = (pre₀, seg₀),
          (rolloutDist M E).pmf ω * f (pre₀, seg₀) (ω k ⟨h.1 + 1, by omega⟩).1 := by
      refine Finset.sum_congr rfl fun ω hω => ?_
      rw [(Finset.mem_filter.mp hω).2]
    rw [hL]
    exact h1
  simp only [Dist.condExp]
  change (if Dist.atomMass (rolloutDist M E) πkh (pre₀, seg₀) = 0 then 0
    else (∑ ω : Fin N → Traj S A H with πkh ω = (pre₀, seg₀),
      (rolloutDist M E).pmf ω * f (πkh ω) (ω k ⟨h.1 + 1, by omega⟩).1) /
      Dist.atomMass (rolloutDist M E) πkh (pre₀, seg₀)) =
    (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp (f (pre₀, seg₀))
  rw [if_neg (ne_of_gt hmass_pos), hnum, hmass]
  have hne : rolloutPrefixPMF M E k.1 (le_of_lt k.2) pre₀ *
      trajPrefixPMF M (πep k pre₀).toHist (h.1 + 1) (by omega) seg₀ ≠ 0 := by
    rw [← hmass]; exact ne_of_gt hmass_pos
  have hseg : seg₀ ⟨h.1, by omega⟩ = D k ⟨h.1, by omega⟩ := rfl
  rw [hseg, mul_div_cancel_left₀ _ hne]

-- Split-dataset factorization for sequential blocks

def splitTrajEquiv {S A H N₁ N₂ : ℕ} :
    (Fin (N₁ + N₂) → Traj S A H) ≃ (Fin N₁ → Traj S A H) × (Fin N₂ → Traj S A H) where
  toFun D := (fun i => D ⟨i.1, by omega⟩, fun j => D ⟨N₁ + j.1, by omega⟩)
  invFun p k := if hk : k.1 < N₁ then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - N₁, by omega⟩
  left_inv D := by
    funext k
    by_cases hk : k.1 < N₁
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
  right_inv p := Prod.ext
    (funext fun i => by simp [i.2])
    (funext fun j => by
      have hnot : ¬ N₁ + j.1 < N₁ := by omega
      simp only [hnot, ↓reduceDIte]
      have hEq : (⟨N₁ + j.1 - N₁, by omega⟩ : Fin N₂) = j := Fin.ext (Nat.add_sub_cancel_left N₁ j.1)
      rw [hEq])

def concatExplorer {S A H N₁ N₂ : ℕ}
    (E₁ : AdaptiveExplorer S A H N₁)
    (E₂ : (Fin N₁ → Traj S A H) → AdaptiveExplorer S A H N₂) :
    AdaptiveExplorer S A H (N₁ + N₂) where
  epKernel k pre :=
    if hk : k.1 < N₁ then
      E₁.epKernel ⟨k.1, hk⟩ (fun i : Fin k.1 => pre ⟨i.1, i.2⟩)
    else
      (E₂ (fun i : Fin N₁ => pre ⟨i.1, by omega⟩)).epKernel ⟨k.1 - N₁, by omega⟩
        (fun j : Fin (k.1 - N₁) => pre ⟨N₁ + j.1, by omega⟩)

lemma rolloutDist_concat_eq_bind {S A H N₁ N₂ : ℕ} (M : MDP S A H)
    (E₁ : AdaptiveExplorer S A H N₁)
    (E₂ : (Fin N₁ → Traj S A H) → AdaptiveExplorer S A H N₂) :
    (rolloutDist M (concatExplorer E₁ E₂)).map splitTrajEquiv =
      (rolloutDist M E₁).bind (fun D₁ => rolloutDist M (E₂ D₁)) := by
  have hpmf : ∀ (k : ℕ) (hk : k ≤ N₂) (D₁ : Fin N₁ → Traj S A H) (D₂ : Fin k → Traj S A H),
      rolloutPrefixPMF M (concatExplorer E₁ E₂) (N₁ + k) (by omega)
        (splitTrajEquiv.symm (D₁, D₂)) =
      rolloutPrefixPMF M E₁ N₁ (le_refl N₁) D₁ *
        rolloutPrefixPMF M (E₂ D₁) k hk D₂ := by
    intro k
    induction k with
    | zero =>
      intro hk D₁ D₂
      simp only [Nat.add_zero, rolloutPrefixPMF, mul_one]
      have heq : ∀ (m : ℕ) (hm : m ≤ N₁) (σ : Fin m → Traj S A H),
          rolloutPrefixPMF M (concatExplorer E₁ E₂) m (by omega) σ =
            rolloutPrefixPMF M E₁ m hm σ := by
        intro m
        induction m with
        | zero => intro _ _; simp [rolloutPrefixPMF]
        | succ r ihr =>
          intro hm σ
          rw [rolloutPrefixPMF, rolloutPrefixPMF, ihr (by omega)]
          congr 1
          dsimp only [concatExplorer]
          rw [dif_pos (by omega)]
      rw [heq N₁ (le_refl N₁)]
      congr 1; funext i; simp [splitTrajEquiv]
    | succ r ih =>
      intro hk D₁ D₂
      have hcast_eq : (fun i : Fin (N₁ + r) =>
          (splitTrajEquiv (S := S) (A := A) (H := H) (N₁ := N₁) (N₂ := r + 1)).symm (D₁, D₂) i.castSucc) =
          (splitTrajEquiv (S := S) (A := A) (H := H) (N₁ := N₁) (N₂ := r)).symm (D₁, fun j => D₂ j.castSucc) := by
        funext i
        dsimp only [splitTrajEquiv, Equiv.coe_fn_symm_mk, Fin.coe_castSucc]
        by_cases hi : i.1 < N₁
        · rw [dif_pos hi, dif_pos hi]
        · rw [dif_neg hi, dif_neg hi]; rfl
      have hlast_eq : (splitTrajEquiv (S := S) (A := A) (H := H) (N₁ := N₁) (N₂ := r + 1)).symm
          (D₁, D₂) (Fin.last (N₁ + r)) = D₂ (Fin.last r) := by
        have hnot : ¬ N₁ + r < N₁ := by omega
        dsimp only [splitTrajEquiv, Equiv.coe_fn_symm_mk, Fin.val_last]
        rw [dif_neg hnot]
        congr 1; exact Fin.ext (by dsimp; omega)
      have hpre1 : (fun i : Fin N₁ =>
          (splitTrajEquiv (S := S) (A := A) (H := H) (N₁ := N₁) (N₂ := r)).symm
            (D₁, fun j => D₂ j.castSucc) ⟨i.1, by omega⟩) = D₁ := by
        funext i; dsimp only [splitTrajEquiv, Equiv.coe_fn_symm_mk]; rw [dif_pos i.2]
      have hpre2 : (fun j : Fin r =>
          (splitTrajEquiv (S := S) (A := A) (H := H) (N₁ := N₁) (N₂ := r)).symm
            (D₁, fun j => D₂ j.castSucc) ⟨N₁ + j.1, by omega⟩) = fun j => D₂ j.castSucc := by
        funext j
        have hnot : ¬ N₁ + j.1 < N₁ := by omega
        dsimp only [splitTrajEquiv, Equiv.coe_fn_symm_mk]
        rw [dif_neg hnot]
        congr 1; exact Fin.ext (by dsimp; omega)
      have hstep_L : rolloutPrefixPMF M (concatExplorer E₁ E₂) (N₁ + (r + 1)) (by omega)
          (splitTrajEquiv.symm (D₁, D₂)) =
          rolloutPrefixPMF M (concatExplorer E₁ E₂) (N₁ + r) (by omega)
            (fun i => (splitTrajEquiv (S := S) (A := A) (H := H) (N₁ := N₁) (N₂ := r + 1)).symm (D₁, D₂) i.castSucc) *
          (((concatExplorer E₁ E₂).epKernel ⟨N₁ + r, by omega⟩
            (fun i => (splitTrajEquiv (S := S) (A := A) (H := H) (N₁ := N₁) (N₂ := r + 1)).symm (D₁, D₂) i.castSucc)).trajDist M).pmf
            ((splitTrajEquiv (S := S) (A := A) (H := H) (N₁ := N₁) (N₂ := r + 1)).symm (D₁, D₂) (Fin.last (N₁ + r))) := rfl
      rw [hstep_L, hcast_eq, hlast_eq, ih (by omega) D₁ (fun j => D₂ j.castSucc),
        rolloutPrefixPMF, mul_assoc]
      congr 1
      have hkern : (concatExplorer E₁ E₂).epKernel ⟨N₁ + r, by omega⟩
          ((splitTrajEquiv (S := S) (A := A) (H := H) (N₁ := N₁) (N₂ := r)).symm (D₁, fun j => D₂ j.castSucc)) =
          (E₂ D₁).epKernel ⟨r, hk⟩ (fun j => D₂ j.castSucc) := by
        dsimp only [concatExplorer]
        rw [dif_neg (by omega : ¬ N₁ + r < N₁)]
        have hsub : N₁ + r - N₁ = r := Nat.add_sub_cancel_left N₁ r
        have hp1 : (fun i : Fin N₁ =>
            (splitTrajEquiv (S := S) (A := A) (H := H) (N₁ := N₁) (N₂ := r)).symm
              (D₁, fun j => D₂ j.castSucc) ⟨i.1, by omega⟩) = D₁ := hpre1
        rw [hp1]
        have hEq_k : ∀ (q : ℕ) (hq : q = r) (hq2 : q < N₂) (f : Fin q → Traj S A H),
            (∀ (j : Fin q), f j = D₂ ⟨j.1, by omega⟩) →
            (E₂ D₁).epKernel ⟨q, hq2⟩ f = (E₂ D₁).epKernel ⟨r, hk⟩ (fun j => D₂ j.castSucc) := by
          intro q hq hq2 f hf
          subst hq
          congr 1
          funext j
          exact hf j
        exact hEq_k (N₁ + r - N₁) hsub (by omega) _ (fun j => by
          have := congrFun hpre2 ⟨j.1, by omega⟩
          exact this)
      rw [hkern]
  apply Dist.ext; funext ⟨D₁, D₂⟩
  simp only [Dist.map, Dist.bind, rolloutDist, rolloutPrefixDist]
  have hfilt : Finset.univ.filter (fun x => splitTrajEquiv x = (D₁, D₂)) =
      {splitTrajEquiv.symm (D₁, D₂)} := by
    ext x; simp [Equiv.apply_eq_iff_eq_symm_apply]
  rw [hfilt, Finset.sum_singleton]
  exact hpmf N₂ (le_refl N₂) D₁ D₂

def iidExplorer {S A H : ℕ} (K : EpisodeKernel S A H) (N : ℕ) : AdaptiveExplorer S A H N where
  epKernel _ _ := K

lemma rolloutDist_iidExplorer {S A H : ℕ} (M : MDP S A H) (K : EpisodeKernel S A H) (N : ℕ) :
    rolloutDist M (iidExplorer K N) = Dist.iid (K.trajDist M) N := by
  have hpmf : ∀ (k : ℕ) (hk : k ≤ N) (D : Fin k → Traj S A H),
      rolloutPrefixPMF M (iidExplorer K N) k hk D =
        ∏ i : Fin k, (K.trajDist M).pmf (D i) := by
    intro k
    induction k with
    | zero => intro _ _; simp [rolloutPrefixPMF]
    | succ r ih =>
      intro hk D
      rw [rolloutPrefixPMF, ih (by omega)]
      symm
      exact Fin.prod_univ_castSucc (fun i : Fin (r + 1) => (K.trajDist M).pmf (D i))
  apply Dist.ext; funext D
  exact hpmf N (le_refl N) D

-- Product of L₀ independent explorers (for Phase 1's L₀ independent runs of Algorithm 1)

def blockTrajEquiv {S A H L₀ K₀ : ℕ} :
    (Fin (L₀ * K₀) → Traj S A H) ≃ (Fin L₀ → Fin K₀ → Traj S A H) where
  toFun D m k := D ⟨m.1 * K₀ + k.1, by
    have h1 : (m.1 + 1) * K₀ ≤ L₀ * K₀ := Nat.mul_le_mul_right K₀ (Nat.succ_le_of_lt m.2)
    have h2 : m.1 * K₀ + K₀ = (m.1 + 1) * K₀ := by ring
    omega⟩
  invFun B idx :=
    if hK0 : K₀ = 0 then
      Fin.elim0 ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 (by rw [hK0, mul_zero])⟩
    else B ⟨idx.1 / K₀, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.2 (Nat.mul_comm L₀ K₀))⟩
      ⟨idx.1 % K₀, Nat.mod_lt _ (Nat.pos_of_ne_zero hK0)⟩
  left_inv D := by
    funext idx
    by_cases hK0 : K₀ = 0
    · exfalso; exact Nat.not_lt_zero idx.1 (Nat.lt_of_lt_of_eq idx.2 (by rw [hK0, mul_zero]))
    · simp only [hK0, ↓reduceDIte]
      congr 1; exact Fin.ext (by
        have h := Nat.div_add_mod idx.1 K₀
        dsimp; rw [Nat.mul_comm]; exact h)
  right_inv B := by
    funext m k
    have hK0 : K₀ ≠ 0 := by intro h; have := k.2; omega
    have hK0_pos : 0 < K₀ := Nat.pos_of_ne_zero hK0
    simp only [hK0, ↓reduceDIte]
    have hdiv : (m.1 * K₀ + k.1) / K₀ = m.1 := by
      rw [Nat.mul_comm m.1 K₀, Nat.mul_add_div hK0_pos, Nat.div_eq_of_lt k.2, add_zero]
    have hmod : (m.1 * K₀ + k.1) % K₀ = k.1 := by
      rw [Nat.mul_comm m.1 K₀, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
    congr 1
    · exact Fin.ext hdiv
    · exact Fin.ext hmod

def blocksExplorer {S A H L₀ K₀ : ℕ} (Es : Fin L₀ → AdaptiveExplorer S A H K₀) :
    AdaptiveExplorer S A H (L₀ * K₀) where
  epKernel idx pre :=
    if hK0 : K₀ = 0 then
      EpisodeKernel.ofDet (fun _ _ =>
        Fin.elim0 ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 (by rw [hK0, mul_zero])⟩)
    else
      let m : Fin L₀ := ⟨idx.1 / K₀, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.2 (Nat.mul_comm L₀ K₀))⟩
      let k : Fin K₀ := ⟨idx.1 % K₀, Nat.mod_lt _ (Nat.pos_of_ne_zero hK0)⟩
      (Es m).epKernel k (fun j => pre ⟨m.1 * K₀ + j.1, by
        have := Nat.div_add_mod idx.1 K₀
        have hlt : j.1 < idx.1 % K₀ := j.2
        have hcomm : m.1 * K₀ = K₀ * (idx.1 / K₀) := by dsimp [m]; ring
        omega⟩)

lemma rolloutDist_blocksExplorer {S A H L₀ K₀ : ℕ} (M : MDP S A H)
    (Es : Fin L₀ → AdaptiveExplorer S A H K₀) :
    (rolloutDist M (blocksExplorer Es)).map blockTrajEquiv =
      Dist.pi (fun m : Fin L₀ => rolloutDist M (Es m)) := by
  by_cases hK0 : K₀ = 0
  · subst hK0
    apply Dist.ext; funext B
    simp only [Dist.map, Dist.pi, rolloutDist, rolloutPrefixDist]
    let f0 : Fin (L₀ * 0) → Traj S A H :=
      fun i => Fin.elim0 ⟨i.1, Nat.lt_of_lt_of_eq i.2 (mul_zero L₀)⟩
    have huniq : Finset.univ.filter (fun x : Fin (L₀ * 0) → Traj S A H => blockTrajEquiv x = B) = {f0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; funext i; exact Fin.elim0 ⟨i.1, Nat.lt_of_lt_of_eq i.2 (mul_zero L₀)⟩
      · intro _; funext m k; exact Fin.elim0 k
    rw [huniq, Finset.sum_singleton]
    have hL : rolloutPrefixPMF M (blocksExplorer Es) (L₀ * 0) (le_refl _) f0 = 1 := by
      have h0 : L₀ * 0 = 0 := mul_zero L₀
      cases h0; rfl
    rw [hL]
    symm
    exact Finset.prod_eq_one fun _ _ => rfl
  · have hK0_pos : 0 < K₀ := Nat.pos_of_ne_zero hK0
    have hpmf : ∀ (n : ℕ) (hn : n ≤ L₀ * K₀) (B : Fin L₀ → Fin K₀ → Traj S A H),
        rolloutPrefixPMF M (blocksExplorer Es) n hn
          (fun i => (blockTrajEquiv (S := S) (A := A) (H := H) (L₀ := L₀) (K₀ := K₀)).symm B
            ⟨i.1, lt_of_lt_of_le i.2 hn⟩) =
        (∏ m : Fin L₀,
          if m.1 < n / K₀ then
            rolloutPrefixPMF M (Es m) K₀ (le_refl K₀) (B m)
          else if m.1 = n / K₀ then
            rolloutPrefixPMF M (Es m) (n % K₀) (le_of_lt (Nat.mod_lt _ hK0_pos))
              (fun j => B m ⟨j.1, lt_trans j.2 (Nat.mod_lt _ hK0_pos)⟩)
          else 1) := by
      intro n
      induction n with
      | zero =>
        intro hn B
        simp only [rolloutPrefixPMF, Nat.zero_div, Nat.zero_mod]
        symm
        refine Finset.prod_eq_one fun m _ => ?_
        split_ifs with h1 h2
        · omega
        · rfl
        · rfl
      | succ r ih =>
        intro hn B
        rw [rolloutPrefixPMF]
        simp only [Fin.coe_castSucc]
        have hih := ih (by omega) B
        rw [hih]
        let m₀ : Fin L₀ := ⟨r / K₀, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
        let k₀ : Fin K₀ := ⟨r % K₀, Nat.mod_lt _ hK0_pos⟩
        have hkern : (blocksExplorer Es).epKernel ⟨r, hn⟩
            (fun i : Fin r => blockTrajEquiv.symm B ⟨i.1, by omega⟩) =
            (Es m₀).epKernel k₀ (fun j => B m₀ ⟨j.1, lt_trans j.2 k₀.2⟩) := by
          dsimp only [blocksExplorer]
          rw [dif_neg hK0]
          congr 1
          funext j
          dsimp only [blockTrajEquiv, Equiv.coe_fn_symm_mk]
          rw [dif_neg hK0]
          have hdiv : (m₀.1 * K₀ + j.1) / K₀ = m₀.1 := by
            rw [Nat.mul_comm m₀.1 K₀, Nat.mul_add_div hK0_pos,
              Nat.div_eq_of_lt (lt_trans j.2 k₀.2), add_zero]
          have hmod : (m₀.1 * K₀ + j.1) % K₀ = j.1 := by
            rw [Nat.mul_comm m₀.1 K₀, Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_trans j.2 k₀.2)]
          congr 1
          · exact Fin.ext hdiv
          · exact Fin.ext hmod
        have hlast : blockTrajEquiv.symm B ⟨(Fin.last r).1, lt_of_lt_of_le (Fin.last r).2 hn⟩ = B m₀ k₀ := by
          dsimp only [blockTrajEquiv, Equiv.coe_fn_symm_mk, Fin.val_last]
          rw [dif_neg hK0]
        rw [hkern, hlast]
        rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ m₀)]
        conv_rhs => rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ m₀)]
        have hrest_eq : ∏ m ∈ Finset.univ \ {m₀},
            (if m.1 < r / K₀ then rolloutPrefixPMF M (Es m) K₀ (le_refl K₀) (B m)
            else if m.1 = r / K₀ then
              rolloutPrefixPMF M (Es m) (r % K₀) (le_of_lt (Nat.mod_lt _ hK0_pos))
                (fun j => B m ⟨j.1, lt_trans j.2 (Nat.mod_lt _ hK0_pos)⟩)
            else 1) =
            ∏ m ∈ Finset.univ \ {m₀},
            (if m.1 < (r + 1) / K₀ then rolloutPrefixPMF M (Es m) K₀ (le_refl K₀) (B m)
            else if m.1 = (r + 1) / K₀ then
              rolloutPrefixPMF M (Es m) ((r + 1) % K₀) (le_of_lt (Nat.mod_lt _ hK0_pos))
                (fun j => B m ⟨j.1, lt_trans j.2 (Nat.mod_lt _ hK0_pos)⟩)
            else 1) := by
          refine Finset.prod_congr rfl fun m hm => ?_
          have hne : m.1 ≠ r / K₀ := Fin.val_ne_of_ne (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hm).2)
          by_cases hwrap : r % K₀ + 1 = K₀
          · have hdiv1 : (r + 1) / K₀ = r / K₀ + 1 := by
              have hdm := Nat.div_add_mod r K₀
              have hEq : r + 1 = K₀ * (r / K₀ + 1) := by linarith
              rw [hEq, Nat.mul_div_right _ hK0_pos]
            have hmod1 : (r + 1) % K₀ = 0 := by
              have hdm := Nat.div_add_mod r K₀
              have hEq : r + 1 = K₀ * (r / K₀ + 1) := by linarith
              rw [hEq, Nat.mul_mod_right]
            rw [hdiv1]
            by_cases hlt : m.1 < r / K₀
            · have hlt2 : m.1 < r / K₀ + 1 := by omega
              rw [if_pos hlt, if_pos hlt2]
            · rw [if_neg hlt, if_neg hne, if_neg (by omega)]
              by_cases heq2 : m.1 = r / K₀ + 1
              · rw [if_pos heq2]
                have hzero : ∀ (q : ℕ) (hq : q ≤ K₀) (f : Fin q → Traj S A H), q = 0 →
                    rolloutPrefixPMF M (Es m) q hq f = 1 := fun q _ _ hq0 => by subst hq0; rfl
                exact (hzero _ _ _ hmod1).symm
              · rw [if_neg heq2]
          · have hlt_mod : r % K₀ + 1 < K₀ := by
              have := Nat.mod_lt r hK0_pos; omega
            have hdiv1 : (r + 1) / K₀ = r / K₀ := by
              have hdm := Nat.div_add_mod r K₀
              have hEq : r + 1 = K₀ * (r / K₀) + (r % K₀ + 1) := by linarith
              rw [hEq, Nat.mul_add_div hK0_pos, Nat.div_eq_of_lt hlt_mod, add_zero]
            rw [hdiv1]
            by_cases hlt : m.1 < r / K₀
            · rw [if_pos hlt, if_pos hlt]
            · rw [if_neg hlt, if_neg hne, if_neg hlt, if_neg hne]
        rw [mul_right_comm, hrest_eq]
        congr 1
        have hm0_not_lt : ¬ m₀.1 < r / K₀ := by dsimp [m₀]; omega
        have hm0_eq : m₀.1 = r / K₀ := rfl
        rw [if_neg hm0_not_lt, if_pos hm0_eq]
        have hstep_gen : ∀ (q : ℕ) (hq : q ≤ K₀) (hqeq : q = r % K₀ + 1),
            rolloutPrefixPMF M (Es m₀) (r % K₀) (le_of_lt (Nat.mod_lt _ hK0_pos))
              (fun j => B m₀ ⟨j.1, lt_trans j.2 (Nat.mod_lt _ hK0_pos)⟩) *
            (((Es m₀).epKernel k₀ (fun j => B m₀ ⟨j.1, lt_trans j.2 k₀.2⟩)).trajDist M).pmf (B m₀ k₀) =
            rolloutPrefixPMF M (Es m₀) q hq (fun j => B m₀ ⟨j.1, lt_of_lt_of_le j.2 hq⟩) := by
          intro q hq hqeq
          subst hqeq
          rw [rolloutPrefixPMF]
          rfl
        by_cases hwrap : r % K₀ + 1 = K₀
        · have hdiv1 : (r + 1) / K₀ = r / K₀ + 1 := by
            have hdm := Nat.div_add_mod r K₀
            have hEq : r + 1 = K₀ * (r / K₀ + 1) := by linarith
            rw [hEq, Nat.mul_div_right _ hK0_pos]
          rw [hdiv1, if_pos (by dsimp [m₀]; omega)]
          exact hstep_gen K₀ (le_refl K₀) hwrap.symm
        · have hlt_mod : r % K₀ + 1 < K₀ := by
            have := Nat.mod_lt r hK0_pos; omega
          have hdiv1 : (r + 1) / K₀ = r / K₀ := by
            have hdm := Nat.div_add_mod r K₀
            have hEq : r + 1 = K₀ * (r / K₀) + (r % K₀ + 1) := by linarith
            rw [hEq, Nat.mul_add_div hK0_pos, Nat.div_eq_of_lt hlt_mod, add_zero]
          have hmod1 : (r + 1) % K₀ = r % K₀ + 1 := by
            have hdm := Nat.div_add_mod r K₀
            have hEq : r + 1 = K₀ * (r / K₀) + (r % K₀ + 1) := by linarith
            rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_mod]
          rw [hdiv1, if_neg (by dsimp [m₀]; omega), if_pos rfl]
          exact hstep_gen ((r + 1) % K₀) (le_of_lt (Nat.mod_lt _ hK0_pos)) hmod1
    apply Dist.ext; funext B
    simp only [Dist.map, Dist.pi, rolloutDist, rolloutPrefixDist]
    have hfilt : Finset.univ.filter (fun x => blockTrajEquiv x = B) = {blockTrajEquiv.symm B} := by
      ext x; simp [Equiv.apply_eq_iff_eq_symm_apply]
    rw [hfilt, Finset.sum_singleton]
    have hmain := hpmf (L₀ * K₀) (le_refl _) B
    have hdiv : (L₀ * K₀) / K₀ = L₀ := Nat.mul_div_left L₀ hK0_pos
    rw [hdiv] at hmain
    have hprod : (∏ m : Fin L₀,
        if m.1 < L₀ then rolloutPrefixPMF M (Es m) K₀ (le_refl K₀) (B m)
        else if m.1 = L₀ then
          rolloutPrefixPMF M (Es m) ((L₀ * K₀) % K₀) (le_of_lt (Nat.mod_lt _ hK0_pos))
            (fun j => B m ⟨j.1, lt_trans j.2 (Nat.mod_lt _ hK0_pos)⟩)
        else 1) =
        ∏ m : Fin L₀, rolloutPrefixPMF M (Es m) K₀ (le_refl K₀) (B m) :=
      Finset.prod_congr rfl fun m _ => if_pos m.2
    rw [hprod] at hmain
    exact hmain

structure RewardAgnosticLearner (S A H M : ℕ) where
  budget : ℕ
  explore : AdaptiveExplorer S A H budget
  plan : (Fin budget → Traj S A H) → (Fin M → Reward S A H) → (Fin M → DetPolicy S A H)

end

end FrontierRL.RewardAgnostic160

namespace FrontierRL.RewardAgnostic160

open Finset BigOperators

noncomputable section

-- Section 12: Decreasing Intrinsic Rewards, Clipped Bellman Values, and Algorithm 1 (MBQ)

structure CountRewardRule (S A H : ℕ) where
  val : Fin (H - 1) → Fin S → Fin A → ℕ → ℝ
  nonneg : ∀ h s a n, 0 ≤ val h s a n
  le_one : ∀ h s a n, val h s a n ≤ 1
  antitone : ∀ h s a {n₁ n₂}, n₁ ≤ n₂ → val h s a n₂ ≤ val h s a n₁

def countRewardAt {S A H : ℕ} (rule : CountRewardRule S A H)
    (cnt : Fin (H - 1) → Fin S → Fin A → ℕ) : Reward S A H where
  val h s a := if hh : h.1 < H - 1 then rule.val ⟨h.1, hh⟩ s a (cnt ⟨h.1, hh⟩ s a) else 0
  nonneg h s a := by split_ifs; exact rule.nonneg _ _ _ _; exact le_refl 0
  le_one h s a := by split_ifs; exact rule.le_one _ _ _ _; norm_num

-- Clipped optimal value function W^* for stage-dependent rewards on Fin (H - 1)

def clippedOptVAux {S A H : ℕ} (M : MDP S A H) (r : Fin (H - 1) → Fin S → Fin A → ℝ) :
    (d : ℕ) → d < H → Fin S → ℝ
  | 0, _, _ => 0
  | d + 1, hd, s =>
      let h0 : Fin (H - 1) := ⟨H - 1 - (d + 1), by omega⟩
      maxFin M.hA (fun a => min 1 (r h0 s a + (M.trans h0 s a).exp (clippedOptVAux M r d (by omega))))

lemma clippedOptVAux_congr {S A H : ℕ} (M : MDP S A H) (r : Fin (H - 1) → Fin S → Fin A → ℝ)
    {d₁ d₂ : ℕ} (h1 : d₁ < H) (h2 : d₂ < H) (heq : d₁ = d₂) :
    clippedOptVAux M r d₁ h1 = clippedOptVAux M r d₂ h2 := by
  subst heq; rfl

def clippedOptV {S A H : ℕ} (M : MDP S A H) (r : Fin (H - 1) → Fin S → Fin A → ℝ)
    (h : Fin H) : Fin S → ℝ :=
  clippedOptVAux M r (H - 1 - h.1) (by have := M.hH; omega)

lemma clippedOptV_last {S A H : ℕ} (M : MDP S A H) (r : Fin (H - 1) → Fin S → Fin A → ℝ) (s : Fin S) :
    clippedOptV M r ⟨H - 1, by have := M.hH; omega⟩ s = 0 := by
  have hH := M.hH
  unfold clippedOptV
  exact congrFun (clippedOptVAux_congr M r (by omega) hH (Nat.sub_self (H - 1))) s

lemma clippedOptV_step {S A H : ℕ} (M : MDP S A H) (r : Fin (H - 1) → Fin S → Fin A → ℝ)
    (h : Fin (H - 1)) (s : Fin S) :
    clippedOptV M r ⟨h.1, by omega⟩ s =
      maxFin M.hA (fun a => min 1 (r h s a + (M.trans h s a).exp (clippedOptV M r ⟨h.1 + 1, by omega⟩))) := by
  have hsub : H - 1 - h.1 = (H - 1 - (h.1 + 1)) + 1 := by omega
  have hEq : H - 1 - (H - 1 - (h.1 + 1) + 1) = h.1 := by omega
  unfold clippedOptV
  have hc := congrFun (clippedOptVAux_congr M r (by omega) (by omega) hsub) s
  rw [hc]
  simp only [clippedOptVAux]
  have hfinT : (⟨H - 1 - (H - 1 - (h.1 + 1) + 1), by omega⟩ : Fin (H - 1)) = h := Fin.ext hEq
  rw [hfinT]

lemma clippedOptV_bounds {S A H : ℕ} (M : MDP S A H) (r : Fin (H - 1) → Fin S → Fin A → ℝ)
    (hr : ∀ h s a, 0 ≤ r h s a) :
    ∀ (h : Fin H) (s : Fin S), 0 ≤ clippedOptV M r h s ∧ clippedOptV M r h s ≤ 1 := by
  have hH := M.hH
  have hind : ∀ d (hd : d < H) (s : Fin S),
      0 ≤ clippedOptV M r ⟨H - 1 - d, by omega⟩ s ∧ clippedOptV M r ⟨H - 1 - d, by omega⟩ s ≤ 1 := by
    intro d
    induction d with
    | zero =>
      intro hd s
      have hEq : (⟨H - 1 - 0, by omega⟩ : Fin H) = ⟨H - 1, by omega⟩ := rfl
      rw [hEq, clippedOptV_last]; norm_num
    | succ k ih =>
      intro hd s
      let h0 : Fin (H - 1) := ⟨H - 1 - (k + 1), by omega⟩
      have hnext : (⟨h0.1 + 1, by omega⟩ : Fin H) = ⟨H - 1 - k, by omega⟩ := Fin.ext (by dsimp [h0]; omega)
      rw [clippedOptV_step M r h0 s]
      constructor
      · refine le_trans ?_ (le_maxFin M.hA _ ⟨0, M.hA⟩)
        apply le_min (by norm_num)
        have he : 0 ≤ (M.trans h0 s ⟨0, M.hA⟩).exp (clippedOptV M r ⟨h0.1 + 1, by omega⟩) :=
          Dist.exp_nonneg _ fun s' => by rw [hnext]; exact (ih (by omega) s').1
        linarith [hr h0 s ⟨0, M.hA⟩]
      · exact maxFin_le M.hA _ fun _ => min_le_left _ _
  intro h s
  have hEq : (⟨H - 1 - (H - 1 - h.1), by omega⟩ : Fin H) = h := Fin.ext (by dsimp; omega)
  have := hind (H - 1 - h.1) (by omega) s
  rwa [hEq] at this

lemma clippedOptV_mono {S A H : ℕ} (M : MDP S A H) {r₁ r₂ : Fin (H - 1) → Fin S → Fin A → ℝ}
    (hle : ∀ h s a, r₁ h s a ≤ r₂ h s a) :
    ∀ (h : Fin H) (s : Fin S), clippedOptV M r₁ h s ≤ clippedOptV M r₂ h s := by
  have hH := M.hH
  have hind : ∀ d (hd : d < H) (s : Fin S),
      clippedOptV M r₁ ⟨H - 1 - d, by omega⟩ s ≤ clippedOptV M r₂ ⟨H - 1 - d, by omega⟩ s := by
    intro d
    induction d with
    | zero =>
      intro hd s
      have hEq : (⟨H - 1 - 0, by omega⟩ : Fin H) = ⟨H - 1, by omega⟩ := rfl
      rw [hEq, clippedOptV_last, clippedOptV_last]
    | succ k ih =>
      intro hd s
      let h0 : Fin (H - 1) := ⟨H - 1 - (k + 1), by omega⟩
      have hnext : (⟨h0.1 + 1, by omega⟩ : Fin H) = ⟨H - 1 - k, by omega⟩ := Fin.ext (by dsimp [h0]; omega)
      rw [clippedOptV_step M r₁ h0 s, clippedOptV_step M r₂ h0 s]
      apply maxFin_mono M.hA
      intro a
      apply min_le_min_left 1
      have he : (M.trans h0 s a).exp (clippedOptV M r₁ ⟨h0.1 + 1, by omega⟩) ≤
          (M.trans h0 s a).exp (clippedOptV M r₂ ⟨h0.1 + 1, by omega⟩) :=
        Dist.exp_mono _ fun s' => by rw [hnext]; exact ih (by omega) s'
      linarith [hle h0 s a]
  intro h s
  have hEq : (⟨H - 1 - (H - 1 - h.1), by omega⟩ : Fin H) = h := Fin.ext (by dsimp; omega)
  have := hind (H - 1 - h.1) (by omega) s
  rwa [hEq] at this

-- Algorithm 1: Monotone Bernstein Q-Learning (MBQ)

def mbqBeta (H : ℕ) (iota1 : ℝ) (t : ℕ) (What : ℝ) : ℝ :=
  4 * Real.sqrt ((H : ℝ) * iota1 / (t : ℝ) * What) + 39 * (H : ℝ) * iota1 / (t : ℝ)

structure MBQState (S A H : ℕ) where
  count : Fin (H - 1) → Fin S → Fin A → ℕ
  histR : Fin (H - 1) → Fin S → Fin A → ℕ → ℝ
  histY : Fin (H - 1) → Fin S → Fin A → ℕ → ℝ
  histEp : Fin (H - 1) → Fin S → Fin A → ℕ → ℕ
  Q : Fin (H - 1) → Fin S → Fin A → ℝ
  V : Fin H → Fin S → ℝ

def mbqInit (S A H : ℕ) : MBQState S A H where
  count _ _ _ := 0
  histR _ _ _ _ := 0
  histY _ _ _ _ := 0
  histEp _ _ _ _ := 0
  Q _ _ _ := 1
  V h _ := if h.1 < H - 1 then 1 else 0

def mbqPolicy {S A H : ℕ} (hA : 0 < A) (st : MBQState S A H) : DetPolicy S A H :=
  fun h s => if hh : h.1 < H - 1 then argmaxFin hA (st.Q ⟨h.1, hh⟩ s) else ⟨0, hA⟩

def mbqStep {S A H : ℕ} (hA : 0 < A) (rule : CountRewardRule S A H) (iota1 : ℝ)
    (epIdx : ℕ) (st : MBQState S A H) (τ : Traj S A H) : MBQState S A H :=
  let hit (h : Fin (H - 1)) (s : Fin S) (a : Fin A) : Prop :=
    (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a
  let count' : Fin (H - 1) → Fin S → Fin A → ℕ :=
    fun h s a => if hit h s a then st.count h s a + 1 else st.count h s a
  let histR' : Fin (H - 1) → Fin S → Fin A → ℕ → ℝ :=
    fun h s a i =>
      if hit h s a ∧ i = st.count h s a + 1 then rule.val h s a (st.count h s a)
      else st.histR h s a i
  let histY' : Fin (H - 1) → Fin S → Fin A → ℕ → ℝ :=
    fun h s a i =>
      if hit h s a ∧ i = st.count h s a + 1 then st.V ⟨h.1 + 1, by omega⟩ (τ ⟨h.1 + 1, by omega⟩).1
      else st.histY h s a i
  let histEp' : Fin (H - 1) → Fin S → Fin A → ℕ → ℕ :=
    fun h s a i =>
      if hit h s a ∧ i = st.count h s a + 1 then epIdx else st.histEp h s a i
  let Q' : Fin (H - 1) → Fin S → Fin A → ℝ :=
    fun h s a =>
      if hit h s a then
        let t := st.count h s a + 1
        let ybar := ∑ i ∈ Finset.Icc 1 t, qWeight H t i * histY' h s a i
        let What := ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (histY' h s a i) ^ 2 - ybar ^ 2
        min 1 ((∑ i ∈ Finset.Icc 1 t, qWeight H t i * (histR' h s a i + histY' h s a i)) +
          mbqBeta H iota1 t What)
      else st.Q h s a
  let V' : Fin H → Fin S → ℝ :=
    fun h s =>
      if hh : h.1 < H - 1 then min (st.V h s) (maxFin hA (Q' ⟨h.1, hh⟩ s)) else 0
  ⟨count', histR', histY', histEp', Q', V'⟩

def mbqRunPrefix {S A H : ℕ} (hA : 0 < A) (rule : CountRewardRule S A H) (iota1 : ℝ) :
    (k : ℕ) → (Fin k → Traj S A H) → MBQState S A H
  | 0, _ => mbqInit S A H
  | k + 1, pre =>
      mbqStep hA rule iota1 k (mbqRunPrefix hA rule iota1 k (fun i => pre i.castSucc)) (pre (Fin.last k))

def mbqStateAt {S A H K₀ : ℕ} (hA : 0 < A) (rule : CountRewardRule S A H) (iota1 : ℝ)
    (D : Fin K₀ → Traj S A H) (k : ℕ) (hk : k ≤ K₀) : MBQState S A H :=
  mbqRunPrefix hA rule iota1 k (fun i => D ⟨i.1, lt_of_lt_of_le i.2 hk⟩)

def mbqExplorer {S A H : ℕ} (hA : 0 < A) (rule : CountRewardRule S A H) (iota1 : ℝ) (K₀ : ℕ) :
    AdaptiveExplorer S A H K₀ where
  epKernel k pre := EpisodeKernel.ofDet (mbqPolicy hA (mbqRunPrefix hA rule iota1 k.1 pre))

def mbqMixPolicies {S A H K₀ : ℕ} (hA : 0 < A) (rule : CountRewardRule S A H) (iota1 : ℝ)
    (D : Fin K₀ → Traj S A H) : Fin K₀ → DetPolicy S A H :=
  fun k => mbqPolicy hA (mbqStateAt hA rule iota1 D k.1 (le_of_lt k.2))

def mbqMixKernel {S A H K₀ : ℕ} (hA : 0 < A) (hK0 : 0 < K₀) (rule : CountRewardRule S A H)
    (iota1 : ℝ) (D : Fin K₀ → Traj S A H) : EpisodeKernel S A H :=
  haveI : Nonempty (Fin K₀) := ⟨⟨0, hK0⟩⟩
  EpisodeKernel.ofMixture (mbqMixPolicies hA rule iota1 D)

-- Section 13: Structural Invariants of MBQ

lemma weighted_var_nonneg {H t : ℕ} (hH : 1 ≤ H) (ht : 1 ≤ t) (y : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (y i) ^ 2 -
      (∑ i ∈ Finset.Icc 1 t, qWeight H t i * y i) ^ 2 := by
  let ybar := ∑ i ∈ Finset.Icc 1 t, qWeight H t i * y i
  have hsum1 := lemma_2_1_sum_eq_one hH ht
  have hid : ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (y i - ybar) ^ 2 =
      ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (y i) ^ 2 - ybar ^ 2 := by
    have h1 : ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (y i - ybar) ^ 2 =
        ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (y i) ^ 2 -
        2 * ybar * (∑ i ∈ Finset.Icc 1 t, qWeight H t i * y i) +
        ybar ^ 2 * (∑ i ∈ Finset.Icc 1 t, qWeight H t i) := by
      rw [show 2 * ybar * (∑ i ∈ Finset.Icc 1 t, qWeight H t i * y i) =
            ∑ i ∈ Finset.Icc 1 t, 2 * ybar * (qWeight H t i * y i) from Finset.mul_sum _ _ _,
          show ybar ^ 2 * (∑ i ∈ Finset.Icc 1 t, qWeight H t i) =
            ∑ i ∈ Finset.Icc 1 t, ybar ^ 2 * qWeight H t i from Finset.mul_sum _ _ _,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hsum1]; dsimp [ybar]; ring
  rw [← hid]
  refine Finset.sum_nonneg fun i hi => ?_
  have hm := Finset.mem_Icc.mp hi
  exact mul_nonneg (le_of_lt (lemma_2_1_pos hH hm.1 hm.2)) (sq_nonneg _)

lemma mbqStateAt_succ {S A H K₀ : ℕ} (hA : 0 < A) (rule : CountRewardRule S A H) (iota1 : ℝ)
    (D : Fin K₀ → Traj S A H) (k : ℕ) (hk : k + 1 ≤ K₀) :
    mbqStateAt hA rule iota1 D (k + 1) hk =
      mbqStep hA rule iota1 k (mbqStateAt hA rule iota1 D k (Nat.le_of_succ_le hk)) (D ⟨k, hk⟩) := rfl

lemma mbqStateAt_congr {S A H K₀ : ℕ} (hA : 0 < A) (rule : CountRewardRule S A H) (iota1 : ℝ)
    (D : Fin K₀ → Traj S A H) {a b : ℕ} (hab : a = b) (ha : a ≤ K₀) (hb : b ≤ K₀) :
    mbqStateAt hA rule iota1 D a ha = mbqStateAt hA rule iota1 D b hb := by
  subst hab; rfl

lemma mbq_V_antitone_step {S A H : ℕ} (hA : 0 < A) (hH : 1 ≤ H) (rule : CountRewardRule S A H) (iota1 : ℝ)
    (epIdx : ℕ) (st : MBQState S A H) (τ : Traj S A H)
    (hV_last : ∀ s, st.V ⟨H - 1, by omega⟩ s = 0) (h : Fin H) (s : Fin S) :
    (mbqStep hA rule iota1 epIdx st τ).V h s ≤ st.V h s := by
  dsimp only [mbqStep]
  by_cases hh : h.1 < H - 1
  · rw [dif_pos hh]; exact min_le_left _ _
  · rw [dif_neg hh]
    have hEq : h = ⟨H - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hEq, hV_last s]

lemma mbq_basic_invariants {S A H K₀ : ℕ} (hA : 0 < A) (hH : 1 ≤ H)
    (rule : CountRewardRule S A H) {iota1 : ℝ} (hiota : 0 ≤ iota1)
    (D : Fin K₀ → Traj S A H) :
    ∀ (k : ℕ) (hk : k ≤ K₀),
      let st := mbqStateAt hA rule iota1 D k hk
      (∀ h s, 0 ≤ st.V h s ∧ st.V h s ≤ 1) ∧
      (∀ s, st.V ⟨H - 1, by omega⟩ s = 0) ∧
      (∀ h s a, 0 ≤ st.Q h s a ∧ st.Q h s a ≤ 1) ∧
      (∀ h s a, st.count h s a =
        (Finset.univ.filter (fun j : Fin k => (D ⟨j.1, lt_of_lt_of_le j.2 hk⟩ ⟨h.1, by omega⟩).1 = s ∧
          (D ⟨j.1, lt_of_lt_of_le j.2 hk⟩ ⟨h.1, by omega⟩).2 = a)).card) ∧
      (∀ h s a i, 1 ≤ i → i ≤ st.count h s a →
        ∃ (he : st.histEp h s a i < k),
          (D ⟨st.histEp h s a i, lt_of_lt_of_le he hk⟩ ⟨h.1, by omega⟩).1 = s ∧
          (D ⟨st.histEp h s a i, lt_of_lt_of_le he hk⟩ ⟨h.1, by omega⟩).2 = a ∧
          (mbqStateAt hA rule iota1 D (st.histEp h s a i) (le_of_lt (lt_of_lt_of_le he hk))).count h s a = i - 1 ∧
          st.histR h s a i = rule.val h s a (i - 1) ∧
          st.histY h s a i =
            (mbqStateAt hA rule iota1 D (st.histEp h s a i) (le_of_lt (lt_of_lt_of_le he hk))).V
              ⟨h.1 + 1, by omega⟩ (D ⟨st.histEp h s a i, lt_of_lt_of_le he hk⟩ ⟨h.1 + 1, by omega⟩).1) ∧
      (∀ h s a,
        (st.count h s a = 0 → st.Q h s a = 1) ∧
        (1 ≤ st.count h s a →
          let t := st.count h s a
          let ybar := ∑ i ∈ Finset.Icc 1 t, qWeight H t i * st.histY h s a i
          let What := ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (st.histY h s a i) ^ 2 - ybar ^ 2
          st.Q h s a = min 1 ((∑ i ∈ Finset.Icc 1 t, qWeight H t i * (st.histR h s a i + st.histY h s a i)) +
            mbqBeta H iota1 t What))) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  cases k with
  | zero =>
    intro hk
    refine ⟨fun h s => by simp [mbqStateAt, mbqRunPrefix, mbqInit]; split_ifs <;> norm_num,
      fun s => by simp [mbqStateAt, mbqRunPrefix, mbqInit],
      fun h s a => by simp [mbqStateAt, mbqRunPrefix, mbqInit],
      fun h s a => by simp [mbqStateAt, mbqRunPrefix, mbqInit],
      fun h s a i hi hle => by simp [mbqStateAt, mbqRunPrefix, mbqInit] at hle; omega,
      fun h s a => ⟨fun _ => rfl, fun h1 => by simp [mbqStateAt, mbqRunPrefix, mbqInit] at h1⟩⟩
  | succ m =>
    intro hk
    have ihm := ih m (Nat.lt_succ_self m) (Nat.le_of_succ_le hk)
    rcases ihm with ⟨hV_rng, hV_last, hQ_rng, hcnt, hhist, hQ_form⟩
    let st := mbqStateAt hA rule iota1 D m (Nat.le_of_succ_le hk)
    let τ := D ⟨m, hk⟩
    let st' := mbqStep hA rule iota1 m st τ
    have hQ'_rng : ∀ h s a, 0 ≤ st'.Q h s a ∧ st'.Q h s a ≤ 1 := by
      intro h s a
      dsimp only [st', mbqStep]
      split_ifs with hhit
      · constructor
        · apply le_min (by norm_num)
          have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 (st.count h s a + 1),
              qWeight H (st.count h s a + 1) i *
                ((if ((τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a) ∧ i = st.count h s a + 1 then
                    rule.val h s a (st.count h s a) else st.histR h s a i) +
                 (if ((τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a) ∧ i = st.count h s a + 1 then
                    st.V ⟨h.1 + 1, by omega⟩ (τ ⟨h.1 + 1, by omega⟩).1 else st.histY h s a i)) := by
            refine Finset.sum_nonneg fun i hi => ?_
            have hm := Finset.mem_Icc.mp hi
            apply mul_nonneg (le_of_lt (lemma_2_1_pos hH hm.1 hm.2))
            by_cases hit_i : i = st.count h s a + 1
            · rw [if_pos ⟨hhit, hit_i⟩, if_pos ⟨hhit, hit_i⟩]
              linarith [rule.nonneg h s a (st.count h s a), (hV_rng ⟨h.1 + 1, by omega⟩ (τ ⟨h.1 + 1, by omega⟩).1).1]
            · rw [if_neg (fun h' => hit_i h'.2), if_neg (fun h' => hit_i h'.2)]
              have hi_le : i ≤ (mbqStateAt hA rule iota1 D m (Nat.le_of_succ_le hk)).count h s a := by
                dsimp only [st] at hm hit_i; omega
              rcases hhist h s a i hm.1 hi_le with ⟨he, _, _, _, hr_eq, hy_eq⟩
              rw [hr_eq, hy_eq]
              have hV_prev := (ih _ (Nat.lt_succ_of_lt he) (le_trans (le_of_lt he) (Nat.le_of_succ_le hk))).1
                ⟨h.1 + 1, by omega⟩ (D ⟨st.histEp h s a i, lt_of_lt_of_le he (Nat.le_of_succ_le hk)⟩ ⟨h.1 + 1, by omega⟩).1
              linarith [rule.nonneg h s a (i - 1), hV_prev.1]
          have hbeta_nn : ∀ w, 0 ≤ mbqBeta H iota1 (st.count h s a + 1) w := fun w => by
            unfold mbqBeta
            exact add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by positivity)
          exact add_nonneg hsum_nn (hbeta_nn _)
        · exact min_le_left _ _
      · exact hQ_rng h s a
    have hV'_rng : ∀ h s, 0 ≤ st'.V h s ∧ st'.V h s ≤ 1 := by
      intro h s
      dsimp only [st', mbqStep]
      by_cases hh : h.1 < H - 1
      · rw [dif_pos hh]
        exact ⟨le_min (hV_rng h s).1 (le_trans (hQ'_rng ⟨h.1, hh⟩ s ⟨0, hA⟩).1 (le_maxFin hA _ _)),
          le_trans (min_le_left _ _) (hV_rng h s).2⟩
      · rw [dif_neg hh]; norm_num
    have hV'_last : ∀ s, st'.V ⟨H - 1, by omega⟩ s = 0 := by
      intro s; dsimp only [st', mbqStep]; rw [dif_neg (Nat.lt_irrefl _)]
    have hcnt' : ∀ h s a, st'.count h s a =
        (Finset.univ.filter (fun j : Fin (m + 1) =>
          (D ⟨j.1, lt_of_lt_of_le j.2 hk⟩ ⟨h.1, by omega⟩).1 = s ∧
          (D ⟨j.1, lt_of_lt_of_le j.2 hk⟩ ⟨h.1, by omega⟩).2 = a)).card := by
      intro h s a
      have hcard_split : (Finset.univ.filter (fun j : Fin (m + 1) =>
          (D ⟨j.1, lt_of_lt_of_le j.2 hk⟩ ⟨h.1, by omega⟩).1 = s ∧
          (D ⟨j.1, lt_of_lt_of_le j.2 hk⟩ ⟨h.1, by omega⟩).2 = a)).card =
          (Finset.univ.filter (fun j : Fin m =>
            (D ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ ⟨h.1, by omega⟩).1 = s ∧
            (D ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ ⟨h.1, by omega⟩).2 = a)).card +
          (if (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a then 1 else 0) := by
        let P : Fin (m + 1) → Prop := fun j =>
          (D ⟨j.1, lt_of_lt_of_le j.2 hk⟩ ⟨h.1, by omega⟩).1 = s ∧
          (D ⟨j.1, lt_of_lt_of_le j.2 hk⟩ ⟨h.1, by omega⟩).2 = a
        have hsum1 : ((Finset.univ.filter P).card : ℕ) = ∑ j : Fin (m + 1), if P j then 1 else 0 := by
          simp [Finset.sum_boole]
        have hsum2 : ((Finset.univ.filter (fun j : Fin m => P j.castSucc)).card : ℕ) =
            ∑ j : Fin m, if P j.castSucc then 1 else 0 := by
          simp [Finset.sum_boole]
        rw [hsum1, Fin.sum_univ_castSucc, ← hsum2]; rfl
      rw [hcard_split, ← hcnt h s a]
      by_cases hhit : (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a <;>
        simp [st', mbqStep, hhit, st]
    have hhist' : ∀ h s a i, 1 ≤ i → i ≤ st'.count h s a →
        ∃ (he : st'.histEp h s a i < m + 1),
          (D ⟨st'.histEp h s a i, lt_of_lt_of_le he hk⟩ ⟨h.1, by omega⟩).1 = s ∧
          (D ⟨st'.histEp h s a i, lt_of_lt_of_le he hk⟩ ⟨h.1, by omega⟩).2 = a ∧
          (mbqStateAt hA rule iota1 D (st'.histEp h s a i) (le_of_lt (lt_of_lt_of_le he hk))).count h s a = i - 1 ∧
          st'.histR h s a i = rule.val h s a (i - 1) ∧
          st'.histY h s a i =
            (mbqStateAt hA rule iota1 D (st'.histEp h s a i) (le_of_lt (lt_of_lt_of_le he hk))).V
              ⟨h.1 + 1, by omega⟩ (D ⟨st'.histEp h s a i, lt_of_lt_of_le he hk⟩ ⟨h.1 + 1, by omega⟩).1 := by
      intro h s a i hi hle
      by_cases hhit : (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a
      · have hle' : i ≤ st.count h s a + 1 := by simpa [st', mbqStep, hhit] using hle
        by_cases hi_new : i = st.count h s a + 1
        · have he_eq : st'.histEp h s a i = m := by simp [st', mbqStep, hhit, hi_new]
          have hR_eq : st'.histR h s a i = rule.val h s a (st.count h s a) := by simp [st', mbqStep, hhit, hi_new]
          have hY_eq : st'.histY h s a i = st.V ⟨h.1 + 1, by omega⟩ (τ ⟨h.1 + 1, by omega⟩).1 := by
            simp [st', mbqStep, hhit, hi_new]
          have hst_m : mbqStateAt hA rule iota1 D (st'.histEp h s a i) (le_of_lt (lt_of_lt_of_le (by rw [he_eq]; exact Nat.lt_succ_self m) hk)) = st :=
            mbqStateAt_congr hA rule iota1 D he_eq (le_of_lt (lt_of_lt_of_le (by rw [he_eq]; exact Nat.lt_succ_self m) hk)) (Nat.le_of_succ_le hk)
          have hD_m : (⟨st'.histEp h s a i, lt_of_lt_of_le (by rw [he_eq]; exact Nat.lt_succ_self m) hk⟩ : Fin K₀) = ⟨m, hk⟩ :=
            Fin.ext he_eq
          refine ⟨by rw [he_eq]; exact Nat.lt_succ_self m, by rw [hD_m]; exact hhit.1, by rw [hD_m]; exact hhit.2,
            by rw [hst_m]; omega, by rw [hR_eq, hi_new]; simp, by rw [hY_eq, hst_m, hD_m]⟩
        · have hi_old : i ≤ (mbqStateAt hA rule iota1 D m (Nat.le_of_succ_le hk)).count h s a := by
            dsimp only [st] at hle' hi_new; omega
          rcases hhist h s a i hi hi_old with ⟨he, h1, h2, h3, h4, h5⟩
          have he_eq : st'.histEp h s a i = st.histEp h s a i := by simp [st', mbqStep, hi_new]
          have hR_eq : st'.histR h s a i = st.histR h s a i := by simp [st', mbqStep, hi_new]
          have hY_eq : st'.histY h s a i = st.histY h s a i := by simp [st', mbqStep, hi_new]
          have hhe : st'.histEp h s a i < m + 1 := by rw [he_eq]; exact Nat.lt_succ_of_lt he
          have hst_e : mbqStateAt hA rule iota1 D (st'.histEp h s a i) (le_of_lt (lt_of_lt_of_le hhe hk)) =
              mbqStateAt hA rule iota1 D (st.histEp h s a i) (le_of_lt (lt_of_lt_of_le he (Nat.le_of_succ_le hk))) :=
            mbqStateAt_congr hA rule iota1 D he_eq (le_of_lt (lt_of_lt_of_le hhe hk))
              (le_of_lt (lt_of_lt_of_le he (Nat.le_of_succ_le hk)))
          have hD_e : (⟨st'.histEp h s a i, lt_of_lt_of_le hhe hk⟩ : Fin K₀) =
              ⟨st.histEp h s a i, lt_of_lt_of_le he (Nat.le_of_succ_le hk)⟩ := Fin.ext he_eq
          refine ⟨hhe, by rw [hD_e]; exact h1, by rw [hD_e]; exact h2, by rw [hst_e]; exact h3,
            by rw [hR_eq]; exact h4, by rw [hY_eq, hst_e, hD_e]; exact h5⟩
      · have hi_old : i ≤ (mbqStateAt hA rule iota1 D m (Nat.le_of_succ_le hk)).count h s a := by
          simpa [st', mbqStep, hhit, st] using hle
        rcases hhist h s a i hi hi_old with ⟨he, h1, h2, h3, h4, h5⟩
        have he_eq : st'.histEp h s a i = st.histEp h s a i := by simp [st', mbqStep, hhit]
        have hR_eq : st'.histR h s a i = st.histR h s a i := by simp [st', mbqStep, hhit]
        have hY_eq : st'.histY h s a i = st.histY h s a i := by simp [st', mbqStep, hhit]
        have hhe : st'.histEp h s a i < m + 1 := by rw [he_eq]; exact Nat.lt_succ_of_lt he
        have hst_e : mbqStateAt hA rule iota1 D (st'.histEp h s a i) (le_of_lt (lt_of_lt_of_le hhe hk)) =
            mbqStateAt hA rule iota1 D (st.histEp h s a i) (le_of_lt (lt_of_lt_of_le he (Nat.le_of_succ_le hk))) :=
          mbqStateAt_congr hA rule iota1 D he_eq (le_of_lt (lt_of_lt_of_le hhe hk))
            (le_of_lt (lt_of_lt_of_le he (Nat.le_of_succ_le hk)))
        have hD_e : (⟨st'.histEp h s a i, lt_of_lt_of_le hhe hk⟩ : Fin K₀) =
            ⟨st.histEp h s a i, lt_of_lt_of_le he (Nat.le_of_succ_le hk)⟩ := Fin.ext he_eq
        refine ⟨hhe, by rw [hD_e]; exact h1, by rw [hD_e]; exact h2, by rw [hst_e]; exact h3,
          by rw [hR_eq]; exact h4, by rw [hY_eq, hst_e, hD_e]; exact h5⟩
    have hQ'_form : ∀ h s a,
        (st'.count h s a = 0 → st'.Q h s a = 1) ∧
        (1 ≤ st'.count h s a →
          let t := st'.count h s a
          let ybar := ∑ i ∈ Finset.Icc 1 t, qWeight H t i * st'.histY h s a i
          let What := ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (st'.histY h s a i) ^ 2 - ybar ^ 2
          st'.Q h s a = min 1 ((∑ i ∈ Finset.Icc 1 t, qWeight H t i * (st'.histR h s a i + st'.histY h s a i)) +
            mbqBeta H iota1 t What)) := by
      intro h s a
      dsimp only [st', mbqStep]
      by_cases hhit : (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a
      · rw [if_pos hhit, if_pos hhit]
        exact ⟨fun h0 => by omega, fun _ => rfl⟩
      · rw [if_neg hhit, if_neg hhit]
        refine ⟨(hQ_form h s a).1, fun h1 => ?_⟩
        have hR_eq : ∀ i, (if ((τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a) ∧ i = st.count h s a + 1
            then rule.val h s a (st.count h s a) else st.histR h s a i) = st.histR h s a i :=
          fun i => if_neg (fun h' => hhit h'.1)
        have hY_eq : ∀ i, (if ((τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a) ∧ i = st.count h s a + 1
            then st.V ⟨h.1 + 1, by omega⟩ (τ ⟨h.1 + 1, by omega⟩).1 else st.histY h s a i) = st.histY h s a i :=
          fun i => if_neg (fun h' => hhit h'.1)
        simp only [hR_eq, hY_eq]
        exact (hQ_form h s a).2 h1
    exact ⟨hV'_rng, hV'_last, hQ'_rng, hcnt', hhist', hQ'_form⟩

lemma mbq_V_antitone {S A H K₀ : ℕ} (hA : 0 < A) (hH : 1 ≤ H)
    (rule : CountRewardRule S A H) {iota1 : ℝ} (hiota : 0 ≤ iota1)
    (D : Fin K₀ → Traj S A H) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ K₀) (h : Fin H) (s : Fin S) :
    (mbqStateAt hA rule iota1 D k₂ hk₂).V h s ≤
      (mbqStateAt hA rule iota1 D k₁ (le_trans h12 hk₂)).V h s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction d with
  | zero => exact le_refl _
  | succ r ih =>
    have hstep := mbq_V_antitone_step hA hH rule iota1 (k₁ + r)
      (mbqStateAt hA rule iota1 D (k₁ + r) (by omega)) (D ⟨k₁ + r, hk₂⟩)
      (mbq_basic_invariants hA hH rule hiota D (k₁ + r) (by omega)).2.1 h s
    exact hstep.trans (ih (by omega) (by omega))

lemma mbq_count_monotone {S A H K₀ : ℕ} (hA : 0 < A) (rule : CountRewardRule S A H) (iota1 : ℝ)
    (D : Fin K₀ → Traj S A H) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ K₀)
    (h : Fin (H - 1)) (s : Fin S) (a : Fin A) :
    (mbqStateAt hA rule iota1 D k₁ (le_trans h12 hk₂)).count h s a ≤
      (mbqStateAt hA rule iota1 D k₂ hk₂).count h s a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction d with
  | zero => exact le_refl _
  | succ r ih =>
    have hstep : (mbqStateAt hA rule iota1 D (k₁ + r) (by omega)).count h s a ≤
        (mbqStateAt hA rule iota1 D (k₁ + (r + 1)) hk₂).count h s a := by
      change _ ≤ (mbqStateAt hA rule iota1 D ((k₁ + r) + 1) hk₂).count h s a
      rw [mbqStateAt_succ]; dsimp only [mbqStep]; split_ifs <;> omega
    exact (ih (by omega) (by omega)).trans hstep

lemma mbq_hist_stable {S A H K₀ : ℕ} (hA : 0 < A) (rule : CountRewardRule S A H) (iota1 : ℝ)
    (D : Fin K₀ → Traj S A H) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ K₀)
    (h : Fin (H - 1)) (s : Fin S) (a : Fin A) {i : ℕ}
    (hi : i ≤ (mbqStateAt hA rule iota1 D k₁ (le_trans h12 hk₂)).count h s a) :
    (mbqStateAt hA rule iota1 D k₂ hk₂).histEp h s a i =
      (mbqStateAt hA rule iota1 D k₁ (le_trans h12 hk₂)).histEp h s a i ∧
    (mbqStateAt hA rule iota1 D k₂ hk₂).histR h s a i =
      (mbqStateAt hA rule iota1 D k₁ (le_trans h12 hk₂)).histR h s a i ∧
    (mbqStateAt hA rule iota1 D k₂ hk₂).histY h s a i =
      (mbqStateAt hA rule iota1 D k₁ (le_trans h12 hk₂)).histY h s a i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction d with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ r ih =>
    have hprev := ih (by omega) (by omega) hi
    have hcnt_le : i ≤ (mbqStateAt hA rule iota1 D (k₁ + r) (by omega)).count h s a :=
      le_trans hi (mbq_count_monotone hA rule iota1 D (by omega) (by omega) h s a)
    have hne : i ≠ (mbqStateAt hA rule iota1 D (k₁ + r) (by omega)).count h s a + 1 := by omega
    change (mbqStateAt hA rule iota1 D ((k₁ + r) + 1) hk₂).histEp h s a i = _ ∧
      (mbqStateAt hA rule iota1 D ((k₁ + r) + 1) hk₂).histR h s a i = _ ∧
      (mbqStateAt hA rule iota1 D ((k₁ + r) + 1) hk₂).histY h s a i = _
    rw [mbqStateAt_succ]
    dsimp only [mbqStep]
    rw [if_neg (fun h' => hne h'.2), if_neg (fun h' => hne h'.2), if_neg (fun h' => hne h'.2)]
    exact hprev

lemma mbq_V_exists_Q {S A H K₀ : ℕ} (hA : 0 < A) (rule : CountRewardRule S A H) (iota1 : ℝ)
    (D : Fin K₀ → Traj S A H) (k : ℕ) (hk : k ≤ K₀) (h : Fin (H - 1)) (s : Fin S) :
    ∃ (j : ℕ) (hj : j ≤ k),
      (mbqStateAt hA rule iota1 D k hk).V ⟨h.1, by omega⟩ s =
        maxFin hA ((mbqStateAt hA rule iota1 D j (le_trans hj hk)).Q h s) := by
  induction k with
  | zero =>
    refine ⟨0, le_refl 0, ?_⟩
    simp only [mbqStateAt, mbqRunPrefix, mbqInit, h.2, ↓reduceIte]
    unfold maxFin; rfl
  | succ m ih =>
    have hVstep : (mbqStateAt hA rule iota1 D (m + 1) hk).V ⟨h.1, by omega⟩ s =
        min ((mbqStateAt hA rule iota1 D m (Nat.le_of_succ_le hk)).V ⟨h.1, by omega⟩ s)
          (maxFin hA ((mbqStateAt hA rule iota1 D (m + 1) hk).Q h s)) := by
      rw [mbqStateAt_succ]; simp only [mbqStep, h.2, ↓reduceDIte]
    rcases min_cases ((mbqStateAt hA rule iota1 D m (Nat.le_of_succ_le hk)).V ⟨h.1, by omega⟩ s)
      (maxFin hA ((mbqStateAt hA rule iota1 D (m + 1) hk).Q h s)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rcases ih (Nat.le_of_succ_le hk) with ⟨j, hj, hEq⟩
      refine ⟨j, Nat.le_succ_of_le hj, ?_⟩
      rw [hVstep, hmin, hEq]
    · refine ⟨m + 1, le_refl _, ?_⟩
      rw [hVstep, hmin]

-- Exact bijection between visit numbers i in [1..t] and visiting episodes k < K₀ with count < t

lemma mbq_visit_sum_eq {S A H K₀ : ℕ} (hA : 0 < A) (hH : 1 ≤ H)
    (rule : CountRewardRule S A H) {iota1 : ℝ} (hiota : 0 ≤ iota1)
    (D : Fin K₀ → Traj S A H) (h : Fin (H - 1)) (s : Fin S) (a : Fin A)
    {t : ℕ} (ht : t ≤ (mbqStateAt hA rule iota1 D K₀ (le_refl K₀)).count h s a)
    (f : ℕ → ℕ → ℝ) :
    ∑ k : Fin K₀,
      (if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a ∧
          (mbqStateAt hA rule iota1 D k.1 (le_of_lt k.2)).count h s a < t then
        f ((mbqStateAt hA rule iota1 D k.1 (le_of_lt k.2)).count h s a + 1) k.1
      else 0) =
    ∑ i ∈ Finset.Icc 1 t,
      f i ((mbqStateAt hA rule iota1 D K₀ (le_refl K₀)).histEp h s a i) := by
  let stEnd := mbqStateAt hA rule iota1 D K₀ (le_refl K₀)
  have hinv := (mbq_basic_invariants hA hH rule hiota D K₀ (le_refl K₀)).2.2.2.2.1
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun k _ => (mbqStateAt hA rule iota1 D k.1 (le_of_lt k.2)).count h s a + 1)
    (fun k hk => by
      have hm := (Finset.mem_filter.mp hk).2
      exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt hm.2.2⟩)
    (fun k₁ hk₁ k₂ hk₂ heq => by
      dsimp only at heq
      have hm1 := (Finset.mem_filter.mp hk₁).2
      have hm2 := (Finset.mem_filter.mp hk₂).2
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h1 : (mbqStateAt hA rule iota1 D (k₁.1 + 1) (Nat.succ_le_of_lt k₁.2)).count h s a =
            (mbqStateAt hA rule iota1 D k₁.1 (le_of_lt k₁.2)).count h s a + 1 := by
          rw [mbqStateAt_succ]; dsimp only [mbqStep]; rw [if_pos ⟨hm1.1, hm1.2.1⟩]
        have hle := mbq_count_monotone hA rule iota1 D (Nat.succ_le_of_lt hlt) (le_of_lt k₂.2) h s a
        rw [h1] at hle; omega
      · have h2 : (mbqStateAt hA rule iota1 D (k₂.1 + 1) (Nat.succ_le_of_lt k₂.2)).count h s a =
            (mbqStateAt hA rule iota1 D k₂.1 (le_of_lt k₂.2)).count h s a + 1 := by
          rw [mbqStateAt_succ]; dsimp only [mbqStep]; rw [if_pos ⟨hm2.1, hm2.2.1⟩]
        have hle := mbq_count_monotone hA rule iota1 D (Nat.succ_le_of_lt hgt) (le_of_lt k₁.2) h s a
        rw [h2] at hle; omega)
    (fun i hi => by
      have hmi := Finset.mem_Icc.mp hi
      rcases hinv h s a i hmi.1 (le_trans hmi.2 ht) with ⟨he, hs, ha, hcnt_eq, _, _⟩
      have hcnt' : (mbqStateAt hA rule iota1 D (stEnd.histEp h s a i) (le_of_lt he)).count h s a = i - 1 := hcnt_eq
      refine ⟨⟨stEnd.histEp h s a i, he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, ha, ?_⟩, ?_⟩
      · rw [hcnt']; omega
      · dsimp only; rw [hcnt']; omega)
    (fun k hk => by
      have hm := (Finset.mem_filter.mp hk).2
      set i := (mbqStateAt hA rule iota1 D k.1 (le_of_lt k.2)).count h s a + 1
      have hi_le : i ≤ (mbqStateAt hA rule iota1 D (k.1 + 1) (Nat.succ_le_of_lt k.2)).count h s a := by
        rw [mbqStateAt_succ]; dsimp only [mbqStep]; rw [if_pos ⟨hm.1, hm.2.1⟩]
      have hstab := (mbq_hist_stable hA rule iota1 D (Nat.succ_le_of_lt k.2) (le_refl K₀) h s a hi_le).1
      have hcur : (mbqStateAt hA rule iota1 D (k.1 + 1) (Nat.succ_le_of_lt k.2)).histEp h s a i = k.1 := by
        rw [mbqStateAt_succ]; dsimp only [mbqStep]; rw [if_pos ⟨⟨hm.1, hm.2.1⟩, rfl⟩]
      rw [hstab, hcur])

-- Section 14: Global MBQ Quantities and Lemma 3.1 (Phase 1 Concentration)

def mbqMt {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H) (iota1 : ℝ)
    (D : Fin K₀ → Traj S A H) (h : Fin (H - 1)) (s : Fin S) (a : Fin A) (t : ℕ) : ℝ :=
  let stEnd := mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)
  ∑ i ∈ Finset.Icc 1 t, qWeight H t i *
    (stEnd.histY h s a i -
      (M.trans h s a).exp ((mbqStateAt M.hA rule iota1 D
        (min (stEnd.histEp h s a i) K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩))

def mbqMt2 {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H) (iota1 : ℝ)
    (D : Fin K₀ → Traj S A H) (h : Fin (H - 1)) (s : Fin S) (a : Fin A) (t : ℕ) : ℝ :=
  let stEnd := mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)
  ∑ i ∈ Finset.Icc 1 t, qWeight H t i *
    ((stEnd.histY h s a i) ^ 2 -
      (M.trans h s a).exp (fun s' =>
        ((mbqStateAt M.hA rule iota1 D
          (min (stEnd.histEp h s a i) K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩ s') ^ 2))

def mbqWt {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H) (iota1 : ℝ)
    (D : Fin K₀ → Traj S A H) (h : Fin (H - 1)) (s : Fin S) (a : Fin A) (t : ℕ) : ℝ :=
  let stEnd := mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)
  ∑ i ∈ Finset.Icc 1 t, qWeight H t i *
    (M.trans h s a).var ((mbqStateAt M.hA rule iota1 D
      (min (stEnd.histEp h s a i) K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩)

def mbqDt {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H) (iota1 : ℝ)
    (D : Fin K₀ → Traj S A H) (h : Fin (H - 1)) (s : Fin S) (a : Fin A) (t : ℕ) : ℝ :=
  let stEnd := mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)
  let μi (i : ℕ) : ℝ := (M.trans h s a).exp ((mbqStateAt M.hA rule iota1 D
    (min (stEnd.histEp h s a i) K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩)
  let μbar := ∑ i ∈ Finset.Icc 1 t, qWeight H t i * μi i
  ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (μi i - μbar) ^ 2

def mbqPhi {S A H K₀ : ℕ} (hA : 0 < A) (rule : CountRewardRule S A H) (iota1 : ℝ)
    (D : Fin K₀ → Traj S A H) (h : Fin H) : ℝ :=
  ∑ k : Fin K₀, (mbqStateAt hA rule iota1 D k.1 (le_of_lt k.2)).V h (D k h).1

def mbqVSum {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H) (iota1 : ℝ)
    (D : Fin K₀ → Traj S A H) : ℝ :=
  ∑ k : Fin K₀, ∑ h : Fin (H - 1),
    (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).var
      ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩)

def mbqMlin {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H) (iota1 : ℝ)
    (D : Fin K₀ → Traj S A H) : ℝ :=
  ∑ k : Fin K₀, ∑ h : Fin (H - 1),
    ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ (D k ⟨h.1 + 1, by omega⟩).1 -
      (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp
        ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩))

def mbqMquad {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H) (iota1 : ℝ)
    (D : Fin K₀ → Traj S A H) : ℝ :=
  ∑ k : Fin K₀, ∑ h : Fin (H - 1),
    (((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ (D k ⟨h.1 + 1, by omega⟩).1) ^ 2 -
      (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp (fun s' =>
        ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ s') ^ 2))

def mbqMixOcc {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H) (iota1 : ℝ)
    (D : Fin K₀ → Traj S A H) (h : Fin (H - 1)) (s : Fin S) (a : Fin A) : ℝ :=
  (∑ k : Fin K₀, occupancy M (mbqMixPolicies M.hA rule iota1 D k).toHist ⟨h.1, by omega⟩ s a) / (K₀ : ℝ)

def mbqGoodEvent {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H) (iota1 : ℝ)
    (D : Fin K₀ → Traj S A H) : Prop :=
  let stEnd := mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)
  (∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A) (t : Fin K₀),
    t.1 + 1 ≤ stEnd.count h s a →
      |mbqMt M rule iota1 D h s a (t.1 + 1)| ≤
        Real.sqrt (8 * (H : ℝ) * iota1 / ((t.1 + 1 : ℕ) : ℝ) * mbqWt M rule iota1 D h s a (t.1 + 1)) +
          3 * (H : ℝ) * iota1 / ((t.1 + 1 : ℕ) : ℝ) ∧
      |mbqMt2 M rule iota1 D h s a (t.1 + 1)| ≤
        Real.sqrt (32 * (H : ℝ) * iota1 / ((t.1 + 1 : ℕ) : ℝ) * mbqWt M rule iota1 D h s a (t.1 + 1)) +
          3 * (H : ℝ) * iota1 / ((t.1 + 1 : ℕ) : ℝ)) ∧
  (|mbqMlin M rule iota1 D| ≤ Real.sqrt (4 * mbqVSum M rule iota1 D * iota1) + 3 * iota1 ∧
   |mbqMquad M rule iota1 D| ≤ Real.sqrt (16 * mbqVSum M rule iota1 D * iota1) + 3 * iota1) ∧
  (∑ k : Fin K₀, M.init.exp ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨0, M.hH⟩) ≤
    2 * mbqPhi M.hA rule iota1 D ⟨0, M.hH⟩ + 2 * iota1) ∧
  (∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A),
    (stEnd.count h s a : ℝ) ≤ 2 * (K₀ : ℝ) * mbqMixOcc M rule iota1 D h s a + 2 * iota1)

private lemma peelCount_le_log2_add_two {Umax vmin M : ℝ}
    (hU : 0 < Umax) (hv : 0 < vmin) (hM : 1 ≤ M) (hratio : Umax / vmin ≤ M) :
    (peelCount Umax vmin : ℝ) ≤ log2 M + 2 := by
  unfold peelCount
  by_cases hle : Umax ≤ vmin
  · rw [if_pos hle]; push_cast
    have hlog_nn : 0 ≤ log2 M := div_nonneg (Real.log_nonneg hM) (le_of_lt log_two_pos)
    linarith
  · rw [if_neg hle]; push_cast
    have hceil : (Nat.ceil (log2 (Umax / vmin)) : ℝ) < log2 (Umax / vmin) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg ((one_le_div hv).mpr (le_of_lt (lt_of_not_ge hle)))) (le_of_lt log_two_pos))
    have hmono : log2 (Umax / vmin) ≤ log2 M := log2_mono (div_pos hU hv) hratio
    linarith

private def mbqStepFilt (S A H K₀ : ℕ) (h : Fin (H - 1)) :
    Dist.FiniteFiltration (Fin K₀ → Traj S A H) K₀ :=
  let idxT (k : Fin (K₀ + 1)) : Type :=
    ((Fin k.1 → Traj S A H) × (Fin (h.1 + 1) → Fin S × Fin A)) ⊕ (Fin K₀ → Traj S A H)
  let obsT : ∀ k : Fin (K₀ + 1), (Fin K₀ → Traj S A H) → idxT k := fun k D =>
    if hk : k.1 < K₀ then
      Sum.inl (fun i : Fin k.1 => D ⟨i.1, lt_trans i.2 hk⟩,
        fun j : Fin (h.1 + 1) => D ⟨k.1, hk⟩ ⟨j.1, by omega⟩)
    else Sum.inr D
  { idx := idxT
    fintype := fun _ => inferInstance
    decEq := fun _ => Classical.decEq _
    obs := obsT
    refine := fun j D₁ D₂ heq => by
      dsimp only [obsT] at heq ⊢
      have hj : j.castSucc.1 < K₀ := j.2
      rw [dif_pos hj, dif_pos hj]
      by_cases hj1 : j.1 + 1 < K₀
      · have hsucc : j.succ.1 < K₀ := hj1
        rw [dif_pos hsucc, dif_pos hsucc] at heq
        have hfst : (fun i : Fin (j.1 + 1) => D₁ ⟨i.1, lt_trans i.2 hsucc⟩) =
            fun i : Fin (j.1 + 1) => D₂ ⟨i.1, lt_trans i.2 hsucc⟩ :=
          congrArg Prod.fst (Sum.inl.inj heq)
        exact congrArg Sum.inl (Prod.ext
          (funext fun i => congrFun hfst ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          (funext fun r => congrFun (congrFun hfst ⟨j.1, Nat.lt_succ_self j.1⟩) ⟨r.1, by omega⟩))
      · have hsucc : ¬ j.succ.1 < K₀ := hj1
        rw [dif_neg hsucc, dif_neg hsucc] at heq
        have hD : D₁ = D₂ := Sum.inr.inj heq
        subst hD; rfl }

private lemma mbqStepFilt_condExp {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H)
    (iota1 : ℝ) (h : Fin (H - 1)) (k : Fin K₀)
    (f : (Fin k.1 → Traj S A H) × (Fin (h.1 + 1) → Fin S × Fin A) → Fin S → ℝ)
    (D : Fin K₀ → Traj S A H)
    (hD : 0 < (rolloutDist M (mbqExplorer M.hA rule iota1 K₀)).pmf D) :
    Dist.condExp (rolloutDist M (mbqExplorer M.hA rule iota1 K₀)) ((mbqStepFilt S A H K₀ h).obs k.castSucc)
      (fun ω => f (fun i => ω ⟨i.1, lt_trans i.2 k.2⟩, fun j => ω k ⟨j.1, by omega⟩)
        (ω k ⟨h.1 + 1, by omega⟩).1) D =
    (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp
      (f (fun i => D ⟨i.1, lt_trans i.2 k.2⟩, fun j => D k ⟨j.1, by omega⟩)) := by
  let P := rolloutDist M (mbqExplorer M.hA rule iota1 K₀)
  let πep : (k : Fin K₀) → (Fin k.1 → Traj S A H) → DetPolicy S A H :=
    fun k pre => mbqPolicy M.hA (mbqRunPrefix M.hA rule iota1 k.1 pre)
  have hraw := rollout_condExp_step M πep k h f D hD
  have hfilt_eq : ∀ y, ((mbqStepFilt S A H K₀ h).obs k.castSucc y = (mbqStepFilt S A H K₀ h).obs k.castSucc D) ↔
      ((fun i : Fin k.1 => y ⟨i.1, lt_trans i.2 k.2⟩), (fun j : Fin (h.1 + 1) => y k ⟨j.1, by omega⟩)) =
      ((fun i : Fin k.1 => D ⟨i.1, lt_trans i.2 k.2⟩), (fun j : Fin (h.1 + 1) => D k ⟨j.1, by omega⟩)) := by
    intro y
    dsimp only [mbqStepFilt]
    have hk : k.castSucc.1 < K₀ := k.2
    rw [dif_pos hk, dif_pos hk]
    exact ⟨fun he => Sum.inl.inj he, fun he => congrArg Sum.inl he⟩
  have hmass_eq : Dist.atomMass P ((mbqStepFilt S A H K₀ h).obs k.castSucc) ((mbqStepFilt S A H K₀ h).obs k.castSucc D) =
      Dist.atomMass P (fun ω => (fun i : Fin k.1 => ω ⟨i.1, lt_trans i.2 k.2⟩, fun j : Fin (h.1 + 1) => ω k ⟨j.1, by omega⟩))
        (fun i : Fin k.1 => D ⟨i.1, lt_trans i.2 k.2⟩, fun j : Fin (h.1 + 1) => D k ⟨j.1, by omega⟩) := by
    unfold Dist.atomMass
    congr 1; ext y; simp [hfilt_eq y]
  have hnum_eq : ∑ y with (mbqStepFilt S A H K₀ h).obs k.castSucc y = (mbqStepFilt S A H K₀ h).obs k.castSucc D,
      P.pmf y * f (fun i => y ⟨i.1, lt_trans i.2 k.2⟩, fun j => y k ⟨j.1, by omega⟩) (y k ⟨h.1 + 1, by omega⟩).1 =
      ∑ y with ((fun i : Fin k.1 => y ⟨i.1, lt_trans i.2 k.2⟩), (fun j : Fin (h.1 + 1) => y k ⟨j.1, by omega⟩)) =
          ((fun i : Fin k.1 => D ⟨i.1, lt_trans i.2 k.2⟩), (fun j : Fin (h.1 + 1) => D k ⟨j.1, by omega⟩)),
        P.pmf y * f (fun i => y ⟨i.1, lt_trans i.2 k.2⟩, fun j => y k ⟨j.1, by omega⟩) (y k ⟨h.1 + 1, by omega⟩).1 := by
    congr 1; ext y; simp [hfilt_eq y]
  unfold Dist.condExp at hraw ⊢
  rw [hmass_eq, hnum_eq]
  exact hraw

private lemma lemma_3_1_part1_lin {S A H K₀ : ℕ} (M : MDP S A H) (hH2 : 2 ≤ H) (hK0 : 1 ≤ K₀)
    (rule : CountRewardRule S A H) {iota1 : ℝ} (hiota_ge1 : 1 ≤ iota1)
    (h : Fin (H - 1)) (s : Fin S) (a : Fin A) (t0 : Fin K₀) :
    let t := t0.1 + 1
    (rolloutDist M (mbqExplorer M.hA rule iota1 K₀)).prob (fun D =>
        t ≤ (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).count h s a ∧
        Real.sqrt (8 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t) +
          3 * (H : ℝ) * iota1 / (t : ℝ) < |mbqMt M rule iota1 D h s a t|) ≤
      2 * log2 (8 * (K₀ : ℝ)) * Real.exp (-iota1) := by
  intro t
  have hH1 : (2 : ℝ) ≤ (H : ℝ) := Nat.ofNat_le_cast.mpr hH2
  have hK01 : (1 : ℝ) ≤ (K₀ : ℝ) := Nat.one_le_cast.mpr hK0
  have hiota_nn : 0 ≤ iota1 := by linarith
  have ht1 : 1 ≤ t := Nat.succ_pos _
  have ht_le : (t : ℝ) ≤ (K₀ : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt t0.2)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  let P := rolloutDist M (mbqExplorer M.hA rule iota1 K₀)
  let F1 := mbqStepFilt S A H K₀ h
  let w : Fin K₀ → (Fin K₀ → Traj S A H) → ℝ := fun k D =>
    if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a ∧
        (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a < t then
      qWeight H t ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a + 1)
    else 0
  have hw_meas : ∀ k : Fin K₀, Dist.MeasurableOn (F1.obs k.castSucc) (w k) := by
    intro k D₁ D₂ heq
    dsimp only [F1, mbqStepFilt] at heq
    have hk : k.castSucc.1 < K₀ := k.2
    rw [dif_pos hk, dif_pos hk] at heq
    have hp := Prod.ext_iff.mp (Sum.inl.inj heq)
    have hpre1 : (fun i : Fin k.1 => D₁ ⟨i.1, lt_trans i.2 k.2⟩) = fun i : Fin k.1 => D₂ ⟨i.1, lt_trans i.2 k.2⟩ := hp.1
    have hst : mbqStateAt M.hA rule iota1 D₁ k.1 (le_of_lt k.2) =
        mbqStateAt M.hA rule iota1 D₂ k.1 (le_of_lt k.2) := by
      unfold mbqStateAt; rw [hpre1]
    have hsa : D₁ k ⟨h.1, by omega⟩ = D₂ k ⟨h.1, by omega⟩ :=
      congrFun hp.2 ⟨h.1, by omega⟩
    simp only [w, hst, hsa]
  have hw_bound : ∀ k D, 0 ≤ w k D ∧ w k D ≤ 2 * (H : ℝ) / (t : ℝ) := by
    intro k D
    dsimp only [w]
    split_ifs with hc
    · exact ⟨le_of_lt (lemma_2_1_pos M.hH (by omega) (by omega)),
        (lemma_2_1_mono M.hH (by omega) (by omega)).trans (qAlpha_le_two_H_div M.hH ht1)⟩
    · exact ⟨le_refl 0, by positivity⟩
  let Z1 : Fin K₀ → (Fin K₀ → Traj S A H) → ℝ := fun k D =>
    w k D * ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ (D k ⟨h.1 + 1, by omega⟩).1 -
      (M.trans h s a).exp ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩))
  have hZ1_meas : ∀ k : Fin K₀, Dist.MeasurableOn (F1.obs k.succ) (Z1 k) := by
    intro k D₁ D₂ heq
    have hpre := F1.refine k D₁ D₂ heq
    have hw := hw_meas k D₁ D₂ hpre
    have hk1 : D₁ k ⟨h.1 + 1, by omega⟩ = D₂ k ⟨h.1 + 1, by omega⟩ ∧
        (fun i : Fin k.1 => D₁ ⟨i.1, lt_trans i.2 k.2⟩) = (fun i : Fin k.1 => D₂ ⟨i.1, lt_trans i.2 k.2⟩) := by
      dsimp only [F1, mbqStepFilt] at heq
      by_cases hs : k.1 + 1 < K₀
      · have hs' : k.succ.1 < K₀ := hs
        rw [dif_pos hs', dif_pos hs'] at heq
        have hfst : (fun i : Fin (k.1 + 1) => D₁ ⟨i.1, lt_trans i.2 hs'⟩) =
            fun i : Fin (k.1 + 1) => D₂ ⟨i.1, lt_trans i.2 hs'⟩ :=
          congrArg Prod.fst (Sum.inl.inj heq)
        exact ⟨congrFun (congrFun hfst ⟨k.1, Nat.lt_succ_self k.1⟩) ⟨h.1 + 1, by omega⟩,
          funext fun i => congrFun hfst ⟨i.1, Nat.lt_succ_of_lt i.2⟩⟩
      · have hs' : ¬ k.succ.1 < K₀ := hs
        rw [dif_neg hs', dif_neg hs'] at heq
        have hD : D₁ = D₂ := Sum.inr.inj heq
        subst hD; exact ⟨rfl, rfl⟩
    have hst : mbqStateAt M.hA rule iota1 D₁ k.1 (le_of_lt k.2) =
        mbqStateAt M.hA rule iota1 D₂ k.1 (le_of_lt k.2) := by
      unfold mbqStateAt; rw [hk1.2]
    dsimp only [Z1]; rw [hw, hst, hk1.1]
  have hZ1_mean : ∀ k D, 0 < P.pmf D → Dist.condExp P (F1.obs k.castSucc) (Z1 k) D = 0 := by
    intro k D hD
    let f : (Fin k.1 → Traj S A H) × (Fin (h.1 + 1) → Fin S × Fin A) → Fin S → ℝ :=
      fun p s' =>
        (if (p.2 ⟨h.1, by omega⟩).1 = s ∧ (p.2 ⟨h.1, by omega⟩).2 = a ∧
            (mbqRunPrefix M.hA rule iota1 k.1 p.1).count h s a < t then
          qWeight H t ((mbqRunPrefix M.hA rule iota1 k.1 p.1).count h s a + 1)
        else 0) *
        ((mbqRunPrefix M.hA rule iota1 k.1 p.1).V ⟨h.1 + 1, by omega⟩ s' -
          (M.trans h s a).exp ((mbqRunPrefix M.hA rule iota1 k.1 p.1).V ⟨h.1 + 1, by omega⟩))
    have heq := mbqStepFilt_condExp M rule iota1 h k f D hD
    have hZ_eq : Z1 k = fun ω => f (fun i => ω ⟨i.1, lt_trans i.2 k.2⟩, fun j => ω k ⟨j.1, by omega⟩)
        (ω k ⟨h.1 + 1, by omega⟩).1 := rfl
    rw [hZ_eq, heq]
    dsimp only [f]
    by_cases hc : (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a ∧
        (mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).count h s a < t
    · have hcond : ∀ p1 p2 : ℝ, (if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a ∧
          (mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).count h s a < t then p1 else p2) = p1 :=
        fun _ _ => if_pos hc
      simp_rw [hcond]
      rw [hc.1, hc.2.1, Dist.exp_const_mul, Dist.exp_sub, Dist.exp_const, sub_self, mul_zero]
    · have hcond : ∀ p1 p2 : ℝ, (if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a ∧
          (mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).count h s a < t then p1 else p2) = p2 :=
        fun _ _ => if_neg hc
      simp_rw [hcond, zero_mul, Dist.exp_const]
  have hZ1_var : ∀ k D, 0 < P.pmf D →
      Dist.condExp P (F1.obs k.castSucc) (fun ω => (Z1 k ω) ^ 2) D =
      (w k D) ^ 2 * (M.trans h s a).var ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩) := by
    intro k D hD
    let f : (Fin k.1 → Traj S A H) × (Fin (h.1 + 1) → Fin S × Fin A) → Fin S → ℝ :=
      fun p s' =>
        ((if (p.2 ⟨h.1, by omega⟩).1 = s ∧ (p.2 ⟨h.1, by omega⟩).2 = a ∧
            (mbqRunPrefix M.hA rule iota1 k.1 p.1).count h s a < t then
          qWeight H t ((mbqRunPrefix M.hA rule iota1 k.1 p.1).count h s a + 1)
        else 0) *
        ((mbqRunPrefix M.hA rule iota1 k.1 p.1).V ⟨h.1 + 1, by omega⟩ s' -
          (M.trans h s a).exp ((mbqRunPrefix M.hA rule iota1 k.1 p.1).V ⟨h.1 + 1, by omega⟩))) ^ 2
    have heq := mbqStepFilt_condExp M rule iota1 h k f D hD
    have hZ_eq : (fun ω => (Z1 k ω) ^ 2) = fun ω => f (fun i => ω ⟨i.1, lt_trans i.2 k.2⟩, fun j => ω k ⟨j.1, by omega⟩)
        (ω k ⟨h.1 + 1, by omega⟩).1 := rfl
    rw [hZ_eq, heq]
    dsimp only [f, w, mbqStateAt]
    by_cases hc : (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a ∧
        (mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).count h s a < t
    · have hcond : ∀ p1 p2 : ℝ, (if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a ∧
          (mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).count h s a < t then p1 else p2) = p1 :=
        fun _ _ => if_pos hc
      simp_rw [hcond]
      rw [hc.1, hc.2.1]
      have hsq : ∀ s', (qWeight H t ((mbqRunPrefix M.hA rule iota1 k.1
          (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).count h s a + 1) *
          ((mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).V ⟨h.1 + 1, by omega⟩ s' -
            (M.trans h s a).exp ((mbqRunPrefix M.hA rule iota1 k.1
              (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).V ⟨h.1 + 1, by omega⟩))) ^ 2 =
          (qWeight H t ((mbqRunPrefix M.hA rule iota1 k.1
            (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).count h s a + 1)) ^ 2 *
            ((mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).V ⟨h.1 + 1, by omega⟩ s' -
              (M.trans h s a).exp ((mbqRunPrefix M.hA rule iota1 k.1
                (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).V ⟨h.1 + 1, by omega⟩)) ^ 2 := fun _ => by ring
      simp_rw [hsq]; rw [Dist.exp_const_mul]; rfl
    · have hcond : ∀ p1 p2 : ℝ, (if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a ∧
          (mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).count h s a < t then p1 else p2) = p2 :=
        fun _ _ => if_neg hc
      simp only [hcond, zero_mul, sq, mul_zero, Dist.exp_const]
  have hZ1_bound : ∀ k D, 0 < P.pmf D → |Z1 k D| ≤ 2 * (H : ℝ) / (t : ℝ) := by
    intro k D _
    have hV := (mbq_basic_invariants M.hA M.hH rule hiota_nn D k.1 (le_of_lt k.2)).1 ⟨h.1 + 1, by omega⟩
    have h0 : 0 ≤ (M.trans h s a).exp ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩) :=
      Dist.exp_nonneg _ fun s' => (hV s').1
    have h1 : (M.trans h s a).exp ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩) ≤ 1 :=
      Dist.exp_le_const _ fun s' => (hV s').2
    have hVs := hV (D k ⟨h.1 + 1, by omega⟩).1
    have hdiff : |(mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ (D k ⟨h.1 + 1, by omega⟩).1 -
        (M.trans h s a).exp ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩)| ≤ 1 := by
      rw [abs_le]; exact ⟨by linarith [hVs.1], by linarith [hVs.2]⟩
    dsimp only [Z1]
    rw [abs_mul, abs_of_nonneg (hw_bound k D).1]
    calc w k D * _ ≤ w k D * 1 := mul_le_mul_of_nonneg_left hdiff (hw_bound k D).1
      _ = w k D := mul_one _
      _ ≤ 2 * (H : ℝ) / (t : ℝ) := (hw_bound k D).2
  have hU1_le : ∀ D, 0 < P.pmf D →
      (∑ k : Fin K₀, Dist.condExp P (F1.obs k.castSucc) (fun ω => (Z1 k ω) ^ 2) D) ≤ 2 * (H : ℝ) / (t : ℝ) := by
    intro D hD
    have hsum_w : ∑ k : Fin K₀, w k D ≤ 1 := by
      let c := (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).count h s a
      have hle_min : min t c ≤ c := min_le_right _ _
      have hsum_eq : ∑ k : Fin K₀, w k D = ∑ i ∈ Finset.Icc 1 (min t c), qWeight H t i := by
        have h1 := mbq_visit_sum_eq M.hA M.hH rule hiota_nn D h s a hle_min (fun i _ => qWeight H t i)
        rw [← h1]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [w]
        have hcnt_lt_c : (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a →
            (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a < c := by
          intro hhit
          have hstep : (mbqStateAt M.hA rule iota1 D (k.1 + 1) (Nat.succ_le_of_lt k.2)).count h s a =
              (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a + 1 := by
            rw [mbqStateAt_succ]; dsimp only [mbqStep]; rw [if_pos hhit]
          have hle := mbq_count_monotone M.hA rule iota1 D (Nat.succ_le_of_lt k.2) (le_refl K₀) h s a
          rw [hstep] at hle; exact hle
        by_cases hhit : (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a
        · have hlt := hcnt_lt_c hhit
          have hiff : ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a < t) ↔
              ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a < min t c) :=
            ⟨fun h1 => lt_min h1 hlt, fun h1 => lt_of_lt_of_le h1 (min_le_left _ _)⟩
          by_cases hlt1 : (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a < t
          · rw [if_pos ⟨hhit.1, hhit.2, hlt1⟩, if_pos ⟨hhit.1, hhit.2, hiff.mp hlt1⟩]
          · rw [if_neg (fun h' => hlt1 h'.2.2), if_neg (fun h' => hlt1 (hiff.mpr h'.2.2))]
        · rw [if_neg (fun h' => hhit ⟨h'.1, h'.2.1⟩), if_neg (fun h' => hhit ⟨h'.1, h'.2.1⟩)]
      rw [hsum_eq]
      calc ∑ i ∈ Finset.Icc 1 (min t c), qWeight H t i
          ≤ ∑ i ∈ Finset.Icc 1 t, qWeight H t i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (min_le_left _ _))
              fun i hi _ => le_of_lt (lemma_2_1_pos M.hH (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
        _ = 1 := lemma_2_1_sum_eq_one M.hH ht1
    calc ∑ k : Fin K₀, Dist.condExp P (F1.obs k.castSucc) (fun ω => (Z1 k ω) ^ 2) D
        = ∑ k : Fin K₀, (w k D) ^ 2 *
            (M.trans h s a).var ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩) :=
          Finset.sum_congr rfl fun k _ => hZ1_var k D hD
      _ ≤ ∑ k : Fin K₀, (2 * (H : ℝ) / (t : ℝ)) * w k D := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hV := (mbq_basic_invariants M.hA M.hH rule hiota_nn D k.1 (le_of_lt k.2)).1 ⟨h.1 + 1, by omega⟩
          have hvar1 : (M.trans h s a).var ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩) ≤ 1 := by
            rw [Dist.var_eq_sub_sq]
            have hsq1 : (M.trans h s a).exp (fun s' => ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ s') ^ 2) ≤ 1 :=
              Dist.exp_le_const _ fun s' => by nlinarith [(hV s').1, (hV s').2]
            nlinarith [sq_nonneg ((M.trans h s a).exp ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩))]
          have hw := hw_bound k D
          calc (w k D) ^ 2 * _ ≤ (w k D) ^ 2 * 1 := mul_le_mul_of_nonneg_left hvar1 (sq_nonneg _)
            _ = w k D * w k D := by ring
            _ ≤ (2 * (H : ℝ) / (t : ℝ)) * w k D := mul_le_mul_of_nonneg_right hw.2 hw.1
      _ = (2 * (H : ℝ) / (t : ℝ)) * ∑ k : Fin K₀, w k D := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (H : ℝ) / (t : ℝ) := by nlinarith [show (0 : ℝ) < 2 * (H : ℝ) / (t : ℝ) by positivity]
  have hfr1 := lemma_2_2_peeled_freedman P F1 Z1 hZ1_meas hZ1_mean
    (b := 2 * (H : ℝ) / (t : ℝ)) (by positivity) hZ1_bound
    (Umax := 2 * (H : ℝ) / (t : ℝ)) (vmin := ((H : ℝ) / (t : ℝ)) ^ 2)
    (by positivity) (by positivity) hiota_ge1 hU1_le
  have hpeel1 : (peelCount (2 * (H : ℝ) / (t : ℝ)) (((H : ℝ) / (t : ℝ)) ^ 2) : ℝ) ≤
      log2 (8 * (K₀ : ℝ)) := by
    have hratio : (2 * (H : ℝ) / (t : ℝ)) / (((H : ℝ) / (t : ℝ)) ^ 2) ≤ 2 * (K₀ : ℝ) := by
      have hsimp : (2 * (H : ℝ) / (t : ℝ)) / (((H : ℝ) / (t : ℝ)) ^ 2) = 2 * (t : ℝ) / (H : ℝ) := by
        field_simp
      rw [hsimp, div_le_iff₀ (by positivity)]
      nlinarith
    have h1 := peelCount_le_log2_add_two (by positivity) (by positivity) (by linarith : (1 : ℝ) ≤ 2 * (K₀ : ℝ)) hratio
    have hlog8 : log2 (8 * (K₀ : ℝ)) = log2 (2 * (K₀ : ℝ)) + 2 := by
      calc log2 (8 * (K₀ : ℝ)) = log2 ((2 * (K₀ : ℝ)) * (2 : ℝ) ^ 2) := by congr 1; ring
        _ = log2 (2 * (K₀ : ℝ)) + log2 ((2 : ℝ) ^ 2) := log2_mul (by positivity) (by positivity)
        _ = log2 (2 * (K₀ : ℝ)) + 2 := by rw [log2_two_pow]; norm_num
    linarith
  refine (P.prob_mono_support ?_).trans (hfr1.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpeel1 (by norm_num)) (le_of_lt (Real.exp_pos _))))
  intro D hD ⟨htc, hgt⟩
  have hsum_eq : ∑ k : Fin K₀, Z1 k D = mbqMt M rule iota1 D h s a t := by
    have hbij := mbq_visit_sum_eq M.hA M.hH rule hiota_nn D h s a htc
      (fun i ep => qWeight H t i *
        ((mbqStateAt M.hA rule iota1 D (min ep K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩
          (D ⟨min ep (K₀ - 1), by omega⟩ ⟨h.1 + 1, by omega⟩).1 -
          (M.trans h s a).exp ((mbqStateAt M.hA rule iota1 D (min ep K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩)))
    have hL : ∑ k : Fin K₀, Z1 k D = ∑ k : Fin K₀,
        if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a ∧
            (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a < t then
          qWeight H t ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a + 1) *
            ((mbqStateAt M.hA rule iota1 D (min k.1 K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩
              (D ⟨min k.1 (K₀ - 1), by omega⟩ ⟨h.1 + 1, by omega⟩).1 -
              (M.trans h s a).exp ((mbqStateAt M.hA rule iota1 D (min k.1 K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩))
        else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [Z1, w]
      split_ifs with hc
      · have hk_eq : (⟨min k.1 (K₀ - 1), by omega⟩ : Fin K₀) = k := Fin.ext (min_eq_left (Nat.le_sub_one_of_lt k.2))
        have hst_eq := mbqStateAt_congr M.hA rule iota1 D (min_eq_left (le_of_lt k.2)) (min_le_right _ _) (le_of_lt k.2)
        rw [hk_eq, hst_eq]
      · ring
    rw [hL, hbij]
    unfold mbqMt
    refine Finset.sum_congr rfl fun i hi => ?_
    have hmi := Finset.mem_Icc.mp hi
    rcases (mbq_basic_invariants M.hA M.hH rule hiota_nn D K₀ (le_refl K₀)).2.2.2.2.1
        h s a i hmi.1 (le_trans hmi.2 htc) with ⟨he, _, _, _, _, hy⟩
    rw [hy]
    have hst_eq := mbqStateAt_congr M.hA rule iota1 D (min_eq_left (le_of_lt he)) (min_le_right _ _) (le_of_lt he)
    have hfin_eq : (⟨min ((mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histEp h s a i) (K₀ - 1), by omega⟩ : Fin K₀) =
        ⟨(mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histEp h s a i, he⟩ :=
      Fin.ext (min_eq_left (Nat.le_sub_one_of_lt he))
    rw [hst_eq, hfin_eq]
  set U := ∑ k : Fin K₀, Dist.condExp P (F1.obs k.castSucc) (fun ω => (Z1 k ω) ^ 2) D
  have hU_le_W : U ≤ 2 * (H : ℝ) / (t : ℝ) * mbqWt M rule iota1 D h s a t := by
    have hbij := mbq_visit_sum_eq M.hA M.hH rule hiota_nn D h s a htc
      (fun i ep => qWeight H t i *
        (M.trans h s a).var ((mbqStateAt M.hA rule iota1 D (min ep K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩))
    calc U
        = ∑ k : Fin K₀, (w k D) ^ 2 *
            (M.trans h s a).var ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩) :=
          Finset.sum_congr rfl fun k _ => hZ1_var k D hD
      _ ≤ ∑ k : Fin K₀, (2 * (H : ℝ) / (t : ℝ)) * (w k D *
            (M.trans h s a).var ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hw := hw_bound k D
          have hv := Dist.var_nonneg (M.trans h s a) ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩)
          calc (w k D) ^ 2 * _ = w k D * (w k D * _) := by ring
            _ ≤ (2 * (H : ℝ) / (t : ℝ)) * (w k D * _) := mul_le_mul_of_nonneg_right hw.2 (mul_nonneg hw.1 hv)
      _ = (2 * (H : ℝ) / (t : ℝ)) * ∑ k : Fin K₀, w k D *
            (M.trans h s a).var ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩) :=
          (Finset.mul_sum _ _ _).symm
      _ = 2 * (H : ℝ) / (t : ℝ) * mbqWt M rule iota1 D h s a t := by
          congr 1; unfold mbqWt; rw [← hbij]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [w]
          split_ifs with hc
          · rw [mbqStateAt_congr M.hA rule iota1 D (min_eq_left (le_of_lt k.2)) (min_le_right _ _) (le_of_lt k.2)]
          · ring
  rw [hsum_eq]
  have hWt_nn : 0 ≤ mbqWt M rule iota1 D h s a t := by
    unfold mbqWt
    refine Finset.sum_nonneg fun i hi => ?_
    have hm := Finset.mem_Icc.mp hi
    exact mul_nonneg (le_of_lt (lemma_2_1_pos M.hH hm.1 hm.2)) (Dist.var_nonneg _ _)
  have hmax_le : max U (((H : ℝ) / (t : ℝ)) ^ 2) ≤
      2 * (H : ℝ) / (t : ℝ) * mbqWt M rule iota1 D h s a t + ((H : ℝ) / (t : ℝ)) ^ 2 :=
    max_le (by linarith [sq_nonneg ((H : ℝ) / (t : ℝ))]) (by nlinarith [show (0 : ℝ) < 2 * (H : ℝ) / (t : ℝ) by positivity])
  have hsq : Real.sqrt (4 * max U (((H : ℝ) / (t : ℝ)) ^ 2) * iota1) ≤
      Real.sqrt (8 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t) +
      2 * (H : ℝ) * Real.sqrt iota1 / (t : ℝ) := by
    calc Real.sqrt (4 * max U (((H : ℝ) / (t : ℝ)) ^ 2) * iota1)
        ≤ Real.sqrt (4 * (2 * (H : ℝ) / (t : ℝ) * mbqWt M rule iota1 D h s a t + ((H : ℝ) / (t : ℝ)) ^ 2) * iota1) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt (8 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t +
            (2 * (H : ℝ) * Real.sqrt iota1 / (t : ℝ)) ^ 2) := by
          congr 1
          have : (2 * (H : ℝ) * Real.sqrt iota1 / (t : ℝ)) ^ 2 =
              4 * ((H : ℝ) / (t : ℝ)) ^ 2 * (Real.sqrt iota1) ^ 2 := by ring
          rw [this, Real.sq_sqrt hiota_nn]; ring
      _ ≤ Real.sqrt (8 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t) +
            Real.sqrt ((2 * (H : ℝ) * Real.sqrt iota1 / (t : ℝ)) ^ 2) :=
          sqrt_add_le (by positivity) (sq_nonneg _)
      _ = Real.sqrt (8 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t) +
            2 * (H : ℝ) * Real.sqrt iota1 / (t : ℝ) := by
          rw [Real.sqrt_sq (by positivity)]
  have hsq_le_iota : Real.sqrt iota1 ≤ iota1 :=
    (Real.sqrt_le_sqrt (by nlinarith : iota1 ≤ iota1 ^ 2)).trans_eq (Real.sqrt_sq hiota_nn)
  have hlin : 2 * (H : ℝ) * Real.sqrt iota1 / (t : ℝ) + (2 * (H : ℝ) / (t : ℝ)) * iota1 / 3 ≤
      3 * (H : ℝ) * iota1 / (t : ℝ) := by
    have h1 : 2 * (H : ℝ) * Real.sqrt iota1 / (t : ℝ) ≤ 2 * (H : ℝ) * iota1 / (t : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le_iota (by positivity)) (le_of_lt ht_pos)
    have h2 : 2 * (H : ℝ) * iota1 / (t : ℝ) + (2 * (H : ℝ) / (t : ℝ)) * iota1 / 3 =
        (8 / 3 : ℝ) * ((H : ℝ) * iota1 / (t : ℝ)) := by ring
    have h3 : 3 * (H : ℝ) * iota1 / (t : ℝ) = 3 * ((H : ℝ) * iota1 / (t : ℝ)) := by ring
    have hp : 0 ≤ (H : ℝ) * iota1 / (t : ℝ) := by positivity
    calc 2 * (H : ℝ) * Real.sqrt iota1 / (t : ℝ) + (2 * (H : ℝ) / (t : ℝ)) * iota1 / 3
        ≤ 2 * (H : ℝ) * iota1 / (t : ℝ) + (2 * (H : ℝ) / (t : ℝ)) * iota1 / 3 := add_le_add_right h1 _
      _ = (8 / 3 : ℝ) * ((H : ℝ) * iota1 / (t : ℝ)) := h2
      _ ≤ 3 * ((H : ℝ) * iota1 / (t : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hp
      _ = 3 * (H : ℝ) * iota1 / (t : ℝ) := h3.symm
  dsimp only
  calc Real.sqrt (4 * max U (((H : ℝ) / (t : ℝ)) ^ 2) * iota1) + 2 * (H : ℝ) / (t : ℝ) * iota1 / 3
      ≤ (Real.sqrt (8 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t) +
          2 * (H : ℝ) * Real.sqrt iota1 / (t : ℝ)) + 2 * (H : ℝ) / (t : ℝ) * iota1 / 3 := add_le_add_right hsq _
    _ = Real.sqrt (8 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t) +
          (2 * (H : ℝ) * Real.sqrt iota1 / (t : ℝ) + 2 * (H : ℝ) / (t : ℝ) * iota1 / 3) := by ring
    _ ≤ Real.sqrt (8 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t) +
          3 * (H : ℝ) * iota1 / (t : ℝ) := add_le_add_left hlin _
    _ ≤ |mbqMt M rule iota1 D h s a t| := le_of_lt hgt

private lemma lemma_3_1_part1_quad {S A H K₀ : ℕ} (M : MDP S A H) (hH2 : 2 ≤ H) (hK0 : 1 ≤ K₀)
    (rule : CountRewardRule S A H) {iota1 : ℝ} (hiota_ge1 : 1 ≤ iota1)
    (h : Fin (H - 1)) (s : Fin S) (a : Fin A) (t0 : Fin K₀) :
    let t := t0.1 + 1
    (rolloutDist M (mbqExplorer M.hA rule iota1 K₀)).prob (fun D =>
        t ≤ (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).count h s a ∧
        Real.sqrt (32 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t) +
          3 * (H : ℝ) * iota1 / (t : ℝ) < |mbqMt2 M rule iota1 D h s a t|) ≤
      2 * log2 (32 * (K₀ : ℝ)) * Real.exp (-iota1) := by
  intro t
  have hH1 : (2 : ℝ) ≤ (H : ℝ) := Nat.ofNat_le_cast.mpr hH2
  have hK01 : (1 : ℝ) ≤ (K₀ : ℝ) := Nat.one_le_cast.mpr hK0
  have hiota_nn : 0 ≤ iota1 := by linarith
  have ht1 : 1 ≤ t := Nat.succ_pos _
  have ht_le : (t : ℝ) ≤ (K₀ : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt t0.2)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  let P := rolloutDist M (mbqExplorer M.hA rule iota1 K₀)
  let F1 := mbqStepFilt S A H K₀ h
  let w : Fin K₀ → (Fin K₀ → Traj S A H) → ℝ := fun k D =>
    if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a ∧
        (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a < t then
      qWeight H t ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a + 1)
    else 0
  have hw_meas : ∀ k : Fin K₀, Dist.MeasurableOn (F1.obs k.castSucc) (w k) := by
    intro k D₁ D₂ heq
    dsimp only [F1, mbqStepFilt] at heq
    have hk : k.castSucc.1 < K₀ := k.2
    rw [dif_pos hk, dif_pos hk] at heq
    have hp := Prod.ext_iff.mp (Sum.inl.inj heq)
    have hpre1 : (fun i : Fin k.1 => D₁ ⟨i.1, lt_trans i.2 k.2⟩) = fun i : Fin k.1 => D₂ ⟨i.1, lt_trans i.2 k.2⟩ := hp.1
    have hst : mbqStateAt M.hA rule iota1 D₁ k.1 (le_of_lt k.2) =
        mbqStateAt M.hA rule iota1 D₂ k.1 (le_of_lt k.2) := by
      unfold mbqStateAt; rw [hpre1]
    have hsa : D₁ k ⟨h.1, by omega⟩ = D₂ k ⟨h.1, by omega⟩ := congrFun hp.2 ⟨h.1, by omega⟩
    simp only [w, hst, hsa]
  have hw_bound : ∀ k D, 0 ≤ w k D ∧ w k D ≤ 2 * (H : ℝ) / (t : ℝ) := by
    intro k D; dsimp only [w]
    split_ifs with hc
    · exact ⟨le_of_lt (lemma_2_1_pos M.hH (by omega) (by omega)),
        (lemma_2_1_mono M.hH (by omega) (by omega)).trans (qAlpha_le_two_H_div M.hH ht1)⟩
    · exact ⟨le_refl 0, by positivity⟩
  let Z2 : Fin K₀ → (Fin K₀ → Traj S A H) → ℝ := fun k D =>
    w k D * (((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ (D k ⟨h.1 + 1, by omega⟩).1) ^ 2 -
      (M.trans h s a).exp (fun s' => ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ s') ^ 2))
  have hZ2_meas : ∀ k : Fin K₀, Dist.MeasurableOn (F1.obs k.succ) (Z2 k) := by
    intro k D₁ D₂ heq
    have hpre := F1.refine k D₁ D₂ heq
    have hw := hw_meas k D₁ D₂ hpre
    have hk1 : D₁ k ⟨h.1 + 1, by omega⟩ = D₂ k ⟨h.1 + 1, by omega⟩ ∧
        (fun i : Fin k.1 => D₁ ⟨i.1, lt_trans i.2 k.2⟩) = (fun i : Fin k.1 => D₂ ⟨i.1, lt_trans i.2 k.2⟩) := by
      dsimp only [F1, mbqStepFilt] at heq
      by_cases hs : k.1 + 1 < K₀
      · have hs' : k.succ.1 < K₀ := hs
        rw [dif_pos hs', dif_pos hs'] at heq
        have hfst : (fun i : Fin (k.1 + 1) => D₁ ⟨i.1, lt_trans i.2 hs'⟩) =
            fun i : Fin (k.1 + 1) => D₂ ⟨i.1, lt_trans i.2 hs'⟩ :=
          congrArg Prod.fst (Sum.inl.inj heq)
        exact ⟨congrFun (congrFun hfst ⟨k.1, Nat.lt_succ_self k.1⟩) ⟨h.1 + 1, by omega⟩,
          funext fun i => congrFun hfst ⟨i.1, Nat.lt_succ_of_lt i.2⟩⟩
      · have hs' : ¬ k.succ.1 < K₀ := hs
        rw [dif_neg hs', dif_neg hs'] at heq
        have hD : D₁ = D₂ := Sum.inr.inj heq
        subst hD; exact ⟨rfl, rfl⟩
    have hst : mbqStateAt M.hA rule iota1 D₁ k.1 (le_of_lt k.2) =
        mbqStateAt M.hA rule iota1 D₂ k.1 (le_of_lt k.2) := by
      unfold mbqStateAt; rw [hk1.2]
    dsimp only [Z2]; rw [hw, hst, hk1.1]
  have hZ2_mean : ∀ k D, 0 < P.pmf D → Dist.condExp P (F1.obs k.castSucc) (Z2 k) D = 0 := by
    intro k D hD
    let f : (Fin k.1 → Traj S A H) × (Fin (h.1 + 1) → Fin S × Fin A) → Fin S → ℝ :=
      fun p s' =>
        (if (p.2 ⟨h.1, by omega⟩).1 = s ∧ (p.2 ⟨h.1, by omega⟩).2 = a ∧
            (mbqRunPrefix M.hA rule iota1 k.1 p.1).count h s a < t then
          qWeight H t ((mbqRunPrefix M.hA rule iota1 k.1 p.1).count h s a + 1)
        else 0) *
        (((mbqRunPrefix M.hA rule iota1 k.1 p.1).V ⟨h.1 + 1, by omega⟩ s') ^ 2 -
          (M.trans h s a).exp (fun s'' => ((mbqRunPrefix M.hA rule iota1 k.1 p.1).V ⟨h.1 + 1, by omega⟩ s'') ^ 2))
    have heq := mbqStepFilt_condExp M rule iota1 h k f D hD
    have hZ_eq : Z2 k = fun ω => f (fun i => ω ⟨i.1, lt_trans i.2 k.2⟩, fun j => ω k ⟨j.1, by omega⟩)
        (ω k ⟨h.1 + 1, by omega⟩).1 := rfl
    rw [hZ_eq, heq]
    dsimp only [f]
    by_cases hc : (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a ∧
        (mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).count h s a < t
    · have hcond : ∀ p1 p2 : ℝ, (if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a ∧
          (mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).count h s a < t then p1 else p2) = p1 :=
        fun _ _ => if_pos hc
      simp_rw [hcond]
      rw [hc.1, hc.2.1, Dist.exp_const_mul, Dist.exp_sub, Dist.exp_const, sub_self, mul_zero]
    · have hcond : ∀ p1 p2 : ℝ, (if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a ∧
          (mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).count h s a < t then p1 else p2) = p2 :=
        fun _ _ => if_neg hc
      simp_rw [hcond, zero_mul, Dist.exp_const]
  have hZ2_var : ∀ k D, 0 < P.pmf D →
      Dist.condExp P (F1.obs k.castSucc) (fun ω => (Z2 k ω) ^ 2) D ≤
      4 * (w k D) ^ 2 * (M.trans h s a).var
        ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩) := by
    intro k D hD
    let f : (Fin k.1 → Traj S A H) × (Fin (h.1 + 1) → Fin S × Fin A) → Fin S → ℝ :=
      fun p s' =>
        ((if (p.2 ⟨h.1, by omega⟩).1 = s ∧ (p.2 ⟨h.1, by omega⟩).2 = a ∧
            (mbqRunPrefix M.hA rule iota1 k.1 p.1).count h s a < t then
          qWeight H t ((mbqRunPrefix M.hA rule iota1 k.1 p.1).count h s a + 1)
        else 0) *
        (((mbqRunPrefix M.hA rule iota1 k.1 p.1).V ⟨h.1 + 1, by omega⟩ s') ^ 2 -
          (M.trans h s a).exp (fun s'' => ((mbqRunPrefix M.hA rule iota1 k.1 p.1).V ⟨h.1 + 1, by omega⟩ s'') ^ 2))) ^ 2
    have heq := mbqStepFilt_condExp M rule iota1 h k f D hD
    have hZ_eq : (fun ω => (Z2 k ω) ^ 2) = fun ω => f (fun i => ω ⟨i.1, lt_trans i.2 k.2⟩, fun j => ω k ⟨j.1, by omega⟩)
        (ω k ⟨h.1 + 1, by omega⟩).1 := rfl
    rw [hZ_eq, heq]
    dsimp only [f, w, mbqStateAt]
    by_cases hc : (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a ∧
        (mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).count h s a < t
    · have hcond : ∀ p1 p2 : ℝ, (if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a ∧
          (mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).count h s a < t then p1 else p2) = p1 :=
        fun _ _ => if_pos hc
      simp_rw [hcond]
      rw [hc.1, hc.2.1]
      have hsq : ∀ s', (qWeight H t ((mbqRunPrefix M.hA rule iota1 k.1
          (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).count h s a + 1) *
          (((mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).V ⟨h.1 + 1, by omega⟩ s') ^ 2 -
            (M.trans h s a).exp (fun s'' => ((mbqRunPrefix M.hA rule iota1 k.1
              (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).V ⟨h.1 + 1, by omega⟩ s'') ^ 2))) ^ 2 =
          (qWeight H t ((mbqRunPrefix M.hA rule iota1 k.1
            (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).count h s a + 1)) ^ 2 *
            (((mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).V ⟨h.1 + 1, by omega⟩ s') ^ 2 -
              (M.trans h s a).exp (fun s'' => ((mbqRunPrefix M.hA rule iota1 k.1
                (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).V ⟨h.1 + 1, by omega⟩ s'') ^ 2)) ^ 2 := fun _ => by ring
      simp_rw [hsq]; rw [Dist.exp_const_mul]
      have hV := (mbq_basic_invariants M.hA M.hH rule hiota_nn D k.1 (le_of_lt k.2)).1 ⟨h.1 + 1, by omega⟩
      have h4 := (M.trans h s a).var_sq_le_four_var (fun s' => (hV s').1) (fun s' => (hV s').2)
      have hq_nn := sq_nonneg (qWeight H t ((mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).count h s a + 1))
      calc (qWeight H t ((mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).count h s a + 1)) ^ 2 *
            (M.trans h s a).var (fun s' => ((mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).V ⟨h.1 + 1, by omega⟩ s') ^ 2)
          ≤ (qWeight H t ((mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).count h s a + 1)) ^ 2 *
            (4 * (M.trans h s a).var ((mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).V ⟨h.1 + 1, by omega⟩)) :=
            mul_le_mul_of_nonneg_left h4 hq_nn
        _ = 4 * (qWeight H t ((mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).count h s a + 1)) ^ 2 *
            (M.trans h s a).var ((mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).V ⟨h.1 + 1, by omega⟩) := by ring
    · have hcond : ∀ p1 p2 : ℝ, (if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a ∧
          (mbqRunPrefix M.hA rule iota1 k.1 (fun i => D ⟨i.1, lt_trans i.2 k.2⟩)).count h s a < t then p1 else p2) = p2 :=
        fun _ _ => if_neg hc
      simp only [hcond, zero_mul, sq, mul_zero, Dist.exp_const]; exact le_refl 0
  have hZ2_bound : ∀ k D, 0 < P.pmf D → |Z2 k D| ≤ 2 * (H : ℝ) / (t : ℝ) := by
    intro k D _
    have hV := (mbq_basic_invariants M.hA M.hH rule hiota_nn D k.1 (le_of_lt k.2)).1 ⟨h.1 + 1, by omega⟩
    have h0 : 0 ≤ (M.trans h s a).exp (fun s' => ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ s') ^ 2) :=
      Dist.exp_nonneg _ fun _ => sq_nonneg _
    have h1 : (M.trans h s a).exp (fun s' => ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ s') ^ 2) ≤ 1 :=
      Dist.exp_le_const _ fun s' => by nlinarith [(hV s').1, (hV s').2]
    have hVs := hV (D k ⟨h.1 + 1, by omega⟩).1
    have hcur0 : 0 ≤ ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ (D k ⟨h.1 + 1, by omega⟩).1) ^ 2 := sq_nonneg _
    have hcur1 : ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ (D k ⟨h.1 + 1, by omega⟩).1) ^ 2 ≤ 1 := by
      nlinarith [hVs.1, hVs.2]
    have hdiff : |((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ (D k ⟨h.1 + 1, by omega⟩).1) ^ 2 -
        (M.trans h s a).exp (fun s' => ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ s') ^ 2)| ≤ 1 := by
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    dsimp only [Z2]
    rw [abs_mul, abs_of_nonneg (hw_bound k D).1]
    calc w k D * _ ≤ w k D * 1 := mul_le_mul_of_nonneg_left hdiff (hw_bound k D).1
      _ = w k D := mul_one _
      _ ≤ 2 * (H : ℝ) / (t : ℝ) := (hw_bound k D).2
  have hU2_le : ∀ D, 0 < P.pmf D →
      (∑ k : Fin K₀, Dist.condExp P (F1.obs k.castSucc) (fun ω => (Z2 k ω) ^ 2) D) ≤ 8 * (H : ℝ) / (t : ℝ) := by
    intro D hD
    have hsum_w : ∑ k : Fin K₀, w k D ≤ 1 := by
      let c := (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).count h s a
      have hle_min : min t c ≤ c := min_le_right _ _
      have hsum_eq : ∑ k : Fin K₀, w k D = ∑ i ∈ Finset.Icc 1 (min t c), qWeight H t i := by
        have h1 := mbq_visit_sum_eq M.hA M.hH rule hiota_nn D h s a hle_min (fun i _ => qWeight H t i)
        rw [← h1]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [w]
        by_cases hhit : (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a
        · have hstep : (mbqStateAt M.hA rule iota1 D (k.1 + 1) (Nat.succ_le_of_lt k.2)).count h s a =
              (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a + 1 := by
            rw [mbqStateAt_succ]; dsimp only [mbqStep]; rw [if_pos hhit]
          have hlt : (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a < c := by
            have hle := mbq_count_monotone M.hA rule iota1 D (Nat.succ_le_of_lt k.2) (le_refl K₀) h s a
            rw [hstep] at hle; exact hle
          have hiff : ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a < t) ↔
              ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a < min t c) :=
            ⟨fun h1 => lt_min h1 hlt, fun h1 => lt_of_lt_of_le h1 (min_le_left _ _)⟩
          by_cases hlt1 : (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a < t
          · rw [if_pos ⟨hhit.1, hhit.2, hlt1⟩, if_pos ⟨hhit.1, hhit.2, hiff.mp hlt1⟩]
          · rw [if_neg (fun h' => hlt1 h'.2.2), if_neg (fun h' => hlt1 (hiff.mpr h'.2.2))]
        · rw [if_neg (fun h' => hhit ⟨h'.1, h'.2.1⟩), if_neg (fun h' => hhit ⟨h'.1, h'.2.1⟩)]
      rw [hsum_eq]
      calc ∑ i ∈ Finset.Icc 1 (min t c), qWeight H t i
          ≤ ∑ i ∈ Finset.Icc 1 t, qWeight H t i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (min_le_left _ _))
              fun i hi _ => le_of_lt (lemma_2_1_pos M.hH (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
        _ = 1 := lemma_2_1_sum_eq_one M.hH ht1
    calc ∑ k : Fin K₀, Dist.condExp P (F1.obs k.castSucc) (fun ω => (Z2 k ω) ^ 2) D
        ≤ ∑ k : Fin K₀, 4 * (w k D) ^ 2 *
            (M.trans h s a).var ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩) :=
          Finset.sum_le_sum fun k _ => hZ2_var k D hD
      _ ≤ ∑ k : Fin K₀, (8 * (H : ℝ) / (t : ℝ)) * w k D := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hV := (mbq_basic_invariants M.hA M.hH rule hiota_nn D k.1 (le_of_lt k.2)).1 ⟨h.1 + 1, by omega⟩
          have hvar1 : (M.trans h s a).var ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩) ≤ 1 := by
            rw [Dist.var_eq_sub_sq]
            have hsq1 : (M.trans h s a).exp (fun s' => ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ s') ^ 2) ≤ 1 :=
              Dist.exp_le_const _ fun s' => by nlinarith [(hV s').1, (hV s').2]
            nlinarith [sq_nonneg ((M.trans h s a).exp ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩))]
          have hw := hw_bound k D
          have h4w : 4 * w k D ≤ 8 * (H : ℝ) / (t : ℝ) := by
            calc 4 * w k D ≤ 4 * (2 * (H : ℝ) / (t : ℝ)) := by linarith [hw.2]
              _ = 8 * (H : ℝ) / (t : ℝ) := by ring
          calc 4 * (w k D) ^ 2 * _ ≤ 4 * (w k D) ^ 2 * 1 := mul_le_mul_of_nonneg_left hvar1 (by positivity)
            _ = (4 * w k D) * w k D := by ring
            _ ≤ (8 * (H : ℝ) / (t : ℝ)) * w k D := mul_le_mul_of_nonneg_right h4w hw.1
      _ = (8 * (H : ℝ) / (t : ℝ)) * ∑ k : Fin K₀, w k D := (Finset.mul_sum _ _ _).symm
      _ ≤ 8 * (H : ℝ) / (t : ℝ) := by nlinarith [show (0 : ℝ) < 8 * (H : ℝ) / (t : ℝ) by positivity]
  have hfr2 := lemma_2_2_peeled_freedman P F1 Z2 hZ2_meas hZ2_mean
    (b := 2 * (H : ℝ) / (t : ℝ)) (by positivity) hZ2_bound
    (Umax := 8 * (H : ℝ) / (t : ℝ)) (vmin := ((H : ℝ) / (t : ℝ)) ^ 2)
    (by positivity) (by positivity) hiota_ge1 hU2_le
  have hpeel2 : (peelCount (8 * (H : ℝ) / (t : ℝ)) (((H : ℝ) / (t : ℝ)) ^ 2) : ℝ) ≤
      log2 (32 * (K₀ : ℝ)) := by
    have hratio : (8 * (H : ℝ) / (t : ℝ)) / (((H : ℝ) / (t : ℝ)) ^ 2) ≤ 8 * (K₀ : ℝ) := by
      have hsimp : (8 * (H : ℝ) / (t : ℝ)) / (((H : ℝ) / (t : ℝ)) ^ 2) = 8 * (t : ℝ) / (H : ℝ) := by
        field_simp
      rw [hsimp, div_le_iff₀ (by positivity)]
      nlinarith
    have h1 := peelCount_le_log2_add_two (by positivity) (by positivity) (by linarith : (1 : ℝ) ≤ 8 * (K₀ : ℝ)) hratio
    have hlog32 : log2 (32 * (K₀ : ℝ)) = log2 (8 * (K₀ : ℝ)) + 2 := by
      calc log2 (32 * (K₀ : ℝ)) = log2 ((8 * (K₀ : ℝ)) * (2 : ℝ) ^ 2) := by congr 1; ring
        _ = log2 (8 * (K₀ : ℝ)) + log2 ((2 : ℝ) ^ 2) := log2_mul (by positivity) (by positivity)
        _ = log2 (8 * (K₀ : ℝ)) + 2 := by rw [log2_two_pow]; norm_num
    linarith
  refine (P.prob_mono_support ?_).trans (hfr2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpeel2 (by norm_num)) (le_of_lt (Real.exp_pos _))))
  intro D hD ⟨htc, hgt⟩
  have hsum_eq : ∑ k : Fin K₀, Z2 k D = mbqMt2 M rule iota1 D h s a t := by
    have hbij := mbq_visit_sum_eq M.hA M.hH rule hiota_nn D h s a htc
      (fun i ep => qWeight H t i *
        (((mbqStateAt M.hA rule iota1 D (min ep K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩
          (D ⟨min ep (K₀ - 1), by omega⟩ ⟨h.1 + 1, by omega⟩).1) ^ 2 -
          (M.trans h s a).exp (fun s' => ((mbqStateAt M.hA rule iota1 D (min ep K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩ s') ^ 2)))
    have hL : ∑ k : Fin K₀, Z2 k D = ∑ k : Fin K₀,
        if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a ∧
            (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a < t then
          qWeight H t ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a + 1) *
            (((mbqStateAt M.hA rule iota1 D (min k.1 K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩
              (D ⟨min k.1 (K₀ - 1), by omega⟩ ⟨h.1 + 1, by omega⟩).1) ^ 2 -
              (M.trans h s a).exp (fun s' => ((mbqStateAt M.hA rule iota1 D (min k.1 K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩ s') ^ 2))
        else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [Z2, w]
      split_ifs with hc
      · have hk_eq : (⟨min k.1 (K₀ - 1), by omega⟩ : Fin K₀) = k := Fin.ext (min_eq_left (Nat.le_sub_one_of_lt k.2))
        have hst_eq := mbqStateAt_congr M.hA rule iota1 D (min_eq_left (le_of_lt k.2)) (min_le_right _ _) (le_of_lt k.2)
        rw [hk_eq, hst_eq]
      · ring
    rw [hL, hbij]
    unfold mbqMt2
    refine Finset.sum_congr rfl fun i hi => ?_
    have hmi := Finset.mem_Icc.mp hi
    rcases (mbq_basic_invariants M.hA M.hH rule hiota_nn D K₀ (le_refl K₀)).2.2.2.2.1
        h s a i hmi.1 (le_trans hmi.2 htc) with ⟨he, _, _, _, _, hy⟩
    rw [hy]
    have hst_eq := mbqStateAt_congr M.hA rule iota1 D (min_eq_left (le_of_lt he)) (min_le_right _ _) (le_of_lt he)
    have hfin_eq : (⟨min ((mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histEp h s a i) (K₀ - 1), by omega⟩ : Fin K₀) =
        ⟨(mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histEp h s a i, he⟩ :=
      Fin.ext (min_eq_left (Nat.le_sub_one_of_lt he))
    rw [hst_eq, hfin_eq]
  set U2 := ∑ k : Fin K₀, Dist.condExp P (F1.obs k.castSucc) (fun ω => (Z2 k ω) ^ 2) D
  have hU2_le_8W : U2 ≤ 8 * (H : ℝ) / (t : ℝ) * mbqWt M rule iota1 D h s a t := by
    have hbij := mbq_visit_sum_eq M.hA M.hH rule hiota_nn D h s a htc
      (fun i ep => qWeight H t i *
        (M.trans h s a).var ((mbqStateAt M.hA rule iota1 D (min ep K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩))
    calc U2
        ≤ ∑ k : Fin K₀, 4 * (w k D) ^ 2 *
            (M.trans h s a).var ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩) :=
          Finset.sum_le_sum fun k _ => hZ2_var k D hD
      _ ≤ ∑ k : Fin K₀, (8 * (H : ℝ) / (t : ℝ)) * (w k D *
            (M.trans h s a).var ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hw := hw_bound k D
          have hv := Dist.var_nonneg (M.trans h s a) ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩)
          have h4w : 4 * w k D ≤ 8 * (H : ℝ) / (t : ℝ) := by
            calc 4 * w k D ≤ 4 * (2 * (H : ℝ) / (t : ℝ)) := by linarith [hw.2]
              _ = 8 * (H : ℝ) / (t : ℝ) := by ring
          calc 4 * (w k D) ^ 2 * _ = (4 * w k D) * (w k D * _) := by ring
            _ ≤ (8 * (H : ℝ) / (t : ℝ)) * (w k D * _) := mul_le_mul_of_nonneg_right h4w (mul_nonneg hw.1 hv)
      _ = (8 * (H : ℝ) / (t : ℝ)) * ∑ k : Fin K₀, w k D *
            (M.trans h s a).var ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩) :=
          (Finset.mul_sum _ _ _).symm
      _ = 8 * (H : ℝ) / (t : ℝ) * mbqWt M rule iota1 D h s a t := by
          congr 1; unfold mbqWt; rw [← hbij]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [w]
          split_ifs with hc
          · rw [mbqStateAt_congr M.hA rule iota1 D (min_eq_left (le_of_lt k.2)) (min_le_right _ _) (le_of_lt k.2)]
          · ring
  rw [hsum_eq]
  have hWt_nn : 0 ≤ mbqWt M rule iota1 D h s a t := by
    unfold mbqWt
    refine Finset.sum_nonneg fun i hi => ?_
    have hm := Finset.mem_Icc.mp hi
    exact mul_nonneg (le_of_lt (lemma_2_1_pos M.hH hm.1 hm.2)) (Dist.var_nonneg _ _)
  have hsq : Real.sqrt (4 * max U2 (((H : ℝ) / (t : ℝ)) ^ 2) * iota1) ≤
      Real.sqrt (32 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t) +
      2 * (H : ℝ) * Real.sqrt iota1 / (t : ℝ) := by
    have hmax_le : max U2 (((H : ℝ) / (t : ℝ)) ^ 2) ≤
        8 * (H : ℝ) / (t : ℝ) * mbqWt M rule iota1 D h s a t + ((H : ℝ) / (t : ℝ)) ^ 2 :=
      max_le (by linarith [sq_nonneg ((H : ℝ) / (t : ℝ))]) (by nlinarith [show (0 : ℝ) < 8 * (H : ℝ) / (t : ℝ) by positivity])
    calc Real.sqrt (4 * max U2 (((H : ℝ) / (t : ℝ)) ^ 2) * iota1)
        ≤ Real.sqrt (4 * (8 * (H : ℝ) / (t : ℝ) * mbqWt M rule iota1 D h s a t + ((H : ℝ) / (t : ℝ)) ^ 2) * iota1) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt (32 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t +
            (2 * (H : ℝ) * Real.sqrt iota1 / (t : ℝ)) ^ 2) := by
          congr 1
          have : (2 * (H : ℝ) * Real.sqrt iota1 / (t : ℝ)) ^ 2 =
              4 * ((H : ℝ) / (t : ℝ)) ^ 2 * (Real.sqrt iota1) ^ 2 := by ring
          rw [this, Real.sq_sqrt hiota_nn]; ring
      _ ≤ Real.sqrt (32 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t) +
            Real.sqrt ((2 * (H : ℝ) * Real.sqrt iota1 / (t : ℝ)) ^ 2) :=
          sqrt_add_le (by positivity) (sq_nonneg _)
      _ = Real.sqrt (32 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t) +
            2 * (H : ℝ) * Real.sqrt iota1 / (t : ℝ) := by
          rw [Real.sqrt_sq (by positivity)]
  have hsq_le_iota : Real.sqrt iota1 ≤ iota1 :=
    (Real.sqrt_le_sqrt (by nlinarith : iota1 ≤ iota1 ^ 2)).trans_eq (Real.sqrt_sq hiota_nn)
  have hlin : 2 * (H : ℝ) * Real.sqrt iota1 / (t : ℝ) + (2 * (H : ℝ) / (t : ℝ)) * iota1 / 3 ≤
      3 * (H : ℝ) * iota1 / (t : ℝ) := by
    have h1 : 2 * (H : ℝ) * Real.sqrt iota1 / (t : ℝ) ≤ 2 * (H : ℝ) * iota1 / (t : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le_iota (by positivity)) (le_of_lt ht_pos)
    have h2 : 2 * (H : ℝ) * iota1 / (t : ℝ) + (2 * (H : ℝ) / (t : ℝ)) * iota1 / 3 =
        (8 / 3 : ℝ) * ((H : ℝ) * iota1 / (t : ℝ)) := by ring
    have h3 : 3 * (H : ℝ) * iota1 / (t : ℝ) = 3 * ((H : ℝ) * iota1 / (t : ℝ)) := by ring
    have hp : 0 ≤ (H : ℝ) * iota1 / (t : ℝ) := by positivity
    calc 2 * (H : ℝ) * Real.sqrt iota1 / (t : ℝ) + (2 * (H : ℝ) / (t : ℝ)) * iota1 / 3
        ≤ 2 * (H : ℝ) * iota1 / (t : ℝ) + (2 * (H : ℝ) / (t : ℝ)) * iota1 / 3 := add_le_add_right h1 _
      _ = (8 / 3 : ℝ) * ((H : ℝ) * iota1 / (t : ℝ)) := h2
      _ ≤ 3 * ((H : ℝ) * iota1 / (t : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hp
      _ = 3 * (H : ℝ) * iota1 / (t : ℝ) := h3.symm
  dsimp only
  calc Real.sqrt (4 * max U2 (((H : ℝ) / (t : ℝ)) ^ 2) * iota1) + 2 * (H : ℝ) / (t : ℝ) * iota1 / 3
      ≤ (Real.sqrt (32 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t) +
          2 * (H : ℝ) * Real.sqrt iota1 / (t : ℝ)) + 2 * (H : ℝ) / (t : ℝ) * iota1 / 3 := add_le_add_right hsq _
    _ = Real.sqrt (32 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t) +
          (2 * (H : ℝ) * Real.sqrt iota1 / (t : ℝ) + 2 * (H : ℝ) / (t : ℝ) * iota1 / 3) := by ring
    _ ≤ Real.sqrt (32 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t) +
          3 * (H : ℝ) * iota1 / (t : ℝ) := add_le_add_left hlin _
    _ ≤ |mbqMt2 M rule iota1 D h s a t| := le_of_lt hgt

private lemma lemma_3_1_part1 {S A H K₀ : ℕ} (M : MDP S A H) (hH2 : 2 ≤ H) (hK0 : 1 ≤ K₀)
    (rule : CountRewardRule S A H) {iota1 : ℝ} (hiota_ge1 : 1 ≤ iota1)
    (h : Fin (H - 1)) (s : Fin S) (a : Fin A) (t0 : Fin K₀) :
    let t := t0.1 + 1
    (rolloutDist M (mbqExplorer M.hA rule iota1 K₀)).prob (fun D =>
        t ≤ (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).count h s a ∧
        (Real.sqrt (8 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t) +
          3 * (H : ℝ) * iota1 / (t : ℝ) < |mbqMt M rule iota1 D h s a t| ∨
         Real.sqrt (32 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t) +
          3 * (H : ℝ) * iota1 / (t : ℝ) < |mbqMt2 M rule iota1 D h s a t|)) ≤
      4 * log2 (16 * (K₀ : ℝ) * (H : ℝ)) * Real.exp (-iota1) := by
  intro t
  have hH1 : (2 : ℝ) ≤ (H : ℝ) := Nat.ofNat_le_cast.mpr hH2
  have hK01 : (1 : ℝ) ≤ (K₀ : ℝ) := Nat.one_le_cast.mpr hK0
  let P := rolloutDist M (mbqExplorer M.hA rule iota1 K₀)
  have hprob1 := lemma_3_1_part1_lin M hH2 hK0 rule hiota_ge1 h s a t0
  have hprob2 := lemma_3_1_part1_quad M hH2 hK0 rule hiota_ge1 h s a t0
  have hlog_combine : 2 * log2 (8 * (K₀ : ℝ)) + 2 * log2 (32 * (K₀ : ℝ)) ≤
      4 * log2 (16 * (K₀ : ℝ) * (H : ℝ)) := by
    have h8 : log2 (8 * (K₀ : ℝ)) = 3 + log2 (K₀ : ℝ) := by
      calc log2 (8 * (K₀ : ℝ)) = log2 ((2 : ℝ) ^ 3 * (K₀ : ℝ)) := by congr 1; ring
        _ = log2 ((2 : ℝ) ^ 3) + log2 (K₀ : ℝ) := log2_mul (by positivity) (by positivity)
        _ = 3 + log2 (K₀ : ℝ) := by rw [log2_two_pow]; norm_num
    have h32 : log2 (32 * (K₀ : ℝ)) = 5 + log2 (K₀ : ℝ) := by
      calc log2 (32 * (K₀ : ℝ)) = log2 ((2 : ℝ) ^ 5 * (K₀ : ℝ)) := by congr 1; ring
        _ = log2 ((2 : ℝ) ^ 5) + log2 (K₀ : ℝ) := log2_mul (by positivity) (by positivity)
        _ = 5 + log2 (K₀ : ℝ) := by rw [log2_two_pow]; norm_num
    have h16 : log2 (16 * (K₀ : ℝ)) = 4 + log2 (K₀ : ℝ) := by
      calc log2 (16 * (K₀ : ℝ)) = log2 ((2 : ℝ) ^ 4 * (K₀ : ℝ)) := by congr 1; ring
        _ = log2 ((2 : ℝ) ^ 4) + log2 (K₀ : ℝ) := log2_mul (by positivity) (by positivity)
        _ = 4 + log2 (K₀ : ℝ) := by rw [log2_two_pow]; norm_num
    have hmono : log2 (16 * (K₀ : ℝ)) ≤ log2 (16 * (K₀ : ℝ) * (H : ℝ)) :=
      log2_mono (by positivity) (by nlinarith)
    linarith
  have hcomb : P.prob (fun D => t ≤ (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).count h s a ∧
      (Real.sqrt (8 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t) +
        3 * (H : ℝ) * iota1 / (t : ℝ) < |mbqMt M rule iota1 D h s a t| ∨
       Real.sqrt (32 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t) +
        3 * (H : ℝ) * iota1 / (t : ℝ) < |mbqMt2 M rule iota1 D h s a t|)) ≤
      P.prob (fun D => t ≤ (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).count h s a ∧
        Real.sqrt (8 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t) +
          3 * (H : ℝ) * iota1 / (t : ℝ) < |mbqMt M rule iota1 D h s a t|) +
      P.prob (fun D => t ≤ (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).count h s a ∧
        Real.sqrt (32 * (H : ℝ) * iota1 / (t : ℝ) * mbqWt M rule iota1 D h s a t) +
          3 * (H : ℝ) * iota1 / (t : ℝ) < |mbqMt2 M rule iota1 D h s a t|) := by
    refine (P.prob_mono fun D hD => ?_).trans (P.prob_or_le _ _)
    rcases hD with ⟨hc, h1 | h2⟩
    · exact Or.inl ⟨hc, h1⟩
    · exact Or.inr ⟨hc, h2⟩
  have hexp_pos := Real.exp_pos (-iota1)
  nlinarith

private def mbqJkOf {H K₀ : ℕ} (hH2 : 2 ≤ H) (j : Fin (K₀ * (H - 1))) : Fin K₀ × Fin (H - 1) :=
  (⟨j.1 / (H - 1), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.2 (Nat.mul_comm K₀ (H - 1)))⟩,
   ⟨j.1 % (H - 1), Nat.mod_lt j.1 (by omega)⟩)

private noncomputable def mbqLexFilt (S A H K₀ : ℕ) (hH2 : 2 ≤ H) :
    Dist.FiniteFiltration (Fin K₀ → Traj S A H) (K₀ * (H - 1)) where
  idx j :=
    ((Fin (j.1 / (H - 1)) → Traj S A H) × (Fin (j.1 % (H - 1) + 1) → Fin S × Fin A)) ⊕ (Fin K₀ → Traj S A H)
  fintype _ := inferInstance
  decEq _ := Classical.decEq _
  obs j D :=
    if hj : j.1 < K₀ * (H - 1) then
      Sum.inl
        (fun i : Fin (j.1 / (H - 1)) => D ⟨i.1, lt_trans i.2 (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hj (Nat.mul_comm K₀ (H - 1))))⟩,
         fun r : Fin (j.1 % (H - 1) + 1) =>
           D ⟨j.1 / (H - 1), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hj (Nat.mul_comm K₀ (H - 1)))⟩
             ⟨r.1, by have := r.2; have := Nat.mod_lt j.1 (by omega : 0 < H - 1); omega⟩)
    else Sum.inr D
  refine j D₁ D₂ heq := by
    have hHm1 : 0 < H - 1 := by omega
    have hj : j.castSucc.1 < K₀ * (H - 1) := j.2
    rw [dif_pos hj, dif_pos hj]
    by_cases hj1 : j.1 + 1 < K₀ * (H - 1)
    · have hs : j.succ.1 < K₀ * (H - 1) := hj1
      rw [dif_pos hs, dif_pos hs] at heq
      have hp := Sum.inl.inj heq
      have h1 := congrArg Prod.fst hp
      have h2 := congrArg Prod.snd hp
      by_cases hwrap : j.1 % (H - 1) + 1 = H - 1
      · have hdiv : (j.1 + 1) / (H - 1) = j.1 / (H - 1) + 1 := by
          have hdm := Nat.div_add_mod j.1 (H - 1)
          have hEq : j.1 + 1 = (H - 1) * (j.1 / (H - 1) + 1) := by linarith
          rw [hEq, Nat.mul_div_right _ hHm1]
        refine congrArg Sum.inl (Prod.ext (funext fun i => ?_) (funext fun r => ?_))
        · exact congrFun h1 ⟨i.1, by rw [Fin.val_succ, hdiv]; exact Nat.lt_succ_of_lt i.2⟩
        · have := congrFun h1 ⟨j.1 / (H - 1), by rw [Fin.val_succ, hdiv]; exact Nat.lt_succ_self _⟩
          have hr : r.1 < j.1 % (H - 1) + 1 := r.2
          exact congrFun this ⟨r.1, by have := Nat.mod_lt j.1 hHm1; omega⟩
      · have hltm : j.1 % (H - 1) + 1 < H - 1 := by have := Nat.mod_lt j.1 hHm1; omega
        have hdiv : (j.1 + 1) / (H - 1) = j.1 / (H - 1) := by
          have hdm := Nat.div_add_mod j.1 (H - 1)
          have hEq : j.1 + 1 = (H - 1) * (j.1 / (H - 1)) + (j.1 % (H - 1) + 1) := by linarith
          rw [hEq, Nat.mul_add_div hHm1, Nat.div_eq_of_lt hltm, add_zero]
        have hmod : (j.1 + 1) % (H - 1) = j.1 % (H - 1) + 1 := by
          have hdm := Nat.div_add_mod j.1 (H - 1)
          have hEq : j.1 + 1 = (H - 1) * (j.1 / (H - 1)) + (j.1 % (H - 1) + 1) := by linarith
          rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hltm]
        refine congrArg Sum.inl (Prod.ext (funext fun i => ?_) (funext fun r => ?_))
        · exact congrFun h1 ⟨i.1, by rw [Fin.val_succ, hdiv]; exact i.2⟩
        · have := congrFun h2 ⟨r.1, by rw [Fin.val_succ, hmod]; exact Nat.lt_succ_of_lt r.2⟩
          have hEq_ep : (⟨(j.1 + 1) / (H - 1), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hs (Nat.mul_comm K₀ (H - 1)))⟩ : Fin K₀) =
              ⟨j.1 / (H - 1), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hj (Nat.mul_comm K₀ (H - 1)))⟩ := Fin.ext hdiv
          simpa [hEq_ep] using this
    · have hs : ¬ j.succ.1 < K₀ * (H - 1) := hj1
      rw [dif_neg hs, dif_neg hs] at heq
      have hD : D₁ = D₂ := Sum.inr.inj heq
      subst hD; rfl

private lemma mbqLexFilt_condExp {S A H K₀ : ℕ} (M : MDP S A H) (hH2 : 2 ≤ H)
    (rule : CountRewardRule S A H) (iota1 : ℝ) (j : Fin (K₀ * (H - 1)))
    (f : (Fin (mbqJkOf hH2 j).1.1 → Traj S A H) × (Fin ((mbqJkOf hH2 j).2.1 + 1) → Fin S × Fin A) → Fin S → ℝ)
    (D : Fin K₀ → Traj S A H)
    (hD : 0 < (rolloutDist M (mbqExplorer M.hA rule iota1 K₀)).pmf D) :
    letI := (mbqLexFilt S A H K₀ hH2).decEq j.castSucc
    Dist.condExp (rolloutDist M (mbqExplorer M.hA rule iota1 K₀))
      ((mbqLexFilt S A H K₀ hH2).obs j.castSucc)
      (fun ω => f (fun i => ω ⟨i.1, lt_trans i.2 (mbqJkOf hH2 j).1.2⟩,
        fun r => ω (mbqJkOf hH2 j).1 ⟨r.1, by omega⟩) (ω (mbqJkOf hH2 j).1 ⟨(mbqJkOf hH2 j).2.1 + 1, by omega⟩).1) D =
    (M.trans (mbqJkOf hH2 j).2 (D (mbqJkOf hH2 j).1 ⟨(mbqJkOf hH2 j).2.1, by omega⟩).1
      (D (mbqJkOf hH2 j).1 ⟨(mbqJkOf hH2 j).2.1, by omega⟩).2).exp
      (f (fun i => D ⟨i.1, lt_trans i.2 (mbqJkOf hH2 j).1.2⟩, fun r => D (mbqJkOf hH2 j).1 ⟨r.1, by omega⟩)) := by
  letI := (mbqLexFilt S A H K₀ hH2).decEq j.castSucc
  let P := rolloutDist M (mbqExplorer M.hA rule iota1 K₀)
  let πep : (k : Fin K₀) → (Fin k.1 → Traj S A H) → DetPolicy S A H :=
    fun k pre => mbqPolicy M.hA (mbqRunPrefix M.hA rule iota1 k.1 pre)
  let k := (mbqJkOf hH2 j).1
  let h := (mbqJkOf hH2 j).2
  have hraw := rollout_condExp_step M πep k h f D hD
  have hfilt_eq : ∀ y, ((mbqLexFilt S A H K₀ hH2).obs j.castSucc y = (mbqLexFilt S A H K₀ hH2).obs j.castSucc D) ↔
      ((fun i : Fin k.1 => y ⟨i.1, lt_trans i.2 k.2⟩), (fun r : Fin (h.1 + 1) => y k ⟨r.1, by omega⟩)) =
      ((fun i : Fin k.1 => D ⟨i.1, lt_trans i.2 k.2⟩), (fun r : Fin (h.1 + 1) => D k ⟨r.1, by omega⟩)) := by
    intro y
    dsimp only [mbqLexFilt]
    have hj : j.castSucc.1 < K₀ * (H - 1) := j.2
    rw [dif_pos hj, dif_pos hj]
    exact ⟨fun he => Sum.inl.inj he, fun he => congrArg Sum.inl he⟩
  have hmass_eq : Dist.atomMass P ((mbqLexFilt S A H K₀ hH2).obs j.castSucc) ((mbqLexFilt S A H K₀ hH2).obs j.castSucc D) =
      Dist.atomMass P (fun ω => (fun i : Fin k.1 => ω ⟨i.1, lt_trans i.2 k.2⟩, fun r : Fin (h.1 + 1) => ω k ⟨r.1, by omega⟩))
        (fun i : Fin k.1 => D ⟨i.1, lt_trans i.2 k.2⟩, fun r : Fin (h.1 + 1) => D k ⟨r.1, by omega⟩) := by
    unfold Dist.atomMass
    exact Finset.sum_congr (by ext y; simp [hfilt_eq y]) (fun _ _ => rfl)
  have hnum_eq : ∑ y with (mbqLexFilt S A H K₀ hH2).obs j.castSucc y = (mbqLexFilt S A H K₀ hH2).obs j.castSucc D,
      P.pmf y * f (fun i => y ⟨i.1, lt_trans i.2 k.2⟩, fun r => y k ⟨r.1, by omega⟩) (y k ⟨h.1 + 1, by omega⟩).1 =
      ∑ y with ((fun i : Fin k.1 => y ⟨i.1, lt_trans i.2 k.2⟩), (fun r : Fin (h.1 + 1) => y k ⟨r.1, by omega⟩)) =
          ((fun i : Fin k.1 => D ⟨i.1, lt_trans i.2 k.2⟩), (fun r : Fin (h.1 + 1) => D k ⟨r.1, by omega⟩)),
        P.pmf y * f (fun i => y ⟨i.1, lt_trans i.2 k.2⟩, fun r => y k ⟨r.1, by omega⟩) (y k ⟨h.1 + 1, by omega⟩).1 :=
    Finset.sum_congr (by ext y; simp [hfilt_eq y]) (fun _ _ => rfl)
  dsimp only [Dist.condExp] at hraw ⊢
  rw [hmass_eq, hnum_eq]
  exact hraw

private lemma mbqLexFilt_meas {S A H K₀ : ℕ} (hH2 : 2 ≤ H) (j : Fin (K₀ * (H - 1)))
    {D₁ D₂ : Fin K₀ → Traj S A H}
    (heq : (mbqLexFilt S A H K₀ hH2).obs j.succ D₁ = (mbqLexFilt S A H K₀ hH2).obs j.succ D₂) :
    (fun i : Fin (mbqJkOf hH2 j).1.1 => D₁ ⟨i.1, lt_trans i.2 (mbqJkOf hH2 j).1.2⟩) =
      (fun i : Fin (mbqJkOf hH2 j).1.1 => D₂ ⟨i.1, lt_trans i.2 (mbqJkOf hH2 j).1.2⟩) ∧
    D₁ (mbqJkOf hH2 j).1 ⟨(mbqJkOf hH2 j).2.1, by omega⟩ = D₂ (mbqJkOf hH2 j).1 ⟨(mbqJkOf hH2 j).2.1, by omega⟩ ∧
    D₁ (mbqJkOf hH2 j).1 ⟨(mbqJkOf hH2 j).2.1 + 1, by omega⟩ = D₂ (mbqJkOf hH2 j).1 ⟨(mbqJkOf hH2 j).2.1 + 1, by omega⟩ := by
  have hHm1 : 0 < H - 1 := by omega
  have hpre := (mbqLexFilt S A H K₀ hH2).refine j D₁ D₂ heq
  have hj : j.castSucc.1 < K₀ * (H - 1) := j.2
  have hpair : ((fun i : Fin (mbqJkOf hH2 j).1.1 => D₁ ⟨i.1, lt_trans i.2 (mbqJkOf hH2 j).1.2⟩),
      (fun r : Fin ((mbqJkOf hH2 j).2.1 + 1) => D₁ (mbqJkOf hH2 j).1 ⟨r.1, by omega⟩)) =
      ((fun i : Fin (mbqJkOf hH2 j).1.1 => D₂ ⟨i.1, lt_trans i.2 (mbqJkOf hH2 j).1.2⟩),
      (fun r : Fin ((mbqJkOf hH2 j).2.1 + 1) => D₂ (mbqJkOf hH2 j).1 ⟨r.1, by omega⟩)) := by
    dsimp only [mbqLexFilt] at hpre
    rw [dif_pos hj, dif_pos hj] at hpre
    exact Sum.inl.inj hpre
  refine ⟨congrArg Prod.fst hpair, congrFun (congrArg Prod.snd hpair) ⟨(mbqJkOf hH2 j).2.1, by omega⟩, ?_⟩
  dsimp only [mbqLexFilt] at heq
  by_cases hj1 : j.1 + 1 < K₀ * (H - 1)
  · have hs : j.succ.1 < K₀ * (H - 1) := hj1
    rw [dif_pos hs, dif_pos hs] at heq
    have hp2 := Sum.inl.inj heq
    by_cases hwrap : j.1 % (H - 1) + 1 = H - 1
    · have hdiv : (j.1 + 1) / (H - 1) = j.1 / (H - 1) + 1 := by
        have hdm := Nat.div_add_mod j.1 (H - 1)
        have hEq : j.1 + 1 = (H - 1) * (j.1 / (H - 1) + 1) := by linarith
        rw [hEq, Nat.mul_div_right _ hHm1]
      have := congrFun (congrArg Prod.fst hp2) ⟨j.1 / (H - 1), by rw [Fin.val_succ, hdiv]; exact Nat.lt_succ_self _⟩
      exact congrFun this ⟨(mbqJkOf hH2 j).2.1 + 1, by omega⟩
    · have hltm : j.1 % (H - 1) + 1 < H - 1 := by have := Nat.mod_lt j.1 hHm1; omega
      have hdiv : (j.1 + 1) / (H - 1) = j.1 / (H - 1) := by
        have hdm := Nat.div_add_mod j.1 (H - 1)
        have hEq : j.1 + 1 = (H - 1) * (j.1 / (H - 1)) + (j.1 % (H - 1) + 1) := by linarith
        rw [hEq, Nat.mul_add_div hHm1, Nat.div_eq_of_lt hltm, add_zero]
      have hmod : (j.1 + 1) % (H - 1) = j.1 % (H - 1) + 1 := by
        have hdm := Nat.div_add_mod j.1 (H - 1)
        have hEq : j.1 + 1 = (H - 1) * (j.1 / (H - 1)) + (j.1 % (H - 1) + 1) := by linarith
        rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hltm]
      have := congrFun (congrArg Prod.snd hp2) ⟨(mbqJkOf hH2 j).2.1 + 1, by dsimp [mbqJkOf]; rw [hmod]; omega⟩
      have hEq_ep : (⟨(j.1 + 1) / (H - 1), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hs (Nat.mul_comm K₀ (H - 1)))⟩ : Fin K₀) =
          (mbqJkOf hH2 j).1 := Fin.ext hdiv
      simpa [hEq_ep] using this
  · have hs : ¬ j.succ.1 < K₀ * (H - 1) := hj1
    rw [dif_neg hs, dif_neg hs] at heq
    have hD : D₁ = D₂ := Sum.inr.inj heq
    subst hD; rfl

private lemma mbqLexFilt_sum_bij {H K₀ : ℕ} (hH2 : 2 ≤ H) (F : Fin K₀ → Fin (H - 1) → ℝ) :
    ∑ j : Fin (K₀ * (H - 1)), F (mbqJkOf hH2 j).1 (mbqJkOf hH2 j).2 =
    ∑ k : Fin K₀, ∑ h : Fin (H - 1), F k h := by
  have hHm1 : 0 < H - 1 := by omega
  rw [← Fintype.sum_prod_type (f := fun p : Fin K₀ × Fin (H - 1) => F p.1 p.2)]
  refine Finset.sum_bij (fun j _ => mbqJkOf hH2 j) (fun _ _ => Finset.mem_univ _)
    (fun j₁ _ j₂ _ heq => Fin.ext (by
      have h1 := congrArg (fun p => p.1.1) heq
      have h2 := congrArg (fun p => p.2.1) heq
      dsimp [mbqJkOf] at h1 h2
      have hd1 := Nat.div_add_mod j₁.1 (H - 1)
      have hd2 := Nat.div_add_mod j₂.1 (H - 1)
      rw [← hd1, ← hd2, h1, h2]))
    (fun ⟨k, h⟩ _ => ⟨⟨k.1 * (H - 1) + h.1, by
        have h1 : (k.1 + 1) * (H - 1) ≤ K₀ * (H - 1) := Nat.mul_le_mul_right (H - 1) (Nat.succ_le_of_lt k.2)
        have h2 : k.1 * (H - 1) + (H - 1) = (k.1 + 1) * (H - 1) := by ring
        omega⟩,
      Finset.mem_univ _, Prod.ext
        (Fin.ext (by dsimp [mbqJkOf]; rw [Nat.mul_comm k.1 (H - 1), Nat.mul_add_div hHm1, Nat.div_eq_of_lt h.2, add_zero]))
        (Fin.ext (by dsimp [mbqJkOf]; rw [Nat.mul_comm k.1 (H - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt h.2]))⟩)
    (fun _ _ => rfl)

private lemma lemma_3_1_part2 {S A H K₀ : ℕ} (M : MDP S A H) (hH2 : 2 ≤ H) (hK0 : 1 ≤ K₀)
    (rule : CountRewardRule S A H) {iota1 : ℝ} (hiota_ge1 : 1 ≤ iota1) :
    (rolloutDist M (mbqExplorer M.hA rule iota1 K₀)).prob (fun D =>
      Real.sqrt (4 * mbqVSum M rule iota1 D * iota1) + 3 * iota1 < |mbqMlin M rule iota1 D| ∨
      Real.sqrt (16 * mbqVSum M rule iota1 D * iota1) + 3 * iota1 < |mbqMquad M rule iota1 D|) ≤
      4 * log2 (16 * (K₀ : ℝ) * (H : ℝ)) * Real.exp (-iota1) := by
  classical
  have hH1 : (2 : ℝ) ≤ (H : ℝ) := Nat.ofNat_le_cast.mpr hH2
  have hK01 : (1 : ℝ) ≤ (K₀ : ℝ) := Nat.one_le_cast.mpr hK0
  have hiota_nn : 0 ≤ iota1 := by linarith
  let P := rolloutDist M (mbqExplorer M.hA rule iota1 K₀)
  let Nstep := K₀ * (H - 1)
  let FG := mbqLexFilt S A H K₀ hH2
  let jkOf := mbqJkOf (K₀ := K₀) hH2
  let Glin : Fin Nstep → (Fin K₀ → Traj S A H) → ℝ := fun j D =>
    let k := (jkOf j).1; let h := (jkOf j).2
    (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ (D k ⟨h.1 + 1, by omega⟩).1 -
    (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp
      ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩)
  let Gquad : Fin Nstep → (Fin K₀ → Traj S A H) → ℝ := fun j D =>
    let k := (jkOf j).1; let h := (jkOf j).2
    ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ (D k ⟨h.1 + 1, by omega⟩).1) ^ 2 -
    (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp (fun s' =>
      ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ s') ^ 2)
  have hGlin_meas : ∀ j, Dist.MeasurableOn (FG.obs j.succ) (Glin j) := fun j D₁ D₂ heq => by
    rcases mbqLexFilt_meas hH2 j heq with ⟨h1, h2, h3⟩
    have hst : mbqStateAt M.hA rule iota1 D₁ (jkOf j).1.1 (le_of_lt (jkOf j).1.2) =
        mbqStateAt M.hA rule iota1 D₂ (jkOf j).1.1 (le_of_lt (jkOf j).1.2) := by
      unfold mbqStateAt; rw [h1]
    dsimp only [Glin]; rw [hst, h2, h3]
  have hGquad_meas : ∀ j, Dist.MeasurableOn (FG.obs j.succ) (Gquad j) := fun j D₁ D₂ heq => by
    rcases mbqLexFilt_meas hH2 j heq with ⟨h1, h2, h3⟩
    have hst : mbqStateAt M.hA rule iota1 D₁ (jkOf j).1.1 (le_of_lt (jkOf j).1.2) =
        mbqStateAt M.hA rule iota1 D₂ (jkOf j).1.1 (le_of_lt (jkOf j).1.2) := by
      unfold mbqStateAt; rw [h1]
    dsimp only [Gquad]; rw [hst, h2, h3]
  have hGlin_mean : ∀ j D, 0 < P.pmf D → Dist.condExp P (FG.obs j.castSucc) (Glin j) D = 0 := by
    intro j D hD
    let k := (jkOf j).1; let h := (jkOf j).2
    let f : (Fin k.1 → Traj S A H) × (Fin (h.1 + 1) → Fin S × Fin A) → Fin S → ℝ := fun p s' =>
      (mbqRunPrefix M.hA rule iota1 k.1 p.1).V ⟨h.1 + 1, by omega⟩ s' -
      (M.trans h (p.2 ⟨h.1, by omega⟩).1 (p.2 ⟨h.1, by omega⟩).2).exp
        ((mbqRunPrefix M.hA rule iota1 k.1 p.1).V ⟨h.1 + 1, by omega⟩)
    have hEq : Glin j = fun ω => f (fun i => ω ⟨i.1, lt_trans i.2 k.2⟩, fun r => ω k ⟨r.1, by omega⟩)
        (ω k ⟨h.1 + 1, by omega⟩).1 := rfl
    rw [hEq, mbqLexFilt_condExp M hH2 rule iota1 j f D hD]
    dsimp only [f]
    rw [Dist.exp_sub, Dist.exp_const, sub_self]
  have hGquad_mean : ∀ j D, 0 < P.pmf D → Dist.condExp P (FG.obs j.castSucc) (Gquad j) D = 0 := by
    intro j D hD
    let k := (jkOf j).1; let h := (jkOf j).2
    let f : (Fin k.1 → Traj S A H) × (Fin (h.1 + 1) → Fin S × Fin A) → Fin S → ℝ := fun p s' =>
      ((mbqRunPrefix M.hA rule iota1 k.1 p.1).V ⟨h.1 + 1, by omega⟩ s') ^ 2 -
      (M.trans h (p.2 ⟨h.1, by omega⟩).1 (p.2 ⟨h.1, by omega⟩).2).exp (fun s'' =>
        ((mbqRunPrefix M.hA rule iota1 k.1 p.1).V ⟨h.1 + 1, by omega⟩ s'') ^ 2)
    have hEq : Gquad j = fun ω => f (fun i => ω ⟨i.1, lt_trans i.2 k.2⟩, fun r => ω k ⟨r.1, by omega⟩)
        (ω k ⟨h.1 + 1, by omega⟩).1 := rfl
    rw [hEq, mbqLexFilt_condExp M hH2 rule iota1 j f D hD]
    dsimp only [f]
    rw [Dist.exp_sub, Dist.exp_const, sub_self]
  have hGlin_var : ∀ j D, 0 < P.pmf D →
      Dist.condExp P (FG.obs j.castSucc) (fun ω => (Glin j ω) ^ 2) D =
      (M.trans (jkOf j).2 (D (jkOf j).1 ⟨(jkOf j).2.1, by omega⟩).1 (D (jkOf j).1 ⟨(jkOf j).2.1, by omega⟩).2).var
        ((mbqStateAt M.hA rule iota1 D (jkOf j).1.1 (le_of_lt (jkOf j).1.2)).V ⟨(jkOf j).2.1 + 1, by omega⟩) := by
    intro j D hD
    let k := (jkOf j).1; let h := (jkOf j).2
    let f : (Fin k.1 → Traj S A H) × (Fin (h.1 + 1) → Fin S × Fin A) → Fin S → ℝ := fun p s' =>
      ((mbqRunPrefix M.hA rule iota1 k.1 p.1).V ⟨h.1 + 1, by omega⟩ s' -
        (M.trans h (p.2 ⟨h.1, by omega⟩).1 (p.2 ⟨h.1, by omega⟩).2).exp
          ((mbqRunPrefix M.hA rule iota1 k.1 p.1).V ⟨h.1 + 1, by omega⟩)) ^ 2
    exact mbqLexFilt_condExp M hH2 rule iota1 j f D hD
  have hGquad_var : ∀ j D, 0 < P.pmf D →
      Dist.condExp P (FG.obs j.castSucc) (fun ω => (Gquad j ω) ^ 2) D ≤
      4 * (M.trans (jkOf j).2 (D (jkOf j).1 ⟨(jkOf j).2.1, by omega⟩).1 (D (jkOf j).1 ⟨(jkOf j).2.1, by omega⟩).2).var
        ((mbqStateAt M.hA rule iota1 D (jkOf j).1.1 (le_of_lt (jkOf j).1.2)).V ⟨(jkOf j).2.1 + 1, by omega⟩) := by
    intro j D hD
    let k := (jkOf j).1; let h := (jkOf j).2
    let f : (Fin k.1 → Traj S A H) × (Fin (h.1 + 1) → Fin S × Fin A) → Fin S → ℝ := fun p s' =>
      (((mbqRunPrefix M.hA rule iota1 k.1 p.1).V ⟨h.1 + 1, by omega⟩ s') ^ 2 -
        (M.trans h (p.2 ⟨h.1, by omega⟩).1 (p.2 ⟨h.1, by omega⟩).2).exp (fun s'' =>
          ((mbqRunPrefix M.hA rule iota1 k.1 p.1).V ⟨h.1 + 1, by omega⟩ s'') ^ 2)) ^ 2
    have hEq : (fun ω => (Gquad j ω) ^ 2) = fun ω => f (fun i => ω ⟨i.1, lt_trans i.2 k.2⟩, fun r => ω k ⟨r.1, by omega⟩)
        (ω k ⟨h.1 + 1, by omega⟩).1 := rfl
    rw [hEq, mbqLexFilt_condExp M hH2 rule iota1 j f D hD]
    have hV := (mbq_basic_invariants M.hA M.hH rule hiota_nn D k.1 (le_of_lt k.2)).1 ⟨h.1 + 1, by omega⟩
    exact (M.trans h _ _).var_sq_le_four_var (fun s' => (hV s').1) (fun s' => (hV s').2)
  have hGlin_bnd : ∀ j D, 0 < P.pmf D → |Glin j D| ≤ 1 := fun j D _ => by
    have hV := (mbq_basic_invariants M.hA M.hH rule hiota_nn D (jkOf j).1.1 (le_of_lt (jkOf j).1.2)).1 ⟨(jkOf j).2.1 + 1, by omega⟩
    have h0 := Dist.exp_nonneg (M.trans (jkOf j).2 (D (jkOf j).1 ⟨(jkOf j).2.1, by omega⟩).1 (D (jkOf j).1 ⟨(jkOf j).2.1, by omega⟩).2) fun s' => (hV s').1
    have h1 := Dist.exp_le_const (M.trans (jkOf j).2 (D (jkOf j).1 ⟨(jkOf j).2.1, by omega⟩).1 (D (jkOf j).1 ⟨(jkOf j).2.1, by omega⟩).2) fun s' => (hV s').2
    have hVs := hV (D (jkOf j).1 ⟨(jkOf j).2.1 + 1, by omega⟩).1
    dsimp only [Glin]; rw [abs_le]; exact ⟨by linarith [hVs.1], by linarith [hVs.2]⟩
  have hGquad_bnd : ∀ j D, 0 < P.pmf D → |Gquad j D| ≤ 1 := fun j D _ => by
    have hV := (mbq_basic_invariants M.hA M.hH rule hiota_nn D (jkOf j).1.1 (le_of_lt (jkOf j).1.2)).1 ⟨(jkOf j).2.1 + 1, by omega⟩
    have h0 := Dist.exp_nonneg (M.trans (jkOf j).2 (D (jkOf j).1 ⟨(jkOf j).2.1, by omega⟩).1 (D (jkOf j).1 ⟨(jkOf j).2.1, by omega⟩).2)
      (f := fun s' => ((mbqStateAt M.hA rule iota1 D (jkOf j).1.1 (le_of_lt (jkOf j).1.2)).V ⟨(jkOf j).2.1 + 1, by omega⟩ s') ^ 2) fun _ => sq_nonneg _
    have h1 := Dist.exp_le_const (M.trans (jkOf j).2 (D (jkOf j).1 ⟨(jkOf j).2.1, by omega⟩).1 (D (jkOf j).1 ⟨(jkOf j).2.1, by omega⟩).2)
      (f := fun s' => ((mbqStateAt M.hA rule iota1 D (jkOf j).1.1 (le_of_lt (jkOf j).1.2)).V ⟨(jkOf j).2.1 + 1, by omega⟩ s') ^ 2) (c := 1)
      fun s' => by dsimp only; nlinarith [(hV s').1, (hV s').2]
    have hVs := hV (D (jkOf j).1 ⟨(jkOf j).2.1 + 1, by omega⟩).1
    have hc0 : 0 ≤ ((mbqStateAt M.hA rule iota1 D (jkOf j).1.1 (le_of_lt (jkOf j).1.2)).V ⟨(jkOf j).2.1 + 1, by omega⟩ (D (jkOf j).1 ⟨(jkOf j).2.1 + 1, by omega⟩).1) ^ 2 := sq_nonneg _
    have hc1 : ((mbqStateAt M.hA rule iota1 D (jkOf j).1.1 (le_of_lt (jkOf j).1.2)).V ⟨(jkOf j).2.1 + 1, by omega⟩ (D (jkOf j).1 ⟨(jkOf j).2.1 + 1, by omega⟩).1) ^ 2 ≤ 1 := by nlinarith [hVs.1, hVs.2]
    dsimp only [Gquad]; rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hVSum_le : ∀ D, mbqVSum M rule iota1 D ≤ (K₀ : ℝ) * (H : ℝ) := fun D => by
    unfold mbqVSum
    have hle : ∀ k : Fin K₀, ∀ h : Fin (H - 1),
        (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).var
          ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩) ≤ 1 := fun k h => by
      have hV := (mbq_basic_invariants M.hA M.hH rule hiota_nn D k.1 (le_of_lt k.2)).1 ⟨h.1 + 1, by omega⟩
      rw [Dist.var_eq_sub_sq]
      have hs1 := Dist.exp_le_const (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2)
        (f := fun s' => ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ s') ^ 2) (c := 1)
        fun s' => by dsimp only; nlinarith [(hV s').1, (hV s').2]
      nlinarith [sq_nonneg ((M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp
        ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩))]
    calc ∑ k : Fin K₀, ∑ h : Fin (H - 1), _
        ≤ ∑ _k : Fin K₀, ∑ _h : Fin (H - 1), (1 : ℝ) := Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun h _ => hle k h
      _ = (K₀ : ℝ) * ((H - 1 : ℕ) : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ (K₀ : ℝ) * (H : ℝ) := by
          have : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (Nat.sub_le H 1)
          nlinarith
  have hUlin_eq : ∀ D, 0 < P.pmf D →
      ∑ j : Fin Nstep, Dist.condExp P (FG.obs j.castSucc) (fun ω => (Glin j ω) ^ 2) D = mbqVSum M rule iota1 D := by
    intro D hD
    simp_rw [hGlin_var _ D hD]
    unfold mbqVSum
    exact mbqLexFilt_sum_bij hH2 (fun k h => (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).var
      ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩))
  have hUquad_le : ∀ D, 0 < P.pmf D →
      ∑ j : Fin Nstep, Dist.condExp P (FG.obs j.castSucc) (fun ω => (Gquad j ω) ^ 2) D ≤ 4 * mbqVSum M rule iota1 D := by
    intro D hD
    calc ∑ j : Fin Nstep, Dist.condExp P (FG.obs j.castSucc) (fun ω => (Gquad j ω) ^ 2) D
        ≤ ∑ j : Fin Nstep, 4 * (M.trans (jkOf j).2 (D (jkOf j).1 ⟨(jkOf j).2.1, by omega⟩).1
            (D (jkOf j).1 ⟨(jkOf j).2.1, by omega⟩).2).var
            ((mbqStateAt M.hA rule iota1 D (jkOf j).1.1 (le_of_lt (jkOf j).1.2)).V ⟨(jkOf j).2.1 + 1, by omega⟩) :=
          Finset.sum_le_sum fun j _ => hGquad_var j D hD
      _ = 4 * mbqVSum M rule iota1 D := by
          rw [← Finset.mul_sum]; unfold mbqVSum; congr 1
          exact mbqLexFilt_sum_bij hH2 (fun k h => (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).var
            ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩))
  have hfr_lin := lemma_2_2_peeled_freedman P FG Glin hGlin_meas hGlin_mean
    (b := 1) (by norm_num) hGlin_bnd (Umax := 4 * (K₀ : ℝ) * (H : ℝ)) (vmin := 1)
    (by positivity) (by norm_num) hiota_ge1
    (fun D hD => by rw [hUlin_eq D hD]; linarith [hVSum_le D, show (0 : ℝ) < (K₀ : ℝ) * (H : ℝ) by positivity])
  have hfr_quad := lemma_2_2_peeled_freedman P FG Gquad hGquad_meas hGquad_mean
    (b := 1) (by norm_num) hGquad_bnd (Umax := 4 * (K₀ : ℝ) * (H : ℝ)) (vmin := 1)
    (by positivity) (by norm_num) hiota_ge1
    (fun D hD => by have := hUquad_le D hD; linarith [hVSum_le D])
  have hpeel_g : (peelCount (4 * (K₀ : ℝ) * (H : ℝ)) 1 : ℝ) ≤ log2 (16 * (K₀ : ℝ) * (H : ℝ)) := by
    have h1 := peelCount_le_log2_add_two (Umax := 4 * (K₀ : ℝ) * (H : ℝ)) (vmin := 1) (M := 4 * (K₀ : ℝ) * (H : ℝ))
      (by positivity) (by norm_num) (by nlinarith) (by rw [div_one])
    have hlog : log2 (16 * (K₀ : ℝ) * (H : ℝ)) = log2 (4 * (K₀ : ℝ) * (H : ℝ)) + 2 := by
      calc log2 (16 * (K₀ : ℝ) * (H : ℝ)) = log2 ((4 * (K₀ : ℝ) * (H : ℝ)) * (2 : ℝ) ^ 2) := by congr 1; ring
        _ = log2 (4 * (K₀ : ℝ) * (H : ℝ)) + log2 ((2 : ℝ) ^ 2) := log2_mul (by positivity) (by positivity)
        _ = log2 (4 * (K₀ : ℝ) * (H : ℝ)) + 2 := by rw [log2_two_pow]; norm_num
    linarith
  have hsq_le_iota : Real.sqrt iota1 ≤ iota1 :=
    (Real.sqrt_le_sqrt (by nlinarith : iota1 ≤ iota1 ^ 2)).trans_eq (Real.sqrt_sq hiota_nn)
  have hp_lin : P.prob (fun D => Real.sqrt (4 * mbqVSum M rule iota1 D * iota1) + 3 * iota1 <
      |mbqMlin M rule iota1 D|) ≤ 2 * log2 (16 * (K₀ : ℝ) * (H : ℝ)) * Real.exp (-iota1) := by
    refine (P.prob_mono_support ?_).trans (hfr_lin.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpeel_g (by norm_num)) (le_of_lt (Real.exp_pos _))))
    intro D hD hgt
    have hsum : ∑ j : Fin Nstep, Glin j D = mbqMlin M rule iota1 D := by
      unfold mbqMlin
      exact mbqLexFilt_sum_bij hH2 (fun k h =>
        (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ (D k ⟨h.1 + 1, by omega⟩).1 -
        (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp
          ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩))
    dsimp only
    rw [hsum, hUlin_eq D hD]
    have hV_nn : 0 ≤ mbqVSum M rule iota1 D :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Dist.var_nonneg _ _
    have hsq : Real.sqrt (4 * max (mbqVSum M rule iota1 D) 1 * iota1) ≤
        Real.sqrt (4 * mbqVSum M rule iota1 D * iota1) + 2 * Real.sqrt iota1 := by
      calc Real.sqrt (4 * max (mbqVSum M rule iota1 D) 1 * iota1)
          ≤ Real.sqrt (4 * (mbqVSum M rule iota1 D + 1) * iota1) := by
            have hmax : max (mbqVSum M rule iota1 D) 1 ≤ mbqVSum M rule iota1 D + 1 :=
              max_le (by linarith) (by linarith)
            exact Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.sqrt (4 * mbqVSum M rule iota1 D * iota1 + (2 * Real.sqrt iota1) ^ 2) := by
            congr 1; have : (2 * Real.sqrt iota1) ^ 2 = 4 * (Real.sqrt iota1) ^ 2 := by ring
            rw [this, Real.sq_sqrt hiota_nn]; ring
        _ ≤ Real.sqrt (4 * mbqVSum M rule iota1 D * iota1) + Real.sqrt ((2 * Real.sqrt iota1) ^ 2) :=
            sqrt_add_le (by positivity) (sq_nonneg _)
        _ = Real.sqrt (4 * mbqVSum M rule iota1 D * iota1) + 2 * Real.sqrt iota1 := by
            rw [Real.sqrt_sq (by positivity)]
    linarith
  have hp_quad : P.prob (fun D => Real.sqrt (16 * mbqVSum M rule iota1 D * iota1) + 3 * iota1 <
      |mbqMquad M rule iota1 D|) ≤ 2 * log2 (16 * (K₀ : ℝ) * (H : ℝ)) * Real.exp (-iota1) := by
    refine (P.prob_mono_support ?_).trans (hfr_quad.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpeel_g (by norm_num)) (le_of_lt (Real.exp_pos _))))
    intro D hD hgt
    have hsum : ∑ j : Fin Nstep, Gquad j D = mbqMquad M rule iota1 D := by
      unfold mbqMquad
      exact mbqLexFilt_sum_bij hH2 (fun k h =>
        ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ (D k ⟨h.1 + 1, by omega⟩).1) ^ 2 -
        (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp (fun s' =>
          ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ s') ^ 2))
    rw [hsum]
    set Uq := ∑ j : Fin Nstep, Dist.condExp P (FG.obs j.castSucc) (fun ω => (Gquad j ω) ^ 2) D
    have hV_nn : 0 ≤ mbqVSum M rule iota1 D :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Dist.var_nonneg _ _
    have hUq : Uq ≤ 4 * mbqVSum M rule iota1 D := hUquad_le D hD
    have hsq : Real.sqrt (4 * max Uq 1 * iota1) ≤
        Real.sqrt (16 * mbqVSum M rule iota1 D * iota1) + 2 * Real.sqrt iota1 := by
      calc Real.sqrt (4 * max Uq 1 * iota1)
          ≤ Real.sqrt (4 * (4 * mbqVSum M rule iota1 D + 1) * iota1) := by
            have hmax : max Uq 1 ≤ 4 * mbqVSum M rule iota1 D + 1 := max_le (by linarith) (by linarith)
            exact Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.sqrt (16 * mbqVSum M rule iota1 D * iota1 + (2 * Real.sqrt iota1) ^ 2) := by
            congr 1; have : (2 * Real.sqrt iota1) ^ 2 = 4 * (Real.sqrt iota1) ^ 2 := by ring
            rw [this, Real.sq_sqrt hiota_nn]; ring
        _ ≤ Real.sqrt (16 * mbqVSum M rule iota1 D * iota1) + Real.sqrt ((2 * Real.sqrt iota1) ^ 2) :=
            sqrt_add_le (by positivity) (sq_nonneg _)
        _ = Real.sqrt (16 * mbqVSum M rule iota1 D * iota1) + 2 * Real.sqrt iota1 := by
            rw [Real.sqrt_sq (by positivity)]
    linarith
  exact (P.prob_or_le _ _).trans (by linarith)

private lemma lemma_3_1_part3 {S A H K₀ : ℕ} (M : MDP S A H)
    (rule : CountRewardRule S A H) {iota1 : ℝ} (hiota_pos : 0 < iota1) :
    (rolloutDist M (mbqExplorer M.hA rule iota1 K₀)).prob (fun D =>
      2 * mbqPhi M.hA rule iota1 D ⟨0, M.hH⟩ + 2 * iota1 <
        ∑ k : Fin K₀, M.init.exp ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨0, M.hH⟩)) ≤
      Real.exp (-iota1) := by
  have hiota_nn : 0 ≤ iota1 := le_of_lt hiota_pos
  let P := rolloutDist M (mbqExplorer M.hA rule iota1 K₀)
  let Fep : Dist.FiniteFiltration (Fin K₀ → Traj S A H) K₀ :=
    { idx := fun k => Fin k.1 → Traj S A H
      obs := fun k D i => D ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ k.2)⟩
      refine := fun j D₁ D₂ heq => funext fun i => congrFun heq ⟨i.1, Nat.lt_succ_of_lt i.2⟩ }
  let Y : Fin K₀ → (Fin K₀ → Traj S A H) → ℝ := fun k D =>
    (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨0, M.hH⟩ (D k ⟨0, M.hH⟩).1
  have hY_meas : ∀ k : Fin K₀, Dist.MeasurableOn (Fep.obs k.succ) (Y k) := fun k D₁ D₂ heq => by
    have hpre : (fun i : Fin k.1 => D₁ ⟨i.1, lt_trans i.2 k.2⟩) =
        (fun i : Fin k.1 => D₂ ⟨i.1, lt_trans i.2 k.2⟩) :=
      funext fun i => congrFun heq ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    have hk : D₁ k = D₂ k := congrFun heq ⟨k.1, Nat.lt_succ_self k.1⟩
    have hst : mbqStateAt M.hA rule iota1 D₁ k.1 (le_of_lt k.2) =
        mbqStateAt M.hA rule iota1 D₂ k.1 (le_of_lt k.2) := by unfold mbqStateAt; rw [hpre]
    dsimp only [Y]; rw [hst, hk]
  have hY_cond : ∀ k D, 0 < P.pmf D →
      Dist.condExp P (Fep.obs k.castSucc) (Y k) D =
      M.init.exp ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨0, M.hH⟩) := by
    intro k D hD
    have h := rollout_condExp_ep M (mbqExplorer M.hA rule iota1 K₀) k
      (fun pre τ => (mbqRunPrefix M.hA rule iota1 k.1 pre).V ⟨0, M.hH⟩ (τ ⟨0, M.hH⟩).1) D hD
    have hEq : Dist.condExp P (Fep.obs k.castSucc) (Y k) D =
        ((mbqExplorer M.hA rule iota1 K₀).epKernel k (fun i => D ⟨i.1, lt_trans i.2 k.2⟩) |>.trajDist M).exp
          (fun τ => (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨0, M.hH⟩ (τ ⟨0, M.hH⟩).1) := h
    rw [hEq]
    simp only [mbqExplorer, EpisodeKernel.ofDet_trajDist]
    have hm := trajPrefix_marginal M (mbqPolicy M.hA (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2))).toHist
      1 H M.hH (le_refl H) (fun σ => (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨0, M.hH⟩ (σ ⟨0, by omega⟩).1)
    have hst := trajPrefixPMF_sum_step M (mbqPolicy M.hA (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2))).toHist
      0 M.hH (fun _ sa => (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨0, M.hH⟩ sa.1)
    simp only [↓reduceDIte, trajPrefixPMF, one_mul, Dist.exp_const] at hst
    have hsum1 : ∑ _pre : Fin 0 → Fin S × Fin A,
        M.init.exp ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨0, M.hH⟩) =
        M.init.exp ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨0, M.hH⟩) := by simp
    rw [hsum1] at hst
    exact hm.trans (by simpa [trajPrefixDist, Dist.exp] using hst)
  have hlow := lemma_2_3_lower P Fep Y hY_meas
    (fun k D _ => ((mbq_basic_invariants M.hA M.hH rule hiota_nn D k.1 (le_of_lt k.2)).1 ⟨0, M.hH⟩ (D k ⟨0, M.hH⟩).1).1)
    (fun k D _ => ((mbq_basic_invariants M.hA M.hH rule hiota_nn D k.1 (le_of_lt k.2)).1 ⟨0, M.hH⟩ (D k ⟨0, M.hH⟩).1).2)
    hiota_pos
  refine (P.prob_mono_support ?_).trans hlow
  intro D hD hgt
  have hν : ∑ k : Fin K₀, Dist.condExp P (Fep.obs k.castSucc) (Y k) D =
      ∑ k : Fin K₀, M.init.exp ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨0, M.hH⟩) :=
    Finset.sum_congr rfl fun k _ => hY_cond k D hD
  rw [hν]; exact le_of_lt hgt

private lemma lemma_3_1_part4 {S A H K₀ : ℕ} (M : MDP S A H) (hK0 : 1 ≤ K₀)
    (rule : CountRewardRule S A H) {iota1 : ℝ} (hiota_pos : 0 < iota1)
    (h : Fin (H - 1)) (s : Fin S) (a : Fin A) :
    (rolloutDist M (mbqExplorer M.hA rule iota1 K₀)).prob (fun D =>
      2 * (K₀ : ℝ) * mbqMixOcc M rule iota1 D h s a + 2 * iota1 <
        ((mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).count h s a : ℝ)) ≤
      Real.exp (-iota1) := by
  have hiota_nn : 0 ≤ iota1 := le_of_lt hiota_pos
  let P := rolloutDist M (mbqExplorer M.hA rule iota1 K₀)
  let Fep : Dist.FiniteFiltration (Fin K₀ → Traj S A H) K₀ :=
    { idx := fun k => Fin k.1 → Traj S A H
      obs := fun k D i => D ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ k.2)⟩
      refine := fun j D₁ D₂ heq => funext fun i => congrFun heq ⟨i.1, Nat.lt_succ_of_lt i.2⟩ }
  let Y : Fin K₀ → (Fin K₀ → Traj S A H) → ℝ := fun k D =>
    if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then 1 else 0
  have hY_meas : ∀ k : Fin K₀, Dist.MeasurableOn (Fep.obs k.succ) (Y k) := fun k D₁ D₂ heq => by
    have hk : D₁ k = D₂ k := congrFun heq ⟨k.1, Nat.lt_succ_self k.1⟩
    dsimp only [Y]; rw [hk]
  have hY_cond : ∀ k D, 0 < P.pmf D →
      Dist.condExp P (Fep.obs k.castSucc) (Y k) D =
      occupancy M (mbqMixPolicies M.hA rule iota1 D k).toHist ⟨h.1, by omega⟩ s a := by
    intro k D hD
    have h1 := rollout_condExp_ep M (mbqExplorer M.hA rule iota1 K₀) k
      (fun _ τ => if (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a then (1 : ℝ) else 0) D hD
    have hEq : Dist.condExp P (Fep.obs k.castSucc) (Y k) D =
        ((mbqExplorer M.hA rule iota1 K₀).epKernel k (fun i => D ⟨i.1, lt_trans i.2 k.2⟩) |>.trajDist M).exp
          (fun τ => if (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a then (1 : ℝ) else 0) := h1
    rw [hEq]
    simp only [mbqExplorer, EpisodeKernel.ofDet_trajDist, mbqMixPolicies, mbqStateAt]
    unfold occupancy
    classical
    rw [Dist.prob_eq_exp_indicator]
    congr 1; funext τ
    by_cases hc : (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a <;> simp [hc]
  have hup := lemma_2_3_upper P Fep Y hY_meas
    (fun k D _ => by dsimp [Y]; split_ifs <;> norm_num)
    (fun k D _ => by dsimp [Y]; split_ifs <;> norm_num)
    hiota_pos
  refine (P.prob_mono_support ?_).trans hup
  intro D hD hgt
  have hν : ∑ k : Fin K₀, Dist.condExp P (Fep.obs k.castSucc) (Y k) D =
      (K₀ : ℝ) * mbqMixOcc M rule iota1 D h s a := by
    simp_rw [hY_cond _ D hD]
    unfold mbqMixOcc
    have hK0_ne : (K₀ : ℝ) ≠ 0 := by positivity
    field_simp [hK0_ne]
  have hYsum : ∑ k : Fin K₀, Y k D = ((mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).count h s a : ℝ) := by
    have hcnt := (mbq_basic_invariants M.hA M.hH rule hiota_nn D K₀ (le_refl K₀)).2.2.2.1 h s a
    rw [hcnt]
    simp only [Y, Finset.sum_boole]
  rw [hν, hYsum]
  linarith

lemma lemma_3_1_phase1_concentration {S A H K₀ : ℕ} (M : MDP S A H) (hH2 : 2 ≤ H) (hK0 : 1 ≤ K₀)
    (rule : CountRewardRule S A H) {δ₁ : ℝ} (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1) :
    let iota1 : ℝ := Real.log (10 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (K₀ : ℝ) *
      log2 (16 * (K₀ : ℝ) * (H : ℝ)) / δ₁)
    (rolloutDist M (mbqExplorer M.hA rule iota1 K₀)).prob (mbqGoodEvent M rule iota1) ≥ 1 - δ₁ := by
  intro iota1
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := Nat.one_le_cast.mpr M.hS
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := Nat.one_le_cast.mpr M.hA
  have hH1 : (2 : ℝ) ≤ (H : ℝ) := Nat.ofNat_le_cast.mpr hH2
  have hK01 : (1 : ℝ) ≤ (K₀ : ℝ) := Nat.one_le_cast.mpr hK0
  have hlog16_ge : (5 : ℝ) ≤ log2 (16 * (K₀ : ℝ) * (H : ℝ)) := by
    have h32 : (2 : ℝ) ^ 5 ≤ 16 * (K₀ : ℝ) * (H : ℝ) := by norm_num; nlinarith
    have h := log2_mono (by positivity) h32
    rwa [log2_two_pow] at h
  have hSA : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith
  have hSAH : (2 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) := by nlinarith
  have hSAHK : (2 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) * (K₀ : ℝ) := by nlinarith
  have hiota_ge1 : 1 ≤ iota1 := by
    have harg : Real.exp 1 ≤ 10 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (K₀ : ℝ) *
        log2 (16 * (K₀ : ℝ) * (H : ℝ)) / δ₁ := by
      have hnum : (100 : ℝ) ≤ 10 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (K₀ : ℝ) *
          log2 (16 * (K₀ : ℝ) * (H : ℝ)) := by nlinarith
      have hdiv : (100 : ℝ) ≤ 10 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (K₀ : ℝ) *
          log2 (16 * (K₀ : ℝ) * (H : ℝ)) / δ₁ := by
        rw [le_div_iff₀ hδ₁0]; nlinarith
      linarith [exp_one_lt_2719]
    have hlog := Real.log_le_log (Real.exp_pos 1) harg
    rwa [Real.log_exp] at hlog
  have hiota_pos : 0 < iota1 := by linarith
  let P := rolloutDist M (mbqExplorer M.hA rule iota1 K₀)
  let Bad1 : (Fin K₀ → Traj S A H) → Prop := fun D =>
    ∃ p ∈ (Finset.univ : Finset (Fin (H - 1) × Fin S × Fin A × Fin K₀)),
      p.2.2.2.1 + 1 ≤ (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).count p.1 p.2.1 p.2.2.1 ∧
      (Real.sqrt (8 * (H : ℝ) * iota1 / ((p.2.2.2.1 + 1 : ℕ) : ℝ) * mbqWt M rule iota1 D p.1 p.2.1 p.2.2.1 (p.2.2.2.1 + 1)) +
        3 * (H : ℝ) * iota1 / ((p.2.2.2.1 + 1 : ℕ) : ℝ) < |mbqMt M rule iota1 D p.1 p.2.1 p.2.2.1 (p.2.2.2.1 + 1)| ∨
       Real.sqrt (32 * (H : ℝ) * iota1 / ((p.2.2.2.1 + 1 : ℕ) : ℝ) * mbqWt M rule iota1 D p.1 p.2.1 p.2.2.1 (p.2.2.2.1 + 1)) +
        3 * (H : ℝ) * iota1 / ((p.2.2.2.1 + 1 : ℕ) : ℝ) < |mbqMt2 M rule iota1 D p.1 p.2.1 p.2.2.1 (p.2.2.2.1 + 1)|)
  let Bad2 : (Fin K₀ → Traj S A H) → Prop := fun D =>
    Real.sqrt (4 * mbqVSum M rule iota1 D * iota1) + 3 * iota1 < |mbqMlin M rule iota1 D| ∨
    Real.sqrt (16 * mbqVSum M rule iota1 D * iota1) + 3 * iota1 < |mbqMquad M rule iota1 D|
  let Bad3 : (Fin K₀ → Traj S A H) → Prop := fun D =>
    2 * mbqPhi M.hA rule iota1 D ⟨0, M.hH⟩ + 2 * iota1 <
      ∑ k : Fin K₀, M.init.exp ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨0, M.hH⟩)
  let Bad4 : (Fin K₀ → Traj S A H) → Prop := fun D =>
    ∃ p ∈ (Finset.univ : Finset (Fin (H - 1) × Fin S × Fin A)),
      2 * (K₀ : ℝ) * mbqMixOcc M rule iota1 D p.1 p.2.1 p.2.2 + 2 * iota1 <
        ((mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).count p.1 p.2.1 p.2.2 : ℝ)
  have hB1 : P.prob Bad1 ≤ 4 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (K₀ : ℝ) *
      log2 (16 * (K₀ : ℝ) * (H : ℝ)) * Real.exp (-iota1) := by
    calc P.prob Bad1
        ≤ ∑ p : Fin (H - 1) × Fin S × Fin A × Fin K₀,
            4 * log2 (16 * (K₀ : ℝ) * (H : ℝ)) * Real.exp (-iota1) :=
          (P.prob_exists_le Finset.univ _).trans
            (Finset.sum_le_sum fun p _ => lemma_3_1_part1 M hH2 hK0 rule hiota_ge1 p.1 p.2.1 p.2.2.1 p.2.2.2)
      _ = ((H - 1 : ℕ) : ℝ) * (S : ℝ) * (A : ℝ) * (K₀ : ℝ) *
            (4 * log2 (16 * (K₀ : ℝ) * (H : ℝ)) * Real.exp (-iota1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]; ring
      _ ≤ 4 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (K₀ : ℝ) *
            log2 (16 * (K₀ : ℝ) * (H : ℝ)) * Real.exp (-iota1) := by
          have hHm : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (Nat.sub_le H 1)
          have hfac : 0 ≤ (S : ℝ) * (A : ℝ) * (K₀ : ℝ) * (4 * log2 (16 * (K₀ : ℝ) * (H : ℝ)) * Real.exp (-iota1)) := by
            have : 0 < log2 (16 * (K₀ : ℝ) * (H : ℝ)) := by linarith
            positivity
          nlinarith
  have hB2 : P.prob Bad2 ≤ 4 * log2 (16 * (K₀ : ℝ) * (H : ℝ)) * Real.exp (-iota1) :=
    lemma_3_1_part2 M hH2 hK0 rule hiota_ge1
  have hB3 : P.prob Bad3 ≤ Real.exp (-iota1) := lemma_3_1_part3 M rule hiota_pos
  have hB4 : P.prob Bad4 ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) * Real.exp (-iota1) := by
    calc P.prob Bad4
        ≤ ∑ p : Fin (H - 1) × Fin S × Fin A, Real.exp (-iota1) :=
          (P.prob_exists_le Finset.univ _).trans
            (Finset.sum_le_sum fun p _ => lemma_3_1_part4 M hK0 rule hiota_pos p.1 p.2.1 p.2.2)
      _ = ((H - 1 : ℕ) : ℝ) * (S : ℝ) * (A : ℝ) * Real.exp (-iota1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]; ring
      _ ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) * Real.exp (-iota1) := by
          have hHm : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (Nat.sub_le H 1)
          have hfac : 0 ≤ (S : ℝ) * (A : ℝ) * Real.exp (-iota1) := by positivity
          nlinarith
  have hnot_imp : ∀ D, ¬ mbqGoodEvent M rule iota1 D → Bad1 D ∨ Bad2 D ∨ Bad3 D ∨ Bad4 D := by
    intro D hnot
    by_contra hall
    push_neg at hall
    rcases hall with ⟨hn1, hn2, hn3, hn4⟩
    apply hnot
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h s a t htc
      have hnotp : ¬ (t.1 + 1 ≤ (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).count h s a ∧
        (Real.sqrt (8 * (H : ℝ) * iota1 / ((t.1 + 1 : ℕ) : ℝ) * mbqWt M rule iota1 D h s a (t.1 + 1)) +
          3 * (H : ℝ) * iota1 / ((t.1 + 1 : ℕ) : ℝ) < |mbqMt M rule iota1 D h s a (t.1 + 1)| ∨
         Real.sqrt (32 * (H : ℝ) * iota1 / ((t.1 + 1 : ℕ) : ℝ) * mbqWt M rule iota1 D h s a (t.1 + 1)) +
          3 * (H : ℝ) * iota1 / ((t.1 + 1 : ℕ) : ℝ) < |mbqMt2 M rule iota1 D h s a (t.1 + 1)|)) := by
        intro hp; exact hn1 ⟨(h, s, a, t), Finset.mem_univ _, hp⟩
      push_neg at hnotp
      exact hnotp htc
    · dsimp only [Bad2] at hn2; push_neg at hn2; exact hn2
    · dsimp only [Bad3] at hn3; push_neg at hn3; exact hn3
    · intro h s a
      have hnotp : ¬ (2 * (K₀ : ℝ) * mbqMixOcc M rule iota1 D h s a + 2 * iota1 <
          ((mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).count h s a : ℝ)) := by
        intro hp; exact hn4 ⟨(h, s, a), Finset.mem_univ _, hp⟩
      exact le_of_not_gt hnotp
  have hfail : P.prob (fun D => ¬ mbqGoodEvent M rule iota1 D) ≤ δ₁ := by
    have hsum : P.prob (fun D => ¬ mbqGoodEvent M rule iota1 D) ≤
        P.prob Bad1 + P.prob Bad2 + P.prob Bad3 + P.prob Bad4 := by
      calc P.prob (fun D => ¬ mbqGoodEvent M rule iota1 D)
          ≤ P.prob (fun D => Bad1 D ∨ Bad2 D ∨ Bad3 D ∨ Bad4 D) := P.prob_mono hnot_imp
        _ ≤ P.prob Bad1 + P.prob (fun D => Bad2 D ∨ Bad3 D ∨ Bad4 D) := P.prob_or_le _ _
        _ ≤ P.prob Bad1 + (P.prob Bad2 + P.prob (fun D => Bad3 D ∨ Bad4 D)) := by
            linarith [P.prob_or_le Bad2 (fun D => Bad3 D ∨ Bad4 D)]
        _ ≤ P.prob Bad1 + P.prob Bad2 + P.prob Bad3 + P.prob Bad4 := by linarith [P.prob_or_le Bad3 Bad4]
    have hcoeff : (4 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (K₀ : ℝ) * log2 (16 * (K₀ : ℝ) * (H : ℝ)) +
        4 * log2 (16 * (K₀ : ℝ) * (H : ℝ)) + 1 + (S : ℝ) * (A : ℝ) * (H : ℝ)) ≤
        10 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (K₀ : ℝ) * log2 (16 * (K₀ : ℝ) * (H : ℝ)) := by
      have hSAH_le : (S : ℝ) * (A : ℝ) * (H : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) * (K₀ : ℝ) * log2 (16 * (K₀ : ℝ) * (H : ℝ)) := by
        have hKlog : (1 : ℝ) ≤ (K₀ : ℝ) * log2 (16 * (K₀ : ℝ) * (H : ℝ)) := by nlinarith
        nlinarith [show (0 : ℝ) < (S : ℝ) * (A : ℝ) * (H : ℝ) by positivity]
      nlinarith
    have hexp_eq : 10 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (K₀ : ℝ) * log2 (16 * (K₀ : ℝ) * (H : ℝ)) *
        Real.exp (-iota1) = δ₁ := by
      have harg_pos : 0 < 10 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (K₀ : ℝ) * log2 (16 * (K₀ : ℝ) * (H : ℝ)) / δ₁ := by
        have : 0 < log2 (16 * (K₀ : ℝ) * (H : ℝ)) := by linarith
        positivity
      dsimp only [iota1]
      rw [Real.exp_neg, Real.exp_log harg_pos, inv_div]
      have hnum_ne : 10 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (K₀ : ℝ) * log2 (16 * (K₀ : ℝ) * (H : ℝ)) ≠ 0 := by
        have : 0 < log2 (16 * (K₀ : ℝ) * (H : ℝ)) := by linarith
        positivity
      exact mul_div_cancel₀ δ₁ hnum_ne
    have htotal : P.prob Bad1 + P.prob Bad2 + P.prob Bad3 + P.prob Bad4 ≤ δ₁ := by
      have hle1 : P.prob Bad1 + P.prob Bad2 + P.prob Bad3 + P.prob Bad4 ≤
          (4 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (K₀ : ℝ) * log2 (16 * (K₀ : ℝ) * (H : ℝ)) +
            4 * log2 (16 * (K₀ : ℝ) * (H : ℝ)) + 1 + (S : ℝ) * (A : ℝ) * (H : ℝ)) * Real.exp (-iota1) := by
        linarith [hB1, hB2, hB3, hB4]
      have hle2 := mul_le_mul_of_nonneg_right hcoeff (le_of_lt (Real.exp_pos (-iota1)))
      linarith
    linarith
  have hcompl := P.prob_compl (mbqGoodEvent M rule iota1)
  linarith

-- Section 15: Lemma 3.2 (Empirical Variance Coupling, Optimism, Pointwise Bellman Dominance)

private lemma var_coupling_algebra {Mt Mt2 What Wt Dt H iota1 t : ℝ}
    (hH : 0 < H) (hiota : 0 < iota1) (ht : 0 < t)
    (hWt : 0 ≤ Wt) (hDt : 0 ≤ Dt) (hWhat : 0 ≤ What)
    (hid : |What - (Wt + Dt)| ≤ |Mt2| + 2 * |Mt|)
    (hM1 : |Mt| ≤ Real.sqrt (8 * H * iota1 / t * Wt) + 3 * H * iota1 / t)
    (hM2 : |Mt2| ≤ Real.sqrt (32 * H * iota1 / t * Wt) + 3 * H * iota1 / t) :
    let beta := 4 * Real.sqrt (H * iota1 / t * What) + 39 * H * iota1 / t
    |Mt| ≤ beta ∧ beta ≤ 4 * Real.sqrt (H * iota1 / t * (3 / 2 * Wt + Dt)) + 75 * H * iota1 / t := by
  intro beta
  set c := H * iota1 / t
  have hc : 0 < c := by dsimp [c]; positivity
  have h12 : Real.sqrt (32 * c * Wt) + 2 * Real.sqrt (8 * c * Wt) ≤ 12 * Real.sqrt (c * Wt) := by
    have hs1 : Real.sqrt (32 * c * Wt) = Real.sqrt 32 * Real.sqrt (c * Wt) := by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
    have hs2 : Real.sqrt (8 * c * Wt) = Real.sqrt 8 * Real.sqrt (c * Wt) := by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
    have h32 : Real.sqrt 32 ≤ 6 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]; exact Real.sqrt_le_sqrt (by norm_num)
    have h8 : Real.sqrt 8 ≤ 3 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [hs1, hs2]
    nlinarith [Real.sqrt_nonneg (c * Wt)]
  have hM1' : |Mt| ≤ Real.sqrt (8 * c * Wt) + 3 * c := by
    have ha : 8 * c * Wt = 8 * H * iota1 / t * Wt := by dsimp [c]; ring
    have hb : 3 * c = 3 * H * iota1 / t := by dsimp [c]; ring
    rw [ha, hb]; exact hM1
  have hM2' : |Mt2| ≤ Real.sqrt (32 * c * Wt) + 3 * c := by
    have ha : 32 * c * Wt = 32 * H * iota1 / t * Wt := by dsimp [c]; ring
    have hb : 3 * c = 3 * H * iota1 / t := by dsimp [c]; ring
    rw [ha, hb]; exact hM2
  have hdiff_raw : |What - (Wt + Dt)| ≤ 12 * Real.sqrt (c * Wt) + 9 * c := by
    linarith
  have hamgm : 12 * Real.sqrt (c * Wt) ≤ Wt / 2 + 72 * c := by
    have hsq := sq_nonneg (Real.sqrt (Wt / 2) - Real.sqrt (72 * c))
    have hm : Real.sqrt (Wt / 2) * Real.sqrt (72 * c) = 6 * Real.sqrt (c * Wt) := by
      rw [← Real.sqrt_mul (by positivity)]
      have : Wt / 2 * (72 * c) = 36 * (c * Wt) := by ring
      rw [this, Real.sqrt_mul (by norm_num)]
      have h36 : Real.sqrt 36 = 6 := by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h36]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ Wt / 2), Real.sq_sqrt (by positivity : 0 ≤ 72 * c)]
  have hdiff : |What - (Wt + Dt)| ≤ Wt / 2 + 81 * c := by linarith
  have hWt_le : Wt ≤ 2 * What + 162 * c := by linarith [(abs_le.mp hdiff).1]
  have hWhat_le : What ≤ 3 / 2 * Wt + Dt + 81 * c := by linarith [(abs_le.mp hdiff).2]
  constructor
  · have hsq : Real.sqrt (8 * c * Wt) ≤ 4 * Real.sqrt (c * What) + 36 * c := by
      calc Real.sqrt (8 * c * Wt)
          ≤ Real.sqrt (8 * c * (2 * What + 162 * c)) := Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.sqrt ((4 * Real.sqrt (c * What)) ^ 2 + (36 * c) ^ 2) := by
            congr 1
            have : (4 * Real.sqrt (c * What)) ^ 2 = 16 * (Real.sqrt (c * What)) ^ 2 := by ring
            rw [this, Real.sq_sqrt (by positivity)]; ring
        _ ≤ Real.sqrt ((4 * Real.sqrt (c * What)) ^ 2) + Real.sqrt ((36 * c) ^ 2) :=
            sqrt_add_le (sq_nonneg _) (sq_nonneg _)
        _ = 4 * Real.sqrt (c * What) + 36 * c := by
            rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    have hbeta : beta = 4 * Real.sqrt (c * What) + 39 * c := by dsimp [beta, c]; ring
    rw [hbeta]; linarith
  · have hsq : Real.sqrt (c * What) ≤ Real.sqrt (c * (3 / 2 * Wt + Dt)) + 9 * c := by
      calc Real.sqrt (c * What)
          ≤ Real.sqrt (c * (3 / 2 * Wt + Dt + 81 * c)) := Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.sqrt (c * (3 / 2 * Wt + Dt) + (9 * c) ^ 2) := by congr 1; ring
        _ ≤ Real.sqrt (c * (3 / 2 * Wt + Dt)) + Real.sqrt ((9 * c) ^ 2) :=
            sqrt_add_le (by positivity) (sq_nonneg _)
        _ = Real.sqrt (c * (3 / 2 * Wt + Dt)) + 9 * c := by rw [Real.sqrt_sq (by positivity)]
    have hbeta : beta = 4 * Real.sqrt (c * What) + 39 * c := by dsimp [beta, c]; ring
    have hrhs : 4 * Real.sqrt (H * iota1 / t * (3 / 2 * Wt + Dt)) + 75 * H * iota1 / t =
        4 * Real.sqrt (c * (3 / 2 * Wt + Dt)) + 75 * c := by dsimp [c]; ring
    rw [hbeta, hrhs]
    linarith

lemma lemma_3_2_part1 {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H)
    {iota1 : ℝ} (hiota : 1 ≤ iota1) {D : Fin K₀ → Traj S A H}
    (hgood : mbqGoodEvent M rule iota1 D) (h : Fin (H - 1)) (s : Fin S) (a : Fin A)
    (t0 : Fin K₀) (htc : t0.1 + 1 ≤ (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).count h s a) :
    let stEnd := mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)
    let t := t0.1 + 1
    let ybar := ∑ i ∈ Finset.Icc 1 t, qWeight H t i * stEnd.histY h s a i
    let What := ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (stEnd.histY h s a i) ^ 2 - ybar ^ 2
    |mbqMt M rule iota1 D h s a t| ≤ mbqBeta H iota1 t What ∧
    mbqBeta H iota1 t What ≤
      4 * Real.sqrt ((H : ℝ) * iota1 / (t : ℝ) * (3 / 2 * mbqWt M rule iota1 D h s a t + mbqDt M rule iota1 D h s a t)) +
        75 * (H : ℝ) * iota1 / (t : ℝ) := by
  intro stEnd t ybar What
  have ht1 : 1 ≤ t := Nat.succ_pos _
  have hiota_nn : 0 ≤ iota1 := by linarith
  let μi (i : ℕ) : ℝ := (M.trans h s a).exp ((mbqStateAt M.hA rule iota1 D
    (min (stEnd.histEp h s a i) K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩)
  let μbar := ∑ i ∈ Finset.Icc 1 t, qWeight H t i * μi i
  have hsum1 := lemma_2_1_sum_eq_one M.hH ht1
  have hDt_id : mbqDt M rule iota1 D h s a t =
      ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (μi i) ^ 2 - μbar ^ 2 := by
    unfold mbqDt
    have h1 : ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (μi i - μbar) ^ 2 =
        ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (μi i) ^ 2 -
        2 * μbar * (∑ i ∈ Finset.Icc 1 t, qWeight H t i * μi i) +
        μbar ^ 2 * (∑ i ∈ Finset.Icc 1 t, qWeight H t i) := by
      rw [show 2 * μbar * (∑ i ∈ Finset.Icc 1 t, qWeight H t i * μi i) =
            ∑ i ∈ Finset.Icc 1 t, 2 * μbar * (qWeight H t i * μi i) from Finset.mul_sum _ _ _,
          show μbar ^ 2 * (∑ i ∈ Finset.Icc 1 t, qWeight H t i) =
            ∑ i ∈ Finset.Icc 1 t, μbar ^ 2 * qWeight H t i from Finset.mul_sum _ _ _,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hsum1]; dsimp [μbar]; ring
  have hWt_id : mbqWt M rule iota1 D h s a t =
      ∑ i ∈ Finset.Icc 1 t, qWeight H t i *
        ((M.trans h s a).exp (fun s' =>
          ((mbqStateAt M.hA rule iota1 D (min (stEnd.histEp h s a i) K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩ s') ^ 2) -
          (μi i) ^ 2) := by
    unfold mbqWt
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Dist.var_eq_sub_sq]
  have hMt_id : mbqMt M rule iota1 D h s a t = ybar - μbar := by
    unfold mbqMt
    simp_rw [mul_sub, Finset.sum_sub_distrib]; rfl
  have hexact : What - (mbqWt M rule iota1 D h s a t + mbqDt M rule iota1 D h s a t) =
      mbqMt2 M rule iota1 D h s a t - (ybar + μbar) * mbqMt M rule iota1 D h s a t := by
    rw [hWt_id, hDt_id, hMt_id]
    dsimp only [What, mbqMt2]
    have hsum_comb : ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (stEnd.histY h s a i) ^ 2 -
        ∑ i ∈ Finset.Icc 1 t, qWeight H t i *
          (M.trans h s a).exp (fun s' =>
            ((mbqStateAt M.hA rule iota1 D (min (stEnd.histEp h s a i) K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩ s') ^ 2) =
        ∑ i ∈ Finset.Icc 1 t, qWeight H t i *
          ((stEnd.histY h s a i) ^ 2 -
            (M.trans h s a).exp (fun s' =>
              ((mbqStateAt M.hA rule iota1 D (min (stEnd.histEp h s a i) K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩ s') ^ 2)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    have hsum_w : ∑ i ∈ Finset.Icc 1 t, qWeight H t i *
        ((M.trans h s a).exp (fun s' =>
          ((mbqStateAt M.hA rule iota1 D (min (stEnd.histEp h s a i) K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩ s') ^ 2) -
          (μi i) ^ 2) =
        ∑ i ∈ Finset.Icc 1 t, qWeight H t i *
          (M.trans h s a).exp (fun s' =>
            ((mbqStateAt M.hA rule iota1 D (min (stEnd.histEp h s a i) K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩ s') ^ 2) -
        ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (μi i) ^ 2 := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_w]; linarith
  have hybar_rng : 0 ≤ ybar ∧ ybar ≤ 1 := by
    constructor
    · refine Finset.sum_nonneg fun i hi => ?_
      have hmi := Finset.mem_Icc.mp hi
      rcases (mbq_basic_invariants M.hA M.hH rule hiota_nn D K₀ (le_refl K₀)).2.2.2.2.1
          h s a i hmi.1 (le_trans hmi.2 htc) with ⟨he, _, _, _, _, hy⟩
      rw [hy]
      exact mul_nonneg (le_of_lt (lemma_2_1_pos M.hH hmi.1 hmi.2))
        ((mbq_basic_invariants M.hA M.hH rule hiota_nn D _ (le_of_lt he)).1 ⟨h.1 + 1, by omega⟩ _).1
    · rw [← hsum1]
      refine Finset.sum_le_sum fun i hi => ?_
      have hmi := Finset.mem_Icc.mp hi
      rcases (mbq_basic_invariants M.hA M.hH rule hiota_nn D K₀ (le_refl K₀)).2.2.2.2.1
          h s a i hmi.1 (le_trans hmi.2 htc) with ⟨he, _, _, _, _, hy⟩
      rw [hy]
      have hV1 := ((mbq_basic_invariants M.hA M.hH rule hiota_nn D _ (le_of_lt he)).1
        ⟨h.1 + 1, by omega⟩ (D ⟨stEnd.histEp h s a i, he⟩ ⟨h.1 + 1, by omega⟩).1).2
      have hw := lemma_2_1_pos M.hH hmi.1 hmi.2
      nlinarith
  have hμbar_rng : 0 ≤ μbar ∧ μbar ≤ 1 := by
    constructor
    · refine Finset.sum_nonneg fun i hi => ?_
      have hmi := Finset.mem_Icc.mp hi
      have hV := (mbq_basic_invariants M.hA M.hH rule hiota_nn D (min (stEnd.histEp h s a i) K₀) (min_le_right _ _)).1 ⟨h.1 + 1, by omega⟩
      exact mul_nonneg (le_of_lt (lemma_2_1_pos M.hH hmi.1 hmi.2)) (Dist.exp_nonneg _ fun s' => (hV s').1)
    · rw [← hsum1]
      refine Finset.sum_le_sum fun i hi => ?_
      have hmi := Finset.mem_Icc.mp hi
      have hV := (mbq_basic_invariants M.hA M.hH rule hiota_nn D (min (stEnd.histEp h s a i) K₀) (min_le_right _ _)).1 ⟨h.1 + 1, by omega⟩
      have h1 := Dist.exp_le_const (M.trans h s a) fun s' => (hV s').2
      have hw := lemma_2_1_pos M.hH hmi.1 hmi.2
      exact (mul_le_mul_of_nonneg_left h1 (le_of_lt hw)).trans (by rw [mul_one])
  have habs_diff : |What - (mbqWt M rule iota1 D h s a t + mbqDt M rule iota1 D h s a t)| ≤
      |mbqMt2 M rule iota1 D h s a t| + 2 * |mbqMt M rule iota1 D h s a t| := by
    rw [hexact]
    calc |mbqMt2 M rule iota1 D h s a t - (ybar + μbar) * mbqMt M rule iota1 D h s a t|
        ≤ |mbqMt2 M rule iota1 D h s a t| + |(ybar + μbar) * mbqMt M rule iota1 D h s a t| := abs_sub _ _
      _ = |mbqMt2 M rule iota1 D h s a t| + (ybar + μbar) * |mbqMt M rule iota1 D h s a t| := by
          rw [abs_mul, show |ybar + μbar| = ybar + μbar from abs_of_nonneg (add_nonneg hybar_rng.1 hμbar_rng.1)]
      _ ≤ |mbqMt2 M rule iota1 D h s a t| + 2 * |mbqMt M rule iota1 D h s a t| := by
          nlinarith [abs_nonneg (mbqMt M rule iota1 D h s a t)]
  have hWt_nn : 0 ≤ mbqWt M rule iota1 D h s a t := by
    unfold mbqWt; refine Finset.sum_nonneg fun i hi =>
      mul_nonneg (le_of_lt (lemma_2_1_pos M.hH (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)) (Dist.var_nonneg _ _)
  have hDt_nn : 0 ≤ mbqDt M rule iota1 D h s a t := by
    unfold mbqDt; refine Finset.sum_nonneg fun i hi =>
      mul_nonneg (le_of_lt (lemma_2_1_pos M.hH (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)) (sq_nonneg _)
  have hWhat_nn : 0 ≤ What := weighted_var_nonneg M.hH ht1 (stEnd.histY h s a)
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr M.hH
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hg := hgood.1 h s a t0 htc
  have hvc := var_coupling_algebra hH_pos (by linarith) ht_pos
    hWt_nn hDt_nn hWhat_nn habs_diff hg.1 hg.2
  simpa only [mbqBeta] using hvc

lemma lemma_3_2_optimism {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H)
    {iota1 : ℝ} (hiota : 1 ≤ iota1) {D : Fin K₀ → Traj S A H}
    (hgood : mbqGoodEvent M rule iota1 D) :
    ∀ (k : ℕ) (hk : k ≤ K₀) (h : Fin H) (s : Fin S),
      let st := mbqStateAt M.hA rule iota1 D k hk
      clippedOptV M (fun h' s' a' => rule.val h' s' a' (st.count h' s' a')) h s ≤ st.V h s := by
  have hiota_nn : 0 ≤ iota1 := by linarith
  intro k
  induction k with
  | zero =>
    intro hk h s
    have hst : mbqStateAt M.hA rule iota1 D 0 hk = mbqInit S A H := rfl
    rw [hst]
    dsimp only [mbqInit]
    by_cases hh : h.1 < H - 1
    · rw [if_pos hh]
      exact (clippedOptV_bounds M _ (fun _ _ _ => rule.nonneg _ _ _ _) h s).2
    · rw [if_neg hh]
      have hEq : h = ⟨H - 1, by have := M.hH; omega⟩ := Fin.ext (by dsimp; have := M.hH; omega)
      rw [hEq, clippedOptV_last]
  | succ m ih =>
    intro hk h s
    let st := mbqStateAt M.hA rule iota1 D (m + 1) hk
    let rcur := fun h' s' a' => rule.val h' s' a' (st.count h' s' a')
    by_cases hh : h.1 < H - 1
    · have hprev_V : clippedOptV M rcur h s ≤ (mbqStateAt M.hA rule iota1 D m (Nat.le_of_succ_le hk)).V h s := by
        have hmono_r : ∀ h' s' a', rcur h' s' a' ≤
            rule.val h' s' a' ((mbqStateAt M.hA rule iota1 D m (Nat.le_of_succ_le hk)).count h' s' a') :=
          fun h' s' a' => rule.antitone h' s' a'
            (mbq_count_monotone M.hA rule iota1 D (Nat.le_succ m) hk h' s' a')
        exact (clippedOptV_mono M hmono_r h s).trans (ih (Nat.le_of_succ_le hk) h s)
      have hQ_ge : ∀ a : Fin A,
          min 1 (rcur ⟨h.1, hh⟩ s a + (M.trans ⟨h.1, hh⟩ s a).exp (clippedOptV M rcur ⟨h.1 + 1, by omega⟩)) ≤
          st.Q ⟨h.1, hh⟩ s a := by
        intro a
        have hinv := mbq_basic_invariants M.hA M.hH rule hiota_nn D (m + 1) hk
        by_cases ht0 : st.count ⟨h.1, hh⟩ s a = 0
        · rw [(hinv.2.2.2.2.2 ⟨h.1, hh⟩ s a).1 ht0]; exact min_le_left _ _
        · have ht1 : 1 ≤ st.count ⟨h.1, hh⟩ s a := Nat.pos_of_ne_zero ht0
          set t := st.count ⟨h.1, hh⟩ s a
          have htc : t ≤ (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).count ⟨h.1, hh⟩ s a :=
            mbq_count_monotone M.hA rule iota1 D hk (le_refl K₀) ⟨h.1, hh⟩ s a
          have ht_le_K0 : t ≤ K₀ := by
            have hcnt := (mbq_basic_invariants M.hA M.hH rule hiota_nn D K₀ (le_refl K₀)).2.2.2.1 ⟨h.1, hh⟩ s a
            have hcard : (Finset.univ.filter (fun j : Fin K₀ => (D j ⟨h.1, by omega⟩).1 = s ∧ (D j ⟨h.1, by omega⟩).2 = a)).card ≤ K₀ := by
              calc _ ≤ (Finset.univ : Finset (Fin K₀)).card := Finset.card_filter_le _ _
                _ = K₀ := by simp
            rw [hcnt] at htc; exact le_trans htc hcard
          let t0_fin : Fin K₀ := ⟨t - 1, by omega⟩
          have ht_eq : t0_fin.1 + 1 = t := by dsimp [t0_fin]; omega
          have hp1 := (lemma_3_2_part1 M rule hiota hgood ⟨h.1, hh⟩ s a t0_fin (by rw [ht_eq]; exact htc)).1
          rw [ht_eq] at hp1
          have hstab_R : ∀ i ∈ Finset.Icc 1 t,
              st.histR ⟨h.1, hh⟩ s a i = (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histR ⟨h.1, hh⟩ s a i :=
            fun i hi => (mbq_hist_stable M.hA rule iota1 D hk (le_refl K₀) ⟨h.1, hh⟩ s a (Finset.mem_Icc.mp hi).2).2.1.symm
          have hstab_Y : ∀ i ∈ Finset.Icc 1 t,
              st.histY ⟨h.1, hh⟩ s a i = (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histY ⟨h.1, hh⟩ s a i :=
            fun i hi => (mbq_hist_stable M.hA rule iota1 D hk (le_refl K₀) ⟨h.1, hh⟩ s a (Finset.mem_Icc.mp hi).2).2.2.symm
          have hstab_Ep : ∀ i ∈ Finset.Icc 1 t,
              st.histEp ⟨h.1, hh⟩ s a i = (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histEp ⟨h.1, hh⟩ s a i :=
            fun i hi => (mbq_hist_stable M.hA rule iota1 D hk (le_refl K₀) ⟨h.1, hh⟩ s a (Finset.mem_Icc.mp hi).2).1.symm
          have hQ_eq := (hinv.2.2.2.2.2 ⟨h.1, hh⟩ s a).2 ht1
          rw [hQ_eq]
          apply min_le_min_left 1
          have hWhat_eq : (∑ i ∈ Finset.Icc 1 t, qWeight H t i * (st.histY ⟨h.1, hh⟩ s a i) ^ 2 -
              (∑ i ∈ Finset.Icc 1 t, qWeight H t i * st.histY ⟨h.1, hh⟩ s a i) ^ 2) =
              (∑ i ∈ Finset.Icc 1 t, qWeight H t i * ((mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histY ⟨h.1, hh⟩ s a i) ^ 2 -
              (∑ i ∈ Finset.Icc 1 t, qWeight H t i * (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histY ⟨h.1, hh⟩ s a i) ^ 2) := by
            congr 1
            · exact Finset.sum_congr rfl fun i hi => by rw [hstab_Y i hi]
            · congr 1; exact Finset.sum_congr rfl fun i hi => by rw [hstab_Y i hi]
          rw [hWhat_eq]
          have hMt_lo := (abs_le.mp hp1).1
          have hsum_ge : ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (st.histR ⟨h.1, hh⟩ s a i +
              (M.trans ⟨h.1, hh⟩ s a).exp ((mbqStateAt M.hA rule iota1 D
                (min ((mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histEp ⟨h.1, hh⟩ s a i) K₀)
                (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩)) ≤
              (∑ i ∈ Finset.Icc 1 t, qWeight H t i * (st.histR ⟨h.1, hh⟩ s a i + st.histY ⟨h.1, hh⟩ s a i)) +
                mbqBeta H iota1 t (∑ i ∈ Finset.Icc 1 t, qWeight H t i * ((mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histY ⟨h.1, hh⟩ s a i) ^ 2 -
                  (∑ i ∈ Finset.Icc 1 t, qWeight H t i * (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histY ⟨h.1, hh⟩ s a i) ^ 2) := by
            have hdiff : (∑ i ∈ Finset.Icc 1 t, qWeight H t i * (st.histR ⟨h.1, hh⟩ s a i + st.histY ⟨h.1, hh⟩ s a i)) -
                ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (st.histR ⟨h.1, hh⟩ s a i +
                  (M.trans ⟨h.1, hh⟩ s a).exp ((mbqStateAt M.hA rule iota1 D
                    (min ((mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histEp ⟨h.1, hh⟩ s a i) K₀)
                    (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩)) =
                mbqMt M rule iota1 D ⟨h.1, hh⟩ s a t := by
              unfold mbqMt
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i hi => by rw [hstab_Y i hi]; ring
            linarith
          have hterm_ge : ∀ i ∈ Finset.Icc 1 t,
              rcur ⟨h.1, hh⟩ s a + (M.trans ⟨h.1, hh⟩ s a).exp (clippedOptV M rcur ⟨h.1 + 1, by omega⟩) ≤
              st.histR ⟨h.1, hh⟩ s a i +
                (M.trans ⟨h.1, hh⟩ s a).exp ((mbqStateAt M.hA rule iota1 D
                  (min ((mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histEp ⟨h.1, hh⟩ s a i) K₀)
                  (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩) := by
            intro i hi
            have hmi := Finset.mem_Icc.mp hi
            rcases hinv.2.2.2.2.1 ⟨h.1, hh⟩ s a i hmi.1 hmi.2 with ⟨he, _, _, _, hr_eq, _⟩
            have hr_ge : rcur ⟨h.1, hh⟩ s a ≤ st.histR ⟨h.1, hh⟩ s a i := by
              rw [hr_eq]; exact rule.antitone ⟨h.1, hh⟩ s a (by omega)
            have hep_lt : st.histEp ⟨h.1, hh⟩ s a i < m + 1 := he
            have hm1 : min ((mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histEp ⟨h.1, hh⟩ s a i) K₀ =
                st.histEp ⟨h.1, hh⟩ s a i := by
              rw [← hstab_Ep i hi]; exact min_eq_left (le_of_lt (lt_of_lt_of_le he hk))
            rw [mbqStateAt_congr M.hA rule iota1 D hm1 (min_le_right _ _) (le_of_lt (lt_of_lt_of_le he hk))]
            have hV_ge : ∀ s', clippedOptV M rcur ⟨h.1 + 1, by omega⟩ s' ≤
                (mbqStateAt M.hA rule iota1 D (st.histEp ⟨h.1, hh⟩ s a i) (le_of_lt (lt_of_lt_of_le he hk))).V
                  ⟨h.1 + 1, by omega⟩ s' := by
              intro s'
              have h1 : clippedOptV M rcur ⟨h.1 + 1, by omega⟩ s' ≤
                  clippedOptV M (fun h' s'' a'' => rule.val h' s'' a''
                    ((mbqStateAt M.hA rule iota1 D m (Nat.le_of_succ_le hk)).count h' s'' a''))
                    ⟨h.1 + 1, by omega⟩ s' :=
                clippedOptV_mono M (fun h' s'' a'' => rule.antitone h' s'' a''
                  (mbq_count_monotone M.hA rule iota1 D (Nat.le_succ m) hk h' s'' a'')) _ s'
              have h2 := ih (Nat.le_of_succ_le hk) ⟨h.1 + 1, by omega⟩ s'
              have h3 := mbq_V_antitone M.hA M.hH rule hiota_nn D (Nat.le_of_lt_succ hep_lt)
                (Nat.le_of_succ_le hk) ⟨h.1 + 1, by omega⟩ s'
              linarith
            have he_ge := (M.trans ⟨h.1, hh⟩ s a).exp_mono hV_ge
            linarith
          have hwt_ge : rcur ⟨h.1, hh⟩ s a + (M.trans ⟨h.1, hh⟩ s a).exp (clippedOptV M rcur ⟨h.1 + 1, by omega⟩) ≤
              ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (st.histR ⟨h.1, hh⟩ s a i +
                (M.trans ⟨h.1, hh⟩ s a).exp ((mbqStateAt M.hA rule iota1 D
                  (min ((mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histEp ⟨h.1, hh⟩ s a i) K₀)
                  (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩)) := by
            calc rcur ⟨h.1, hh⟩ s a + (M.trans ⟨h.1, hh⟩ s a).exp (clippedOptV M rcur ⟨h.1 + 1, by omega⟩)
                = (∑ i ∈ Finset.Icc 1 t, qWeight H t i) *
                    (rcur ⟨h.1, hh⟩ s a + (M.trans ⟨h.1, hh⟩ s a).exp (clippedOptV M rcur ⟨h.1 + 1, by omega⟩)) := by
                  rw [lemma_2_1_sum_eq_one M.hH ht1, one_mul]
              _ = ∑ i ∈ Finset.Icc 1 t, qWeight H t i *
                    (rcur ⟨h.1, hh⟩ s a + (M.trans ⟨h.1, hh⟩ s a).exp (clippedOptV M rcur ⟨h.1 + 1, by omega⟩)) :=
                  Finset.sum_mul _ _ _
              _ ≤ _ := Finset.sum_le_sum fun i hi =>
                  mul_le_mul_of_nonneg_left (hterm_ge i hi)
                    (le_of_lt (lemma_2_1_pos M.hH (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2))
          linarith
      have hmax_ge : clippedOptV M rcur h s ≤ maxFin M.hA (st.Q ⟨h.1, hh⟩ s) := by
        have hstep := clippedOptV_step M rcur ⟨h.1, hh⟩ s
        change clippedOptV M rcur ⟨h.1, h.2⟩ s ≤ _
        rw [hstep]
        exact maxFin_mono M.hA hQ_ge
      change clippedOptV M rcur h s ≤ (mbqStep M.hA rule iota1 m _ _).V h s
      dsimp only [mbqStep]
      rw [dif_pos hh]
      exact le_min hprev_V hmax_ge
    · have hEq : h = ⟨H - 1, by have := M.hH; omega⟩ := Fin.ext (by dsimp; have := M.hH; omega)
      have hV0 : clippedOptV M rcur h s = 0 := by
        rw [congrFun (congrArg (clippedOptV M rcur) hEq) s, clippedOptV_last]
      change clippedOptV M rcur h s ≤ _
      rw [hV0]
      exact ((mbq_basic_invariants M.hA M.hH rule hiota_nn D (m + 1) hk).1 _ s).1

lemma lemma_3_2_bellman_dominance {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H)
    {iota1 : ℝ} (hiota : 1 ≤ iota1) {D : Fin K₀ → Traj S A H}
    (hgood : mbqGoodEvent M rule iota1 D) (k : Fin K₀) (h : Fin (H - 1)) :
    let st := mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)
    (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp (st.V ⟨h.1 + 1, by omega⟩) ≤
      st.V ⟨h.1, by omega⟩ (D k ⟨h.1, by omega⟩).1 := by
  intro st
  have hiota_nn : 0 ≤ iota1 := by linarith
  let s := (D k ⟨h.1, by omega⟩).1
  let a := (D k ⟨h.1, by omega⟩).2
  rcases mbq_V_exists_Q M.hA rule iota1 D k.1 (le_of_lt k.2) h s with ⟨j, hjk, hV_eq⟩
  let stj := mbqStateAt M.hA rule iota1 D j (le_trans hjk (le_of_lt k.2))
  have hQ_le_V : stj.Q h s a ≤ st.V ⟨h.1, by omega⟩ s := by
    rw [hV_eq]; exact le_maxFin M.hA (stj.Q h s) a
  have hP_le_1 : (M.trans h s a).exp (st.V ⟨h.1 + 1, by omega⟩) ≤ 1 :=
    Dist.exp_le_const _ fun s' => ((mbq_basic_invariants M.hA M.hH rule hiota_nn D k.1 (le_of_lt k.2)).1 _ s').2
  have hinv := mbq_basic_invariants M.hA M.hH rule hiota_nn D j (le_trans hjk (le_of_lt k.2))
  by_cases ht0 : stj.count h s a = 0
  · rw [(hinv.2.2.2.2.2 h s a).1 ht0] at hQ_le_V; linarith
  · have ht1 : 1 ≤ stj.count h s a := Nat.pos_of_ne_zero ht0
    set t := stj.count h s a
    have htc : t ≤ (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).count h s a :=
      mbq_count_monotone M.hA rule iota1 D (le_trans hjk (le_of_lt k.2)) (le_refl K₀) h s a
    have ht_le_K0 : t ≤ K₀ := by
      have hcnt := (mbq_basic_invariants M.hA M.hH rule hiota_nn D K₀ (le_refl K₀)).2.2.2.1 h s a
      have hcard : (Finset.univ.filter (fun r : Fin K₀ => (D r ⟨h.1, by omega⟩).1 = s ∧ (D r ⟨h.1, by omega⟩).2 = a)).card ≤ K₀ := by
        calc _ ≤ (Finset.univ : Finset (Fin K₀)).card := Finset.card_filter_le _ _
          _ = K₀ := by simp
      rw [hcnt] at htc; exact le_trans htc hcard
    let t0_fin : Fin K₀ := ⟨t - 1, by omega⟩
    have ht_eq : t0_fin.1 + 1 = t := by dsimp [t0_fin]; omega
    have hp1 := (lemma_3_2_part1 M rule hiota hgood h s a t0_fin (by rw [ht_eq]; exact htc)).1
    rw [ht_eq] at hp1
    have hstab_Y : ∀ i ∈ Finset.Icc 1 t,
        stj.histY h s a i = (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histY h s a i :=
      fun i hi => (mbq_hist_stable M.hA rule iota1 D (le_trans hjk (le_of_lt k.2)) (le_refl K₀) h s a (Finset.mem_Icc.mp hi).2).2.2.symm
    have hstab_Ep : ∀ i ∈ Finset.Icc 1 t,
        stj.histEp h s a i = (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histEp h s a i :=
      fun i hi => (mbq_hist_stable M.hA rule iota1 D (le_trans hjk (le_of_lt k.2)) (le_refl K₀) h s a (Finset.mem_Icc.mp hi).2).1.symm
    have hQ_eq := (hinv.2.2.2.2.2 h s a).2 ht1
    rw [hQ_eq] at hQ_le_V
    have hWhat_eq : (∑ i ∈ Finset.Icc 1 t, qWeight H t i * (stj.histY h s a i) ^ 2 -
        (∑ i ∈ Finset.Icc 1 t, qWeight H t i * stj.histY h s a i) ^ 2) =
        (∑ i ∈ Finset.Icc 1 t, qWeight H t i * ((mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histY h s a i) ^ 2 -
        (∑ i ∈ Finset.Icc 1 t, qWeight H t i * (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histY h s a i) ^ 2) := by
      congr 1
      · exact Finset.sum_congr rfl fun i hi => by rw [hstab_Y i hi]
      · congr 1; exact Finset.sum_congr rfl fun i hi => by rw [hstab_Y i hi]
    rw [hWhat_eq] at hQ_le_V
    have hMt_lo := (abs_le.mp hp1).1
    have hR_nn : ∀ i ∈ Finset.Icc 1 t, 0 ≤ stj.histR h s a i := fun i hi => by
      rcases hinv.2.2.2.2.1 h s a i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 with ⟨_, _, _, _, hr, _⟩
      rw [hr]; exact rule.nonneg h s a (i - 1)
    have hP_le_sum : (M.trans h s a).exp (st.V ⟨h.1 + 1, by omega⟩) ≤
        (∑ i ∈ Finset.Icc 1 t, qWeight H t i * (stj.histR h s a i + stj.histY h s a i)) +
        mbqBeta H iota1 t (∑ i ∈ Finset.Icc 1 t, qWeight H t i * ((mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histY h s a i) ^ 2 -
          (∑ i ∈ Finset.Icc 1 t, qWeight H t i * (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histY h s a i) ^ 2) := by
      have hterm : ∀ i ∈ Finset.Icc 1 t,
          (M.trans h s a).exp (st.V ⟨h.1 + 1, by omega⟩) ≤
          (M.trans h s a).exp ((mbqStateAt M.hA rule iota1 D
            (min ((mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histEp h s a i) K₀)
            (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩) := by
        intro i hi
        rcases hinv.2.2.2.2.1 h s a i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 with ⟨he, _, _, _, _, _⟩
        have hklt : k.1 < K₀ := k.2
        have hlek : stj.histEp h s a i ≤ k.1 := le_trans (le_of_lt he) hjk
        have hleK : stj.histEp h s a i ≤ K₀ := le_trans hlek (le_of_lt hklt)
        have hm1 : min ((mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histEp h s a i) K₀ = stj.histEp h s a i := by
          rw [← hstab_Ep i hi]; exact min_eq_left hleK
        rw [mbqStateAt_congr M.hA rule iota1 D hm1 (min_le_right _ _) hleK]
        exact Dist.exp_mono _ fun s' =>
          mbq_V_antitone M.hA M.hH rule hiota_nn D hlek (le_of_lt hklt) ⟨h.1 + 1, by omega⟩ s'
      have hwt_le : (M.trans h s a).exp (st.V ⟨h.1 + 1, by omega⟩) ≤
          ∑ i ∈ Finset.Icc 1 t, qWeight H t i *
            (M.trans h s a).exp ((mbqStateAt M.hA rule iota1 D
              (min ((mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histEp h s a i) K₀)
              (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩) := by
        calc (M.trans h s a).exp (st.V ⟨h.1 + 1, by omega⟩)
            = (∑ i ∈ Finset.Icc 1 t, qWeight H t i) * (M.trans h s a).exp (st.V ⟨h.1 + 1, by omega⟩) := by
              rw [lemma_2_1_sum_eq_one M.hH ht1, one_mul]
          _ = ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (M.trans h s a).exp (st.V ⟨h.1 + 1, by omega⟩) :=
              Finset.sum_mul _ _ _
          _ ≤ _ := Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_left (hterm i hi)
                (le_of_lt (lemma_2_1_pos M.hH (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2))
      have hdiff : (∑ i ∈ Finset.Icc 1 t, qWeight H t i * (stj.histR h s a i + stj.histY h s a i)) -
          ∑ i ∈ Finset.Icc 1 t, qWeight H t i *
            (M.trans h s a).exp ((mbqStateAt M.hA rule iota1 D
              (min ((mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).histEp h s a i) K₀)
              (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩) =
          mbqMt M rule iota1 D h s a t + ∑ i ∈ Finset.Icc 1 t, qWeight H t i * stj.histR h s a i := by
        unfold mbqMt
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => by rw [hstab_Y i hi]; ring
      have hRsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 t, qWeight H t i * stj.histR h s a i :=
        Finset.sum_nonneg fun i hi =>
          mul_nonneg (le_of_lt (lemma_2_1_pos M.hH (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)) (hR_nn i hi)
      linarith
    have hmin_ge : (M.trans h s a).exp (st.V ⟨h.1 + 1, by omega⟩) ≤ min 1 _ := le_min hP_le_1 hP_le_sum
    linarith

-- Section 16: Lemma 3.3 (Drift Variance Bound) and Theorem 3.4 (Unified Phase 1 Bound)

def mbqX {S A H K₀ : ℕ} (hA : 0 < A) (hH2 : 2 ≤ H) (rule : CountRewardRule S A H) (iota1 : ℝ)
    (D : Fin K₀ → Traj S A H) : ℝ :=
  maxFin (show 0 < H - 1 by omega) (fun h : Fin (H - 1) => mbqPhi hA rule iota1 D ⟨h.1, by omega⟩)

def mbqRtot {S A H K₀ : ℕ} (hA : 0 < A) (rule : CountRewardRule S A H) (iota1 : ℝ)
    (D : Fin K₀ → Traj S A H) : ℝ :=
  ∑ k : Fin K₀, ∑ h : Fin (H - 1),
    rule.val h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2
      ((mbqStateAt hA rule iota1 D k.1 (le_of_lt k.2)).count h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2)

lemma lemma_3_3_drift_and_variance {S A H K₀ : ℕ} (M : MDP S A H) (hH2 : 2 ≤ H)
    (rule : CountRewardRule S A H) {iota1 : ℝ} (hiota : 1 ≤ iota1) {D : Fin K₀ → Traj S A H}
    (hgood : mbqGoodEvent M rule iota1 D) :
    let stEnd := mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)
    (∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
      ∑ t ∈ Finset.Icc 1 (stEnd.count h s a - 1), mbqDt M rule iota1 D h s a t ≤
      mbqX M.hA hH2 rule iota1 D) ∧
    (∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
      ∑ t ∈ Finset.Icc 1 (stEnd.count h s a - 1), mbqWt M rule iota1 D h s a t ≤
      2 * mbqVSum M rule iota1 D) := by
  intro stEnd
  have hiota_nn : 0 ≤ iota1 := by linarith
  have hinvEnd := (mbq_basic_invariants M.hA M.hH rule hiota_nn D K₀ (le_refl K₀)).2.2.2.2.1
  -- Helper: double sum swap over 1 ≤ i ≤ t ≤ m
  have hswap : ∀ (m : ℕ) (g : ℕ → ℕ → ℝ),
      ∑ t ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 t, g t i =
      ∑ i ∈ Finset.Icc 1 m, ∑ t ∈ Finset.Icc i m, g t i := by
    intro m g
    have hL : ∑ t ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 t, g t i =
        ∑ t ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 m, if i ≤ t then g t i else 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [← Finset.sum_filter]
      congr 1; ext i; simp only [Finset.mem_Icc, Finset.mem_filter]; have := Finset.mem_Icc.mp ht; omega
    have hR : ∑ i ∈ Finset.Icc 1 m, ∑ t ∈ Finset.Icc i m, g t i =
        ∑ i ∈ Finset.Icc 1 m, ∑ t ∈ Finset.Icc 1 m, if i ≤ t then g t i else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_filter]
      congr 1; ext t; simp only [Finset.mem_Icc, Finset.mem_filter]; have := Finset.mem_Icc.mp hi; omega
    rw [hL, hR, Finset.sum_comm]
  constructor
  · -- Part 1: ∑ D_t ≤ X
    have hper : ∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A),
        ∑ t ∈ Finset.Icc 1 (stEnd.count h s a - 1), mbqDt M rule iota1 D h s a t ≤
        (1 / (H : ℝ)) * ∑ k : Fin K₀,
          if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
            (M.trans h s a).exp ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩)
          else 0 := by
      intro h s a
      let n := stEnd.count h s a
      let μi (i : ℕ) : ℝ := (M.trans h s a).exp ((mbqStateAt M.hA rule iota1 D
        (min (stEnd.histEp h s a i) K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩)
      have hμ_rng : ∀ i, 0 ≤ μi i ∧ μi i ≤ 1 := fun i =>
        let hV := (mbq_basic_invariants M.hA M.hH rule hiota_nn D _ (min_le_right _ _)).1 ⟨h.1 + 1, by omega⟩
        ⟨Dist.exp_nonneg _ fun s' => (hV s').1, Dist.exp_le_const _ fun s' => (hV s').2⟩
      have hμ_anti : ∀ i t, 1 ≤ i → i ≤ t → t ≤ n → μi t ≤ μi i := by
        intro i t hi hit htn
        rcases hinvEnd h s a i hi (le_trans hit htn) with ⟨hei, hsi, hai, hci, _, _⟩
        rcases hinvEnd h s a t (le_trans hi hit) htn with ⟨het, hst, hat, hct, _, _⟩
        have hep_le : stEnd.histEp h s a i ≤ stEnd.histEp h s a t := by
          by_contra hgt; push_neg at hgt
          have hstep : (mbqStateAt M.hA rule iota1 D (stEnd.histEp h s a t + 1) (Nat.succ_le_of_lt het)).count h s a = t := by
            rw [mbqStateAt_succ]; dsimp only [mbqStep]; rw [if_pos ⟨hst, hat⟩]
            have hct' : (mbqStateAt M.hA rule iota1 D (stEnd.histEp h s a t) (le_of_lt het)).count h s a = t - 1 := hct
            rw [hct']; omega
          have hle := mbq_count_monotone M.hA rule iota1 D (Nat.succ_le_of_lt hgt) (le_of_lt hei) h s a
          have hci' : (mbqStateAt M.hA rule iota1 D (stEnd.histEp h s a i) (le_of_lt hei)).count h s a = i - 1 := hci
          rw [hstep, hci'] at hle
          omega
        have hm1 : min (stEnd.histEp h s a i) K₀ = stEnd.histEp h s a i := min_eq_left (le_of_lt hei)
        have hm2 : min (stEnd.histEp h s a t) K₀ = stEnd.histEp h s a t := min_eq_left (le_of_lt het)
        dsimp only [μi]
        exact Dist.exp_mono _ fun s' =>
          mbq_V_antitone M.hA M.hH rule hiota_nn D (by omega) (min_le_right _ _) ⟨h.1 + 1, by omega⟩ s'
      have hDt_le : ∀ t ∈ Finset.Icc 1 (n - 1),
          mbqDt M rule iota1 D h s a t ≤ ∑ i ∈ Finset.Icc 1 t, qWeight H t i * μi i - μi t := by
        intro t ht
        have hmt := Finset.mem_Icc.mp ht
        have hsum1 := lemma_2_1_sum_eq_one M.hH hmt.1
        -- D_t ≤ ∑ α_t^i (μ_i - μ_t)^2 ≤ ∑ α_t^i (μ_i - μ_t)
        let μbar := ∑ i ∈ Finset.Icc 1 t, qWeight H t i * μi i
        have hmin : mbqDt M rule iota1 D h s a t ≤ ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (μi i - μi t) ^ 2 := by
          unfold mbqDt
          have hid : ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (μi i - μi t) ^ 2 =
              ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (μi i - μbar) ^ 2 +
              2 * (μbar - μi t) * (∑ i ∈ Finset.Icc 1 t, qWeight H t i * (μi i - μbar)) +
              (μbar - μi t) ^ 2 * (∑ i ∈ Finset.Icc 1 t, qWeight H t i) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          have hzero : ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (μi i - μbar) = 0 := by
            have h1 : ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (μi i - μbar) =
                μbar - μbar * (∑ i ∈ Finset.Icc 1 t, qWeight H t i) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [h1, hsum1]; ring
          rw [hid, hzero, hsum1]
          nlinarith [sq_nonneg (μbar - μi t)]
        have hsq_le : ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (μi i - μi t) ^ 2 ≤
            ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (μi i - μi t) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hmi := Finset.mem_Icc.mp hi
          have hle1 : μi i - μi t ≤ 1 := by linarith [(hμ_rng i).2, (hμ_rng t).1]
          have hge0 : 0 ≤ μi i - μi t := sub_nonneg.mpr (hμ_anti i t hmi.1 hmi.2 (by omega))
          exact mul_le_mul_of_nonneg_left (by nlinarith) (le_of_lt (lemma_2_1_pos M.hH hmi.1 hmi.2))
        have hsub_eq : ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (μi i - μi t) =
            ∑ i ∈ Finset.Icc 1 t, qWeight H t i * μi i - μi t := by
          have h1 : ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (μi i - μi t) =
              ∑ i ∈ Finset.Icc 1 t, qWeight H t i * μi i - (∑ i ∈ Finset.Icc 1 t, qWeight H t i) * μi t := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [h1, hsum1, one_mul]
        linarith
      have hsum_le : ∑ t ∈ Finset.Icc 1 (n - 1), mbqDt M rule iota1 D h s a t ≤
          (1 / (H : ℝ)) * ∑ i ∈ Finset.Icc 1 n, μi i := by
        calc ∑ t ∈ Finset.Icc 1 (n - 1), mbqDt M rule iota1 D h s a t
            ≤ ∑ t ∈ Finset.Icc 1 (n - 1), (∑ i ∈ Finset.Icc 1 t, qWeight H t i * μi i - μi t) :=
              Finset.sum_le_sum hDt_le
          _ = ∑ i ∈ Finset.Icc 1 (n - 1), μi i * ((∑ t ∈ Finset.Icc i (n - 1), qWeight H t i) - 1) := by
              rw [Finset.sum_sub_distrib, hswap (n - 1) (fun t i => qWeight H t i * μi i), ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_mul]; ring
          _ ≤ ∑ i ∈ Finset.Icc 1 (n - 1), μi i * (1 / (H : ℝ)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hmi := Finset.mem_Icc.mp hi
              have hcol := lemma_2_1_col_sum M.hH hmi.1 hmi.2
              exact mul_le_mul_of_nonneg_left (by linarith) (hμ_rng i).1
          _ ≤ ∑ i ∈ Finset.Icc 1 n, μi i * (1 / (H : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le n 1))
                fun i _ _ => mul_nonneg (hμ_rng i).1 (by positivity)
          _ = (1 / (H : ℝ)) * ∑ i ∈ Finset.Icc 1 n, μi i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      have hbij_eq : ∑ i ∈ Finset.Icc 1 n, μi i = ∑ k : Fin K₀,
          if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
            (M.trans h s a).exp ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩)
          else 0 := by
        have hb := mbq_visit_sum_eq M.hA M.hH rule hiota_nn D h s a (le_refl n)
          (fun _ ep => (M.trans h s a).exp ((mbqStateAt M.hA rule iota1 D (min ep K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩))
        rw [← hb]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hhit : (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a
        · have hcnt_lt : (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a < n := by
            have hstep : (mbqStateAt M.hA rule iota1 D (k.1 + 1) (Nat.succ_le_of_lt k.2)).count h s a =
                (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a + 1 := by
              rw [mbqStateAt_succ]; dsimp only [mbqStep]; rw [if_pos hhit]
            have hle := mbq_count_monotone M.hA rule iota1 D (Nat.succ_le_of_lt k.2) (le_refl K₀) h s a
            rw [hstep] at hle; exact hle
          rw [if_pos ⟨hhit.1, hhit.2, hcnt_lt⟩, if_pos hhit]
          rw [mbqStateAt_congr M.hA rule iota1 D (min_eq_left (le_of_lt k.2)) (min_le_right _ _) (le_of_lt k.2)]
        · rw [if_neg (fun h' => hhit ⟨h'.1, h'.2.1⟩), if_neg hhit]
      linarith [hbij_eq ▸ hsum_le]
    calc ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A, ∑ t ∈ Finset.Icc 1 (stEnd.count h s a - 1), mbqDt M rule iota1 D h s a t
        ≤ ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A, (1 / (H : ℝ)) * ∑ k : Fin K₀,
            if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
              (M.trans h s a).exp ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩) else 0 :=
          Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => hper h s a
      _ = (1 / (H : ℝ)) * ∑ h : Fin (H - 1), ∑ k : Fin K₀,
            (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp
              ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          simp_rw [← Finset.mul_sum]
          congr 1
          rw [← Fintype.sum_prod_type (f := fun p : Fin S × Fin A => ∑ k : Fin K₀,
            if (D k ⟨h.1, by omega⟩).1 = p.1 ∧ (D k ⟨h.1, by omega⟩).2 = p.2 then
              (M.trans h p.1 p.2).exp ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩) else 0)]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single (D k ⟨h.1, by omega⟩)]
          · simp
          · intro p _ hne
            have : ¬ ((D k ⟨h.1, by omega⟩).1 = p.1 ∧ (D k ⟨h.1, by omega⟩).2 = p.2) :=
              fun ⟨h1, h2⟩ => hne (Prod.ext h1.symm h2.symm)
            rw [if_neg this]
          · intro hc; exact absurd (Finset.mem_univ _) hc
      _ ≤ (1 / (H : ℝ)) * ∑ h : Fin (H - 1), mbqPhi M.hA rule iota1 D ⟨h.1, by omega⟩ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun k _ =>
            lemma_3_2_bellman_dominance M rule hiota hgood k h
      _ ≤ (1 / (H : ℝ)) * (((H - 1 : ℕ) : ℝ) * mbqX M.hA hH2 rule iota1 D) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc ∑ h : Fin (H - 1), mbqPhi M.hA rule iota1 D ⟨h.1, by omega⟩
              ≤ ∑ _h : Fin (H - 1), mbqX M.hA hH2 rule iota1 D :=
                Finset.sum_le_sum fun h _ => by
                  unfold mbqX
                  exact le_maxFin (by omega : 0 < H - 1)
                    (fun h' : Fin (H - 1) => mbqPhi M.hA rule iota1 D ⟨h'.1, by omega⟩) h
            _ = ((H - 1 : ℕ) : ℝ) * mbqX M.hA hH2 rule iota1 D := by simp [nsmul_eq_mul]
      _ ≤ mbqX M.hA hH2 rule iota1 D := by
          have hX_nn : 0 ≤ mbqX M.hA hH2 rule iota1 D := by
            have h0 : 0 ≤ mbqPhi M.hA rule iota1 D ⟨0, M.hH⟩ :=
              Finset.sum_nonneg fun k _ => ((mbq_basic_invariants M.hA M.hH rule hiota_nn D k.1 (le_of_lt k.2)).1 _ _).1
            unfold mbqX
            exact h0.trans (le_maxFin (by omega : 0 < H - 1)
              (fun h : Fin (H - 1) => mbqPhi M.hA rule iota1 D ⟨h.1, by omega⟩) ⟨0, by omega⟩)
          have hfrac : (1 / (H : ℝ)) * ((H - 1 : ℕ) : ℝ) ≤ 1 := by
            rw [one_div_mul_eq_div, div_le_one (by have := M.hH; positivity)]
            exact Nat.cast_le.mpr (Nat.sub_le H 1)
          nlinarith
  · -- Part 2: ∑ W_t ≤ 2 V
    have hper : ∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A),
        ∑ t ∈ Finset.Icc 1 (stEnd.count h s a - 1), mbqWt M rule iota1 D h s a t ≤
        2 * ∑ k : Fin K₀,
          if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
            (M.trans h s a).var ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩)
          else 0 := by
      intro h s a
      let n := stEnd.count h s a
      let σ2 (i : ℕ) : ℝ := (M.trans h s a).var ((mbqStateAt M.hA rule iota1 D
        (min (stEnd.histEp h s a i) K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩)
      have h1 : ∑ t ∈ Finset.Icc 1 (n - 1), mbqWt M rule iota1 D h s a t ≤ 2 * ∑ i ∈ Finset.Icc 1 n, σ2 i := by
        calc ∑ t ∈ Finset.Icc 1 (n - 1), mbqWt M rule iota1 D h s a t
            = ∑ i ∈ Finset.Icc 1 (n - 1), σ2 i * ∑ t ∈ Finset.Icc i (n - 1), qWeight H t i := by
              unfold mbqWt
              rw [hswap (n - 1) (fun t i => qWeight H t i * σ2 i)]
              refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul]; ring
          _ ≤ ∑ i ∈ Finset.Icc 1 (n - 1), σ2 i * 2 := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hmi := Finset.mem_Icc.mp hi
              have hcol := lemma_2_1_col_sum M.hH hmi.1 hmi.2
              have hinvH : 1 / (H : ℝ) ≤ 1 := by
                rw [div_le_one (by have := M.hH; positivity)]; exact Nat.one_le_cast.mpr M.hH
              exact mul_le_mul_of_nonneg_left (by linarith) (Dist.var_nonneg _ _)
          _ ≤ ∑ i ∈ Finset.Icc 1 n, σ2 i * 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le n 1))
                fun i _ _ => mul_nonneg (Dist.var_nonneg _ _) (by norm_num)
          _ = 2 * ∑ i ∈ Finset.Icc 1 n, σ2 i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      have hbij_eq : ∑ i ∈ Finset.Icc 1 n, σ2 i = ∑ k : Fin K₀,
          if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
            (M.trans h s a).var ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩)
          else 0 := by
        have hb := mbq_visit_sum_eq M.hA M.hH rule hiota_nn D h s a (le_refl n)
          (fun _ ep => (M.trans h s a).var ((mbqStateAt M.hA rule iota1 D (min ep K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩))
        rw [← hb]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hhit : (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a
        · have hcnt_lt : (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a < n := by
            have hstep : (mbqStateAt M.hA rule iota1 D (k.1 + 1) (Nat.succ_le_of_lt k.2)).count h s a =
                (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a + 1 := by
              rw [mbqStateAt_succ]; dsimp only [mbqStep]; rw [if_pos hhit]
            have hle := mbq_count_monotone M.hA rule iota1 D (Nat.succ_le_of_lt k.2) (le_refl K₀) h s a
            rw [hstep] at hle; exact hle
          rw [if_pos ⟨hhit.1, hhit.2, hcnt_lt⟩, if_pos hhit]
          rw [mbqStateAt_congr M.hA rule iota1 D (min_eq_left (le_of_lt k.2)) (min_le_right _ _) (le_of_lt k.2)]
        · rw [if_neg (fun h' => hhit ⟨h'.1, h'.2.1⟩), if_neg hhit]
      linarith
    calc ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A, ∑ t ∈ Finset.Icc 1 (stEnd.count h s a - 1), mbqWt M rule iota1 D h s a t
        ≤ ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A, 2 * ∑ k : Fin K₀,
            if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
              (M.trans h s a).var ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩) else 0 :=
          Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => hper h s a
      _ = 2 * mbqVSum M rule iota1 D := by
          have hswapV : mbqVSum M rule iota1 D = ∑ h : Fin (H - 1), ∑ k : Fin K₀,
              (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).var
                ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩) := by
            unfold mbqVSum; exact Finset.sum_comm
          rw [hswapV, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          simp_rw [← Finset.mul_sum]
          congr 1
          rw [← Fintype.sum_prod_type (f := fun p : Fin S × Fin A => ∑ k : Fin K₀,
            if (D k ⟨h.1, by omega⟩).1 = p.1 ∧ (D k ⟨h.1, by omega⟩).2 = p.2 then
              (M.trans h p.1 p.2).var ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩) else 0)]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single (D k ⟨h.1, by omega⟩)]
          · simp
          · intro p _ hne
            have : ¬ ((D k ⟨h.1, by omega⟩).1 = p.1 ∧ (D k ⟨h.1, by omega⟩).2 = p.2) :=
              fun ⟨h1, h2⟩ => hne (Prod.ext h1.symm h2.symm)
            rw [if_neg this]
          · intro hc; exact absurd (Finset.mem_univ _) hc

-- Pure algebra for Theorem 3.4 self-bounding fixed point (constants 5924, 180)

private lemma thm_3_4_self_bounding {L Rtot Btot X V : ℝ}
    (hL : 0 ≤ L) (hR : 0 ≤ Rtot) (hB : 0 ≤ Btot)
    (hX_le : X ≤ Real.exp 1 * (L + Rtot + Btot))
    (hV_le : V ≤ 86 * L + 8 * Rtot + 4 * Btot + 4 * X)
    (hB_le : Btot ≤ 4 * Real.sqrt (L * (3 * V + X)) + 75 * L) :
    Btot ≤ 1088 * L + 32 * Rtot ∧ X ≤ 2961 * L + 90 * Rtot := by
  have he : Real.exp 1 < 2.719 := exp_one_lt_2719
  have h3VX : 3 * V + X ≤ 294 * L + 60 * Rtot + 48 * Btot := by
    have h1 : 3 * V + X ≤ 258 * L + 24 * Rtot + 12 * Btot + 13 * X := by linarith
    have h13 : 13 * Real.exp 1 ≤ 36 := by linarith
    have h2 : 13 * X ≤ 36 * (L + Rtot + Btot) := by nlinarith
    linarith
  have hsq : Real.sqrt (L * (3 * V + X)) ≤
      Real.sqrt (294 * L ^ 2) + Real.sqrt (60 * L * Rtot) + Real.sqrt (48 * L * Btot) := by
    calc Real.sqrt (L * (3 * V + X))
        ≤ Real.sqrt (L * (294 * L + 60 * Rtot + 48 * Btot)) := Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt (294 * L ^ 2 + 60 * L * Rtot + 48 * L * Btot) := by congr 1; ring
      _ ≤ Real.sqrt (294 * L ^ 2) + Real.sqrt (60 * L * Rtot) + Real.sqrt (48 * L * Btot) :=
          sqrt_add3_le (by positivity) (by positivity) (by positivity)
  have h1 : 4 * Real.sqrt (294 * L ^ 2) ≤ 69 * L := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 69 * L)]
    calc 4 * Real.sqrt (294 * L ^ 2)
        = Real.sqrt (16 * (294 * L ^ 2)) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_mul (by norm_num)]; norm_num
      _ ≤ Real.sqrt ((69 * L) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg L])
  have h2 : 4 * Real.sqrt (60 * L * Rtot) ≤ 16 * L + 16 * Rtot := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 16 * L + 16 * Rtot)]
    calc 4 * Real.sqrt (60 * L * Rtot)
        = Real.sqrt (16 * (60 * L * Rtot)) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_mul (by norm_num)]; norm_num
      _ ≤ Real.sqrt ((16 * L + 16 * Rtot) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (L - Rtot)])
  have h3 : 4 * Real.sqrt (48 * L * Btot) ≤ Btot / 2 + 384 * L := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Btot / 2 + 384 * L)]
    calc 4 * Real.sqrt (48 * L * Btot)
        = Real.sqrt (16 * (48 * L * Btot)) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_mul (by norm_num)]; norm_num
      _ ≤ Real.sqrt ((Btot / 2 + 384 * L) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Btot / 2 - 384 * L)])
  have hB_final : Btot ≤ 1088 * L + 32 * Rtot := by linarith
  have hX_final : X ≤ 2961 * L + 90 * Rtot := by
    have hsum : L + Rtot + Btot ≤ 1089 * L + 33 * Rtot := by linarith
    have he1 : Real.exp 1 * 1089 ≤ 2961 := by linarith
    have he2 : Real.exp 1 * 33 ≤ 90 := by linarith
    have he_pos := le_of_lt (Real.exp_pos 1)
    nlinarith
  exact ⟨hB_final, hX_final⟩

private def mbqBetaAt {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H)
    (iota1 : ℝ) (D : Fin K₀ → Traj S A H) (h : Fin (H - 1)) (s : Fin S) (a : Fin A) (t : ℕ) : ℝ :=
  let stEnd := mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)
  let ybar := ∑ i ∈ Finset.Icc 1 t, qWeight H t i * stEnd.histY h s a i
  let What := ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (stEnd.histY h s a i) ^ 2 - ybar ^ 2
  mbqBeta H iota1 t What

private def mbqRh {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H)
    (iota1 : ℝ) (D : Fin K₀ → Traj S A H) (h : Fin (H - 1)) : ℝ :=
  ∑ k : Fin K₀, rule.val h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2
    ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2)

private def mbqBh {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H)
    (iota1 : ℝ) (D : Fin K₀ → Traj S A H) (h : Fin (H - 1)) : ℝ :=
  let stEnd := mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)
  ∑ s : Fin S, ∑ a : Fin A, ∑ t ∈ Finset.Icc 1 (stEnd.count h s a - 1), mbqBetaAt M rule iota1 D h s a t

private def mbqBtot {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H)
    (iota1 : ℝ) (D : Fin K₀ → Traj S A H) : ℝ :=
  ∑ h : Fin (H - 1), mbqBh M rule iota1 D h

private lemma mbqBh_nonneg {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H)
    {iota1 : ℝ} (hiota : 0 ≤ iota1) (D : Fin K₀ → Traj S A H) (h : Fin (H - 1)) :
    0 ≤ mbqBh M rule iota1 D h :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    dsimp only [mbqBetaAt, mbqBeta]
    exact add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by positivity)

private lemma thm_3_4_greedy {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H)
    (iota1 : ℝ) {D : Fin K₀ → Traj S A H}
    (hD_supp : 0 < (rolloutDist M (mbqExplorer M.hA rule iota1 K₀)).pmf D) :
    ∀ (k : Fin K₀) (h : Fin (H - 1)),
      (D k ⟨h.1, by omega⟩).2 =
        argmaxFin M.hA ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).Q h (D k ⟨h.1, by omega⟩).1) := by
  have hall_ep : ∀ (m : ℕ) (hm : m ≤ K₀),
      0 < rolloutPrefixPMF M (mbqExplorer M.hA rule iota1 K₀) m hm
        (fun i => D ⟨i.1, lt_of_lt_of_le i.2 hm⟩) →
      ∀ (k : Fin m) (h : Fin (H - 1)),
        (D ⟨k.1, lt_of_lt_of_le k.2 hm⟩ ⟨h.1, by omega⟩).2 =
          argmaxFin M.hA ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt (lt_of_lt_of_le k.2 hm))).Q
            h (D ⟨k.1, lt_of_lt_of_le k.2 hm⟩ ⟨h.1, by omega⟩).1) := by
    intro m
    induction m with
    | zero => intro _ _ k; exact Fin.elim0 k
    | succ r ih =>
      intro hm hpos k h
      rw [rolloutPrefixPMF] at hpos
      have h1_nn := rolloutPrefixPMF_nonneg M (mbqExplorer M.hA rule iota1 K₀) r (by omega)
        (fun i => D ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩)
      have h2_nn := (((mbqExplorer M.hA rule iota1 K₀).epKernel ⟨r, hm⟩
        (fun i => D ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩)).trajDist M).nonneg (D ⟨r, hm⟩)
      have h1_pos : 0 < rolloutPrefixPMF M (mbqExplorer M.hA rule iota1 K₀) r (by omega)
          (fun i => D ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩) := by
        by_contra hle; have h0 : rolloutPrefixPMF M (mbqExplorer M.hA rule iota1 K₀) r (by omega)
          (fun i => D ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩) = 0 := le_antisymm (not_lt.mp hle) h1_nn
        simp [h0] at hpos
      have h2_pos : 0 < (((mbqExplorer M.hA rule iota1 K₀).epKernel ⟨r, hm⟩
          (fun i => D ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩)).trajDist M).pmf (D ⟨r, hm⟩) := by
        by_contra hle
        have h0 : (((mbqExplorer M.hA rule iota1 K₀).epKernel ⟨r, hm⟩
          (fun i => D ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩)).trajDist M).pmf (D ⟨r, hm⟩) = 0 :=
          le_antisymm (not_lt.mp hle) h2_nn
        simp [h0] at hpos
      by_cases hk : k.1 < r
      · exact ih (by omega) h1_pos ⟨k.1, hk⟩ h
      · have hkr : k.1 = r := by omega
        have hk_eq : (⟨k.1, lt_of_lt_of_le k.2 hm⟩ : Fin K₀) = ⟨r, hm⟩ := Fin.ext hkr
        simp only [mbqExplorer, EpisodeKernel.ofDet_trajDist, trajDist_detPolicy_pmf] at h2_pos
        have hact : ∀ hh : Fin H, (D ⟨r, hm⟩ hh).2 =
            mbqPolicy M.hA (mbqStateAt M.hA rule iota1 D r (by omega)) hh (D ⟨r, hm⟩ hh).1 := by
          by_contra hnot
          dsimp only [mbqStateAt] at hnot
          rw [if_neg hnot] at h2_pos; exact lt_irrefl 0 h2_pos
        have hst_eq := mbqStateAt_congr M.hA rule iota1 D hkr (le_of_lt (lt_of_lt_of_le k.2 hm)) (by omega)
        rw [hk_eq, hst_eq]
        have hact_h := hact ⟨h.1, by omega⟩
        simpa [mbqPolicy, h.2] using hact_h
  exact hall_ep K₀ (le_refl K₀) hD_supp

private lemma thm_3_4_step1_rec {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H)
    {iota1 : ℝ} (hiota_nn : 0 ≤ iota1) {D : Fin K₀ → Traj S A H}
    (hD_greedy : ∀ (k : Fin K₀) (h : Fin (H - 1)),
      (D k ⟨h.1, by omega⟩).2 =
        argmaxFin M.hA ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).Q h (D k ⟨h.1, by omega⟩).1))
    (h : Fin (H - 1)) :
    mbqPhi M.hA rule iota1 D ⟨h.1, by omega⟩ ≤
      (S : ℝ) * (A : ℝ) + (1 + 1 / (H : ℝ)) * mbqRh M rule iota1 D h + mbqBh M rule iota1 D h +
      (1 + 1 / (H : ℝ)) * mbqPhi M.hA rule iota1 D ⟨h.1 + 1, by omega⟩ := by
  let stEnd := mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)
  have hper_sa : ∀ (s : Fin S) (a : Fin A),
      (∑ k : Fin K₀, if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
        (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1, by omega⟩ s else 0) ≤
      1 + (1 + 1 / (H : ℝ)) * (∑ k : Fin K₀, if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
        rule.val h s a ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a) else 0) +
      (∑ t ∈ Finset.Icc 1 (stEnd.count h s a - 1), mbqBetaAt M rule iota1 D h s a t) +
      (1 + 1 / (H : ℝ)) * (∑ k : Fin K₀, if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
        (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ (D k ⟨h.1 + 1, by omega⟩).1 else 0) := by
    intro s a
    let n := stEnd.count h s a
    by_cases hn0 : n = 0
    · have hzero : ∀ k : Fin K₀, ¬ ((D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a) := by
        intro k hhit
        have hstep : (mbqStateAt M.hA rule iota1 D (k.1 + 1) (Nat.succ_le_of_lt k.2)).count h s a =
            (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a + 1 := by
          rw [mbqStateAt_succ]; dsimp only [mbqStep]; rw [if_pos hhit]
        have hle := mbq_count_monotone M.hA rule iota1 D (Nat.succ_le_of_lt k.2) (le_refl K₀) h s a
        have h0 : (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).count h s a = 0 := hn0
        rw [hstep, h0] at hle; omega
      have hst0 : stEnd.count h s a = 0 := hn0
      simp only [hzero, ↓reduceIte, Finset.sum_const_zero, mul_zero, add_zero, hst0, Nat.zero_sub,
        Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
      norm_num
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hV_le_Q : ∀ k : Fin K₀, (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a →
          (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1, by omega⟩ s ≤
          (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).Q h s a := by
        intro k hhit
        have hg := hD_greedy k h
        rw [hhit.1, hhit.2] at hg
        have hmax_gen : ∀ (m : ℕ) (hm : m ≤ K₀),
            (mbqStateAt M.hA rule iota1 D m hm).V ⟨h.1, by omega⟩ s ≤
              maxFin M.hA ((mbqStateAt M.hA rule iota1 D m hm).Q h s) := by
          intro m
          cases m with
          | zero => intro hm; simp [mbqStateAt, mbqRunPrefix, mbqInit, h.2, maxFin]
          | succ r => intro hm; rw [mbqStateAt_succ]; dsimp only [mbqStep]; rw [dif_pos h.2]; exact min_le_right _ _
        have hmax := hmax_gen k.1 (le_of_lt k.2)
        unfold maxFin at hmax
        rwa [← hg] at hmax
      have hLHS_eq : (∑ k : Fin K₀, if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
          (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1, by omega⟩ s else 0) ≤
          1 + ∑ t ∈ Finset.Icc 1 (n - 1),
            ((∑ i ∈ Finset.Icc 1 t, qWeight H t i * (stEnd.histR h s a i + stEnd.histY h s a i)) +
              mbqBetaAt M rule iota1 D h s a t) := by
        have hbij := mbq_visit_sum_eq M.hA M.hH rule hiota_nn D h s a (le_refl n)
          (fun _ ep => (mbqStateAt M.hA rule iota1 D (min ep K₀) (min_le_right _ _)).V ⟨h.1, by omega⟩ s)
        have hL_rew : (∑ k : Fin K₀, if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
            (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1, by omega⟩ s else 0) =
            ∑ j ∈ Finset.Icc 1 n, (mbqStateAt M.hA rule iota1 D (min (stEnd.histEp h s a j) K₀)
              (min_le_right _ _)).V ⟨h.1, by omega⟩ s := by
          rw [← hbij]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hhit : (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a
          · have hcnt_lt : (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a < n := by
              have hstep : (mbqStateAt M.hA rule iota1 D (k.1 + 1) (Nat.succ_le_of_lt k.2)).count h s a =
                  (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a + 1 := by
                rw [mbqStateAt_succ]; dsimp only [mbqStep]; rw [if_pos hhit]
              have hle := mbq_count_monotone M.hA rule iota1 D (Nat.succ_le_of_lt k.2) (le_refl K₀) h s a
              rw [hstep] at hle; exact hle
            rw [if_pos hhit, if_pos ⟨hhit.1, hhit.2, hcnt_lt⟩]
            rw [mbqStateAt_congr M.hA rule iota1 D (min_eq_left (le_of_lt k.2)) (min_le_right _ _) (le_of_lt k.2)]
          · rw [if_neg hhit, if_neg (fun h' => hhit ⟨h'.1, h'.2.1⟩)]
        rw [hL_rew]
        have hIcc_split : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc_split, Finset.sum_insert (by simp)]
        have hfirst : (mbqStateAt M.hA rule iota1 D (min (stEnd.histEp h s a 1) K₀)
            (min_le_right _ _)).V ⟨h.1, by omega⟩ s ≤ 1 :=
          ((mbq_basic_invariants M.hA M.hH rule hiota_nn D _ (min_le_right _ _)).1 _ _).2
        have hrest : ∑ j ∈ Finset.Icc 2 n,
            (mbqStateAt M.hA rule iota1 D (min (stEnd.histEp h s a j) K₀) (min_le_right _ _)).V ⟨h.1, by omega⟩ s ≤
            ∑ t ∈ Finset.Icc 1 (n - 1),
              ((∑ i ∈ Finset.Icc 1 t, qWeight H t i * (stEnd.histR h s a i + stEnd.histY h s a i)) +
                mbqBetaAt M rule iota1 D h s a t) := by
          have hshift : ∑ j ∈ Finset.Icc 2 n,
              (mbqStateAt M.hA rule iota1 D (min (stEnd.histEp h s a j) K₀) (min_le_right _ _)).V ⟨h.1, by omega⟩ s =
              ∑ t ∈ Finset.Icc 1 (n - 1),
                (mbqStateAt M.hA rule iota1 D (min (stEnd.histEp h s a (t + 1)) K₀) (min_le_right _ _)).V ⟨h.1, by omega⟩ s := by
            refine Finset.sum_bij (fun j _ => j - 1)
              (fun j hj => by dsimp only; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              (fun j₁ hj₁ j₂ hj₂ heq => by
                dsimp only at heq
                rcases Finset.mem_Icc.mp hj₁ with ⟨h1a, _⟩; rcases Finset.mem_Icc.mp hj₂ with ⟨h2a, _⟩; omega)
              (fun t ht => by
                rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
                exact ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel t 1⟩)
              (fun j hj => by dsimp only; rw [Nat.sub_add_cancel (by have := (Finset.mem_Icc.mp hj).1; omega)])
          rw [hshift]
          refine Finset.sum_le_sum fun t ht => ?_
          rcases Finset.mem_Icc.mp ht with ⟨hmt1, hmt2⟩
          have ht1_le : t + 1 ≤ stEnd.count h s a := by change t + 1 ≤ n; omega
          rcases (mbq_basic_invariants M.hA M.hH rule hiota_nn D K₀ (le_refl K₀)).2.2.2.2.1
              h s a (t + 1) (by omega) ht1_le with ⟨he, hs_eq, ha_eq, hcnt_eq, _, _⟩
          rw [mbqStateAt_congr M.hA rule iota1 D (min_eq_left (le_of_lt he)) (min_le_right _ _) (le_of_lt he)]
          have hVQ := hV_le_Q ⟨stEnd.histEp h s a (t + 1), he⟩ ⟨hs_eq, ha_eq⟩
          have hcnt_t : (mbqStateAt M.hA rule iota1 D (stEnd.histEp h s a (t + 1)) (le_of_lt he)).count h s a = t := by
            simpa [stEnd] using hcnt_eq
          have hQform := ((mbq_basic_invariants M.hA M.hH rule hiota_nn D _ (le_of_lt he)).2.2.2.2.2 h s a).2
            (by rw [hcnt_t]; exact hmt1)
          rw [hcnt_t] at hQform
          have hstab_R : ∀ i ∈ Finset.Icc 1 t,
              (mbqStateAt M.hA rule iota1 D (stEnd.histEp h s a (t + 1)) (le_of_lt he)).histR h s a i =
              stEnd.histR h s a i := fun i hi =>
            (mbq_hist_stable M.hA rule iota1 D (le_of_lt he) (le_refl K₀) h s a
              (by rw [hcnt_t]; exact (Finset.mem_Icc.mp hi).2)).2.1.symm
          have hstab_Y : ∀ i ∈ Finset.Icc 1 t,
              (mbqStateAt M.hA rule iota1 D (stEnd.histEp h s a (t + 1)) (le_of_lt he)).histY h s a i =
              stEnd.histY h s a i := fun i hi =>
            (mbq_hist_stable M.hA rule iota1 D (le_of_lt he) (le_refl K₀) h s a
              (by rw [hcnt_t]; exact (Finset.mem_Icc.mp hi).2)).2.2.symm
          have hsum_RY : ∑ i ∈ Finset.Icc 1 t, qWeight H t i *
              ((mbqStateAt M.hA rule iota1 D (stEnd.histEp h s a (t + 1)) (le_of_lt he)).histR h s a i +
               (mbqStateAt M.hA rule iota1 D (stEnd.histEp h s a (t + 1)) (le_of_lt he)).histY h s a i) =
              ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (stEnd.histR h s a i + stEnd.histY h s a i) :=
            Finset.sum_congr rfl fun i hi => by rw [hstab_R i hi, hstab_Y i hi]
          have hWhat_eq : (∑ i ∈ Finset.Icc 1 t, qWeight H t i *
              ((mbqStateAt M.hA rule iota1 D (stEnd.histEp h s a (t + 1)) (le_of_lt he)).histY h s a i) ^ 2 -
              (∑ i ∈ Finset.Icc 1 t, qWeight H t i *
                (mbqStateAt M.hA rule iota1 D (stEnd.histEp h s a (t + 1)) (le_of_lt he)).histY h s a i) ^ 2) =
              (∑ i ∈ Finset.Icc 1 t, qWeight H t i * (stEnd.histY h s a i) ^ 2 -
              (∑ i ∈ Finset.Icc 1 t, qWeight H t i * stEnd.histY h s a i) ^ 2) := by
            congr 1
            · exact Finset.sum_congr rfl fun i hi => by rw [hstab_Y i hi]
            · congr 1; exact Finset.sum_congr rfl fun i hi => by rw [hstab_Y i hi]
          rw [hQform, hsum_RY, hWhat_eq] at hVQ
          exact hVQ.trans (min_le_right _ _)
        linarith
      have hswap : ∀ (m : ℕ) (g : ℕ → ℕ → ℝ),
          ∑ t ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 t, g t i =
          ∑ i ∈ Finset.Icc 1 m, ∑ t ∈ Finset.Icc i m, g t i := by
        intro m g
        have hL : ∑ t ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 t, g t i =
            ∑ t ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 m, if i ≤ t then g t i else 0 := by
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [← Finset.sum_filter]; congr 1; ext i; simp only [Finset.mem_Icc, Finset.mem_filter]; have := Finset.mem_Icc.mp ht; omega
        have hR : ∑ i ∈ Finset.Icc 1 m, ∑ t ∈ Finset.Icc i m, g t i =
            ∑ i ∈ Finset.Icc 1 m, ∑ t ∈ Finset.Icc 1 m, if i ≤ t then g t i else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← Finset.sum_filter]; congr 1; ext t; simp only [Finset.mem_Icc, Finset.mem_filter]; have := Finset.mem_Icc.mp hi; omega
        rw [hL, hR, Finset.sum_comm]
      have hRY_nn : ∀ i ∈ Finset.Icc 1 n, 0 ≤ stEnd.histR h s a i + stEnd.histY h s a i := fun i hi => by
        rcases (mbq_basic_invariants M.hA M.hH rule hiota_nn D K₀ (le_refl K₀)).2.2.2.2.1
            h s a i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 with ⟨he, _, _, _, hr, hy⟩
        rw [hr, hy]
        linarith [rule.nonneg h s a (i - 1),
          ((mbq_basic_invariants M.hA M.hH rule hiota_nn D _ (le_of_lt he)).1
            ⟨h.1 + 1, by omega⟩ (D ⟨stEnd.histEp h s a i, he⟩ ⟨h.1 + 1, by omega⟩).1).1]
      have hsum_RY : ∑ t ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (stEnd.histR h s a i + stEnd.histY h s a i) ≤
          (1 + 1 / (H : ℝ)) * ∑ i ∈ Finset.Icc 1 n, (stEnd.histR h s a i + stEnd.histY h s a i) := by
        rw [hswap (n - 1) (fun t i => qWeight H t i * (stEnd.histR h s a i + stEnd.histY h s a i))]
        calc ∑ i ∈ Finset.Icc 1 (n - 1), ∑ t ∈ Finset.Icc i (n - 1), qWeight H t i * (stEnd.histR h s a i + stEnd.histY h s a i)
            = ∑ i ∈ Finset.Icc 1 (n - 1), (∑ t ∈ Finset.Icc i (n - 1), qWeight H t i) * (stEnd.histR h s a i + stEnd.histY h s a i) :=
              Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
          _ ≤ ∑ i ∈ Finset.Icc 1 (n - 1), (1 + 1 / (H : ℝ)) * (stEnd.histR h s a i + stEnd.histY h s a i) :=
              Finset.sum_le_sum fun i hi =>
                mul_le_mul_of_nonneg_right (lemma_2_1_col_sum M.hH (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
                  (hRY_nn i (Finset.Icc_subset_Icc_right (Nat.sub_le n 1) hi))
          _ ≤ ∑ i ∈ Finset.Icc 1 n, (1 + 1 / (H : ℝ)) * (stEnd.histR h s a i + stEnd.histY h s a i) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le n 1))
                fun i hi _ => mul_nonneg (by positivity) (hRY_nn i hi)
          _ = (1 + 1 / (H : ℝ)) * ∑ i ∈ Finset.Icc 1 n, (stEnd.histR h s a i + stEnd.histY h s a i) :=
              (Finset.mul_sum _ _ _).symm
      have hRY_bij : ∑ i ∈ Finset.Icc 1 n, (stEnd.histR h s a i + stEnd.histY h s a i) =
          (∑ k : Fin K₀, if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
            rule.val h s a ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a) else 0) +
          (∑ k : Fin K₀, if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
            (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ (D k ⟨h.1 + 1, by omega⟩).1 else 0) := by
        have hK0_pos : 1 ≤ K₀ := by
          have hc := (mbq_basic_invariants M.hA M.hH rule hiota_nn D K₀ (le_refl K₀)).2.2.2.1 h s a
          have hle : n ≤ K₀ := by
            change (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).count h s a ≤ K₀
            rw [hc]; calc _ ≤ (Finset.univ : Finset (Fin K₀)).card := Finset.card_filter_le _ _
              _ = K₀ := by simp
          omega
        have hb := mbq_visit_sum_eq M.hA M.hH rule hiota_nn D h s a (le_refl n)
          (fun i ep => rule.val h s a (i - 1) +
            (mbqStateAt M.hA rule iota1 D (min ep K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩
              (D ⟨min ep (K₀ - 1), by omega⟩ ⟨h.1 + 1, by omega⟩).1)
        have hEq1 : ∑ i ∈ Finset.Icc 1 n, (stEnd.histR h s a i + stEnd.histY h s a i) =
            ∑ i ∈ Finset.Icc 1 n, (rule.val h s a (i - 1) +
              (mbqStateAt M.hA rule iota1 D (min (stEnd.histEp h s a i) K₀) (min_le_right _ _)).V ⟨h.1 + 1, by omega⟩
                (D ⟨min (stEnd.histEp h s a i) (K₀ - 1), by omega⟩ ⟨h.1 + 1, by omega⟩).1) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rcases (mbq_basic_invariants M.hA M.hH rule hiota_nn D K₀ (le_refl K₀)).2.2.2.2.1
              h s a i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 with ⟨he, _, _, _, hr, hy⟩
          rw [hr, hy]
          rw [mbqStateAt_congr M.hA rule iota1 D (min_eq_left (le_of_lt he)) (min_le_right _ _) (le_of_lt he)]
          have hfin_eq : (⟨min (stEnd.histEp h s a i) (K₀ - 1), by omega⟩ : Fin K₀) = ⟨stEnd.histEp h s a i, he⟩ :=
            Fin.ext (min_eq_left (Nat.le_sub_one_of_lt he))
          rw [hfin_eq]
        rw [hEq1, ← hb, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hhit : (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a
        · have hcnt_lt : (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a < n := by
            have hstep : (mbqStateAt M.hA rule iota1 D (k.1 + 1) (Nat.succ_le_of_lt k.2)).count h s a =
                (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a + 1 := by
              rw [mbqStateAt_succ]; dsimp only [mbqStep]; rw [if_pos hhit]
            have hle := mbq_count_monotone M.hA rule iota1 D (Nat.succ_le_of_lt k.2) (le_refl K₀) h s a
            rw [hstep] at hle; exact hle
          rw [if_pos ⟨hhit.1, hhit.2, hcnt_lt⟩, if_pos hhit, if_pos hhit, Nat.add_sub_cancel]
          rw [mbqStateAt_congr M.hA rule iota1 D (min_eq_left (le_of_lt k.2)) (min_le_right _ _) (le_of_lt k.2)]
          have hfin_eq : (⟨min k.1 (K₀ - 1), by omega⟩ : Fin K₀) = k :=
            Fin.ext (min_eq_left (Nat.le_sub_one_of_lt k.2))
          rw [hfin_eq]
        · rw [if_neg (fun h' => hhit ⟨h'.1, h'.2.1⟩), if_neg hhit, if_neg hhit, add_zero]
      rw [Finset.sum_add_distrib] at hLHS_eq
      rw [hRY_bij] at hsum_RY
      linarith
  have hsum_part : ∀ (f : Fin K₀ → ℝ),
      ∑ s : Fin S, ∑ a : Fin A, ∑ k : Fin K₀,
        (if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then f k else 0) =
      ∑ k : Fin K₀, f k := by
    intro f
    rw [← Fintype.sum_prod_type (f := fun p : Fin S × Fin A =>
      ∑ k : Fin K₀, if (D k ⟨h.1, by omega⟩).1 = p.1 ∧ (D k ⟨h.1, by omega⟩).2 = p.2 then f k else 0)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (D k ⟨h.1, by omega⟩)]
    · simp
    · intro p _ hne
      have : ¬ ((D k ⟨h.1, by omega⟩).1 = p.1 ∧ (D k ⟨h.1, by omega⟩).2 = p.2) :=
        fun ⟨h1, h2⟩ => hne (Prod.ext h1.symm h2.symm)
      rw [if_neg this]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin S))) fun s _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin A))) fun a _ => hper_sa s a
  have hLHS_phi : ∑ s : Fin S, ∑ a : Fin A, ∑ k : Fin K₀,
      (if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
        (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1, by omega⟩ s else 0) =
      mbqPhi M.hA rule iota1 D ⟨h.1, by omega⟩ := by
    unfold mbqPhi
    rw [← hsum_part (fun k => (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1, by omega⟩ (D k ⟨h.1, by omega⟩).1)]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hhit : (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a
    · rw [if_pos hhit, if_pos hhit, hhit.1]
    · rw [if_neg hhit, if_neg hhit]
  have hRHS_R : ∑ s : Fin S, ∑ a : Fin A, ∑ k : Fin K₀,
      (if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
        rule.val h s a ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a) else 0) = mbqRh M rule iota1 D h := by
    dsimp only [mbqRh]
    rw [← hsum_part (fun k => rule.val h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2
      ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2))]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hhit : (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a
    · rw [if_pos hhit, if_pos hhit, hhit.1, hhit.2]
    · rw [if_neg hhit, if_neg hhit]
  have hRHS_P : ∑ s : Fin S, ∑ a : Fin A, ∑ k : Fin K₀,
      (if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
        (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ (D k ⟨h.1 + 1, by omega⟩).1 else 0) =
      mbqPhi M.hA rule iota1 D ⟨h.1 + 1, by omega⟩ := hsum_part _
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    ← Finset.mul_sum] at hsum_all
  rw [hLHS_phi, hRHS_R, hRHS_P] at hsum_all
  have hSA : (S : ℝ) * ((A : ℝ) * 1) = (S : ℝ) * (A : ℝ) := by ring
  dsimp only [mbqBh]
  linarith

private lemma thm_3_4_step1_unroll {S A H K₀ : ℕ} (M : MDP S A H) (hH2 : 2 ≤ H)
    (rule : CountRewardRule S A H) {iota1 L : ℝ} (hiota_nn : 0 ≤ iota1)
    (hSAH_le_L : (S : ℝ) * (A : ℝ) * (H : ℝ) ≤ L) {D : Fin K₀ → Traj S A H}
    (hstep1 : ∀ h : Fin (H - 1),
      mbqPhi M.hA rule iota1 D ⟨h.1, by omega⟩ ≤
        (S : ℝ) * (A : ℝ) + (1 + 1 / (H : ℝ)) * mbqRh M rule iota1 D h + mbqBh M rule iota1 D h +
        (1 + 1 / (H : ℝ)) * mbqPhi M.hA rule iota1 D ⟨h.1 + 1, by omega⟩) :
    mbqX M.hA hH2 rule iota1 D ≤ Real.exp 1 * (L + mbqRtot M.hA rule iota1 D + mbqBtot M rule iota1 D) := by
  have hBh_nn := mbqBh_nonneg M rule hiota_nn D
  have hBtot_nn : 0 ≤ mbqBtot M rule iota1 D := Finset.sum_nonneg fun h _ => hBh_nn h
  have hRtot_nn : 0 ≤ mbqRtot M.hA rule iota1 D := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => rule.nonneg _ _ _ _
  have hRtot_eq : mbqRtot M.hA rule iota1 D = ∑ h : Fin (H - 1), mbqRh M rule iota1 D h := Finset.sum_comm
  have hPhi_last : mbqPhi M.hA rule iota1 D ⟨H - 1, by omega⟩ = 0 := by
    unfold mbqPhi
    exact Finset.sum_eq_zero fun k _ => (mbq_basic_invariants M.hA M.hH rule hiota_nn D k.1 (le_of_lt k.2)).2.1 _
  let c := 1 + 1 / (H : ℝ)
  have hc_ge1 : 1 ≤ c := by dsimp [c]; linarith [show (0 : ℝ) ≤ 1 / (H : ℝ) by positivity]
  have hunroll : ∀ d (hd : d < H - 1),
      mbqPhi M.hA rule iota1 D ⟨H - 2 - d, by omega⟩ ≤
      c ^ d * (∑ h : Fin (H - 1), if H - 2 - d ≤ h.1 then (S : ℝ) * (A : ℝ) + c * mbqRh M rule iota1 D h + mbqBh M rule iota1 D h else 0) := by
    intro d
    induction d with
    | zero =>
      intro hd
      let hlast : Fin (H - 1) := ⟨H - 2, by omega⟩
      have hst := hstep1 hlast
      have hnext : (⟨hlast.1 + 1, by omega⟩ : Fin H) = ⟨H - 1, by omega⟩ := Fin.ext (by dsimp [hlast]; omega)
      rw [hnext, hPhi_last, mul_zero, add_zero] at hst
      have hsum : ∑ h : Fin (H - 1), (if H - 2 - 0 ≤ h.1 then (S : ℝ) * (A : ℝ) + c * mbqRh M rule iota1 D h + mbqBh M rule iota1 D h else 0) =
          (S : ℝ) * (A : ℝ) + c * mbqRh M rule iota1 D hlast + mbqBh M rule iota1 D hlast := by
        rw [Finset.sum_eq_single hlast]
        · simp [hlast]
        · intro h _ hne
          have hlt : ¬ H - 2 - 0 ≤ h.1 := by have := Fin.val_ne_of_ne hne; dsimp [hlast] at this; omega
          rw [if_neg hlt]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      rw [pow_zero, one_mul, hsum]
      exact hst
    | succ r ih =>
      intro hd
      let h0 : Fin (H - 1) := ⟨H - 2 - (r + 1), by omega⟩
      have hst := hstep1 h0
      have hnext : (⟨h0.1 + 1, by omega⟩ : Fin H) = ⟨H - 2 - r, by omega⟩ := Fin.ext (by dsimp [h0]; omega)
      rw [hnext] at hst
      have hih := ih (by omega)
      have hterm_nn : 0 ≤ (S : ℝ) * (A : ℝ) + c * mbqRh M rule iota1 D h0 + mbqBh M rule iota1 D h0 := by
        have hRh_nn : 0 ≤ mbqRh M rule iota1 D h0 := Finset.sum_nonneg fun _ _ => rule.nonneg _ _ _ _
        have hBh0 := hBh_nn h0
        positivity
      have hpow_ge1 : 1 ≤ c ^ (r + 1) := one_le_pow₀ hc_ge1
      have hsplit : ∑ h : Fin (H - 1), (if H - 2 - (r + 1) ≤ h.1 then (S : ℝ) * (A : ℝ) + c * mbqRh M rule iota1 D h + mbqBh M rule iota1 D h else 0) =
          ((S : ℝ) * (A : ℝ) + c * mbqRh M rule iota1 D h0 + mbqBh M rule iota1 D h0) +
          ∑ h : Fin (H - 1), (if H - 2 - r ≤ h.1 then (S : ℝ) * (A : ℝ) + c * mbqRh M rule iota1 D h + mbqBh M rule iota1 D h else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h0)]
        rw [if_pos (by dsimp [h0]; omega)]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h0)]
        rw [if_neg (by dsimp [h0]; omega), zero_add]
        refine Finset.sum_congr rfl fun h hh => ?_
        have hne : h.1 ≠ h0.1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hh).1
        have hiff : H - 2 - (r + 1) ≤ h.1 ↔ H - 2 - r ≤ h.1 := by dsimp [h0] at hne; omega
        simp [hiff]
      rw [hsplit, mul_add]
      have hmul_ih : c * mbqPhi M.hA rule iota1 D ⟨H - 2 - r, by omega⟩ ≤
          c ^ (r + 1) * ∑ h : Fin (H - 1), (if H - 2 - r ≤ h.1 then (S : ℝ) * (A : ℝ) + c * mbqRh M rule iota1 D h + mbqBh M rule iota1 D h else 0) := by
        have hc_pos : 0 ≤ c := by linarith
        calc c * mbqPhi M.hA rule iota1 D ⟨H - 2 - r, by omega⟩
            ≤ c * (c ^ r * _) := mul_le_mul_of_nonneg_left hih hc_pos
          _ = c ^ (r + 1) * _ := by rw [pow_succ]; ring
      nlinarith
  apply maxFin_le (show 0 < H - 1 by omega)
  intro h0
  have hu := hunroll (H - 2 - h0.1) (by omega)
  have hEq : (⟨H - 2 - (H - 2 - h0.1), by omega⟩ : Fin H) = ⟨h0.1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hEq] at hu
  have hpow_le : c ^ (H - 2 - h0.1) * c ≤ Real.exp 1 := by
    have h1 : c ^ (H - 2 - h0.1) * c = c ^ (H - 2 - h0.1 + 1) := by rw [pow_succ]
    rw [h1]
    exact (pow_le_pow_right₀ hc_ge1 (by omega : H - 2 - h0.1 + 1 ≤ H - 1)).trans (one_add_pow_inv_le_exp H M.hH)
  have hpow_le_e : c ^ (H - 2 - h0.1) ≤ Real.exp 1 :=
    (pow_le_pow_right₀ hc_ge1 (by omega : H - 2 - h0.1 ≤ H - 1)).trans (one_add_pow_inv_le_exp H M.hH)
  have hsum_all : ∑ h : Fin (H - 1), (if H - 2 - (H - 2 - h0.1) ≤ h.1 then (S : ℝ) * (A : ℝ) + c * mbqRh M rule iota1 D h + mbqBh M rule iota1 D h else 0) ≤
      ((H - 1 : ℕ) : ℝ) * ((S : ℝ) * (A : ℝ)) + c * mbqRtot M.hA rule iota1 D + mbqBtot M rule iota1 D := by
    have hterm_le : ∀ h : Fin (H - 1),
        (if H - 2 - (H - 2 - h0.1) ≤ h.1 then (S : ℝ) * (A : ℝ) + c * mbqRh M rule iota1 D h + mbqBh M rule iota1 D h else 0) ≤
        (S : ℝ) * (A : ℝ) + c * mbqRh M rule iota1 D h + mbqBh M rule iota1 D h := fun h => by
      split_ifs
      · exact le_refl _
      · have : 0 ≤ mbqRh M rule iota1 D h := Finset.sum_nonneg fun _ _ => rule.nonneg _ _ _ _
        have := hBh_nn h; positivity
    calc _ ≤ ∑ h : Fin (H - 1), ((S : ℝ) * (A : ℝ) + c * mbqRh M rule iota1 D h + mbqBh M rule iota1 D h) := Finset.sum_le_sum fun h _ => hterm_le h
      _ = ((H - 1 : ℕ) : ℝ) * ((S : ℝ) * (A : ℝ)) + c * mbqRtot M.hA rule iota1 D + mbqBtot M rule iota1 D := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            show ∑ h : Fin (H - 1), c * mbqRh M rule iota1 D h = c * ∑ h : Fin (H - 1), mbqRh M rule iota1 D h from (Finset.mul_sum _ _ _).symm,
            ← hRtot_eq]
          simp [nsmul_eq_mul, mbqBtot]
  have hSAH_bound : ((H - 1 : ℕ) : ℝ) * ((S : ℝ) * (A : ℝ)) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) := by
    have hHm : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (Nat.sub_le H 1)
    calc ((H - 1 : ℕ) : ℝ) * ((S : ℝ) * (A : ℝ))
        ≤ (H : ℝ) * ((S : ℝ) * (A : ℝ)) := mul_le_mul_of_nonneg_right hHm (by positivity)
      _ = (S : ℝ) * (A : ℝ) * (H : ℝ) := by ring
  have hpow_nn : 0 ≤ c ^ (H - 2 - h0.1) := by positivity
  calc mbqPhi M.hA rule iota1 D ⟨h0.1, by omega⟩
      ≤ c ^ (H - 2 - h0.1) * (((H - 1 : ℕ) : ℝ) * ((S : ℝ) * (A : ℝ)) + c * mbqRtot M.hA rule iota1 D + mbqBtot M rule iota1 D) :=
        hu.trans (mul_le_mul_of_nonneg_left hsum_all hpow_nn)
    _ = c ^ (H - 2 - h0.1) * (((H - 1 : ℕ) : ℝ) * ((S : ℝ) * (A : ℝ))) +
        (c ^ (H - 2 - h0.1) * c) * mbqRtot M.hA rule iota1 D +
        c ^ (H - 2 - h0.1) * mbqBtot M rule iota1 D := by ring
    _ ≤ Real.exp 1 * L + Real.exp 1 * mbqRtot M.hA rule iota1 D + Real.exp 1 * mbqBtot M rule iota1 D := by
        have h1 : c ^ (H - 2 - h0.1) * (((H - 1 : ℕ) : ℝ) * ((S : ℝ) * (A : ℝ))) ≤ Real.exp 1 * L :=
          mul_le_mul hpow_le_e (hSAH_bound.trans hSAH_le_L) (by positivity) (le_of_lt (Real.exp_pos 1))
        have h2 : (c ^ (H - 2 - h0.1) * c) * mbqRtot M.hA rule iota1 D ≤ Real.exp 1 * mbqRtot M.hA rule iota1 D :=
          mul_le_mul_of_nonneg_right hpow_le hRtot_nn
        have h3 : c ^ (H - 2 - h0.1) * mbqBtot M rule iota1 D ≤ Real.exp 1 * mbqBtot M rule iota1 D :=
          mul_le_mul_of_nonneg_right hpow_le_e hBtot_nn
        linarith
    _ = Real.exp 1 * (L + mbqRtot M.hA rule iota1 D + mbqBtot M rule iota1 D) := by ring

private lemma thm_3_4_step2 {S A H K₀ : ℕ} (M : MDP S A H) (hH2 : 2 ≤ H)
    (rule : CountRewardRule S A H) {iota1 L : ℝ} (hiota : 1 ≤ iota1)
    (hSAH_le_L : (S : ℝ) * (A : ℝ) * (H : ℝ) ≤ L) (hiota_le_L : iota1 ≤ L)
    {D : Fin K₀ → Traj S A H} (hgood : mbqGoodEvent M rule iota1 D)
    (hstep1 : ∀ h : Fin (H - 1),
      mbqPhi M.hA rule iota1 D ⟨h.1, by omega⟩ ≤
        (S : ℝ) * (A : ℝ) + (1 + 1 / (H : ℝ)) * mbqRh M rule iota1 D h + mbqBh M rule iota1 D h +
        (1 + 1 / (H : ℝ)) * mbqPhi M.hA rule iota1 D ⟨h.1 + 1, by omega⟩) :
    mbqVSum M rule iota1 D ≤ 86 * L + 8 * mbqRtot M.hA rule iota1 D + 4 * mbqBtot M rule iota1 D + 4 * mbqX M.hA hH2 rule iota1 D := by
  have hiota_nn : 0 ≤ iota1 := by linarith
  have hH2r : (2 : ℝ) ≤ (H : ℝ) := Nat.ofNat_le_cast.mpr hH2
  have hRtot_nn : 0 ≤ mbqRtot M.hA rule iota1 D := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => rule.nonneg _ _ _ _
  have hRtot_eq : mbqRtot M.hA rule iota1 D = ∑ h : Fin (H - 1), mbqRh M rule iota1 D h := Finset.sum_comm
  have hPhi_last : mbqPhi M.hA rule iota1 D ⟨H - 1, by omega⟩ = 0 := by
    unfold mbqPhi
    exact Finset.sum_eq_zero fun k _ => (mbq_basic_invariants M.hA M.hH rule hiota_nn D k.1 (le_of_lt k.2)).2.1 _
  have htel_V : mbqVSum M rule iota1 D = -mbqMquad M rule iota1 D -
      (∑ k : Fin K₀, ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨0, M.hH⟩ (D k ⟨0, M.hH⟩).1) ^ 2) +
      ∑ k : Fin K₀, ∑ h : Fin (H - 1),
        (((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1, by omega⟩ (D k ⟨h.1, by omega⟩).1) ^ 2 -
         ((M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp
           ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩)) ^ 2) := by
    have hper_k : ∀ k : Fin K₀,
        ∑ h : Fin (H - 1), (((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ (D k ⟨h.1 + 1, by omega⟩).1) ^ 2 -
          ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1, by omega⟩ (D k ⟨h.1, by omega⟩).1) ^ 2) =
        -((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨0, M.hH⟩ (D k ⟨0, M.hH⟩).1) ^ 2 := by
      intro k
      let fV : ℕ → ℝ := fun j => if hj : j < H then
        ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨j, hj⟩ (D k ⟨j, hj⟩).1) ^ 2 else 0
      have hIco : ∑ h : Fin (H - 1), (((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ (D k ⟨h.1 + 1, by omega⟩).1) ^ 2 -
          ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1, by omega⟩ (D k ⟨h.1, by omega⟩).1) ^ 2) =
          ∑ j ∈ Finset.Ico 0 (H - 1), (fV (j + 1) - fV j) := by
        refine Finset.sum_bij (fun h _ => h.1) (fun h _ => Finset.mem_Ico.mpr ⟨Nat.zero_le _, h.2⟩)
          (fun _ _ _ _ heq => Fin.ext heq)
          (fun j hj => ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
          (fun h _ => by simp [fV, show h.1 + 1 < H by omega, show h.1 < H by omega])
      rw [hIco, sum_Ico_sub_succ fV 0 (H - 1) (Nat.zero_le _)]
      have hlast0 := (mbq_basic_invariants M.hA M.hH rule hiota_nn D k.1 (le_of_lt k.2)).2.1 (D k ⟨H - 1, by omega⟩).1
      simp [fV, show H - 1 < H by omega, M.hH, hlast0]
    unfold mbqVSum mbqMquad
    have hsub_id : ∀ k : Fin K₀,
        ∑ h : Fin (H - 1), (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).var
            ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩) +
        ∑ h : Fin (H - 1), (((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ (D k ⟨h.1 + 1, by omega⟩).1) ^ 2 -
            (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp (fun s' =>
              ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩ s') ^ 2)) -
        ∑ h : Fin (H - 1), (((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1, by omega⟩ (D k ⟨h.1, by omega⟩).1) ^ 2 -
            ((M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp
              ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩)) ^ 2) =
        -((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨0, M.hH⟩ (D k ⟨0, M.hH⟩).1) ^ 2 := by
      intro k
      rw [← hper_k k, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Dist.var_eq_sub_sq]; ring
    have hsum_id := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin K₀))) rfl fun k _ => hsub_id k
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum_id
    linarith
  have hdiff_le : ∑ k : Fin K₀, ∑ h : Fin (H - 1),
      (((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1, by omega⟩ (D k ⟨h.1, by omega⟩).1) ^ 2 -
       ((M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp
         ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩)) ^ 2) ≤
      2 * ∑ h : Fin (H - 1), (mbqPhi M.hA rule iota1 D ⟨h.1, by omega⟩ -
        ∑ k : Fin K₀, (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp
          ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    unfold mbqPhi
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hdom := lemma_3_2_bellman_dominance M rule hiota hgood k h
    have hV := (mbq_basic_invariants M.hA M.hH rule hiota_nn D k.1 (le_of_lt k.2)).1
    have hV1 := (hV ⟨h.1, by omega⟩ (D k ⟨h.1, by omega⟩).1).2
    have hP1 : (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp
        ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩) ≤ 1 :=
      Dist.exp_le_const _ fun s' => (hV ⟨h.1 + 1, by omega⟩ s').2
    nlinarith
  have hstep1_sum : ∑ h : Fin (H - 1), (mbqPhi M.hA rule iota1 D ⟨h.1, by omega⟩ -
      ∑ k : Fin K₀, (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp
        ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩)) ≤
      (S : ℝ) * (A : ℝ) * (H : ℝ) + 2 * mbqRtot M.hA rule iota1 D + mbqBtot M rule iota1 D +
        mbqX M.hA hH2 rule iota1 D + |mbqMlin M rule iota1 D| := by
    have hlin_id : ∑ h : Fin (H - 1), (mbqPhi M.hA rule iota1 D ⟨h.1 + 1, by omega⟩ -
        ∑ k : Fin K₀, (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp
          ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩)) =
        mbqMlin M rule iota1 D := by
      unfold mbqPhi mbqMlin
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Finset.sum_sub_distrib]
    have hPhi_next_le : (1 / (H : ℝ)) * ∑ h : Fin (H - 1), mbqPhi M.hA rule iota1 D ⟨h.1 + 1, by omega⟩ ≤
        mbqX M.hA hH2 rule iota1 D := by
      have hX_nn : 0 ≤ mbqX M.hA hH2 rule iota1 D := by
        have h0 : 0 ≤ mbqPhi M.hA rule iota1 D ⟨0, M.hH⟩ :=
          Finset.sum_nonneg fun (k : Fin K₀) _ =>
            ((mbq_basic_invariants M.hA M.hH rule hiota_nn D k.1 (le_of_lt k.2)).1 ⟨0, M.hH⟩ (D k ⟨0, M.hH⟩).1).1
        unfold mbqX
        exact h0.trans (le_maxFin (show 0 < H - 1 by omega)
          (fun h : Fin (H - 1) => mbqPhi M.hA rule iota1 D ⟨h.1, by omega⟩) ⟨0, by omega⟩)
      have hterm : ∀ h : Fin (H - 1), mbqPhi M.hA rule iota1 D ⟨h.1 + 1, by omega⟩ ≤ mbqX M.hA hH2 rule iota1 D := fun h => by
        by_cases hh : h.1 + 1 < H - 1
        · exact le_maxFin (show 0 < H - 1 by omega)
            (fun h' : Fin (H - 1) => mbqPhi M.hA rule iota1 D ⟨h'.1, by omega⟩) ⟨h.1 + 1, hh⟩
        · have hEq : (⟨h.1 + 1, by omega⟩ : Fin H) = ⟨H - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hEq, hPhi_last]; exact hX_nn
      calc (1 / (H : ℝ)) * ∑ h : Fin (H - 1), mbqPhi M.hA rule iota1 D ⟨h.1 + 1, by omega⟩
          ≤ (1 / (H : ℝ)) * (((H - 1 : ℕ) : ℝ) * mbqX M.hA hH2 rule iota1 D) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            calc _ ≤ ∑ _h : Fin (H - 1), mbqX M.hA hH2 rule iota1 D := Finset.sum_le_sum fun h _ => hterm h
              _ = ((H - 1 : ℕ) : ℝ) * mbqX M.hA hH2 rule iota1 D := by simp [nsmul_eq_mul]
        _ ≤ mbqX M.hA hH2 rule iota1 D := by
            have : (1 / (H : ℝ)) * ((H - 1 : ℕ) : ℝ) ≤ 1 := by
              rw [one_div_mul_eq_div, div_le_one (by positivity)]; exact Nat.cast_le.mpr (Nat.sub_le H 1)
            nlinarith
    have h1 : ∑ h : Fin (H - 1), (mbqPhi M.hA rule iota1 D ⟨h.1, by omega⟩ -
        ∑ k : Fin K₀, (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp
          ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩)) ≤
        ∑ h : Fin (H - 1), ((S : ℝ) * (A : ℝ) + (1 + 1 / (H : ℝ)) * mbqRh M rule iota1 D h + mbqBh M rule iota1 D h +
          (1 / (H : ℝ)) * mbqPhi M.hA rule iota1 D ⟨h.1 + 1, by omega⟩ +
          (mbqPhi M.hA rule iota1 D ⟨h.1 + 1, by omega⟩ -
            ∑ k : Fin K₀, (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp
              ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨h.1 + 1, by omega⟩))) :=
      Finset.sum_le_sum fun h _ => by linarith [hstep1 h]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin] at h1
    rw [← hRtot_eq, hlin_id] at h1
    have hinvH : 1 + 1 / (H : ℝ) ≤ 2 := by
      have : 1 / (H : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have hSAH_le : ((H - 1 : ℕ) : ℝ) * ((S : ℝ) * (A : ℝ)) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) := by
      have : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (Nat.sub_le H 1)
      have hS := M.hS; have hA := M.hA
      nlinarith [show (0 : ℝ) < (S : ℝ) * (A : ℝ) by positivity]
    have hMlin_le : mbqMlin M rule iota1 D ≤ |mbqMlin M rule iota1 D| := le_abs_self _
    dsimp only [mbqBtot]
    nlinarith [hPhi_next_le, hRtot_nn]
  have hV_raw : mbqVSum M rule iota1 D ≤ |mbqMquad M rule iota1 D| +
      2 * ((S : ℝ) * (A : ℝ) * (H : ℝ) + 2 * mbqRtot M.hA rule iota1 D + mbqBtot M rule iota1 D +
        mbqX M.hA hH2 rule iota1 D + |mbqMlin M rule iota1 D|) := by
    have hsq_nn : 0 ≤ ∑ k : Fin K₀, ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨0, M.hH⟩ (D k ⟨0, M.hH⟩).1) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hMq_le : -mbqMquad M rule iota1 D ≤ |mbqMquad M rule iota1 D| := neg_le_abs _
    linarith
  have hMlin_b := hgood.2.1.1
  have hMquad_b := hgood.2.1.2
  have hV_nn : 0 ≤ mbqVSum M rule iota1 D :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Dist.var_nonneg _ _
  have hsq_comb : Real.sqrt (16 * mbqVSum M rule iota1 D * iota1) +
      2 * Real.sqrt (4 * mbqVSum M rule iota1 D * iota1) =
      8 * Real.sqrt (mbqVSum M rule iota1 D * iota1) := by
    have h16 : Real.sqrt (16 * mbqVSum M rule iota1 D * iota1) = 4 * Real.sqrt (mbqVSum M rule iota1 D * iota1) := by
      rw [mul_assoc, Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 16 = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
    have h4 : Real.sqrt (4 * mbqVSum M rule iota1 D * iota1) = 2 * Real.sqrt (mbqVSum M rule iota1 D * iota1) := by
      rw [mul_assoc, Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
    linarith
  have hamgm : 8 * Real.sqrt (mbqVSum M rule iota1 D * iota1) ≤ mbqVSum M rule iota1 D / 2 + 32 * iota1 := by
    have hsq := sq_nonneg (Real.sqrt (mbqVSum M rule iota1 D / 2) - Real.sqrt (32 * iota1))
    have hm : Real.sqrt (mbqVSum M rule iota1 D / 2) * Real.sqrt (32 * iota1) =
        4 * Real.sqrt (mbqVSum M rule iota1 D * iota1) := by
      rw [← Real.sqrt_mul (by positivity)]
      have : mbqVSum M rule iota1 D / 2 * (32 * iota1) = 16 * (mbqVSum M rule iota1 D * iota1) := by ring
      rw [this, Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 16 = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ mbqVSum M rule iota1 D / 2),
      Real.sq_sqrt (by positivity : 0 ≤ 32 * iota1)]
  linarith

private lemma thm_3_4_step3 {S A H K₀ : ℕ} (M : MDP S A H) (hH2 : 2 ≤ H) (hK0 : 1 ≤ K₀)
    (rule : CountRewardRule S A H) {iota1 : ℝ} (hiota : 1 ≤ iota1)
    {D : Fin K₀ → Traj S A H} (hgood : mbqGoodEvent M rule iota1 D) :
    let L : ℝ := (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 2 * iota1 * (1 + Real.log (1 + (K₀ : ℝ)))
    mbqBtot M rule iota1 D ≤ 4 * Real.sqrt (L * (3 * mbqVSum M rule iota1 D + mbqX M.hA hH2 rule iota1 D)) + 75 * L := by
  intro L
  have hiota_nn : 0 ≤ iota1 := by linarith
  have hLogK : (1 : ℝ) ≤ 1 + Real.log (1 + (K₀ : ℝ)) := by
    have h1 : (1 : ℝ) ≤ 1 + (K₀ : ℝ) := by
      have : (1 : ℝ) ≤ (K₀ : ℝ) := Nat.one_le_cast.mpr hK0; linarith
    linarith [Real.log_nonneg h1]
  let stEnd := mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)
  have hcnt_le : ∀ h s a, stEnd.count h s a ≤ K₀ := fun h s a => by
    have hc := (mbq_basic_invariants M.hA M.hH rule hiota_nn D K₀ (le_refl K₀)).2.2.2.1 h s a
    rw [hc]
    calc _ ≤ (Finset.univ : Finset (Fin K₀)).card := Finset.card_filter_le _ _
      _ = K₀ := by simp
  have hbeta_up : ∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A),
      ∀ t ∈ Finset.Icc 1 (stEnd.count h s a - 1),
        mbqBetaAt M rule iota1 D h s a t ≤
          4 * Real.sqrt ((H : ℝ) * iota1 / (t : ℝ) *
            (3 / 2 * mbqWt M rule iota1 D h s a t + mbqDt M rule iota1 D h s a t)) +
          75 * (H : ℝ) * iota1 / (t : ℝ) := by
    intro h s a t ht
    have hmt := Finset.mem_Icc.mp ht
    have htc : t ≤ stEnd.count h s a := by omega
    have ht_le_K0 : t ≤ K₀ := le_trans htc (hcnt_le h s a)
    let t0_fin : Fin K₀ := ⟨t - 1, by omega⟩
    have ht_eq : t0_fin.1 + 1 = t := by dsimp [t0_fin]; omega
    have hp := (lemma_3_2_part1 M rule hiota hgood h s a t0_fin (by rw [ht_eq]; exact htc)).2
    rwa [ht_eq] at hp
  let idxSet : Finset (Fin (H - 1) × Fin S × Fin A × Fin K₀) :=
    Finset.univ.filter fun p => p.2.2.2.1 + 1 ≤ stEnd.count p.1 p.2.1 p.2.2.1 - 1
  have hsum_idx : ∀ (g : Fin (H - 1) → Fin S → Fin A → ℕ → ℝ),
      ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A, ∑ t ∈ Finset.Icc 1 (stEnd.count h s a - 1), g h s a t =
      ∑ p ∈ idxSet, g p.1 p.2.1 p.2.2.1 (p.2.2.2.1 + 1) := by
    intro g
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun t ht => ⟨t - 1, by have := Finset.mem_Icc.mp ht; have := hcnt_le h s a; omega⟩)
      (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_Icc.mp ht; dsimp; omega⟩)
      (fun t₁ ht₁ t₂ ht₂ heq => by
        have h1 := Finset.mem_Icc.mp ht₁; have h2 := Finset.mem_Icc.mp ht₂
        have := congrArg Fin.val heq; dsimp at this; omega)
      (fun t0 ht0 => ⟨t0.1 + 1, Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_filter.mp ht0).2⟩, Fin.ext (Nat.add_sub_cancel t0.1 1)⟩)
      (fun t ht => by dsimp only; rw [Nat.sub_add_cancel (Finset.mem_Icc.mp ht).1])
  have hharm_sum : ∑ p ∈ idxSet, (H : ℝ) * iota1 / ((p.2.2.2.1 + 1 : ℕ) : ℝ) ≤ L := by
    rw [← hsum_idx (fun _ _ _ t => (H : ℝ) * iota1 / (t : ℝ))]
    calc ∑ _h : Fin (H - 1), ∑ _s : Fin S, ∑ _a : Fin A, ∑ t ∈ Finset.Icc 1 (stEnd.count _h _s _a - 1), (H : ℝ) * iota1 / (t : ℝ)
        ≤ ∑ _h : Fin (H - 1), ∑ _s : Fin S, ∑ _a : Fin A, ((H : ℝ) * iota1 * (1 + Real.log (1 + (K₀ : ℝ)))) := by
          refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => ?_
          have hfac : ∑ t ∈ Finset.Icc 1 (stEnd.count h s a - 1), (H : ℝ) * iota1 / (t : ℝ) =
              (H : ℝ) * iota1 * ∑ t ∈ Finset.Icc 1 (stEnd.count h s a - 1), (1 : ℝ) / (t : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
          rw [hfac]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc ∑ t ∈ Finset.Icc 1 (stEnd.count h s a - 1), (1 : ℝ) / (t : ℝ)
              ≤ ∑ t ∈ Finset.Icc 1 K₀, (1 : ℝ) / (t : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by have := hcnt_le h s a; omega))
                  fun _ _ _ => by positivity
            _ ≤ 1 + Real.log (1 + (K₀ : ℝ)) := harmonic_sum_le K₀
      _ = ((H - 1 : ℕ) : ℝ) * (S : ℝ) * (A : ℝ) * ((H : ℝ) * iota1 * (1 + Real.log (1 + (K₀ : ℝ)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ L := by
          dsimp [L]
          have hHm : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (Nat.sub_le H 1)
          have hfac : 0 ≤ (S : ℝ) * (A : ℝ) * ((H : ℝ) * iota1 * (1 + Real.log (1 + (K₀ : ℝ)))) := by positivity
          nlinarith
  have hdrift := lemma_3_3_drift_and_variance M hH2 rule hiota hgood
  have hWD_sum : ∑ p ∈ idxSet, (3 / 2 * mbqWt M rule iota1 D p.1 p.2.1 p.2.2.1 (p.2.2.2.1 + 1) +
      mbqDt M rule iota1 D p.1 p.2.1 p.2.2.1 (p.2.2.2.1 + 1)) ≤
      3 * mbqVSum M rule iota1 D + mbqX M.hA hH2 rule iota1 D := by
    rw [← hsum_idx (fun h s a t => 3 / 2 * mbqWt M rule iota1 D h s a t + mbqDt M rule iota1 D h s a t)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [hdrift.1, hdrift.2]
  have hWD_nn : ∀ p ∈ idxSet, 0 ≤ 3 / 2 * mbqWt M rule iota1 D p.1 p.2.1 p.2.2.1 (p.2.2.2.1 + 1) +
      mbqDt M rule iota1 D p.1 p.2.1 p.2.2.1 (p.2.2.2.1 + 1) := fun p _ => by
    have h1 : 0 ≤ mbqWt M rule iota1 D p.1 p.2.1 p.2.2.1 (p.2.2.2.1 + 1) := by
      unfold mbqWt; exact Finset.sum_nonneg fun i hi =>
        mul_nonneg (le_of_lt (lemma_2_1_pos M.hH (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)) (Dist.var_nonneg _ _)
    have h2 : 0 ≤ mbqDt M rule iota1 D p.1 p.2.1 p.2.2.1 (p.2.2.2.1 + 1) := by
      unfold mbqDt; exact Finset.sum_nonneg fun i hi =>
        mul_nonneg (le_of_lt (lemma_2_1_pos M.hH (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)) (sq_nonneg _)
    linarith
  have hB_idx : mbqBtot M rule iota1 D ≤ 4 * ∑ p ∈ idxSet, Real.sqrt ((H : ℝ) * iota1 / ((p.2.2.2.1 + 1 : ℕ) : ℝ) *
      (3 / 2 * mbqWt M rule iota1 D p.1 p.2.1 p.2.2.1 (p.2.2.2.1 + 1) +
       mbqDt M rule iota1 D p.1 p.2.1 p.2.2.1 (p.2.2.2.1 + 1))) +
      75 * ∑ p ∈ idxSet, (H : ℝ) * iota1 / ((p.2.2.2.1 + 1 : ℕ) : ℝ) := by
    have h1 : mbqBtot M rule iota1 D = ∑ p ∈ idxSet, mbqBetaAt M rule iota1 D p.1 p.2.1 p.2.2.1 (p.2.2.2.1 + 1) :=
      hsum_idx (mbqBetaAt M rule iota1 D)
    rw [h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hle := hbeta_up p.1 p.2.1 p.2.2.1 (p.2.2.2.1 + 1)
      (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_filter.mp hp).2⟩)
    have h75 : 75 * ((H : ℝ) * iota1 / ((p.2.2.2.1 + 1 : ℕ) : ℝ)) =
        75 * (H : ℝ) * iota1 / ((p.2.2.2.1 + 1 : ℕ) : ℝ) := by ring
    linarith
  have hcs := cauchy_schwarz_sqrt idxSet
    (fun p => (H : ℝ) * iota1 / ((p.2.2.2.1 + 1 : ℕ) : ℝ))
    (fun p => 3 / 2 * mbqWt M rule iota1 D p.1 p.2.1 p.2.2.1 (p.2.2.2.1 + 1) +
      mbqDt M rule iota1 D p.1 p.2.1 p.2.2.1 (p.2.2.2.1 + 1))
    (fun _ _ => by positivity) hWD_nn
  have hsq_le : Real.sqrt ((∑ p ∈ idxSet, (H : ℝ) * iota1 / ((p.2.2.2.1 + 1 : ℕ) : ℝ)) *
      (∑ p ∈ idxSet, (3 / 2 * mbqWt M rule iota1 D p.1 p.2.1 p.2.2.1 (p.2.2.2.1 + 1) +
        mbqDt M rule iota1 D p.1 p.2.1 p.2.2.1 (p.2.2.2.1 + 1)))) ≤
      Real.sqrt (L * (3 * mbqVSum M rule iota1 D + mbqX M.hA hH2 rule iota1 D)) := by
    apply Real.sqrt_le_sqrt
    have hs1_nn : 0 ≤ ∑ p ∈ idxSet, (H : ℝ) * iota1 / ((p.2.2.2.1 + 1 : ℕ) : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hs2_nn : 0 ≤ ∑ p ∈ idxSet, (3 / 2 * mbqWt M rule iota1 D p.1 p.2.1 p.2.2.1 (p.2.2.2.1 + 1) +
        mbqDt M rule iota1 D p.1 p.2.1 p.2.2.1 (p.2.2.2.1 + 1)) := Finset.sum_nonneg hWD_nn
    exact mul_le_mul hharm_sum hWD_sum hs2_nn (by positivity)
  linarith

theorem theorem_3_4_phase1_unified {S A H K₀ : ℕ} (M : MDP S A H) (hH2 : 2 ≤ H) (hK0 : 1 ≤ K₀)
    (rule : CountRewardRule S A H) {iota1 : ℝ} (hiota : 1 ≤ iota1) {D : Fin K₀ → Traj S A H}
    (hD_supp : 0 < (rolloutDist M (mbqExplorer M.hA rule iota1 K₀)).pmf D)
    (hgood : mbqGoodEvent M rule iota1 D) :
    let L : ℝ := (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 2 * iota1 * (1 + Real.log (1 + (K₀ : ℝ)))
    ∑ k : Fin K₀, M.init.exp (clippedOptV M
        (fun h s a => rule.val h s a ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a))
        ⟨0, M.hH⟩) ≤
      5924 * L + 180 * mbqRtot M.hA rule iota1 D := by
  intro L
  have hiota_nn : 0 ≤ iota1 := by linarith
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := Nat.one_le_cast.mpr M.hS
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := Nat.one_le_cast.mpr M.hA
  have hH2r : (2 : ℝ) ≤ (H : ℝ) := Nat.ofNat_le_cast.mpr hH2
  have hLogK : (1 : ℝ) ≤ 1 + Real.log (1 + (K₀ : ℝ)) := by
    have h1 : (1 : ℝ) ≤ 1 + (K₀ : ℝ) := by
      have : (1 : ℝ) ≤ (K₀ : ℝ) := Nat.one_le_cast.mpr hK0; linarith
    linarith [Real.log_nonneg h1]
  have hSAH_le_L : (S : ℝ) * (A : ℝ) * (H : ℝ) ≤ L := by
    dsimp [L]
    have h1a : (1 : ℝ) ≤ (H : ℝ) * iota1 := by nlinarith
    have h1 : (1 : ℝ) ≤ (H : ℝ) * iota1 * (1 + Real.log (1 + (K₀ : ℝ))) := by nlinarith
    have h2 : (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 2 * iota1 * (1 + Real.log (1 + (K₀ : ℝ))) =
        ((S : ℝ) * (A : ℝ) * (H : ℝ)) * ((H : ℝ) * iota1 * (1 + Real.log (1 + (K₀ : ℝ)))) := by ring
    rw [h2]; nlinarith [show (0 : ℝ) < (S : ℝ) * (A : ℝ) * (H : ℝ) by positivity]
  have hiota_le_L : iota1 ≤ L := by
    dsimp [L]
    have h1a : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith
    have h1b : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 2 := by nlinarith
    have h1 : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 2 * (1 + Real.log (1 + (K₀ : ℝ))) := by nlinarith
    have h2 : (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 2 * iota1 * (1 + Real.log (1 + (K₀ : ℝ))) =
        iota1 * ((S : ℝ) * (A : ℝ) * (H : ℝ) ^ 2 * (1 + Real.log (1 + (K₀ : ℝ)))) := by ring
    rw [h2]; nlinarith
  have hD_greedy := thm_3_4_greedy M rule iota1 hD_supp
  have hstep1 := thm_3_4_step1_rec M rule hiota_nn hD_greedy
  have hX_le := thm_3_4_step1_unroll M hH2 rule hiota_nn hSAH_le_L hstep1
  have hV_le := thm_3_4_step2 M hH2 rule hiota hSAH_le_L hiota_le_L hgood hstep1
  have hB_le := thm_3_4_step3 M hH2 hK0 rule hiota hgood
  have hBtot_nn : 0 ≤ mbqBtot M rule iota1 D := Finset.sum_nonneg fun h _ => mbqBh_nonneg M rule hiota_nn D h
  have hRtot_nn : 0 ≤ mbqRtot M.hA rule iota1 D := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => rule.nonneg _ _ _ _
  have hsol := thm_3_4_self_bounding (by positivity) hRtot_nn hBtot_nn hX_le hV_le hB_le
  have hopt : ∑ k : Fin K₀, M.init.exp (clippedOptV M
      (fun h s a => rule.val h s a ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a)) ⟨0, M.hH⟩) ≤
      ∑ k : Fin K₀, M.init.exp ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).V ⟨0, M.hH⟩) :=
    Finset.sum_le_sum fun k _ => Dist.exp_mono _ fun s => lemma_3_2_optimism M rule hiota hgood k.1 (le_of_lt k.2) ⟨0, M.hH⟩ s
  have hPhi1_le_X : mbqPhi M.hA rule iota1 D ⟨0, M.hH⟩ ≤ mbqX M.hA hH2 rule iota1 D :=
    le_maxFin (show 0 < H - 1 by omega) (fun h : Fin (H - 1) => mbqPhi M.hA rule iota1 D ⟨h.1, by omega⟩) ⟨0, by omega⟩
  linarith [hgood.2.2.1, hsol.2]

-- Section 17: Corollaries 3.5 (Inverse-Count Coverage) and 3.6 (Clipped 0-1 Hitting Probability)

def smoothRule (S A H : ℕ) (lam2 : ℝ) (hlam : 0 < lam2) (hH : 1 ≤ H) : CountRewardRule S A H where
  val _ _ _ n := (1 / (H : ℝ)) * (lam2 / ((n : ℝ) + lam2))
  nonneg _ _ _ _ := by positivity
  le_one _ _ _ n := by
    have h1 : lam2 / ((n : ℝ) + lam2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
    have h2 : 1 / (H : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (Nat.one_le_cast.mpr hH)
    nlinarith [show (0 : ℝ) ≤ 1 / (H : ℝ) by positivity]
  antitone _ _ _ {n₁ n₂} h12 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_left (le_of_lt hlam) (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr h12])

lemma clippedOptV_eq_bellmanV_of_le_inv_H {S A H : ℕ} (M : MDP S A H)
    (r : Fin (H - 1) → Fin S → Fin A → ℝ)
    (hr0 : ∀ h s a, 0 ≤ r h s a) (hrH : ∀ h s a, r h s a ≤ 1 / (H : ℝ)) :
    let rew : Reward S A H := ⟨fun h s a => if hh : h.1 < H - 1 then r ⟨h.1, hh⟩ s a else 0,
      fun h s a => by dsimp only; split_ifs; exact hr0 _ _ _; exact le_refl 0,
      fun h s a => by
        dsimp only
        split_ifs
        · exact (hrH _ _ _).trans ((div_le_one (by have := M.hH; positivity)).mpr (Nat.one_le_cast.mpr M.hH))
        · norm_num⟩
    ∀ (h : Fin H) (s : Fin S), clippedOptV M r h s = bellmanV M rew h s := by
  intro rew
  have hH := M.hH
  have hind : ∀ d (hd : d < H) (s : Fin S),
      clippedOptV M r ⟨H - 1 - d, by omega⟩ s = bellmanV M rew ⟨H - 1 - d, by omega⟩ s ∧
      bellmanV M rew ⟨H - 1 - d, by omega⟩ s ≤ (d : ℝ) / (H : ℝ) := by
    intro d
    induction d with
    | zero =>
      intro hd s
      have hEq : (⟨H - 1 - 0, by omega⟩ : Fin H) = ⟨H - 1, by omega⟩ := rfl
      rw [hEq, clippedOptV_last, bellmanV_last]
      have hrew0 : ∀ a, rew.val ⟨H - 1, by omega⟩ s a = 0 := fun a => by
        dsimp only [rew]; rw [dif_neg (Nat.lt_irrefl _)]
      have hmax0 : maxFin M.hA (rew.val ⟨H - 1, by omega⟩ s) = 0 := by
        unfold maxFin; exact hrew0 _
      rw [hmax0]; simp
    | succ k ih =>
      intro hd s
      let h0 : Fin (H - 1) := ⟨H - 1 - (k + 1), by omega⟩
      have hnext : (⟨h0.1 + 1, by omega⟩ : Fin H) = ⟨H - 1 - k, by omega⟩ := Fin.ext (by dsimp [h0]; omega)
      rw [clippedOptV_step M r h0 s, bellmanV_step M rew h0 s]
      have hfn_eq : clippedOptV M r ⟨h0.1 + 1, by omega⟩ = bellmanV M rew ⟨h0.1 + 1, by omega⟩ :=
        funext fun s' => by rw [hnext]; exact (ih (by omega) s').1
      have hle_k : ∀ a : Fin A, r h0 s a + (M.trans h0 s a).exp (bellmanV M rew ⟨h0.1 + 1, by omega⟩) ≤
          ((k + 1 : ℕ) : ℝ) / (H : ℝ) := fun a => by
        have he : (M.trans h0 s a).exp (bellmanV M rew ⟨h0.1 + 1, by omega⟩) ≤ (k : ℝ) / (H : ℝ) :=
          Dist.exp_le_const _ fun s' => by rw [hnext]; exact (ih (by omega) s').2
        have hadd : 1 / (H : ℝ) + (k : ℝ) / (H : ℝ) = ((k + 1 : ℕ) : ℝ) / (H : ℝ) := by
          push_cast; rw [add_div]; ring
        linarith [hrH h0 s a]
      have hle_1 : ∀ a : Fin A, r h0 s a + (M.trans h0 s a).exp (bellmanV M rew ⟨h0.1 + 1, by omega⟩) ≤ 1 := fun a => by
        have h1 := hle_k a
        have h2 : ((k + 1 : ℕ) : ℝ) / (H : ℝ) ≤ 1 :=
          (div_le_one (by positivity)).mpr (Nat.cast_le.mpr (by omega))
        linarith
      constructor
      · rw [hfn_eq]
        congr 1; funext a
        rw [min_eq_right (hle_1 a)]
        have hrew : rew.val ⟨h0.1, by omega⟩ s a = r h0 s a := by
          dsimp only [rew]; rw [dif_pos h0.2]
        rw [hrew]
      · apply maxFin_le M.hA
        intro a
        have hrew : rew.val ⟨h0.1, by omega⟩ s a = r h0 s a := by
          dsimp only [rew]; rw [dif_pos h0.2]
        rw [hrew]
        exact hle_k a
  intro h s
  have hEq : (⟨H - 1 - (H - 1 - h.1), by omega⟩ : Fin H) = h := Fin.ext (by dsimp; omega)
  have := (hind (H - 1 - h.1) (by omega) s).1
  rwa [hEq] at this

theorem corollary_3_5_inverse_count_coverage {S A H K₀ : ℕ} (M : MDP S A H) (hH2 : 2 ≤ H) (hK0 : 1 ≤ K₀)
    {iota1 iota : ℝ} (hiota1 : 1 ≤ iota1) (hiota : iota1 ≤ iota)
    {D : Fin K₀ → Traj S A H}
    (hlam_pos : 0 < 100 * (H : ℝ) ^ 2 * iota)
    (hD_supp : 0 < (rolloutDist M (mbqExplorer M.hA (smoothRule S A H (100 * (H : ℝ) ^ 2 * iota) hlam_pos M.hH) iota1 K₀)).pmf D)
    (hgood : mbqGoodEvent M (smoothRule S A H (100 * (H : ℝ) ^ 2 * iota) hlam_pos M.hH) iota1 D)
    (π : HistPolicy S A H) :
    let rule := smoothRule S A H (100 * (H : ℝ) ^ 2 * iota) hlam_pos M.hH
    let lam2 := 100 * (H : ℝ) ^ 2 * iota
    ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        occupancy M π ⟨h.1, by omega⟩ s a / ((K₀ : ℝ) * mbqMixOcc M rule iota1 D h s a + lam2) ≤
      479 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ) := by
  intro rule lam2
  have hiota_nn : 0 ≤ iota1 := by linarith
  have hiota_ge1 : 1 ≤ iota := by linarith
  have hlam_ge1 : 1 ≤ lam2 := by dsimp [lam2]; have : (2 : ℝ) ≤ (H : ℝ) := Nat.ofNat_le_cast.mpr hH2; nlinarith
  let LogK : ℝ := 1 + Real.log (1 + (K₀ : ℝ))
  let stEnd := mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)
  -- Deterministic bound on R_tot
  have hRtot_le : mbqRtot M.hA rule iota1 D ≤ 100 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 2 * iota * LogK := by
    have hper : ∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A),
        (∑ k : Fin K₀, if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
          rule.val h s a ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a) else 0) ≤
        (1 / (H : ℝ)) * (lam2 * LogK) := by
      intro h s a
      let n := stEnd.count h s a
      have hn_le : n ≤ K₀ := by
        have hc := (mbq_basic_invariants M.hA M.hH rule hiota_nn D K₀ (le_refl K₀)).2.2.2.1 h s a
        change (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).count h s a ≤ K₀
        rw [hc]; calc _ ≤ (Finset.univ : Finset (Fin K₀)).card := Finset.card_filter_le _ _
          _ = K₀ := by simp
      have hbij := mbq_visit_sum_eq M.hA M.hH rule hiota_nn D h s a (le_refl n) (fun i _ => rule.val h s a (i - 1))
      have hL : (∑ k : Fin K₀, if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
          rule.val h s a ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a) else 0) =
          ∑ i ∈ Finset.Icc 1 n, rule.val h s a (i - 1) := by
        rw [← hbij]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hhit : (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a
        · have hcnt_lt : (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a < n := by
            have hstep : (mbqStateAt M.hA rule iota1 D (k.1 + 1) (Nat.succ_le_of_lt k.2)).count h s a =
                (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a + 1 := by
              rw [mbqStateAt_succ]; dsimp only [mbqStep]; rw [if_pos hhit]
            have hle := mbq_count_monotone M.hA rule iota1 D (Nat.succ_le_of_lt k.2) (le_refl K₀) h s a
            rw [hstep] at hle; exact hle
          rw [if_pos hhit, if_pos ⟨hhit.1, hhit.2, hcnt_lt⟩, Nat.add_sub_cancel]
        · rw [if_neg hhit, if_neg (fun h' => hhit ⟨h'.1, h'.2.1⟩)]
      rw [hL]
      have hrange : ∑ i ∈ Finset.Icc 1 n, rule.val h s a (i - 1) =
          (1 / (H : ℝ)) * ∑ j ∈ Finset.range n, lam2 / ((j : ℝ) + lam2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun i _ => i - 1)
          (fun i hi => Finset.mem_range.mpr (by dsimp only; rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩; omega))
          (fun i₁ hi₁ i₂ hi₂ heq => by
            dsimp only at heq
            rcases Finset.mem_Icc.mp hi₁ with ⟨h1a, _⟩
            rcases Finset.mem_Icc.mp hi₂ with ⟨h2a, _⟩; omega)
          (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, Nat.add_sub_cancel j 1⟩)
          (fun _ _ => rfl)
      rw [hrange]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc ∑ j ∈ Finset.range n, lam2 / ((j : ℝ) + lam2)
          ≤ 1 + lam2 * Real.log (1 + (n : ℝ) / lam2) := shifted_harmonic_sum_le hlam_ge1 n
        _ ≤ lam2 * (1 + Real.log (1 + (K₀ : ℝ))) := by
            have hdiv_le : (n : ℝ) / lam2 ≤ (K₀ : ℝ) := by
              rw [div_le_iff₀ hlam_pos]
              have : (n : ℝ) ≤ (K₀ : ℝ) := Nat.cast_le.mpr hn_le
              nlinarith
            have hlog_le : Real.log (1 + (n : ℝ) / lam2) ≤ Real.log (1 + (K₀ : ℝ)) :=
              Real.log_le_log (by positivity) (by linarith)
            nlinarith
    have hsplit_R : mbqRtot M.hA rule iota1 D = ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        ∑ k : Fin K₀, if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
          rule.val h s a ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a) else 0 := by
      unfold mbqRtot
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Fintype.sum_prod_type (f := fun p : Fin S × Fin A => ∑ k : Fin K₀,
        if (D k ⟨h.1, by omega⟩).1 = p.1 ∧ (D k ⟨h.1, by omega⟩).2 = p.2 then
          rule.val h p.1 p.2 ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h p.1 p.2) else 0)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (D k ⟨h.1, by omega⟩)]
      · simp
      · intro p _ hne
        have : ¬ ((D k ⟨h.1, by omega⟩).1 = p.1 ∧ (D k ⟨h.1, by omega⟩).2 = p.2) :=
          fun ⟨h1, h2⟩ => hne (Prod.ext h1.symm h2.symm)
        rw [if_neg this]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [hsplit_R]
    calc _ ≤ ∑ _h : Fin (H - 1), ∑ _s : Fin S, ∑ _a : Fin A, ((1 / (H : ℝ)) * (lam2 * LogK)) :=
          Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => hper h s a
      _ = ((H - 1 : ℕ) : ℝ) * (S : ℝ) * (A : ℝ) * ((1 / (H : ℝ)) * (lam2 * LogK)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 100 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 2 * iota * LogK := by
          have hHm : ((H - 1 : ℕ) : ℝ) * (1 / (H : ℝ)) ≤ 1 := by
            rw [mul_one_div, div_le_one (by have := M.hH; positivity)]
            exact Nat.cast_le.mpr (Nat.sub_le H 1)
          have hLog_nn : 0 ≤ LogK := by
            dsimp [LogK]
            have h1 : (1 : ℝ) ≤ 1 + (K₀ : ℝ) := by have : (1 : ℝ) ≤ (K₀ : ℝ) := Nat.one_le_cast.mpr hK0; linarith
            linarith [Real.log_nonneg h1]
          have hfac : 0 ≤ (S : ℝ) * (A : ℝ) * (lam2 * LogK) := by positivity
          have hrew : ((H - 1 : ℕ) : ℝ) * (S : ℝ) * (A : ℝ) * ((1 / (H : ℝ)) * (lam2 * LogK)) =
              (((H - 1 : ℕ) : ℝ) * (1 / (H : ℝ))) * ((S : ℝ) * (A : ℝ) * (lam2 * LogK)) := by ring
          rw [hrew]
          have h1 : (((H - 1 : ℕ) : ℝ) * (1 / (H : ℝ))) * ((S : ℝ) * (A : ℝ) * (lam2 * LogK)) ≤
              (S : ℝ) * (A : ℝ) * (lam2 * LogK) := by nlinarith
          have h2 : (S : ℝ) * (A : ℝ) * (lam2 * LogK) = 100 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 2 * iota * LogK := by
            dsimp [lam2]; ring
          linarith
  have hthm := theorem_3_4_phase1_unified M hH2 hK0 rule hiota1 hD_supp hgood
  -- Clipping never activates for smoothRule, so E_μ[W_1^(k)*] ≥ V_{r^(k)}^π ≥ V_{r^(K0+1)}^π
  let rEnd := countRewardAt rule stEnd.count
  have hV_le_W : ∀ k : Fin K₀, policyValue M rEnd π ≤
      M.init.exp (clippedOptV M (fun h s a => rule.val h s a
        ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a)) ⟨0, M.hH⟩) := by
    intro k
    have hmono : ∀ h s a, rule.val h s a (stEnd.count h s a) ≤
        rule.val h s a ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a) :=
      fun h s a => rule.antitone h s a (mbq_count_monotone M.hA rule iota1 D (le_of_lt k.2) (le_refl K₀) h s a)
    have hclip_eq := clippedOptV_eq_bellmanV_of_le_inv_H M (fun h s a => rule.val h s a (stEnd.count h s a))
      (fun _ _ _ => rule.nonneg _ _ _ _)
      (fun h s a => by
        dsimp only [rule, smoothRule]
        have h1 : lam2 / ((stEnd.count h s a : ℝ) + lam2) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith [show (0 : ℝ) ≤ (stEnd.count h s a : ℝ) by positivity])
        nlinarith [show (0 : ℝ) ≤ 1 / (H : ℝ) by positivity])
    have hopt_eq : M.init.exp (clippedOptV M (fun h s a => rule.val h s a (stEnd.count h s a)) ⟨0, M.hH⟩) =
        optValue M rEnd := by
      rw [optValue, policyValue_detPolicy_eq_init_exp]
      congr 1; funext s
      rw [bellmanOptPolicy_detPolicyV_eq]
      exact hclip_eq ⟨0, M.hH⟩ s
    calc policyValue M rEnd π
        ≤ optValue M rEnd := policyValue_le_bellmanOpt M rEnd π
      _ = M.init.exp (clippedOptV M (fun h s a => rule.val h s a (stEnd.count h s a)) ⟨0, M.hH⟩) := hopt_eq.symm
      _ ≤ M.init.exp (clippedOptV M (fun h s a => rule.val h s a
            ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a)) ⟨0, M.hH⟩) :=
          Dist.exp_mono _ fun s => clippedOptV_mono M hmono ⟨0, M.hH⟩ s
  have hK0_V_le : (K₀ : ℝ) * policyValue M rEnd π ≤ 23924 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 2 * iota * LogK := by
    have h1 : (K₀ : ℝ) * policyValue M rEnd π ≤ ∑ k : Fin K₀,
        M.init.exp (clippedOptV M (fun h s a => rule.val h s a
          ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a)) ⟨0, M.hH⟩) := by
      calc (K₀ : ℝ) * policyValue M rEnd π
          = ∑ _k : Fin K₀, policyValue M rEnd π := by simp [nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun k _ => hV_le_W k
    have hL_le : (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 2 * iota1 * LogK ≤
        (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 2 * iota * LogK := by
      have hLog_nn : 0 ≤ LogK := by
        dsimp [LogK]
        have h1 : (1 : ℝ) ≤ 1 + (K₀ : ℝ) := by have : (1 : ℝ) ≤ (K₀ : ℝ) := Nat.one_le_cast.mpr hK0; linarith
        linarith [Real.log_nonneg h1]
      nlinarith [show (0 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 2 * LogK by positivity]
    linarith
  -- Relate policyValue M rEnd π to ∑ d_h^π / (K₀ d_h^{π_exp} + lam2)
  set S_occ := ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
      occupancy M π ⟨h.1, by omega⟩ s a / ((K₀ : ℝ) * mbqMixOcc M rule iota1 D h s a + lam2)
  have hV_ge : (lam2 / (2 * (H : ℝ))) * S_occ ≤ policyValue M rEnd π := by
    dsimp only [S_occ]
    rw [policyValue_eq_sum_occupancy]
    have hsplitH : ∑ h : Fin H, ∑ s : Fin S, ∑ a : Fin A, occupancy M π h s a * rEnd.val h s a =
        ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
          occupancy M π ⟨h.1, by omega⟩ s a * ((1 / (H : ℝ)) * (lam2 / ((stEnd.count h s a : ℝ) + lam2))) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨H - 1, by omega⟩ : Fin H))]
      have hlast0 : ∑ s : Fin S, ∑ a : Fin A, occupancy M π ⟨H - 1, by omega⟩ s a * rEnd.val ⟨H - 1, by omega⟩ s a = 0 := by
        refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun a _ => ?_
        dsimp only [rEnd, countRewardAt]; rw [dif_neg (Nat.lt_irrefl _), mul_zero]
      rw [hlast0, zero_add]
      refine Finset.sum_bij (fun h hh => ⟨h.1, by have := Fin.val_ne_of_ne (Finset.mem_erase.mp hh).1; dsimp at this; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun h _ => ⟨⟨h.1, by omega⟩, Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩, Fin.ext rfl⟩)
        (fun h hh => by
          have hlt : h.1 < H - 1 := by have := Fin.val_ne_of_ne (Finset.mem_erase.mp hh).1; dsimp at this; omega
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
          dsimp only [rEnd, countRewardAt, rule, smoothRule]
          rw [dif_pos hlt])
    rw [hsplitH, Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
    have hcnt := hgood.2.2.2 h s a
    have h2iota : 2 * iota1 ≤ lam2 := by
      dsimp [lam2]
      have hH2r : (2 : ℝ) ≤ (H : ℝ) := Nat.ofNat_le_cast.mpr hH2
      have hHsq : (4 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hden_le : (stEnd.count h s a : ℝ) + lam2 ≤ 2 * ((K₀ : ℝ) * mbqMixOcc M rule iota1 D h s a + lam2) := by
      dsimp only [stEnd, rule, lam2] at hcnt h2iota ⊢
      linarith
    have hmix_nn : 0 ≤ mbqMixOcc M rule iota1 D h s a := by
      unfold mbqMixOcc
      exact div_nonneg (Finset.sum_nonneg fun _ _ => occupancy_nonneg _ _ _ _ _) (by positivity)
    have hden1_pos : 0 < (stEnd.count h s a : ℝ) + lam2 := by positivity
    have hden2_pos : 0 < (K₀ : ℝ) * mbqMixOcc M rule iota1 D h s a + lam2 := by positivity
    have hinv_le : 1 / (2 * ((K₀ : ℝ) * mbqMixOcc M rule iota1 D h s a + lam2)) ≤
        1 / ((stEnd.count h s a : ℝ) + lam2) := one_div_le_one_div_of_le hden1_pos hden_le
    have hrew1 : lam2 / (2 * (H : ℝ)) * (occupancy M π ⟨h.1, by omega⟩ s a / ((K₀ : ℝ) * mbqMixOcc M rule iota1 D h s a + lam2)) =
        occupancy M π ⟨h.1, by omega⟩ s a * (lam2 / (H : ℝ)) * (1 / (2 * ((K₀ : ℝ) * mbqMixOcc M rule iota1 D h s a + lam2))) := by
      have hHne : (H : ℝ) ≠ 0 := by positivity
      have hdne : (K₀ : ℝ) * mbqMixOcc M rule iota1 D h s a + lam2 ≠ 0 := ne_of_gt hden2_pos
      field_simp [hHne, hdne]
    have hrew2 : occupancy M π ⟨h.1, by omega⟩ s a * (1 / (H : ℝ) * (lam2 / ((stEnd.count h s a : ℝ) + lam2))) =
        occupancy M π ⟨h.1, by omega⟩ s a * (lam2 / (H : ℝ)) * (1 / ((stEnd.count h s a : ℝ) + lam2)) := by
      ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (occupancy_nonneg _ _ _ _ _) (by positivity))
  have hK0_pos : (0 : ℝ) < (K₀ : ℝ) := by positivity
  have hfac_pos : 0 < (K₀ : ℝ) * (lam2 / (2 * (H : ℝ))) := by positivity
  have hcomb : (K₀ : ℝ) * (lam2 / (2 * (H : ℝ))) * S_occ ≤
      23924 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 2 * iota * LogK := by
    have := mul_le_mul_of_nonneg_left hV_ge (le_of_lt hK0_pos)
    linarith
  have hfinal_eq : 23924 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 2 * iota * LogK / ((K₀ : ℝ) * (lam2 / (2 * (H : ℝ)))) =
      (47848 / 100 : ℝ) * (S : ℝ) * (A : ℝ) * (H : ℝ) * LogK / (K₀ : ℝ) := by
    dsimp [lam2]
    have hHne : (H : ℝ) ≠ 0 := by positivity
    have hione : iota ≠ 0 := by positivity
    have hKne : (K₀ : ℝ) ≠ 0 := by positivity
    field_simp [hHne, hione, hKne]; ring
  have hdiv := (le_div_iff₀' hfac_pos).mpr hcomb
  rw [hfinal_eq] at hdiv
  have hLog_nn : 0 ≤ LogK := by
    dsimp [LogK]
    have h1 : (1 : ℝ) ≤ 1 + (K₀ : ℝ) := by have : (1 : ℝ) ≤ (K₀ : ℝ) := Nat.one_le_cast.mpr hK0; linarith
    linarith [Real.log_nonneg h1]
  have h479 : (47848 / 100 : ℝ) * (S : ℝ) * (A : ℝ) * (H : ℝ) * LogK / (K₀ : ℝ) ≤
      479 * (S : ℝ) * (A : ℝ) * (H : ℝ) * LogK / (K₀ : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hK0_pos)
    have hfac_nn : 0 ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) * LogK := by positivity
    calc (47848 / 100 : ℝ) * (S : ℝ) * (A : ℝ) * (H : ℝ) * LogK
        = (47848 / 100 : ℝ) * ((S : ℝ) * (A : ℝ) * (H : ℝ) * LogK) := by ring
      _ ≤ 479 * ((S : ℝ) * (A : ℝ) * (H : ℝ) * LogK) := mul_le_mul_of_nonneg_right (by norm_num) hfac_nn
      _ = 479 * (S : ℝ) * (A : ℝ) * (H : ℝ) * LogK := by ring
  exact hdiv.trans h479

-- Corollary 3.6: Clipped 0-1 Indicator Hitting-Probability Control

def indicatorRule (S A H : ℕ) (Lam' : ℝ) : CountRewardRule S A H where
  val _ _ _ n := if (n : ℝ) < Lam' then 1 else 0
  nonneg _ _ _ _ := by split_ifs <;> norm_num
  le_one _ _ _ _ := by split_ifs <;> norm_num
  antitone _ _ _ {n₁ n₂} h12 := by
    have hcast : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr h12
    split_ifs <;> linarith

lemma hit_prob_le_clippedOptV {S A H : ℕ} (M : MDP S A H) (π : HistPolicy S A H)
    (B : Fin (H - 1) → Fin S → Fin A → Prop) [∀ h s a, Decidable (B h s a)] :
    let rInd : Fin (H - 1) → Fin S → Fin A → ℝ := fun h s a => if B h s a then 1 else 0
    (trajDist M π).prob (fun τ => ∃ h : Fin (H - 1), B h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2) ≤
      M.init.exp (clippedOptV M rInd ⟨0, M.hH⟩) := by
  intro rInd
  have hH := M.hH
  have hr_nn : ∀ h s a, 0 ≤ rInd h s a := fun h s a => by dsimp [rInd]; split_ifs <;> norm_num
  have hr_le1 : ∀ h s a, rInd h s a ≤ 1 := fun h s a => by dsimp [rInd]; split_ifs <;> norm_num
  have hind : ∀ (d : ℕ) (hd : d < H)
      (g : (Fin (H - 1 - d) → Fin S × Fin A) → ℝ), (∀ pre, 0 ≤ g pre) →
      (trajDist M π).exp (fun τ =>
        g (fun i => τ ⟨i.1, by omega⟩) *
        (if ∃ h : Fin (H - 1), H - 1 - d ≤ h.1 ∧ B h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2 then 1 else 0)) ≤
      (trajDist M π).exp (fun τ =>
        g (fun i => τ ⟨i.1, by omega⟩) *
        clippedOptV M rInd ⟨H - 1 - d, by omega⟩ (τ ⟨H - 1 - d, by omega⟩).1) := by
    intro d
    induction d with
    | zero =>
      intro hd g hg
      have hEq : (⟨H - 1 - 0, by omega⟩ : Fin H) = ⟨H - 1, by omega⟩ := rfl
      simp only [hEq, clippedOptV_last]
      apply (trajDist M π).exp_mono
      intro τ
      have hno' : ¬ ∃ h : Fin (H - 1), H - 1 - 0 ≤ h.1 ∧ B h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2 := by
        rintro ⟨h, hge, _⟩; omega
      rw [if_neg hno', mul_zero]
    | succ k ih =>
      intro hd g hg
      let h0 : Fin (H - 1) := ⟨H - 1 - (k + 1), by omega⟩
      have hnext : (⟨h0.1 + 1, by omega⟩ : Fin H) = ⟨H - 1 - k, by omega⟩ := Fin.ext (by dsimp [h0]; omega)
      have hlen : h0.1 + 1 = H - 1 - k := by dsimp [h0]; omega
      let g' : (Fin (H - 1 - k) → Fin S × Fin A) → ℝ := fun pre =>
        g (fun i => pre ⟨i.1, by omega⟩) *
          (if B h0 (pre ⟨h0.1, by omega⟩).1 (pre ⟨h0.1, by omega⟩).2 then 0 else 1)
      have hg' : ∀ pre, 0 ≤ g' pre := fun pre =>
        mul_nonneg (hg _) (by split_ifs <;> norm_num)
      have hdecomp : (fun τ : Traj S A H =>
          g (fun i => τ ⟨i.1, by omega⟩) *
          (if ∃ h : Fin (H - 1), H - 1 - (k + 1) ≤ h.1 ∧ B h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2 then 1 else 0)) =
          fun τ =>
            g (fun i => τ ⟨i.1, by omega⟩) * (if B h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2 then 1 else 0) +
            g' (fun i => τ ⟨i.1, by omega⟩) *
              (if ∃ h : Fin (H - 1), H - 1 - k ≤ h.1 ∧ B h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2 then 1 else 0) := by
        funext τ
        dsimp only [g']
        by_cases hB0 : B h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2
        · have hex : ∃ h : Fin (H - 1), H - 1 - (k + 1) ≤ h.1 ∧ B h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2 :=
            ⟨h0, le_refl _, hB0⟩
          rw [if_pos hex, if_pos hB0, if_pos hB0]; ring
        · rw [if_neg hB0, if_neg hB0]
          have hiff : (∃ h : Fin (H - 1), H - 1 - (k + 1) ≤ h.1 ∧ B h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2) ↔
              (∃ h : Fin (H - 1), H - 1 - k ≤ h.1 ∧ B h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2) := by
            constructor
            · rintro ⟨h, hge, hBh⟩
              by_cases heq : h.1 = h0.1
              · have hheq : h = h0 := Fin.ext heq; subst hheq; exact absurd hBh hB0
              · exact ⟨h, by dsimp [h0] at heq; omega, hBh⟩
            · rintro ⟨h, hge, hBh⟩; exact ⟨h, by omega, hBh⟩
          by_cases hex : ∃ h : Fin (H - 1), H - 1 - k ≤ h.1 ∧ B h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2
          · rw [if_pos (hiff.mpr hex), if_pos hex]; ring
          · rw [if_neg (fun h => hex (hiff.mp h)), if_neg hex]; ring
      rw [hdecomp, (trajDist M π).exp_add]
      have hih := ih (by omega) g' hg'
      have hstep := trajDist_prefix_step_exp M π h0
        (fun pre s' => g' (fun i => pre ⟨i.1, by omega⟩) * clippedOptV M rInd ⟨h0.1 + 1, by omega⟩ s')
      have hstep' : (trajDist M π).exp (fun τ =>
          g' (fun i => τ ⟨i.1, by omega⟩) * clippedOptV M rInd ⟨H - 1 - k, by omega⟩ (τ ⟨H - 1 - k, by omega⟩).1) =
          (trajDist M π).exp (fun τ =>
            g' (fun i => τ ⟨i.1, by omega⟩) *
              (M.trans h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2).exp
                (clippedOptV M rInd ⟨h0.1 + 1, by omega⟩)) := by
        rw [← hnext]
        calc (trajDist M π).exp (fun τ =>
              g' (fun i => τ ⟨i.1, by omega⟩) * clippedOptV M rInd ⟨h0.1 + 1, by omega⟩ (τ ⟨h0.1 + 1, by omega⟩).1)
            = (trajDist M π).exp (fun τ =>
                (M.trans h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2).exp
                  (fun s' => g' (fun i => τ ⟨i.1, by omega⟩) * clippedOptV M rInd ⟨h0.1 + 1, by omega⟩ s')) := hstep
          _ = _ := by
              congr 1; funext τ; exact Dist.exp_const_mul _ _ _
      have h2 : (trajDist M π).exp (fun τ =>
            g (fun i => τ ⟨i.1, by omega⟩) * (if B h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2 then 1 else 0)) +
          (trajDist M π).exp (fun τ =>
            g' (fun i => τ ⟨i.1, by omega⟩) *
              (M.trans h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2).exp
                (clippedOptV M rInd ⟨h0.1 + 1, by omega⟩)) ≤
          (trajDist M π).exp (fun τ =>
            g (fun i => τ ⟨i.1, by omega⟩) *
              clippedOptV M rInd ⟨H - 1 - (k + 1), by omega⟩ (τ ⟨H - 1 - (k + 1), by omega⟩).1) := by
        rw [← (trajDist M π).exp_add]
        apply (trajDist M π).exp_mono
        intro τ
        have hEqh0 : (⟨H - 1 - (k + 1), by omega⟩ : Fin H) = ⟨h0.1, by omega⟩ := rfl
        rw [hEqh0, clippedOptV_step M rInd h0]
        have hWb := clippedOptV_bounds M rInd hr_nn ⟨h0.1 + 1, by omega⟩
        have hp0 : 0 ≤ (M.trans h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2).exp
            (clippedOptV M rInd ⟨h0.1 + 1, by omega⟩) :=
          Dist.exp_nonneg _ fun s' => (hWb s').1
        have hp1 : (M.trans h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2).exp
            (clippedOptV M rInd ⟨h0.1 + 1, by omega⟩) ≤ 1 :=
          Dist.exp_le_const _ fun s' => (hWb s').2
        have hmin_eq : (if B h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2 then 1 else 0) +
            (if B h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2 then 0 else 1) *
              (M.trans h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2).exp
                (clippedOptV M rInd ⟨h0.1 + 1, by omega⟩) =
            min 1 (rInd h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2 +
              (M.trans h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2).exp
                (clippedOptV M rInd ⟨h0.1 + 1, by omega⟩)) := by
          have hr0 : rInd h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2 =
              if B h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2 then 1 else 0 := rfl
          rw [hr0]
          by_cases hB0 : B h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2
          · rw [if_pos hB0, if_pos hB0, zero_mul, add_zero, min_eq_left (by linarith)]
          · rw [if_neg hB0, if_neg hB0, one_mul, zero_add, min_eq_right hp1]
        have hle_max : min 1 (rInd h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2 +
            (M.trans h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2).exp
              (clippedOptV M rInd ⟨h0.1 + 1, by omega⟩)) ≤
            maxFin M.hA (fun a => min 1 (rInd h0 (τ ⟨h0.1, by omega⟩).1 a +
              (M.trans h0 (τ ⟨h0.1, by omega⟩).1 a).exp (clippedOptV M rInd ⟨h0.1 + 1, by omega⟩))) :=
          le_maxFin M.hA (fun a => min 1 (rInd h0 (τ ⟨h0.1, by omega⟩).1 a +
            (M.trans h0 (τ ⟨h0.1, by omega⟩).1 a).exp (clippedOptV M rInd ⟨h0.1 + 1, by omega⟩)))
            (τ ⟨h0.1, by omega⟩).2
        have hrew : g (fun i => τ ⟨i.1, by omega⟩) * (if B h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2 then 1 else 0) +
            g' (fun i => τ ⟨i.1, by omega⟩) *
              (M.trans h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2).exp
                (clippedOptV M rInd ⟨h0.1 + 1, by omega⟩) =
            g (fun i => τ ⟨i.1, by omega⟩) *
              ((if B h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2 then 1 else 0) +
                (if B h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2 then 0 else 1) *
                  (M.trans h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2).exp
                    (clippedOptV M rInd ⟨h0.1 + 1, by omega⟩)) := by
          dsimp only [g']; ring
        rw [hrew, hmin_eq]
        exact mul_le_mul_of_nonneg_left hle_max (hg _)
      linarith
  have h0 := hind (H - 1) (by omega) (fun _ => 1) (fun _ => zero_le_one)
  have hEq0 : (⟨H - 1 - (H - 1), by omega⟩ : Fin H) = ⟨0, M.hH⟩ := Fin.ext (by dsimp; omega)
  rw [hEq0] at h0
  have hprob_eq : (trajDist M π).prob (fun τ => ∃ h : Fin (H - 1), B h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2) =
      (trajDist M π).exp (fun τ => (1 : ℝ) *
        (if ∃ h : Fin (H - 1), H - 1 - (H - 1) ≤ h.1 ∧ B h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2 then 1 else 0)) := by
    classical
    rw [Dist.prob_eq_exp_indicator]
    congr 1; funext τ
    have hiff : (∃ h : Fin (H - 1), B h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2) ↔
        (∃ h : Fin (H - 1), H - 1 - (H - 1) ≤ h.1 ∧ B h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2) := by
      simp
    by_cases hE : ∃ h : Fin (H - 1), B h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2
    · rw [if_pos hE, if_pos (hiff.mp hE), one_mul]
    · rw [if_neg hE, if_neg (fun h => hE (hiff.mpr h)), one_mul]
  have hinit : (trajDist M π).exp (fun τ => (1 : ℝ) * clippedOptV M rInd ⟨0, M.hH⟩ (τ ⟨0, M.hH⟩).1) =
      M.init.exp (clippedOptV M rInd ⟨0, M.hH⟩) := by
    simp_rw [one_mul]
    have hm := trajPrefix_marginal M π 1 H M.hH (le_refl H)
      (fun τ => clippedOptV M rInd ⟨0, M.hH⟩ (τ ⟨0, by omega⟩).1)
    have hst := trajPrefixPMF_sum_step M π 0 M.hH (fun _ sa => clippedOptV M rInd ⟨0, M.hH⟩ sa.1)
    simp only [↓reduceDIte, trajPrefixPMF, one_mul, Dist.exp_const] at hst
    have hsum1 : ∑ _pre : Fin 0 → Fin S × Fin A, M.init.exp (clippedOptV M rInd ⟨0, M.hH⟩) =
        M.init.exp (clippedOptV M rInd ⟨0, M.hH⟩) := by simp
    rw [hsum1] at hst
    exact hm.trans (by simpa [trajPrefixDist, Dist.exp] using hst)
  rw [hprob_eq, ← hinit]
  exact h0

theorem corollary_3_6_hitting_probability {S A H K₀ : ℕ} (M : MDP S A H)
    (hH2 : 2 ≤ H) (hK0 : 1 ≤ K₀) {iota1 iota Lam : ℝ}
    (hiota1 : 1 ≤ iota1) (hiota : iota1 ≤ iota) (hLam : 100 * (H : ℝ) * iota ≤ Lam)
    {D : Fin K₀ → Traj S A H}
    (hD_supp : 0 < (rolloutDist M (mbqExplorer M.hA (indicatorRule S A H (6 * Lam)) iota1 K₀)).pmf D)
    (hgood : mbqGoodEvent M (indicatorRule S A H (6 * Lam)) iota1 D)
    (π : HistPolicy S A H) :
    let rule := indicatorRule S A H (6 * Lam)
    (trajDist M π).prob (fun τ =>
        ∃ h : Fin (H - 1), (K₀ : ℝ) * mbqMixOcc M rule iota1 D h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2 < 2 * Lam) ≤
      1140 * Lam * (S : ℝ) * (A : ℝ) * (H : ℝ) * (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ) := by
  intro rule
  have hS := M.hS; have hA := M.hA; have hH := M.hH
  let Lam' := 6 * Lam
  have hiota_pos : 0 < iota := by linarith
  have hiota1_nn : 0 ≤ iota1 := by linarith
  have hLam_pos : 0 < Lam := by
    have : (1 : ℝ) ≤ (H : ℝ) := Nat.one_le_cast.mpr hH; nlinarith
  have hLam'_pos : 0 < Lam' := by dsimp [Lam']; positivity
  set LogK := 1 + Real.log (1 + (K₀ : ℝ))
  have hLogK_ge1 : 1 ≤ LogK := by
    dsimp [LogK]
    have h1 : (1 : ℝ) ≤ 1 + (K₀ : ℝ) := by
      have : (0 : ℝ) ≤ (K₀ : ℝ) := Nat.cast_nonneg _; linarith
    linarith [Real.log_nonneg h1]
  let stEnd := mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)
  -- Deterministic Rtot bound: each (h, s, a) gets reward 1 on at most ⌈Lam'⌉ ≤ Lam' + 1 visits
  have hRtot : mbqRtot M.hA rule iota1 D ≤ 6 * Lam * (S : ℝ) * (A : ℝ) * (H : ℝ) := by
    have hper : ∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A),
        (∑ k : Fin K₀, if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
          rule.val h s a ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a) else 0) ≤
        Lam' + 1 := by
      intro h s a
      let n := stEnd.count h s a
      have hbij := mbq_visit_sum_eq M.hA M.hH rule hiota1_nn D h s a (le_refl n) (fun i _ => rule.val h s a (i - 1))
      have hL : (∑ k : Fin K₀, if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
          rule.val h s a ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a) else 0) =
          ∑ i ∈ Finset.Icc 1 n, rule.val h s a (i - 1) := by
        rw [← hbij]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hhit : (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a
        · have hcnt_lt : (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a < n := by
            have hstep : (mbqStateAt M.hA rule iota1 D (k.1 + 1) (Nat.succ_le_of_lt k.2)).count h s a =
                (mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a + 1 := by
              rw [mbqStateAt_succ]; dsimp only [mbqStep]; rw [if_pos hhit]
            have hle := mbq_count_monotone M.hA rule iota1 D (Nat.succ_le_of_lt k.2) (le_refl K₀) h s a
            rw [hstep] at hle; exact hle
          rw [if_pos hhit, if_pos ⟨hhit.1, hhit.2, hcnt_lt⟩, Nat.add_sub_cancel]
        · rw [if_neg hhit, if_neg (fun h' => hhit ⟨h'.1, h'.2.1⟩)]
      rw [hL]
      let N := Nat.ceil Lam'
      have hsub : (Finset.Icc 1 n).filter (fun i => ((i - 1 : ℕ) : ℝ) < Lam') ⊆ Finset.Icc 1 N := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hi1, hlt⟩
        have hi_pos : 1 ≤ i := (Finset.mem_Icc.mp hi1).1
        have hi_le : i ≤ N := by have : i - 1 < N := Nat.lt_ceil.mpr hlt; omega
        exact Finset.mem_Icc.mpr ⟨hi_pos, hi_le⟩
      have hcard : ((Finset.Icc 1 n).filter (fun i => ((i - 1 : ℕ) : ℝ) < Lam')).card ≤ N := by
        calc _ ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
          _ = N := by rw [Nat.card_Icc]; omega
      have hsum_card : ∑ i ∈ Finset.Icc 1 n, rule.val h s a (i - 1) =
          (((Finset.Icc 1 n).filter (fun i => ((i - 1 : ℕ) : ℝ) < Lam')).card : ℝ) := by
        dsimp only [rule, indicatorRule, Lam']
        rw [Finset.sum_boole]
      rw [hsum_card]
      have hN_le : (N : ℝ) ≤ Lam' + 1 := by
        have := Nat.ceil_lt_add_one (le_of_lt hLam'_pos); linarith
      exact (Nat.cast_le.mpr hcard).trans hN_le
    have hsplit_R : mbqRtot M.hA rule iota1 D = ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        ∑ k : Fin K₀, if (D k ⟨h.1, by omega⟩).1 = s ∧ (D k ⟨h.1, by omega⟩).2 = a then
          rule.val h s a ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a) else 0 := by
      unfold mbqRtot
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Fintype.sum_prod_type (f := fun p : Fin S × Fin A => ∑ k : Fin K₀,
        if (D k ⟨h.1, by omega⟩).1 = p.1 ∧ (D k ⟨h.1, by omega⟩).2 = p.2 then
          rule.val h p.1 p.2 ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h p.1 p.2) else 0)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (D k ⟨h.1, by omega⟩)]
      · simp
      · intro p _ hne
        have : ¬ ((D k ⟨h.1, by omega⟩).1 = p.1 ∧ (D k ⟨h.1, by omega⟩).2 = p.2) :=
          fun ⟨h1, h2⟩ => hne (Prod.ext h1.symm h2.symm)
        rw [if_neg this]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [hsplit_R]
    calc _ ≤ ∑ _h : Fin (H - 1), ∑ _s : Fin S, ∑ _a : Fin A, (Lam' + 1) :=
          Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => hper h s a
      _ = ((H - 1 : ℕ) : ℝ) * (S : ℝ) * (A : ℝ) * (Lam' + 1) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 6 * Lam * (S : ℝ) * (A : ℝ) * (H : ℝ) := by
          have hHcast : ((H - 1 : ℕ) : ℝ) = (H : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ H), Nat.cast_one]
          rw [hHcast]
          have hH_le_Lam' : (H : ℝ) - 1 ≤ Lam' := by
            dsimp [Lam']
            have : (1 : ℝ) ≤ (H : ℝ) := Nat.one_le_cast.mpr hH
            nlinarith
          have hkey : ((H : ℝ) - 1) * (Lam' + 1) ≤ (H : ℝ) * Lam' := by nlinarith
          dsimp [Lam'] at hkey ⊢
          nlinarith [show (0 : ℝ) ≤ (S : ℝ) * (A : ℝ) by positivity]
  have hthm := theorem_3_4_phase1_unified M hH2 hK0 rule hiota1 hD_supp hgood
  -- On E_MBQ, B(Lam) ⊆ S_{K0+1} := {n < 6 * Lam}
  classical
  let B : Fin (H - 1) → Fin S → Fin A → Prop := fun h s a =>
    (K₀ : ℝ) * mbqMixOcc M rule iota1 D h s a < 2 * Lam
  let S_end : Fin (H - 1) → Fin S → Fin A → Prop := fun h s a =>
    (stEnd.count h s a : ℝ) < Lam'
  have hB_sub : ∀ h s a, B h s a → S_end h s a := by
    intro h s a hB
    have hcnt := hgood.2.2.2 h s a
    have h2iota : 2 * iota1 < 2 * Lam := by
      have : (2 : ℝ) ≤ (H : ℝ) := Nat.ofNat_le_cast.mpr hH2
      nlinarith
    dsimp only [B, S_end, Lam', stEnd] at hB ⊢
    linarith
  have hprob_mono : (trajDist M π).prob (fun τ => ∃ h : Fin (H - 1), B h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2) ≤
      (trajDist M π).prob (fun τ => ∃ h : Fin (H - 1), S_end h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2) :=
    (trajDist M π).prob_mono fun τ ⟨h, hB⟩ => ⟨h, hB_sub h _ _ hB⟩
  have hhit := hit_prob_le_clippedOptV M π S_end
  have hrEnd_eq : (fun h s a => if S_end h s a then (1 : ℝ) else 0) =
      (fun h s a => rule.val h s a (stEnd.count h s a)) := rfl
  rw [hrEnd_eq] at hhit
  have hK0_W_le : (K₀ : ℝ) * M.init.exp (clippedOptV M (fun h s a => rule.val h s a (stEnd.count h s a)) ⟨0, M.hH⟩) ≤
      ∑ k : Fin K₀, M.init.exp (clippedOptV M (fun h s a => rule.val h s a
        ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a)) ⟨0, M.hH⟩) := by
    calc (K₀ : ℝ) * M.init.exp (clippedOptV M (fun h s a => rule.val h s a (stEnd.count h s a)) ⟨0, M.hH⟩)
        = ∑ _k : Fin K₀, M.init.exp (clippedOptV M (fun h s a => rule.val h s a (stEnd.count h s a)) ⟨0, M.hH⟩) := by
          simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ => Dist.exp_mono _ fun s =>
          clippedOptV_mono M (fun h s' a' =>
            rule.antitone h s' a' (mbq_count_monotone M.hA rule iota1 D (le_of_lt k.2) (le_refl K₀) h s' a')) ⟨0, M.hH⟩ s
  have hK0_pos : (0 : ℝ) < (K₀ : ℝ) := by positivity
  have hcomb : (K₀ : ℝ) * (trajDist M π).prob (fun τ =>
      ∃ h : Fin (H - 1), B h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2) ≤
      1140 * Lam * (S : ℝ) * (A : ℝ) * (H : ℝ) * LogK := by
    have h1 : (K₀ : ℝ) * (trajDist M π).prob (fun τ =>
        ∃ h : Fin (H - 1), B h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2) ≤
        5924 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 2 * iota1 * LogK + 180 * mbqRtot M.hA rule iota1 D := by
      have := mul_le_mul_of_nonneg_left (hprob_mono.trans hhit) (le_of_lt hK0_pos)
      linarith
    have h5924 : 5924 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 2 * iota1 * LogK ≤
        60 * Lam * (S : ℝ) * (A : ℝ) * (H : ℝ) * LogK := by
      have hH_iota : (H : ℝ) * iota1 ≤ Lam / 100 := by
        have : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg _; nlinarith
      have h59 : 5924 * ((H : ℝ) * iota1) ≤ 60 * Lam := by linarith
      have hfac : 0 ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) * LogK := by positivity
      calc 5924 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 2 * iota1 * LogK
          = (5924 * ((H : ℝ) * iota1)) * ((S : ℝ) * (A : ℝ) * (H : ℝ) * LogK) := by ring
        _ ≤ (60 * Lam) * ((S : ℝ) * (A : ℝ) * (H : ℝ) * LogK) := mul_le_mul_of_nonneg_right h59 hfac
        _ = 60 * Lam * (S : ℝ) * (A : ℝ) * (H : ℝ) * LogK := by ring
    have h180 : 180 * mbqRtot M.hA rule iota1 D ≤ 1080 * Lam * (S : ℝ) * (A : ℝ) * (H : ℝ) * LogK := by
      have h180a : 180 * mbqRtot M.hA rule iota1 D ≤ 1080 * Lam * (S : ℝ) * (A : ℝ) * (H : ℝ) := by linarith
      nlinarith [show (0 : ℝ) ≤ 1080 * Lam * (S : ℝ) * (A : ℝ) * (H : ℝ) by positivity]
    linarith
  exact (le_div_iff₀' hK0_pos).mpr hcomb

end

end FrontierRL.RewardAgnostic160

namespace FrontierRL.RewardAgnostic160

noncomputable section

-- Section 18: Algorithm 2 Closed-Form Parameters, Rules, and Phase 1 Mixture

def alg2J (H : ℕ) (eps : ℝ) : ℕ :=
  if eps * (H : ℝ) ≤ 1 then 0 else Nat.ceil (log2 (eps * (H : ℝ)))

def alg2L0 (H : ℕ) (eps : ℝ) : ℕ := alg2J H eps + 2

def alg2P (S A H : ℕ) (eps : ℝ) : ℝ :=
  4000000 * ((S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 / eps ^ 2) * (alg2L0 H eps : ℝ)

def alg2Q (S A H M : ℕ) (eps δ : ℝ) : ℝ :=
  max (20 * (alg2L0 H eps : ℝ) * (S : ℝ) * (A : ℝ) * (H : ℝ) / δ)
      (24 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) / δ)

def alg2R (S A H M : ℕ) (eps δ : ℝ) : ℝ :=
  alg2P S A H eps * alg2Q S A H M eps δ * (H : ℝ)

def alg2K0 (S A H M : ℕ) (eps δ : ℝ) : ℕ :=
  Nat.ceil (16 * alg2P S A H eps * (Real.log (alg2R S A H M eps δ)) ^ 2)

def alg2K (S A H M : ℕ) (eps δ : ℝ) : ℕ :=
  alg2L0 H eps * alg2K0 S A H M eps δ

def alg2Iota1 (S A H M : ℕ) (eps δ : ℝ) : ℝ :=
  Real.log (20 * (alg2L0 H eps : ℝ) * (S : ℝ) * (A : ℝ) * (H : ℝ) *
    (alg2K0 S A H M eps δ : ℝ) * log2 (16 * (alg2K0 S A H M eps δ : ℝ) * (H : ℝ)) / δ)

def alg2Iota2 (S A H M : ℕ) (δ : ℝ) : ℝ :=
  Real.log (24 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) / δ)

def alg2Iota (S A H M : ℕ) (eps δ : ℝ) : ℝ :=
  max (alg2Iota1 S A H M eps δ) (alg2Iota2 S A H M δ)

def alg2Lam2 (S A H M : ℕ) (eps δ : ℝ) : ℝ :=
  100 * (H : ℝ) ^ 2 * alg2Iota S A H M eps δ

def alg2Lam0 (S A H M : ℕ) (eps δ : ℝ) : ℝ :=
  100 * (H : ℝ) * alg2Iota S A H M eps δ / eps

def alg2Rule (S A H L₀ : ℕ) (hH : 1 ≤ H) (lam2 lam0 : ℝ) (hlam2 : 0 < lam2)
    (m : Fin L₀) : CountRewardRule S A H :=
  if m.1 = 0 then smoothRule S A H lam2 hlam2 hH
  else indicatorRule S A H (6 * (2 : ℝ) ^ (m.1 - 1) * lam0)

def phase1MixPolicies {S A H L₀ K₀ : ℕ} (hA : 0 < A)
    (rules : Fin L₀ → CountRewardRule S A H) (iota1 : ℝ)
    (D₁ : Fin (L₀ * K₀) → Traj S A H) : Fin L₀ × Fin K₀ → DetPolicy S A H :=
  fun p => mbqPolicy hA (mbqStateAt hA (rules p.1) iota1 (blockTrajEquiv D₁ p.1) p.2.1 (le_of_lt p.2.2))

def phase1Explorer {S A H L₀ K₀ : ℕ} (hA : 0 < A)
    (rules : Fin L₀ → CountRewardRule S A H) (iota1 : ℝ) : AdaptiveExplorer S A H (L₀ * K₀) :=
  blocksExplorer (fun m => mbqExplorer hA (rules m) iota1 K₀)

lemma mixture_visit_prob {S A H : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : MDP S A H) (πs : ι → DetPolicy S A H) (h : Fin (H - 1)) (s : Fin S) (a : Fin A) :
    ((EpisodeKernel.ofMixture πs).trajDist M).prob
        (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a) =
      (∑ i : ι, occupancy M (πs i).toHist ⟨h.1, by omega⟩ s a) / (Fintype.card ι : ℝ) := by
  rw [EpisodeKernel.ofMixture_prob]; rfl

lemma phase1Mix_expected_count_eq {S A H L₀ K₀ : ℕ} (M : MDP S A H)
    (hL0 : 0 < L₀) (hK0 : 0 < K₀)
    (rules : Fin L₀ → CountRewardRule S A H) (iota1 : ℝ)
    (D₁ : Fin (L₀ * K₀) → Traj S A H) (h : Fin (H - 1)) (s : Fin S) (a : Fin A) :
    letI : Nonempty (Fin L₀ × Fin K₀) := ⟨(⟨0, hL0⟩, ⟨0, hK0⟩)⟩
    let K_ep := EpisodeKernel.ofMixture (phase1MixPolicies M.hA rules iota1 D₁)
    ((L₀ * K₀ : ℕ) : ℝ) *
        (K_ep.trajDist M).prob (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a) =
      ∑ m : Fin L₀, (K₀ : ℝ) * mbqMixOcc M (rules m) iota1 (blockTrajEquiv D₁ m) h s a := by
  letI : Nonempty (Fin L₀ × Fin K₀) := ⟨(⟨0, hL0⟩, ⟨0, hK0⟩)⟩
  dsimp only
  rw [mixture_visit_prob]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have hLK_ne : ((L₀ * K₀ : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hLK_ne, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold mbqMixOcc phase1MixPolicies mbqMixPolicies
  have hK0_ne : (K₀ : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hK0_ne]

lemma phase1Mix_expected_count_ge {S A H L₀ K₀ : ℕ} (M : MDP S A H)
    (hL0 : 0 < L₀) (hK0 : 0 < K₀)
    (rules : Fin L₀ → CountRewardRule S A H) (iota1 : ℝ)
    (D₁ : Fin (L₀ * K₀) → Traj S A H) (m : Fin L₀) (h : Fin (H - 1)) (s : Fin S) (a : Fin A) :
    letI : Nonempty (Fin L₀ × Fin K₀) := ⟨(⟨0, hL0⟩, ⟨0, hK0⟩)⟩
    let K_ep := EpisodeKernel.ofMixture (phase1MixPolicies M.hA rules iota1 D₁)
    (K₀ : ℝ) * mbqMixOcc M (rules m) iota1 (blockTrajEquiv D₁ m) h s a ≤
      ((L₀ * K₀ : ℕ) : ℝ) *
        (K_ep.trajDist M).prob (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a) := by
  letI : Nonempty (Fin L₀ × Fin K₀) := ⟨(⟨0, hL0⟩, ⟨0, hK0⟩)⟩
  dsimp only
  rw [phase1Mix_expected_count_eq M hL0 hK0 rules iota1 D₁ h s a]
  exact Finset.single_le_sum (f := fun m' : Fin L₀ =>
    (K₀ : ℝ) * mbqMixOcc M (rules m') iota1 (blockTrajEquiv D₁ m') h s a)
    (fun m' _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Finset.sum_nonneg fun _ _ => occupancy_nonneg _ _ _ _ _) (Nat.cast_nonneg _)))
    (Finset.mem_univ m)

-- Section 19: Empirical Counts, First-m Visit Scanner, Two-Fold Trimming, and Phase 3 VI-LCB

def empCount {S A H K : ℕ} (D : Fin K → Traj S A H) (h : Fin (H - 1)) (s : Fin S) (a : Fin A) : ℕ :=
  (Finset.univ.filter (fun ℓ : Fin K => (D ℓ ⟨h.1, by omega⟩).1 = s ∧ (D ℓ ⟨h.1, by omega⟩).2 = a)).card

def scanVisits {S A H : ℕ} (hS : 0 < S) : (k : ℕ) → (Fin k → Traj S A H) →
    (Fin (H - 1) → Fin S → Fin A → ℕ) × (Fin (H - 1) → Fin S → Fin A → ℕ → Fin S)
  | 0, _ => (fun _ _ _ => 0, fun _ _ _ _ => ⟨0, hS⟩)
  | k + 1, D =>
      let prev := scanVisits hS k (fun i => D i.castSucc)
      let τ := D (Fin.last k)
      (fun h s a => if (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a then prev.1 h s a + 1 else prev.1 h s a,
       fun h s a i => if (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a ∧ i = prev.1 h s a then
         (τ ⟨h.1 + 1, by omega⟩).1 else prev.2 h s a i)

lemma scanVisits_count_eq_empCount {S A H : ℕ} (hS : 0 < S) :
    ∀ (k : ℕ) (D : Fin k → Traj S A H) (h : Fin (H - 1)) (s : Fin S) (a : Fin A),
      (scanVisits hS k D).1 h s a = empCount D h s a
  | 0, _, _, _, _ => by simp [scanVisits, empCount]
  | k + 1, D, h, s, a => by
      dsimp only [scanVisits]
      rw [scanVisits_count_eq_empCount hS k (fun i => D i.castSucc) h s a]
      unfold empCount
      have hsplit : (Finset.univ.filter (fun ℓ : Fin (k + 1) => (D ℓ ⟨h.1, by omega⟩).1 = s ∧ (D ℓ ⟨h.1, by omega⟩).2 = a)).card =
          (Finset.univ.filter (fun i : Fin k => (D i.castSucc ⟨h.1, by omega⟩).1 = s ∧ (D i.castSucc ⟨h.1, by omega⟩).2 = a)).card +
          (if (D (Fin.last k) ⟨h.1, by omega⟩).1 = s ∧ (D (Fin.last k) ⟨h.1, by omega⟩).2 = a then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
      rw [hsplit]
      dsimp only
      split_ifs <;> omega

lemma scanVisits_count_le {S A H : ℕ} (hS : 0 < S) (k : ℕ) (D : Fin k → Traj S A H)
    (h : Fin (H - 1)) (s : Fin S) (a : Fin A) : (scanVisits hS k D).1 h s a ≤ k := by
  rw [scanVisits_count_eq_empCount]
  unfold empCount
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma scanVisits_prod_eq {S A H : ℕ} (M : MDP S A H) :
    ∀ (k : ℕ) (D : Fin k → Traj S A H),
      ∏ h : Fin (H - 1), ∏ s : Fin S, ∏ a : Fin A,
          ∏ i ∈ Finset.range ((scanVisits M.hS k D).1 h s a),
            (M.trans h s a).pmf ((scanVisits M.hS k D).2 h s a i) =
        ∏ ℓ : Fin k, ∏ h : Fin (H - 1),
          (M.trans h (D ℓ ⟨h.1, by omega⟩).1 (D ℓ ⟨h.1, by omega⟩).2).pmf (D ℓ ⟨h.1 + 1, by omega⟩).1
  | 0, _ => by simp [scanVisits]
  | k + 1, D => by
      rw [Fin.prod_univ_castSucc, ← scanVisits_prod_eq M k (fun i => D i.castSucc)]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun h _ => ?_
      let prev := scanVisits M.hS k (fun i => D i.castSucc)
      let τ := D (Fin.last k)
      let s0 := (τ ⟨h.1, by omega⟩).1
      let a0 := (τ ⟨h.1, by omega⟩).2
      rw [← Fintype.prod_prod_type (f := fun p : Fin S × Fin A =>
        ∏ i ∈ Finset.range ((scanVisits M.hS (k + 1) D).1 h p.1 p.2),
          (M.trans h p.1 p.2).pmf ((scanVisits M.hS (k + 1) D).2 h p.1 p.2 i))]
      rw [← Fintype.prod_prod_type (f := fun p : Fin S × Fin A =>
        ∏ i ∈ Finset.range (prev.1 h p.1 p.2), (M.trans h p.1 p.2).pmf (prev.2 h p.1 p.2 i))]
      rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ (s0, a0))]
      conv_rhs => rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ (s0, a0))]
      have hrest : ∏ p ∈ Finset.univ \ {(s0, a0)},
          ∏ i ∈ Finset.range ((scanVisits M.hS (k + 1) D).1 h p.1 p.2),
            (M.trans h p.1 p.2).pmf ((scanVisits M.hS (k + 1) D).2 h p.1 p.2 i) =
          ∏ p ∈ Finset.univ \ {(s0, a0)},
          ∏ i ∈ Finset.range (prev.1 h p.1 p.2), (M.trans h p.1 p.2).pmf (prev.2 h p.1 p.2 i) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hne : ¬ (s0 = p.1 ∧ a0 = p.2) := fun ⟨h1, h2⟩ =>
          Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hp).2 (Prod.ext h1.symm h2.symm)
        have hc : (scanVisits M.hS (k + 1) D).1 h p.1 p.2 = prev.1 h p.1 p.2 := by
          dsimp only [scanVisits, prev, τ, s0, a0]; rw [if_neg hne]
        rw [hc]
        refine Finset.prod_congr rfl fun i _ => ?_
        have ha : (scanVisits M.hS (k + 1) D).2 h p.1 p.2 i = prev.2 h p.1 p.2 i := by
          dsimp only [scanVisits, prev, τ, s0, a0]; rw [if_neg (fun h' => hne ⟨h'.1, h'.2.1⟩)]
        rw [ha]
      have hcur : ∏ i ∈ Finset.range ((scanVisits M.hS (k + 1) D).1 h s0 a0),
          (M.trans h s0 a0).pmf ((scanVisits M.hS (k + 1) D).2 h s0 a0 i) =
          (∏ i ∈ Finset.range (prev.1 h s0 a0), (M.trans h s0 a0).pmf (prev.2 h s0 a0 i)) *
            (M.trans h s0 a0).pmf (τ ⟨h.1 + 1, by omega⟩).1 := by
        have hc : (scanVisits M.hS (k + 1) D).1 h s0 a0 = prev.1 h s0 a0 + 1 := by
          dsimp only [scanVisits, prev, τ, s0, a0]; rw [if_pos ⟨rfl, rfl⟩]
        rw [hc, Finset.prod_range_succ]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hlt : i < prev.1 h s0 a0 := Finset.mem_range.mp hi
          have ha : (scanVisits M.hS (k + 1) D).2 h s0 a0 i = prev.2 h s0 a0 i := by
            dsimp only [scanVisits, prev, τ, s0, a0]; rw [if_neg (fun h' => ne_of_lt hlt h'.2.2)]
          rw [ha]
        · have ha : (scanVisits M.hS (k + 1) D).2 h s0 a0 (prev.1 h s0 a0) = (τ ⟨h.1 + 1, by omega⟩).1 := by
            dsimp only [scanVisits, prev, τ, s0, a0]; rw [if_pos ⟨rfl, rfl, rfl⟩]
          rw [ha]
      rw [hrest, hcur]; ring

def mAuxCount (Naux : ℕ) (iota2 : ℝ) : ℕ :=
  Int.toNat (Int.floor ((Naux : ℝ) - 3 * Real.sqrt ((Naux : ℝ) * iota2) - 7 * iota2))

def mEffCount {S A H K : ℕ} (Daux Dmain : Fin K → Traj S A H) (iota2 : ℝ)
    (h : Fin (H - 1)) (s : Fin S) (a : Fin A) : ℕ :=
  let m := mAuxCount (empCount Daux h s a) iota2
  if m ≤ empCount Dmain h s a then m else 0

def empKernelFromArr {S A H : ℕ} (hS : 0 < S)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (arr : Fin (H - 1) → Fin S → Fin A → ℕ → Fin S)
    (h : Fin (H - 1)) (s : Fin S) (a : Fin A) : Dist (Fin S) :=
  if hm : 1 ≤ m h s a then empDist hm (fun i : Fin (m h s a) => arr h s a i.1)
  else Dist.dirac ⟨0, hS⟩

def empKernelMain {S A H K : ℕ} (hS : 0 < S)
    (Daux Dmain : Fin K → Traj S A H) (iota2 : ℝ) :
    Fin (H - 1) → Fin S → Fin A → Dist (Fin S) :=
  empKernelFromArr hS (mEffCount Daux Dmain iota2) (scanVisits hS K Dmain).2

-- Phase 3: Monotone Bernstein VI-LCB and Pessimistic Evaluation of π*

def viLcbQStep {S A H : ℕ} (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S)) (iota2 : ℝ)
    (r : Reward S A H) (h : Fin (H - 1)) (Vnext : Fin S → ℝ) (s : Fin S) (a : Fin A) : ℝ :=
  if m h s a = 0 then 0
  else min (H : ℝ) (max 0 (r.val ⟨h.1, by omega⟩ s a + (Ptilde h s a).exp Vnext -
    empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vnext))

def viLcbAux {S A H : ℕ} (hA : 0 < A) (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S)) (iota2 : ℝ)
    (r : Reward S A H) : (d : ℕ) → d < H → Fin S → ℝ
  | 0, hd, s => maxFin hA (r.val ⟨H - 1, by omega⟩ s)
  | d + 1, hd, s =>
      let Vnext := viLcbAux hA m Ptilde iota2 r d (by omega)
      maxFin hA (viLcbQStep m Ptilde iota2 r ⟨H - 1 - (d + 1), by omega⟩ Vnext s)

lemma viLcbAux_congr {S A H : ℕ} (hA : 0 < A) (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S)) (iota2 : ℝ)
    (r : Reward S A H) {d₁ d₂ : ℕ} (hd : d₁ = d₂) (h₁ : d₁ < H) (h₂ : d₂ < H) :
    viLcbAux hA m Ptilde iota2 r d₁ h₁ = viLcbAux hA m Ptilde iota2 r d₂ h₂ := by
  subst hd; rfl

def viLcbV {S A H : ℕ} (hA : 0 < A) (hH : 1 ≤ H)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S)) (iota2 : ℝ)
    (r : Reward S A H) (h : Fin H) : Fin S → ℝ :=
  viLcbAux hA m Ptilde iota2 r (H - 1 - h.1) (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hH Nat.one_pos))

def viLcbQ {S A H : ℕ} (hA : 0 < A) (hH : 1 ≤ H)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S)) (iota2 : ℝ)
    (r : Reward S A H) (h : Fin H) (s : Fin S) (a : Fin A) : ℝ :=
  if hh : h.1 < H - 1 then
    viLcbQStep m Ptilde iota2 r ⟨h.1, hh⟩ (viLcbV hA hH m Ptilde iota2 r ⟨h.1 + 1, by omega⟩) s a
  else r.val h s a

def viLcbPolicy {S A H : ℕ} (hA : 0 < A) (hH : 1 ≤ H)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S)) (iota2 : ℝ)
    (r : Reward S A H) : DetPolicy S A H :=
  fun h s => argmaxFin hA (viLcbQ hA hH m Ptilde iota2 r h s)

lemma viLcbV_last {S A H : ℕ} (hA : 0 < A) (hH : 1 ≤ H)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S)) (iota2 : ℝ)
    (r : Reward S A H) (s : Fin S) :
    viLcbV hA hH m Ptilde iota2 r ⟨H - 1, by omega⟩ s = maxFin hA (r.val ⟨H - 1, by omega⟩ s) := by
  unfold viLcbV
  rw [viLcbAux_congr hA m Ptilde iota2 r (Nat.sub_self (H - 1)) (by omega) (by omega)]
  rfl

lemma viLcbV_step {S A H : ℕ} (hA : 0 < A) (hH : 1 ≤ H)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S)) (iota2 : ℝ)
    (r : Reward S A H) (h : Fin (H - 1)) (s : Fin S) :
    viLcbV hA hH m Ptilde iota2 r ⟨h.1, by omega⟩ s =
      maxFin hA (viLcbQStep m Ptilde iota2 r h (viLcbV hA hH m Ptilde iota2 r ⟨h.1 + 1, by omega⟩) s) := by
  unfold viLcbV
  have hsub : H - 1 - h.1 = (H - 1 - (h.1 + 1)) + 1 := by omega
  rw [viLcbAux_congr hA m Ptilde iota2 r hsub (by omega) (by omega)]
  dsimp only [viLcbAux]
  congr 1; funext a; congr 1; exact Fin.ext (by dsimp; omega)

lemma viLcbV_eq_maxFin_Q {S A H : ℕ} (hA : 0 < A) (hH : 1 ≤ H)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S)) (iota2 : ℝ)
    (r : Reward S A H) (h : Fin H) (s : Fin S) :
    viLcbV hA hH m Ptilde iota2 r h s = maxFin hA (viLcbQ hA hH m Ptilde iota2 r h s) := by
  by_cases hh : h.1 < H - 1
  · have hEq : h = ⟨h.1, by omega⟩ := Fin.ext rfl
    rw [hEq, viLcbV_step hA hH m Ptilde iota2 r ⟨h.1, hh⟩ s]
    congr 1; funext a; unfold viLcbQ; rw [dif_pos hh]
  · have hEq : h = ⟨H - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hEq, viLcbV_last]
    congr 1; funext a; unfold viLcbQ; rw [dif_neg (by dsimp; omega)]

lemma viLcbV_bounds {S A H : ℕ} (hA : 0 < A) (hH : 1 ≤ H)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S)) (iota2 : ℝ)
    (r : Reward S A H) (h : Fin H) (s : Fin S) :
    0 ≤ viLcbV hA hH m Ptilde iota2 r h s ∧ viLcbV hA hH m Ptilde iota2 r h s ≤ (H : ℝ) := by
  rw [viLcbV_eq_maxFin_Q]
  have hQ : ∀ a : Fin A, 0 ≤ viLcbQ hA hH m Ptilde iota2 r h s a ∧
      viLcbQ hA hH m Ptilde iota2 r h s a ≤ (H : ℝ) := fun a => by
    unfold viLcbQ
    split_ifs with hh
    · unfold viLcbQStep
      split_ifs
      · exact ⟨le_refl 0, Nat.cast_nonneg H⟩
      · exact ⟨le_min (Nat.cast_nonneg H) (le_max_left _ _), min_le_left _ _⟩
    · exact ⟨r.nonneg h s a, (r.le_one h s a).trans (Nat.one_le_cast.mpr hH)⟩
  exact ⟨(hQ ⟨0, hA⟩).1.trans (le_maxFin hA _ ⟨0, hA⟩), maxFin_le hA _ fun a => (hQ a).2⟩

def pessEvalAux {S A H : ℕ} (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S)) (iota2 : ℝ)
    (r : Reward S A H) (π : DetPolicy S A H) : (d : ℕ) → d < H → Fin S → ℝ
  | 0, hd, s => r.val ⟨H - 1, by omega⟩ s (π ⟨H - 1, by omega⟩ s)
  | d + 1, hd, s =>
      let Vnext := pessEvalAux m Ptilde iota2 r π d (by omega)
      let h0 : Fin (H - 1) := ⟨H - 1 - (d + 1), by omega⟩
      viLcbQStep m Ptilde iota2 r h0 Vnext s (π ⟨h0.1, by omega⟩ s)

lemma pessEvalAux_congr {S A H : ℕ} (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S)) (iota2 : ℝ)
    (r : Reward S A H) (π : DetPolicy S A H) {d₁ d₂ : ℕ} (hd : d₁ = d₂) (h₁ : d₁ < H) (h₂ : d₂ < H) :
    pessEvalAux m Ptilde iota2 r π d₁ h₁ = pessEvalAux m Ptilde iota2 r π d₂ h₂ := by
  subst hd; rfl

def pessEvalV {S A H : ℕ} (hH : 1 ≤ H)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S)) (iota2 : ℝ)
    (r : Reward S A H) (π : DetPolicy S A H) (h : Fin H) : Fin S → ℝ :=
  pessEvalAux m Ptilde iota2 r π (H - 1 - h.1) (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hH Nat.one_pos))

lemma pessEvalV_last {S A H : ℕ} (hH : 1 ≤ H)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S)) (iota2 : ℝ)
    (r : Reward S A H) (π : DetPolicy S A H) (s : Fin S) :
    pessEvalV hH m Ptilde iota2 r π ⟨H - 1, by omega⟩ s = r.val ⟨H - 1, by omega⟩ s (π ⟨H - 1, by omega⟩ s) := by
  unfold pessEvalV
  rw [pessEvalAux_congr m Ptilde iota2 r π (Nat.sub_self (H - 1)) (by omega) (by omega)]
  rfl

lemma pessEvalV_step {S A H : ℕ} (hH : 1 ≤ H)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S)) (iota2 : ℝ)
    (r : Reward S A H) (π : DetPolicy S A H) (h : Fin (H - 1)) (s : Fin S) :
    pessEvalV hH m Ptilde iota2 r π ⟨h.1, by omega⟩ s =
      viLcbQStep m Ptilde iota2 r h (pessEvalV hH m Ptilde iota2 r π ⟨h.1 + 1, by omega⟩) s
        (π ⟨h.1, by omega⟩ s) := by
  unfold pessEvalV
  have hsub : H - 1 - h.1 = (H - 1 - (h.1 + 1)) + 1 := by omega
  rw [pessEvalAux_congr m Ptilde iota2 r π hsub (by omega) (by omega)]
  dsimp only [pessEvalAux]
  have hEq : (⟨H - 1 - (H - 1 - (h.1 + 1) + 1), by omega⟩ : Fin (H - 1)) = h := Fin.ext (by dsimp; omega)
  have hEq2 : (⟨H - 1 - (H - 1 - (h.1 + 1) + 1), by omega⟩ : Fin H) = ⟨h.1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hEq, hEq2]

lemma pessEvalV_bounds {S A H : ℕ} (hH : 1 ≤ H)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S)) (iota2 : ℝ)
    (r : Reward S A H) (π : DetPolicy S A H) (h : Fin H) (s : Fin S) :
    0 ≤ pessEvalV hH m Ptilde iota2 r π h s ∧ pessEvalV hH m Ptilde iota2 r π h s ≤ (H : ℝ) := by
  by_cases hh : h.1 < H - 1
  · have hEq : h = ⟨h.1, by omega⟩ := Fin.ext rfl
    rw [hEq, pessEvalV_step hH m Ptilde iota2 r π ⟨h.1, hh⟩ s]
    unfold viLcbQStep
    split_ifs
    · exact ⟨le_refl 0, Nat.cast_nonneg H⟩
    · exact ⟨le_min (Nat.cast_nonneg H) (le_max_left _ _), min_le_left _ _⟩
  · have hEq : h = ⟨H - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hEq, pessEvalV_last]
    exact ⟨r.nonneg _ _ _, (r.le_one _ _ _).trans (Nat.one_le_cast.mpr hH)⟩

-- Future-only measurability of viLcbV and pessEvalV

lemma viLcbV_congr_ge {S A H : ℕ} (hA : 0 < A) (hH : 1 ≤ H)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (P₁ P₂ : Fin (H - 1) → Fin S → Fin A → Dist (Fin S)) (iota2 : ℝ) (r : Reward S A H)
    (k : ℕ) (hk : k < H) (hagree : ∀ h' : Fin (H - 1), k ≤ h'.1 → P₁ h' = P₂ h') :
    viLcbV hA hH m P₁ iota2 r ⟨k, hk⟩ = viLcbV hA hH m P₂ iota2 r ⟨k, hk⟩ := by
  have hind : ∀ d (hd : d < H),
      (∀ h' : Fin (H - 1), H - 1 - d ≤ h'.1 → P₁ h' = P₂ h') →
      viLcbAux hA m P₁ iota2 r d hd = viLcbAux hA m P₂ iota2 r d hd := by
    intro d
    induction d with
    | zero => intro _ _; rfl
    | succ d' ih =>
      intro hd hag
      funext s
      dsimp only [viLcbAux]
      have hVeq := ih (by omega) fun h' hh' => hag h' (by omega)
      have hPeq := hag ⟨H - 1 - (d' + 1), by omega⟩ (le_refl _)
      rw [hVeq]; congr 1; funext a; unfold viLcbQStep; rw [hPeq]
  unfold viLcbV
  exact hind (H - 1 - k) (by omega) fun h' hh' => hagree h' (by omega)

lemma pessEvalV_congr_ge {S A H : ℕ} (hH : 1 ≤ H)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (P₁ P₂ : Fin (H - 1) → Fin S → Fin A → Dist (Fin S)) (iota2 : ℝ) (r : Reward S A H)
    (π : DetPolicy S A H) (k : ℕ) (hk : k < H)
    (hagree : ∀ h' : Fin (H - 1), k ≤ h'.1 → P₁ h' = P₂ h') :
    pessEvalV hH m P₁ iota2 r π ⟨k, hk⟩ = pessEvalV hH m P₂ iota2 r π ⟨k, hk⟩ := by
  have hind : ∀ d (hd : d < H),
      (∀ h' : Fin (H - 1), H - 1 - d ≤ h'.1 → P₁ h' = P₂ h') →
      pessEvalAux m P₁ iota2 r π d hd = pessEvalAux m P₂ iota2 r π d hd := by
    intro d
    induction d with
    | zero => intro _ _; rfl
    | succ d' ih =>
      intro hd hag
      funext s
      dsimp only [pessEvalAux]
      have hVeq := ih (by omega) fun h' hh' => hag h' (by omega)
      have hPeq := hag ⟨H - 1 - (d' + 1), by omega⟩ (le_refl _)
      rw [hVeq]; unfold viLcbQStep; rw [hPeq]
  unfold pessEvalV
  exact hind (H - 1 - k) (by omega) fun h' hh' => hagree h' (by omega)

-- Section 20: Stack-of-Tapes Coupling & Exact Finite Discrete PMF Factorization

abbrev TapeIdx (S A H : ℕ) := Fin (H - 1) × Fin S × Fin A
abbrev TapeBank (S A H K : ℕ) := TapeIdx S A H → (Fin K → Fin S)

def tapeBankDist {S A H : ℕ} (M : MDP S A H) (K : ℕ) : Dist (TapeBank S A H K) :=
  Dist.pi (fun p => Dist.iid (M.trans p.1 p.2.1 p.2.2) K)

def tapeFullDist {S A H : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : MDP S A H) (K : ℕ) : Dist ((Fin K → ι) × (Fin K → Fin S) × TapeBank S A H K) :=
  Dist.prod (Dist.iid Dist.unif K) (Dist.prod (Dist.iid M.init K) (tapeBankDist M K))

-- Deterministic single-episode simulator popping from tapes at given counts
def simOneEpAux {S A H K : ℕ} (hH : 1 ≤ H) (π : DetPolicy S A H)
    (tapes : TapeBank S A H K) (cnt : Fin (H - 1) → Fin S → Fin A → ℕ)
    (hcnt : ∀ h s a, cnt h s a < K) (sInit : Fin S) :
    (r : ℕ) → r < H → Fin S
  | 0, _ => sInit
  | r + 1, hr =>
      let sPrev := simOneEpAux hH π tapes cnt hcnt sInit r (by omega)
      let aPrev := π ⟨r, by omega⟩ sPrev
      tapes (⟨r, by omega⟩, sPrev, aPrev) ⟨cnt ⟨r, by omega⟩ sPrev aPrev, hcnt ⟨r, by omega⟩ sPrev aPrev⟩

def simOneEp {S A H K : ℕ} (hH : 1 ≤ H) (π : DetPolicy S A H)
    (tapes : TapeBank S A H K) (cnt : Fin (H - 1) → Fin S → Fin A → ℕ)
    (hcnt : ∀ h s a, cnt h s a < K) (sInit : Fin S) : Traj S A H :=
  fun h =>
    let s := simOneEpAux hH π tapes cnt hcnt sInit h.1 h.2
    (s, π h s)

def simTapesPrefix {S A H K : ℕ} {ι : Type} (hH : 1 ≤ H)
    (πs : ι → DetPolicy S A H) (I : Fin K → ι) (s0 : Fin K → Fin S) (tapes : TapeBank S A H K) :
    (k : ℕ) → k ≤ K →
      { p : (Fin k → Traj S A H) × (Fin (H - 1) → Fin S → Fin A → ℕ) //
        ∀ h s a, p.2 h s a ≤ k }
  | 0, _ => ⟨(fun i => Fin.elim0 i, fun _ _ _ => 0), fun _ _ _ => le_refl 0⟩
  | k + 1, hk =>
      let prev := simTapesPrefix hH πs I s0 tapes k (by omega)
      let hlt : ∀ h s a, prev.1.2 h s a < K := fun h s a => lt_of_le_of_lt (prev.2 h s a) hk
      let τ := simOneEp hH (πs (I ⟨k, hk⟩)) tapes prev.1.2 hlt (s0 ⟨k, hk⟩)
      ⟨(Fin.snoc prev.1.1 τ,
        fun h s a => if (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a then
          prev.1.2 h s a + 1 else prev.1.2 h s a),
       fun h s a => by
         dsimp only
         split_ifs
         · exact Nat.succ_le_succ (prev.2 h s a)
         · exact Nat.le_succ_of_le (prev.2 h s a)⟩

def simTapesTraj {S A H K : ℕ} {ι : Type} (hH : 1 ≤ H) (πs : ι → DetPolicy S A H)
    (ω : (Fin K → ι) × (Fin K → Fin S) × TapeBank S A H K) : Fin K → Traj S A H :=
  (simTapesPrefix hH πs ω.1 ω.2.1 ω.2.2 K (le_refl K)).1.1

lemma simTapesPrefix_scan {S A H K : ℕ} {ι : Type} (hS : 0 < S) (hH : 1 ≤ H)
    (πs : ι → DetPolicy S A H) (I : Fin K → ι) (s0 : Fin K → Fin S) (tapes : TapeBank S A H K) :
    ∀ (k : ℕ) (hk : k ≤ K),
      let D := (simTapesPrefix hH πs I s0 tapes k hk).1.1
      let cnt := (simTapesPrefix hH πs I s0 tapes k hk).1.2
      cnt = (scanVisits hS k D).1 ∧
      ∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A) (i : ℕ) (hi : i < cnt h s a),
        (scanVisits hS k D).2 h s a i = tapes (h, s, a) ⟨i, lt_of_lt_of_le hi (le_trans ((simTapesPrefix hH πs I s0 tapes k hk).2 h s a) hk)⟩
  | 0, _ => ⟨rfl, fun _ _ _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
      have ih := simTapesPrefix_scan hS hH πs I s0 tapes k (by omega)
      set prev := simTapesPrefix hH πs I s0 tapes k (by omega)
      have hcast : (fun i : Fin k => (simTapesPrefix hH πs I s0 tapes (k + 1) hk).1.1 i.castSucc) = prev.1.1 := by
        funext i; dsimp only [simTapesPrefix]; exact Fin.snoc_castSucc _ _ i
      have hlast : (simTapesPrefix hH πs I s0 tapes (k + 1) hk).1.1 (Fin.last k) =
          simOneEp hH (πs (I ⟨k, hk⟩)) tapes prev.1.2 (fun h s a => lt_of_le_of_lt (prev.2 h s a) hk) (s0 ⟨k, hk⟩) := by
        dsimp only [simTapesPrefix]; exact Fin.snoc_last _ _
      constructor
      · funext h s a
        dsimp only [scanVisits]
        rw [hcast, hlast, ← ih.1]
        rfl
      · intro h s a i hi
        dsimp only [scanVisits]
        rw [hcast, hlast, ← ih.1]
        set τ := simOneEp hH (πs (I ⟨k, hk⟩)) tapes prev.1.2 (fun h s a => lt_of_le_of_lt (prev.2 h s a) hk) (s0 ⟨k, hk⟩)
        by_cases hhit : (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a
        · by_cases hi_eq : i = prev.1.2 h s a
          · rw [if_pos ⟨hhit.1, hhit.2, hi_eq⟩]
            dsimp only [τ, simOneEp, simOneEpAux]
            have hs_eq : simOneEpAux hH (πs (I ⟨k, hk⟩)) tapes prev.1.2 (fun h s a => lt_of_le_of_lt (prev.2 h s a) hk) (s0 ⟨k, hk⟩) h.1 (by omega) = s := hhit.1
            have ha_eq : πs (I ⟨k, hk⟩) ⟨h.1, by omega⟩ s = a := by rw [← hs_eq]; exact hhit.2
            have hidx : (⟨prev.1.2 h s a, lt_of_le_of_lt (prev.2 h s a) hk⟩ : Fin K) =
                ⟨i, lt_of_lt_of_le hi (le_trans ((simTapesPrefix hH πs I s0 tapes (k + 1) hk).2 h s a) hk)⟩ := Fin.ext hi_eq.symm
            simp only [hs_eq, ha_eq, hidx]
          · rw [if_neg (fun h' => hi_eq h'.2.2)]
            have hilt : i < prev.1.2 h s a := by
              have hci : (simTapesPrefix hH πs I s0 tapes (k + 1) hk).1.2 h s a = prev.1.2 h s a + 1 := by
                dsimp only [simTapesPrefix]; rw [if_pos hhit]
              rw [hci] at hi; omega
            exact ih.2 h s a i hilt
        · rw [if_neg (fun h' => hhit ⟨h'.1, h'.2.1⟩)]
          have hilt : i < prev.1.2 h s a := by
            have hci : (simTapesPrefix hH πs I s0 tapes (k + 1) hk).1.2 h s a = prev.1.2 h s a := by
              dsimp only [simTapesPrefix]; rw [if_neg hhit]
            rwa [hci] at hi
          exact ih.2 h s a i hilt

-- Exact fiber characterization of simTapesTraj = D₀ given fixed I₀

private lemma simTapes_fiber_iff {S A H K : ℕ} {ι : Type} (hS : 0 < S) (hH : 1 ≤ H)
    (πs : ι → DetPolicy S A H) (I : Fin K → ι) (D₀ : Fin K → Traj S A H)
    (hact : ∀ (ℓ : Fin K) (h : Fin H), (D₀ ℓ h).2 = πs (I ℓ) h (D₀ ℓ h).1)
    (s0 : Fin K → Fin S) (tapes : TapeBank S A H K) :
    simTapesTraj hH πs (I, s0, tapes) = D₀ ↔
      (s0 = fun ℓ => (D₀ ℓ ⟨0, hH⟩).1) ∧
      (∀ (p : TapeIdx S A H) (i : Fin K), i.1 < (scanVisits hS K D₀).1 p.1 p.2.1 p.2.2 →
        tapes p i = (scanVisits hS K D₀).2 p.1 p.2.1 p.2.2 i.1) := by
  constructor
  · intro heq
    have hscan := simTapesPrefix_scan hS hH πs I s0 tapes K (le_refl K)
    have hD : (simTapesPrefix hH πs I s0 tapes K (le_refl K)).1.1 = D₀ := heq
    constructor
    · funext ℓ
      have hstep : ∀ (k : ℕ) (hk : k ≤ K) (j : Fin k),
          ((simTapesPrefix hH πs I s0 tapes k hk).1.1 j ⟨0, hH⟩).1 = s0 ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
        intro k
        induction k with
        | zero => intro _ j; exact Fin.elim0 j
        | succ r ih =>
          intro hk j
          dsimp only [simTapesPrefix]
          by_cases hj : j.1 < r
          · have hEq : j = (⟨j.1, hj⟩ : Fin r).castSucc := Fin.ext rfl
            rw [hEq, Fin.snoc_castSucc]; exact ih (by omega) ⟨j.1, hj⟩
          · have hEq : j = Fin.last r := Fin.ext (by dsimp; omega)
            rw [hEq, Fin.snoc_last]; simp only [simOneEp, simOneEpAux]; congr 1
      have h0 := hstep K (le_refl K) ℓ
      rw [hD] at h0; exact h0.symm
    · intro p i hi
      have hcnt_eq : (simTapesPrefix hH πs I s0 tapes K (le_refl K)).1.2 = (scanVisits hS K D₀).1 := by
        rw [← hD]; exact hscan.1
      have hi' : i.1 < (simTapesPrefix hH πs I s0 tapes K (le_refl K)).1.2 p.1 p.2.1 p.2.2 := by
        rwa [hcnt_eq]
      have h2 := hscan.2 p.1 p.2.1 p.2.2 i.1 hi'
      rw [hD] at h2
      exact h2.symm
  · rintro ⟨hs0, htapes⟩
    have hind : ∀ (k : ℕ) (hk : k ≤ K),
        (simTapesPrefix hH πs I s0 tapes k hk).1.1 = fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
      intro k
      induction k with
      | zero => intro _; funext j; exact Fin.elim0 j
      | succ r ih =>
        intro hk
        have hih := ih (by omega)
        have hscan_r := simTapesPrefix_scan hS hH πs I s0 tapes r (by omega)
        have hcnt_r : (simTapesPrefix hH πs I s0 tapes r (by omega)).1.2 =
            (scanVisits hS r (fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩)).1 := by
          rw [← hih]; exact hscan_r.1
        -- Prefix stability of scanVisits on D₀
        have hstab : ∀ (m : ℕ) (hm : m ≤ K) (h : Fin (H - 1)) (s : Fin S) (a : Fin A),
            (scanVisits hS m (fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 hm⟩)).1 h s a ≤ (scanVisits hS K D₀).1 h s a ∧
            ∀ i < (scanVisits hS m (fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 hm⟩)).1 h s a,
              (scanVisits hS m (fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 hm⟩)).2 h s a i = (scanVisits hS K D₀).2 h s a i := by
          intro m hm
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
          have hstep_s : ∀ (q : ℕ) (hq : q + 1 ≤ K) (h : Fin (H - 1)) (s : Fin S) (a : Fin A),
              (scanVisits hS q (fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩)).1 h s a ≤
                (scanVisits hS (q + 1) (fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 hq⟩)).1 h s a ∧
              ∀ i < (scanVisits hS q (fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩)).1 h s a,
                (scanVisits hS q (fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩)).2 h s a i =
                  (scanVisits hS (q + 1) (fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 hq⟩)).2 h s a i := by
            intro q hq h s a
            dsimp only [scanVisits]
            have hcast_f : (fun i : Fin q => D₀ ⟨i.castSucc.1, lt_of_lt_of_le i.castSucc.2 hq⟩) =
                (fun j : Fin q => D₀ ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩) := rfl
            rw [hcast_f]
            constructor
            · split_ifs <;> omega
            · intro i hi; split_ifs with hc
              · exact absurd hc.2.2 (ne_of_lt hi)
              · rfl
          have hgen : ∀ (t : ℕ) (ht : m + t ≤ K) (h : Fin (H - 1)) (s : Fin S) (a : Fin A),
              (scanVisits hS m (fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 hm⟩)).1 h s a ≤
                (scanVisits hS (m + t) (fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 ht⟩)).1 h s a ∧
              ∀ i < (scanVisits hS m (fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 hm⟩)).1 h s a,
                (scanVisits hS m (fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 hm⟩)).2 h s a i =
                  (scanVisits hS (m + t) (fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 ht⟩)).2 h s a i := by
            intro t
            induction t with
            | zero => intro _ _ _ _; exact ⟨le_refl _, fun _ _ => rfl⟩
            | succ t' iht =>
              intro ht h s a
              have h1 := iht (by omega) h s a
              have h2 := hstep_s (m + t') ht h s a
              exact ⟨le_trans h1.1 h2.1, fun i hi => (h1.2 i hi).trans (h2.2 i (lt_of_lt_of_le hi h1.1))⟩
          have hfin := hgen d (by omega)
          intro h s a
          have hEqD : ∀ (a' b' : ℕ) (hab : a' = b') (ha : a' ≤ K) (hb : b' ≤ K),
              scanVisits hS a' (fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 ha⟩) =
              scanVisits hS b' (fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 hb⟩) := by
            intro a' b' hab _ _; subst hab; rfl
          have h1 := hfin h s a
          rw [hEqD (m + d) K hd.symm (by omega) (le_refl K)] at h1
          exact h1
        have hτ_eq : simOneEp hH (πs (I ⟨r, hk⟩)) tapes (simTapesPrefix hH πs I s0 tapes r (by omega)).1.2
            (fun h s a => lt_of_le_of_lt ((simTapesPrefix hH πs I s0 tapes r (by omega)).2 h s a) hk) (s0 ⟨r, hk⟩) =
            D₀ ⟨r, hk⟩ := by
          have hs_ind : ∀ (q : ℕ) (hq : q < H),
              simOneEpAux hH (πs (I ⟨r, hk⟩)) tapes (simTapesPrefix hH πs I s0 tapes r (by omega)).1.2
                (fun h s a => lt_of_le_of_lt ((simTapesPrefix hH πs I s0 tapes r (by omega)).2 h s a) hk) (s0 ⟨r, hk⟩) q hq =
              (D₀ ⟨r, hk⟩ ⟨q, hq⟩).1 := by
            intro q
            induction q with
            | zero => intro hq; simp [simOneEpAux, hs0]
            | succ q' ihq =>
              intro hq
              dsimp only [simOneEpAux]
              have hs' := ihq (by omega)
              have ha' : πs (I ⟨r, hk⟩) ⟨q', by omega⟩ (D₀ ⟨r, hk⟩ ⟨q', by omega⟩).1 =
                  (D₀ ⟨r, hk⟩ ⟨q', by omega⟩).2 := (hact ⟨r, hk⟩ ⟨q', by omega⟩).symm
              let hq' : Fin (H - 1) := ⟨q', by omega⟩
              let s' := (D₀ ⟨r, hk⟩ ⟨q', by omega⟩).1
              let a' := (D₀ ⟨r, hk⟩ ⟨q', by omega⟩).2
              let cnt_r := (simTapesPrefix hH πs I s0 tapes r (by omega)).1.2
              have hlt_r : ∀ h s a, cnt_r h s a < K := fun h s a =>
                lt_of_le_of_lt ((simTapesPrefix hH πs I s0 tapes r (by omega)).2 h s a) hk
              have hdep : ∀ (s1 s2 : Fin S) (a1 a2 : Fin A) (h1 : cnt_r hq' s1 a1 < K) (h2 : cnt_r hq' s2 a2 < K),
                  s1 = s2 → a1 = a2 → tapes (hq', s1, a1) ⟨cnt_r hq' s1 a1, h1⟩ = tapes (hq', s2, a2) ⟨cnt_r hq' s2 a2, h2⟩ := by
                intro s1 s2 a1 a2 h1 h2 heqs heqa; subst heqs; subst heqa; rfl
              have ha1_eq : πs (I ⟨r, hk⟩) ⟨q', by omega⟩
                  (simOneEpAux hH (πs (I ⟨r, hk⟩)) tapes cnt_r hlt_r (s0 ⟨r, hk⟩) q' (by omega)) = a' := by
                rw [hs']; exact ha'
              rw [hdep _ s' _ a' _ (hlt_r hq' s' a') hs' ha1_eq]
              have hci_r : cnt_r hq' s' a' =
                  (scanVisits hS r (fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩)).1 hq' s' a' := by
                dsimp only [cnt_r]; rw [hcnt_r]
              have hcast_f : (fun i : Fin r => D₀ ⟨i.castSucc.1, lt_of_lt_of_le i.castSucc.2 hk⟩) =
                  (fun j : Fin r => D₀ ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩) := rfl
              have hci_lt : (scanVisits hS r (fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩)).1 hq' s' a' <
                  (scanVisits hS (r + 1) (fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 hk⟩)).1 hq' s' a' := by
                dsimp only [scanVisits]; rw [hcast_f, if_pos ⟨rfl, rfl⟩]; exact Nat.lt_succ_self _
              have hci_lt_K : cnt_r hq' s' a' < (scanVisits hS K D₀).1 hq' s' a' := by
                rw [hci_r]; exact lt_of_lt_of_le hci_lt (hstab (r + 1) hk hq' s' a').1
              rw [htapes (hq', s', a') _ hci_lt_K]
              have hval_r1 : (scanVisits hS (r + 1) (fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 hk⟩)).2 hq' s' a'
                  ((scanVisits hS r (fun j => D₀ ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩)).1 hq' s' a') =
                  (D₀ ⟨r, hk⟩ ⟨q' + 1, hq⟩).1 := by
                dsimp only [scanVisits]; rw [hcast_f, if_pos ⟨rfl, rfl, rfl⟩]; rfl
              dsimp only
              rw [hci_r, ← (hstab (r + 1) hk hq' s' a').2 _ hci_lt, hval_r1]
          funext h
          exact Prod.ext (hs_ind h.1 h.2) (by dsimp only [simOneEp]; rw [hs_ind h.1 h.2]; exact (hact ⟨r, hk⟩ h).symm)
        funext j
        dsimp only [simTapesPrefix]
        by_cases hj : j.1 < r
        · have hEq : j = (⟨j.1, hj⟩ : Fin r).castSucc := Fin.ext rfl
          rw [hEq, Fin.snoc_castSucc, hih]; rfl
        · have hEq : j = Fin.last r := Fin.ext (by dsimp; omega)
          rw [hEq, Fin.snoc_last, hτ_eq]; rfl
    exact hind K (le_refl K)

-- Main Stack-of-Tapes pushforward theorem: exact equality with K i.i.d. rollouts of mixture

theorem simTapes_pushforward_eq_iid {S A H K : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : MDP S A H) (πs : ι → DetPolicy S A H) :
    (tapeFullDist (ι := ι) M K).map (simTapesTraj M.hH πs) =
      Dist.iid ((EpisodeKernel.ofMixture πs).trajDist M) K := by
  classical
  apply Dist.ext; funext D₀
  simp only [Dist.map, tapeFullDist, Dist.prod_pmf, tapeBankDist, Dist.iid, Dist.pi]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hRHS : (∏ ℓ : Fin K, ((EpisodeKernel.ofMixture πs).trajDist M).pmf (D₀ ℓ)) =
      ∑ I : Fin K → ι, (∏ ℓ : Fin K, (Dist.unif (α := ι)).pmf (I ℓ)) *
        ∏ ℓ : Fin K, (trajDist M (πs (I ℓ)).toHist).pmf (D₀ ℓ) := by
    have heach : ∀ ℓ : Fin K, ((EpisodeKernel.ofMixture πs).trajDist M).pmf (D₀ ℓ) =
        ∑ idx : ι, (Dist.unif (α := ι)).pmf idx * (trajDist M (πs idx).toHist).pmf (D₀ ℓ) := by
      intro ℓ
      simp only [EpisodeKernel.trajDist, EpisodeKernel.ofMixture, Dist.map, Dist.bind]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [Finset.sum_eq_single (D₀ ℓ)]
      · simp
      · intro τ _ hne; simp [hne]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    simp_rw [heach]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun I _ => by rw [Finset.prod_mul_distrib]
  rw [hRHS]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Fintype.sum_prod_type]
  have hpull : ∑ s0 : Fin K → Fin S, ∑ tapes : TapeBank S A H K,
      (if simTapesTraj M.hH πs (I, s0, tapes) = D₀ then
        (∏ ℓ : Fin K, (Dist.unif (α := ι)).pmf (I ℓ)) *
          ((∏ ℓ : Fin K, M.init.pmf (s0 ℓ)) *
            ∏ p : TapeIdx S A H, ∏ i : Fin K, (M.trans p.1 p.2.1 p.2.2).pmf (tapes p i))
      else 0) =
      (∏ ℓ : Fin K, (Dist.unif (α := ι)).pmf (I ℓ)) *
        ∑ s0 : Fin K → Fin S, ∑ tapes : TapeBank S A H K,
          (if simTapesTraj M.hH πs (I, s0, tapes) = D₀ then
            (∏ ℓ : Fin K, M.init.pmf (s0 ℓ)) *
              ∏ p : TapeIdx S A H, ∏ i : Fin K, (M.trans p.1 p.2.1 p.2.2).pmf (tapes p i)
          else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s0 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun tapes _ => by split_ifs <;> ring
  rw [hpull]; congr 1
  by_cases hact : ∀ (ℓ : Fin K) (h : Fin H), (D₀ ℓ h).2 = πs (I ℓ) h (D₀ ℓ h).1
  · -- Consistent with πs (I ℓ): factor fiber sum over s0 and tapes
    have hRHS_det : ∏ ℓ : Fin K, (trajDist M (πs (I ℓ)).toHist).pmf (D₀ ℓ) =
        (∏ ℓ : Fin K, M.init.pmf (D₀ ℓ ⟨0, M.hH⟩).1) *
        ∏ ℓ : Fin K, ∏ h : Fin (H - 1),
          (M.trans h (D₀ ℓ ⟨h.1, by omega⟩).1 (D₀ ℓ ⟨h.1, by omega⟩).2).pmf (D₀ ℓ ⟨h.1 + 1, by omega⟩).1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ℓ _ => ?_
      rw [trajDist_detPolicy_pmf, if_pos (hact ℓ)]
    rw [hRHS_det]
    simp_rw [simTapes_fiber_iff M.hS M.hH πs I D₀ hact]
    let s0_star : Fin K → Fin S := fun ℓ => (D₀ ℓ ⟨0, M.hH⟩).1
    have hs0_sum : ∑ s0 : Fin K → Fin S, ∑ tapes : TapeBank S A H K,
        (if s0 = s0_star ∧ ∀ (p : TapeIdx S A H) (i : Fin K), i.1 < (scanVisits M.hS K D₀).1 p.1 p.2.1 p.2.2 →
            tapes p i = (scanVisits M.hS K D₀).2 p.1 p.2.1 p.2.2 i.1 then
          (∏ ℓ : Fin K, M.init.pmf (s0 ℓ)) *
            ∏ p : TapeIdx S A H, ∏ i : Fin K, (M.trans p.1 p.2.1 p.2.2).pmf (tapes p i)
        else 0) =
        (∏ ℓ : Fin K, M.init.pmf (s0_star ℓ)) *
        ∑ tapes : TapeBank S A H K,
          ∏ p : TapeIdx S A H, ∏ i : Fin K,
            (if i.1 < (scanVisits M.hS K D₀).1 p.1 p.2.1 p.2.2 then
              if tapes p i = (scanVisits M.hS K D₀).2 p.1 p.2.1 p.2.2 i.1 then
                (M.trans p.1 p.2.1 p.2.2).pmf (tapes p i) else 0
            else (M.trans p.1 p.2.1 p.2.2).pmf (tapes p i)) := by
      rw [Finset.sum_eq_single s0_star]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun tapes _ => ?_
        by_cases ht : ∀ (p : TapeIdx S A H) (i : Fin K), i.1 < (scanVisits M.hS K D₀).1 p.1 p.2.1 p.2.2 →
            tapes p i = (scanVisits M.hS K D₀).2 p.1 p.2.1 p.2.2 i.1
        · rw [if_pos ⟨rfl, ht⟩]; congr 1
          refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun i _ => ?_
          split_ifs with h1 h2
          · rfl
          · exact absurd (ht p i h1) h2
          · rfl
        · rw [if_neg (fun h' => ht h'.2)]
          push_neg at ht
          rcases ht with ⟨p₀, i₀, hi0, hne0⟩
          symm; apply mul_eq_zero_of_right
          refine Finset.prod_eq_zero (Finset.mem_univ p₀) ?_
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          rw [if_pos hi0, if_neg hne0]
      · intro s0 _ hne
        refine Finset.sum_eq_zero fun tapes _ => ?_
        rw [if_neg (fun h' => hne h'.1)]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [hs0_sum]; congr 1
    -- Factor sum over tapes across p and i using Fintype.prod_sum
    have hprod_tapes : ∑ tapes : TapeBank S A H K,
        ∏ p : TapeIdx S A H, ∏ i : Fin K,
          (if i.1 < (scanVisits M.hS K D₀).1 p.1 p.2.1 p.2.2 then
            if tapes p i = (scanVisits M.hS K D₀).2 p.1 p.2.1 p.2.2 i.1 then
              (M.trans p.1 p.2.1 p.2.2).pmf (tapes p i) else 0
          else (M.trans p.1 p.2.1 p.2.2).pmf (tapes p i)) =
        ∏ p : TapeIdx S A H, ∏ i : Fin K,
          ∑ y : Fin S,
            (if i.1 < (scanVisits M.hS K D₀).1 p.1 p.2.1 p.2.2 then
              if y = (scanVisits M.hS K D₀).2 p.1 p.2.1 p.2.2 i.1 then
                (M.trans p.1 p.2.1 p.2.2).pmf y else 0
            else (M.trans p.1 p.2.1 p.2.2).pmf y) := by
      rw [← Fintype.prod_sum (f := fun (p : TapeIdx S A H) (row : Fin K → Fin S) =>
        ∏ i : Fin K,
          if i.1 < (scanVisits M.hS K D₀).1 p.1 p.2.1 p.2.2 then
            if row i = (scanVisits M.hS K D₀).2 p.1 p.2.1 p.2.2 i.1 then
              (M.trans p.1 p.2.1 p.2.2).pmf (row i) else 0
          else (M.trans p.1 p.2.1 p.2.2).pmf (row i))]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← Fintype.prod_sum (f := fun (i : Fin K) (y : Fin S) =>
        if i.1 < (scanVisits M.hS K D₀).1 p.1 p.2.1 p.2.2 then
          if y = (scanVisits M.hS K D₀).2 p.1 p.2.1 p.2.2 i.1 then
            (M.trans p.1 p.2.1 p.2.2).pmf y else 0
        else (M.trans p.1 p.2.1 p.2.2).pmf y)]
    rw [hprod_tapes]
    have heach_p : ∀ p : TapeIdx S A H,
        ∏ i : Fin K, ∑ y : Fin S,
          (if i.1 < (scanVisits M.hS K D₀).1 p.1 p.2.1 p.2.2 then
            if y = (scanVisits M.hS K D₀).2 p.1 p.2.1 p.2.2 i.1 then
              (M.trans p.1 p.2.1 p.2.2).pmf y else 0
          else (M.trans p.1 p.2.1 p.2.2).pmf y) =
        ∏ i ∈ Finset.range ((scanVisits M.hS K D₀).1 p.1 p.2.1 p.2.2),
          (M.trans p.1 p.2.1 p.2.2).pmf ((scanVisits M.hS K D₀).2 p.1 p.2.1 p.2.2 i) := by
      intro p
      have hcnt_le := scanVisits_count_le M.hS K D₀ p.1 p.2.1 p.2.2
      have hsimp : ∀ i : Fin K,
          ∑ y : Fin S,
            (if i.1 < (scanVisits M.hS K D₀).1 p.1 p.2.1 p.2.2 then
              if y = (scanVisits M.hS K D₀).2 p.1 p.2.1 p.2.2 i.1 then
                (M.trans p.1 p.2.1 p.2.2).pmf y else 0
            else (M.trans p.1 p.2.1 p.2.2).pmf y) =
          if i.1 < (scanVisits M.hS K D₀).1 p.1 p.2.1 p.2.2 then
            (M.trans p.1 p.2.1 p.2.2).pmf ((scanVisits M.hS K D₀).2 p.1 p.2.1 p.2.2 i.1)
          else 1 := fun i => by
        by_cases hi : i.1 < (scanVisits M.hS K D₀).1 p.1 p.2.1 p.2.2
        · simp only [if_pos hi, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        · simp only [if_neg hi, (M.trans p.1 p.2.1 p.2.2).sum_eq_one]
      simp_rw [hsimp]
      rw [← Finset.prod_filter]
      refine Finset.prod_bij (fun i _ => i.1)
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ heq => Fin.ext heq)
        (fun i hi => ⟨⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hcnt_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
        (fun _ _ => rfl)
    simp_rw [heach_p]
    rw [Fintype.prod_prod_type]
    have hprod_sa : ∀ h : Fin (H - 1),
        ∏ p : Fin S × Fin A, ∏ i ∈ Finset.range ((scanVisits M.hS K D₀).1 h p.1 p.2),
          (M.trans h p.1 p.2).pmf ((scanVisits M.hS K D₀).2 h p.1 p.2 i) =
        ∏ s : Fin S, ∏ a : Fin A, ∏ i ∈ Finset.range ((scanVisits M.hS K D₀).1 h s a),
          (M.trans h s a).pmf ((scanVisits M.hS K D₀).2 h s a i) :=
      fun _ => Fintype.prod_prod_type _
    simp_rw [hprod_sa]
    exact scanVisits_prod_eq M K D₀
  · -- Inconsistent with πs (I ℓ): both sides are 0
    have hLHS0 : ∑ s0 : Fin K → Fin S, ∑ tapes : TapeBank S A H K,
        (if simTapesTraj M.hH πs (I, s0, tapes) = D₀ then
          (∏ ℓ : Fin K, M.init.pmf (s0 ℓ)) *
            ∏ p : TapeIdx S A H, ∏ i : Fin K, (M.trans p.1 p.2.1 p.2.2).pmf (tapes p i)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun s0 _ => Finset.sum_eq_zero fun tapes _ => ?_
      rw [if_neg]
      intro heq
      apply hact
      have hall : ∀ (k : ℕ) (hk : k ≤ K) (ℓ : Fin k) (h : Fin H),
          ((simTapesPrefix M.hH πs I s0 tapes k hk).1.1 ℓ h).2 =
            πs (I ⟨ℓ.1, lt_of_lt_of_le ℓ.2 hk⟩) h ((simTapesPrefix M.hH πs I s0 tapes k hk).1.1 ℓ h).1 := by
        intro k
        induction k with
        | zero => intro _ ℓ; exact Fin.elim0 ℓ
        | succ r ih =>
          intro hk ℓ h
          dsimp only [simTapesPrefix]
          by_cases hℓ : ℓ.1 < r
          · have hEq : ℓ = (⟨ℓ.1, hℓ⟩ : Fin r).castSucc := Fin.ext rfl
            rw [hEq, Fin.snoc_castSucc]; exact ih (by omega) ⟨ℓ.1, hℓ⟩ h
          · have hEq : ℓ = Fin.last r := Fin.ext (by dsimp; omega)
            rw [hEq, Fin.snoc_last]; simp only [simOneEp]; rfl
      intro ℓ h
      have := hall K (le_refl K) ℓ h
      rwa [show (simTapesPrefix M.hH πs I s0 tapes K (le_refl K)).1.1 = D₀ from heq] at this
    have hRHS0 : ∏ ℓ : Fin K, (trajDist M (πs (I ℓ)).toHist).pmf (D₀ ℓ) = 0 := by
      push_neg at hact
      rcases hact with ⟨ℓ₀, h₀, hne⟩
      refine Finset.prod_eq_zero (Finset.mem_univ ℓ₀) ?_
      rw [trajDist_detPolicy_pmf, if_neg (fun hall => hne (hall h₀))]
    rw [hLHS0, hRHS0]

-- Helper: taking first m entries of iid q K has exact distribution iid q m

lemma iid_take_map {α : Type*} [Fintype α] [DecidableEq α] (q : Dist α) {m K : ℕ} (hmK : m ≤ K) :
    (Dist.iid q K).map (fun (y : Fin K → α) (i : Fin m) => y ⟨i.1, lt_of_lt_of_le i.2 hmK⟩) =
      Dist.iid q m := by
  classical
  apply Dist.ext; funext x
  simp only [Dist.map, Dist.iid, Dist.pi]
  rw [Finset.sum_filter]
  have hrew : ∑ y : Fin K → α,
      (if (fun i : Fin m => y ⟨i.1, lt_of_lt_of_le i.2 hmK⟩) = x then ∏ j : Fin K, q.pmf (y j) else 0) =
      ∑ y : Fin K → α, ∏ j : Fin K,
        (if hj : j.1 < m then (if y j = x ⟨j.1, hj⟩ then q.pmf (y j) else 0) else q.pmf (y j)) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : (fun i : Fin m => y ⟨i.1, lt_of_lt_of_le i.2 hmK⟩) = x
    · rw [if_pos hy]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs with hj h2
      · rfl
      · exfalso; exact h2 (congrFun hy ⟨j.1, hj⟩)
      · rfl
    · rw [if_neg hy]
      have hex : ∃ i : Fin m, y ⟨i.1, lt_of_lt_of_le i.2 hmK⟩ ≠ x i := by
        by_contra hall; push_neg at hall; exact hy (funext hall)
      rcases hex with ⟨i₀, hne⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨i₀.1, lt_of_lt_of_le i₀.2 hmK⟩ : Fin K)) ?_
      rw [dif_pos i₀.2, if_neg hne]
  rw [hrew]
  rw [← Fintype.prod_sum (f := fun (j : Fin K) (a : α) =>
    if hj : j.1 < m then (if a = x ⟨j.1, hj⟩ then q.pmf a else 0) else q.pmf a)]
  have hfactor : ∀ j : Fin K,
      ∑ a : α, (if hj : j.1 < m then (if a = x ⟨j.1, hj⟩ then q.pmf a else 0) else q.pmf a) =
      if hj : j.1 < m then q.pmf (x ⟨j.1, hj⟩) else 1 := fun j => by
    by_cases hj : j.1 < m
    · simp only [dif_pos hj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [dif_neg hj, q.sum_eq_one]
  simp_rw [hfactor]
  have hfilt : ∏ j : Fin K, (if hj : j.1 < m then q.pmf (x ⟨j.1, hj⟩) else 1) =
      ∏ j ∈ (Finset.univ : Finset (Fin K)).filter (fun j => j.1 < m),
        (if hj : j.1 < m then q.pmf (x ⟨j.1, hj⟩) else 1) := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ => by split_ifs <;> rfl
  rw [hfilt]
  refine Finset.prod_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
    (fun i _ => ⟨⟨i.1, lt_of_lt_of_le i.2 hmK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
    (fun j hj => by rw [dif_pos (Finset.mem_filter.mp hj).2])

-- Section 21: Lemma 4.1 (Two-Fold Subsampling Count Guarantee and Stack-of-Tapes Decoupling)

-- Pure algebra for Lemma 4.1(1) & (2)

private lemma lemma_4_1_count_algebra {Nbar iota2 : ℝ} {Naux Nmain : ℕ}
    (hNbar : 0 ≤ Nbar) (hiota : 1 ≤ iota2)
    (haux : |(Naux : ℝ) - Nbar| ≤ Real.sqrt (2 * Nbar * iota2) + iota2 / 3)
    (hmain : |(Nmain : ℝ) - Nbar| ≤ Real.sqrt (2 * Nbar * iota2) + iota2 / 3) :
    mAuxCount Naux iota2 ≤ Nmain ∧
    (100 * iota2 ≤ Nbar → (1 / 4 : ℝ) * Nbar ≤ (mAuxCount Naux iota2 : ℝ) ∧ 1 ≤ mAuxCount Naux iota2) := by
  have hiota_pos : 0 < iota2 := by linarith
  have haux_lo : Nbar - Real.sqrt (2 * Nbar * iota2) - iota2 / 3 ≤ (Naux : ℝ) := by
    linarith [(abs_le.mp haux).1]
  have haux_hi : (Naux : ℝ) ≤ Nbar + Real.sqrt (2 * Nbar * iota2) + iota2 / 3 := by
    linarith [(abs_le.mp haux).2]
  have hmain_lo : Nbar - Real.sqrt (2 * Nbar * iota2) - iota2 / 3 ≤ (Nmain : ℝ) := by
    linarith [(abs_le.mp hmain).1]
  -- Part 1: mAuxCount Naux iota2 ≤ Nmain
  have hpart1 : mAuxCount Naux iota2 ≤ Nmain := by
    have hcs : (Real.sqrt Nbar - Real.sqrt (iota2 / 2)) ^ 2 ≤ (Naux : ℝ) + 5 / 6 * iota2 := by
      have hprod : 2 * Real.sqrt Nbar * Real.sqrt (iota2 / 2) = Real.sqrt (2 * Nbar * iota2) := by
        have h2sq : (2 : ℝ) = Real.sqrt 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc 2 * Real.sqrt Nbar * Real.sqrt (iota2 / 2)
            = Real.sqrt 4 * Real.sqrt (Nbar * (iota2 / 2)) := by
              rw [mul_assoc, ← Real.sqrt_mul hNbar]; congr 1
          _ = Real.sqrt (4 * (Nbar * (iota2 / 2))) := (Real.sqrt_mul (by norm_num) _).symm
          _ = Real.sqrt (2 * Nbar * iota2) := by congr 1; ring
      have hsq1 : (Real.sqrt Nbar) ^ 2 = Nbar := Real.sq_sqrt hNbar
      have hsq2 : (Real.sqrt (iota2 / 2)) ^ 2 = iota2 / 2 := Real.sq_sqrt (by positivity)
      nlinarith
    have hsqrt_Nbar : Real.sqrt Nbar ≤ Real.sqrt (Naux : ℝ) + 2 * Real.sqrt iota2 := by
      have h1 : Real.sqrt Nbar - Real.sqrt (iota2 / 2) ≤ Real.sqrt ((Naux : ℝ) + 5 / 6 * iota2) := by
        calc Real.sqrt Nbar - Real.sqrt (iota2 / 2)
            ≤ |Real.sqrt Nbar - Real.sqrt (iota2 / 2)| := le_abs_self _
          _ = Real.sqrt ((Real.sqrt Nbar - Real.sqrt (iota2 / 2)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt ((Naux : ℝ) + 5 / 6 * iota2) := Real.sqrt_le_sqrt hcs
      have h2 : Real.sqrt ((Naux : ℝ) + 5 / 6 * iota2) ≤ Real.sqrt (Naux : ℝ) + Real.sqrt (5 / 6 * iota2) :=
        sqrt_add_le (Nat.cast_nonneg _) (by positivity)
      have h3 : Real.sqrt (5 / 6 * iota2) + Real.sqrt (iota2 / 2) ≤ 2 * Real.sqrt iota2 := by
        have ha : Real.sqrt (5 / 6 * iota2) ≤ Real.sqrt iota2 := Real.sqrt_le_sqrt (by linarith)
        have hb : Real.sqrt (iota2 / 2) ≤ Real.sqrt iota2 := Real.sqrt_le_sqrt (by linarith)
        linarith
      linarith
    have hdiff : (Naux : ℝ) - (Nmain : ℝ) ≤ 3 * Real.sqrt ((Naux : ℝ) * iota2) + 7 * iota2 := by
      have h2sqrt : Real.sqrt (2 * Nbar * iota2) = Real.sqrt (2 * iota2) * Real.sqrt Nbar := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
      have h2s2 : 2 * Real.sqrt (2 * iota2) * Real.sqrt (Naux : ℝ) ≤ 3 * Real.sqrt ((Naux : ℝ) * iota2) := by
        have heq : 2 * Real.sqrt (2 * iota2) * Real.sqrt (Naux : ℝ) =
            Real.sqrt 8 * Real.sqrt ((Naux : ℝ) * iota2) := by
          have h1 : 2 * Real.sqrt (2 * iota2) = Real.sqrt 8 * Real.sqrt iota2 := by
            have h2sq : (2 : ℝ) = Real.sqrt 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            calc 2 * Real.sqrt (2 * iota2)
                = Real.sqrt 4 * Real.sqrt (2 * iota2) := by congr 1
              _ = Real.sqrt (4 * (2 * iota2)) := (Real.sqrt_mul (by norm_num) _).symm
              _ = Real.sqrt (8 * iota2) := by congr 1; ring
              _ = Real.sqrt 8 * Real.sqrt iota2 := Real.sqrt_mul (by norm_num) _
          rw [h1, mul_assoc, ← Real.sqrt_mul (le_of_lt hiota_pos)]; congr 2; ring
        have h8 : Real.sqrt 8 ≤ 3 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by norm_num)
        rw [heq]; exact mul_le_mul_of_nonneg_right h8 (Real.sqrt_nonneg _)
      have h4s2 : 4 * Real.sqrt (2 * iota2) * Real.sqrt iota2 ≤ 6 * iota2 := by
        have heq : 4 * Real.sqrt (2 * iota2) * Real.sqrt iota2 = Real.sqrt 32 * iota2 := by
          have h1 : 4 * Real.sqrt (2 * iota2) = Real.sqrt 32 * Real.sqrt iota2 := by
            have h4sq : (4 : ℝ) = Real.sqrt 16 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            calc 4 * Real.sqrt (2 * iota2)
                = Real.sqrt 16 * Real.sqrt (2 * iota2) := by congr 1
              _ = Real.sqrt (16 * (2 * iota2)) := (Real.sqrt_mul (by norm_num) _).symm
              _ = Real.sqrt (32 * iota2) := by congr 1; ring
              _ = Real.sqrt 32 * Real.sqrt iota2 := Real.sqrt_mul (by norm_num) _
          rw [h1, mul_assoc, Real.mul_self_sqrt (le_of_lt hiota_pos)]
        have h32 : Real.sqrt 32 ≤ 6 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]; exact Real.sqrt_le_sqrt (by norm_num)
        rw [heq]; exact mul_le_mul_of_nonneg_right h32 (le_of_lt hiota_pos)
      have hmul := mul_le_mul_of_nonneg_left hsqrt_Nbar (show 0 ≤ 2 * Real.sqrt (2 * iota2) by positivity)
      linarith
    have hle_real : ((Naux : ℝ) - 3 * Real.sqrt ((Naux : ℝ) * iota2) - 7 * iota2) ≤ (Nmain : ℝ) := by linarith
    unfold mAuxCount
    have hfl : Int.floor ((Naux : ℝ) - 3 * Real.sqrt ((Naux : ℝ) * iota2) - 7 * iota2) ≤ (Nmain : ℤ) :=
      Int.floor_le_iff.mpr (by exact_mod_cast (by linarith : (Naux : ℝ) - 3 * Real.sqrt ((Naux : ℝ) * iota2) - 7 * iota2 < (Nmain : ℝ) + 1))
    omega
  -- Part 2: 100 * iota2 ≤ Nbar → (1 / 4) * Nbar ≤ mAuxCount ∧ 1 ≤ mAuxCount
  refine ⟨hpart1, fun h100 => ?_⟩
  have hdev : Real.sqrt (2 * Nbar * iota2) + iota2 / 3 ≤ 145 / 1000 * Nbar := by
    have hsq : Real.sqrt (2 * Nbar * iota2) ≤ 1415 / 10000 * Nbar := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1415 / 10000 * Nbar)]
      apply Real.sqrt_le_sqrt
      nlinarith
    linarith
  have hNaux_lo : 855 / 1000 * Nbar ≤ (Naux : ℝ) := by linarith
  have hNaux_hi : (Naux : ℝ) ≤ 1145 / 1000 * Nbar := by linarith
  have htrim : 3 * Real.sqrt ((Naux : ℝ) * iota2) + 7 * iota2 + 1 ≤ 402 / 1000 * Nbar := by
    have hsq : 3 * Real.sqrt ((Naux : ℝ) * iota2) ≤ 322 / 1000 * Nbar := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 322 / 1000 * Nbar)]
      calc 3 * Real.sqrt ((Naux : ℝ) * iota2)
          = Real.sqrt (9 * ((Naux : ℝ) * iota2)) := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_mul (by norm_num)]; norm_num
        _ ≤ Real.sqrt ((322 / 1000 * Nbar) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hfl_ge : (1 / 4 : ℝ) * Nbar ≤ (mAuxCount Naux iota2 : ℝ) := by
    unfold mAuxCount
    set x := (Naux : ℝ) - 3 * Real.sqrt ((Naux : ℝ) * iota2) - 7 * iota2
    have hx_ge : (1 / 4 : ℝ) * Nbar + 1 ≤ x := by dsimp [x]; linarith
    have hfl_gt : x - 1 < (Int.floor x : ℝ) := Int.sub_one_lt_floor x
    have hfl_nn : (0 : ℤ) ≤ Int.floor x := by
      have : (0 : ℝ) < (Int.floor x : ℝ) := by linarith
      exact_mod_cast le_of_lt this
    have hcast : ((Int.floor x).toNat : ℝ) = (Int.floor x : ℝ) := by
      have h1 : ((Int.floor x).toNat : ℤ) = Int.floor x := Int.toNat_of_nonneg hfl_nn
      exact_mod_cast h1
    rw [hcast]; linarith
  have hm1 : 1 ≤ mAuxCount Naux iota2 := by
    have : (1 : ℝ) ≤ (mAuxCount Naux iota2 : ℝ) := by linarith
    exact_mod_cast this
  exact ⟨hfl_ge, hm1⟩

-- Conditional empirical Bernstein event on a TapeBank for fixed counts mAux

def phase2PlanGood {S A H M : ℕ} (Md : MDP S A H) (Rlist : Fin M → Reward S A H)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S)) (iota2 : ℝ) : Prop :=
  ∀ (r : Fin M) (h : Fin (H - 1)) (s : Fin S) (a : Fin A), 1 ≤ m h s a →
    let Vhat := viLcbV Md.hA Md.hH m Ptilde iota2 (Rlist r) ⟨h.1 + 1, by omega⟩
    let Vund := pessEvalV Md.hH m Ptilde iota2 (Rlist r) (bellmanOptPolicy Md (Rlist r)) ⟨h.1 + 1, by omega⟩
    (|(Ptilde h s a).exp Vhat - (Md.trans h s a).exp Vhat| ≤
        empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vhat ∧
     empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vhat ≤
        Real.sqrt (12 * iota2 / (m h s a : ℝ) * (Md.trans h s a).var Vhat) +
          25 * (H : ℝ) * iota2 / (m h s a : ℝ)) ∧
    (|(Ptilde h s a).exp Vund - (Md.trans h s a).exp Vund| ≤
        empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vund ∧
     empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vund ≤
        Real.sqrt (12 * iota2 / (m h s a : ℝ) * (Md.trans h s a).var Vund) +
          25 * (H : ℝ) * iota2 / (m h s a : ℝ))

def idealKernelFromTapes {S A H K : ℕ} (hS : 0 < S)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ) (tapes : TapeBank S A H K)
    (h : Fin (H - 1)) (s : Fin S) (a : Fin A) : Dist (Fin S) :=
  if hm : 1 ≤ m h s a ∧ m h s a ≤ K then
    empDist hm.1 (fun i : Fin (m h s a) => tapes (h, s, a) ⟨i.1, lt_of_lt_of_le i.2 hm.2⟩)
  else Dist.dirac ⟨0, hS⟩

private lemma tapeBank_plan_prob_single {S A H K M : ℕ} (Md : MDP S A H)
    (Rlist : Fin M → Reward S A H)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ) (hmK : ∀ h s a, m h s a ≤ K)
    {iota2 : ℝ} (hiota2 : 1 ≤ iota2)
    (r : Fin M) (h : Fin (H - 1)) (s : Fin S) (a : Fin A) :
    (tapeBankDist Md K).prob (fun tapes =>
      let Ptilde := idealKernelFromTapes Md.hS m tapes
      let Vhat := viLcbV Md.hA Md.hH m Ptilde iota2 (Rlist r) ⟨h.1 + 1, by omega⟩
      let Vund := pessEvalV Md.hH m Ptilde iota2 (Rlist r) (bellmanOptPolicy Md (Rlist r)) ⟨h.1 + 1, by omega⟩
      1 ≤ m h s a ∧
      ¬ ((|(Ptilde h s a).exp Vhat - (Md.trans h s a).exp Vhat| ≤
            empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vhat ∧
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vhat ≤
            Real.sqrt (12 * iota2 / (m h s a : ℝ) * (Md.trans h s a).var Vhat) +
              25 * (H : ℝ) * iota2 / (m h s a : ℝ)) ∧
         (|(Ptilde h s a).exp Vund - (Md.trans h s a).exp Vund| ≤
            empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vund ∧
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vund ≤
            Real.sqrt (12 * iota2 / (m h s a : ℝ) * (Md.trans h s a).var Vund) +
              25 * (H : ℝ) * iota2 / (m h s a : ℝ)))) ≤
      8 * Real.exp (-iota2) := by
  by_cases hm1 : 1 ≤ m h s a
  · apply Dist.pi_coord_prob_le (fun p : TapeIdx S A H => Dist.iid (Md.trans p.1 p.2.1 p.2.2) K) (h, s, a)
    intro rest
    let P_at : (Fin K → Fin S) → Fin (H - 1) → Fin S → Fin A → Dist (Fin S) :=
      fun row => idealKernelFromTapes Md.hS m (Function.update rest (h, s, a) row)
    -- Vhat and Vund at stage h + 1 do not depend on row!
    let Vhat0 := viLcbV Md.hA Md.hH m (idealKernelFromTapes Md.hS m rest) iota2 (Rlist r) ⟨h.1 + 1, by omega⟩
    let Vund0 := pessEvalV Md.hH m (idealKernelFromTapes Md.hS m rest) iota2 (Rlist r)
      (bellmanOptPolicy Md (Rlist r)) ⟨h.1 + 1, by omega⟩
    have hVhat_const : ∀ row,
        viLcbV Md.hA Md.hH m (P_at row) iota2 (Rlist r) ⟨h.1 + 1, by omega⟩ = Vhat0 := fun row => by
      apply viLcbV_congr_ge
      intro h' hh'
      funext s' a'
      unfold P_at idealKernelFromTapes
      have hne : (h', s', a') ≠ (h, s, a) := fun heq => by
        have : h'.1 = h.1 := congrArg (fun p => p.1.1) heq; omega
      simp [Function.update_of_ne hne]
    have hVund_const : ∀ row,
        pessEvalV Md.hH m (P_at row) iota2 (Rlist r) (bellmanOptPolicy Md (Rlist r)) ⟨h.1 + 1, by omega⟩ = Vund0 := fun row => by
      apply pessEvalV_congr_ge
      intro h' hh'
      funext s' a'
      unfold P_at idealKernelFromTapes
      have hne : (h', s', a') ≠ (h, s, a) := fun heq => by
        have : h'.1 = h.1 := congrArg (fun p => p.1.1) heq; omega
      simp [Function.update_of_ne hne]
    have hP_at : ∀ row, P_at row h s a = empDist hm1 (fun i : Fin (m h s a) => row ⟨i.1, lt_of_lt_of_le i.2 (hmK h s a)⟩) := by
      intro row
      unfold P_at idealKernelFromTapes
      rw [dif_pos ⟨hm1, hmK h s a⟩]
      simp [Function.update_self]
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := Nat.one_le_cast.mpr Md.hH
    have heb_hat := lemma_2_4_empirical_bernstein hm1 hH1 (Md.trans h s a) Vhat0
      (viLcbV_bounds Md.hA Md.hH m _ iota2 (Rlist r) ⟨h.1 + 1, by omega⟩) hiota2
    have heb_und := lemma_2_4_empirical_bernstein hm1 hH1 (Md.trans h s a) Vund0
      (pessEvalV_bounds Md.hH m _ iota2 (Rlist r) _ ⟨h.1 + 1, by omega⟩) hiota2
    let takeM : (Fin K → Fin S) → (Fin (m h s a) → Fin S) :=
      fun row i => row ⟨i.1, lt_of_lt_of_le i.2 (hmK h s a)⟩
    have hmap := iid_take_map (Md.trans h s a) (hmK h s a)
    let BadV : (Fin S → ℝ) → (Fin (m h s a) → Fin S) → Prop := fun V y =>
      ¬ (|(empDist hm1 y).exp V - (Md.trans h s a).exp V| ≤
            empBernsteinBonus (H : ℝ) (empDist hm1 y) (m h s a) iota2 V ∧
          empBernsteinBonus (H : ℝ) (empDist hm1 y) (m h s a) iota2 V ≤
            Real.sqrt (12 * iota2 / (m h s a : ℝ) * (Md.trans h s a).var V) +
              25 * (H : ℝ) * iota2 / (m h s a : ℝ))
    have hprob_hat : (Dist.iid (Md.trans h s a) K).prob (fun row => BadV Vhat0 (takeM row)) ≤ 4 * Real.exp (-iota2) := by
      have h1 : (Dist.iid (Md.trans h s a) K).prob (fun row => BadV Vhat0 (takeM row)) =
          (Dist.iid (Md.trans h s a) (m h s a)).prob (BadV Vhat0) := by
        rw [← hmap, Dist.map_prob]
      rw [h1]; dsimp only [BadV]; rw [Dist.prob_compl]; linarith
    have hprob_und : (Dist.iid (Md.trans h s a) K).prob (fun row => BadV Vund0 (takeM row)) ≤ 4 * Real.exp (-iota2) := by
      have h1 : (Dist.iid (Md.trans h s a) K).prob (fun row => BadV Vund0 (takeM row)) =
          (Dist.iid (Md.trans h s a) (m h s a)).prob (BadV Vund0) := by
        rw [← hmap, Dist.map_prob]
      rw [h1]; dsimp only [BadV]; rw [Dist.prob_compl]; linarith
    have himp : ∀ row,
        (1 ≤ m h s a ∧
         ¬ ((|(P_at row h s a).exp (viLcbV Md.hA Md.hH m (P_at row) iota2 (Rlist r) ⟨h.1 + 1, by omega⟩) -
                (Md.trans h s a).exp (viLcbV Md.hA Md.hH m (P_at row) iota2 (Rlist r) ⟨h.1 + 1, by omega⟩)| ≤
              empBernsteinBonus (H : ℝ) (P_at row h s a) (m h s a) iota2
                (viLcbV Md.hA Md.hH m (P_at row) iota2 (Rlist r) ⟨h.1 + 1, by omega⟩) ∧
            empBernsteinBonus (H : ℝ) (P_at row h s a) (m h s a) iota2
                (viLcbV Md.hA Md.hH m (P_at row) iota2 (Rlist r) ⟨h.1 + 1, by omega⟩) ≤
              Real.sqrt (12 * iota2 / (m h s a : ℝ) * (Md.trans h s a).var
                (viLcbV Md.hA Md.hH m (P_at row) iota2 (Rlist r) ⟨h.1 + 1, by omega⟩)) +
                25 * (H : ℝ) * iota2 / (m h s a : ℝ)) ∧
           (|(P_at row h s a).exp (pessEvalV Md.hH m (P_at row) iota2 (Rlist r) (bellmanOptPolicy Md (Rlist r)) ⟨h.1 + 1, by omega⟩) -
                (Md.trans h s a).exp (pessEvalV Md.hH m (P_at row) iota2 (Rlist r) (bellmanOptPolicy Md (Rlist r)) ⟨h.1 + 1, by omega⟩)| ≤
              empBernsteinBonus (H : ℝ) (P_at row h s a) (m h s a) iota2
                (pessEvalV Md.hH m (P_at row) iota2 (Rlist r) (bellmanOptPolicy Md (Rlist r)) ⟨h.1 + 1, by omega⟩) ∧
            empBernsteinBonus (H : ℝ) (P_at row h s a) (m h s a) iota2
                (pessEvalV Md.hH m (P_at row) iota2 (Rlist r) (bellmanOptPolicy Md (Rlist r)) ⟨h.1 + 1, by omega⟩) ≤
              Real.sqrt (12 * iota2 / (m h s a : ℝ) * (Md.trans h s a).var
                (pessEvalV Md.hH m (P_at row) iota2 (Rlist r) (bellmanOptPolicy Md (Rlist r)) ⟨h.1 + 1, by omega⟩)) +
                25 * (H : ℝ) * iota2 / (m h s a : ℝ)))) →
        BadV Vhat0 (takeM row) ∨ BadV Vund0 (takeM row) := by
      intro row ⟨_, hnot⟩
      rw [hVhat_const row, hVund_const row, hP_at row] at hnot
      rw [or_iff_not_imp_left]; intro h1
      dsimp only [BadV] at h1 ⊢
      rw [not_not] at h1
      intro h2; exact hnot ⟨h1, h2⟩
    exact ((Dist.iid (Md.trans h s a) K).prob_mono himp).trans
      (((Dist.iid (Md.trans h s a) K).prob_or_le _ _).trans (by linarith))
  · have hzero : (tapeBankDist Md K).prob (fun tapes =>
        let Ptilde := idealKernelFromTapes Md.hS m tapes
        let Vhat := viLcbV Md.hA Md.hH m Ptilde iota2 (Rlist r) ⟨h.1 + 1, by omega⟩
        let Vund := pessEvalV Md.hH m Ptilde iota2 (Rlist r) (bellmanOptPolicy Md (Rlist r)) ⟨h.1 + 1, by omega⟩
        1 ≤ m h s a ∧
        ¬ ((|(Ptilde h s a).exp Vhat - (Md.trans h s a).exp Vhat| ≤
              empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vhat ∧
            empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vhat ≤
              Real.sqrt (12 * iota2 / (m h s a : ℝ) * (Md.trans h s a).var Vhat) +
                25 * (H : ℝ) * iota2 / (m h s a : ℝ)) ∧
           (|(Ptilde h s a).exp Vund - (Md.trans h s a).exp Vund| ≤
              empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vund ∧
            empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vund ≤
              Real.sqrt (12 * iota2 / (m h s a : ℝ) * (Md.trans h s a).var Vund) +
                25 * (H : ℝ) * iota2 / (m h s a : ℝ)))) ≤ 0 := by
      calc _ ≤ (tapeBankDist Md K).prob (fun _ => False) :=
            (tapeBankDist Md K).prob_mono fun _ h' => hm1 h'.1
        _ = 0 := by simp [Dist.prob]
    exact hzero.trans (by positivity)

-- Binomial count concentration for a single i.i.d. dataset of K trajectories

private lemma phase2_count_conc {S A H K : ℕ} (_Md : MDP S A H) (hK : 1 ≤ K)
    (q : Dist (Traj S A H)) {iota2 : ℝ} (hiota2 : 0 < iota2) :
    (Dist.iid q K).prob (fun D =>
      ∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A),
        let Nbar := (K : ℝ) * q.prob (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a)
        |(empCount D h s a : ℝ) - Nbar| ≤ Real.sqrt (2 * Nbar * iota2) + iota2 / 3) ≥
      1 - 2 * (S : ℝ) * (A : ℝ) * (H : ℝ) * Real.exp (-iota2) := by
  classical
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsingle : ∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A),
      (Dist.iid q K).prob (fun D =>
        let Nbar := (K : ℝ) * q.prob (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a)
        Real.sqrt (2 * Nbar * iota2) + iota2 / 3 < |(empCount D h s a : ℝ) - Nbar|) ≤
        2 * Real.exp (-iota2) := by
    intro h s a
    let X : Traj S A H → ℝ := fun τ => if (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a then 1 else 0
    have hX0 : ∀ τ, 0 ≤ X τ := fun τ => by dsimp [X]; split_ifs <;> norm_num
    have hX1 : ∀ τ, X τ ≤ 1 := fun τ => by dsimp [X]; split_ifs <;> norm_num
    have hXexp : q.exp X = q.prob (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a) := by
      rw [Dist.prob_eq_exp_indicator]; congr 1; funext τ; dsimp only [X]; split_ifs <;> rfl
    have hXvar : q.var X ≤ q.exp X := by
      rw [Dist.var_eq_sub_sq]
      have hsq : (fun τ => (X τ) ^ 2) = X := funext fun τ => by dsimp [X]; split_ifs <;> norm_num
      rw [hsq]; linarith [sq_nonneg (q.exp X)]
    have hb := iid_bernstein q hK X (B := 1) (by norm_num) hX0 hX1 hiota2
    refine ((Dist.iid q K).prob_mono ?_).trans hb
    intro D hgt
    have hsum : (∑ ℓ : Fin K, X (D ℓ)) = (empCount D h s a : ℝ) := by
      unfold empCount; simp only [X, Finset.sum_boole]
    rw [hsum, hXexp]
    have habs : |(empCount D h s a : ℝ) / (K : ℝ) - q.prob (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a)| =
        |(empCount D h s a : ℝ) - (K : ℝ) * q.prob (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a)| / (K : ℝ) := by
      calc |(empCount D h s a : ℝ) / (K : ℝ) - q.prob (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a)|
          = |((empCount D h s a : ℝ) - (K : ℝ) * q.prob (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a)) / (K : ℝ)| := by
            congr 1; rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hK_pos)]
        _ = |(empCount D h s a : ℝ) - (K : ℝ) * q.prob (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a)| / |(K : ℝ)| := abs_div _ _
        _ = _ := by rw [abs_of_pos hK_pos]
    rw [habs, le_div_iff₀ hK_pos]
    have hsq_le : Real.sqrt (2 * q.var X * iota2 / (K : ℝ)) * (K : ℝ) ≤
        Real.sqrt (2 * ((K : ℝ) * q.prob (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a)) * iota2) := by
      calc Real.sqrt (2 * q.var X * iota2 / (K : ℝ)) * (K : ℝ)
          = Real.sqrt (2 * q.var X * iota2 / (K : ℝ)) * Real.sqrt ((K : ℝ) ^ 2) := by
            rw [Real.sqrt_sq (le_of_lt hK_pos)]
        _ = Real.sqrt (2 * q.var X * iota2 / (K : ℝ) * (K : ℝ) ^ 2) :=
            (Real.sqrt_mul (by have := q.var_nonneg X; positivity) _).symm
        _ ≤ Real.sqrt (2 * ((K : ℝ) * q.prob (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a)) * iota2) := by
            apply Real.sqrt_le_sqrt
            have hrew : 2 * q.var X * iota2 / (K : ℝ) * (K : ℝ) ^ 2 = 2 * ((K : ℝ) * q.var X) * iota2 := by
              field_simp [ne_of_gt hK_pos]
            rw [hrew, ← hXexp]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXvar (le_of_lt hK_pos)) (by norm_num))
              (le_of_lt hiota2)
    have hlin_eq : 1 * iota2 / (3 * (K : ℝ)) * (K : ℝ) = iota2 / 3 := by
      field_simp [ne_of_gt hK_pos]
    have hmul : (Real.sqrt (2 * q.var X * iota2 / (K : ℝ)) + 1 * iota2 / (3 * (K : ℝ))) * (K : ℝ) =
        Real.sqrt (2 * q.var X * iota2 / (K : ℝ)) * (K : ℝ) + 1 * iota2 / (3 * (K : ℝ)) * (K : ℝ) := by ring
    linarith
  have hfail : (Dist.iid q K).prob (fun D => ¬ ∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A),
      let Nbar := (K : ℝ) * q.prob (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a)
      |(empCount D h s a : ℝ) - Nbar| ≤ Real.sqrt (2 * Nbar * iota2) + iota2 / 3) ≤
      2 * (S : ℝ) * (A : ℝ) * (H : ℝ) * Real.exp (-iota2) := by
    let Bad : (Fin K → Traj S A H) → Prop := fun D =>
      ∃ p ∈ (Finset.univ : Finset (Fin (H - 1) × Fin S × Fin A)),
        let Nbar := (K : ℝ) * q.prob (fun τ => (τ ⟨p.1.1, by omega⟩).1 = p.2.1 ∧ (τ ⟨p.1.1, by omega⟩).2 = p.2.2)
        Real.sqrt (2 * Nbar * iota2) + iota2 / 3 < |(empCount D p.1 p.2.1 p.2.2 : ℝ) - Nbar|
    have himp : ∀ D, (¬ ∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A),
        let Nbar := (K : ℝ) * q.prob (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a)
        |(empCount D h s a : ℝ) - Nbar| ≤ Real.sqrt (2 * Nbar * iota2) + iota2 / 3) → Bad D := by
      intro D hnot; push_neg at hnot; rcases hnot with ⟨h, s, a, hgt⟩
      exact ⟨(h, s, a), Finset.mem_univ _, lt_of_not_ge hgt⟩
    calc (Dist.iid q K).prob _ ≤ (Dist.iid q K).prob Bad := (Dist.iid q K).prob_mono himp
      _ ≤ ∑ p : Fin (H - 1) × Fin S × Fin A, 2 * Real.exp (-iota2) :=
          ((Dist.iid q K).prob_exists_le Finset.univ _).trans
            (Finset.sum_le_sum fun p _ => hsingle p.1 p.2.1 p.2.2)
      _ = ((H - 1 : ℕ) : ℝ) * (S : ℝ) * (A : ℝ) * (2 * Real.exp (-iota2)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]; ring
      _ ≤ 2 * (S : ℝ) * (A : ℝ) * (H : ℝ) * Real.exp (-iota2) := by
          have hHm : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (Nat.sub_le H 1)
          have hfac : 0 ≤ (S : ℝ) * (A : ℝ) * (2 * Real.exp (-iota2)) := by positivity
          have hrew : ((H - 1 : ℕ) : ℝ) * (S : ℝ) * (A : ℝ) * (2 * Real.exp (-iota2)) =
              ((H - 1 : ℕ) : ℝ) * ((S : ℝ) * (A : ℝ) * (2 * Real.exp (-iota2))) := by ring
          have hrew2 : 2 * (S : ℝ) * (A : ℝ) * (H : ℝ) * Real.exp (-iota2) =
              (H : ℝ) * ((S : ℝ) * (A : ℝ) * (2 * Real.exp (-iota2))) := by ring
          rw [hrew, hrew2]; exact mul_le_mul_of_nonneg_right hHm hfac
  have hnot := Dist.prob_compl (Dist.iid q K) (fun D => ∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A),
    let Nbar := (K : ℝ) * q.prob (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a)
    |(empCount D h s a : ℝ) - Nbar| ≤ Real.sqrt (2 * Nbar * iota2) + iota2 / 3)
  linarith

-- Full Phase 2 Good Event (Lemma 4.1)

def phase2GoodEvent {S A H K M : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Md : MDP S A H) (Rlist : Fin M → Reward S A H)
    (πs : ι → DetPolicy S A H) (iota2 : ℝ)
    (Daux Dmain : Fin K → Traj S A H) : Prop :=
  (∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A),
    mAuxCount (empCount Daux h s a) iota2 ≤ empCount Dmain h s a) ∧
  (∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A),
    let Nbar := (K : ℝ) * ((EpisodeKernel.ofMixture πs).trajDist Md).prob
      (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a)
    100 * iota2 ≤ Nbar →
      (1 / 4 : ℝ) * Nbar ≤ (mEffCount Daux Dmain iota2 h s a : ℝ) ∧
      1 ≤ mEffCount Daux Dmain iota2 h s a) ∧
  phase2PlanGood Md Rlist (mEffCount Daux Dmain iota2) (empKernelMain Md.hS Daux Dmain iota2) iota2

private lemma prod_prob_fst {α β : Type*} [Fintype α] [Fintype β]
    (P : Dist α) (Q : Dist β) (E : α → Prop) :
    (P.prod Q).prob (fun x => E x.1) = P.prob E := by
  classical
  simp only [Dist.prob, Dist.prod_pmf]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hE : E a
  · simp only [if_pos hE, ← Finset.mul_sum, Q.sum_eq_one, mul_one]
  · simp only [if_neg hE, Finset.sum_const_zero]

private lemma prod_prob_snd {α β : Type*} [Fintype α] [Fintype β]
    (P : Dist α) (Q : Dist β) (F : β → Prop) :
    (P.prod Q).prob (fun x => F x.2) = Q.prob F := by
  classical
  simp only [Dist.prob, Dist.prod_pmf]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hF : F b
  · simp only [if_pos hF, ← Finset.sum_mul, P.sum_eq_one, one_mul]
  · simp only [if_neg hF, Finset.sum_const_zero]

theorem lemma_4_1_phase2_subsampling {S A H K M : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Md : MDP S A H) (hK : 1 ≤ K) (hM : 1 ≤ M) (Rlist : Fin M → Reward S A H)
    (πs : ι → DetPolicy S A H) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let iota2 := alg2Iota2 S A H M δ
    let q := (EpisodeKernel.ofMixture πs).trajDist Md
    (Dist.prod (Dist.iid q K) (Dist.iid q K)).prob
        (fun p => phase2GoodEvent Md Rlist πs iota2 p.1 p.2) ≥ 1 - δ / 2 := by
  classical
  intro iota2 q
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := Nat.one_le_cast.mpr Md.hS
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := Nat.one_le_cast.mpr Md.hA
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := Nat.one_le_cast.mpr Md.hH
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hSAHM_ge1 : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) := by
    have h1 : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith
    have h2 : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) := by nlinarith
    nlinarith
  have hiota2_ge1 : 1 ≤ iota2 := by
    have harg : Real.exp 1 ≤ 24 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) / δ := by
      have hnum : (24 : ℝ) ≤ 24 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) := by nlinarith
      have hdiv : (24 : ℝ) ≤ 24 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) / δ := by
        rw [le_div_iff₀ hδ0]; nlinarith
      linarith [exp_one_lt_2719]
    have hlog := Real.log_le_log (Real.exp_pos 1) harg
    rwa [Real.log_exp] at hlog
  have hiota2_pos : 0 < iota2 := by linarith
  let P_tape := Dist.prod (Dist.iid q K) (tapeFullDist (ι := ι) Md K)
  let mapProj : (Fin K → Traj S A H) × ((Fin K → ι) × (Fin K → Fin S) × TapeBank S A H K) →
      (Fin K → Traj S A H) × (Fin K → Traj S A H) := fun x => (x.1, simTapesTraj Md.hH πs x.2)
  have hpush : P_tape.map mapProj = Dist.prod (Dist.iid q K) (Dist.iid q K) := by
    apply Dist.ext; funext ⟨D1, D2⟩
    have h2 := congrArg (fun d => d.pmf D2) (simTapes_pushforward_eq_iid Md πs)
    simp only [Dist.map, Dist.prod_pmf, P_tape, mapProj] at h2 ⊢
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single D1]
    · simp only [true_and, Prod.mk.injEq]
      rw [← Finset.sum_filter, ← Finset.mul_sum, h2]
    · intro x1 _ hne
      refine Finset.sum_eq_zero fun x2 _ => ?_
      rw [if_neg (fun h => hne (Prod.mk.inj h).1)]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  rw [← hpush, Dist.map_prob]
  -- Define E_aux, E_main, and E_plan on the coupled space P_tape
  let CntOk (D : Fin K → Traj S A H) : Prop :=
    ∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A),
      let Nbar := (K : ℝ) * q.prob (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a)
      |(empCount D h s a : ℝ) - Nbar| ≤ Real.sqrt (2 * Nbar * iota2) + iota2 / 3
  let PlanOk (Daux : Fin K → Traj S A H) (tapes : TapeBank S A H K) : Prop :=
    let m := fun h s a => mAuxCount (empCount Daux h s a) iota2
    phase2PlanGood Md Rlist m (idealKernelFromTapes Md.hS m tapes) iota2
  -- Show CntOk x.1 ∧ CntOk (simTapesTraj x.2) ∧ PlanOk x.1 x.2.2.2 → phase2GoodEvent (mapProj x)
  have himp_good : ∀ x, CntOk x.1 ∧ CntOk (simTapesTraj Md.hH πs x.2) ∧ PlanOk x.1 x.2.2.2 →
      phase2GoodEvent Md Rlist πs iota2 (mapProj x).1 (mapProj x).2 := by
    rintro ⟨Daux, I, s0, tapes⟩ ⟨haux, hmain, hplan⟩
    set Dmain := simTapesTraj Md.hH πs (I, s0, tapes)
    have hcnt_all : ∀ h s a, mAuxCount (empCount Daux h s a) iota2 ≤ empCount Dmain h s a ∧
        (100 * iota2 ≤ (K : ℝ) * q.prob (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a) →
          (1 / 4 : ℝ) * ((K : ℝ) * q.prob (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a)) ≤
            (mAuxCount (empCount Daux h s a) iota2 : ℝ) ∧
          1 ≤ mAuxCount (empCount Daux h s a) iota2) := fun h s a =>
      lemma_4_1_count_algebra (mul_nonneg (Nat.cast_nonneg _) (Dist.prob_nonneg _ _)) hiota2_ge1
        (haux h s a) (hmain h s a)
    have hm_eq : mEffCount Daux Dmain iota2 = fun h s a => mAuxCount (empCount Daux h s a) iota2 := by
      funext h s a; unfold mEffCount; rw [if_pos (hcnt_all h s a).1]
    have hP_eq : empKernelMain Md.hS Daux Dmain iota2 =
        idealKernelFromTapes Md.hS (fun h s a => mAuxCount (empCount Daux h s a) iota2) tapes := by
      funext h s a
      unfold empKernelMain empKernelFromArr idealKernelFromTapes
      rw [hm_eq]
      have hscan := simTapesPrefix_scan Md.hS Md.hH πs I s0 tapes K (le_refl K)
      have hm_le_cnt : mAuxCount (empCount Daux h s a) iota2 ≤
          (simTapesPrefix Md.hH πs I s0 tapes K (le_refl K)).1.2 h s a := by
        rw [hscan.1, scanVisits_count_eq_empCount]; exact (hcnt_all h s a).1
      have hm_le_K : mAuxCount (empCount Daux h s a) iota2 ≤ K :=
        le_trans hm_le_cnt ((simTapesPrefix Md.hH πs I s0 tapes K (le_refl K)).2 h s a)
      by_cases hm1 : 1 ≤ mAuxCount (empCount Daux h s a) iota2
      · rw [dif_pos hm1, dif_pos ⟨hm1, hm_le_K⟩]
        congr 1; funext i
        exact hscan.2 h s a i.1 (lt_of_lt_of_le i.2 hm_le_cnt)
      · rw [dif_neg hm1, dif_neg (fun h' => hm1 h'.1)]
    refine ⟨fun h s a => (hcnt_all h s a).1, fun h s a h100 => ?_, ?_⟩
    · rw [hm_eq]; exact (hcnt_all h s a).2 h100
    · dsimp only [mapProj]; rw [hm_eq, hP_eq]; exact hplan
  -- Bound failure probabilities of the three events
  have hf_aux : P_tape.prob (fun x => ¬ CntOk x.1) ≤ 2 * (S : ℝ) * (A : ℝ) * (H : ℝ) * Real.exp (-iota2) := by
    have heq : P_tape.prob (fun x => ¬ CntOk x.1) = (Dist.iid q K).prob (fun D => ¬ CntOk D) :=
      prod_prob_fst (Dist.iid q K) (tapeFullDist (ι := ι) Md K) (fun D => ¬ CntOk D)
    rw [heq, Dist.prob_compl]; linarith [phase2_count_conc Md hK q hiota2_pos]
  have hf_main : P_tape.prob (fun x => ¬ CntOk (simTapesTraj Md.hH πs x.2)) ≤
      2 * (S : ℝ) * (A : ℝ) * (H : ℝ) * Real.exp (-iota2) := by
    have heq : P_tape.prob (fun x => ¬ CntOk (simTapesTraj Md.hH πs x.2)) =
        (Dist.iid q K).prob (fun D => ¬ CntOk D) := by
      have h1 : P_tape.prob (fun x => ¬ CntOk (simTapesTraj Md.hH πs x.2)) =
          (tapeFullDist (ι := ι) Md K).prob (fun ω => ¬ CntOk (simTapesTraj Md.hH πs ω)) :=
        prod_prob_snd (Dist.iid q K) (tapeFullDist (ι := ι) Md K) (fun ω => ¬ CntOk (simTapesTraj Md.hH πs ω))
      rw [h1, ← Dist.map_prob (tapeFullDist (ι := ι) Md K) (simTapesTraj Md.hH πs) (fun D => ¬ CntOk D),
        simTapes_pushforward_eq_iid Md πs]
    rw [heq, Dist.prob_compl]; linarith [phase2_count_conc Md hK q hiota2_pos]
  have hf_plan : P_tape.prob (fun x => ¬ PlanOk x.1 x.2.2.2) ≤
      8 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) * Real.exp (-iota2) := by
    have hper_aux : ∀ Daux : Fin K → Traj S A H,
        (tapeBankDist Md K).prob (fun tapes => ¬ PlanOk Daux tapes) ≤
          8 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) * Real.exp (-iota2) := by
      intro Daux
      let m := fun h s a => mAuxCount (empCount Daux h s a) iota2
      have hmK : ∀ h s a, m h s a ≤ K := fun h s a => by
        have hcntK : empCount Daux h s a ≤ K := (Finset.card_filter_le _ _).trans (by simp)
        unfold m mAuxCount
        have hfl : Int.floor ((empCount Daux h s a : ℝ) - 3 * Real.sqrt ((empCount Daux h s a : ℝ) * iota2) - 7 * iota2) ≤ (K : ℤ) :=
          Int.floor_le_iff.mpr (by
            have h1 : (empCount Daux h s a : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hcntK
            have h2 : 0 ≤ 3 * Real.sqrt ((empCount Daux h s a : ℝ) * iota2) := by positivity
            rw [Int.cast_natCast]; linarith)
        omega
      let Bad : TapeBank S A H K → Prop := fun tapes =>
        ∃ p ∈ (Finset.univ : Finset (Fin M × Fin (H - 1) × Fin S × Fin A)),
          let Ptilde := idealKernelFromTapes Md.hS m tapes
          let Vhat := viLcbV Md.hA Md.hH m Ptilde iota2 (Rlist p.1) ⟨p.2.1.1 + 1, by omega⟩
          let Vund := pessEvalV Md.hH m Ptilde iota2 (Rlist p.1) (bellmanOptPolicy Md (Rlist p.1)) ⟨p.2.1.1 + 1, by omega⟩
          1 ≤ m p.2.1 p.2.2.1 p.2.2.2 ∧
          ¬ ((|(Ptilde p.2.1 p.2.2.1 p.2.2.2).exp Vhat - (Md.trans p.2.1 p.2.2.1 p.2.2.2).exp Vhat| ≤
                empBernsteinBonus (H : ℝ) (Ptilde p.2.1 p.2.2.1 p.2.2.2) (m p.2.1 p.2.2.1 p.2.2.2) iota2 Vhat ∧
              empBernsteinBonus (H : ℝ) (Ptilde p.2.1 p.2.2.1 p.2.2.2) (m p.2.1 p.2.2.1 p.2.2.2) iota2 Vhat ≤
                Real.sqrt (12 * iota2 / (m p.2.1 p.2.2.1 p.2.2.2 : ℝ) * (Md.trans p.2.1 p.2.2.1 p.2.2.2).var Vhat) +
                  25 * (H : ℝ) * iota2 / (m p.2.1 p.2.2.1 p.2.2.2 : ℝ)) ∧
             (|(Ptilde p.2.1 p.2.2.1 p.2.2.2).exp Vund - (Md.trans p.2.1 p.2.2.1 p.2.2.2).exp Vund| ≤
                empBernsteinBonus (H : ℝ) (Ptilde p.2.1 p.2.2.1 p.2.2.2) (m p.2.1 p.2.2.1 p.2.2.2) iota2 Vund ∧
              empBernsteinBonus (H : ℝ) (Ptilde p.2.1 p.2.2.1 p.2.2.2) (m p.2.1 p.2.2.1 p.2.2.2) iota2 Vund ≤
                Real.sqrt (12 * iota2 / (m p.2.1 p.2.2.1 p.2.2.2 : ℝ) * (Md.trans p.2.1 p.2.2.1 p.2.2.2).var Vund) +
                  25 * (H : ℝ) * iota2 / (m p.2.1 p.2.2.1 p.2.2.2 : ℝ)))
      have himp : ∀ tapes, ¬ PlanOk Daux tapes → Bad tapes := by
        intro tapes hnot
        by_contra hno
        apply hnot; intro r h s a hm1
        by_contra hbad
        exact hno ⟨(r, h, s, a), Finset.mem_univ _, hm1, hbad⟩
      calc (tapeBankDist Md K).prob (fun tapes => ¬ PlanOk Daux tapes)
          ≤ (tapeBankDist Md K).prob Bad := (tapeBankDist Md K).prob_mono himp
        _ ≤ ∑ p : Fin M × Fin (H - 1) × Fin S × Fin A, 8 * Real.exp (-iota2) :=
            ((tapeBankDist Md K).prob_exists_le Finset.univ _).trans
              (Finset.sum_le_sum fun p _ => tapeBank_plan_prob_single Md Rlist m hmK hiota2_ge1 p.1 p.2.1 p.2.2.1 p.2.2.2)
        _ = (M : ℝ) * ((H - 1 : ℕ) : ℝ) * (S : ℝ) * (A : ℝ) * (8 * Real.exp (-iota2)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul]; ring
        _ ≤ 8 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) * Real.exp (-iota2) := by
            have hHm : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (Nat.sub_le H 1)
            have hfac : 0 ≤ (M : ℝ) * (S : ℝ) * (A : ℝ) * (8 * Real.exp (-iota2)) := by positivity
            have hrew1 : (M : ℝ) * ((H - 1 : ℕ) : ℝ) * (S : ℝ) * (A : ℝ) * (8 * Real.exp (-iota2)) =
                ((H - 1 : ℕ) : ℝ) * ((M : ℝ) * (S : ℝ) * (A : ℝ) * (8 * Real.exp (-iota2))) := by ring
            have hrew2 : 8 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) * Real.exp (-iota2) =
                (H : ℝ) * ((M : ℝ) * (S : ℝ) * (A : ℝ) * (8 * Real.exp (-iota2))) := by ring
            rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_right hHm hfac
    have hprod_eval : P_tape.prob (fun x => ¬ PlanOk x.1 x.2.2.2) =
        (Dist.iid q K).exp (fun Daux => (tapeBankDist Md K).prob (fun tapes => ¬ PlanOk Daux tapes)) := by
      dsimp only [P_tape]
      rw [Dist.prod_prob]
      congr 1; funext Daux
      dsimp only [tapeFullDist]
      exact (prod_prob_snd _ _ (fun y : (Fin K → Fin S) × TapeBank S A H K => ¬ PlanOk Daux y.2)).trans
        (prod_prob_snd _ _ (fun tapes => ¬ PlanOk Daux tapes))
    rw [hprod_eval]
    exact Dist.exp_le_const _ hper_aux
  have hfail_total : P_tape.prob (fun x => ¬ phase2GoodEvent Md Rlist πs iota2 (mapProj x).1 (mapProj x).2) ≤ δ / 2 := by
    have hnot_imp : ∀ x, ¬ phase2GoodEvent Md Rlist πs iota2 (mapProj x).1 (mapProj x).2 →
        (¬ CntOk x.1) ∨ (¬ CntOk (simTapesTraj Md.hH πs x.2)) ∨ (¬ PlanOk x.1 x.2.2.2) := by
      intro x hnot; by_contra h; push_neg at h; exact hnot (himp_good x h)
    have h1 : P_tape.prob (fun x => ¬ phase2GoodEvent Md Rlist πs iota2 (mapProj x).1 (mapProj x).2) ≤
        P_tape.prob (fun x => ¬ CntOk x.1) +
        P_tape.prob (fun x => ¬ CntOk (simTapesTraj Md.hH πs x.2)) +
        P_tape.prob (fun x => ¬ PlanOk x.1 x.2.2.2) := by
      calc P_tape.prob _ ≤ P_tape.prob (fun x => (¬ CntOk x.1) ∨ (¬ CntOk (simTapesTraj Md.hH πs x.2)) ∨ (¬ PlanOk x.1 x.2.2.2)) :=
            P_tape.prob_mono hnot_imp
        _ ≤ P_tape.prob (fun x => ¬ CntOk x.1) +
            P_tape.prob (fun x => (¬ CntOk (simTapesTraj Md.hH πs x.2)) ∨ (¬ PlanOk x.1 x.2.2.2)) := P_tape.prob_or_le _ _
        _ ≤ _ := by linarith [P_tape.prob_or_le (fun x => ¬ CntOk (simTapesTraj Md.hH πs x.2)) (fun x => ¬ PlanOk x.1 x.2.2.2)]
    have hcoeff : 4 * (S : ℝ) * (A : ℝ) * (H : ℝ) * Real.exp (-iota2) +
        8 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) * Real.exp (-iota2) ≤
        12 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) * Real.exp (-iota2) := by
      have h4le : 4 * (S : ℝ) * (A : ℝ) * (H : ℝ) ≤ 4 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) := by
        have hfac : 0 ≤ 4 * (S : ℝ) * (A : ℝ) * (H : ℝ) := by positivity
        nlinarith
      nlinarith [Real.exp_pos (-iota2)]
    have hexp_eq : 12 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) * Real.exp (-iota2) = δ / 2 := by
      have harg_pos : 0 < 24 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) / δ := by positivity
      dsimp only [iota2, alg2Iota2]
      rw [Real.exp_neg, Real.exp_log harg_pos, inv_div]
      have hne : (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) ≠ 0 := by positivity
      field_simp [hne]; ring
    linarith
  have hnot := Dist.prob_compl P_tape (fun x => phase2GoodEvent Md Rlist πs iota2 (mapProj x).1 (mapProj x).2)
  linarith

-- Section 22: Lemma 4.2 (Monotonicity, Pessimism, and Stopping-Time Error Telescoping)

lemma lemma_4_2_sandwich_and_pessimism {S A H : ℕ} (M : MDP S A H)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S))
    {iota2 : ℝ} (hiota2 : 0 < iota2) (r : Reward S A H)
    (hbern : ∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A), 1 ≤ m h s a →
      let Vhat := viLcbV M.hA M.hH m Ptilde iota2 r ⟨h.1 + 1, by omega⟩
      let Vund := pessEvalV M.hH m Ptilde iota2 r (bellmanOptPolicy M r) ⟨h.1 + 1, by omega⟩
      |(Ptilde h s a).exp Vhat - (M.trans h s a).exp Vhat| ≤
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vhat ∧
      |(Ptilde h s a).exp Vund - (M.trans h s a).exp Vund| ≤
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vund) :
    let πstar := bellmanOptPolicy M r
    let πhat := viLcbPolicy M.hA M.hH m Ptilde iota2 r
    (∀ (h : Fin H) (s : Fin S),
      0 ≤ pessEvalV M.hH m Ptilde iota2 r πstar h s ∧
      pessEvalV M.hH m Ptilde iota2 r πstar h s ≤ viLcbV M.hA M.hH m Ptilde iota2 r h s ∧
      viLcbV M.hA M.hH m Ptilde iota2 r h s ≤ detPolicyV M r πhat h s ∧
      detPolicyV M r πhat h s ≤ bellmanV M r h s) ∧
    (∀ (h : Fin (H - 1)) (s : Fin S),
      pessEvalV M.hH m Ptilde iota2 r πstar ⟨h.1, by omega⟩ s ≤
        r.val ⟨h.1, by omega⟩ s (πstar ⟨h.1, by omega⟩ s) +
          (M.trans h s (πstar ⟨h.1, by omega⟩ s)).exp (pessEvalV M.hH m Ptilde iota2 r πstar ⟨h.1 + 1, by omega⟩)) ∧
    (∀ s : Fin S, pessEvalV M.hH m Ptilde iota2 r πstar ⟨H - 1, Nat.sub_lt M.hH Nat.one_pos⟩ s ≤ 1) := by
  intro πstar πhat
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := Nat.one_le_cast.mpr M.hH
  have hVhat_le_bell : ∀ h s, detPolicyV M r πhat h s ≤ bellmanV M r h s := by
    have hind : ∀ d (hd : d < H) (s : Fin S),
        detPolicyV M r πhat ⟨H - 1 - d, by omega⟩ s ≤ bellmanV M r ⟨H - 1 - d, by omega⟩ s := by
      intro d
      induction d with
      | zero =>
        intro hd s
        have hEq : (⟨H - 1 - 0, by omega⟩ : Fin H) = ⟨H - 1, by omega⟩ := rfl
        rw [hEq, detPolicyV_last, bellmanV_last]
        exact le_maxFin M.hA _ _
      | succ d' ih =>
        intro hd s
        let h0 : Fin (H - 1) := ⟨H - 1 - (d' + 1), by omega⟩
        have hEq : (⟨H - 1 - (d' + 1), by omega⟩ : Fin H) = ⟨h0.1, by have := h0.2; omega⟩ := rfl
        have hnext : (⟨h0.1 + 1, by have := h0.2; omega⟩ : Fin H) = ⟨H - 1 - d', by omega⟩ := Fin.ext (by dsimp [h0]; omega)
        rw [hEq, detPolicyV_step, bellmanV_step]
        have h1 : r.val ⟨h0.1, by have := h0.2; omega⟩ s (πhat ⟨h0.1, by have := h0.2; omega⟩ s) +
            (M.trans h0 s (πhat ⟨h0.1, by have := h0.2; omega⟩ s)).exp (detPolicyV M r πhat ⟨h0.1 + 1, by have := h0.2; omega⟩) ≤
            r.val ⟨h0.1, by have := h0.2; omega⟩ s (πhat ⟨h0.1, by have := h0.2; omega⟩ s) +
            (M.trans h0 s (πhat ⟨h0.1, by have := h0.2; omega⟩ s)).exp (bellmanV M r ⟨h0.1 + 1, by have := h0.2; omega⟩) :=
          add_le_add_left (Dist.exp_mono _ fun s' => by rw [hnext]; exact ih (by omega) s') _
        exact h1.trans (le_maxFin M.hA (fun a => r.val ⟨h0.1, by have := h0.2; omega⟩ s a +
          (M.trans h0 s a).exp (bellmanV M r ⟨h0.1 + 1, by have := h0.2; omega⟩)) _)
    intro h s
    have hEq : (⟨H - 1 - (H - 1 - h.1), by omega⟩ : Fin H) = h := Fin.ext (by dsimp; omega)
    have := hind (H - 1 - h.1) (by omega) s; rwa [hEq] at this
  -- Backward induction for Vunder ≤ Vhat ≤ V^{πhat}
  have hind : ∀ d (hd : d < H) (s : Fin S),
      pessEvalV M.hH m Ptilde iota2 r πstar ⟨H - 1 - d, by omega⟩ s ≤
        viLcbV M.hA M.hH m Ptilde iota2 r ⟨H - 1 - d, by omega⟩ s ∧
      viLcbV M.hA M.hH m Ptilde iota2 r ⟨H - 1 - d, by omega⟩ s ≤
        detPolicyV M r πhat ⟨H - 1 - d, by omega⟩ s := by
    intro d
    induction d with
    | zero =>
      intro hd s
      have hEq : (⟨H - 1 - 0, by omega⟩ : Fin H) = ⟨H - 1, by omega⟩ := rfl
      rw [hEq, pessEvalV_last, viLcbV_last, detPolicyV_last]
      have hopt_last : r.val ⟨H - 1, by omega⟩ s (πstar ⟨H - 1, by omega⟩ s) =
          maxFin M.hA (r.val ⟨H - 1, by omega⟩ s) := by
        have h1 := bellmanOptPolicy_detPolicyV_eq M r ⟨H - 1, by omega⟩ s
        rw [detPolicyV_last, bellmanV_last] at h1; exact h1
      have hhat_last : r.val ⟨H - 1, by omega⟩ s (πhat ⟨H - 1, by omega⟩ s) =
          maxFin M.hA (r.val ⟨H - 1, by omega⟩ s) := by
        have hQ : viLcbQ M.hA M.hH m Ptilde iota2 r ⟨H - 1, by omega⟩ s = r.val ⟨H - 1, by omega⟩ s := by
          funext a; unfold viLcbQ; rw [dif_neg (by dsimp; omega)]
        dsimp only [πhat, viLcbPolicy]; rw [hQ]; rfl
      rw [hopt_last, hhat_last]; exact ⟨le_refl _, le_refl _⟩
    | succ d' ih =>
      intro hd s
      let h0 : Fin (H - 1) := ⟨H - 1 - (d' + 1), by omega⟩
      have hEq : (⟨H - 1 - (d' + 1), by omega⟩ : Fin H) = ⟨h0.1, by have := h0.2; omega⟩ := rfl
      have hnext : (⟨h0.1 + 1, by have := h0.2; omega⟩ : Fin H) = ⟨H - 1 - d', by omega⟩ := Fin.ext (by dsimp [h0]; omega)
      rw [hEq]
      constructor
      · -- Vunder ≤ Vhat via Lemma 2.4(1) monotonicity
        rw [pessEvalV_step, viLcbV_step]
        let astar := πstar ⟨h0.1, by have := h0.2; omega⟩ s
        have hle_Q : viLcbQStep m Ptilde iota2 r h0 (pessEvalV M.hH m Ptilde iota2 r πstar ⟨h0.1 + 1, by have := h0.2; omega⟩) s astar ≤
            viLcbQStep m Ptilde iota2 r h0 (viLcbV M.hA M.hH m Ptilde iota2 r ⟨h0.1 + 1, by have := h0.2; omega⟩) s astar := by
          unfold viLcbQStep
          split_ifs with hm0
          · exact le_refl 0
          · have hm1 : 1 ≤ m h0 s astar := Nat.pos_of_ne_zero hm0
            have ha_pos : 0 < 8 * iota2 / (m h0 s astar : ℝ) := by positivity
            have hmon := lemma_2_4_monotone hH1 ha_pos (Ptilde h0 s astar)
              (pessEvalV_bounds M.hH m Ptilde iota2 r πstar ⟨h0.1 + 1, by have := h0.2; omega⟩)
              (viLcbV_bounds M.hA M.hH m Ptilde iota2 r ⟨h0.1 + 1, by have := h0.2; omega⟩)
              (fun s' => by rw [hnext]; exact (ih (by omega) s').1)
            have hrew : ∀ V, (Ptilde h0 s astar).exp V -
                empBernsteinBonus (H : ℝ) (Ptilde h0 s astar) (m h0 s astar) iota2 V =
                bernsteinOp (H : ℝ) (8 * iota2 / (m h0 s astar : ℝ)) (Ptilde h0 s astar) V -
                  2 * (8 * iota2 / (m h0 s astar : ℝ)) * (H : ℝ) := fun V => by
              unfold empBernsteinBonus bernsteinOp; ring
            rw [add_sub_assoc, hrew, add_sub_assoc, hrew]
            exact min_le_min_left _ (max_le_max_left 0 (add_le_add_left (sub_le_sub_right hmon _) _))
        exact hle_Q.trans (le_maxFin M.hA _ astar)
      · -- Vhat ≤ V^{πhat}
        have hh0 := h0.2
        let ahat := πhat ⟨h0.1, by omega⟩ s
        have hVhat_eq : viLcbV M.hA M.hH m Ptilde iota2 r ⟨h0.1, by omega⟩ s =
            viLcbQStep m Ptilde iota2 r h0 (viLcbV M.hA M.hH m Ptilde iota2 r ⟨h0.1 + 1, by omega⟩) s ahat := by
          rw [viLcbV_eq_maxFin_Q]
          have h1 : maxFin M.hA (viLcbQ M.hA M.hH m Ptilde iota2 r ⟨h0.1, by omega⟩ s) =
              viLcbQ M.hA M.hH m Ptilde iota2 r ⟨h0.1, by omega⟩ s ahat := rfl
          rw [h1]; unfold viLcbQ; rw [dif_pos h0.2]
        rw [hVhat_eq, detPolicyV_step]
        unfold viLcbQStep
        by_cases hm0 : m h0 s ahat = 0
        · rw [if_pos hm0]
          exact add_nonneg (r.nonneg _ _ _) (Dist.exp_nonneg _ fun s' => (detPolicyV_bounds M r πhat _ s').1)
        · rw [if_neg hm0]
          have hm1 : 1 ≤ m h0 s ahat := Nat.pos_of_ne_zero hm0
          by_cases hpos : 0 ≤ r.val ⟨h0.1, by omega⟩ s ahat +
              (Ptilde h0 s ahat).exp (viLcbV M.hA M.hH m Ptilde iota2 r ⟨h0.1 + 1, by omega⟩) -
              empBernsteinBonus (H : ℝ) (Ptilde h0 s ahat) (m h0 s ahat) iota2
                (viLcbV M.hA M.hH m Ptilde iota2 r ⟨h0.1 + 1, by omega⟩)
          · have hb := (abs_le.mp (hbern h0 s ahat hm1).1).2
            have hih_exp : (M.trans h0 s ahat).exp (viLcbV M.hA M.hH m Ptilde iota2 r ⟨h0.1 + 1, by omega⟩) ≤
                (M.trans h0 s ahat).exp (detPolicyV M r πhat ⟨h0.1 + 1, by omega⟩) :=
              Dist.exp_mono _ fun s' => by rw [hnext]; exact (ih (by omega) s').2
            calc min (H : ℝ) (max 0 _) ≤ max 0 _ := min_le_right _ _
              _ = r.val ⟨h0.1, by omega⟩ s ahat +
                    (Ptilde h0 s ahat).exp (viLcbV M.hA M.hH m Ptilde iota2 r ⟨h0.1 + 1, by omega⟩) -
                    empBernsteinBonus (H : ℝ) (Ptilde h0 s ahat) (m h0 s ahat) iota2
                      (viLcbV M.hA M.hH m Ptilde iota2 r ⟨h0.1 + 1, by omega⟩) := max_eq_right hpos
              _ ≤ r.val ⟨h0.1, by omega⟩ s ahat +
                    (M.trans h0 s ahat).exp (viLcbV M.hA M.hH m Ptilde iota2 r ⟨h0.1 + 1, by omega⟩) := by linarith
              _ ≤ r.val ⟨h0.1, by omega⟩ s ahat +
                    (M.trans h0 s ahat).exp (detPolicyV M r πhat ⟨h0.1 + 1, by omega⟩) := by linarith
          · rw [max_eq_left (le_of_not_ge hpos), min_eq_right (Nat.cast_nonneg H)]
            exact add_nonneg (r.nonneg _ _ _) (Dist.exp_nonneg _ fun s' => (detPolicyV_bounds M r πhat _ s').1)
  have hsand : ∀ h s, 0 ≤ pessEvalV M.hH m Ptilde iota2 r πstar h s ∧
      pessEvalV M.hH m Ptilde iota2 r πstar h s ≤ viLcbV M.hA M.hH m Ptilde iota2 r h s ∧
      viLcbV M.hA M.hH m Ptilde iota2 r h s ≤ detPolicyV M r πhat h s ∧
      detPolicyV M r πhat h s ≤ bellmanV M r h s := fun h s => by
    have hEq : (⟨H - 1 - (H - 1 - h.1), by omega⟩ : Fin H) = h := Fin.ext (by dsimp; omega)
    have h12 := hind (H - 1 - h.1) (by omega) s; rw [hEq] at h12
    exact ⟨(pessEvalV_bounds M.hH m Ptilde iota2 r πstar h s).1, h12.1, h12.2, hVhat_le_bell h s⟩
  refine ⟨hsand, ?_, fun s => by rw [pessEvalV_last]; exact r.le_one _ _ _⟩
  intro h s
  rw [pessEvalV_step]
  let astar := πstar ⟨h.1, by omega⟩ s
  unfold viLcbQStep
  by_cases hm0 : m h s astar = 0
  · rw [if_pos hm0]
    exact add_nonneg (r.nonneg _ _ _)
      (Dist.exp_nonneg _ fun s' => (pessEvalV_bounds M.hH m Ptilde iota2 r πstar _ s').1)
  · rw [if_neg hm0]
    have hm1 : 1 ≤ m h s astar := Nat.pos_of_ne_zero hm0
    by_cases hpos : 0 ≤ r.val ⟨h.1, by omega⟩ s astar +
        (Ptilde h s astar).exp (pessEvalV M.hH m Ptilde iota2 r πstar ⟨h.1 + 1, by omega⟩) -
        empBernsteinBonus (H : ℝ) (Ptilde h s astar) (m h s astar) iota2
          (pessEvalV M.hH m Ptilde iota2 r πstar ⟨h.1 + 1, by omega⟩)
    · have hb := (abs_le.mp (hbern h s astar hm1).2).2
      calc min (H : ℝ) (max 0 _) ≤ max 0 _ := min_le_right _ _
        _ = _ := max_eq_right hpos
        _ ≤ _ := by linarith
    · rw [max_eq_left (le_of_not_ge hpos), min_eq_right (Nat.cast_nonneg H)]
      exact add_nonneg (r.nonneg _ _ _)
        (Dist.exp_nonneg _ fun s' => (pessEvalV_bounds M.hH m Ptilde iota2 r πstar _ s').1)

theorem lemma_4_2_stopping_time_subopt {S A H : ℕ} (M : MDP S A H)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S))
    {iota2 : ℝ} (hiota2 : 0 < iota2) (r : Reward S A H)
    (hbern : ∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A), 1 ≤ m h s a →
      let Vhat := viLcbV M.hA M.hH m Ptilde iota2 r ⟨h.1 + 1, by omega⟩
      let Vund := pessEvalV M.hH m Ptilde iota2 r (bellmanOptPolicy M r) ⟨h.1 + 1, by omega⟩
      |(Ptilde h s a).exp Vhat - (M.trans h s a).exp Vhat| ≤
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vhat ∧
      |(Ptilde h s a).exp Vund - (M.trans h s a).exp Vund| ≤
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vund)
    (U : Fin (H - 1) → Fin S → Fin A → Prop) [∀ h s a, Decidable (U h s a)]
    (hU_cov : ∀ h s a, ¬ U h s a → 1 ≤ m h s a) :
    let πstar := bellmanOptPolicy M r
    let πhat := viLcbPolicy M.hA M.hH m Ptilde iota2 r
    optValue M r - policyValue M r πhat.toHist ≤
      (H : ℝ) * (trajDist M πstar.toHist).prob (fun τ => hitTime U τ < H - 1) +
      ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        if ¬ U h s a then
          2 * occupancy M πstar.toHist ⟨h.1, by omega⟩ s a *
            empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2
              (pessEvalV M.hH m Ptilde iota2 r πstar ⟨h.1 + 1, by omega⟩)
        else 0 := by
  classical
  intro πstar πhat
  have h42 := lemma_4_2_sandwich_and_pessimism M m Ptilde hiota2 r hbern
  let Vstar := detPolicyV M r πstar
  let Vund := pessEvalV M.hH m Ptilde iota2 r πstar
  let Z : Fin H → Fin S → ℝ := fun h s => Vstar h s - Vund h s
  have hZ_rng : ∀ h s, 0 ≤ Z h s ∧ Z h s ≤ (H : ℝ) := fun h s => by
    dsimp only [Z, Vstar, Vund]
    have hs := h42.1 h s
    have hVeq := bellmanOptPolicy_detPolicyV_eq M r h s
    have hVb := detPolicyV_bounds M r πstar h s
    exact ⟨by linarith, by linarith⟩
  have hZ_last : ∀ s, Z ⟨H - 1, Nat.sub_lt M.hH Nat.one_pos⟩ s = 0 := fun s => by
    dsimp only [Z, Vstar, Vund]
    rw [detPolicyV_last, pessEvalV_last]; ring
  -- Pointwise one-step bound (Eq 4.1) on (h, s, π*_h(s)) ∉ U
  have hstep_pt : ∀ (h : Fin (H - 1)) (s : Fin S), ¬ U h s (πstar ⟨h.1, by omega⟩ s) →
      Z ⟨h.1, by omega⟩ s ≤ (M.trans h s (πstar ⟨h.1, by omega⟩ s)).exp (Z ⟨h.1 + 1, by omega⟩) +
        2 * empBernsteinBonus (H : ℝ) (Ptilde h s (πstar ⟨h.1, by omega⟩ s))
          (m h s (πstar ⟨h.1, by omega⟩ s)) iota2 (Vund ⟨h.1 + 1, by omega⟩) := by
    intro h s hnotU
    let astar := πstar ⟨h.1, by omega⟩ s
    have hm1 : 1 ≤ m h s astar := hU_cov h s astar hnotU
    have hm_ne : m h s astar ≠ 0 := Nat.ne_of_gt hm1
    have hb_abs := abs_le.mp (hbern h s astar hm1).2
    have hVund_le_Vstar : ∀ s', Vund ⟨h.1 + 1, by omega⟩ s' ≤ Vstar ⟨h.1 + 1, by omega⟩ s' := fun s' => by
      have h1 := h42.1 ⟨h.1 + 1, by omega⟩ s'
      have h2 := bellmanOptPolicy_detPolicyV_eq M r ⟨h.1 + 1, by omega⟩ s'
      linarith
    have hraw_le_H : r.val ⟨h.1, by omega⟩ s astar + (Ptilde h s astar).exp (Vund ⟨h.1 + 1, by omega⟩) -
        empBernsteinBonus (H : ℝ) (Ptilde h s astar) (m h s astar) iota2 (Vund ⟨h.1 + 1, by omega⟩) ≤ (H : ℝ) := by
      have h1 : (Ptilde h s astar).exp (Vund ⟨h.1 + 1, by omega⟩) -
          empBernsteinBonus (H : ℝ) (Ptilde h s astar) (m h s astar) iota2 (Vund ⟨h.1 + 1, by omega⟩) ≤
          (M.trans h s astar).exp (Vund ⟨h.1 + 1, by omega⟩) := by linarith [hb_abs.2]
      have h2 : (M.trans h s astar).exp (Vund ⟨h.1 + 1, by omega⟩) ≤
          (M.trans h s astar).exp (Vstar ⟨h.1 + 1, by omega⟩) := Dist.exp_mono _ hVund_le_Vstar
      have h3 : r.val ⟨h.1, by omega⟩ s astar + (M.trans h s astar).exp (Vstar ⟨h.1 + 1, by omega⟩) =
          Vstar ⟨h.1, by omega⟩ s := (detPolicyV_step M r πstar h s).symm
      have h4 := (detPolicyV_bounds M r πstar ⟨h.1, by omega⟩ s).2
      linarith
    have hVund_ge : r.val ⟨h.1, by omega⟩ s astar + (Ptilde h s astar).exp (Vund ⟨h.1 + 1, by omega⟩) -
        empBernsteinBonus (H : ℝ) (Ptilde h s astar) (m h s astar) iota2 (Vund ⟨h.1 + 1, by omega⟩) ≤
        Vund ⟨h.1, by omega⟩ s := by
      dsimp only [Vund]; rw [pessEvalV_step]; unfold viLcbQStep; rw [if_neg hm_ne]
      have hmax_le_H : max 0 (r.val ⟨h.1, by omega⟩ s astar + (Ptilde h s astar).exp (Vund ⟨h.1 + 1, by omega⟩) -
          empBernsteinBonus (H : ℝ) (Ptilde h s astar) (m h s astar) iota2 (Vund ⟨h.1 + 1, by omega⟩)) ≤ (H : ℝ) :=
        max_le (Nat.cast_nonneg H) hraw_le_H
      rw [min_eq_right hmax_le_H]; exact le_max_right _ _
    dsimp only [Z, Vstar]
    rw [detPolicyV_step M r πstar h s, Dist.exp_sub]
    linarith [hb_abs.1]
  -- Telescoping along trajectories of π*
  let Pπ := trajDist M πstar.toHist
  have htel_step : ∀ h : Fin (H - 1),
      Pπ.exp (fun τ => if h.1 < hitTime U τ then Z ⟨h.1, by omega⟩ (τ ⟨h.1, by omega⟩).1 else 0) ≤
      Pπ.exp (fun τ => if h.1 < hitTime U τ then Z ⟨h.1 + 1, by omega⟩ (τ ⟨h.1 + 1, by omega⟩).1 else 0) +
      Pπ.exp (fun τ => if h.1 < hitTime U τ then
        2 * empBernsteinBonus (H : ℝ) (Ptilde h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2)
          (m h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2) iota2 (Vund ⟨h.1 + 1, by omega⟩) else 0) := by
    intro h
    -- {h.1 < hitTime U τ} depends ONLY on prefix 0..h
    let noHitPre : (Fin (h.1 + 1) → Fin S × Fin A) → Prop :=
      fun pre => ∀ j : Fin (h.1 + 1), ¬ U ⟨j.1, by omega⟩ (pre j).1 (pre j).2
    have hhit_iff : ∀ τ : Traj S A H, h.1 < hitTime U τ ↔ noHitPre (fun j => τ ⟨j.1, by omega⟩) := by
      intro τ; constructor
      · intro hlt j hj
        have hle := hitTime_le_of_mem U τ ⟨j.1, by omega⟩ hj
        dsimp only at hle; omega
      · intro hno
        by_contra hle; push_neg at hle
        have hltH : hitTime U τ < H - 1 := lt_of_le_of_lt hle h.2
        have hfind : ∃ h0 : Fin (H - 1), h0.1 = hitTime U τ ∧ U h0 (τ ⟨h0.1, by omega⟩).1 (τ ⟨h0.1, by omega⟩).2 := by
          by_cases hex : ∃ j : Fin (H - 1), U j (τ ⟨j.1, by omega⟩).1 (τ ⟨j.1, by omega⟩).2
          · let hexN : ∃ k : ℕ, ∃ hk : k < H - 1, U ⟨k, hk⟩ (τ ⟨k, by omega⟩).1 (τ ⟨k, by omega⟩).2 :=
              ⟨(Classical.choose hex).1, (Classical.choose hex).2, Classical.choose_spec hex⟩
            have heq_ht : hitTime U τ = Nat.find hexN := by simp only [hitTime, hex, ↓reduceDIte]
            exact ⟨⟨Nat.find hexN, (Nat.find_spec hexN).1⟩, heq_ht.symm, (Nat.find_spec hexN).2⟩
          · have heq_ht : hitTime U τ = H - 1 := by simp only [hitTime, hex, ↓reduceDIte]
            omega
        rcases hfind with ⟨h0, hh0_eq, hu0⟩
        exact hno ⟨h0.1, by omega⟩ hu0
    have hstep_exp := trajDist_prefix_step_exp M πstar.toHist h
      (fun pre s' => if noHitPre pre then Z ⟨h.1 + 1, by omega⟩ s' else 0)
    have hE_next : Pπ.exp (fun τ => if h.1 < hitTime U τ then Z ⟨h.1 + 1, by omega⟩ (τ ⟨h.1 + 1, by omega⟩).1 else 0) =
        Pπ.exp (fun τ => if h.1 < hitTime U τ then
          (M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).exp (Z ⟨h.1 + 1, by omega⟩) else 0) := by
      calc Pπ.exp (fun τ => if h.1 < hitTime U τ then Z ⟨h.1 + 1, by omega⟩ (τ ⟨h.1 + 1, by omega⟩).1 else 0)
          = Pπ.exp (fun τ => if noHitPre (fun j => τ ⟨j.1, by omega⟩) then Z ⟨h.1 + 1, by omega⟩ (τ ⟨h.1 + 1, by omega⟩).1 else 0) := by
            congr 1; funext τ; simp [hhit_iff τ]
        _ = Pπ.exp (fun τ => (M.trans h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2).exp
              (fun s' => if noHitPre (fun j => τ ⟨j.1, by omega⟩) then Z ⟨h.1 + 1, by omega⟩ s' else 0)) := hstep_exp
        _ = _ := by
            congr 1; funext τ
            by_cases hc : noHitPre (fun j => τ ⟨j.1, by omega⟩)
            · simp only [if_pos hc, if_pos ((hhit_iff τ).mpr hc)]
            · simp only [if_neg hc, if_neg (fun h' => hc ((hhit_iff τ).mp h')), Dist.exp_const]
    rw [hE_next, ← Pπ.exp_add]
    apply Pπ.exp_mono_support
    intro τ hτ
    have hact : ∀ hh : Fin H, (τ hh).2 = πstar hh (τ hh).1 := by
      dsimp only [Pπ] at hτ; rw [trajDist_detPolicy_pmf] at hτ
      by_contra hnot; rw [if_neg hnot] at hτ; exact lt_irrefl 0 hτ
    by_cases hc : h.1 < hitTime U τ
    · rw [if_pos hc, if_pos hc, if_pos hc]
      have hnotU : ¬ U h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2 :=
        ((hhit_iff τ).mp hc) ⟨h.1, Nat.lt_succ_self _⟩
      rw [hact ⟨h.1, by omega⟩] at hnotU ⊢
      exact hstep_pt h (τ ⟨h.1, by omega⟩).1 hnotU
    · rw [if_neg hc, if_neg hc, if_neg hc, add_zero]
  -- Telescope from h = 0 to H - 1
  have htel_sum : Pπ.exp (fun τ => Z ⟨0, M.hH⟩ (τ ⟨0, M.hH⟩).1) ≤
      ∑ h : Fin (H - 1), Pπ.exp (fun τ => if hitTime U τ = h.1 then Z ⟨h.1, by omega⟩ (τ ⟨h.1, by omega⟩).1 else 0) +
      ∑ h : Fin (H - 1), Pπ.exp (fun τ => if h.1 < hitTime U τ then
        2 * empBernsteinBonus (H : ℝ) (Ptilde h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2)
          (m h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2) iota2 (Vund ⟨h.1 + 1, by omega⟩) else 0) := by
    let gE : ℕ → ℝ := fun j => if hj : j < H then
      Pπ.exp (fun τ => if j ≤ hitTime U τ then Z ⟨j, hj⟩ (τ ⟨j, hj⟩).1 else 0) else 0
    have hg0 : gE 0 = Pπ.exp (fun τ => Z ⟨0, M.hH⟩ (τ ⟨0, M.hH⟩).1) := by
      dsimp only [gE]; rw [dif_pos M.hH]; congr 1; funext τ; simp
    have hgLast : gE (H - 1) = 0 := by
      dsimp only [gE]; rw [dif_pos (Nat.sub_lt M.hH Nat.one_pos)]; simp_rw [hZ_last]; simp [Dist.exp]
    have hg_step : ∀ h : Fin (H - 1),
        gE h.1 - gE (h.1 + 1) ≤
        Pπ.exp (fun τ => if hitTime U τ = h.1 then Z ⟨h.1, by omega⟩ (τ ⟨h.1, by omega⟩).1 else 0) +
        Pπ.exp (fun τ => if h.1 < hitTime U τ then
          2 * empBernsteinBonus (H : ℝ) (Ptilde h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2)
            (m h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2) iota2 (Vund ⟨h.1 + 1, by omega⟩) else 0) := by
      intro h
      dsimp only [gE]
      rw [dif_pos (by omega), dif_pos (by omega)]
      have hsplit : Pπ.exp (fun τ => if h.1 ≤ hitTime U τ then Z ⟨h.1, by omega⟩ (τ ⟨h.1, by omega⟩).1 else 0) =
          Pπ.exp (fun τ => if hitTime U τ = h.1 then Z ⟨h.1, by omega⟩ (τ ⟨h.1, by omega⟩).1 else 0) +
          Pπ.exp (fun τ => if h.1 < hitTime U τ then Z ⟨h.1, by omega⟩ (τ ⟨h.1, by omega⟩).1 else 0) := by
        rw [← Pπ.exp_add]; congr 1; funext τ
        by_cases h1 : hitTime U τ = h.1
        · rw [if_pos (le_of_eq h1.symm), if_pos h1, if_neg (by omega), add_zero]
        · by_cases h2 : h.1 < hitTime U τ
          · rw [if_pos (le_of_lt h2), if_neg h1, if_pos h2, zero_add]
          · rw [if_neg (by omega), if_neg h1, if_neg h2, add_zero]
      have hnext_eq : (fun τ => if h.1 < hitTime U τ then Z ⟨h.1 + 1, by omega⟩ (τ ⟨h.1 + 1, by omega⟩).1 else 0) =
          fun τ => if h.1 + 1 ≤ hitTime U τ then Z ⟨h.1 + 1, by omega⟩ (τ ⟨h.1 + 1, by omega⟩).1 else 0 := by
        funext τ; simp [Nat.succ_le_iff]
      have hst := htel_step h; rw [hnext_eq] at hst
      linarith
    have hsum_tel : gE 0 - gE (H - 1) = ∑ h : Fin (H - 1), (gE h.1 - gE (h.1 + 1)) := by
      have hIco : ∑ h : Fin (H - 1), (gE (h.1 + 1) - gE h.1) = ∑ j ∈ Finset.Ico 0 (H - 1), (gE (j + 1) - gE j) :=
        Finset.sum_bij (fun h _ => h.1) (fun h _ => Finset.mem_Ico.mpr ⟨Nat.zero_le _, h.2⟩)
          (fun _ _ _ _ heq => Fin.ext heq)
          (fun j hj => ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      have hneg : ∑ h : Fin (H - 1), (gE h.1 - gE (h.1 + 1)) = - ∑ h : Fin (H - 1), (gE (h.1 + 1) - gE h.1) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hneg, hIco, sum_Ico_sub_succ gE 0 (H - 1) (Nat.zero_le _)]; ring
    have h0_eq : gE 0 = gE 0 - gE (H - 1) := by rw [hgLast, sub_zero]
    rw [← hg0, h0_eq, hsum_tel, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun h _ => hg_step h
  -- Bound the two sums and relate LHS to E[Z_0]
  have hLHS : optValue M r - policyValue M r πhat.toHist ≤ Pπ.exp (fun τ => Z ⟨0, M.hH⟩ (τ ⟨0, M.hH⟩).1) := by
    have hE0 : Pπ.exp (fun τ => Z ⟨0, M.hH⟩ (τ ⟨0, M.hH⟩).1) = M.init.exp (Z ⟨0, M.hH⟩) := by
      have hm := trajPrefix_marginal M πstar.toHist 1 H M.hH (le_refl H) (fun ρ => Z ⟨0, M.hH⟩ (ρ ⟨0, by omega⟩).1)
      have hst := trajPrefixPMF_sum_step M πstar.toHist 0 M.hH (fun _ sa => Z ⟨0, M.hH⟩ sa.1)
      simp only [↓reduceDIte, trajPrefixPMF, one_mul, Dist.exp_const] at hst
      have h1 : ∑ _pre : Fin 0 → Fin S × Fin A, M.init.exp (Z ⟨0, M.hH⟩) = M.init.exp (Z ⟨0, M.hH⟩) := by simp
      rw [h1] at hst
      exact hm.trans (by simpa [trajPrefixDist, Dist.exp] using hst)
    rw [hE0]
    unfold optValue
    rw [policyValue_detPolicy_eq_init_exp M r πstar, policyValue_detPolicy_eq_init_exp M r πhat]
    rw [← M.init.exp_sub]
    apply M.init.exp_mono; intro s
    have h1 := h42.1 ⟨0, M.hH⟩ s
    dsimp only [Z, Vstar, Vund]; linarith
  have hterm1 : ∑ h : Fin (H - 1), Pπ.exp (fun τ => if hitTime U τ = h.1 then Z ⟨h.1, by omega⟩ (τ ⟨h.1, by omega⟩).1 else 0) ≤
      (H : ℝ) * Pπ.prob (fun τ => hitTime U τ < H - 1) := by
    rw [Dist.prob_eq_exp_indicator, ← Pπ.exp_const_mul]
    rw [← Dist.exp_sum]
    apply Pπ.exp_mono; intro τ
    by_cases hlt : hitTime U τ < H - 1
    · rw [if_pos hlt, mul_one]
      let h0 : Fin (H - 1) := ⟨hitTime U τ, hlt⟩
      rw [Finset.sum_eq_single h0]
      · simp only [h0, ↓reduceIte]; exact (hZ_rng _ _).2
      · intro h _ hne; rw [if_neg (fun heq => hne (Fin.ext heq.symm))]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · rw [if_neg hlt, mul_zero]
      have h0 : ∑ h : Fin (H - 1), (if hitTime U τ = h.1 then Z ⟨h.1, by omega⟩ (τ ⟨h.1, by omega⟩).1 else 0) = 0 :=
        Finset.sum_eq_zero fun h _ => if_neg (by omega)
      rw [h0]
  have hterm2 : ∑ h : Fin (H - 1), Pπ.exp (fun τ => if h.1 < hitTime U τ then
        2 * empBernsteinBonus (H : ℝ) (Ptilde h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2)
          (m h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2) iota2 (Vund ⟨h.1 + 1, by omega⟩) else 0) ≤
      ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        if ¬ U h s a then
          2 * occupancy M πstar.toHist ⟨h.1, by omega⟩ s a *
            empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 (Vund ⟨h.1 + 1, by omega⟩)
        else 0 := by
    refine Finset.sum_le_sum fun h _ => ?_
    have hmono : Pπ.exp (fun τ => if h.1 < hitTime U τ then
          2 * empBernsteinBonus (H : ℝ) (Ptilde h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2)
            (m h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2) iota2 (Vund ⟨h.1 + 1, by omega⟩) else 0) ≤
        Pπ.exp (fun τ => if ¬ U h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2 then
          2 * empBernsteinBonus (H : ℝ) (Ptilde h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2)
            (m h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2) iota2 (Vund ⟨h.1 + 1, by omega⟩) else 0) := by
      apply Pπ.exp_mono; intro τ
      have hb_nn : 0 ≤ empBernsteinBonus (H : ℝ) (Ptilde h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2)
          (m h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2) iota2 (Vund ⟨h.1 + 1, by omega⟩) := by
        unfold empBernsteinBonus
        exact add_nonneg (Real.sqrt_nonneg _) (by positivity)
      by_cases hlt : h.1 < hitTime U τ
      · have hnotU : ¬ U h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2 := fun hu => by
          have := hitTime_le_of_mem U τ h hu; omega
        rw [if_pos hlt, if_pos hnotU]
      · rw [if_neg hlt]; split_ifs <;> linarith
    refine hmono.trans_eq ?_
    rw [exp_stage_eq_sum_occupancy M πstar.toHist ⟨h.1, by omega⟩
      (fun s a => if ¬ U h s a then
        2 * empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 (Vund ⟨h.1 + 1, by omega⟩) else 0)]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  linarith

-- Section 23: Complete Algorithm 2 RewardAgnosticLearner Assembly

def alg2ExplorerMain {S A H M : ℕ} (hA : 0 < A) (hH : 1 ≤ H) (eps δ : ℝ)
    (hL0 : 0 < alg2L0 H eps)
    (hK0 : 0 < alg2K0 S A H M eps δ) (hlam2 : 0 < alg2Lam2 S A H M eps δ) :
    AdaptiveExplorer S A H (alg2K S A H M eps δ + (alg2K S A H M eps δ + alg2K S A H M eps δ)) :=
  let L₀ := alg2L0 H eps
  let K₀ := alg2K0 S A H M eps δ
  let K := alg2K S A H M eps δ
  let rules := alg2Rule S A H L₀ hH (alg2Lam2 S A H M eps δ) (alg2Lam0 S A H M eps δ) hlam2
  let E1 : AdaptiveExplorer S A H K := phase1Explorer hA rules (alg2Iota1 S A H M eps δ)
  letI : Nonempty (Fin L₀ × Fin K₀) := ⟨(⟨0, hL0⟩, ⟨0, hK0⟩)⟩
  concatExplorer E1 fun D1 =>
    let Kmix := EpisodeKernel.ofMixture (phase1MixPolicies hA rules (alg2Iota1 S A H M eps δ) D1)
    concatExplorer (iidExplorer Kmix K) (fun _ => iidExplorer Kmix K)

def alg2PlannerMain {S A H M : ℕ} (hS : 0 < S) (hA : 0 < A) (hH : 1 ≤ H)
    (eps δ : ℝ) :
    (Fin (alg2K S A H M eps δ + (alg2K S A H M eps δ + alg2K S A H M eps δ)) → Traj S A H) →
    (Fin M → Reward S A H) → (Fin M → DetPolicy S A H) :=
  fun D Rlist r =>
    let p1 := splitTrajEquiv D
    let p2 := splitTrajEquiv p1.2
    let Daux := p2.1
    let Dmain := p2.2
    let iota2 := alg2Iota2 S A H M δ
    viLcbPolicy hA hH (mEffCount Daux Dmain iota2) (empKernelMain hS Daux Dmain iota2) iota2 (Rlist r)

def alg2Learner {S A H M : ℕ} (hS : 0 < S) (hA : 0 < A) (hH : 1 ≤ H)
    (eps δ : ℝ)
    (hK0 : 2 ≤ H → 2 ≤ A → 0 < alg2K0 S A H M eps δ)
    (hlam2 : 2 ≤ H → 2 ≤ A → 0 < alg2Lam2 S A H M eps δ) :
    RewardAgnosticLearner S A H M :=
  if hHA : 2 ≤ H ∧ 2 ≤ A then
    { budget := alg2K S A H M eps δ + (alg2K S A H M eps δ + alg2K S A H M eps δ)
      explore := alg2ExplorerMain hA hH eps δ (by unfold alg2L0; omega) (hK0 hHA.1 hHA.2) (hlam2 hHA.1 hHA.2)
      plan := alg2PlannerMain hS hA hH eps δ }
  else
    { budget := 0
      explore := ⟨fun k _ => Fin.elim0 k⟩
      plan := fun _ Rlist r h s => argmaxFin hA ((Rlist r).val h s) }

end

end FrontierRL.RewardAgnostic160

namespace FrontierRL.RewardAgnostic160

noncomputable section

-- Section 24: Elementary Exponential Bounds and Step 1 Closed-Form Parameter Verification

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp4 : Real.exp 1 < (2 : ℝ) ^ 2 := by
    have h := exp_one_lt_2719; norm_num at h ⊢; linarith
  have hlog := Real.log_lt_log (Real.exp_pos 1) hexp4
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma exp_gt_34_of_ge_4 {x : ℝ} (hx : 4 ≤ x) : 34 < Real.exp x := by
  have h4 : (34 : ℝ) < Real.exp 4 := by
    have h1 : (2.718 : ℝ) < Real.exp 1 := exp_one_gt_2718
    have hpow : (2.718 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp4] at hpow
    linarith [show (34 : ℝ) < (2.718 : ℝ) ^ 4 by norm_num]
  exact lt_of_lt_of_le h4 (Real.exp_le_exp.mpr hx)

private lemma exp_21_gt_72e8 : (7.2e8 : ℝ) < Real.exp 21 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) exp_one_gt_2718
  have h3 : (19 : ℝ) < Real.exp 3 := by
    have hpow : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have hEq : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hEq] at hpow
    linarith [show (19 : ℝ) < (2.7 : ℝ) ^ 3 by norm_num]
  have h21 : (19 : ℝ) ^ 7 < (Real.exp 3) ^ 7 := pow_lt_pow_left₀ h3 (by norm_num) (by norm_num)
  have hEq21 : (Real.exp 3) ^ 7 = Real.exp 21 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hEq21] at h21
  linarith [show (7.2e8 : ℝ) < (19 : ℝ) ^ 7 by norm_num]

private lemma exp_23_lt_1024e7 : Real.exp 23 < 1.024e10 := by
  have h1 : Real.exp 1 < (2.719 : ℝ) := exp_one_lt_2719
  have h2 : Real.exp 2 < (7.4 : ℝ) := by
    have hpow : (Real.exp 1) ^ 2 < (2.719 : ℝ) ^ 2 := pow_lt_pow_left₀ h1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have hEq : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hEq] at hpow; linarith [show (2.719 : ℝ) ^ 2 < 7.4 by norm_num]
  have h3 : Real.exp 3 < (20.11 : ℝ) := by
    have hpow : (Real.exp 1) ^ 3 < (2.719 : ℝ) ^ 3 := pow_lt_pow_left₀ h1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have hEq : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hEq] at hpow; linarith [show (2.719 : ℝ) ^ 3 < 20.11 by norm_num]
  have h6 : Real.exp 6 < (404.5 : ℝ) := by
    have hpow : (Real.exp 3) ^ 2 < (20.11 : ℝ) ^ 2 := pow_lt_pow_left₀ h3 (le_of_lt (Real.exp_pos 3)) (by norm_num)
    have hEq : (Real.exp 3) ^ 2 = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hEq] at hpow; linarith [show (20.11 : ℝ) ^ 2 < 404.5 by norm_num]
  have h12 : Real.exp 12 < (163621 : ℝ) := by
    have hpow : (Real.exp 6) ^ 2 < (404.5 : ℝ) ^ 2 := pow_lt_pow_left₀ h6 (le_of_lt (Real.exp_pos 6)) (by norm_num)
    have hEq : (Real.exp 6) ^ 2 = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hEq] at hpow; linarith [show (404.5 : ℝ) ^ 2 < 163621 by norm_num]
  have hsplit : Real.exp 23 = Real.exp 12 * Real.exp 6 * Real.exp 3 * Real.exp 2 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
  rw [hsplit]
  have ha : Real.exp 12 * Real.exp 6 < 163621 * 404.5 :=
    mul_lt_mul h12 (le_of_lt h6) (Real.exp_pos 6) (by norm_num)
  have hb : Real.exp 12 * Real.exp 6 * Real.exp 3 < 163621 * 404.5 * 20.11 :=
    mul_lt_mul ha (le_of_lt h3) (Real.exp_pos 3) (by norm_num)
  have hc : Real.exp 12 * Real.exp 6 * Real.exp 3 * Real.exp 2 < 163621 * 404.5 * 20.11 * 7.4 :=
    mul_lt_mul hb (le_of_lt h2) (Real.exp_pos 2) (by norm_num)
  linarith [show (163621 : ℝ) * 404.5 * 20.11 * 7.4 < 1.024e10 by norm_num]

private lemma exp_gt_34_mul_of_ge_6 {x : ℝ} (hx : 6 ≤ x) : 34 * x < Real.exp x := by
  let f : ℝ → ℝ := fun t => Real.exp t - 34 * t
  have hf6 : 0 < f 6 := by
    dsimp only [f]
    have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) exp_one_gt_2718
    have hpow : (2.7 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have hexp6 : (Real.exp 1) ^ 6 = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hexp6] at hpow
    linarith [show (204 : ℝ) < (2.7 : ℝ) ^ 6 by norm_num]
  have hle := le_of_hasDerivAt_nonneg (g := f) (g' := fun t => Real.exp t - 34) hx
    (fun t _ => by simpa [f] using (Real.hasDerivAt_exp t).sub ((hasDerivAt_id t).const_mul 34))
    (fun t ht => by linarith [exp_gt_34_of_ge_4 (by linarith [ht.1] : (4 : ℝ) ≤ t)])
  dsimp only [f] at hf6 hle; linarith

private lemma exp_gt_17_sq_of_ge_23 {x : ℝ} (hx : 23 ≤ x) : 17 * x ^ 2 < Real.exp x := by
  let f : ℝ → ℝ := fun t => Real.exp t - 17 * t ^ 2
  have hf23 : 0 < f 23 := by
    dsimp only [f]
    have h2 : (7 : ℝ) < Real.exp 2 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) exp_one_gt_2718
      have hpow : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      have hEq : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hEq] at hpow; linarith [show (7 : ℝ) < (2.7 : ℝ) ^ 2 by norm_num]
    have h23 : Real.exp 23 = Real.exp 2 * Real.exp 21 := by rw [← Real.exp_add]; norm_num
    rw [h23]
    have hmul : (7 : ℝ) * 7.2e8 < Real.exp 2 * Real.exp 21 :=
      mul_lt_mul h2 (le_of_lt exp_21_gt_72e8) (by norm_num) (le_of_lt (Real.exp_pos 2))
    linarith [show (17 : ℝ) * 23 ^ 2 < 7 * 7.2e8 by norm_num]
  have hle := le_of_hasDerivAt_nonneg (g := f) (g' := fun t => Real.exp t - 34 * t) hx
    (fun t _ => by
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
      have hsub := (Real.hasDerivAt_exp t).sub (hsq.const_mul 17)
      convert hsub using 1; ring)
    (fun t ht => by linarith [exp_gt_34_mul_of_ge_6 (by linarith [ht.1] : (6 : ℝ) ≤ t)])
  dsimp only [f] at hf23 hle; linarith

structure Alg2ParamsOK (S A H M : ℕ) (eps δ : ℝ) : Prop where
  hL0_ge2 : 2 ≤ alg2L0 H eps
  hP_ge : 6.4e7 ≤ alg2P S A H eps
  hQ_ge : 80 ≤ alg2Q S A H M eps δ
  hR_gt_exp23 : Real.exp 23 < alg2R S A H M eps δ
  hK0_pos : 1 ≤ alg2K0 S A H M eps δ
  hiota1_ge1 : 1 ≤ alg2Iota1 S A H M eps δ
  hiota2_ge1 : 1 ≤ alg2Iota2 S A H M δ
  hiota_ge1 : 1 ≤ alg2Iota S A H M eps δ
  hlam2_pos : 0 < alg2Lam2 S A H M eps δ
  hlam0_pos : 0 < alg2Lam0 S A H M eps δ
  hK0_le_Rsq : (alg2K0 S A H M eps δ : ℝ) ≤ (alg2R S A H M eps δ) ^ 2
  hLogK_le : 1 + Real.log (1 + (alg2K0 S A H M eps δ : ℝ)) ≤ 3 * Real.log (alg2R S A H M eps δ)
  hiota_le : alg2Iota S A H M eps δ ≤ 4 * Real.log (alg2R S A H M eps δ)
  hEq51 : alg2P S A H eps * alg2Iota S A H M eps δ *
    (1 + Real.log (1 + (alg2K0 S A H M eps δ : ℝ))) ≤ (alg2K0 S A H M eps δ : ℝ)
  hEq52 : (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * alg2Iota S A H M eps δ *
    (1 + Real.log (1 + (alg2K0 S A H M eps δ : ℝ))) / (alg2K0 S A H M eps δ : ℝ) ≤
    eps ^ 2 / (4000000 * (alg2L0 H eps : ℝ))

private structure Alg2ParamsCore (S A H M : ℕ) (eps δ : ℝ) : Prop where
  hL0_ge2 : 2 ≤ alg2L0 H eps
  hP_ge : 6.4e7 ≤ alg2P S A H eps
  hQ_ge : 80 ≤ alg2Q S A H M eps δ
  hR_gt_exp23 : Real.exp 23 < alg2R S A H M eps δ
  hK0_pos : 1 ≤ alg2K0 S A H M eps δ
  hQ_le_R : alg2Q S A H M eps δ ≤ alg2R S A H M eps δ
  hK0_le_Rsq : (alg2K0 S A H M eps δ : ℝ) ≤ (alg2R S A H M eps δ) ^ 2
  hLogK_le : 1 + Real.log (1 + (alg2K0 S A H M eps δ : ℝ)) ≤ 3 * Real.log (alg2R S A H M eps δ)
  hlog2_le : log2 (16 * (alg2K0 S A H M eps δ : ℝ) * (H : ℝ)) ≤ alg2R S A H M eps δ

private lemma alg2_params_step1_core {S A H M : ℕ} (hS : 1 ≤ S) (hA : 2 ≤ A) (hH : 2 ≤ H) (hM : 1 ≤ M)
    {eps δ : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Alg2ParamsCore S A H M eps δ := by
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := Nat.one_le_cast.mpr hS
  have hA2 : (2 : ℝ) ≤ (A : ℝ) := Nat.ofNat_le_cast.mpr hA
  have hH2 : (2 : ℝ) ≤ (H : ℝ) := Nat.ofNat_le_cast.mpr hH
  have _hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hL0_ge2 : 2 ≤ alg2L0 H eps := by unfold alg2L0; omega
  have hL0r : (2 : ℝ) ≤ (alg2L0 H eps : ℝ) := Nat.ofNat_le_cast.mpr hL0_ge2
  have heps_sq_le : eps ^ 2 ≤ 1 := by nlinarith only [heps0, heps1]
  have heps_sq_pos : 0 < eps ^ 2 := by positivity
  have hP_ge : 6.4e7 ≤ alg2P S A H eps := by
    unfold alg2P
    have hnum : (16 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 := by
      have hH2sq : (4 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith only [hH2]
      have hH3 : (8 : ℝ) ≤ (H : ℝ) ^ 3 := by nlinarith only [hH2, hH2sq, show (H : ℝ) ^ 3 = (H : ℝ) * (H : ℝ) ^ 2 by ring]
      have hSA : (2 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith only [hS1, hA2]
      nlinarith only [hSA, hH3]
    have hdiv : (16 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 / eps ^ 2 := by
      rw [le_div_iff₀ heps_sq_pos]; nlinarith only [hnum, heps_sq_le]
    nlinarith only [hdiv, hL0r]
  have hP_pos : 0 < alg2P S A H eps := by linarith only [hP_ge]
  have hQ_ge : 80 ≤ alg2Q S A H M eps δ := by
    unfold alg2Q
    refine le_trans ?_ (le_max_left _ _)
    have h1 : (40 : ℝ) ≤ 20 * (alg2L0 H eps : ℝ) := by linarith only [hL0r]
    have h2 : (40 : ℝ) ≤ 20 * (alg2L0 H eps : ℝ) * (S : ℝ) := by nlinarith only [h1, hS1]
    have h3 : (80 : ℝ) ≤ 20 * (alg2L0 H eps : ℝ) * (S : ℝ) * (A : ℝ) := by nlinarith only [h2, hA2]
    have hnum : (160 : ℝ) ≤ 20 * (alg2L0 H eps : ℝ) * (S : ℝ) * (A : ℝ) * (H : ℝ) := by nlinarith only [h3, hH2]
    rw [le_div_iff₀ hδ0]; nlinarith only [hnum, hδ1]
  have hQ_pos : 0 < alg2Q S A H M eps δ := by linarith only [hQ_ge]
  have hR_ge : 1.024e10 ≤ alg2R S A H M eps δ := by
    unfold alg2R
    have hPQ : 5.12e9 ≤ alg2P S A H eps * alg2Q S A H M eps δ := by nlinarith only [hP_ge, hQ_ge]
    nlinarith only [hPQ, hH2]
  have hR_gt_exp23 : Real.exp 23 < alg2R S A H M eps δ :=
    lt_of_lt_of_le exp_23_lt_1024e7 hR_ge
  have hR_pos : 0 < alg2R S A H M eps δ := lt_trans (Real.exp_pos 23) hR_gt_exp23
  have hlogR_gt23 : 23 < Real.log (alg2R S A H M eps δ) := by
    have h := Real.log_lt_log (Real.exp_pos 23) hR_gt_exp23
    rwa [Real.log_exp] at h
  have hlogR_pos : 0 < Real.log (alg2R S A H M eps δ) := by linarith only [hlogR_gt23]
  have h17_lt_R : 17 * (Real.log (alg2R S A H M eps δ)) ^ 2 < alg2R S A H M eps δ := by
    have h := exp_gt_17_sq_of_ge_23 (le_of_lt hlogR_gt23)
    rwa [Real.exp_log hR_pos] at h
  set K0 := alg2K0 S A H M eps δ
  have hK0_ge_real : 16 * alg2P S A H eps * (Real.log (alg2R S A H M eps δ)) ^ 2 ≤ (K0 : ℝ) :=
    Nat.le_ceil _
  have hK0_pos : 1 ≤ K0 := by
    have hge1 : (1 : ℝ) ≤ (K0 : ℝ) := by
      have hsq : (1 : ℝ) ≤ (Real.log (alg2R S A H M eps δ)) ^ 2 := by nlinarith only [hlogR_gt23]
      have h1 : (1 : ℝ) ≤ 16 * alg2P S A H eps * (Real.log (alg2R S A H M eps δ)) ^ 2 := by
        nlinarith only [hP_ge, hsq]
      linarith only [h1, hK0_ge_real]
    exact_mod_cast hge1
  have hK0_pos_r : (0 : ℝ) < (K0 : ℝ) := Nat.cast_pos.mpr hK0_pos
  have hK0_lt_add1 : (K0 : ℝ) < 16 * alg2P S A H eps * (Real.log (alg2R S A H M eps δ)) ^ 2 + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hP_pos)) (sq_nonneg _))
  have hK0_le_17 : (K0 : ℝ) ≤ 17 * alg2P S A H eps * (Real.log (alg2R S A H M eps δ)) ^ 2 := by
    have hsq : (1 : ℝ) ≤ (Real.log (alg2R S A H M eps δ)) ^ 2 := by nlinarith only [hlogR_gt23]
    have h1 : (1 : ℝ) ≤ alg2P S A H eps * (Real.log (alg2R S A H M eps δ)) ^ 2 := by
      nlinarith only [hP_ge, hsq]
    linarith only [h1, hK0_lt_add1]
  have hP_le_R : alg2P S A H eps ≤ alg2R S A H M eps δ := by
    unfold alg2R
    have hQH : (1 : ℝ) ≤ alg2Q S A H M eps δ * (H : ℝ) := by nlinarith only [hQ_ge, hH2]
    nlinarith only [hP_pos, hQH]
  have hQ_le_R : alg2Q S A H M eps δ ≤ alg2R S A H M eps δ := by
    unfold alg2R
    have hPH : (1 : ℝ) ≤ alg2P S A H eps * (H : ℝ) := by nlinarith only [hP_ge, hH2]
    nlinarith only [hQ_pos, hPH]
  have hH_le_R : (H : ℝ) ≤ alg2R S A H M eps δ := by
    unfold alg2R
    have hPQ : (1 : ℝ) ≤ alg2P S A H eps * alg2Q S A H M eps δ := by nlinarith only [hP_ge, hQ_ge]
    nlinarith only [hH2, hPQ]
  have hK0_le_Rsq : (K0 : ℝ) ≤ (alg2R S A H M eps δ) ^ 2 := by
    calc (K0 : ℝ) ≤ alg2P S A H eps * (17 * (Real.log (alg2R S A H M eps δ)) ^ 2) := by
          linarith only [hK0_le_17, show 17 * alg2P S A H eps * (Real.log (alg2R S A H M eps δ)) ^ 2 =
            alg2P S A H eps * (17 * (Real.log (alg2R S A H M eps δ)) ^ 2) by ring]
      _ ≤ alg2P S A H eps * alg2R S A H M eps δ :=
          mul_le_mul_of_nonneg_left (le_of_lt h17_lt_R) (le_of_lt hP_pos)
      _ ≤ alg2R S A H M eps δ * alg2R S A H M eps δ :=
          mul_le_mul_of_nonneg_right hP_le_R (le_of_lt hR_pos)
      _ = (alg2R S A H M eps δ) ^ 2 := by ring
  have hLogK_le : 1 + Real.log (1 + (K0 : ℝ)) ≤ 3 * Real.log (alg2R S A H M eps δ) := by
    have h1K : 1 + (K0 : ℝ) ≤ 2 * (alg2R S A H M eps δ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (K0 : ℝ) := Nat.one_le_cast.mpr hK0_pos
      linarith only [h1, hK0_le_Rsq]
    have h2e : 2 * Real.exp 1 < alg2R S A H M eps δ := by
      linarith only [exp_one_lt_2719, hR_ge]
    have hprod : Real.exp 1 * (1 + (K0 : ℝ)) ≤ (alg2R S A H M eps δ) ^ 3 := by
      have h1 : Real.exp 1 * (1 + (K0 : ℝ)) ≤ (2 * Real.exp 1) * (alg2R S A H M eps δ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left h1K (le_of_lt (Real.exp_pos 1))
        linarith only [this]
      have h2 : (2 * Real.exp 1) * (alg2R S A H M eps δ) ^ 2 ≤ (alg2R S A H M eps δ) * (alg2R S A H M eps δ) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_of_lt h2e) (sq_nonneg _)
      linarith only [h1, h2, show (alg2R S A H M eps δ) * (alg2R S A H M eps δ) ^ 2 = (alg2R S A H M eps δ) ^ 3 by ring]
    have hlog := Real.log_le_log (mul_pos (Real.exp_pos 1) (by linarith only [hK0_pos_r])) hprod
    rw [Real.log_mul (ne_of_gt (Real.exp_pos 1)) (by linarith only [hK0_pos_r]), Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog; exact hlog
  have hlog2_le : log2 (16 * (K0 : ℝ) * (H : ℝ)) ≤ alg2R S A H M eps δ := by
    have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith only [hH2]
    have h16_lt : 16 * (K0 : ℝ) * (H : ℝ) ≤ (alg2R S A H M eps δ) ^ 4 := by
      have h16R : (16 : ℝ) ≤ alg2R S A H M eps δ := by linarith only [hR_ge]
      have hKH : (K0 : ℝ) * (H : ℝ) ≤ (alg2R S A H M eps δ) ^ 3 := by
        calc (K0 : ℝ) * (H : ℝ) ≤ (alg2R S A H M eps δ) ^ 2 * alg2R S A H M eps δ :=
              mul_le_mul hK0_le_Rsq hH_le_R (le_of_lt hH_pos) (sq_nonneg _)
          _ = (alg2R S A H M eps δ) ^ 3 := by ring
      calc 16 * (K0 : ℝ) * (H : ℝ) = 16 * ((K0 : ℝ) * (H : ℝ)) := by ring
        _ ≤ alg2R S A H M eps δ * (alg2R S A H M eps δ) ^ 3 :=
            mul_le_mul h16R hKH (mul_nonneg (le_of_lt hK0_pos_r) (le_of_lt hH_pos)) (le_of_lt hR_pos)
        _ = (alg2R S A H M eps δ) ^ 4 := by ring
    have h1 : log2 (16 * (K0 : ℝ) * (H : ℝ)) ≤ log2 ((alg2R S A H M eps δ) ^ 4) :=
      log2_mono (mul_pos (mul_pos (by norm_num) hK0_pos_r) hH_pos) h16_lt
    have h2 : log2 ((alg2R S A H M eps δ) ^ 4) = 4 * Real.log (alg2R S A H M eps δ) / Real.log 2 := by
      unfold log2; rw [Real.log_pow]; push_cast; ring
    have h3 : 4 * Real.log (alg2R S A H M eps δ) / Real.log 2 ≤ 8 * Real.log (alg2R S A H M eps δ) := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith only [log_two_gt_half, hlogR_pos]
    have h4 : 8 * Real.log (alg2R S A H M eps δ) ≤ 17 * (Real.log (alg2R S A H M eps δ)) ^ 2 := by
      nlinarith only [hlogR_gt23]
    linarith only [h1, h2, h3, h4, h17_lt_R]
  exact ⟨hL0_ge2, hP_ge, hQ_ge, hR_gt_exp23, hK0_pos, hQ_le_R, hK0_le_Rsq, hLogK_le, hlog2_le⟩

theorem alg2_params_step1 {S A H M : ℕ} (hS : 1 ≤ S) (hA : 2 ≤ A) (hH : 2 ≤ H) (hM : 1 ≤ M)
    {eps δ : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Alg2ParamsOK S A H M eps δ := by
  have hc := alg2_params_step1_core hS hA hH hM heps0 heps1 hδ0 hδ1
  have hL0_ge2 := hc.hL0_ge2
  have hP_ge := hc.hP_ge
  have hQ_ge := hc.hQ_ge
  have hR_gt_exp23 := hc.hR_gt_exp23
  have hK0_pos := hc.hK0_pos
  have hQ_le_R := hc.hQ_le_R
  have hK0_le_Rsq := hc.hK0_le_Rsq
  have hLogK_le := hc.hLogK_le
  have hlog2_le := hc.hlog2_le
  clear hc
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := Nat.one_le_cast.mpr hS
  have hA2 : (2 : ℝ) ≤ (A : ℝ) := Nat.ofNat_le_cast.mpr hA
  have hH2 : (2 : ℝ) ≤ (H : ℝ) := Nat.ofNat_le_cast.mpr hH
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hL0r : (2 : ℝ) ≤ (alg2L0 H eps : ℝ) := Nat.ofNat_le_cast.mpr hL0_ge2
  have heps_sq_pos : 0 < eps ^ 2 := pow_pos heps0 2
  have hP_pos : 0 < alg2P S A H eps := by linarith only [hP_ge]
  have hR_pos : 0 < alg2R S A H M eps δ := lt_trans (Real.exp_pos 23) hR_gt_exp23
  have hlogR_gt23 : 23 < Real.log (alg2R S A H M eps δ) := by
    have h := Real.log_lt_log (Real.exp_pos 23) hR_gt_exp23
    rwa [Real.log_exp] at h
  have hlogR_pos : 0 < Real.log (alg2R S A H M eps δ) := by linarith only [hlogR_gt23]
  set K0 := alg2K0 S A H M eps δ
  have hK0_pos_r : (0 : ℝ) < (K0 : ℝ) := Nat.cast_pos.mpr hK0_pos
  have hK0_ge_real : 16 * alg2P S A H eps * (Real.log (alg2R S A H M eps δ)) ^ 2 ≤ (K0 : ℝ) :=
    Nat.le_ceil _
  have hiota1_le : alg2Iota1 S A H M eps δ ≤ 4 * Real.log (alg2R S A H M eps δ) := by
    unfold alg2Iota1
    have hQ1 : 20 * (alg2L0 H eps : ℝ) * (S : ℝ) * (A : ℝ) * (H : ℝ) / δ ≤ alg2R S A H M eps δ :=
      le_trans (le_max_left _ _) hQ_le_R
    have hlog2_pos : 0 < log2 (16 * (K0 : ℝ) * (H : ℝ)) := by
      have hK0_ge1 : (1 : ℝ) ≤ (K0 : ℝ) := Nat.one_le_cast.mpr hK0_pos
      have hgt1 : (2 : ℝ) ≤ 16 * (K0 : ℝ) * (H : ℝ) := by nlinarith only [hK0_ge1, hH2]
      have h := log2_mono (by norm_num) hgt1
      rw [log2_two] at h; linarith only [h]
    have harg_pos : 0 < 20 * (alg2L0 H eps : ℝ) * (S : ℝ) * (A : ℝ) * (H : ℝ) *
        (K0 : ℝ) * log2 (16 * (K0 : ℝ) * (H : ℝ)) / δ :=
      div_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith only [hL0r]))
        (by linarith only [hS1])) (by linarith only [hA2])) (by linarith only [hH2])) hK0_pos_r) hlog2_pos) hδ0
    have harg_le : 20 * (alg2L0 H eps : ℝ) * (S : ℝ) * (A : ℝ) * (H : ℝ) *
        (K0 : ℝ) * log2 (16 * (K0 : ℝ) * (H : ℝ)) / δ ≤ (alg2R S A H M eps δ) ^ 4 := by
      have hrew : 20 * (alg2L0 H eps : ℝ) * (S : ℝ) * (A : ℝ) * (H : ℝ) *
          (K0 : ℝ) * log2 (16 * (K0 : ℝ) * (H : ℝ)) / δ =
          (20 * (alg2L0 H eps : ℝ) * (S : ℝ) * (A : ℝ) * (H : ℝ) / δ) *
          ((K0 : ℝ) * log2 (16 * (K0 : ℝ) * (H : ℝ))) := by ring
      rw [hrew]
      have hKlog : (K0 : ℝ) * log2 (16 * (K0 : ℝ) * (H : ℝ)) ≤ (alg2R S A H M eps δ) ^ 3 := by
        calc (K0 : ℝ) * log2 (16 * (K0 : ℝ) * (H : ℝ))
            ≤ (alg2R S A H M eps δ) ^ 2 * alg2R S A H M eps δ :=
              mul_le_mul hK0_le_Rsq hlog2_le (le_of_lt hlog2_pos) (sq_nonneg _)
          _ = (alg2R S A H M eps δ) ^ 3 := by ring
      calc _ ≤ alg2R S A H M eps δ * (alg2R S A H M eps δ) ^ 3 :=
            mul_le_mul hQ1 hKlog (mul_nonneg (le_of_lt hK0_pos_r) (le_of_lt hlog2_pos)) (le_of_lt hR_pos)
        _ = (alg2R S A H M eps δ) ^ 4 := by ring
    have hlog := Real.log_le_log harg_pos harg_le
    rw [Real.log_pow] at hlog; push_cast at hlog; exact hlog
  have hiota2_le : alg2Iota2 S A H M δ ≤ 4 * Real.log (alg2R S A H M eps δ) := by
    unfold alg2Iota2
    have hQ2 : 24 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) / δ ≤ alg2R S A H M eps δ :=
      le_trans (le_max_right _ _) hQ_le_R
    have harg_pos : 0 < 24 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) / δ :=
      div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith only [hS1]))
        (by linarith only [hA2])) (by linarith only [hH2])) (by linarith only [hM1])) hδ0
    have hlog := Real.log_le_log harg_pos hQ2
    linarith only [hlog, hlogR_pos]
  have hiota_le : alg2Iota S A H M eps δ ≤ 4 * Real.log (alg2R S A H M eps δ) :=
    max_le hiota1_le hiota2_le
  have hiota1_ge1 : 1 ≤ alg2Iota1 S A H M eps δ := by
    unfold alg2Iota1
    have hK0_ge1 : (1 : ℝ) ≤ (K0 : ℝ) := Nat.one_le_cast.mpr hK0_pos
    have hlog2_ge1 : (1 : ℝ) ≤ log2 (16 * (K0 : ℝ) * (H : ℝ)) := by
      have hgt2 : (2 : ℝ) ≤ 16 * (K0 : ℝ) * (H : ℝ) := by nlinarith only [hK0_ge1, hH2]
      have h := log2_mono (by norm_num) hgt2; rwa [log2_two] at h
    have harg : Real.exp 1 ≤ 20 * (alg2L0 H eps : ℝ) * (S : ℝ) * (A : ℝ) * (H : ℝ) *
        (K0 : ℝ) * log2 (16 * (K0 : ℝ) * (H : ℝ)) / δ := by
      have h1 : (20 : ℝ) ≤ 20 * (alg2L0 H eps : ℝ) * (S : ℝ) * (A : ℝ) * (H : ℝ) / δ := by
        have hLS : (2 : ℝ) ≤ (alg2L0 H eps : ℝ) * (S : ℝ) := by nlinarith only [hL0r, hS1]
        have hLSA : (4 : ℝ) ≤ (alg2L0 H eps : ℝ) * (S : ℝ) * (A : ℝ) := by nlinarith only [hLS, hA2]
        have hnum : (20 : ℝ) ≤ 20 * (alg2L0 H eps : ℝ) * (S : ℝ) * (A : ℝ) * (H : ℝ) := by nlinarith only [hLSA, hH2]
        rw [le_div_iff₀ hδ0]; nlinarith only [hnum, hδ1]
      have h2 : (1 : ℝ) ≤ (K0 : ℝ) * log2 (16 * (K0 : ℝ) * (H : ℝ)) := by nlinarith only [hK0_ge1, hlog2_ge1]
      have hrew : 20 * (alg2L0 H eps : ℝ) * (S : ℝ) * (A : ℝ) * (H : ℝ) *
          (K0 : ℝ) * log2 (16 * (K0 : ℝ) * (H : ℝ)) / δ =
          (20 * (alg2L0 H eps : ℝ) * (S : ℝ) * (A : ℝ) * (H : ℝ) / δ) *
          ((K0 : ℝ) * log2 (16 * (K0 : ℝ) * (H : ℝ))) := by ring
      rw [hrew]
      have h20 : (20 : ℝ) ≤ (20 * (alg2L0 H eps : ℝ) * (S : ℝ) * (A : ℝ) * (H : ℝ) / δ) *
          ((K0 : ℝ) * log2 (16 * (K0 : ℝ) * (H : ℝ))) := by nlinarith only [h1, h2]
      linarith only [exp_one_lt_2719, h20]
    have hlog := Real.log_le_log (Real.exp_pos 1) harg
    rwa [Real.log_exp] at hlog
  have hiota2_ge1 : 1 ≤ alg2Iota2 S A H M δ := by
    unfold alg2Iota2
    have harg : Real.exp 1 ≤ 24 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) / δ := by
      have hSA : (2 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith only [hS1, hA2]
      have hSAH : (4 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) := by nlinarith only [hSA, hH2]
      have hnum : (24 : ℝ) ≤ 24 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) := by nlinarith only [hSAH, hM1]
      have hdiv : (24 : ℝ) ≤ 24 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) / δ := by
        rw [le_div_iff₀ hδ0]; nlinarith only [hnum, hδ1]
      linarith only [exp_one_lt_2719, hdiv]
    have hlog := Real.log_le_log (Real.exp_pos 1) harg
    rwa [Real.log_exp] at hlog
  have hiota_ge1 : 1 ≤ alg2Iota S A H M eps δ := le_trans hiota1_ge1 (le_max_left _ _)
  have hlam2_pos : 0 < alg2Lam2 S A H M eps δ := by
    unfold alg2Lam2; exact mul_pos (mul_pos (by norm_num) (pow_pos (by linarith only [hH2]) 2)) (by linarith only [hiota_ge1])
  have hlam0_pos : 0 < alg2Lam0 S A H M eps δ := by
    unfold alg2Lam0; exact div_pos (mul_pos (mul_pos (by norm_num) (by linarith only [hH2])) (by linarith only [hiota_ge1])) heps0
  have hEq51 : alg2P S A H eps * alg2Iota S A H M eps δ *
      (1 + Real.log (1 + (K0 : ℝ))) ≤ (K0 : ℝ) := by
    have hLogK_nn : 0 ≤ 1 + Real.log (1 + (K0 : ℝ)) := by
      have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 1 + (K0 : ℝ) by linarith only [hK0_pos_r])
      linarith only [hlog]
    have h1 : alg2Iota S A H M eps δ * (1 + Real.log (1 + (K0 : ℝ))) ≤
        (4 * Real.log (alg2R S A H M eps δ)) * (3 * Real.log (alg2R S A H M eps δ)) :=
      mul_le_mul hiota_le hLogK_le hLogK_nn (mul_nonneg (by norm_num) (le_of_lt hlogR_pos))
    have h2 : alg2P S A H eps * (alg2Iota S A H M eps δ * (1 + Real.log (1 + (K0 : ℝ)))) ≤
        alg2P S A H eps * (12 * (Real.log (alg2R S A H M eps δ)) ^ 2) := by
      have h1' : alg2Iota S A H M eps δ * (1 + Real.log (1 + (K0 : ℝ))) ≤
          12 * (Real.log (alg2R S A H M eps δ)) ^ 2 := by
        linarith only [h1, show (4 * Real.log (alg2R S A H M eps δ)) * (3 * Real.log (alg2R S A H M eps δ)) =
          12 * (Real.log (alg2R S A H M eps δ)) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left h1' (le_of_lt hP_pos)
    have h3 : alg2P S A H eps * (12 * (Real.log (alg2R S A H M eps δ)) ^ 2) ≤
        16 * alg2P S A H eps * (Real.log (alg2R S A H M eps δ)) ^ 2 := by
      have hnn : 0 ≤ alg2P S A H eps * (Real.log (alg2R S A H M eps δ)) ^ 2 :=
        mul_nonneg (le_of_lt hP_pos) (sq_nonneg _)
      linarith only [hnn]
    linarith only [h2, h3, hK0_ge_real]
  have hEq52 : (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * alg2Iota S A H M eps δ *
      (1 + Real.log (1 + (K0 : ℝ))) / (K0 : ℝ) ≤
      eps ^ 2 / (4000000 * (alg2L0 H eps : ℝ)) := by
    rw [div_le_div_iff₀ hK0_pos_r (mul_pos (by norm_num) (by linarith only [hL0r]))]
    have hPeq : 4000000 * (alg2L0 H eps : ℝ) * ((S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3) =
        alg2P S A H eps * eps ^ 2 := by
      unfold alg2P; field_simp [ne_of_gt heps_sq_pos]
    have hrew : (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * alg2Iota S A H M eps δ *
        (1 + Real.log (1 + (K0 : ℝ))) * (4000000 * (alg2L0 H eps : ℝ)) =
        (alg2P S A H eps * alg2Iota S A H M eps δ * (1 + Real.log (1 + (K0 : ℝ)))) * eps ^ 2 := by
      calc _ = (4000000 * (alg2L0 H eps : ℝ) * ((S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3)) *
            (alg2Iota S A H M eps δ * (1 + Real.log (1 + (K0 : ℝ)))) := by ring
        _ = (alg2P S A H eps * eps ^ 2) * (alg2Iota S A H M eps δ * (1 + Real.log (1 + (K0 : ℝ)))) := by rw [hPeq]
        _ = _ := by ring
    rw [hrew, mul_comm (eps ^ 2)]
    exact mul_le_mul_of_nonneg_right hEq51 (le_of_lt heps_sq_pos)
  exact ⟨hL0_ge2, hP_ge, hQ_ge, hR_gt_exp23, hK0_pos, hiota1_ge1, hiota2_ge1, hiota_ge1,
    hlam2_pos, hlam0_pos, hK0_le_Rsq, hLogK_le, hiota_le, hEq51, hEq52⟩

-- Section 25: Step 2 Joint Good Event Probability (>= 1 - δ)

def alg2JointGoodEvent {S A H M : ℕ} (Md : MDP S A H) (Rlist : Fin M → Reward S A H)
    (eps δ : ℝ) (hlam2 : 0 < alg2Lam2 S A H M eps δ)
    (hL0 : 0 < alg2L0 H eps) (hK0 : 0 < alg2K0 S A H M eps δ)
    (D : Fin (alg2K S A H M eps δ + (alg2K S A H M eps δ + alg2K S A H M eps δ)) → Traj S A H) : Prop :=
  let L₀ := alg2L0 H eps
  let K₀ := alg2K0 S A H M eps δ
  let iota1 := alg2Iota1 S A H M eps δ
  let iota2 := alg2Iota2 S A H M δ
  let rules := alg2Rule S A H L₀ Md.hH (alg2Lam2 S A H M eps δ) (alg2Lam0 S A H M eps δ) hlam2
  let p1 := splitTrajEquiv D
  let p2 := splitTrajEquiv p1.2
  let D1 := p1.1
  let Daux := p2.1
  let Dmain := p2.2
  letI : Nonempty (Fin L₀ × Fin K₀) := ⟨(⟨0, hL0⟩, ⟨0, hK0⟩)⟩
  (∀ m : Fin L₀, 0 < (rolloutDist Md (mbqExplorer Md.hA (rules m) iota1 K₀)).pmf (blockTrajEquiv D1 m)) ∧
  (∀ m : Fin L₀, mbqGoodEvent Md (rules m) iota1 (blockTrajEquiv D1 m)) ∧
  phase2GoodEvent Md Rlist (phase1MixPolicies Md.hA rules iota1 D1) iota2 Daux Dmain

lemma alg2_joint_good_prob {S A H M : ℕ} (Md : MDP S A H)
    (hA : 2 ≤ A) (hH : 2 ≤ H) (hM : 1 ≤ M) (Rlist : Fin M → Reward S A H)
    {eps δ : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hp : Alg2ParamsOK S A H M eps δ) :
    let hL0 : 0 < alg2L0 H eps := lt_of_lt_of_le (by norm_num) hp.hL0_ge2
    (rolloutDist Md (alg2ExplorerMain Md.hA Md.hH eps δ hL0 hp.hK0_pos hp.hlam2_pos)).prob
      (alg2JointGoodEvent Md Rlist eps δ hp.hlam2_pos hL0 hp.hK0_pos) ≥ 1 - δ := by
  classical
  intro hL0
  let L₀ := alg2L0 H eps
  let K₀ := alg2K0 S A H M eps δ
  let K := alg2K S A H M eps δ
  let iota1 := alg2Iota1 S A H M eps δ
  let iota2 := alg2Iota2 S A H M δ
  let rules := alg2Rule S A H L₀ Md.hH (alg2Lam2 S A H M eps δ) (alg2Lam0 S A H M eps δ) hp.hlam2_pos
  letI : Nonempty (Fin L₀ × Fin K₀) := ⟨(⟨0, hL0⟩, ⟨0, hp.hK0_pos⟩)⟩
  let E1 : AdaptiveExplorer S A H K := phase1Explorer Md.hA rules iota1
  let E2 : (Fin K → Traj S A H) → AdaptiveExplorer S A H (K + K) := fun D1 =>
    let Kmix := EpisodeKernel.ofMixture (phase1MixPolicies Md.hA rules iota1 D1)
    concatExplorer (iidExplorer Kmix K) (fun _ => iidExplorer Kmix K)
  have hK_ge1 : 1 ≤ K := Nat.mul_pos hL0 hp.hK0_pos
  -- Step A: Phase 1 probability >= 1 - δ / 2
  let P1good : (Fin K → Traj S A H) → Prop := fun D1 =>
    (∀ m : Fin L₀, 0 < (rolloutDist Md (mbqExplorer Md.hA (rules m) iota1 K₀)).pmf (blockTrajEquiv D1 m)) ∧
    (∀ m : Fin L₀, mbqGoodEvent Md (rules m) iota1 (blockTrajEquiv D1 m))
  have hP1_prob : (rolloutDist Md E1).prob P1good ≥ 1 - δ / 2 := by
    let Ps : Fin L₀ → Dist (Fin K₀ → Traj S A H) :=
      fun m => rolloutDist Md (mbqExplorer Md.hA (rules m) iota1 K₀)
    have hblocks : (rolloutDist Md E1).map blockTrajEquiv = Dist.pi Ps :=
      rolloutDist_blocksExplorer Md (fun m => mbqExplorer Md.hA (rules m) iota1 K₀)
    have hP1_eq : (rolloutDist Md E1).prob P1good =
        (Dist.pi Ps).prob (fun B => (∀ m : Fin L₀, 0 < (Ps m).pmf (B m)) ∧
          (∀ m : Fin L₀, mbqGoodEvent Md (rules m) iota1 (B m))) := by
      rw [← hblocks, Dist.map_prob]
    rw [hP1_eq]
    have hsupp_eq : (Dist.pi Ps).prob (fun B => (∀ m : Fin L₀, 0 < (Ps m).pmf (B m)) ∧
          (∀ m : Fin L₀, mbqGoodEvent Md (rules m) iota1 (B m))) =
        (Dist.pi Ps).prob (fun B => ∀ m : Fin L₀, mbqGoodEvent Md (rules m) iota1 (B m)) := by
      apply le_antisymm
      · exact Dist.prob_mono _ fun _ h => h.2
      · refine Dist.prob_mono_support _ fun B hBpos hgood => ⟨fun m => ?_, hgood⟩
        by_contra hle; push_neg at hle
        have h0 : (Ps m).pmf (B m) = 0 := le_antisymm hle ((Ps m).nonneg (B m))
        have hprod0 : (Dist.pi Ps).pmf B = 0 := by
          dsimp only [Dist.pi]; exact Finset.prod_eq_zero (Finset.mem_univ m) h0
        linarith
    rw [hsupp_eq]
    have hL0_pos_r : (0 : ℝ) < (L₀ : ℝ) := Nat.cast_pos.mpr hL0
    have hδ1_0 : 0 < δ / (2 * (L₀ : ℝ)) := by positivity
    have hδ1_1 : δ / (2 * (L₀ : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]; have : (2 : ℝ) ≤ (L₀ : ℝ) := Nat.ofNat_le_cast.mpr hp.hL0_ge2; linarith
    have hsingle_fail : ∀ m : Fin L₀,
        (Dist.pi Ps).prob (fun B => ¬ mbqGoodEvent Md (rules m) iota1 (B m)) ≤ δ / (2 * (L₀ : ℝ)) := by
      intro m
      refine Dist.pi_coord_prob_le Ps m _ fun B => ?_
      have hupd : (fun z => ¬ mbqGoodEvent Md (rules m) iota1 (Function.update B m z m)) =
          (fun z => ¬ mbqGoodEvent Md (rules m) iota1 z) := by
        funext z; simp
      rw [hupd, Dist.prob_compl]
      have h31 := lemma_3_1_phase1_concentration Md hH hp.hK0_pos (rules m) hδ1_0 hδ1_1
      have hiota_eq : Real.log (10 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (K₀ : ℝ) *
          log2 (16 * (K₀ : ℝ) * (H : ℝ)) / (δ / (2 * (L₀ : ℝ)))) = iota1 := by
        dsimp only [iota1, alg2Iota1, L₀, K₀]; congr 1; field_simp [ne_of_gt hδ0, ne_of_gt hL0_pos_r]; ring
      rw [hiota_eq] at h31
      linarith
    have hfail : (Dist.pi Ps).prob (fun B => ¬ ∀ m : Fin L₀, mbqGoodEvent Md (rules m) iota1 (B m)) ≤ δ / 2 := by
      calc (Dist.pi Ps).prob (fun B => ¬ ∀ m : Fin L₀, mbqGoodEvent Md (rules m) iota1 (B m))
          ≤ (Dist.pi Ps).prob (fun B => ∃ m ∈ (Finset.univ : Finset (Fin L₀)),
              ¬ mbqGoodEvent Md (rules m) iota1 (B m)) := by
            refine Dist.prob_mono _ fun B hnot => ?_
            push_neg at hnot; rcases hnot with ⟨m, hm⟩; exact ⟨m, Finset.mem_univ m, hm⟩
        _ ≤ ∑ m : Fin L₀, (Dist.pi Ps).prob (fun B => ¬ mbqGoodEvent Md (rules m) iota1 (B m)) :=
            (Dist.pi Ps).prob_exists_le Finset.univ _
        _ ≤ ∑ _m : Fin L₀, δ / (2 * (L₀ : ℝ)) := Finset.sum_le_sum fun m _ => hsingle_fail m
        _ = (L₀ : ℝ) * (δ / (2 * (L₀ : ℝ))) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = δ / 2 := by field_simp [ne_of_gt hL0_pos_r]
    rw [Dist.prob_compl] at hfail
    linarith
  -- Step B: Conditional Phase 2 probability >= 1 - δ / 2 for every D1
  have hP2_prob : ∀ D1 : Fin K → Traj S A H,
      (rolloutDist Md (E2 D1)).prob (fun D2 =>
        let p2 := splitTrajEquiv D2
        phase2GoodEvent Md Rlist (phase1MixPolicies Md.hA rules iota1 D1) iota2 p2.1 p2.2) ≥ 1 - δ / 2 := by
    intro D1
    let Kmix := EpisodeKernel.ofMixture (phase1MixPolicies Md.hA rules iota1 D1)
    have hmap2 : (rolloutDist Md (E2 D1)).map splitTrajEquiv =
        Dist.prod (Dist.iid (Kmix.trajDist Md) K) (Dist.iid (Kmix.trajDist Md) K) := by
      have hc := rolloutDist_concat_eq_bind Md (iidExplorer Kmix K) (fun _ => iidExplorer Kmix K)
      rw [rolloutDist_iidExplorer] at hc
      exact hc
    rw [← Dist.map_prob (rolloutDist Md (E2 D1)) splitTrajEquiv
      (fun p => phase2GoodEvent Md Rlist (phase1MixPolicies Md.hA rules iota1 D1) iota2 p.1 p.2), hmap2]
    exact lemma_4_1_phase2_subsampling Md hK_ge1 hM Rlist (phase1MixPolicies Md.hA rules iota1 D1) hδ0 hδ1
  -- Step C: Combine via rolloutDist_concat_eq_bind and (1 - δ/2)^2 >= 1 - δ
  have hconcat1 := rolloutDist_concat_eq_bind Md E1 E2
  have hrew : (rolloutDist Md (alg2ExplorerMain Md.hA Md.hH eps δ hL0 hp.hK0_pos hp.hlam2_pos)).prob
      (alg2JointGoodEvent Md Rlist eps δ hp.hlam2_pos hL0 hp.hK0_pos) =
      ((rolloutDist Md E1).bind (fun D1 => rolloutDist Md (E2 D1))).prob
        (fun p => P1good p.1 ∧
          let p2 := splitTrajEquiv p.2
          phase2GoodEvent Md Rlist (phase1MixPolicies Md.hA rules iota1 p.1) iota2 p2.1 p2.2) := by
    rw [← hconcat1, Dist.map_prob]
    change (rolloutDist Md (concatExplorer E1 E2)).prob _ = _
    congr 1; funext D
    exact propext ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
  rw [hrew, Dist.bind_prob]
  have hlower : (rolloutDist Md E1).exp (fun D1 =>
      (rolloutDist Md (E2 D1)).prob (fun D2 => P1good D1 ∧
        let p2 := splitTrajEquiv D2
        phase2GoodEvent Md Rlist (phase1MixPolicies Md.hA rules iota1 D1) iota2 p2.1 p2.2)) ≥
      (rolloutDist Md E1).exp (fun D1 => if P1good D1 then 1 - δ / 2 else 0) := by
    apply Dist.exp_mono; intro D1
    by_cases h1 : P1good D1
    · rw [if_pos h1]
      have heq : (rolloutDist Md (E2 D1)).prob (fun D2 => P1good D1 ∧
          let p2 := splitTrajEquiv D2
          phase2GoodEvent Md Rlist (phase1MixPolicies Md.hA rules iota1 D1) iota2 p2.1 p2.2) =
          (rolloutDist Md (E2 D1)).prob (fun D2 =>
            let p2 := splitTrajEquiv D2
            phase2GoodEvent Md Rlist (phase1MixPolicies Md.hA rules iota1 D1) iota2 p2.1 p2.2) := by
        congr 1; funext D2; exact propext (and_iff_right h1)
      rw [heq]; exact hP2_prob D1
    · rw [if_neg h1]; exact Dist.prob_nonneg _ _
  have hprod_eval : (rolloutDist Md E1).exp (fun D1 => if P1good D1 then 1 - δ / 2 else 0) =
      (1 - δ / 2) * (rolloutDist Md E1).prob P1good := by
    rw [Dist.prob_eq_exp_indicator, ← Dist.exp_const_mul]
    congr 1; funext D1; split_ifs <;> ring
  have hsq : (1 - δ / 2) * (1 - δ / 2) ≥ 1 - δ := by nlinarith
  have h1 : (1 - δ / 2) * (rolloutDist Md E1).prob P1good ≥ (1 - δ / 2) * (1 - δ / 2) := by
    have : 0 ≤ 1 - δ / 2 := by linarith
    nlinarith
  linarith

-- Section 26: Deterministic Suboptimality Analysis (Steps 3, 4, 5)

-- Helper: Eq (5.4) bonus upper bound in terms of iota and true variance
private lemma alg2_bonus_bound_5_4 {S A H : ℕ} (Md : MDP S A H)
    {m : ℕ} (hm1 : 1 ≤ m) {iota2 iota : ℝ} (_hiota2 : 0 < iota2) (hiota : iota2 ≤ iota)
    (Ptilde : Dist (Fin S)) (h : Fin (H - 1)) (s : Fin S) (a : Fin A) (V : Fin S → ℝ)
    (hb : empBernsteinBonus (H : ℝ) Ptilde m iota2 V ≤
      Real.sqrt (12 * iota2 / (m : ℝ) * (Md.trans h s a).var V) + 25 * (H : ℝ) * iota2 / (m : ℝ)) :
    2 * empBernsteinBonus (H : ℝ) Ptilde m iota2 V ≤
      Real.sqrt (48 * iota / (m : ℝ) * (Md.trans h s a).var V) + 50 * (H : ℝ) * iota / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hvar_nn : 0 ≤ (Md.trans h s a).var V := (Md.trans h s a).var_nonneg V
  have hsqrt_le : 2 * Real.sqrt (12 * iota2 / (m : ℝ) * (Md.trans h s a).var V) ≤
      Real.sqrt (48 * iota / (m : ℝ) * (Md.trans h s a).var V) := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc 2 * Real.sqrt (12 * iota2 / (m : ℝ) * (Md.trans h s a).var V)
        = Real.sqrt 4 * Real.sqrt (12 * iota2 / (m : ℝ) * (Md.trans h s a).var V) := by congr 1
      _ = Real.sqrt (4 * (12 * iota2 / (m : ℝ) * (Md.trans h s a).var V)) :=
          (Real.sqrt_mul (by norm_num) _).symm
      _ ≤ Real.sqrt (48 * iota / (m : ℝ) * (Md.trans h s a).var V) := by
          apply Real.sqrt_le_sqrt
          have hrew : 4 * (12 * iota2 / (m : ℝ) * (Md.trans h s a).var V) =
              iota2 * (48 / (m : ℝ) * (Md.trans h s a).var V) := by ring
          have hrew2 : 48 * iota / (m : ℝ) * (Md.trans h s a).var V =
              iota * (48 / (m : ℝ) * (Md.trans h s a).var V) := by ring
          rw [hrew, hrew2]
          exact mul_le_mul_of_nonneg_right hiota (by positivity)
  have hlin_le : 2 * (25 * (H : ℝ) * iota2 / (m : ℝ)) ≤ 50 * (H : ℝ) * iota / (m : ℝ) := by
    have h1 : 2 * (25 * (H : ℝ) * iota2 / (m : ℝ)) = iota2 * (50 * (H : ℝ) / (m : ℝ)) := by ring
    have h2 : 50 * (H : ℝ) * iota / (m : ℝ) = iota * (50 * (H : ℝ) / (m : ℝ)) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hiota (by positivity)
  linarith

-- Helper: Good set G bound (Equations 5.5 and 5.6, shared verbatim by Case 1 & Case 2)
private lemma alg2_good_set_bound {S A H L₀ K₀ : ℕ} (Md : MDP S A H)
    (hH2 : 2 ≤ H) (hL0 : 0 < L₀) (hK0 : 1 ≤ K₀)
    {iota1 iota2 iota lam2 lam0 : ℝ}
    (hiota1 : 1 ≤ iota1) (hiota2 : 1 ≤ iota2) (hiota1_le : iota1 ≤ iota) (hiota2_le : iota2 ≤ iota)
    (hlam2_eq : lam2 = 100 * (H : ℝ) ^ 2 * iota) (hlam2_pos : 0 < lam2)
    (D1 : Fin (L₀ * K₀) → Traj S A H)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S))
    (r : Reward S A H)
    (hsupp0 : 0 < (rolloutDist Md (mbqExplorer Md.hA (alg2Rule S A H L₀ Md.hH lam2 lam0 hlam2_pos ⟨0, hL0⟩) iota1 K₀)).pmf
        (blockTrajEquiv D1 ⟨0, hL0⟩))
    (hgood0 : mbqGoodEvent Md (alg2Rule S A H L₀ Md.hH lam2 lam0 hlam2_pos ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩))
    (hplan : ∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A), 1 ≤ m h s a →
      let Vhat := viLcbV Md.hA Md.hH m Ptilde iota2 r ⟨h.1 + 1, by omega⟩
      let Vund := pessEvalV Md.hH m Ptilde iota2 r (bellmanOptPolicy Md r) ⟨h.1 + 1, by omega⟩
      (|(Ptilde h s a).exp Vhat - (Md.trans h s a).exp Vhat| ≤
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vhat) ∧
      (|(Ptilde h s a).exp Vund - (Md.trans h s a).exp Vund| ≤
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vund ∧
       empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vund ≤
          Real.sqrt (12 * iota2 / (m h s a : ℝ) * (Md.trans h s a).var Vund) +
            25 * (H : ℝ) * iota2 / (m h s a : ℝ)))
    (G : Fin (H - 1) → Fin S → Fin A → Prop) [∀ h s a, Decidable (G h s a)]
    (hG_cov : ∀ h s a, G h s a →
      letI : Nonempty (Fin L₀ × Fin K₀) := ⟨(⟨0, hL0⟩, ⟨0, hK0⟩)⟩
      let Nbar := ((L₀ * K₀ : ℕ) : ℝ) * ((EpisodeKernel.ofMixture (phase1MixPolicies Md.hA
        (alg2Rule S A H L₀ Md.hH lam2 lam0 hlam2_pos) iota1 D1)).trajDist Md).prob
        (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a)
      lam2 ≤ Nbar ∧ (1 / 4 : ℝ) * Nbar ≤ (m h s a : ℝ) ∧ 1 ≤ m h s a) :
    let πstar := bellmanOptPolicy Md r
    let Vund := pessEvalV Md.hH m Ptilde iota2 r πstar
    let Z := (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * iota * (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ)
    ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
      (if G h s a then
        2 * occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 (Vund ⟨h.1 + 1, by omega⟩)
      else 0) ≤
      607 * Real.sqrt Z + 191600 * Z / (H : ℝ) := by
  intro πstar Vund Z
  letI : Nonempty (Fin L₀ × Fin K₀) := ⟨(⟨0, hL0⟩, ⟨0, hK0⟩)⟩
  let rules := alg2Rule S A H L₀ Md.hH lam2 lam0 hlam2_pos
  have hrule0 : rules ⟨0, hL0⟩ = smoothRule S A H lam2 hlam2_pos Md.hH := by
    dsimp only [rules, alg2Rule]; simp
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr Md.hH
  have hiota_pos : 0 < iota := by linarith
  have hK0_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK0
  have hLogK_nn : 0 ≤ 1 + Real.log (1 + (K₀ : ℝ)) := by
    have : (1 : ℝ) ≤ 1 + (K₀ : ℝ) := by linarith
    linarith [Real.log_nonneg this]
  have hZ_nn : 0 ≤ Z := by dsimp [Z]; positivity
  -- Equation (5.5): ∑_G d / m <= 3832 * Z / (H^2 * iota)
  have h55 : ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
      (if G h s a then occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a / (m h s a : ℝ) else 0) ≤
      3832 * Z / ((H : ℝ) ^ 2 * iota) := by
    have hcor35 : ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a /
          ((K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a + lam2) ≤
        479 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ) := by
      have hlam_pos' : 0 < 100 * (H : ℝ) ^ 2 * iota := by rw [← hlam2_eq]; exact hlam2_pos
      have hr_eq : rules ⟨0, hL0⟩ = smoothRule S A H (100 * (H : ℝ) ^ 2 * iota) hlam_pos' Md.hH := by
        rw [hrule0]; subst hlam2_eq; rfl
      rw [hr_eq, hlam2_eq]
      exact corollary_3_5_inverse_count_coverage Md hH2 hK0 hiota1 hiota1_le hlam_pos'
        (by rwa [← hr_eq]) (by rwa [← hr_eq]) πstar.toHist
    have hterm : ∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A),
        (if G h s a then occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a / (m h s a : ℝ) else 0) ≤
        8 * (occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a /
          ((K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a + lam2)) := by
      intro h s a
      have hocc_nn := occupancy_nonneg Md πstar.toHist ⟨h.1, by omega⟩ s a
      have hmix_nn : 0 ≤ (K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a :=
        mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Finset.sum_nonneg fun _ _ => occupancy_nonneg _ _ _ _ _) (Nat.cast_nonneg _))
      have hden_pos : 0 < (K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a + lam2 := by
        linarith
      by_cases hG : G h s a
      · rw [if_pos hG]
        rcases hG_cov h s a hG with ⟨hN_ge_lam, hm_ge_N, hm1⟩
        have hdom := phase1Mix_expected_count_ge Md hL0 hK0 rules iota1 D1 ⟨0, hL0⟩ h s a
        have hm_ge : ((K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a + lam2) / 8 ≤
            (m h s a : ℝ) := by linarith
        have hm_pos : (0 : ℝ) < (m h s a : ℝ) := Nat.cast_pos.mpr hm1
        have hinv : 1 / (m h s a : ℝ) ≤
            8 / ((K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a + lam2) := by
          rw [div_le_div_iff₀ hm_pos hden_pos]; linarith
        calc occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a / (m h s a : ℝ)
            = occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a * (1 / (m h s a : ℝ)) := by ring
          _ ≤ occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
              (8 / ((K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a + lam2)) :=
              mul_le_mul_of_nonneg_left hinv hocc_nn
          _ = _ := by ring
      · rw [if_neg hG]; positivity
    have hsum_le : (∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        if G h s a then occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a / (m h s a : ℝ) else 0) ≤
        ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
          8 * (occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a /
            ((K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a + lam2)) :=
      Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ =>
        Finset.sum_le_sum fun a _ => hterm h s a
    have hpull : (∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        8 * (occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a /
          ((K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a + lam2))) =
        8 * ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
          occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a /
            ((K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a + lam2) := by
      simp_rw [← Finset.mul_sum]
    have hZ_id : 8 * (479 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ)) =
        3832 * Z / ((H : ℝ) ^ 2 * iota) := by
      dsimp only [Z]
      field_simp [ne_of_gt hK0_pos, ne_of_gt hH_pos, ne_of_gt hiota_pos]; ring
    linarith
  -- Global variance bound via Lemma 2.5 & Lemma 4.2(2)
  have h42 := lemma_4_2_sandwich_and_pessimism Md m Ptilde (by linarith : 0 < iota2) r
    (fun h s a hm1 => ⟨(hplan h s a hm1).1, (hplan h s a hm1).2.1⟩)
  have hvar_glob : ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
      occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a * (Md.trans h s a).var (Vund ⟨h.1 + 1, by omega⟩) ≤
      2 * (H : ℝ) ^ 2 :=
    lemma_2_5_global_variance Md hH2 πstar r Vund
      (pessEvalV_bounds Md.hH m Ptilde iota2 r πstar) h42.2.2 h42.2.1
  -- Apply Eq (5.4) pointwise on G
  have hsplit : ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
      (if G h s a then
        2 * occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 (Vund ⟨h.1 + 1, by omega⟩)
      else 0) ≤
      (∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        if G h s a then
          occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
            Real.sqrt (48 * iota / (m h s a : ℝ) * (Md.trans h s a).var (Vund ⟨h.1 + 1, by omega⟩))
        else 0) +
      50 * (H : ℝ) * iota * ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        (if G h s a then occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a / (m h s a : ℝ) else 0) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => ?_
    by_cases hG : G h s a
    · rw [if_pos hG, if_pos hG, if_pos hG]
      have hm1 := (hG_cov h s a hG).2.2
      have h54 := alg2_bonus_bound_5_4 Md hm1 (by linarith) hiota2_le (Ptilde h s a) h s a
        (Vund ⟨h.1 + 1, by omega⟩) (hplan h s a hm1).2.2
      have hocc_nn := occupancy_nonneg Md πstar.toHist ⟨h.1, by omega⟩ s a
      have hmul := mul_le_mul_of_nonneg_left h54 hocc_nn
      linarith [show 2 * occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 (Vund ⟨h.1 + 1, by omega⟩) =
        occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
          (2 * empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 (Vund ⟨h.1 + 1, by omega⟩)) by ring,
        show occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
          (50 * (H : ℝ) * iota / (m h s a : ℝ)) =
        50 * (H : ℝ) * iota * (occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a / (m h s a : ℝ)) by ring]
    · rw [if_neg hG, if_neg hG, if_neg hG, mul_zero, add_zero]
  -- Cauchy-Schwarz on the variance term
  have hcs_term : ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
      (if G h s a then
        occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
          Real.sqrt (48 * iota / (m h s a : ℝ) * (Md.trans h s a).var (Vund ⟨h.1 + 1, by omega⟩))
      else 0) ≤ 607 * Real.sqrt Z := by
    let idx := Fin (H - 1) × Fin S × Fin A
    let f : idx → ℝ := fun p => if G p.1 p.2.1 p.2.2 then
      48 * iota * (occupancy Md πstar.toHist ⟨p.1.1, by omega⟩ p.2.1 p.2.2 / (m p.1 p.2.1 p.2.2 : ℝ)) else 0
    let g : idx → ℝ := fun p => if G p.1 p.2.1 p.2.2 then
      occupancy Md πstar.toHist ⟨p.1.1, by omega⟩ p.2.1 p.2.2 *
        (Md.trans p.1 p.2.1 p.2.2).var (Vund ⟨p.1.1 + 1, by omega⟩) else 0
    have hf_nn : ∀ p, 0 ≤ f p := fun p => by
      dsimp [f]; split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg (occupancy_nonneg _ _ _ _ _) (Nat.cast_nonneg _))
      · exact le_refl 0
    have hg_nn : ∀ p, 0 ≤ g p := fun p => by
      dsimp [g]; split_ifs
      · exact mul_nonneg (occupancy_nonneg _ _ _ _ _) ((Md.trans _ _ _).var_nonneg _)
      · exact le_refl 0
    have hprod_eq : ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        (if G h s a then
          occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
            Real.sqrt (48 * iota / (m h s a : ℝ) * (Md.trans h s a).var (Vund ⟨h.1 + 1, by omega⟩))
        else 0) = ∑ p : idx, Real.sqrt (f p * g p) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
      dsimp only [f, g]
      by_cases hG : G h s a
      · rw [if_pos hG, if_pos hG, if_pos hG]
        have hocc_nn := occupancy_nonneg Md πstar.toHist ⟨h.1, by omega⟩ s a
        have hrew : 48 * iota * (occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a / (m h s a : ℝ)) *
            (occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a * (Md.trans h s a).var (Vund ⟨h.1 + 1, by omega⟩)) =
            (occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a) ^ 2 *
              (48 * iota / (m h s a : ℝ) * (Md.trans h s a).var (Vund ⟨h.1 + 1, by omega⟩)) := by ring
        rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hocc_nn]
      · rw [if_neg hG, if_neg hG, if_neg hG, mul_zero, Real.sqrt_zero]
    rw [hprod_eq]
    have hcs := cauchy_schwarz_sqrt Finset.univ f g (fun p _ => hf_nn p) (fun p _ => hg_nn p)
    have hsum_f : ∑ p : idx, f p ≤ 48 * iota * (3832 * Z / ((H : ℝ) ^ 2 * iota)) := by
      have heq : ∑ p : idx, f p = 48 * iota * ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
          (if G h s a then occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a / (m h s a : ℝ) else 0) := by
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
        dsimp only [f]; split_ifs <;> ring
      rw [heq]; exact mul_le_mul_of_nonneg_left h55 (by positivity)
    have hsum_g : ∑ p : idx, g p ≤ 2 * (H : ℝ) ^ 2 := by
      have hle : ∑ p : idx, g p ≤ ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
          occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a * (Md.trans h s a).var (Vund ⟨h.1 + 1, by omega⟩) := by
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => ?_
        dsimp only [g]; split_ifs
        · exact le_refl _
        · exact mul_nonneg (occupancy_nonneg _ _ _ _ _) ((Md.trans _ _ _).var_nonneg _)
      exact hle.trans hvar_glob
    have hprod_le : (∑ p : idx, f p) * (∑ p : idx, g p) ≤ 607 ^ 2 * Z := by
      have h1 : (∑ p : idx, f p) * (∑ p : idx, g p) ≤
          (48 * iota * (3832 * Z / ((H : ℝ) ^ 2 * iota))) * (2 * (H : ℝ) ^ 2) :=
        mul_le_mul hsum_f hsum_g (Finset.sum_nonneg fun p _ => hg_nn p) (by positivity)
      have h2 : (48 * iota * (3832 * Z / ((H : ℝ) ^ 2 * iota))) * (2 * (H : ℝ) ^ 2) = 367872 * Z := by
        field_simp [ne_of_gt hH_pos, ne_of_gt hiota_pos]; ring
      rw [h2] at h1
      have h3 : (367872 : ℝ) * Z ≤ 607 ^ 2 * Z := by nlinarith
      linarith
    calc ∑ p : idx, Real.sqrt (f p * g p)
        ≤ Real.sqrt ((∑ p : idx, f p) * (∑ p : idx, g p)) := hcs
      _ ≤ Real.sqrt (607 ^ 2 * Z) := Real.sqrt_le_sqrt hprod_le
      _ = Real.sqrt (607 ^ 2) * Real.sqrt Z := Real.sqrt_mul (by norm_num) Z
      _ = 607 * Real.sqrt Z := by rw [Real.sqrt_sq (by norm_num)]
  -- Second (lower-order) term
  have hlin_term : 50 * (H : ℝ) * iota * ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
      (if G h s a then occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a / (m h s a : ℝ) else 0) ≤
      191600 * Z / (H : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left h55 (show 0 ≤ 50 * (H : ℝ) * iota by positivity)
    have h2 : 50 * (H : ℝ) * iota * (3832 * Z / ((H : ℝ) ^ 2 * iota)) = 191600 * Z / (H : ℝ) := by
      field_simp [ne_of_gt hH_pos, ne_of_gt hiota_pos]; ring
    rwa [h2] at h1
  linarith

-- Helper: Case 1 (eps * H <= 1)
private lemma alg2_case1_subopt {S A H M : ℕ} (Md : MDP S A H)
    (hH2 : 2 ≤ H) (Rlist : Fin M → Reward S A H)
    {eps δ : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1) (hepsH : eps * (H : ℝ) ≤ 1)
    (hp : Alg2ParamsOK S A H M eps δ)
    (D : Fin (alg2K S A H M eps δ + (alg2K S A H M eps δ + alg2K S A H M eps δ)) → Traj S A H)
    (hgood : alg2JointGoodEvent Md Rlist eps δ hp.hlam2_pos
      (lt_of_lt_of_le (by norm_num) hp.hL0_ge2) hp.hK0_pos D)
    (r : Fin M) :
    optValue Md (Rlist r) - policyValue Md (Rlist r) (alg2PlannerMain Md.hS Md.hA Md.hH eps δ D Rlist r).toHist ≤ eps := by
  classical
  have hL0 : 0 < alg2L0 H eps := lt_of_lt_of_le (by norm_num) hp.hL0_ge2
  let L₀ := alg2L0 H eps
  let K₀ := alg2K0 S A H M eps δ
  let K := alg2K S A H M eps δ
  let iota1 := alg2Iota1 S A H M eps δ
  let iota2 := alg2Iota2 S A H M δ
  let iota := alg2Iota S A H M eps δ
  let lam2 := alg2Lam2 S A H M eps δ
  let lam0 := alg2Lam0 S A H M eps δ
  let rules := alg2Rule S A H L₀ Md.hH lam2 lam0 hp.hlam2_pos
  letI : Nonempty (Fin L₀ × Fin K₀) := ⟨(⟨0, hL0⟩, ⟨0, hp.hK0_pos⟩)⟩
  let p1 := splitTrajEquiv D
  let p2 := splitTrajEquiv p1.2
  let D1 := p1.1
  let Daux := p2.1
  let Dmain := p2.2
  let m := mEffCount Daux Dmain iota2
  let Ptilde := empKernelMain Md.hS Daux Dmain iota2
  let πstar := bellmanOptPolicy Md (Rlist r)
  let Vund := pessEvalV Md.hH m Ptilde iota2 (Rlist r) πstar
  let Nbar : Fin (H - 1) → Fin S → Fin A → ℝ := fun h s a =>
    (K : ℝ) * ((EpisodeKernel.ofMixture (phase1MixPolicies Md.hA rules iota1 D1)).trajDist Md).prob
      (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a)
  let U : Fin (H - 1) → Fin S → Fin A → Prop := fun h s a => Nbar h s a < lam2
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr Md.hH
  have hH2_r : (2 : ℝ) ≤ (H : ℝ) := Nat.ofNat_le_cast.mpr hH2
  have hiota_pos : 0 < iota := by linarith [hp.hiota_ge1]
  have hK0_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hp.hK0_pos
  have hL0_eq2 : L₀ = 2 := by
    dsimp only [L₀, alg2L0, alg2J]; rw [if_pos hepsH]
  have h100_le_lam2 : 100 * iota2 ≤ lam2 := by
    have h1 : iota2 ≤ iota := le_max_right _ _
    have h2 : (1 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
    dsimp only [lam2, alg2Lam2]; nlinarith
  have hU_cov : ∀ h s a, ¬ U h s a → 1 ≤ m h s a := fun h s a hnot => by
    dsimp only [U] at hnot; push_neg at hnot
    exact (hgood.2.2.2.1 h s a (le_trans h100_le_lam2 hnot)).2
  have h42 := lemma_4_2_stopping_time_subopt Md m Ptilde (by linarith [hp.hiota2_ge1]) (Rlist r)
    (fun h s a hm1 => ⟨(hgood.2.2.2.2 r h s a hm1).1.1, (hgood.2.2.2.2 r h s a hm1).2.1⟩)
    U hU_cov
  set Z := (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * iota * (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ)
  have hZ_nn : 0 ≤ Z := by
    dsimp only [Z]
    have hlog : 0 ≤ 1 + Real.log (1 + (K₀ : ℝ)) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 1 + (K₀ : ℝ) by linarith)]
    positivity
  have hZ_le : Z ≤ eps ^ 2 / 8000000 := by
    have h52 := hp.hEq52
    have hL0r : (alg2L0 H eps : ℝ) = 2 := by exact_mod_cast hL0_eq2
    rw [hL0r] at h52; norm_num at h52; exact h52
  -- Tail U bound: H * P(tau_U < H - 1) <= 95800 * Z / eps
  have hU_bound : (H : ℝ) * (trajDist Md πstar.toHist).prob (fun τ => hitTime U τ < H - 1) ≤ 95800 * Z / eps := by
    have hhit_le_sum : (trajDist Md πstar.toHist).prob (fun τ => hitTime U τ < H - 1) ≤
        ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
          if U h s a then occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a else 0 := by
      have h1 : (trajDist Md πstar.toHist).prob (fun τ => hitTime U τ < H - 1) ≤
          ∑ h : Fin (H - 1), (trajDist Md πstar.toHist).prob (fun τ => U h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2) := by
        calc (trajDist Md πstar.toHist).prob (fun τ => hitTime U τ < H - 1)
            ≤ (trajDist Md πstar.toHist).prob (fun τ => ∃ h ∈ (Finset.univ : Finset (Fin (H - 1))),
                U h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2) := by
              refine Dist.prob_mono _ fun τ hlt => ?_
              rcases (hitTime_lt_iff U τ).mp hlt with ⟨h, hh⟩; exact ⟨h, Finset.mem_univ h, hh⟩
          _ ≤ _ := (trajDist Md πstar.toHist).prob_exists_le Finset.univ _
      refine h1.trans_eq ?_
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Dist.prob_eq_exp_indicator, exp_stage_eq_sum_occupancy Md πstar.toHist ⟨h.1, by omega⟩
        (fun s a => if U h s a then (1 : ℝ) else 0)]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    have hrule0 : rules ⟨0, hL0⟩ = smoothRule S A H (100 * (H : ℝ) ^ 2 * iota) hp.hlam2_pos Md.hH := by
      dsimp only [rules, alg2Rule, lam2, alg2Lam2]; simp; rfl
    have hcor35 : ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a /
          ((K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a + lam2) ≤
        479 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ) := by
      have hsupp0 : 0 < (rolloutDist Md (mbqExplorer Md.hA
          (smoothRule S A H (100 * (H : ℝ) ^ 2 * iota) hp.hlam2_pos Md.hH) iota1 K₀)).pmf (blockTrajEquiv D1 ⟨0, hL0⟩) := by
        rw [← hrule0]; exact hgood.1 ⟨0, hL0⟩
      have hgood0 : mbqGoodEvent Md
          (smoothRule S A H (100 * (H : ℝ) ^ 2 * iota) hp.hlam2_pos Md.hH) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) := by
        rw [← hrule0]; exact hgood.2.1 ⟨0, hL0⟩
      rw [hrule0]
      exact corollary_3_5_inverse_count_coverage Md hH2 hp.hK0_pos hp.hiota1_ge1 (le_max_left _ _)
        hp.hlam2_pos hsupp0 hgood0 πstar.toHist
    have hU_le : ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        (if U h s a then occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a else 0) ≤
        2 * lam2 * ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
          occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a /
            ((K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a + lam2) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => ?_
      have hocc_nn := occupancy_nonneg Md πstar.toHist ⟨h.1, by omega⟩ s a
      have hmix_nn : 0 ≤ (K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a :=
        mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Finset.sum_nonneg fun _ _ => occupancy_nonneg _ _ _ _ _) (Nat.cast_nonneg _))
      have hden_pos : 0 < (K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a + lam2 := by
        linarith [hp.hlam2_pos]
      by_cases hU : U h s a
      · rw [if_pos hU]
        have hdom := phase1Mix_expected_count_ge Md hL0 hp.hK0_pos rules iota1 D1 ⟨0, hL0⟩ h s a
        have hden_le : (K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a + lam2 ≤ 2 * lam2 := by
          dsimp only [U, Nbar, K, alg2K] at hU; linarith
        have h1 : 1 ≤ 2 * lam2 / ((K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a + lam2) :=
          (one_le_div hden_pos).mpr hden_le
        calc occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a
            = occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a * 1 := by ring
          _ ≤ occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
              (2 * lam2 / ((K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a + lam2)) :=
              mul_le_mul_of_nonneg_left h1 hocc_nn
          _ = _ := by ring
      · rw [if_neg hU]
        exact mul_nonneg (by linarith only [hp.hlam2_pos]) (div_nonneg hocc_nn (le_of_lt hden_pos))
    have hp_le : (trajDist Md πstar.toHist).prob (fun τ => hitTime U τ < H - 1) ≤ 95800 * Z := by
      have h1 := hhit_le_sum.trans (hU_le.trans (mul_le_mul_of_nonneg_left hcor35 (by linarith [hp.hlam2_pos])))
      have h2 : 2 * lam2 * (479 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ)) = 95800 * Z := by
        dsimp only [lam2, alg2Lam2, Z]; ring
      rwa [h2] at h1
    have hH_le_inv : (H : ℝ) ≤ 1 / eps := (le_div_iff₀ heps0).mpr (by linarith)
    calc (H : ℝ) * (trajDist Md πstar.toHist).prob (fun τ => hitTime U τ < H - 1)
        ≤ (H : ℝ) * (95800 * Z) := mul_le_mul_of_nonneg_left hp_le (le_of_lt hH_pos)
      _ ≤ (1 / eps) * (95800 * Z) := mul_le_mul_of_nonneg_right hH_le_inv (by linarith [hZ_nn])
      _ = 95800 * Z / eps := by ring
  -- Good set G = ¬ U bound via alg2_good_set_bound
  have hG_bound : ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
      (if ¬ U h s a then
        2 * occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 (Vund ⟨h.1 + 1, by omega⟩)
      else 0) ≤ 607 * Real.sqrt Z + 191600 * Z / (H : ℝ) :=
    alg2_good_set_bound Md hH2 hL0 hp.hK0_pos hp.hiota1_ge1 hp.hiota2_ge1 (le_max_left _ _) (le_max_right _ _)
      rfl hp.hlam2_pos D1 m Ptilde (Rlist r) (hgood.1 ⟨0, hL0⟩) (hgood.2.1 ⟨0, hL0⟩)
      (fun h s a hm1 => ⟨(hgood.2.2.2.2 r h s a hm1).1.1, (hgood.2.2.2.2 r h s a hm1).2⟩)
      (fun h s a => ¬ U h s a)
      (fun h s a hnot => by
        dsimp only [U] at hnot; push_neg at hnot
        have h2 := hgood.2.2.2.1 h s a (le_trans h100_le_lam2 hnot)
        exact ⟨hnot, h2.1, h2.2⟩)
  -- Final numerical assembly: 95800/8e6 + 607/√(8e6) + 191600/1.6e7 < 1
  have h1 : 95800 * Z / eps ≤ 95800 / 8000000 * eps := by
    have hmul : 95800 * Z ≤ 95800 * (eps ^ 2 / 8000000) := by linarith
    rw [div_le_iff₀ heps0]; linarith [show 95800 / 8000000 * eps * eps = 95800 * (eps ^ 2 / 8000000) by ring]
  have h2 : 607 * Real.sqrt Z ≤ 0.25 * eps := by
    have hsq : Real.sqrt Z ≤ eps / 2800 := by
      have hle : Z ≤ (eps / 2800) ^ 2 := by
        calc Z ≤ eps ^ 2 / 8000000 := hZ_le
          _ ≤ (eps / 2800) ^ 2 := by
            have : (eps / 2800) ^ 2 = eps ^ 2 / 7840000 := by ring
            rw [this]; exact div_le_div_of_nonneg_left (sq_nonneg eps) (by norm_num) (by norm_num)
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
    linarith
  have h3 : 191600 * Z / (H : ℝ) ≤ 191600 / 16000000 * eps := by
    have hZ_eps : Z ≤ eps / 8000000 := by
      have : eps ^ 2 ≤ eps := by nlinarith
      linarith
    have hdiv : 191600 * Z / (H : ℝ) ≤ 191600 * (eps / 8000000) / 2 :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) hH2_r
    linarith
  change optValue Md (Rlist r) - policyValue Md (Rlist r) (viLcbPolicy Md.hA Md.hH m Ptilde iota2 (Rlist r)).toHist ≤ eps
  linarith

-- Helper: Single dyadic bucket M_j bound in Case 2 with exact cancellation of Lam_j = 2^j * lam0
private lemma alg2_case2_bucket_bound {S A H L₀ K₀ J : ℕ} (Md : MDP S A H)
    (hH2 : 2 ≤ H) (hL0 : 0 < L₀) (hK0 : 1 ≤ K₀) (hL0_ge : J + 2 ≤ L₀)
    {eps iota1 iota2 iota lam2 lam0 : ℝ}
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hiota1 : 1 ≤ iota1) (hiota2 : 1 ≤ iota2) (hiota1_le : iota1 ≤ iota) (hiota2_le : iota2 ≤ iota)
    (hlam2_eq : lam2 = 100 * (H : ℝ) ^ 2 * iota) (hlam2_pos : 0 < lam2)
    (hlam0_eq : lam0 = 100 * (H : ℝ) * iota / eps) (hlam0_pos : 0 < lam0)
    (h2J_lt_2lam2 : (2 : ℝ) ^ J * lam0 < 2 * lam2)
    (D1 : Fin (L₀ * K₀) → Traj S A H)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S))
    (r : Reward S A H)
    (hsupp : ∀ idx : Fin L₀, 0 < (rolloutDist Md (mbqExplorer Md.hA
      (alg2Rule S A H L₀ Md.hH lam2 lam0 hlam2_pos idx) iota1 K₀)).pmf (blockTrajEquiv D1 idx))
    (hgood : ∀ idx : Fin L₀, mbqGoodEvent Md (alg2Rule S A H L₀ Md.hH lam2 lam0 hlam2_pos idx) iota1
      (blockTrajEquiv D1 idx))
    (hcount : ∀ h s a,
      letI : Nonempty (Fin L₀ × Fin K₀) := ⟨(⟨0, hL0⟩, ⟨0, hK0⟩)⟩
      let Nbar := ((L₀ * K₀ : ℕ) : ℝ) * ((EpisodeKernel.ofMixture (phase1MixPolicies Md.hA
        (alg2Rule S A H L₀ Md.hH lam2 lam0 hlam2_pos) iota1 D1)).trajDist Md).prob
        (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a)
      100 * iota2 ≤ Nbar → (1 / 4 : ℝ) * Nbar ≤ (m h s a : ℝ) ∧ 1 ≤ m h s a)
    (hplan : ∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A), 1 ≤ m h s a →
      let Vhat := viLcbV Md.hA Md.hH m Ptilde iota2 r ⟨h.1 + 1, by omega⟩
      let Vund := pessEvalV Md.hH m Ptilde iota2 r (bellmanOptPolicy Md r) ⟨h.1 + 1, by omega⟩
      (|(Ptilde h s a).exp Vhat - (Md.trans h s a).exp Vhat| ≤
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vhat) ∧
      (|(Ptilde h s a).exp Vund - (Md.trans h s a).exp Vund| ≤
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vund ∧
       empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vund ≤
          Real.sqrt (12 * iota2 / (m h s a : ℝ) * (Md.trans h s a).var Vund) +
            25 * (H : ℝ) * iota2 / (m h s a : ℝ)))
    (j : Fin J) :
    letI : Nonempty (Fin L₀ × Fin K₀) := ⟨(⟨0, hL0⟩, ⟨0, hK0⟩)⟩
    let rules := alg2Rule S A H L₀ Md.hH lam2 lam0 hlam2_pos
    let Nbar : Fin (H - 1) → Fin S → Fin A → ℝ := fun h s a =>
      ((L₀ * K₀ : ℕ) : ℝ) * ((EpisodeKernel.ofMixture (phase1MixPolicies Md.hA rules iota1 D1)).trajDist Md).prob
        (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a)
    let Mj : Fin (H - 1) → Fin S → Fin A → Prop := fun h s a =>
      (2 : ℝ) ^ j.1 * lam0 ≤ Nbar h s a ∧ Nbar h s a < (2 : ℝ) ^ (j.1 + 1) * lam0
    let πstar := bellmanOptPolicy Md r
    let Vund := pessEvalV Md.hH m Ptilde iota2 r πstar
    let Z := (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * iota * (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ)
    ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
      (if Mj h s a then
        2 * occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 (Vund ⟨h.1 + 1, by omega⟩)
      else 0) ≤ 538211 * Z := by
  classical
  letI : Nonempty (Fin L₀ × Fin K₀) := ⟨(⟨0, hL0⟩, ⟨0, hK0⟩)⟩
  intro rules Nbar Mj πstar Vund Z
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr Md.hH
  have hiota_pos : 0 < iota := by linarith only [hiota1, hiota1_le]
  have hK0_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK0
  have hLogK_nn : 0 ≤ 1 + Real.log (1 + (K₀ : ℝ)) := by
    linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 1 + (K₀ : ℝ) by linarith only [hK0_pos])]
  have hZ_nn : 0 ≤ Z := by dsimp only [Z]; positivity
  have hlam0_ge : 100 * (H : ℝ) * iota ≤ lam0 := by
    rw [hlam0_eq, le_div_iff₀ heps0]
    have hpos : 0 ≤ 100 * (H : ℝ) * iota := by positivity
    nlinarith only [hpos, heps1]
  have h100_le_lam0 : 100 * iota2 ≤ lam0 := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := Nat.one_le_cast.mpr Md.hH
    nlinarith only [hlam0_ge, hiota2_le, hH1, hiota_pos]
  let Lamj : ℝ := (2 : ℝ) ^ j.1 * lam0
  have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j.1 := one_le_pow₀ (by norm_num)
  have hLamj_pos : 0 < Lamj := mul_pos (pow_pos (by norm_num) _) hlam0_pos
  have hLamj_ge : 100 * (H : ℝ) * iota ≤ Lamj := by
    dsimp only [Lamj]
    have h1 : lam0 ≤ (2 : ℝ) ^ j.1 * lam0 := by nlinarith only [h2pow_ge1, hlam0_pos]
    linarith only [hlam0_ge, h1]
  have h42_pess := lemma_4_2_sandwich_and_pessimism Md m Ptilde (by linarith only [hiota2]) r
    (fun h s a hm1 => ⟨(hplan h s a hm1).1, (hplan h s a hm1).2.1⟩)
  -- (a) Hitting probability bound via Run j (index j + 1)
  let mj : Fin L₀ := ⟨j.1 + 1, by omega⟩
  have hrule_j : rules mj = indicatorRule S A H (6 * Lamj) := by
    dsimp only [rules, alg2Rule, mj, Lamj]; simp [mul_assoc]
  have hpj : (trajDist Md πstar.toHist).prob (fun τ => hitTime Mj τ < H - 1) ≤
      1140 * Lamj * (S : ℝ) * (A : ℝ) * (H : ℝ) * (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ) := by
    have hsupp_j : 0 < (rolloutDist Md (mbqExplorer Md.hA (indicatorRule S A H (6 * Lamj)) iota1 K₀)).pmf
        (blockTrajEquiv D1 mj) := by rw [← hrule_j]; exact hsupp mj
    have hgood_j : mbqGoodEvent Md (indicatorRule S A H (6 * Lamj)) iota1 (blockTrajEquiv D1 mj) := by
      rw [← hrule_j]; exact hgood mj
    have hcor36 := corollary_3_6_hitting_probability Md hH2 hK0 hiota1 hiota1_le
      hLamj_ge hsupp_j hgood_j πstar.toHist
    refine (Dist.prob_mono _ fun τ hlt => ?_).trans hcor36
    rcases (hitTime_lt_iff Mj τ).mp hlt with ⟨h, hh⟩
    refine ⟨h, ?_⟩
    have hdom := phase1Mix_expected_count_ge Md hL0 hK0 rules iota1 D1 mj h
      (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2
    rw [hrule_j] at hdom
    have h2j1 : (2 : ℝ) ^ (j.1 + 1) * lam0 = 2 * Lamj := by dsimp only [Lamj]; rw [pow_succ]; ring
    dsimp only [Mj, Nbar] at hh
    set occ := (K₀ : ℝ) * mbqMixOcc Md (indicatorRule S A H (6 * Lamj)) iota1
      (blockTrajEquiv D1 mj) h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2
    set nb := ((L₀ * K₀ : ℕ) : ℝ) * ((EpisodeKernel.ofMixture (phase1MixPolicies Md.hA rules iota1 D1)).trajDist Md).prob
      (fun τ' => (τ' ⟨h.1, by omega⟩).1 = (τ ⟨h.1, by omega⟩).1 ∧ (τ' ⟨h.1, by omega⟩).2 = (τ ⟨h.1, by omega⟩).2)
    linarith only [hdom, hh.2, h2j1]
  -- Stopping-time variance bound on M_j via Lemma 2.5
  have hvar_j : ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
      (if Mj h s a then
        occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a * (Md.trans h s a).var (Vund ⟨h.1 + 1, by omega⟩)
      else 0) ≤
      2280 * Lamj * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ) := by
    have h25 := lemma_2_5_stopping_time_variance Md hH2 πstar r Vund
      (pessEvalV_bounds Md.hH m Ptilde iota2 r πstar) h42_pess.2.2 h42_pess.2.1 Mj
    have h1 := h25.trans (mul_le_mul_of_nonneg_left hpj (by positivity))
    have h2 : 2 * (H : ℝ) ^ 2 * (1140 * Lamj * (S : ℝ) * (A : ℝ) * (H : ℝ) *
        (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ)) =
        2280 * Lamj * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ) := by ring
    rwa [h2] at h1
  -- (b) Total occupancy bound on M_j via Run star (index 0)
  have hocc_j : ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
      (if Mj h s a then occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a else 0) ≤ 143700 * Z := by
    have hlam_pos' : 0 < 100 * (H : ℝ) ^ 2 * iota := by rw [← hlam2_eq]; exact hlam2_pos
    have hrule0 : rules ⟨0, hL0⟩ = smoothRule S A H (100 * (H : ℝ) ^ 2 * iota) hlam_pos' Md.hH := by
      dsimp only [rules, alg2Rule]; rw [if_pos rfl]; subst hlam2_eq; rfl
    have hsupp0 : 0 < (rolloutDist Md (mbqExplorer Md.hA
        (smoothRule S A H (100 * (H : ℝ) ^ 2 * iota) hlam_pos' Md.hH) iota1 K₀)).pmf (blockTrajEquiv D1 ⟨0, hL0⟩) := by
      rw [← hrule0]; exact hsupp ⟨0, hL0⟩
    have hgood0 : mbqGoodEvent Md
        (smoothRule S A H (100 * (H : ℝ) ^ 2 * iota) hlam_pos' Md.hH) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) := by
      rw [← hrule0]; exact hgood ⟨0, hL0⟩
    have hcor35 : ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a /
          ((K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a + lam2) ≤
        479 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ) := by
      rw [hrule0, hlam2_eq]
      exact corollary_3_5_inverse_count_coverage Md hH2 hK0 hiota1 hiota1_le hlam_pos' hsupp0 hgood0 πstar.toHist
    have hle_3lam : ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        (if Mj h s a then occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a else 0) ≤
        3 * lam2 * ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
          occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a /
            ((K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a + lam2) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => ?_
      have hocc_nn := occupancy_nonneg Md πstar.toHist ⟨h.1, by omega⟩ s a
      have hmix_nn : 0 ≤ (K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a :=
        mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Finset.sum_nonneg fun _ _ => occupancy_nonneg _ _ _ _ _) (Nat.cast_nonneg _))
      have hden_pos : 0 < (K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a + lam2 := by
        linarith only [hmix_nn, hlam2_pos]
      by_cases hM : Mj h s a
      · rw [if_pos hM]
        have hdom := phase1Mix_expected_count_ge Md hL0 hK0 rules iota1 D1 ⟨0, hL0⟩ h s a
        have hpow_le : (2 : ℝ) ^ (j.1 + 1) ≤ (2 : ℝ) ^ J :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt j.2)
        have h2j1_lt : (2 : ℝ) ^ (j.1 + 1) * lam0 < 2 * lam2 :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow_le (le_of_lt hlam0_pos)) h2J_lt_2lam2
        have hden_le : (K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a + lam2 ≤ 3 * lam2 := by
          dsimp only [Mj, Nbar] at hM; linarith only [hdom, hM.2, h2j1_lt]
        have h1 : 1 ≤ 3 * lam2 / ((K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a + lam2) :=
          (one_le_div hden_pos).mpr hden_le
        calc occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a
            = occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a * 1 := by ring
          _ ≤ occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
              (3 * lam2 / ((K₀ : ℝ) * mbqMixOcc Md (rules ⟨0, hL0⟩) iota1 (blockTrajEquiv D1 ⟨0, hL0⟩) h s a + lam2)) :=
              mul_le_mul_of_nonneg_left h1 hocc_nn
          _ = _ := by ring
      · rw [if_neg hM]
        exact mul_nonneg (by linarith only [hlam2_pos]) (div_nonneg hocc_nn (le_of_lt hden_pos))
    have h1 := hle_3lam.trans (mul_le_mul_of_nonneg_left hcor35 (by linarith only [hlam2_pos]))
    have h2 : 3 * lam2 * (479 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ)) = 143700 * Z := by
      rw [hlam2_eq]; dsimp only [Z]; ring
    rwa [h2] at h1
  -- (c) Apply Eq (5.4), sample count bound m >= Lam_j / 4, and Cauchy-Schwarz with exact Lam_j cancellation
  have hm_ge_j : ∀ h s a, Mj h s a → Lamj / 4 ≤ (m h s a : ℝ) ∧ 1 ≤ m h s a := fun h s a hM => by
    have hge100 : 100 * iota2 ≤ Nbar h s a := by
      have h1 : lam0 ≤ Lamj := by dsimp only [Lamj]; nlinarith only [h2pow_ge1, hlam0_pos]
      linarith only [h100_le_lam0, h1, hM.1]
    have h2 := hcount h s a hge100
    exact ⟨by linarith only [hM.1, h2.1], h2.2⟩
  have hsplit_j : ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
      (if Mj h s a then
        2 * occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 (Vund ⟨h.1 + 1, by omega⟩)
      else 0) ≤
      (∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        if Mj h s a then
          occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
            Real.sqrt (192 * iota / Lamj * (Md.trans h s a).var (Vund ⟨h.1 + 1, by omega⟩))
        else 0) +
      (2 * eps) * ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        (if Mj h s a then occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a else 0) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => ?_
    by_cases hM : Mj h s a
    · rw [if_pos hM, if_pos hM, if_pos hM]
      rcases hm_ge_j h s a hM with ⟨hm_ge_Lam, hm1⟩
      have hm_pos : (0 : ℝ) < (m h s a : ℝ) := Nat.cast_pos.mpr hm1
      have h54 := alg2_bonus_bound_5_4 Md hm1 (by linarith only [hiota2]) hiota2_le
        (Ptilde h s a) h s a (Vund ⟨h.1 + 1, by omega⟩) (hplan h s a hm1).2.2
      have hvar_le : Real.sqrt (48 * iota / (m h s a : ℝ) * (Md.trans h s a).var (Vund ⟨h.1 + 1, by omega⟩)) ≤
          Real.sqrt (192 * iota / Lamj * (Md.trans h s a).var (Vund ⟨h.1 + 1, by omega⟩)) := by
        apply Real.sqrt_le_sqrt
        have hdiv : 48 * iota / (m h s a : ℝ) ≤ 192 * iota / Lamj := by
          rw [div_le_div_iff₀ hm_pos hLamj_pos]
          have h1 := mul_le_mul_of_nonneg_left hm_ge_Lam
            (show (0 : ℝ) ≤ 192 * iota from mul_nonneg (by norm_num) (le_of_lt hiota_pos))
          linarith only [h1]
        exact mul_le_mul_of_nonneg_right hdiv ((Md.trans h s a).var_nonneg _)
      have hlin_le : 50 * (H : ℝ) * iota / (m h s a : ℝ) ≤ 2 * eps := by
        have hm_ge_lam0 : lam0 / 4 ≤ (m h s a : ℝ) := by
          have h1 : lam0 ≤ Lamj := by dsimp only [Lamj]; nlinarith only [h2pow_ge1, hlam0_pos]
          linarith only [h1, hm_ge_Lam]
        rw [div_le_iff₀ hm_pos]
        have hlam0_eq2 : 2 * eps * (lam0 / 4) = 50 * (H : ℝ) * iota := by
          rw [hlam0_eq]; field_simp [ne_of_gt heps0]; ring
        have hmul := mul_le_mul_of_nonneg_left hm_ge_lam0
          (show (0 : ℝ) ≤ 2 * eps from mul_nonneg (by norm_num) (le_of_lt heps0))
        linarith only [hmul, hlam0_eq2]
      have hocc_nn := occupancy_nonneg Md πstar.toHist ⟨h.1, by omega⟩ s a
      have hcomb : 2 * empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 (Vund ⟨h.1 + 1, by omega⟩) ≤
          Real.sqrt (192 * iota / Lamj * (Md.trans h s a).var (Vund ⟨h.1 + 1, by omega⟩)) + 2 * eps := by
        linarith only [h54, hvar_le, hlin_le]
      have hmul := mul_le_mul_of_nonneg_left hcomb hocc_nn
      linarith only [hmul]
    · rw [if_neg hM, if_neg hM, if_neg hM, mul_zero, add_zero]
  -- Cauchy-Schwarz with exact Lam_j cancellation
  have hcs_j : ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
      (if Mj h s a then
        occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
          Real.sqrt (192 * iota / Lamj * (Md.trans h s a).var (Vund ⟨h.1 + 1, by omega⟩))
      else 0) ≤ 250811 * Z := by
    let idx := Fin (H - 1) × Fin S × Fin A
    let f : idx → ℝ := fun p => if Mj p.1 p.2.1 p.2.2 then
      (192 * iota / Lamj) * occupancy Md πstar.toHist ⟨p.1.1, by omega⟩ p.2.1 p.2.2 else 0
    let g : idx → ℝ := fun p => if Mj p.1 p.2.1 p.2.2 then
      occupancy Md πstar.toHist ⟨p.1.1, by omega⟩ p.2.1 p.2.2 *
        (Md.trans p.1 p.2.1 p.2.2).var (Vund ⟨p.1.1 + 1, by omega⟩) else 0
    have hf_nn : ∀ p, 0 ≤ f p := fun p => by
      dsimp only [f]; split_ifs
      · exact mul_nonneg (by positivity) (occupancy_nonneg _ _ _ _ _)
      · exact le_refl 0
    have hg_nn : ∀ p, 0 ≤ g p := fun p => by
      dsimp only [g]; split_ifs
      · exact mul_nonneg (occupancy_nonneg _ _ _ _ _) ((Md.trans _ _ _).var_nonneg _)
      · exact le_refl 0
    have hprod_eq : ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        (if Mj h s a then
          occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
            Real.sqrt (192 * iota / Lamj * (Md.trans h s a).var (Vund ⟨h.1 + 1, by omega⟩))
        else 0) = ∑ p : idx, Real.sqrt (f p * g p) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
      dsimp only [f, g]
      by_cases hM : Mj h s a
      · rw [if_pos hM, if_pos hM, if_pos hM]
        have hocc_nn := occupancy_nonneg Md πstar.toHist ⟨h.1, by omega⟩ s a
        have hrew : (192 * iota / Lamj) * occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
            (occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a * (Md.trans h s a).var (Vund ⟨h.1 + 1, by omega⟩)) =
            (occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a) ^ 2 *
              (192 * iota / Lamj * (Md.trans h s a).var (Vund ⟨h.1 + 1, by omega⟩)) := by ring
        rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hocc_nn]
      · rw [if_neg hM, if_neg hM, if_neg hM, mul_zero, Real.sqrt_zero]
    rw [hprod_eq]
    have hcs := cauchy_schwarz_sqrt Finset.univ f g (fun p _ => hf_nn p) (fun p _ => hg_nn p)
    have hsum_f : ∑ p : idx, f p ≤ (192 * iota / Lamj) * (143700 * Z) := by
      have heq : ∑ p : idx, f p = (192 * iota / Lamj) * ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
          (if Mj h s a then occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a else 0) := by
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
        dsimp only [f]; split_ifs <;> ring
      rw [heq]; exact mul_le_mul_of_nonneg_left hocc_j (by positivity)
    have hsum_g : ∑ p : idx, g p ≤
        2280 * Lamj * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ) := by
      have heq : ∑ p : idx, g p = ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
          (if Mj h s a then
            occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a * (Md.trans h s a).var (Vund ⟨h.1 + 1, by omega⟩)
          else 0) := by
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rfl
      rw [heq]; exact hvar_j
    have hprod_cancel : (∑ p : idx, f p) * (∑ p : idx, g p) ≤ (250811 * Z) ^ 2 := by
      have h1 : (∑ p : idx, f p) * (∑ p : idx, g p) ≤
          ((192 * iota / Lamj) * (143700 * Z)) *
          (2280 * Lamj * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ)) :=
        mul_le_mul hsum_f hsum_g (Finset.sum_nonneg fun p _ => hg_nn p)
          (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (le_of_lt hiota_pos)) (le_of_lt hLamj_pos))
            (mul_nonneg (by norm_num) hZ_nn))
      have hcancel : ((192 * iota / Lamj) * (143700 * Z)) *
          (2280 * Lamj * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ)) =
          62906112000 * Z ^ 2 := by
        dsimp only [Z]
        field_simp [ne_of_gt hLamj_pos, ne_of_gt hK0_pos]; ring
      rw [hcancel] at h1
      have h2 : (62906112000 : ℝ) * Z ^ 2 ≤ (250811 * Z) ^ 2 := by
        have heq : (250811 * Z) ^ 2 = 62906157721 * Z ^ 2 := by ring
        rw [heq]; nlinarith only [sq_nonneg Z]
      linarith only [h1, h2]
    calc ∑ p : idx, Real.sqrt (f p * g p)
        ≤ Real.sqrt ((∑ p : idx, f p) * (∑ p : idx, g p)) := hcs
      _ ≤ Real.sqrt ((250811 * Z) ^ 2) := Real.sqrt_le_sqrt hprod_cancel
      _ = 250811 * Z := Real.sqrt_sq (mul_nonneg (by norm_num) hZ_nn)
  have hlin_j : (2 * eps) * ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
      (if Mj h s a then occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a else 0) ≤ 287400 * Z := by
    have h1 := mul_le_mul_of_nonneg_left hocc_j (show (0 : ℝ) ≤ 2 * eps from mul_nonneg (by norm_num) (le_of_lt heps0))
    have h2 : 2 * eps * (143700 * Z) ≤ 287400 * Z := by nlinarith only [heps1, hZ_nn]
    linarith only [h1, h2]
  linarith only [hsplit_j, hcs_j, hlin_j]

private lemma dyadic_partition_sum_le {S A H J : ℕ}
    (Nbar f : Fin (H - 1) → Fin S → Fin A → ℝ) (lam0 : ℝ)
    (hf_nn : ∀ h s a, 0 ≤ f h s a) :
    let U0 : Fin (H - 1) → Fin S → Fin A → Prop := fun h s a => Nbar h s a < lam0
    let Mj : Fin J → Fin (H - 1) → Fin S → Fin A → Prop := fun j h s a =>
      (2 : ℝ) ^ j.1 * lam0 ≤ Nbar h s a ∧ Nbar h s a < (2 : ℝ) ^ (j.1 + 1) * lam0
    let G : Fin (H - 1) → Fin S → Fin A → Prop := fun h s a => (2 : ℝ) ^ J * lam0 ≤ Nbar h s a
    (∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A, if ¬ U0 h s a then f h s a else 0) ≤
    (∑ j : Fin J, ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A, if Mj j h s a then f h s a else 0) +
    (∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A, if G h s a then f h s a else 0) := by
  classical
  intro U0 Mj G
  have hpt : ∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A),
      (if ¬ U0 h s a then f h s a else 0) ≤
      (∑ j : Fin J, if Mj j h s a then f h s a else 0) + (if G h s a then f h s a else 0) := by
    intro h s a
    have hnn := hf_nn h s a
    by_cases hnot : ¬ U0 h s a
    · rw [if_pos hnot]
      dsimp only [U0] at hnot; push_neg at hnot
      by_cases hG : G h s a
      · rw [if_pos hG]
        have hsum_nn : 0 ≤ ∑ j : Fin J, if Mj j h s a then f h s a else 0 :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
        linarith
      · rw [if_neg hG, add_zero]
        dsimp only [G] at hG; push_neg at hG
        have hex : ∃ j : Fin J, Mj j h s a := by
          have hind : ∀ k : ℕ, (2 : ℝ) ^ 0 * lam0 ≤ Nbar h s a → Nbar h s a < (2 : ℝ) ^ k * lam0 →
              ∃ j : ℕ, j < k ∧ (2 : ℝ) ^ j * lam0 ≤ Nbar h s a ∧ Nbar h s a < (2 : ℝ) ^ (j + 1) * lam0 := by
            intro k
            induction k with
            | zero => intro h1 h2; linarith
            | succ k' ih =>
              intro h1 h2
              by_cases hlt : Nbar h s a < (2 : ℝ) ^ k' * lam0
              · rcases ih h1 hlt with ⟨j, hjk, hj1, hj2⟩
                exact ⟨j, Nat.lt_succ_of_lt hjk, hj1, hj2⟩
              · push_neg at hlt
                exact ⟨k', Nat.lt_succ_self k', hlt, h2⟩
          rcases hind J (by simpa using hnot) hG with ⟨j, hjJ, hj1, hj2⟩
          exact ⟨⟨j, hjJ⟩, hj1, hj2⟩
        rcases hex with ⟨j0, hj0⟩
        have hle := Finset.single_le_sum (f := fun j : Fin J => if Mj j h s a then f h s a else 0)
          (fun _ _ => by dsimp only; split_ifs <;> linarith) (Finset.mem_univ j0)
        dsimp only at hle; rwa [if_pos hj0] at hle
    · rw [if_neg hnot]
      exact add_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith) (by split_ifs <;> linarith)
  have h1 : (∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A, if ¬ U0 h s a then f h s a else 0) ≤
      ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        ((∑ j : Fin J, if Mj j h s a then f h s a else 0) + (if G h s a then f h s a else 0)) :=
    Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => hpt h s a
  simp_rw [Finset.sum_add_distrib] at h1
  have hswap : (∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A, ∑ j : Fin J, if Mj j h s a then f h s a else 0) =
      ∑ j : Fin J, ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A, if Mj j h s a then f h s a else 0 := by
    conv_lhs => arg 2; ext h; arg 2; ext s; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext h; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rwa [hswap] at h1

-- Helper: Case 2 (1 < eps * H) — Dyadic Bucketing and Exact Scale Cancellation
private lemma alg2_case2_subopt {S A H M : ℕ} (Md : MDP S A H)
    (hH2 : 2 ≤ H) (Rlist : Fin M → Reward S A H)
    {eps δ : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1) (hepsH : 1 < eps * (H : ℝ))
    (hp : Alg2ParamsOK S A H M eps δ)
    (D : Fin (alg2K S A H M eps δ + (alg2K S A H M eps δ + alg2K S A H M eps δ)) → Traj S A H)
    (hgood : alg2JointGoodEvent Md Rlist eps δ hp.hlam2_pos
      (lt_of_lt_of_le (by norm_num) hp.hL0_ge2) hp.hK0_pos D)
    (r : Fin M) :
    optValue Md (Rlist r) - policyValue Md (Rlist r) (alg2PlannerMain Md.hS Md.hA Md.hH eps δ D Rlist r).toHist ≤ eps := by
  classical
  have hL0 : 0 < alg2L0 H eps := lt_of_lt_of_le (by norm_num) hp.hL0_ge2
  let J := alg2J H eps
  let L₀ := alg2L0 H eps
  let K₀ := alg2K0 S A H M eps δ
  let K := alg2K S A H M eps δ
  let iota1 := alg2Iota1 S A H M eps δ
  let iota2 := alg2Iota2 S A H M δ
  let iota := alg2Iota S A H M eps δ
  let lam2 := alg2Lam2 S A H M eps δ
  let lam0 := alg2Lam0 S A H M eps δ
  let rules := alg2Rule S A H L₀ Md.hH lam2 lam0 hp.hlam2_pos
  letI : Nonempty (Fin L₀ × Fin K₀) := ⟨(⟨0, hL0⟩, ⟨0, hp.hK0_pos⟩)⟩
  let p1 := splitTrajEquiv D
  let p2 := splitTrajEquiv p1.2
  let D1 := p1.1
  let Daux := p2.1
  let Dmain := p2.2
  let m := mEffCount Daux Dmain iota2
  let Ptilde := empKernelMain Md.hS Daux Dmain iota2
  let πstar := bellmanOptPolicy Md (Rlist r)
  let Vund := pessEvalV Md.hH m Ptilde iota2 (Rlist r) πstar
  let Nbar : Fin (H - 1) → Fin S → Fin A → ℝ := fun h s a =>
    (K : ℝ) * ((EpisodeKernel.ofMixture (phase1MixPolicies Md.hA rules iota1 D1)).trajDist Md).prob
      (fun τ => (τ ⟨h.1, by omega⟩).1 = s ∧ (τ ⟨h.1, by omega⟩).2 = a)
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr Md.hH
  have hH2_r : (2 : ℝ) ≤ (H : ℝ) := Nat.ofNat_le_cast.mpr hH2
  have hiota_pos : 0 < iota := by linarith [hp.hiota_ge1]
  have hK0_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hp.hK0_pos
  have hJ_eq : J = Nat.ceil (log2 (eps * (H : ℝ))) := by
    dsimp only [J, alg2J]; rw [if_neg (not_le_of_gt hepsH)]
  have hlog2_pos : 0 < log2 (eps * (H : ℝ)) := by
    unfold log2; exact div_pos (Real.log_pos hepsH) (Real.log_pos (by norm_num))
  have hJ_ge1 : 1 ≤ J := by
    rw [hJ_eq]; exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr hlog2_pos))
  have hL0_eq : L₀ = J + 2 := rfl
  have hL0_ge3 : 3 ≤ L₀ := by omega
  have hL0_ge3_r : (3 : ℝ) ≤ (L₀ : ℝ) := Nat.ofNat_le_cast.mpr hL0_ge3
  -- Dyadic scale inequalities: lam2 <= 2^J * lam0 < 2 * lam2
  have h2J_ge : eps * (H : ℝ) ≤ (2 : ℝ) ^ J := by
    have hceil : log2 (eps * (H : ℝ)) ≤ (J : ℝ) := by rw [hJ_eq]; exact Nat.le_ceil _
    have hlog : Real.log (eps * (H : ℝ)) ≤ Real.log ((2 : ℝ) ^ J) := by
      rw [Real.log_pow]
      have hlog2 : Real.log (eps * (H : ℝ)) / Real.log 2 ≤ (J : ℝ) := hceil
      exact (div_le_iff₀ (Real.log_pos (by norm_num))).mp hlog2
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
  have h2J_lt : (2 : ℝ) ^ J < 2 * (eps * (H : ℝ)) := by
    have hceil : (J : ℝ) < log2 (eps * (H : ℝ)) + 1 := by
      rw [hJ_eq]; exact Nat.ceil_lt_add_one (le_of_lt hlog2_pos)
    have hlog : Real.log ((2 : ℝ) ^ J) < Real.log (2 * (eps * (H : ℝ))) := by
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)]
      have hlog2 : (J : ℝ) < Real.log (eps * (H : ℝ)) / Real.log 2 + 1 := hceil
      have hpos2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hmul := (lt_div_iff₀ hpos2).mp (by linarith : ((J : ℝ) - 1) < Real.log (eps * (H : ℝ)) / Real.log 2)
      linarith
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
  have hlam2_le_2J : lam2 ≤ (2 : ℝ) ^ J * lam0 := by
    dsimp only [lam2, lam0, alg2Lam2, alg2Lam0]
    have h1 : (2 : ℝ) ^ J * (100 * (H : ℝ) * iota / eps) ≥ (eps * (H : ℝ)) * (100 * (H : ℝ) * iota / eps) :=
      mul_le_mul_of_nonneg_right h2J_ge (by positivity)
    have h2 : (eps * (H : ℝ)) * (100 * (H : ℝ) * iota / eps) = 100 * (H : ℝ) ^ 2 * iota := by
      field_simp [ne_of_gt heps0]
    linarith
  have h2J_lt_2lam2 : (2 : ℝ) ^ J * lam0 < 2 * lam2 := by
    dsimp only [lam2, lam0, alg2Lam2, alg2Lam0]
    have h1 : (2 : ℝ) ^ J * (100 * (H : ℝ) * iota / eps) < (2 * (eps * (H : ℝ))) * (100 * (H : ℝ) * iota / eps) :=
      mul_lt_mul_of_pos_right h2J_lt (by positivity)
    have h2 : (2 * (eps * (H : ℝ))) * (100 * (H : ℝ) * iota / eps) = 2 * (100 * (H : ℝ) ^ 2 * iota) := by
      field_simp [ne_of_gt heps0]
    linarith
  have hlam0_ge : 100 * (H : ℝ) * iota ≤ lam0 := by
    dsimp only [lam0, alg2Lam0, iota]
    rw [le_div_iff₀ heps0]
    have hpos : 0 ≤ 100 * (H : ℝ) * alg2Iota S A H M eps δ := by
      have := hp.hiota_ge1; positivity
    nlinarith only [hpos, heps1]
  have h100_le_lam0 : 100 * iota2 ≤ lam0 := by
    have h1 : iota2 ≤ iota := le_max_right _ _
    nlinarith
  -- Partition into U₀, M_j (0 <= j < J), and G
  let U0 : Fin (H - 1) → Fin S → Fin A → Prop := fun h s a => Nbar h s a < lam0
  let Mj : Fin J → Fin (H - 1) → Fin S → Fin A → Prop := fun j h s a =>
    (2 : ℝ) ^ j.1 * lam0 ≤ Nbar h s a ∧ Nbar h s a < (2 : ℝ) ^ (j.1 + 1) * lam0
  let G : Fin (H - 1) → Fin S → Fin A → Prop := fun h s a => (2 : ℝ) ^ J * lam0 ≤ Nbar h s a
  have hU0_cov : ∀ h s a, ¬ U0 h s a → 1 ≤ m h s a := fun h s a hnot => by
    dsimp only [U0] at hnot; push_neg at hnot
    exact (hgood.2.2.2.1 h s a (le_trans h100_le_lam0 hnot)).2
  have h42 := lemma_4_2_stopping_time_subopt Md m Ptilde (by linarith [hp.hiota2_ge1]) (Rlist r)
    (fun h s a hm1 => ⟨(hgood.2.2.2.2 r h s a hm1).1.1, (hgood.2.2.2.2 r h s a hm1).2.1⟩)
    U0 hU0_cov
  set Z := (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * iota * (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ)
  have hZ_nn : 0 ≤ Z := by
    dsimp only [Z]
    have hlog : 0 ≤ 1 + Real.log (1 + (K₀ : ℝ)) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 1 + (K₀ : ℝ) by linarith)]
    positivity
  have hZ_le : Z ≤ eps ^ 2 / (4000000 * (L₀ : ℝ)) := hp.hEq52
  -- Step 5.1: Bottom tail U0 via Run 0 (m = 1)
  have hU0_bound : (H : ℝ) * (trajDist Md πstar.toHist).prob (fun τ => hitTime U0 τ < H - 1) ≤
      114000 * Z / eps := by
    let m1 : Fin L₀ := ⟨1, by omega⟩
    have hrule1 : rules m1 = indicatorRule S A H (6 * lam0) := by
      dsimp only [rules, alg2Rule, m1]; simp
    have hsupp1 : 0 < (rolloutDist Md (mbqExplorer Md.hA (indicatorRule S A H (6 * lam0)) iota1 K₀)).pmf
        (blockTrajEquiv D1 m1) := by rw [← hrule1]; exact hgood.1 m1
    have hgood1 : mbqGoodEvent Md (indicatorRule S A H (6 * lam0)) iota1 (blockTrajEquiv D1 m1) := by
      rw [← hrule1]; exact hgood.2.1 m1
    have hcor36 := corollary_3_6_hitting_probability Md hH2 hp.hK0_pos hp.hiota1_ge1 (le_max_left _ _)
      hlam0_ge hsupp1 hgood1 πstar.toHist
    have hmono : (trajDist Md πstar.toHist).prob (fun τ => hitTime U0 τ < H - 1) ≤
        (trajDist Md πstar.toHist).prob (fun τ =>
          ∃ h : Fin (H - 1), (K₀ : ℝ) * mbqMixOcc Md (indicatorRule S A H (6 * lam0)) iota1
            (blockTrajEquiv D1 m1) h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2 < 2 * lam0) := by
      refine Dist.prob_mono _ fun τ hlt => ?_
      rcases (hitTime_lt_iff U0 τ).mp hlt with ⟨h, hh⟩
      refine ⟨h, ?_⟩
      have hdom := phase1Mix_expected_count_ge Md hL0 hp.hK0_pos rules iota1 D1 m1 h
        (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2
      rw [hrule1] at hdom
      dsimp only [U0, Nbar, K, alg2K] at hh
      set occ := (K₀ : ℝ) * mbqMixOcc Md (indicatorRule S A H (6 * lam0)) iota1
        (blockTrajEquiv D1 m1) h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2
      set nb := ((L₀ * K₀ : ℕ) : ℝ) * ((EpisodeKernel.ofMixture (phase1MixPolicies Md.hA rules iota1 D1)).trajDist Md).prob
        (fun τ' => (τ' ⟨h.1, by omega⟩).1 = (τ ⟨h.1, by omega⟩).1 ∧ (τ' ⟨h.1, by omega⟩).2 = (τ ⟨h.1, by omega⟩).2)
      linarith only [hdom, hh, hp.hlam0_pos]
    have hp_le := hmono.trans hcor36
    have hmul := mul_le_mul_of_nonneg_left hp_le (le_of_lt hH_pos)
    have hrew : (H : ℝ) * (1140 * lam0 * (S : ℝ) * (A : ℝ) * (H : ℝ) *
        (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ)) = 114000 * Z / eps := by
      dsimp only [lam0, alg2Lam0, Z]; ring
    rwa [hrew] at hmul
  -- Step 5.2: Each dyadic bucket M_j (0 <= j < J) with exact cancellation of Lam_j = 2^j * lam0
  have hMj_bound : ∀ j : Fin J,
      ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        (if Mj j h s a then
          2 * occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
            empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 (Vund ⟨h.1 + 1, by omega⟩)
        else 0) ≤ 538211 * Z := fun j =>
    alg2_case2_bucket_bound Md hH2 hL0 hp.hK0_pos (by omega) heps0 heps1 hp.hiota1_ge1 hp.hiota2_ge1
      (le_max_left _ _) (le_max_right _ _) rfl hp.hlam2_pos rfl hp.hlam0_pos h2J_lt_2lam2
      D1 m Ptilde (Rlist r) hgood.1 hgood.2.1 hgood.2.2.2.1
      (fun h s a hm1 => ⟨(hgood.2.2.2.2 r h s a hm1).1.1, (hgood.2.2.2.2 r h s a hm1).2⟩) j
  -- Step 5.3: Good set G bound via alg2_good_set_bound
  have hG_bound : ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
      (if G h s a then
        2 * occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 (Vund ⟨h.1 + 1, by omega⟩)
      else 0) ≤ 607 * Real.sqrt Z + 191600 * Z / (H : ℝ) :=
    alg2_good_set_bound Md hH2 hL0 hp.hK0_pos hp.hiota1_ge1 hp.hiota2_ge1 (le_max_left _ _) (le_max_right _ _)
      rfl hp.hlam2_pos D1 m Ptilde (Rlist r) (hgood.1 ⟨0, hL0⟩) (hgood.2.1 ⟨0, hL0⟩)
      (fun h s a hm1 => ⟨(hgood.2.2.2.2 r h s a hm1).1.1, (hgood.2.2.2.2 r h s a hm1).2⟩)
      G
      (fun h s a hG => by
        have hN_lam2 : lam2 ≤ Nbar h s a := le_trans hlam2_le_2J hG
        have h100_lam2 : 100 * iota2 ≤ lam2 := by
          have hi2 : iota2 ≤ iota := le_max_right _ _
          have hHsq : (1 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith only [hH2_r]
          dsimp only [lam2, alg2Lam2]; nlinarith only [hi2, hHsq, hp.hiota_ge1]
        have h2 := hgood.2.2.2.1 h s a (le_trans h100_lam2 hN_lam2)
        exact ⟨hN_lam2, h2.1, h2.2⟩)
  -- Combine all three bounds via dyadic_partition_sum_le
  have hsum_part : ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
      (if ¬ U0 h s a then
        2 * occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 (Vund ⟨h.1 + 1, by omega⟩)
      else 0) ≤
      (J : ℝ) * (538211 * Z) + (607 * Real.sqrt Z + 191600 * Z / (H : ℝ)) := by
    let fB : Fin (H - 1) → Fin S → Fin A → ℝ := fun h s a =>
      2 * occupancy Md πstar.toHist ⟨h.1, by omega⟩ s a *
        empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 (Vund ⟨h.1 + 1, by omega⟩)
    have hfB_nn : ∀ h s a, 0 ≤ fB h s a := fun h s a => by
      have hiota2_nn : 0 ≤ iota2 := by linarith only [hp.hiota2_ge1]
      have hb_nn : 0 ≤ empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 (Vund ⟨h.1 + 1, by omega⟩) := by
        unfold empBernsteinBonus; exact add_nonneg (Real.sqrt_nonneg _) (by positivity)
      exact mul_nonneg (mul_nonneg (by norm_num) (occupancy_nonneg _ _ _ _ _)) hb_nn
    have hpart := dyadic_partition_sum_le (J := J) Nbar fB lam0 hfB_nn
    have hMsum : (∑ j : Fin J, ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        if Mj j h s a then fB h s a else 0) ≤ (J : ℝ) * (538211 * Z) := by
      calc _ ≤ ∑ _j : Fin J, 538211 * Z := Finset.sum_le_sum fun j _ => hMj_bound j
        _ = (J : ℝ) * (538211 * Z) := by simp [Finset.sum_const, nsmul_eq_mul]
    exact hpart.trans (add_le_add hMsum hG_bound)
  -- Final numerical assembly with Z <= eps^2 / (4e6 * L0), L0 >= 3, J < L0, H >= 2, eps < 1
  have hL0_pos_r : (0 : ℝ) < (L₀ : ℝ) := by linarith only [hL0_ge3_r]
  have hZ3 : Z ≤ eps ^ 2 / 12000000 :=
    hZ_le.trans (div_le_div_of_nonneg_left (sq_nonneg eps) (by norm_num) (by linarith only [hL0_ge3_r]))
  have ht1 : 114000 * Z / eps ≤ 114000 / 12000000 * eps := by
    rw [div_le_iff₀ heps0]
    linarith only [hZ3, show 114000 / 12000000 * eps * eps = 114000 * (eps ^ 2 / 12000000) by ring]
  have ht2 : (J : ℝ) * (538211 * Z) ≤ 538211 / 4000000 * eps := by
    have hJL : (J : ℝ) ≤ (L₀ : ℝ) := Nat.cast_le.mpr (by omega)
    have h1 : (J : ℝ) * (538211 * Z) ≤ (L₀ : ℝ) * (538211 * (eps ^ 2 / (4000000 * (L₀ : ℝ)))) :=
      mul_le_mul hJL (by linarith only [hZ_le]) (mul_nonneg (by norm_num) hZ_nn) (le_of_lt hL0_pos_r)
    have h2 : (L₀ : ℝ) * (538211 * (eps ^ 2 / (4000000 * (L₀ : ℝ)))) = 538211 / 4000000 * eps ^ 2 := by
      field_simp [ne_of_gt hL0_pos_r]
    have h3 : eps ^ 2 ≤ eps := by nlinarith only [heps0, heps1]
    linarith only [h1, h2, h3]
  have ht3 : 607 * Real.sqrt Z ≤ 0.25 * eps := by
    have hsq : Real.sqrt Z ≤ eps / 3000 := by
      have hle : Z ≤ (eps / 3000) ^ 2 := by
        calc Z ≤ eps ^ 2 / 12000000 := hZ3
          _ ≤ (eps / 3000) ^ 2 := by
            have heq : (eps / 3000) ^ 2 = eps ^ 2 / 9000000 := by ring
            rw [heq]; exact div_le_div_of_nonneg_left (sq_nonneg eps) (by norm_num) (by norm_num)
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
    linarith only [hsq, heps0]
  have ht4 : 191600 * Z / (H : ℝ) ≤ 191600 / 24000000 * eps := by
    have h3 : eps ^ 2 ≤ eps := by nlinarith only [heps0, heps1]
    have hZ3' : Z ≤ eps / 12000000 := by linarith only [hZ3, h3]
    have hdiv : 191600 * Z / (H : ℝ) ≤ 191600 * (eps / 12000000) / 2 :=
      div_le_div₀ (mul_nonneg (by norm_num) (by linarith only [heps0])) (by linarith only [hZ3']) (by norm_num) hH2_r
    linarith only [hdiv]
  change optValue Md (Rlist r) - policyValue Md (Rlist r) (viLcbPolicy Md.hA Md.hH m Ptilde iota2 (Rlist r)).toHist ≤ eps
  linarith only [h42, hU0_bound, hsum_part, ht1, ht2, ht3, ht4, heps0]

lemma alg2_deterministic_subopt {S A H M : ℕ} (Md : MDP S A H)
    (hH2 : 2 ≤ H) (Rlist : Fin M → Reward S A H)
    {eps δ : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1)
    (hp : Alg2ParamsOK S A H M eps δ)
    (D : Fin (alg2K S A H M eps δ + (alg2K S A H M eps δ + alg2K S A H M eps δ)) → Traj S A H)
    (hgood : alg2JointGoodEvent Md Rlist eps δ hp.hlam2_pos
      (lt_of_lt_of_le (by norm_num) hp.hL0_ge2) hp.hK0_pos D) :
    ∀ r : Fin M,
      optValue Md (Rlist r) - policyValue Md (Rlist r) (alg2PlannerMain Md.hS Md.hA Md.hH eps δ D Rlist r).toHist ≤ eps := by
  intro r
  by_cases hcase : eps * (H : ℝ) ≤ 1
  · exact alg2_case1_subopt Md hH2 Rlist heps0 heps1 hcase hp D hgood r
  · exact alg2_case2_subopt Md hH2 Rlist heps0 heps1 (lt_of_not_ge hcase) hp D hgood r

-- Section 27: Step 6 Uniform Budget Bound and Theorem 1.1

private lemma alg2_L0_and_logR_bounds {S A H M : ℕ} (hS : 1 ≤ S) (hA : 2 ≤ A) (hH : 2 ≤ H) (hM : 1 ≤ M)
    {eps δ : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (alg2L0 H eps : ℝ) ≤ 3 * Real.log (Real.exp 1 * (H : ℝ)) ∧
    Real.log (alg2R S A H M eps δ) ≤ 28 * Real.log ((S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) / (eps * δ)) := by
  have hp := alg2_params_step1 hS hA hH hM heps0 heps1 hδ0 hδ1
  have hQ_ge := hp.hQ_ge
  have hR_gt_exp23 := hp.hR_gt_exp23
  clear hp
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := Nat.one_le_cast.mpr hS
  have hA2 : (2 : ℝ) ≤ (A : ℝ) := Nat.ofNat_le_cast.mpr hA
  have hH2 : (2 : ℝ) ≤ (H : ℝ) := Nat.ofNat_le_cast.mpr hH
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith only [hH2]
  have hR_pos : 0 < alg2R S A H M eps δ := lt_trans (Real.exp_pos 23) hR_gt_exp23
  have hlog_eH : Real.log (Real.exp 1 * (H : ℝ)) = 1 + Real.log (H : ℝ) := by
    rw [Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hH_pos), Real.log_exp]
  have hlogH_nn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by linarith only [hH2])
  have hL0_le_3log : (alg2L0 H eps : ℝ) ≤ 3 * Real.log (Real.exp 1 * (H : ℝ)) := by
    rw [hlog_eH]
    unfold alg2L0 alg2J
    by_cases hcase : eps * (H : ℝ) ≤ 1
    · rw [if_pos hcase]; push_cast; linarith only [hlogH_nn]
    · rw [if_neg hcase]
      push_cast
      have hlog2_nn : 0 ≤ log2 (eps * (H : ℝ)) := by
        unfold log2; exact div_nonneg (Real.log_nonneg (le_of_lt (lt_of_not_ge hcase))) (le_of_lt (Real.log_pos (by norm_num)))
      have hceil : (Nat.ceil (log2 (eps * (H : ℝ))) : ℝ) < log2 (eps * (H : ℝ)) + 1 :=
        Nat.ceil_lt_add_one hlog2_nn
      have hmono : log2 (eps * (H : ℝ)) ≤ log2 (H : ℝ) :=
        log2_mono (mul_pos heps0 hH_pos) (by nlinarith only [heps1, hH_pos])
      have hlog2H : log2 (H : ℝ) ≤ 2 * Real.log (H : ℝ) := by
        unfold log2; rw [div_le_iff₀ (Real.log_pos (by norm_num))]
        nlinarith only [log_two_gt_half, hlogH_nn]
      linarith only [hceil, hmono, hlog2H, hlogH_nn]
  have hL0_le_3H : (alg2L0 H eps : ℝ) ≤ 3 * (H : ℝ) := by
    have hlogH : Real.log (H : ℝ) ≤ (H : ℝ) - 1 := Real.log_le_sub_one_of_pos hH_pos
    linarith only [hL0_le_3log, hlog_eH, hlogH]
  set Xlog := (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) / (eps * δ)
  have hXlog_gt4 : 4 < Xlog := by
    dsimp only [Xlog]
    rw [lt_div_iff₀ (mul_pos heps0 hδ0)]
    have hSA : (2 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith only [hS1, hA2]
    have hSAH : (4 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) := by nlinarith only [hSA, hH2]
    have h1 : (4 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) := by nlinarith only [hSAH, hM1]
    have h2 : eps * δ < 1 := by nlinarith only [heps0, heps1, hδ0, hδ1]
    nlinarith only [h1, h2]
  have hXlog_pos : 0 < Xlog := by linarith only [hXlog_gt4]
  have hXlog_ge1 : 1 ≤ Xlog := by linarith only [hXlog_gt4]
  have hlogX_gt1 : 1 < Real.log Xlog := by
    have hgt : Real.exp 1 < Xlog := by linarith only [exp_one_lt_2719, hXlog_gt4]
    have h := Real.log_lt_log (Real.exp_pos 1) hgt
    rwa [Real.log_exp] at h
  have hH_le_X : (H : ℝ) ≤ Xlog := by
    dsimp only [Xlog]; rw [le_div_iff₀ (mul_pos heps0 hδ0)]
    have hSA : (2 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith only [hS1, hA2]
    have hSAM : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (M : ℝ) := by nlinarith only [hSA, hM1]
    have hed : eps * δ ≤ 1 := by nlinarith only [heps0, heps1, hδ0, hδ1]
    have hrew : (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) = (H : ℝ) * ((S : ℝ) * (A : ℝ) * (M : ℝ)) := by ring
    rw [hrew]; nlinarith only [hH2, hSAM, hed]
  have hSAHM_d_le_X : (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) / δ ≤ Xlog := by
    dsimp only [Xlog]
    rw [div_le_div_iff₀ hδ0 (mul_pos heps0 hδ0)]
    have hnn : 0 ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) * δ := by positivity
    have hrew : (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) * (eps * δ) =
        eps * ((S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) * δ) := by ring
    rw [hrew]; nlinarith only [hnn, heps1]
  have hSAH_e_le_X : (S : ℝ) * (A : ℝ) * (H : ℝ) / eps ≤ Xlog := by
    dsimp only [Xlog]
    rw [div_le_div_iff₀ heps0 (mul_pos heps0 hδ0)]
    have hpos : 0 ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) := by positivity
    have h1 : (S : ℝ) * (A : ℝ) * (H : ℝ) * δ ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) := by
      nlinarith only [hpos, hδ1, hM1]
    have hrew1 : (S : ℝ) * (A : ℝ) * (H : ℝ) * (eps * δ) = eps * ((S : ℝ) * (A : ℝ) * (H : ℝ) * δ) := by ring
    have hrew2 : (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) * eps = eps * ((S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ)) := by ring
    rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_left h1 (le_of_lt heps0)
  have hSAH_d_le_X : (S : ℝ) * (A : ℝ) * (H : ℝ) / δ ≤ Xlog := by
    have hpos : 0 ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) := by positivity
    have h1 : (S : ℝ) * (A : ℝ) * (H : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) := by
      nlinarith only [hpos, hM1]
    exact (div_le_div_of_nonneg_right h1 (le_of_lt hδ0)).trans hSAHM_d_le_X
  have hP_le : alg2P S A H eps ≤ 1.2e7 * Xlog ^ 4 := by
    unfold alg2P
    have hH_e_le_X : (H : ℝ) / eps ≤ Xlog := by
      have hSA : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith only [hS1, hA2]
      have h1' : (H : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) := by nlinarith only [hSA, hH2]
      exact (div_le_div_of_nonneg_right h1' (le_of_lt heps0)).trans hSAH_e_le_X
    have h4 : ((S : ℝ) * (A : ℝ) * (H : ℝ) / eps) * ((H : ℝ) / eps) * (H : ℝ) * (H : ℝ) ≤ Xlog ^ 4 := by
      have hab : ((S : ℝ) * (A : ℝ) * (H : ℝ) / eps) * ((H : ℝ) / eps) ≤ Xlog * Xlog :=
        mul_le_mul hSAH_e_le_X hH_e_le_X (by positivity) (le_of_lt hXlog_pos)
      have habc : (((S : ℝ) * (A : ℝ) * (H : ℝ) / eps) * ((H : ℝ) / eps)) * (H : ℝ) ≤ (Xlog * Xlog) * Xlog :=
        mul_le_mul hab hH_le_X (le_of_lt hH_pos) (mul_nonneg (le_of_lt hXlog_pos) (le_of_lt hXlog_pos))
      have habcd := mul_le_mul habc hH_le_X (le_of_lt hH_pos) (by positivity)
      linarith only [habcd, show Xlog * Xlog * Xlog * Xlog = Xlog ^ 4 by ring]
    have hrew2 : 4000000 * ((S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 / eps ^ 2) * (3 * (H : ℝ)) =
        1.2e7 * (((S : ℝ) * (A : ℝ) * (H : ℝ) / eps) * ((H : ℝ) / eps) * (H : ℝ) * (H : ℝ)) := by
      field_simp [ne_of_gt heps0]; ring
    have hmul := mul_le_mul_of_nonneg_left hL0_le_3H (show 0 ≤ 4000000 * ((S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 / eps ^ 2) by positivity)
    linarith only [hmul, hrew2, h4]
  have hQ_le : alg2Q S A H M eps δ ≤ 60 * Xlog ^ 2 := by
    unfold alg2Q
    refine max_le ?_ ?_
    · have hfac : 0 ≤ 20 * ((S : ℝ) * (A : ℝ) * (H : ℝ) / δ) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hL0_le_3H hfac
      have h1 : 20 * (alg2L0 H eps : ℝ) * (S : ℝ) * (A : ℝ) * (H : ℝ) / δ ≤
          60 * (((S : ℝ) * (A : ℝ) * (H : ℝ) / δ) * (H : ℝ)) := by
        linarith only [hmul,
          show 20 * (alg2L0 H eps : ℝ) * (S : ℝ) * (A : ℝ) * (H : ℝ) / δ =
            (alg2L0 H eps : ℝ) * (20 * ((S : ℝ) * (A : ℝ) * (H : ℝ) / δ)) by ring,
          show (3 * (H : ℝ)) * (20 * ((S : ℝ) * (A : ℝ) * (H : ℝ) / δ)) =
            60 * (((S : ℝ) * (A : ℝ) * (H : ℝ) / δ) * (H : ℝ)) by ring]
      have h2 : ((S : ℝ) * (A : ℝ) * (H : ℝ) / δ) * (H : ℝ) ≤ Xlog ^ 2 := by
        have hm := mul_le_mul hSAH_d_le_X hH_le_X (le_of_lt hH_pos) (le_of_lt hXlog_pos)
        linarith only [hm, show Xlog * Xlog = Xlog ^ 2 by ring]
      linarith only [h1, h2]
    · have h1 : 24 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) / δ =
          24 * ((S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) / δ) := by ring
      have h2 : Xlog ≤ Xlog ^ 2 := by nlinarith only [hXlog_ge1]
      linarith only [h1, h2, hSAHM_d_le_X, hXlog_pos]
  have hR_le : alg2R S A H M eps δ ≤ 7.2e8 * Xlog ^ 7 := by
    unfold alg2R
    have hPQ : alg2P S A H eps * alg2Q S A H M eps δ ≤ (1.2e7 * Xlog ^ 4) * (60 * Xlog ^ 2) :=
      mul_le_mul hP_le hQ_le (by linarith only [hQ_ge]) (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hXlog_pos) 4))
    have hPQH := mul_le_mul hPQ hH_le_X (le_of_lt hH_pos)
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hXlog_pos) 4))
        (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hXlog_pos) 2)))
    linarith only [hPQH, show 1.2e7 * Xlog ^ 4 * (60 * Xlog ^ 2) * Xlog = 7.2e8 * Xlog ^ 7 by ring]
  have hlogR_le : Real.log (alg2R S A H M eps δ) ≤ 28 * Real.log Xlog := by
    have hlog := Real.log_le_log hR_pos hR_le
    rw [Real.log_mul (by norm_num) (ne_of_gt (pow_pos hXlog_pos 7)), Real.log_pow] at hlog
    push_cast at hlog
    have hlog72 : Real.log 7.2e8 < 21 := by
      have h := Real.log_lt_log (by norm_num) exp_21_gt_72e8
      rwa [Real.log_exp] at h
    linarith only [hlog, hlog72, hlogX_gt1]
  exact ⟨hL0_le_3log, hlogR_le⟩

theorem alg2_budget_bound {S A H M : ℕ} (hS : 1 ≤ S) (hA : 2 ≤ A) (hH : 2 ≤ H) (hM : 1 ≤ M)
    {eps δ : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((alg2K S A H M eps δ + (alg2K S A H M eps δ + alg2K S A H M eps δ) : ℕ) : ℝ) ≤
      1.5e12 * ((S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 / eps ^ 2) *
        (Real.log (Real.exp 1 * (H : ℝ))) ^ 2 *
        (Real.log ((S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) / (eps * δ))) ^ 2 := by
  have hp := alg2_params_step1 hS hA hH hM heps0 heps1 hδ0 hδ1
  have hP_ge := hp.hP_ge
  have hR_gt_exp23 := hp.hR_gt_exp23
  clear hp
  rcases alg2_L0_and_logR_bounds hS hA hH hM heps0 heps1 hδ0 hδ1 with ⟨hL0_le_3log, hlogR_le⟩
  set Xlog := (S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) / (eps * δ)
  have hlogR_gt23 : 23 < Real.log (alg2R S A H M eps δ) := by
    have h := Real.log_lt_log (Real.exp_pos 23) hR_gt_exp23
    rwa [Real.log_exp] at h
  have hK0_le17 : (alg2K0 S A H M eps δ : ℝ) ≤
      17 * alg2P S A H eps * (Real.log (alg2R S A H M eps δ)) ^ 2 := by
    have hlt := Nat.ceil_lt_add_one
      (show (0 : ℝ) ≤ 16 * alg2P S A H eps * (Real.log (alg2R S A H M eps δ)) ^ 2 from
        mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hP_ge])) (sq_nonneg _))
    have h1 : (1 : ℝ) ≤ alg2P S A H eps * (Real.log (alg2R S A H M eps δ)) ^ 2 := by
      have hsq : (1 : ℝ) ≤ (Real.log (alg2R S A H M eps δ)) ^ 2 := by nlinarith only [hlogR_gt23]
      nlinarith only [hP_ge, hsq]
    dsimp only [alg2K0]; linarith only [hlt, h1]
  have hcast : ((alg2K S A H M eps δ + (alg2K S A H M eps δ + alg2K S A H M eps δ) : ℕ) : ℝ) =
      3 * (alg2L0 H eps : ℝ) * (alg2K0 S A H M eps δ : ℝ) := by
    unfold alg2K; push_cast; ring
  rw [hcast]
  have hstep1 : 3 * (alg2L0 H eps : ℝ) * (alg2K0 S A H M eps δ : ℝ) ≤
      51 * 4000000 * ((S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 / eps ^ 2) *
      (alg2L0 H eps : ℝ) ^ 2 * (Real.log (alg2R S A H M eps δ)) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hK0_le17
      (show (0 : ℝ) ≤ 3 * (alg2L0 H eps : ℝ) from mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    have h2 : 3 * (alg2L0 H eps : ℝ) * (17 * alg2P S A H eps * (Real.log (alg2R S A H M eps δ)) ^ 2) =
        51 * 4000000 * ((S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 / eps ^ 2) *
          (alg2L0 H eps : ℝ) ^ 2 * (Real.log (alg2R S A H M eps δ)) ^ 2 := by
      unfold alg2P; ring
    linarith only [h1, h2]
  have hL0_sq : (alg2L0 H eps : ℝ) ^ 2 ≤ 9 * (Real.log (Real.exp 1 * (H : ℝ))) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hL0_le_3log 2
    linarith only [h1, show (3 * Real.log (Real.exp 1 * (H : ℝ))) ^ 2 = 9 * (Real.log (Real.exp 1 * (H : ℝ))) ^ 2 by ring]
  have hlogR_sq : (Real.log (alg2R S A H M eps δ)) ^ 2 ≤ 784 * (Real.log Xlog) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by linarith only [hlogR_gt23]) hlogR_le 2
    linarith only [h1, show (28 * Real.log Xlog) ^ 2 = 784 * (Real.log Xlog) ^ 2 by ring]
  have hprod_sq : (alg2L0 H eps : ℝ) ^ 2 * (Real.log (alg2R S A H M eps δ)) ^ 2 ≤
      (9 * 784) * ((Real.log (Real.exp 1 * (H : ℝ))) ^ 2 * (Real.log Xlog) ^ 2) := by
    have h1 := mul_le_mul hL0_sq hlogR_sq (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
    linarith only [h1, show 9 * (Real.log (Real.exp 1 * (H : ℝ))) ^ 2 * (784 * (Real.log Xlog) ^ 2) =
      (9 * 784) * ((Real.log (Real.exp 1 * (H : ℝ))) ^ 2 * (Real.log Xlog) ^ 2) by ring]
  have hstep2 : 51 * 4000000 * ((S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 / eps ^ 2) *
      ((alg2L0 H eps : ℝ) ^ 2 * (Real.log (alg2R S A H M eps δ)) ^ 2) ≤
      1.5e12 * ((S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 / eps ^ 2) *
      (Real.log (Real.exp 1 * (H : ℝ))) ^ 2 * (Real.log Xlog) ^ 2 := by
    have hfac1 : 0 ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 / eps ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hprod_sq
      (show (0 : ℝ) ≤ 51 * 4000000 * ((S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 / eps ^ 2) from mul_nonneg (by norm_num) hfac1)
    have hconst : (51 : ℝ) * 4000000 * (9 * 784) ≤ 1.5e12 := by norm_num
    have hfac_nn : 0 ≤ ((S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 / eps ^ 2) *
        (Real.log (Real.exp 1 * (H : ℝ))) ^ 2 * (Real.log Xlog) ^ 2 :=
      mul_nonneg (mul_nonneg hfac1 (sq_nonneg _)) (sq_nonneg _)
    have h3 : (51 * 4000000 * (9 * 784)) * (((S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 / eps ^ 2) *
        (Real.log (Real.exp 1 * (H : ℝ))) ^ 2 * (Real.log Xlog) ^ 2) ≤
        1.5e12 * (((S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 / eps ^ 2) *
        (Real.log (Real.exp 1 * (H : ℝ))) ^ 2 * (Real.log Xlog) ^ 2) :=
      mul_le_mul_of_nonneg_right hconst hfac_nn
    linarith only [hmul, h3]
  linarith only [hstep1, hstep2]

-- Main Theorem 1.1: Burn-in-Free Minimax-Optimal Reward-Agnostic Exploration
theorem theorem_1_1_burn_in_free_reward_agnostic
    {S A H M : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 1 ≤ H) (hM : 1 ≤ M)
    {eps δ : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ learner : RewardAgnosticLearner S A H M,
      (learner.budget : ℝ) ≤
        1.5e12 * ((S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 / eps ^ 2) *
          (Real.log (Real.exp 1 * (H : ℝ))) ^ 2 *
          (Real.log ((S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) / (eps * δ))) ^ 2 ∧
      ((H = 1 ∨ A = 1) → learner.budget = 0) ∧
      ∀ (Md : MDP S A H) (Rlist : Fin M → Reward S A H),
        (rolloutDist Md learner.explore).prob
          (fun D => ∀ r : Fin M,
            optValue Md (Rlist r) - policyValue Md (Rlist r) (learner.plan D Rlist r).toHist ≤ eps) ≥
          1 - δ := by
  let hK0_fn : 2 ≤ H → 2 ≤ A → 0 < alg2K0 S A H M eps δ := fun hH2 hA2 =>
    (alg2_params_step1 hS hA2 hH2 hM heps0 heps1 hδ0 hδ1).hK0_pos
  let hlam2_fn : 2 ≤ H → 2 ≤ A → 0 < alg2Lam2 S A H M eps δ := fun hH2 hA2 =>
    (alg2_params_step1 hS hA2 hH2 hM heps0 heps1 hδ0 hδ1).hlam2_pos
  refine ⟨alg2Learner hS hA hH eps δ hK0_fn hlam2_fn, ?_, ?_, ?_⟩
  · by_cases hHA : 2 ≤ H ∧ 2 ≤ A
    · dsimp only [alg2Learner]; rw [dif_pos hHA]
      exact alg2_budget_bound hS hHA.2 hHA.1 hM heps0 heps1 hδ0 hδ1
    · dsimp only [alg2Learner]; rw [dif_neg hHA]
      simp only [Nat.cast_zero]
      positivity
  · intro hedge
    have hnot : ¬ (2 ≤ H ∧ 2 ≤ A) := by omega
    dsimp only [alg2Learner]; rw [dif_neg hnot]
  · intro Md Rlist
    by_cases hHA : 2 ≤ H ∧ 2 ≤ A
    · dsimp only [alg2Learner]; rw [dif_pos hHA]
      have hp := alg2_params_step1 hS hHA.2 hHA.1 hM heps0 heps1 hδ0 hδ1
      have hL0 : 0 < alg2L0 H eps := lt_of_lt_of_le (by norm_num) hp.hL0_ge2
      have hprob := alg2_joint_good_prob Md hHA.2 hHA.1 hM Rlist heps0 heps1 hδ0 hδ1 hp
      exact le_trans hprob (Dist.prob_mono _ fun D hgood =>
        alg2_deterministic_subopt Md hHA.1 Rlist heps0 heps1 hp D hgood)
    · dsimp only [alg2Learner]; rw [dif_neg hHA]
      have hedge : H = 1 ∨ A = 1 := by omega
      let πgreedy : Fin M → DetPolicy S A H := fun r h s => argmaxFin hA ((Rlist r).val h s)
      have hall : ∀ r : Fin M, optValue Md (Rlist r) - policyValue Md (Rlist r) (πgreedy r).toHist ≤ eps := by
        intro r
        have h0 := edge_case_greedy_policy_opt Md (Rlist r) hedge
        linarith
      have hprob1 : (rolloutDist Md ⟨fun k _ => Fin.elim0 k⟩).prob
          (fun _ => ∀ r : Fin M, optValue Md (Rlist r) - policyValue Md (Rlist r) (πgreedy r).toHist ≤ eps) = 1 := by
        rw [Dist.prob_eq_exp_indicator]
        calc (rolloutDist Md ⟨fun k _ => Fin.elim0 k⟩).exp _
            = (rolloutDist Md ⟨fun k _ => Fin.elim0 k⟩).exp (fun _ => 1) := by
              congr 1; funext _; exact if_pos hall
          _ = 1 := Dist.exp_const _ 1
      change (rolloutDist Md ⟨fun k _ => Fin.elim0 k⟩).prob
          (fun _ => ∀ r : Fin M, optValue Md (Rlist r) - policyValue Md (Rlist r) (πgreedy r).toHist ≤ eps) ≥ 1 - δ
      rw [hprob1]; linarith

end

end FrontierRL.RewardAgnostic160

namespace FrontierRL.RewardAgnostic160.Certificate

-- Section 28: Formal Certificate Targets for FRL-160

-- Target 1: Section 2 Preliminaries (Lemmas 2.1, 2.2, 2.3, 2.4, 2.5)
def section2Preliminaries : Prop :=
  -- Lemma 2.1: step-size weights sum to 1, bounded L2 norm, and bounded column sum
  (∀ {H t : ℕ}, 1 ≤ H → 1 ≤ t →
    (∑ i ∈ Finset.Icc 1 t, qWeight H t i = 1) ∧
    (∑ i ∈ Finset.Icc 1 t, (qWeight H t i) ^ 2 ≤ 2 * (H : ℝ) / (t : ℝ)) ∧
    (∀ i, 1 ≤ i → i ≤ t → 0 < qWeight H t i ∧ qWeight H t i ≤ qAlpha H t) ∧
    (∀ i N, 1 ≤ i → i ≤ N → ∑ s ∈ Finset.Icc i N, qWeight H s i ≤ 1 + 1 / (H : ℝ))) ∧
  -- Lemma 2.2: Peeled Freedman / Bernstein inequality with non-trivial G_0
  (∀ {α : Type} [Fintype α] (P : Dist α) {n : ℕ}
    (F : Dist.FiniteFiltration.{0, 0} α n) (Z : Fin n → α → ℝ),
    (∀ j : Fin n, Dist.MeasurableOn (F.obs j.succ) (Z j)) →
    (∀ (j : Fin n) (x : α), 0 < P.pmf x → Dist.condExp P (F.obs j.castSucc) (Z j) x = 0) →
    ∀ {b Umax vmin η : ℝ}, 0 < b →
    (∀ (j : Fin n) (x : α), 0 < P.pmf x → |Z j x| ≤ b) →
    0 < Umax → 0 < vmin → 1 ≤ η →
    (∀ x, 0 < P.pmf x →
      (∑ j : Fin n, Dist.condExp P (F.obs j.castSucc) (fun y => (Z j y) ^ 2) x) ≤ Umax) →
    P.prob (fun x =>
      Real.sqrt (4 * max (∑ j : Fin n, Dist.condExp P (F.obs j.castSucc) (fun y => (Z j y) ^ 2) x) vmin * η) +
        b * η / 3 ≤ |∑ j : Fin n, Z j x|) ≤
      2 * (peelCount Umax vmin : ℝ) * Real.exp (-η)) ∧
  -- Lemma 2.3: Multiplicative martingale concentration (upper & lower)
  (∀ {α : Type} [Fintype α] (P : Dist α) {n : ℕ}
    (F : Dist.FiniteFiltration.{0, 0} α n) (Y : Fin n → α → ℝ),
    (∀ j : Fin n, Dist.MeasurableOn (F.obs j.succ) (Y j)) →
    (∀ (j : Fin n) (x : α), 0 < P.pmf x → 0 ≤ Y j x) →
    (∀ (j : Fin n) (x : α), 0 < P.pmf x → Y j x ≤ 1) →
    ∀ {η : ℝ}, 0 < η →
    P.prob (fun x => 2 * (∑ j : Fin n, Dist.condExp P (F.obs j.castSucc) (Y j) x) + 2 * η ≤ ∑ j : Fin n, Y j x) ≤
      Real.exp (-η) ∧
    P.prob (fun x => 2 * (∑ j : Fin n, Y j x) + 2 * η ≤ ∑ j : Fin n, Dist.condExp P (F.obs j.castSucc) (Y j) x) ≤
      Real.exp (-η)) ∧
  -- Lemma 2.4: Monotone Bernstein pessimistic operator and empirical Bernstein concentration
  (∀ {S : ℕ} {H a : ℝ}, 1 ≤ H → 0 < a → ∀ (p : Dist (Fin S)) {V W : Fin S → ℝ},
    (∀ s, 0 ≤ V s ∧ V s ≤ H) → (∀ s, 0 ≤ W s ∧ W s ≤ H) → (∀ s, V s ≤ W s) →
    bernsteinOp H a p V ≤ bernsteinOp H a p W) ∧
  (∀ {S m : ℕ} (hm : 1 ≤ m) {H : ℝ}, 1 ≤ H → ∀ (q : Dist (Fin S)) (V : Fin S → ℝ),
    (∀ s, 0 ≤ V s ∧ V s ≤ H) → ∀ {η : ℝ}, 1 ≤ η →
    (Dist.iid q m).prob (fun y =>
      |(empDist hm y).exp V - q.exp V| ≤ empBernsteinBonus H (empDist hm y) m η V ∧
      empBernsteinBonus H (empDist hm y) m η V ≤
        Real.sqrt (12 * η / (m : ℝ) * q.var V) + 25 * H * η / (m : ℝ)) ≥
      1 - 4 * Real.exp (-η)) ∧
  -- Lemma 2.5: Stopping-time and global Law of Total Variance for pessimistic value functions
  (∀ {S A H : ℕ} (M : MDP S A H), 2 ≤ H → ∀ (π : DetPolicy S A H) (r : Reward S A H) (W : Fin H → Fin S → ℝ),
    (∀ h s, 0 ≤ W h s ∧ W h s ≤ (H : ℝ)) →
    (∀ s, W ⟨H - 1, Nat.sub_lt M.hH Nat.one_pos⟩ s ≤ 1) →
    (∀ (h : Fin (H - 1)) (s : Fin S),
      W ⟨h.1, by omega⟩ s ≤ r.val ⟨h.1, by omega⟩ s (π ⟨h.1, by omega⟩ s) +
        (M.trans h s (π ⟨h.1, by omega⟩ s)).exp (W ⟨h.1 + 1, by omega⟩)) →
    (∀ (B : Fin (H - 1) → Fin S → Fin A → Prop) [∀ h s a, Decidable (B h s a)],
      ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
          (if B h s a then
            occupancy M π.toHist ⟨h.1, by omega⟩ s a * (M.trans h s a).var (W ⟨h.1 + 1, by omega⟩)
          else 0) ≤
        2 * (H : ℝ) ^ 2 * (trajDist M π.toHist).prob (fun τ => hitTime B τ < H - 1)) ∧
    (∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        occupancy M π.toHist ⟨h.1, by omega⟩ s a * (M.trans h s a).var (W ⟨h.1 + 1, by omega⟩) ≤
      2 * (H : ℝ) ^ 2))

theorem checkedSection2Preliminaries : section2Preliminaries := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro H t hH ht
    exact ⟨lemma_2_1_sum_eq_one hH ht, lemma_2_1_sum_sq_le hH ht,
      fun i hi hit => ⟨lemma_2_1_pos hH hi hit, lemma_2_1_mono hH hi hit⟩,
      fun i N hi hiN => lemma_2_1_col_sum hH hi hiN⟩
  · intro α _ P n F Z hmeas hmean b Umax vmin η hb hbound hUmax hvmin hη hU
    exact lemma_2_2_peeled_freedman P F Z hmeas hmean hb hbound hUmax hvmin hη hU
  · intro α _ P n F Y hmeas hY0 hY1 η hη
    exact ⟨lemma_2_3_upper P F Y hmeas hY0 hY1 hη, lemma_2_3_lower P F Y hmeas hY0 hY1 hη⟩
  · intro S H a hH ha p V W hV hW hVW
    exact lemma_2_4_monotone hH ha p hV hW hVW
  · intro S m hm H hH q V hV η hη
    exact lemma_2_4_empirical_bernstein hm hH q V hV hη
  · intro S A H M hH2 π r W hW_rng hW_last hW_pess
    exact ⟨fun B _ => lemma_2_5_stopping_time_variance M hH2 π r W hW_rng hW_last hW_pess B,
      lemma_2_5_global_variance M hH2 π r W hW_rng hW_last hW_pess⟩

-- Target 2: Phase 1 Concentration, Optimism, Bellman Dominance, and Drift Variance (Lemmas 3.1, 3.2, 3.3)
def mbqOptimismAndDrift : Prop :=
  -- Lemma 3.1: Phase 1 concentration event holds with probability >= 1 - δ₁
  (∀ {S A H K₀ : ℕ} (M : MDP S A H), 2 ≤ H → 1 ≤ K₀ → ∀ (rule : CountRewardRule S A H) {δ₁ : ℝ},
    0 < δ₁ → δ₁ < 1 →
    let iota1 : ℝ := Real.log (10 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (K₀ : ℝ) *
      log2 (16 * (K₀ : ℝ) * (H : ℝ)) / δ₁)
    (rolloutDist M (mbqExplorer M.hA rule iota1 K₀)).prob (mbqGoodEvent M rule iota1) ≥ 1 - δ₁) ∧
  -- Lemma 3.2(1): Empirical variance coupling with exact constants 39 and 75
  (∀ {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H) {iota1 : ℝ}, 1 ≤ iota1 →
    ∀ {D : Fin K₀ → Traj S A H}, mbqGoodEvent M rule iota1 D →
    ∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A) (t0 : Fin K₀),
    t0.1 + 1 ≤ (mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)).count h s a →
    let stEnd := mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)
    let t := t0.1 + 1
    let ybar := ∑ i ∈ Finset.Icc 1 t, qWeight H t i * stEnd.histY h s a i
    let What := ∑ i ∈ Finset.Icc 1 t, qWeight H t i * (stEnd.histY h s a i) ^ 2 - ybar ^ 2
    |mbqMt M rule iota1 D h s a t| ≤ mbqBeta H iota1 t What ∧
    mbqBeta H iota1 t What ≤
      4 * Real.sqrt ((H : ℝ) * iota1 / (t : ℝ) *
        (3 / 2 * mbqWt M rule iota1 D h s a t + mbqDt M rule iota1 D h s a t)) +
        75 * (H : ℝ) * iota1 / (t : ℝ)) ∧
  -- Lemma 3.2(2) & (3): Optimism V_h^{(k)} >= W_h^{(k)*} and pointwise Bellman dominance
  (∀ {S A H K₀ : ℕ} (M : MDP S A H) (rule : CountRewardRule S A H) {iota1 : ℝ}, 1 ≤ iota1 →
    ∀ {D : Fin K₀ → Traj S A H}, mbqGoodEvent M rule iota1 D →
    (∀ (k : ℕ) (hk : k ≤ K₀) (h : Fin H) (s : Fin S),
      let st := mbqStateAt M.hA rule iota1 D k hk
      clippedOptV M (fun h' s' a' => rule.val h' s' a' (st.count h' s' a')) h s ≤ st.V h s) ∧
    (∀ (k : Fin K₀) (h : Fin (H - 1)),
      let st := mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)
      (M.trans h (D k ⟨h.1, by omega⟩).1 (D k ⟨h.1, by omega⟩).2).exp (st.V ⟨h.1 + 1, by omega⟩) ≤
        st.V ⟨h.1, by omega⟩ (D k ⟨h.1, by omega⟩).1)) ∧
  -- Lemma 3.3: Drift variance and conditional variance bounds
  (∀ {S A H K₀ : ℕ} (M : MDP S A H) (hH2 : 2 ≤ H) (rule : CountRewardRule S A H) {iota1 : ℝ},
    1 ≤ iota1 → ∀ {D : Fin K₀ → Traj S A H}, mbqGoodEvent M rule iota1 D →
    let stEnd := mbqStateAt M.hA rule iota1 D K₀ (le_refl K₀)
    (∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
      ∑ t ∈ Finset.Icc 1 (stEnd.count h s a - 1), mbqDt M rule iota1 D h s a t ≤
      mbqX M.hA hH2 rule iota1 D) ∧
    (∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
      ∑ t ∈ Finset.Icc 1 (stEnd.count h s a - 1), mbqWt M rule iota1 D h s a t ≤
      2 * mbqVSum M rule iota1 D))

theorem checkedMBQOptimismAndDrift : mbqOptimismAndDrift := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S A H K₀ M hH2 hK0 rule δ₁ hδ₁0 hδ₁1
    exact lemma_3_1_phase1_concentration M hH2 hK0 rule hδ₁0 hδ₁1
  · intro S A H K₀ M rule iota1 hiota D hgood h s a t0 htc
    exact lemma_3_2_part1 M rule hiota hgood h s a t0 htc
  · intro S A H K₀ M rule iota1 hiota D hgood
    exact ⟨lemma_3_2_optimism M rule hiota hgood, lemma_3_2_bellman_dominance M rule hiota hgood⟩
  · intro S A H K₀ M hH2 rule iota1 hiota D hgood
    exact lemma_3_3_drift_and_variance M hH2 rule hiota hgood

-- Target 3: Unified Phase 1 Bound (Theorem 3.4: 5924/180) and Corollaries 3.5 (479) & 3.6 (1140)
def phase1UnifiedAndCorollaries : Prop :=
  -- Theorem 3.4: Unified Monotone Bernstein Q-Learning bound (5924 / 180)
  (∀ {S A H K₀ : ℕ} (M : MDP S A H), 2 ≤ H → 1 ≤ K₀ → ∀ (rule : CountRewardRule S A H) {iota1 : ℝ},
    1 ≤ iota1 → ∀ {D : Fin K₀ → Traj S A H},
    0 < (rolloutDist M (mbqExplorer M.hA rule iota1 K₀)).pmf D →
    mbqGoodEvent M rule iota1 D →
    let L : ℝ := (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 2 * iota1 * (1 + Real.log (1 + (K₀ : ℝ)))
    ∑ k : Fin K₀, M.init.exp (clippedOptV M
        (fun h s a => rule.val h s a ((mbqStateAt M.hA rule iota1 D k.1 (le_of_lt k.2)).count h s a))
        ⟨0, M.hH⟩) ≤
      5924 * L + 180 * mbqRtot M.hA rule iota1 D) ∧
  -- Corollary 3.5: Inverse-count coverage (exact constant 479)
  (∀ {S A H K₀ : ℕ} (M : MDP S A H), 2 ≤ H → 1 ≤ K₀ →
    ∀ {iota1 iota : ℝ}, 1 ≤ iota1 → iota1 ≤ iota →
    ∀ {D : Fin K₀ → Traj S A H} (hlam_pos : 0 < 100 * (H : ℝ) ^ 2 * iota),
    0 < (rolloutDist M (mbqExplorer M.hA (smoothRule S A H (100 * (H : ℝ) ^ 2 * iota) hlam_pos M.hH) iota1 K₀)).pmf D →
    mbqGoodEvent M (smoothRule S A H (100 * (H : ℝ) ^ 2 * iota) hlam_pos M.hH) iota1 D →
    ∀ (π : HistPolicy S A H),
    let rule := smoothRule S A H (100 * (H : ℝ) ^ 2 * iota) hlam_pos M.hH
    let lam2 := 100 * (H : ℝ) ^ 2 * iota
    ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        occupancy M π ⟨h.1, by omega⟩ s a / ((K₀ : ℝ) * mbqMixOcc M rule iota1 D h s a + lam2) ≤
      479 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ)) ∧
  -- Corollary 3.6: Dyadic 0-1 hitting probability bound (exact constant 1140)
  (∀ {S A H K₀ : ℕ} (M : MDP S A H), 2 ≤ H → 1 ≤ K₀ →
    ∀ {iota1 iota Lam : ℝ}, 1 ≤ iota1 → iota1 ≤ iota → 100 * (H : ℝ) * iota ≤ Lam →
    ∀ {D : Fin K₀ → Traj S A H},
    0 < (rolloutDist M (mbqExplorer M.hA (indicatorRule S A H (6 * Lam)) iota1 K₀)).pmf D →
    mbqGoodEvent M (indicatorRule S A H (6 * Lam)) iota1 D →
    ∀ (π : HistPolicy S A H),
    let rule := indicatorRule S A H (6 * Lam)
    (trajDist M π).prob (fun τ =>
        ∃ h : Fin (H - 1), (K₀ : ℝ) * mbqMixOcc M rule iota1 D h (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2 < 2 * Lam) ≤
      1140 * Lam * (S : ℝ) * (A : ℝ) * (H : ℝ) * (1 + Real.log (1 + (K₀ : ℝ))) / (K₀ : ℝ))

theorem checkedPhase1UnifiedAndCorollaries : phase1UnifiedAndCorollaries := by
  refine ⟨?_, ?_, ?_⟩
  · intro S A H K₀ M hH2 hK0 rule iota1 hiota D hsupp hgood
    exact theorem_3_4_phase1_unified M hH2 hK0 rule hiota hsupp hgood
  · intro S A H K₀ M hH2 hK0 iota1 iota hiota1 hiota D hlam_pos hsupp hgood π
    exact corollary_3_5_inverse_count_coverage M hH2 hK0 hiota1 hiota hlam_pos hsupp hgood π
  · intro S A H K₀ M hH2 hK0 iota1 iota Lam hiota1 hiota hLam D hsupp hgood π
    exact corollary_3_6_hitting_probability M hH2 hK0 hiota1 hiota hLam hsupp hgood π

-- Target 4: Stack-of-Tapes Exact Finite PMF Factorization and Lemma 4.1 Two-Fold Subsampling
def stackOfTapesAndPhase2 : Prop :=
  -- Exact finite discrete pushforward equality for Stack-of-Tapes coupling
  (∀ {S A H K : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : MDP S A H) (πs : ι → DetPolicy S A H),
    (tapeFullDist (ι := ι) M K).map (simTapesTraj M.hH πs) =
      Dist.iid ((EpisodeKernel.ofMixture πs).trajDist M) K) ∧
  -- Lemma 4.1: Two-fold subsampling good event holds with conditional probability >= 1 - δ / 2
  (∀ {S A H K M : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Md : MDP S A H), 1 ≤ K → 1 ≤ M → ∀ (Rlist : Fin M → Reward S A H)
    (πs : ι → DetPolicy S A H) {δ : ℝ}, 0 < δ → δ < 1 →
    let iota2 := alg2Iota2 S A H M δ
    let q := (EpisodeKernel.ofMixture πs).trajDist Md
    (Dist.prod (Dist.iid q K) (Dist.iid q K)).prob
      (fun p => phase2GoodEvent Md Rlist πs iota2 p.1 p.2) ≥ 1 - δ / 2)

theorem checkedStackOfTapesAndPhase2 : stackOfTapesAndPhase2 := by
  refine ⟨?_, ?_⟩
  · intro S A H K ι _ _ _ M πs
    exact simTapes_pushforward_eq_iid M πs
  · intro S A H K M ι _ _ _ Md hK hM Rlist πs δ hδ0 hδ1
    exact lemma_4_1_phase2_subsampling Md hK hM Rlist πs hδ0 hδ1

-- Target 5: Phase 3 Monotone Bernstein VI-LCB Pessimism & Stopping-Time Telescoping (Lemma 4.2)
def monotoneVILCBPessimism : Prop :=
  -- Lemma 4.2(1)-(2): Sandwich V_under <= V_hat <= V^{π_hat} <= V^* and Bellman pessimism
  (∀ {S A H : ℕ} (M : MDP S A H)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S))
    {iota2 : ℝ}, 0 < iota2 → ∀ (r : Reward S A H),
    (∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A), 1 ≤ m h s a →
      let Vhat := viLcbV M.hA M.hH m Ptilde iota2 r ⟨h.1 + 1, by omega⟩
      let Vund := pessEvalV M.hH m Ptilde iota2 r (bellmanOptPolicy M r) ⟨h.1 + 1, by omega⟩
      |(Ptilde h s a).exp Vhat - (M.trans h s a).exp Vhat| ≤
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vhat ∧
      |(Ptilde h s a).exp Vund - (M.trans h s a).exp Vund| ≤
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vund) →
    let πstar := bellmanOptPolicy M r
    let πhat := viLcbPolicy M.hA M.hH m Ptilde iota2 r
    (∀ (h : Fin H) (s : Fin S),
      0 ≤ pessEvalV M.hH m Ptilde iota2 r πstar h s ∧
      pessEvalV M.hH m Ptilde iota2 r πstar h s ≤ viLcbV M.hA M.hH m Ptilde iota2 r h s ∧
      viLcbV M.hA M.hH m Ptilde iota2 r h s ≤ detPolicyV M r πhat h s ∧
      detPolicyV M r πhat h s ≤ bellmanV M r h s) ∧
    (∀ (h : Fin (H - 1)) (s : Fin S),
      pessEvalV M.hH m Ptilde iota2 r πstar ⟨h.1, by omega⟩ s ≤
        r.val ⟨h.1, by omega⟩ s (πstar ⟨h.1, by omega⟩ s) +
          (M.trans h s (πstar ⟨h.1, by omega⟩ s)).exp (pessEvalV M.hH m Ptilde iota2 r πstar ⟨h.1 + 1, by omega⟩)) ∧
    (∀ s : Fin S, pessEvalV M.hH m Ptilde iota2 r πstar ⟨H - 1, Nat.sub_lt M.hH Nat.one_pos⟩ s ≤ 1)) ∧
  -- Lemma 4.2(3): Stopping-time suboptimality decomposition
  (∀ {S A H : ℕ} (M : MDP S A H)
    (m : Fin (H - 1) → Fin S → Fin A → ℕ)
    (Ptilde : Fin (H - 1) → Fin S → Fin A → Dist (Fin S))
    {iota2 : ℝ}, 0 < iota2 → ∀ (r : Reward S A H),
    (∀ (h : Fin (H - 1)) (s : Fin S) (a : Fin A), 1 ≤ m h s a →
      let Vhat := viLcbV M.hA M.hH m Ptilde iota2 r ⟨h.1 + 1, by omega⟩
      let Vund := pessEvalV M.hH m Ptilde iota2 r (bellmanOptPolicy M r) ⟨h.1 + 1, by omega⟩
      |(Ptilde h s a).exp Vhat - (M.trans h s a).exp Vhat| ≤
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vhat ∧
      |(Ptilde h s a).exp Vund - (M.trans h s a).exp Vund| ≤
          empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2 Vund) →
    ∀ (U : Fin (H - 1) → Fin S → Fin A → Prop) [∀ h s a, Decidable (U h s a)],
    (∀ h s a, ¬ U h s a → 1 ≤ m h s a) →
    let πstar := bellmanOptPolicy M r
    let πhat := viLcbPolicy M.hA M.hH m Ptilde iota2 r
    optValue M r - policyValue M r πhat.toHist ≤
      (H : ℝ) * (trajDist M πstar.toHist).prob (fun τ => hitTime U τ < H - 1) +
      ∑ h : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        if ¬ U h s a then
          2 * occupancy M πstar.toHist ⟨h.1, by omega⟩ s a *
            empBernsteinBonus (H : ℝ) (Ptilde h s a) (m h s a) iota2
              (pessEvalV M.hH m Ptilde iota2 r πstar ⟨h.1 + 1, by omega⟩)
        else 0)

theorem checkedMonotoneVILCBPessimism : monotoneVILCBPessimism := by
  refine ⟨?_, ?_⟩
  · intro S A H M m Ptilde iota2 hiota2 r hbern
    exact lemma_4_2_sandwich_and_pessimism M m Ptilde hiota2 r hbern
  · intro S A H M m Ptilde iota2 hiota2 r hbern U _ hU_cov
    exact lemma_4_2_stopping_time_subopt M m Ptilde hiota2 r hbern U hU_cov

-- Target 6: Closed-Form Parameter Verification (Eqs 5.1-5.2), Uniform 1.5e12 Budget Bound, and Edge Cases
def closedFormBudgetAndCases : Prop :=
  -- Step 1: Non-circular closed-form K_0 satisfies Equations (5.1) and (5.2)
  (∀ {S A H M : ℕ}, 1 ≤ S → 2 ≤ A → 2 ≤ H → 1 ≤ M →
    ∀ {eps δ : ℝ}, 0 < eps → eps < 1 → 0 < δ → δ < 1 →
    Alg2ParamsOK S A H M eps δ) ∧
  -- Step 6: Uniform total episode count bound 3K <= 1.5e12 * (SAH^3/eps^2) * ln^2(eH) * ln^2(SAHM/(eps*δ))
  (∀ {S A H M : ℕ}, 1 ≤ S → 2 ≤ A → 2 ≤ H → 1 ≤ M →
    ∀ {eps δ : ℝ}, 0 < eps → eps < 1 → 0 < δ → δ < 1 →
    ((alg2K S A H M eps δ + (alg2K S A H M eps δ + alg2K S A H M eps δ) : ℕ) : ℝ) ≤
      1.5e12 * ((S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 / eps ^ 2) *
        (Real.log (Real.exp 1 * (H : ℝ))) ^ 2 *
        (Real.log ((S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) / (eps * δ))) ^ 2) ∧
  -- Edge cases H = 1 or A = 1 achieve exact zero error with zero exploration episodes
  (∀ {S A H : ℕ} (M : MDP S A H) (r : Reward S A H), (H = 1 ∨ A = 1) →
    let πhat : DetPolicy S A H := fun h s => argmaxFin M.hA (r.val h s)
    optValue M r - policyValue M r πhat.toHist = 0)

theorem checkedClosedFormBudgetAndCases : closedFormBudgetAndCases := by
  refine ⟨?_, ?_, ?_⟩
  · intro S A H M hS hA hH hM eps δ heps0 heps1 hδ0 hδ1
    exact alg2_params_step1 hS hA hH hM heps0 heps1 hδ0 hδ1
  · intro S A H M hS hA hH hM eps δ heps0 heps1 hδ0 hδ1
    exact alg2_budget_bound hS hA hH hM heps0 heps1 hδ0 hδ1
  · intro S A H M r hedge
    exact edge_case_greedy_policy_opt M r hedge

-- Target 7: Main Theorem 1.1 (Burn-in-Free Minimax-Optimal Reward-Agnostic Exploration)
def mainTheorem : Prop :=
  ∀ {S A H M : ℕ}, 1 ≤ S → 1 ≤ A → 1 ≤ H → 1 ≤ M →
    ∀ {eps δ : ℝ}, 0 < eps → eps < 1 → 0 < δ → δ < 1 →
    ∃ learner : RewardAgnosticLearner S A H M,
      (learner.budget : ℝ) ≤
        1.5e12 * ((S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 / eps ^ 2) *
          (Real.log (Real.exp 1 * (H : ℝ))) ^ 2 *
          (Real.log ((S : ℝ) * (A : ℝ) * (H : ℝ) * (M : ℝ) / (eps * δ))) ^ 2 ∧
      ((H = 1 ∨ A = 1) → learner.budget = 0) ∧
      ∀ (Md : MDP S A H) (Rlist : Fin M → Reward S A H),
        (rolloutDist Md learner.explore).prob
          (fun D => ∀ r : Fin M,
            optValue Md (Rlist r) - policyValue Md (Rlist r) (learner.plan D Rlist r).toHist ≤ eps) ≥
          1 - δ

theorem checkedMainTheorem : mainTheorem := by
  intro S A H M hS hA hH hM eps δ heps0 heps1 hδ0 hδ1
  exact theorem_1_1_burn_in_free_reward_agnostic hS hA hH hM heps0 heps1 hδ0 hδ1

end FrontierRL.RewardAgnostic160.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.RewardAgnostic160.Certificate.section2Preliminaries := FrontierRL.RewardAgnostic160.Certificate.checkedSection2Preliminaries
#print axioms FrontierRL.RewardAgnostic160.Certificate.checkedSection2Preliminaries
example : FrontierRL.RewardAgnostic160.Certificate.mbqOptimismAndDrift := FrontierRL.RewardAgnostic160.Certificate.checkedMBQOptimismAndDrift
#print axioms FrontierRL.RewardAgnostic160.Certificate.checkedMBQOptimismAndDrift
example : FrontierRL.RewardAgnostic160.Certificate.phase1UnifiedAndCorollaries := FrontierRL.RewardAgnostic160.Certificate.checkedPhase1UnifiedAndCorollaries
#print axioms FrontierRL.RewardAgnostic160.Certificate.checkedPhase1UnifiedAndCorollaries
example : FrontierRL.RewardAgnostic160.Certificate.stackOfTapesAndPhase2 := FrontierRL.RewardAgnostic160.Certificate.checkedStackOfTapesAndPhase2
#print axioms FrontierRL.RewardAgnostic160.Certificate.checkedStackOfTapesAndPhase2
example : FrontierRL.RewardAgnostic160.Certificate.monotoneVILCBPessimism := FrontierRL.RewardAgnostic160.Certificate.checkedMonotoneVILCBPessimism
#print axioms FrontierRL.RewardAgnostic160.Certificate.checkedMonotoneVILCBPessimism
example : FrontierRL.RewardAgnostic160.Certificate.closedFormBudgetAndCases := FrontierRL.RewardAgnostic160.Certificate.checkedClosedFormBudgetAndCases
#print axioms FrontierRL.RewardAgnostic160.Certificate.checkedClosedFormBudgetAndCases
example : FrontierRL.RewardAgnostic160.Certificate.mainTheorem := FrontierRL.RewardAgnostic160.Certificate.checkedMainTheorem
#print axioms FrontierRL.RewardAgnostic160.Certificate.checkedMainTheorem

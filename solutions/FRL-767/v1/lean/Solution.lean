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
import Mathlib.Tactic.Abel
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Finite experiments for factored learning. Verification games, variation
of product kernels, online likelihood, delayed prediction and minimax risk. -/

open Finset
open scoped Classical

namespace FactoredExperiment
noncomputable section

def checkGame {S : Type} [Fintype S] [Nonempty S] (f : S → S) :
    ℕ → S → S → ℝ
  | 0, u, v => if f u = v then 1 else 0
  | n+1, u, v => univ.sup' univ_nonempty fun w =>
      (checkGame f n u w + checkGame f n w v) / 2

def half_step_stmt : Prop :=
  ∀ {S : Type} (f : S → S) (n : ℕ) (u : S),
    f^[2 ^ (n+1)] u = f^[2 ^ n] (f^[2 ^ n] u)

theorem half_step : half_step_stmt := by
  intro S f n u
  rw [pow_succ, mul_two, Function.iterate_add_apply]

def game_bound_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [Nonempty S] (f : S → S) (n : ℕ) (u v : S),
    checkGame f n u v ≤ 1

theorem game_bound : game_bound_stmt := by
  intro S _ _ f n
  induction n with
  | zero =>
    intro u v
    simp only [checkGame]
    split <;> norm_num
  | succ n ih =>
    intro u v
    rw [checkGame]
    apply Finset.sup'_le
    intro w _
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by linarith [ih u w, ih w v])

def game_true_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [Nonempty S] (f : S → S) (n : ℕ) (u v : S),
    f^[2 ^ n] u = v → checkGame f n u v = 1

theorem game_true : game_true_stmt := by
  intro S _ _ f n
  induction n with
  | zero =>
    intro u v h
    simp only [pow_zero, Function.iterate_one] at h
    simp [checkGame, h]
  | succ n ih =>
    intro u v h
    apply le_antisymm (game_bound _ _ _ _)
    rw [half_step] at h
    rw [checkGame]
    let w := f^[2 ^ n] u
    refine le_trans ?_ (Finset.le_sup' _ (mem_univ w))
    rw [ih u w rfl, ih w v h]
    norm_num

def game_false_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [Nonempty S] (f : S → S) (n : ℕ) (u v : S),
    f^[2 ^ n] u ≠ v → checkGame f n u v ≤ 1 - (1 / 2 : ℝ)^n

theorem game_false : game_false_stmt := by
  intro S _ _ f n
  induction n with
  | zero =>
    intro u v h
    simp only [pow_zero, Function.iterate_one] at h
    simp [checkGame, h]
  | succ n ih =>
    intro u v h
    rw [half_step] at h
    rw [checkGame, pow_succ]
    apply Finset.sup'_le
    intro w _
    by_cases hw : f^[2 ^ n] u = w
    · rw [hw] at h
      linarith [game_bound f n u w, ih w v h]
    · linarith [ih u w hw, game_bound f n w v]

def exact_oracle_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [Nonempty S] (f : S → S) (n : ℕ) (u v : S),
    let b := 1 - (1 / 2 : ℝ)^(n+1)
    (b < checkGame f n u v ↔ f^[2 ^ n] u = v) ∧
    (1 / 2 : ℝ)^(n+1) ≤ |checkGame f n u v - b|

theorem exact_oracle : exact_oracle_stmt := by
  intro S _ _ f n u v
  dsimp only
  have hp : 0 < (1/2 : ℝ)^n := by positivity
  rw [pow_succ]
  by_cases h : f^[2^n] u = v
  · rw [game_true f n u v h]
    exact ⟨iff_of_true (by linarith) h,
      le_trans (by linarith) (le_abs_self _)⟩
  · have hle := game_false f n u v h
    exact ⟨iff_of_false (by linarith) h,
      le_trans (by linarith) (neg_le_abs _)⟩

def law {S : Type} [Fintype S] (p : S → ℝ) : Prop := (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1

def avg {S : Type} [Fintype S] (p v : S → ℝ) : ℝ := ∑ s, p s * v s

def aff {S : Type} [Fintype S] (p q : S → ℝ) : ℝ := ∑ s, √(p s) * √(q s)

def hel {S : Type} [Fintype S] (p q : S → ℝ) : ℝ :=
  ∑ s, (√(p s) - √(q s))^2

def tax {S : Type} [Fintype S] (p q : S → ℝ) : ℝ := ∑ s, |p s - q s|

def second {S : Type} [Fintype S] (p v : S → ℝ) : ℝ :=
  ∑ s, p s * v s ^ 2

def dev {S : Type} [Fintype S] (p v : S → ℝ) (c : ℝ) : ℝ :=
  second p (fun s => v s - c)

def spread {S : Type} [Fintype S] (p v : S → ℝ) : ℝ := √(dev p v (avg p v))

lemma hel_pos {S : Type} [Fintype S] (p q : S → ℝ) : 0 ≤ hel p q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma second_pos {S : Type} [Fintype S] {p : S → ℝ} (h : law p) (v : S → ℝ) :
    0 ≤ second p v :=
  Finset.sum_nonneg fun s _ => mul_nonneg (h.1 s) (sq_nonneg _)

lemma aff_eq {S : Type} [Fintype S] {p q : S → ℝ} (hp : law p) (hq : law q) :
    hel p q = 2 - 2 * aff p q := by
  unfold hel aff
  have he (i : S) :
      (√(p i) - √(q i))^2 = p i + q i - 2 * (√(p i) * √(q i)) := by
    nlinarith [Real.sq_sqrt (hp.1 i), Real.sq_sqrt (hq.1 i)]
  simp_rw [he]
  rw [sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2]
  ring

def aff_range_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p q : S → ℝ}, law p → law q →
    0 ≤ aff p q ∧ aff p q ≤ 1

theorem aff_range : aff_range_stmt := by
  intro S _ p q hp hq
  exact ⟨sum_nonneg (by intros; positivity), by linarith [hel_pos p q, aff_eq hp hq]⟩

def norm_triangle_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (u v : S → ℝ),
    √(∑ s, (u s + v s)^2) ≤ √(∑ s, u s^2) + √(∑ s, v s^2)

theorem norm_triangle : norm_triangle_stmt := by
  intro S _ u v
  have hu : 0 ≤ ∑ i, u i ^ 2 := by positivity
  have hv : 0 ≤ ∑ i, v i ^ 2 := by positivity
  have hc := Real.sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq univ u v)
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hu] at hc
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  simp_rw [add_sq]
  rw [sum_add_distrib, sum_add_distrib]
  simp_rw [mul_assoc (2 : ℝ) (u _)]
  rw [← Finset.mul_sum]
  nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, (le_abs_self _).trans hc]

def variation_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p q : S → ℝ}, law p → law q →
    tax p q ≤ 2 * √(hel p q)

theorem variation : variation_stmt := by
  intro S _ p q hp hq
  let x := fun i => √(p i) - √(q i)
  let y := fun i => √(p i) + √(q i)
  have id (i : S) : |p i - q i| = |x i| * y i := by
    have he : p i - q i = x i * y i := by
      unfold x y
      nlinarith [Real.sq_sqrt (hp.1 i), Real.sq_sqrt (hq.1 i)]
    rw [he, abs_mul, abs_of_nonneg (show 0 ≤ y i by unfold y; positivity)]
  have hsum : ∑ i, y i ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ i, (2 * p i + 2 * q i) := by
        apply sum_le_sum
        intro i _
        unfold y
        nlinarith [Real.sq_sqrt (hp.1 i), Real.sq_sqrt (hq.1 i),
          sq_nonneg (√(p i) - √(q i))]
      _ = 4 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2, hq.2]; norm_num
  have hc := Real.sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq univ (fun i => |x i|) y)
  simp only [Real.sqrt_sq_eq_abs, sq_abs] at hc
  rw [Real.sqrt_mul (by positivity)] at hc
  unfold tax
  simp_rw [id]
  rw [mul_comm (2 : ℝ)]
  exact (le_abs_self _).trans (hc.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
      (Real.sqrt_nonneg _)))

def hel_triangle_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p q r : S → ℝ),
    hel p r ≤ 2 * hel p q + 2 * hel q r

theorem hel_triangle : hel_triangle_stmt := by
  intro S _ p q r
  unfold hel
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  nlinarith [sq_nonneg (√(p i) - 2 * √(q i) + √(r i))]

def indicator_stmt : Prop :=
  ∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r →
    |p-q| ≤ 2 * √p * √r + r → |√p - √q| ≤ 3 * √r

theorem indicator : indicator_stmt := by
  intro p q r hp hq hr h
  have a := Real.sq_sqrt hp
  have b := Real.sq_sqrt hq
  have c := Real.sq_sqrt hr
  have u := Real.sqrt_nonneg p
  have v := Real.sqrt_nonneg q
  have w := Real.sqrt_nonneg r
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg u w]
  · by_cases ht : √p ≤ 3 * √r
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge ht)) w]

def prodRow {I S : Type} [Fintype I] (p : I → S → ℝ) (x : I → S) : ℝ :=
  ∏ i, p i (x i)

def independent_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] {p : I → S → ℝ}, (∀ i, law (p i)) →
    law (prodRow p)

theorem independent : independent_stmt := by
  intro I S _ _ p hp
  constructor
  · exact fun x => prod_nonneg fun i _ => (hp i).1 _
  · unfold prodRow
    rw [← Fintype.prod_sum p]
    simp_rw [fun i => (hp i).2, prod_const_one]

lemma sqrtrow {I : Type} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) :
    √(∏ i, p i) = ∏ i, √(p i) := by
  rw [← Real.sqrt_sq (show 0 ≤ ∏ i, √(p i) from prod_nonneg fun i _ => Real.sqrt_nonneg _),
    ← prod_pow]
  simp_rw [fun i => Real.sq_sqrt (hp i)]

def affinity_product_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] {p q : I → S → ℝ},
    (∀ i, law (p i)) → (∀ i, law (q i)) →
    aff (prodRow p) (prodRow q) = ∏ i, aff (p i) (q i)

theorem affinity_product : affinity_product_stmt := by
  intro I S _ _ p q hp hq
  unfold aff prodRow
  rw [Fintype.prod_sum (fun i j => √(p i j) * √(q i j))]
  apply sum_congr rfl
  intro x _
  rw [sqrtrow _ (fun i => (hp i).1 (x i)), sqrtrow _ (fun i => (hq i).1 (x i)),
    prod_mul_distrib]

lemma prodloss {I : Type} (a : I → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (s : Finset I) :
    0 ≤ 1 - ∏ i ∈ s, a i ∧ 1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    constructor
    · have ht := prod_nonneg (s := s) (f := a) (fun j _ => (ha j).1)
      nlinarith [ih.1, (ha i).2]
    · nlinarith [ih.2, mul_nonneg (sub_nonneg.mpr (ha i).2) ih.1]

def hellinger_product_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] {p q : I → S → ℝ},
    (∀ i, law (p i)) → (∀ i, law (q i)) →
    hel (prodRow p) (prodRow q) ≤ ∑ i, hel (p i) (q i)

theorem hellinger_product : hellinger_product_stmt := by
  intro I S _ _ p q hp hq
  rw [aff_eq (independent hp) (independent hq), affinity_product hp hq]
  have h := (prodloss _ (fun i => aff_range (hp i) (hq i)) univ).2
  have hrow (i : I) : hel (p i) (q i) = 2 * (1 - aff (p i) (q i)) := by
    rw [aff_eq (hp i) (hq i)]
    ring
  simp_rw [hrow]
  rw [← mul_sum]
  linarith

def row_radius_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p q : S → ℝ} {r : ℝ}, law p → law q →
    0 ≤ r → (∀ s, |p s - q s| ≤ 2 * √(p s) * √r + r) →
    hel p q ≤ 9 * Fintype.card S * r ∧ tax p q ≤ 6 * √(Fintype.card S * r)

theorem row_radius : row_radius_stmt := by
  intro S _ p q r hp hq hr he
  have h : hel p q ≤ 9 * Fintype.card S * r := by
    calc
      _ ≤ ∑ _ : S, 9*r := by
        apply sum_le_sum
        intro i _
        have h₁ := indicator _ _ _ (hp.1 i) (hq.1 i) hr (he i)
        have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
        rw [sq_abs] at h₂
        nlinarith [Real.sq_sqrt hr]
      _ = _ := by simp; ring
  refine ⟨h, (variation hp hq).trans ?_⟩
  have h₃ := Real.sqrt_le_sqrt h
  rw [mul_assoc, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 9)] at h₃
  have h₄ : √(9:ℝ) = 3 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  rw [h₄] at h₃
  linarith

def signed_estimate_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] (p : I → S → ℝ)
    (V : (I → S) → ℝ) {H : ℝ}, (∀ x, |V x| ≤ H) →
    |avg (prodRow p) V| ≤ (∏ i, ∑ s, |p i s|) * H

theorem signed_estimate : signed_estimate_stmt := by
  intro I S _ _ p V H hV
  unfold avg prodRow
  rw [Fintype.prod_sum (fun i j => |p i j|), sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x _
  rw [abs_mul, ← Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left (hV x) (abs_nonneg _)

/- Hybrid laws may have one or two signed factors. -/
def blend {I S : Type} (p q : I → S → ℝ) (t : Finset I) (i : I) : S → ℝ :=
  if i ∈ t then q i else p i

def deltaRow {I S : Type} (p q : I → S → ℝ) (t : Finset I) (i j : I) : S → ℝ :=
  if j = i then (fun y => q j y - p j y) else blend p q t j

def slope {I S : Type} [Fintype I] [Fintype S] (p q : I → S → ℝ)
    (V : (I → S) → ℝ) (t : Finset I) (i : I) : ℝ :=
  avg (prodRow (deltaRow p q t i)) V

lemma one_change {I S : Type} [Fintype I] [Fintype S] (p q r : I → S → ℝ)
    (V : (I → S) → ℝ) (i : I) (hi : ∀ y, r i y = q i y - p i y)
    (he : ∀ j, j ≠ i → p j = q j ∧ r j = q j) :
    avg (prodRow q) V - avg (prodRow p) V = avg (prodRow r) V := by
  unfold avg prodRow
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  have hh (a : I → S → ℝ) (ha : ∀ j, j ≠ i → a j = q j) :
      ∏ j, a j (x j) = a i (x i) * ∏ j ∈ univ.erase i, q j (x j) := by
    rw [← Finset.mul_prod_erase _ (fun j => a j (x j)) (mem_univ i)]
    congr 1
    apply prod_congr rfl
    intro j hj
    rw [ha j (mem_erase.mp hj).1]
  rw [hh p (fun j e => (he j e).1), hh r (fun j e => (he j e).2),
    hh q (fun _ _ => rfl), hi]
  ring

def increment_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] (p q : I → S → ℝ)
    (V : (I → S) → ℝ) (t : Finset I) (i : I), i ∉ t →
    avg (prodRow (blend p q (insert i t))) V - avg (prodRow (blend p q t)) V =
      slope p q V t i

theorem increment : increment_stmt := by
  intro I S _ _ p q V t i hi
  apply one_change _ _ _ V i
  · simp [deltaRow, blend, hi]
  · intro j hj
    simp [deltaRow, blend, hj]

lemma delta_norm {I S : Type} [Fintype S] {p q : I → S → ℝ}
    (hp : ∀ i, law (p i)) (hq : ∀ i, law (q i)) (t : Finset I) (i j : I) :
    (∑ y, |deltaRow p q t i j y|) = if j = i then tax (q j) (p j) else 1 := by
  by_cases he : j = i
  · simp [deltaRow, he, tax]
  · have hb : law (blend p q t j) := by unfold blend; split; exact hq j; exact hp j
    simp only [deltaRow, if_neg he, fun y => abs_of_nonneg (hb.1 y), hb.2]

def mixed_difference_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] {p q : I → S → ℝ}
    {V : (I → S) → ℝ} {H : ℝ}, (∀ i, law (p i)) → (∀ i, law (q i)) →
    (∀ x, |V x| ≤ H) → ∀ (t : Finset I) (i j : I), i ≠ j → j ∉ t →
    |slope p q V (insert j t) i - slope p q V t i| ≤ tax (q i) (p i) * tax (q j) (p j) * H

theorem mixed_difference : mixed_difference_stmt := by
  intro I S _ _ p q V H hp hq hV t i j hij hj
  let r := deltaRow p q t i
  let a := fun k => if k = j then (fun y => q k y - p k y) else r k
  have he : slope p q V (insert j t) i - slope p q V t i = avg (prodRow a) V := by
    apply one_change _ _ a V j
    · simp [a, deltaRow, blend, hj, hij.symm]
    · intro k hk
      simp [a, r, deltaRow, blend, hk]
  rw [he]
  refine (signed_estimate a V hV).trans ?_
  have hn (k : I) : (∑ y, |a k y|) =
      (if k = i then tax (q k) (p k) else 1) * (if k = j then tax (q k) (p k) else 1) := by
    by_cases hk : k = j
    · subst k
      simp [a, hij.symm, tax]
    · simp only [a, if_neg hk, mul_one]
      exact delta_norm hp hq t i k
  simp_rw [hn]
  rw [prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
  simp

def slope_error_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] {p q : I → S → ℝ}
    {V : (I → S) → ℝ} {H : ℝ}, (∀ i, law (p i)) → (∀ i, law (q i)) →
    (∀ x, |V x| ≤ H) → ∀ (t : Finset I) (i : I), i ∉ t →
    |slope p q V t i - slope p q V ∅ i| ≤ tax (q i) (p i) * (∑ j ∈ t, tax (q j) (p j)) * H

theorem slope_error : slope_error_stmt := by
  intro I S _ _ p q V H hp hq hV t i
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    intro hi
    have h : i ≠ j ∧ i ∉ t := by simpa using hi
    rw [sum_insert hj]
    refine (abs_sub_le _ (slope p q V t i) _).trans ?_
    exact (add_le_add (mixed_difference hp hq hV t i j h.1 hj) (ih h.2)).trans
      (le_of_eq (by ring))

def taylor_product_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] {p q : I → S → ℝ}
    {V : (I → S) → ℝ} {H : ℝ}, (∀ i, law (p i)) → (∀ i, law (q i)) →
    0 ≤ H → (∀ x, |V x| ≤ H) →
    |avg (prodRow q) V - avg (prodRow p) V - ∑ i, slope p q V ∅ i| ≤
      H * (∑ i, tax (q i) (p i))^2 / 2

theorem taylor_product : taylor_product_stmt := by
  intro I S _ _ p q V H hp hq hH hV
  have h (t : Finset I) :
      |avg (prodRow (blend p q t)) V - avg (prodRow p) V - ∑ i ∈ t, slope p q V ∅ i| ≤
        H * (∑ i ∈ t, tax (q i) (p i))^2 / 2 := by
    induction t using Finset.induction_on with
    | empty =>
      have hz : blend p q ∅ = p := by funext i; simp [blend]
      simp [hz]
    | @insert i t hi ih =>
      rw [sum_insert hi, sum_insert hi, show
          avg (prodRow (blend p q (insert i t))) V - avg (prodRow p) V -
            (slope p q V ∅ i + ∑ j ∈ t, slope p q V ∅ j) =
          (slope p q V t i - slope p q V ∅ i) +
            (avg (prodRow (blend p q t)) V - avg (prodRow p) V -
              ∑ j ∈ t, slope p q V ∅ j) by rw [← increment p q V t i hi]; ring]
      refine (abs_add_le _ _).trans ((add_le_add (slope_error hp hq hV t i hi) ih).trans ?_)
      nlinarith only [mul_nonneg hH (sq_nonneg (tax (q i) (p i)))]
  have he : blend p q univ = q := by funext i; simp [blend]
  simpa only [he] using h univ

/- Tests on one coordinate, including coordinates with zero probability. -/
def proj {I S : Type} [Fintype I] [Fintype S] (p : I → S → ℝ)
    (V : (I → S) → ℝ) (i : I) (y : S) : ℝ :=
  ∑ x : I → S, if y = x i then (∏ j ∈ univ.erase i, p j (x j)) * V x else 0

def proj_test_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] (p : I → S → ℝ)
    (V : (I → S) → ℝ) (i : I) (w : S → ℝ),
    avg w (proj p V i) =
      ∑ x : I → S, w (x i) * (∏ j ∈ univ.erase i, p j (x j)) * V x

theorem proj_test : proj_test_stmt := by
  intro I S _ _ p V i w
  unfold avg proj
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [mul_assoc]

def slope_test_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] (p q : I → S → ℝ)
    (V : (I → S) → ℝ) (i : I),
    slope p q V ∅ i = avg (q i) (proj p V i) - avg (p i) (proj p V i)

theorem slope_test : slope_test_stmt := by
  intro I S _ _ p q V i
  rw [proj_test, proj_test, ← sum_sub_distrib]
  unfold slope avg prodRow
  apply sum_congr rfl
  intro x _
  rw [← Finset.mul_prod_erase _ (fun j => deltaRow p q ∅ i j (x j)) (mem_univ i)]
  have hh : (∏ j ∈ univ.erase i, deltaRow p q ∅ i j (x j)) =
      ∏ j ∈ univ.erase i, p j (x j) := by
    apply prod_congr rfl
    intro j hj
    simp [deltaRow, (mem_erase.mp hj).1, blend]
  rw [hh]
  simp only [deltaRow, if_true]
  ring

def proj_average_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] (p : I → S → ℝ)
    (V : (I → S) → ℝ) (i : I) (g : S → ℝ),
    avg (prodRow p) (fun x => g (x i) * V x) =
      avg (p i) (fun y => g y * proj p V i y)

theorem proj_average : proj_average_stmt := by
  intro I S _ _ p V i g
  have he : avg (p i) (fun y => g y * proj p V i y) =
      avg (fun y => p i y * g y) (proj p V i) := by simp [avg, mul_assoc]
  rw [he, proj_test]
  unfold avg prodRow
  apply sum_congr rfl
  intro x _
  rw [← Finset.mul_prod_erase _ (fun j => p j (x j)) (mem_univ i)]
  ring

def centered_mean_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] (p : I → S → ℝ)
    (V : (I → S) → ℝ) (i : I), avg (p i) (proj p V i) = avg (prodRow p) V

theorem centered_mean : centered_mean_stmt := by
  intro I S _ _ p V i
  simpa only [one_mul] using (proj_average p V i (fun _ => 1)).symm

lemma prod_avg {I S : Type} [Fintype I] [Fintype S] (p g : I → S → ℝ) :
    avg (prodRow p) (prodRow g) = ∏ i, avg (p i) (g i) := by
  unfold avg prodRow
  rw [Fintype.prod_sum (fun i y => p i y * g i y)]
  simp_rw [prod_mul_distrib]

def single_test_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] {p : I → S → ℝ}, (∀ i, law (p i)) →
    ∀ (i : I) (f : S → ℝ), avg (prodRow p) (fun x => f (x i)) = avg (p i) f

theorem single_test : single_test_stmt := by
  intro I S _ _ p hp i f
  let a := fun (k : I) (y : S) => if k = i then f y else 1
  have he : (fun x : I → S => f (x i)) = prodRow a := by
    funext x
    unfold prodRow a
    rw [prod_ite_eq']
    simp
  rw [he, prod_avg]
  have hx (k : I) : avg (p k) (a k) = if k = i then avg (p k) f else 1 := by
    by_cases h : k = i
    · simp [a, h]
    · simp [avg, a, h, (hp k).2]
  simp_rw [hx]
  rw [prod_ite_eq']
  simp

def pair_test_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] {p : I → S → ℝ}, (∀ i, law (p i)) →
    ∀ (i j : I), i ≠ j → ∀ (f g : S → ℝ),
      avg (prodRow p) (fun x => f (x i) * g (x j)) = avg (p i) f * avg (p j) g

theorem pair_test : pair_test_stmt := by
  intro I S _ _ p hp i j hij f g
  let a := fun (k : I) (y : S) =>
    (if k = i then f y else 1) * (if k = j then g y else 1)
  have he : (fun x : I → S => f (x i) * g (x j)) = prodRow a := by
    funext x
    unfold prodRow a
    rw [prod_mul_distrib, prod_ite_eq', prod_ite_eq']
    simp
  rw [he, prod_avg]
  have hx (k : I) : avg (p k) (a k) =
      (if k = i then avg (p k) f else 1) * (if k = j then avg (p k) g else 1) := by
    by_cases h : k = i
    · subst k
      simp [a, hij]
    by_cases hj : k = j
    · subst k
      simp [a, hij.symm]
    simp [avg, a, h, hj, (hp k).2]
  simp_rw [hx]
  rw [prod_mul_distrib, prod_ite_eq', prod_ite_eq']
  simp

lemma offset {S : Type} [Fintype S] {p : S → ℝ} (hp : law p) (v : S → ℝ) (c : ℝ) :
    avg p (fun i => v i - c) = avg p v - c := by
  unfold avg
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, hp.2, one_mul]

def project_zero_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] {p : I → S → ℝ}, (∀ i, law (p i)) →
    ∀ (V : (I → S) → ℝ) (i : I),
      avg (p i) (fun y => proj p V i y - avg (prodRow p) V) = 0

theorem project_zero : project_zero_stmt := by
  intro I S _ _ p hp V i
  rw [offset (hp i), centered_mean, sub_self]

lemma exchange {I S : Type} [Fintype I] [Fintype S] (p : S → ℝ) (v : I → S → ℝ) :
    avg p (fun y => ∑ i, v i y) = ∑ i, avg p (v i) := by
  unfold avg
  simp_rw [mul_sum]
  rw [sum_comm]

lemma inner_shift {S : Type} [Fintype S] (p f v : S → ℝ) (c : ℝ) :
    avg p (fun y => f y * (v y - c)) =
      avg p (fun y => f y * v y) - avg p f * c := by
  unfold avg
  simp_rw [mul_sub, ← mul_assoc]
  rw [sum_sub_distrib, sum_mul]

lemma squared_dist {S : Type} [Fintype S] (p f v : S → ℝ) :
    second p (fun i => v i - f i) =
      second p v - 2 * avg p (fun i => f i * v i) + second p f := by
  unfold second avg
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

def centered_cross_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] {p : I → S → ℝ}, (∀ i, law (p i)) →
    ∀ (V : (I → S) → ℝ) (i : I),
    let m := avg (prodRow p) V
    avg (prodRow p) (fun x => (proj p V i (x i) - m) * (V x - m)) =
      dev (p i) (proj p V i) m

theorem centered_cross : centered_cross_stmt := by
  intro I S _ _ p hp V i m
  let f := fun y => proj p V i y - m
  change avg (prodRow p) (fun x => f (x i) * (V x - m)) = _
  rw [inner_shift _ (fun x => f (x i)) V m, proj_average p V i f, single_test hp i f,
    ← inner_shift]
  simp only [dev, second, avg, f, sq]

def projection_orthogonal_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] {p f : I → S → ℝ},
    (∀ i, law (p i)) → (∀ i, avg (p i) (f i) = 0) →
    second (prodRow p) (fun x => ∑ i, f i (x i)) = ∑ i, second (p i) (f i)

theorem projection_orthogonal : projection_orthogonal_stmt := by
  intro I S _ _ p f hp hf
  have h (x : I → S) : (∑ i, f i (x i))^2 =
      ∑ i, ∑ j, f i (x i) * f j (x j) := by
    rw [sq, sum_mul]
    simp_rw [mul_sum]
  change avg (prodRow p) (fun x => (∑ i, f i (x i))^2) = _
  simp_rw [h]
  rw [exchange _ (fun i (x : I → S) => ∑ j, f i (x i) * f j (x j))]
  apply sum_congr rfl
  intro i _
  rw [exchange _ (fun j (x : I → S) => f i (x i) * f j (x j))]
  rw [sum_eq_single i]
  · simpa only [second, avg, sq] using single_test hp i (fun y => f i y * f i y)
  · intro j _ hj
    rw [pair_test hp i j (Ne.symm hj) (f i) (f j), hf, zero_mul]
  · simp

def projection_variance_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] {p : I → S → ℝ}, (∀ i, law (p i)) →
    ∀ (V : (I → S) → ℝ),
      (∑ i, spread (p i) (proj p V i)^2) ≤ spread (prodRow p) V ^ 2

theorem projection_variance : projection_variance_stmt := by
  intro I S _ _ p hp V
  let P := prodRow p
  let m := avg P V
  let f := fun i y => proj p V i y - m
  let g := fun (x : I → S) => ∑ i, f i (x i)
  let v := fun x => V x - m
  have hn := independent hp
  have h₁ : second P g = ∑ i, second (p i) (f i) :=
    projection_orthogonal hp (f := f) (project_zero hp V)
  have h₂ : avg P (fun x => g x * v x) = ∑ i, second (p i) (f i) := by
    unfold g
    simp_rw [sum_mul]
    rw [exchange _ (fun i x => f i (x i) * v x)]
    exact sum_congr rfl (fun i _ => centered_cross hp V i)
  have h₃ := second_pos hn (fun x => v x - g x)
  change 0 ≤ second P (fun x => v x - g x) at h₃
  rw [squared_dist P g v, h₁, h₂] at h₃
  have h₄ (i : I) : spread (p i) (proj p V i)^2 = second (p i) (f i) := by
    unfold spread dev
    rw [centered_mean p V i, Real.sq_sqrt (second_pos (hp i) _)]

  simp_rw [h₄]
  unfold spread dev
  rw [Real.sq_sqrt (second_pos hn _)]
  change _ ≤ second P v
  linarith

def linear_bernstein_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] {p q : I → S → ℝ}
    (V : (I → S) → ℝ) (r : I → ℝ) {H : ℝ}, (∀ i, law (p i)) →
    (∀ i, 0 ≤ r i) →
    (∀ i, |avg (q i) (proj p V i) - avg (p i) (proj p V i)| ≤
      2 * √(r i) * spread (p i) (proj p V i) + 2 * H * r i) →
    |∑ i, slope p q V ∅ i| ≤
      2 * √(∑ i, r i) * spread (prodRow p) V + 2 * H * ∑ i, r i

theorem linear_bernstein : linear_bernstein_stmt := by
  intro I S _ _ p q V r H hp hr hb
  let a := fun i => spread (p i) (proj p V i)
  have hc := Real.sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq univ (fun i => √(r i)) a)
  simp only [Real.sqrt_sq_eq_abs, fun i => Real.sq_sqrt (hr i)] at hc
  rw [Real.sqrt_mul (sum_nonneg (fun i _ => hr i))] at hc
  have hv : √(∑ i, a i ^ 2) ≤ spread (prodRow p) V :=
    Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg _, projection_variance hp V⟩
  have hn := (le_abs_self _).trans (hc.trans (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, (2 * (√(r i) * a i) + 2*H*r i) := by
      apply sum_le_sum
      intro i _
      rw [slope_test, ← mul_assoc]
      exact hb i
    _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; linarith

def tax_budget_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (a r : I → ℝ) {W : ℝ},
    (∀ i, a i ^ 2 ≤ 36 * W * r i) →
    (∑ i, a i)^2 ≤ 36 * Fintype.card I * W * ∑ i, r i

theorem tax_budget : tax_budget_stmt := by
  intro I _ a r W h
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) a
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hc
  have hs := sum_le_sum (s := univ) (fun i _ => h i)
  rw [← mul_sum] at hs
  exact hc.trans ((mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans (le_of_eq (by ring)))

def fixed_estimate_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] {p q : I → S → ℝ}
    (V : (I → S) → ℝ) (r : I → ℝ) {H W : ℝ},
    (∀ i, law (p i)) → (∀ i, law (q i)) → 0 ≤ H → (∀ x, |V x| ≤ H) →
    1 ≤ (Fintype.card I : ℝ) * W →
    (∀ i, 0 ≤ r i) → (∀ i, tax (q i) (p i)^2 ≤ 36 * W * r i) →
    (∀ i, |avg (q i) (proj p V i) - avg (p i) (proj p V i)| ≤
      2 * √(r i) * spread (p i) (proj p V i) + 2 * H * r i) →
    let Z := ∑ i, r i
    |avg (prodRow q) V - avg (prodRow p) V| ≤
      2 * √Z * spread (prodRow p) V + 24 * H * Fintype.card I * W * Z

theorem fixed_estimate : fixed_estimate_stmt := by
  intro I S _ _ p q V r H W hp hq hH hV hd hr ht hb Z
  have hsum := linear_bernstein V r hp hr hb
  have htay := taylor_product hp hq hH hV
  have hc := mul_le_mul_of_nonneg_left (tax_budget _ r ht) hH
  have hz : 0 ≤ Z := sum_nonneg fun i _ => hr i
  have hd' := mul_le_mul_of_nonneg_right hd (mul_nonneg hH hz)
  have ht' := abs_sub_le (avg (prodRow q) V - avg (prodRow p) V)
    (∑ i, slope p q V ∅ i) 0
  rw [sub_zero, sub_zero] at ht'
  unfold Z at *
  nlinarith only [ht', hsum, htay, hc, hd', mul_nonneg hH hz]

lemma mean_range {S : Type} [Fintype S] {p v : S → ℝ} {H : ℝ} (hp : law p)
    (h : ∀ i, 0 ≤ v i ∧ v i ≤ H) : 0 ≤ avg p v ∧ avg p v ≤ H := by
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (hp.1 i) (h i).1), ?_⟩
  calc
    _ ≤ ∑ i, p i * H := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).2 (hp.1 i)
    _ = H := by rw [← sum_mul, hp.2, one_mul]

def bias_variance_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p : S → ℝ}, law p → ∀ (v : S → ℝ) (c : ℝ),
    dev p v c = second p v - (avg p v)^2 + (avg p v - c)^2

theorem bias_variance : bias_variance_stmt := by
  intro S _ p hp v c
  have ha : avg p (fun y => c * v y) = c * avg p v := by
    unfold avg
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  have hc : second p (fun _ => c) = c^2 := by
    unfold second
    rw [← sum_mul, hp.2, one_mul]
  unfold dev
  rw [squared_dist p (fun _ => c) v, ha, hc]
  ring

def least_center_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p : S → ℝ}, law p → ∀ (v : S → ℝ) (c : ℝ),
    spread p v ≤ √(dev p v c)

theorem least_center : least_center_stmt := by
  intro S _ p hp v c
  apply Real.sqrt_le_sqrt
  rw [bias_variance hp, bias_variance hp]
  nlinarith [sq_nonneg (avg p v - c)]

lemma weighted_square {S : Type} [Fintype S] {p : S → ℝ} (hp : law p) (v : S → ℝ) :
    second p v = ∑ i, (√(p i) * v i)^2 := by
  unfold second
  exact sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hp.1 i)]

def norm_transfer_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p q v : S → ℝ} {H : ℝ}, law p → law q →
    0 ≤ H → (∀ i, |v i| ≤ H) →
    √(second p v) ≤ √(second q v) + H * √(hel p q)

theorem norm_transfer : norm_transfer_stmt := by
  intro S _ p q v H hp hq hH hv
  rw [weighted_square hp v, weighted_square hq v]
  have h := norm_triangle (fun i => √(q i) * v i) (fun i => (√(p i)-√(q i)) * v i)
  have h₁ (i : S) : √(q i) * v i + (√(p i)-√(q i)) * v i = √(p i) * v i := by ring
  simp_rw [h₁] at h
  refine h.trans (add_le_add le_rfl (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩))
  rw [mul_pow, Real.sq_sqrt (hel_pos _ _)]
  unfold hel
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_pow, mul_comm (H^2)]
  have hi := pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
  rw [sq_abs] at hi
  exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)

def spread_transfer_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p q v : S → ℝ} {H : ℝ}, law p → law q →
    0 ≤ H → (∀ i, 0 ≤ v i ∧ v i ≤ H) →
    spread p v ≤ spread q v + H * √(hel p q)

theorem spread_transfer : spread_transfer_stmt := by
  intro S _ p q v H hp hq hH hv
  have hm := mean_range hq hv
  refine (least_center hp v (avg q v)).trans (norm_transfer hp hq hH ?_)
  intro i
  exact abs_le.mpr ⟨by linarith [(hv i).1], by linarith [(hv i).2]⟩

def spread_bracket_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p v u w : S → ℝ}, law p →
    (∀ i, |v i - u i| ≤ w i) → spread p v ≤ spread p u + √(second p w)

theorem spread_bracket : spread_bracket_stmt := by
  intro S _ p v u w hp h
  refine (least_center hp v (avg p u)).trans ?_
  unfold spread dev
  rw [weighted_square hp, weighted_square hp]
  have ht := norm_triangle (fun i => √(p i) * (u i - avg p u)) (fun i => √(p i) * (v i-u i))
  have hid (i : S) :
      √(p i) * (u i - avg p u) + √(p i) * (v i-u i) = √(p i) * (v i-avg p u) := by ring
  simp_rw [hid] at ht
  refine ht.trans (add_le_add le_rfl (Real.sqrt_le_sqrt (sum_le_sum ?_)))
  intro i _
  rw [mul_pow, Real.sq_sqrt (hp.1 i)]
  have hi := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  rw [sq_abs] at hi
  exact mul_le_mul_of_nonneg_left hi (hp.1 i)

def hel_symm_stmt : Prop := ∀ {S : Type} [Fintype S] (p q : S → ℝ), hel p q = hel q p

theorem hel_symm : hel_symm_stmt := by
  intro S _ p q
  exact sum_congr rfl (fun i _ => by ring)

def local_shift_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p q f w : S → ℝ} {H : ℝ}, law p → law q →
    (∀ i, |f i| ≤ w i) → (∀ i, w i ≤ H) →
    |avg q f - avg p f| ≤ 2 * √(hel p q) * √(second p w) + H * hel p q

theorem local_shift : local_shift_stmt := by
  intro S _ p q f w H hp hq hf hw
  let u := fun i => √(q i) - √(p i)
  let v := fun i => √(p i) * w i
  have hv : ∀ i, 0 ≤ v i :=
    fun i => mul_nonneg (Real.sqrt_nonneg _) ((abs_nonneg _).trans (hf i))
  have he : ∑ i, u i^2 = hel p q := hel_symm q p
  have hw' : ∑ i, v i ^ 2 = second p w := (weighted_square hp w).symm
  have hc := Real.sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq univ (fun i => |u i|) v)
  simp only [Real.sqrt_sq_eq_abs, sq_abs, he, hw', Real.sqrt_mul (hel_pos p q)] at hc
  unfold avg
  rw [← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, (2 * (|u i| * v i) + H * u i ^ 2) := by
      apply sum_le_sum
      intro i _
      have hid : q i - p i = 2 * √(p i) * u i + u i ^ 2 := by
        unfold u
        nlinarith [Real.sq_sqrt (hp.1 i), Real.sq_sqrt (hq.1 i)]
      rw [← sub_mul, hid, add_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * √(p i))]
        exact (mul_le_mul_of_nonneg_left (hf i) (by positivity : 0 ≤ 2 * √(p i) * |u i|)).trans
          (le_of_eq (by unfold v; ring))
      · rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm H]
        exact mul_le_mul_of_nonneg_left ((hf i).trans (hw i)) (sq_nonneg _)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, he]
      linarith [(le_abs_self _).trans hc]

def rad {S : Type} [Fintype S] (q u w : S → ℝ) (b z a : ℝ) : ℝ :=
  b + 2 * z * (spread q u + √(second q w)) + 64 * a

def bonus_control_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p q u v w : S → ℝ} {H b z a : ℝ}, law p → law q →
    0 ≤ H → 0 ≤ z → 0 ≤ a → z * (H * √(hel p q)) ≤ 4 * a →
    (∀ i, 0 ≤ v i ∧ v i ≤ H) → (∀ i, |v i - u i| ≤ w i) → (∀ i, w i ≤ H) →
    b + 2 * z * spread p v + 24 * a ≤ rad q u w b z a ∧
    rad q u w b z a ≤ b + 2 * z * spread p v + 4 * z * √(second p w) + 96 * a

theorem bonus_control : bonus_control_stmt := by
  intro S _ p q u v w H b z a hp hq hH hz ha hcost hv hw hh
  have h₁ := spread_transfer hp hq hH hv
  have h₂ := spread_transfer hq hp hH hv
  have h₃ := spread_bracket hq hw
  have hu (i : S) : |u i - v i| ≤ w i := by rw [abs_sub_comm]; exact hw i
  have h₄ := spread_bracket hq hu
  have h₅ := norm_transfer (v := w) hq hp hH (fun i => by
    rw [abs_of_nonneg ((abs_nonneg _).trans (hw i))]
    exact hh i)
  rw [hel_symm q p] at h₂ h₅
  unfold rad
  constructor
  · linarith [mul_le_mul_of_nonneg_left h₁ hz, mul_le_mul_of_nonneg_left h₃ hz]
  · linarith [mul_le_mul_of_nonneg_left h₂ hz, mul_le_mul_of_nonneg_left h₄ hz,
      mul_le_mul_of_nonneg_left h₅ hz]

def budget_scale_stmt : Prop :=
  ∀ {H d W Z h : ℝ}, 0 ≤ H → 1 ≤ d → 1 ≤ W → 0 ≤ Z → h ≤ 16 * W * Z →
    √Z * (H * √h) ≤ 4 * (H * d * W * Z)

theorem budget_scale : budget_scale_stmt := by
  intro H d W Z h hH hd hW hZ hh
  have hw : 0 ≤ W := by linarith
  have hdw := le_mul_of_one_le_left hw hd
  have he : √h ≤ 4 * W * √Z := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hZ]
    nlinarith only [hh, mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hw hW) hZ]
  calc
    _ ≤ √Z * (H * (4 * W * √Z)) := by gcongr
    _ = 4 * H * W * (√Z)^2 := by ring
    _ ≤ _ := by rw [Real.sq_sqrt hZ]; nlinarith only [mul_le_mul_of_nonneg_right hdw (mul_nonneg hH hZ)]

def young_width_stmt : Prop :=
  ∀ {H w t r : ℝ}, 0 < H → 0 ≤ t → 0 ≤ w → r^2 ≤ t * H * w →
    32 * r ≤ w/H + 256*H^2*t

theorem young_width : young_width_stmt := by
  intro H w t r hH ht hw hr
  have hs : r ≤ √(t*H*w) := by
    rcases le_total r 0 with h|h
    · exact h.trans (Real.sqrt_nonneg _)
    exact (Real.le_sqrt h (by positivity)).mpr hr
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul ht] at hs
  have h₁ := sq_nonneg (√w - 16 * H * √H * √t)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt ht, Real.sq_sqrt hw, Real.sq_sqrt hH.le] at h₁
  rw [← sub_le_iff_le_add, le_div_iff₀ hH]
  nlinarith only [h₁, mul_le_mul_of_nonneg_right hs hH.le]

def width_step_stmt : Prop :=
  ∀ {H e w en wn b s a r ε B : ℝ}, 1 ≤ H → 0 ≤ en → 0 ≤ wn → 0 ≤ a →
    0 ≤ r → r^2 ≤ a * wn → 0 ≤ ε →
    B ≤ b + 2*s + 4*r + 96*a →
    w ≤ 2*B + wn + 8*r + 16*a + 2*ε →
    e ≤ 2*B + en + 8*r + 16*a + ε →
    e + w ≤ (1 + 1/H)*(en+wn) + 4*b + 8*s + 672*H*a + 3*ε

theorem width_step : width_step_stmt := by
  intro H e w en wn b s a r ε B hH he hw ha _ hr _ hb hwidth herror
  have hH' : 0 < H := by linarith
  have hu := young_width (t := a/H) (w := wn) (r := r) hH' (by positivity) hw
    (by rw [div_mul_cancel₀ a hH'.ne']; exact hr)
  rw [show 256 * H^2 * (a/H) = 256 * H * a by field_simp] at hu
  have hg : (1 + 1/H)*(en+wn) = en + wn + en/H + wn/H := by field_simp; ring
  rw [hg]
  linarith [div_nonneg he hH'.le, le_mul_of_one_le_left ha hH]

def energy (H a : ℝ) : ℝ := 2*H*a - a^2

def variance_drop_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p v : S → ℝ} {a H : ℝ}, law p →
    avg p v ≤ a → a ≤ H →
    spread p v ^ 2 ≤ energy H a - avg p (fun y => energy H (v y))

theorem variance_drop : variance_drop_stmt := by
  intro S _ p v a H hp hm ha
  have he : avg p (fun y => energy H (v y)) = 2 * H * avg p v - second p v := by
    unfold avg energy second
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  unfold spread
  rw [Real.sq_sqrt (show 0 ≤ dev p v (avg p v) from second_pos hp _), bias_variance hp]
  unfold energy
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 2*H - a - avg p v by linarith)]

def episode_variance_stmt : Prop :=
  ∀ (n : ℕ) (E v : ℕ → ℝ) {H : ℝ},
    E 0 ≤ H^2 → 0 ≤ E n → (∀ i < n, v i ≤ E i - E (i+1)) →
    ∑ i ∈ range n, v i ≤ H^2

theorem episode_variance : episode_variance_stmt := by
  intro n E v H h₀ hn h
  refine (sum_le_sum (fun i hi => h i (mem_range.mp hi))).trans ?_
  rw [sum_range_sub']
  linarith

def rec_unroll_stmt : Prop :=
  ∀ (n : ℕ) (E b : ℕ → ℝ) {a : ℝ}, 0 ≤ a → E n = 0 →
    (∀ i < n, E i ≤ a * E (i+1) + b i) → E 0 ≤ ∑ i ∈ range n, a^i * b i

theorem rec_unroll : rec_unroll_stmt := by
  intro n E b a ha hn h
  have hh (i : ℕ) (hi : i ∈ range n) :
      a^i * E i - a^(i+1) * E (i+1) ≤ a^i * b i := by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)) (pow_nonneg ha i)]
  have hs := sum_le_sum hh
  rw [sum_range_sub' (fun i => a^i * E i), hn, pow_zero, one_mul, mul_zero, sub_zero] at hs
  exact hs

def secants_stmt : Prop :=
  ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 →
    Real.exp (-x) ≤ 1 - x/2 ∧ Real.exp x ≤ 1 + 2*x

theorem secants : secants_stmt := by
  intro x hx h
  constructor
  · rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (show 0 ≤ 1-x/2 by linarith)
    nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]
  · have ht := Real.exp_bound' hx h (show 0 < 2 by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at ht
    nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]

def bounded_moment_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p y : S → ℝ}, law p → (∀ i, 0 ≤ y i ∧ y i ≤ 1) →
    avg p (fun i => Real.exp (-y i)) ≤ Real.exp (-(avg p y)/2) ∧
    avg p (fun i => Real.exp (y i)) ≤ Real.exp (2 * avg p y)

theorem bounded_moment : bounded_moment_stmt := by
  intro S _ p y hp hy
  constructor
  · refine le_trans ?_ (Real.add_one_le_exp _)
    calc
      _ ≤ ∑ i, (p i - p i * y i / 2) := by
        apply sum_le_sum
        intro i _
        linarith [mul_le_mul_of_nonneg_left (secants (hy i).1 (hy i).2).1 (hp.1 i)]
      _ = _ := by rw [sum_sub_distrib, hp.2, ← sum_div]; unfold avg; ring
  · refine le_trans ?_ (Real.add_one_le_exp _)
    calc
      _ ≤ ∑ i, (p i + 2 * (p i * y i)) := by
        apply sum_le_sum
        intro i _
        linarith [mul_le_mul_of_nonneg_left (secants (hy i).1 (hy i).2).2 (hp.1 i)]
      _ = _ := by rw [sum_add_distrib, hp.2, ← mul_sum]; unfold avg; ring

def density_step_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p q : S → ℝ}, law p → law q →
    avg p (fun i => q i / p i) ≤ 1 ∧
    avg p (fun i => √(q i / p i)) = 1 - hel p q / 2 ∧
    avg p (fun i => √(q i / p i)) * Real.exp (hel p q / 2) ≤ 1

theorem density_step : density_step_stmt := by
  intro S _ p q hp hq
  have he : avg p (fun i => √(q i / p i)) = aff p q := by
    unfold avg aff
    apply sum_congr rfl
    intro i _
    rcases (hp.1 i).eq_or_lt with h|h
    · simp [← h]
    · change p i * √(q i / p i) = _
      rw [Real.sqrt_div (hq.1 i)]
      have ht := Real.sqrt_pos.2 h
      field_simp
      rw [Real.sq_sqrt h.le]
      ring
  have hfr := aff_eq hp hq
  rw [he]
  refine ⟨?_, by linarith, ?_⟩
  · calc
      _ ≤ ∑ i, q i := by
        apply sum_le_sum
        intro i _
        rcases (hp.1 i).eq_or_lt with h|h
        · simpa [← h] using hq.1 i
        · rw [mul_div_cancel₀ _ h.ne']
      _ = 1 := hq.2
  · rw [← le_div_iff₀ (Real.exp_pos _), one_div, ← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(hel p q/2))]

def forward_moment_stmt : Prop :=
  ∀ {S Y : Type} [Fintype S] [Fintype Y] (p w : S → ℝ) (q z : S → Y → ℝ),
    (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ w i) → (∀ i, avg (q i) (z i) ≤ 1) →
    ∑ i, ∑ y, p i * q i y * (w i * z i y) ≤ avg p w

theorem forward_moment : forward_moment_stmt := by
  intro S Y _ _ p w q z hp hw hb
  apply sum_le_sum
  intro i _
  calc
    _ = p i * w i * avg (q i) (z i) := by
      unfold avg
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (hp i) (hw i)) (hb i)

def finite_tail_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p w : S → ℝ} {a : ℝ}, law p → (∀ i, 0 ≤ w i) →
    avg p w ≤ 1 → 0 < a → (∑ i ∈ univ.filter (fun i => a ≤ w i), p i) ≤ 1 / a

theorem finite_tail : finite_tail_stmt := by
  intro S _ p w a hp hw hb ha
  rw [le_div_iff₀ ha, sum_mul]
  refine le_trans ?_ hb
  unfold avg
  exact (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (mem_filter.mp hi).2 (hp.1 i))).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => mul_nonneg (hp.1 i) (hw i)))

/- Predictive likelihood of one cell and the mixture across scopes. -/
def bump {S : Type} (c : S → ℕ) (i j : S) : ℕ := c j + if j = i then 1 else 0

def num {S : Type} [Fintype S] (c : S → ℕ) : ℝ :=
  ∏ i, ((c i).factorial : ℝ)

def like {S : Type} [Fintype S] (p : S → ℝ) (c : S → ℕ) : ℝ := ∏ i, p i ^ c i

lemma num_pos {S : Type} [Fintype S] (c : S → ℕ) : 0 < num c :=
  prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (c i)

def bump_law_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p : S → ℝ) (c : S → ℕ) (i : S),
    (∑ j, bump c i j) = (∑ j, c j) + 1 ∧
    like p (bump c i) = p i * like p c ∧
    num (bump c i) = ((c i : ℝ) + 1) * num c

theorem bump_law : bump_law_stmt := by
  intro S _ p c i
  refine ⟨by simp [bump, sum_add_distrib], ?_, ?_⟩
  · have he (j : S) : p j ^ bump c i j = (if j = i then p j else 1) * p j ^ c j := by
      by_cases h : j = i <;> simp [bump, h, pow_succ, mul_comm]
    unfold like
    simp_rw [he]
    rw [prod_mul_distrib, Finset.prod_ite_eq']
    simp
  · have he (j : S) : ((bump c i j).factorial : ℝ) =
        (if j = i then (c j : ℝ)+1 else 1) * (c j).factorial := by
      by_cases h : j = i <;> simp [bump, h, Nat.factorial_succ]
    unfold num
    simp_rw [he]
    rw [prod_mul_distrib, Finset.prod_ite_eq']
    simp

def removable_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p : S → ℝ} (c : S → ℕ) (n : ℕ), law p →
    (∑ i, c i) = n+1 →
    ∃ i d, c = bump d i ∧ (∑ j, d j) = n ∧ ((n:ℝ)+1)*p i ≤ (d i : ℝ)+1

theorem removable : removable_stmt := by
  intro S _ p c n hp htot
  have hex : ∃ i, 0 < c i ∧ ((n : ℝ)+1)*p i ≤ c i := by
    by_contra! hx
    have hh (i : S) (_ : i ∈ univ) : (c i : ℝ) ≤ ((n:ℝ)+1)*p i := by
      rcases Nat.eq_zero_or_pos (c i) with he|he
      · rw [he, Nat.cast_zero]; exact mul_nonneg (by positivity) (hp.1 i)
      exact (hx i he).le
    have hpos : ∃ i, 0 < c i := by
      by_contra! he
      have hz (i : S) := Nat.eq_zero_of_le_zero (he i)
      simp [hz] at htot
    obtain ⟨i,hi⟩ := hpos
    have hs := sum_lt_sum hh ⟨i, mem_univ _, hx i hi⟩
    rw [← Nat.cast_sum, ← mul_sum, hp.2, htot, Nat.cast_add, Nat.cast_one, mul_one] at hs
    exact lt_irrefl _ hs
  obtain ⟨i,hi,hle⟩ := hex
  let d := fun j => if j = i then c j - 1 else c j
  have he : c = bump d i := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [bump, d, Nat.sub_add_cancel hi]
    · simp [bump, d, hj]
  refine ⟨i,d,he,?_,?_⟩
  · rw [he, (bump_law p d i).1] at htot
    exact Nat.succ.inj htot
  · rw [he, bump, if_pos rfl, Nat.cast_add, Nat.cast_one] at hle
    exact hle

def multinomial_mass_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p : S → ℝ}, law p → ∀ (n : ℕ) (c : S → ℕ),
    (∑ i, c i) = n → (n.factorial : ℝ) * like p c ≤ num c

theorem multinomial_mass : multinomial_mass_stmt := by
  intro S _ p hp n
  induction n with
  | zero =>
    intro c h
    have hz (i : S) : c i = 0 := Nat.eq_zero_of_le_zero
      ((single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h.le)
    simp [num, like, hz]
  | succ n ih =>
    intro c h
    obtain ⟨i,d,he,hd,hle⟩ := removable c n hp h
    rw [he, (bump_law p d i).2.1, (bump_law p d i).2.2, Nat.factorial_succ]
    push_cast
    have hl : 0 ≤ like p d := prod_nonneg fun j _ => pow_nonneg (hp.1 j) _
    have hf : (0:ℝ) ≤ n.factorial := Nat.cast_nonneg _
    calc
      _ = (((n:ℝ)+1)*p i) * (n.factorial * like p d) := by ring
      _ ≤ _ := mul_le_mul hle (ih d hd) (mul_nonneg hf hl) (by positivity)

def laplace {S : Type} [Fintype S] (k n : ℕ) (c : S → ℕ) : ℝ :=
  k.factorial * num c / (k+n).factorial

def laplace_step_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (k n : ℕ) (c : S → ℕ) (i : S),
    laplace k (n+1) (bump c i) = laplace k n c * (((c i : ℝ)+1) / ((n:ℝ)+(k+1)))

theorem laplace_step : laplace_step_stmt := by
  intro S _ k n c i
  unfold laplace
  rw [(bump_law (fun _ => 0) c i).2.2, ← Nat.add_assoc, Nat.factorial_succ]
  push_cast
  have hn : (0 : ℝ) < (k+n).factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp
  ring

def laplace_competition_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p : S → ℝ}, law p → ∀ (k n : ℕ) (c : S → ℕ),
    (∑ i, c i) = n → like p c ≤ ((n:ℝ) + k)^k * laplace k n c

theorem laplace_competition : laplace_competition_stmt := by
  intro S _ p hp k n c h
  have hf : (0 : ℝ) < (k+n).factorial := by exact_mod_cast Nat.factorial_pos _
  have he : ((k+n).choose k : ℝ) * k.factorial * n.factorial = (k+n).factorial := by
    exact_mod_cast (show (k+n).choose k * k.factorial * n.factorial = (k+n).factorial by
      simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k n))
  have hc : ((k+n).choose k : ℝ) ≤ ((n:ℝ)+k)^k := by
    rw [add_comm (n:ℝ)]
    exact_mod_cast Nat.choose_le_pow (k+n) k
  unfold laplace
  rw [← mul_div_assoc, le_div_iff₀ hf, ← he]
  have ha := mul_le_mul_of_nonneg_left (multinomial_mass hp n c h)
    (show (0:ℝ) ≤ (k+n).choose k * k.factorial by positivity)
  have hb := mul_le_mul_of_nonneg_right hc
    (mul_nonneg (Nat.cast_nonneg k.factorial) (num_pos c).le)
  linarith

def wealth {I : Type} [Fintype I] (x : I → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i, ∏ t ∈ range n, x i t

def predict {I : Type} [Fintype I] (x : I → ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i, (∏ t ∈ range n, x i t) * x i n) / wealth x n

def mixture_identity_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] {x : I → ℕ → ℝ}, (∀ i t, 0 < x i t) →
    ∀ n, (Fintype.card I : ℝ) * ∏ t ∈ range n, predict x t = wealth x n

theorem mixture_identity : mixture_identity_stmt := by
  intro I _ _ x h n
  induction n with
  | zero => simp [wealth]
  | succ n ih =>
    have hw : 0 < wealth x n := sum_pos (fun i _ => prod_pos fun t _ => h i t) univ_nonempty
    have he : predict x n = wealth x (n+1) / wealth x n := by
      unfold predict wealth
      simp_rw [prod_range_succ]
    rw [prod_range_succ, ← mul_assoc, ih, he, mul_div_cancel₀ _ hw.ne']

def mixture_regret_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] {x : I → ℕ → ℝ}, (∀ i t, 0 < x i t) →
    ∀ (n : ℕ) (j : I) {A P : ℝ}, 0 ≤ A → P ≤ A * ∏ t ∈ range n, x j t →
    P ≤ A * Fintype.card I * ∏ t ∈ range n, predict x t

theorem mixture_regret : mixture_regret_stmt := by
  intro I _ _ x hx n j A P hA hP
  rw [mul_assoc, mixture_identity hx]
  exact hP.trans (mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun i => ∏ t ∈ range n, x i t)
      (fun i _ => prod_nonneg fun t _ => (hx i t).le) (mem_univ j)) hA)

def log_tolerance_stmt : Prop :=
  ∀ {p q u : ℝ}, 0 < p → 0 ≤ u → u ≤ 1/2 → (1-u)*p ≤ q →
    Real.log (p/q) ≤ 2*u

theorem log_tolerance : log_tolerance_stmt := by
  intro p q u hp hu hmax h
  have h₀ : 0 < 1 - u := by linarith
  have hq := (mul_pos h₀ hp).trans_le h
  refine (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hq]
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*u+1 by linarith)
  nlinarith only [hh, mul_nonneg (mul_nonneg hu (show 0 ≤ 1-2*u by linarith)) hp.le]

def likelihood_sum_stmt : Prop :=
  ∀ {I : Type} (s : Finset I) (p q r h : I → ℝ) {B : ℝ},
    (∀ i ∈ s, 0 < p i ∧ 0 < q i ∧ 0 < r i) →
    (∏ i ∈ s, (√(q i/p i) * Real.exp (h i/2))) ≤ Real.exp B →
    ∑ i ∈ s, h i ≤ (∑ i ∈ s, Real.log (p i/r i)) + (∑ i ∈ s, Real.log (r i/q i)) + 2*B

theorem likelihood_sum : likelihood_sum_stmt := by
  intro I s p q r h B hp hb
  have he (i : I) (hi : i ∈ s) :
      √(q i/p i) * Real.exp (h i/2) =
      Real.exp ((h i - Real.log (p i/r i) - Real.log (r i/q i))/2) := by
    obtain ⟨a,b,c⟩ := hp i hi
    have hv := div_pos b a
    apply Real.log_injOn_pos (mul_pos (Real.sqrt_pos.2 hv) (Real.exp_pos _)) (Real.exp_pos _)
    rw [Real.log_mul (Real.sqrt_pos.2 hv).ne' (Real.exp_pos _).ne', Real.log_sqrt hv.le,
      Real.log_exp, Real.log_exp, Real.log_div b.ne' a.ne', Real.log_div a.ne' c.ne',
      Real.log_div c.ne' b.ne']
    ring
  rw [prod_congr rfl he, ← Real.exp_sum, Real.exp_le_exp,
    ← sum_div, sum_sub_distrib, sum_sub_distrib] at hb
  linarith

def partition_sum_stmt : Prop :=
  ∀ {C T : Type} [Fintype C] (t : Finset T) (bin : T → C) (a : T → ℝ),
    (∑ c, ∑ i ∈ t.filter (fun i => bin i = c), a i) = ∑ i ∈ t, a i

theorem partition_sum : partition_sum_stmt := by
  intro C T _ t bin a
  simp_rw [Finset.sum_filter]
  rw [sum_comm]
  simp

def bin_allowance (a b B : ℝ) : ℝ := a + 2 * b + 2 + 2 * B

def suffix_accounting_stmt : Prop :=
  ∀ {a e z h b B : ℝ}, 0 ≤ b → 0 ≤ B → -b ≤ e → a ≤ e + b → z ≤ b + 2 →
    h ≤ a + z + 2*B → 0 ≤ bin_allowance e b B ∧ h ≤ bin_allowance e b B

theorem suffix_accounting : suffix_accounting_stmt := by
  intro a e z h b B hb hB he ha hz hh
  unfold bin_allowance
  constructor <;> linarith

def total_budget_stmt : Prop :=
  ∀ {C T : Type} [Fintype C] (t : Finset T) (bin : T → C) (a : T → ℝ)
    (b : ℝ) (B : C → ℝ) {L : ℝ}, (∑ i ∈ t, a i) ≤ L →
    (∑ c, bin_allowance (∑ i ∈ t.filter (fun i => bin i = c), a i) b (B c)) ≤
      L + ∑ c, (2*b + 2 + 2*B c)

theorem total_budget : total_budget_stmt := by
  intro C T _ t bin a b B L hl
  have he (e b u : ℝ) : bin_allowance e b u = e + (2*b + 2 + 2*u) := by
    unfold bin_allowance
    ring
  simp_rw [he]
  rw [sum_add_distrib, partition_sum]
  exact add_le_add hl le_rfl

/- A row that fits the last prefix controls all preceding batches. -/
def prefix_distance_stmt : Prop :=
  ∀ {S T : Type} [Fintype S] (s : Finset T) (p : T → S → ℝ) (u v : S → ℝ) {R : ℝ},
    (∑ i ∈ s, hel (p i) u) ≤ R → (∑ i ∈ s, hel (p i) v) ≤ R →
    (s.card : ℝ) * hel u v ≤ 4*R

theorem prefix_distance : prefix_distance_stmt := by
  intro S T _ s p u v R hu hv
  have ht (i : T) (_ : i ∈ s) :
      hel u v ≤ 2 * hel (p i) u + 2 * hel (p i) v := by
    rw [hel_symm (p i) u]
    exact hel_triangle _ _ _
  have h := sum_le_sum ht
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum] at h
  linarith

def batch_comparison_stmt : Prop :=
  ∀ {S T : Type} [Fintype S] (s : Finset T) (p : T → S → ℝ) (u v : S → ℝ),
    (∑ i ∈ s, hel (p i) u) ≤ 2 * (∑ i ∈ s, hel (p i) v) + 2 * s.card * hel u v

theorem batch_comparison : batch_comparison_stmt := by
  intro S T _ s p u v
  have hh := sum_le_sum (s := s) (fun i _ => hel_triangle (p i) v u)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hel_symm v u] at hh
  linarith

def log_increment_stmt : Prop :=
  ∀ {x y : ℝ}, 0 < x → x ≤ y → 0 ≤ Real.log y - Real.log x ∧
    y - x ≤ y * (Real.log y - Real.log x)

theorem log_increment : log_increment_stmt := by
  intro x y hx h
  have hy := hx.trans_le h
  have ht := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne', le_sub_iff_add_le, le_div_iff₀ hy] at ht
  exact ⟨sub_nonneg.mpr (Real.log_le_log hx h), by linarith⟩

def stale_charge_stmt : Prop :=
  ∀ (n b : ℕ) {h f a R : ℝ}, 0 ≤ R → 0 ≤ f → (n:ℝ)*a ≤ 4*R →
    h ≤ 2*f + 2*b*a →
    min 1 h ≤ 2*f + (2 + 24*R)*(Real.log (n+b+1:ℝ) - Real.log (n+1:ℝ))

theorem stale_charge : stale_charge_stmt := by
  intro n b h f a R hR hf ha hh
  let z := Real.log (n+b+1:ℝ) - Real.log (n+1:ℝ)
  obtain ⟨hz,hb⟩ := log_increment (x := (n:ℝ)+1) (y := n+b+1)
    (by positivity) (by linarith [(Nat.cast_nonneg b : (0:ℝ) ≤ b)])
  change 0 ≤ z at hz
  change _ ≤ _ * z at hb
  change min 1 h ≤ 2*f + (2+24*R)*z
  rcases lt_or_ge n b with hlt|hle
  · have hlt' : (n:ℝ)+1 ≤ b := by exact_mod_cast hlt
    have ht : 1 ≤ 2*z := by
      by_contra! ht
      nlinarith [mul_lt_mul_of_pos_left ht (show 0 < (n:ℝ)+b+1 by positivity)]
    exact (min_le_left _ _).trans (by nlinarith)
  · refine (min_le_right _ _).trans (hh.trans ?_)
    rcases Nat.eq_zero_or_pos n with hn|hn
    · have hh' := Nat.eq_zero_of_le_zero (hn ▸ hle : b ≤ 0)
      rw [hh', Nat.cast_zero]
      nlinarith
    · have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
      have h₂ : (b:ℝ) ≤ n := by exact_mod_cast hle
      have h₃ : (b:ℝ) ≤ 3*n*z := by nlinarith
      have h₄ : (b:ℝ)*a ≤ 12*R*z := by
        rcases le_total a 0 with h|h
        · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h).trans (by positivity)
        nlinarith only [mul_le_mul_of_nonneg_right h₃ h, mul_le_mul_of_nonneg_right ha hz]
      linarith

def stale_sum_stmt : Prop :=
  ∀ (m : ℕ) (n b : ℕ → ℕ) (h f a : ℕ → ℝ) {R : ℝ},
    0 ≤ R → n 0 = 0 → (∀ i < m, n (i+1) = n i + b i) →
    (∀ i < m, 0 ≤ f i) → (∑ i ∈ range m, f i) ≤ R →
    (∀ i < m, (n i : ℝ)*a i ≤ 4*R) →
    (∀ i < m, h i ≤ 2 * f i + 2*b i*a i) →
    ∑ i ∈ range (m+1), min 1 (h i) ≤ 1 + 2*R + (2+24*R)*Real.log (n m+1:ℝ)

theorem stale_sum : stale_sum_stmt := by
  intro m n b h f a R hR h₀ hstep hf hsum ha hh
  have ht (i : ℕ) (hi : i ∈ range m) :
      min 1 (h i) ≤ 2*f i + (2+24*R)*(Real.log (n (i+1)+1:ℝ) - Real.log (n i+1:ℝ)) := by
    have hi' := mem_range.mp hi
    rw [hstep i hi', Nat.cast_add]
    exact stale_charge (n i) (b i) hR (hf i hi') (ha i hi') (hh i hi')
  have hs := sum_le_sum ht
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_sub (fun i => Real.log (n i+1:ℝ)),
    h₀, Nat.cast_zero, zero_add, Real.log_one, sub_zero] at hs
  rw [sum_range_succ]
  linarith [min_le_left (1:ℝ) (h m)]

def capped_rows_stmt : Prop :=
  ∀ {C : Type} [Fintype C] (h : C → ℝ), (∀ i, 0 ≤ h i) →
    min 1 (∑ i, h i) ≤ ∑ i, min 1 (h i)

theorem capped_rows : capped_rows_stmt := by
  intro C _ h hn
  by_cases he : ∀ i, h i ≤ 1
  · simp_rw [fun i => min_eq_right (he i)]
    exact min_le_right _ _
  push Not at he
  obtain ⟨i,hi⟩ := he
  have ht := single_le_sum (f := fun j => min 1 (h j))
    (fun j _ => le_min (by norm_num) (hn j)) (mem_univ i)
  dsimp only at ht
  rw [min_eq_left hi.le] at ht
  exact (min_le_left _ _).trans ht

/- A one-sided split potential, including branches of zero mass. -/
def gap (x y : ℝ) : ℝ := (√x - √y)^2
def guardCost (x y : ℝ) : ℝ := y - 2*x + (max 0 (2*√x - √y))^2

def guard_range_stmt : Prop :=
  ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
    gap x y ≤ guardCost x y ∧ guardCost x y ≤ 2*gap x y ∧ x+y ≤ guardCost x y + 3*x

theorem guard_range : guard_range_stmt := by
  intro x y hx hy
  have h₁ := Real.sq_sqrt hx
  have h₂ := Real.sq_sqrt hy
  have h₃ := Real.sqrt_nonneg x
  unfold gap guardCost
  rcases le_total 0 (2*√x-√y) with h|h
  · rw [max_eq_right h]
    exact ⟨by nlinarith [sq_nonneg (√x-√y)], by nlinarith, by nlinarith [sq_nonneg (2*√x-√y)]⟩
  rw [max_eq_left h]
  exact ⟨by nlinarith, by nlinarith [sq_nonneg (2*√x-√y)], by nlinarith⟩

def root_high_stmt : Prop :=
  ∀ {x y p q : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ p → 0 ≤ q → 2*√x ≤ √y →
    guardCost (x*p) (y*q) ≤ y*q - 2*(x*p) + 4*x*gap p q

theorem root_high : root_high_stmt := by
  intro x y p q hx hy hp hq h
  have ht : max 0 (2 * (√x * √p) - √y * √q) ≤ 2*√x*|√p-√q| := by
    refine max_le (by positivity) ?_
    have hn := mul_le_mul_of_nonneg_left (le_abs_self (√p-√q))
      (show 0 ≤ 2*√x by positivity)
    nlinarith only [hn, mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg q)]
  unfold guardCost gap
  rw [Real.sqrt_mul hx, Real.sqrt_mul hy]
  have hs := pow_le_pow_left₀ (le_max_left _ _) ht 2
  rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hx] at hs
  linarith

def gap_identity_stmt : Prop :=
  ∀ {x y p q : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ p → 0 ≤ q →
    gap (x*p) (y*q) = x*p + y*q - 2 * (√x * √y) * (√p * √q)

theorem gap_identity : gap_identity_stmt := by
  intro x y p q hx hy hp hq
  unfold gap
  rw [sub_sq, Real.sq_sqrt (mul_nonneg hx hp), Real.sq_sqrt (mul_nonneg hy hq),
    Real.sqrt_mul hx, Real.sqrt_mul hy]
  ring

def split_gap_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {x y : ℝ} {p q : S → ℝ},
    0 ≤ x → 0 ≤ y → law p → law q →
    (∑ i, gap (x*p i) (y*q i)) = gap x y + √x*√y*hel p q

theorem split_gap : split_gap_stmt := by
  intro S _ x y p q hx hy hp hq
  simp_rw [fun i => gap_identity hx hy (hp.1 i) (hq.1 i)]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hp.2, hq.2,
    aff_eq hp hq]
  unfold gap aff
  rw [sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  ring

def guard_split_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {x y : ℝ} {p q : S → ℝ},
    0 ≤ x → 0 ≤ y → law p → law q →
    (∑ i, guardCost (x*p i) (y*q i)) ≤ guardCost x y + 4*x*hel p q

theorem guard_split : guard_split_stmt := by
  intro S _ x y p q hx hy hp hq
  rcases le_total (√y) (2*√x) with h|h
  · have he : guardCost x y = 2*gap x y := by
      unfold guardCost gap
      rw [max_eq_right (sub_nonneg.mpr h)]
      nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
    refine (sum_le_sum (s := univ) (fun i _ =>
      (guard_range (mul_nonneg hx (hp.1 i)) (mul_nonneg hy (hq.1 i))).2.1)).trans ?_
    rw [← mul_sum, split_gap hx hy hp hq, he]
    have hh : √x*√y ≤ 2*x := by
      nlinarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg x), Real.sq_sqrt hx]
    linarith [mul_le_mul_of_nonneg_right hh (hel_pos p q)]
  · refine (sum_le_sum (s := univ) (fun i _ => root_high hx hy (hp.1 i) (hq.1 i) h)).trans ?_
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
      hp.2, hq.2, mul_one, mul_one]
    unfold guardCost hel gap
    rw [max_eq_left (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0), add_zero]

inductive History (S : Type) [Fintype S] where
  | leaf
  | fork (p q : S → ℝ) (hp : law p) (hq : law q) (next : S → History S)

def pathSum {S : Type} [Fintype S] (f : ℝ → ℝ → ℝ → ℝ) :
    History S → ℝ → ℝ → ℝ → ℝ
  | .leaf, x, y, c => f x y c
  | .fork p q _ _ next, x, y, c =>
    ∑ i, pathSum f (next i) (x * p i) (y * q i) (c + hel p q)

def divergence {S : Type} [Fintype S] (t : History S) (x y c : ℝ) : ℝ :=
  pathSum (fun a b _ => gap a b) t x y c

def capped {S : Type} [Fintype S] (t : History S) (x y c : ℝ) : ℝ :=
  pathSum (fun a _ z => a * min 1 z) t x y c

def uncapped {S : Type} [Fintype S] (t : History S) (x y c : ℝ) : ℝ :=
  pathSum (fun a _ z => a * z) t x y c

def exhausted_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (t : History S) (x y c : ℝ), 1 ≤ c → capped t x y c = x

theorem exhausted : exhausted_stmt := by
  intro S _ t
  induction t with
  | leaf =>
    intro x y c hc
    simp [capped, pathSum, min_eq_left hc]
  | fork p q hp hq next ih =>
    intro x y c hc
    unfold capped
    rw [pathSum]
    have he (i : S) := ih i (x*p i) (y*q i) (c+hel p q) (by linarith [hel_pos p q])
    unfold capped at he
    simp_rw [he]
    rw [← mul_sum, hp.2, mul_one]

def full_mass_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (t : History S) {x y : ℝ} (c : ℝ), 0 ≤ x → 0 ≤ y →
    divergence t x y c ≤ x+y

theorem full_mass : full_mass_stmt := by
  intro S _ t
  induction t with
  | leaf =>
    intro x y c hx hy
    unfold divergence
    rw [pathSum]
    unfold gap
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y]
  | fork p q hp hq next ih =>
    intro x y c hx hy
    unfold divergence
    rw [pathSum]
    refine (sum_le_sum (s := univ) (fun i _ => ih i (c+hel p q) (mul_nonneg hx (hp.1 i))
      (mul_nonneg hy (hq.1 i)))).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2, hq.2, mul_one, mul_one]

def uncapped_tree_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (t : History S) {x y : ℝ} (c : ℝ), 0 ≤ x → 0 ≤ y →
    divergence t x y c ≤ guardCost x y + 4 * uncapped t x y c - 4*x*c

theorem uncapped_tree : uncapped_tree_stmt := by
  intro S _ t
  induction t with
  | leaf =>
    intro x y c hx hy
    unfold divergence uncapped
    rw [pathSum, pathSum]
    linarith [(guard_range hx hy).1]
  | fork p q hp hq next ih =>
    intro x y c hx hy
    have h := sum_le_sum (s := univ) (fun i _ => ih i (c+hel p q) (mul_nonneg hx (hp.1 i))
      (mul_nonneg hy (hq.1 i)))
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum, ← mul_sum,
      hp.2, mul_one] at h
    unfold divergence uncapped at *
    rw [pathSum, pathSum]
    linarith [guard_split hx hy hp hq]

def capped_tree_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (t : History S) {x y c : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ c →
    divergence t x y c ≤ guardCost x y + 7 * capped t x y c - 4*x*min 1 c

theorem capped_tree : capped_tree_stmt := by
  intro S _ t
  induction t with
  | leaf =>
    intro x y c hx hy hc
    unfold divergence capped
    rw [pathSum, pathSum]
    have h := mul_nonneg hx (le_min (show (0:ℝ) ≤ 1 by norm_num) hc)
    linarith [(guard_range hx hy).1]
  | fork p q hp hq next ih =>
    intro x y c hx hy hc
    rcases le_total 1 (c + hel p q) with h|h
    · refine (full_mass _ c hx hy).trans ?_
      have ht : capped (.fork p q hp hq next) x y c = x := by
        unfold capped
        rw [pathSum]
        have he (i : S) := exhausted (next i) (x*p i) (y*q i) _ h
        unfold capped at he
        simp_rw [he]
        rw [← mul_sum, hp.2, mul_one]
      rw [ht]
      linarith [(guard_range hx hy).2.2, mul_le_of_le_one_right hx (min_le_left (1:ℝ) c)]
    · have ht := sum_le_sum (s := univ) (fun i _ => ih i (mul_nonneg hx (hp.1 i))
        (mul_nonneg hy (hq.1 i)) (add_nonneg hc (hel_pos p q)))
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum, ← mul_sum,
        hp.2, mul_one, min_eq_right h] at ht
      unfold divergence capped at *
      rw [pathSum, pathSum, min_eq_right (show c ≤ 1 by linarith [hel_pos p q])]
      linarith [guard_split hx hy hp hq]

def adaptive_hellinger_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (t : History S),
    divergence t 1 1 0 ≤ 4 * uncapped t 1 1 0 ∧
    divergence t 1 1 0 ≤ 7 * capped t 1 1 0

theorem adaptive_hellinger : adaptive_hellinger_stmt := by
  intro S _ t
  have hz : guardCost 1 1 = 0 := by norm_num [guardCost, max_def]
  have h := uncapped_tree t 0 (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1)
  have h' := capped_tree t (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1) (le_refl 0)
  simp only [hz, zero_add, min_eq_right zero_le_one, mul_zero, sub_zero] at h h'
  exact ⟨h, h'⟩

def mass_separation_stmt : Prop :=
  ∀ {x y : ℝ} (a : ℝ), 0 ≤ x → 0 ≤ y →
    2*a*|x-y| ≤ gap x y + 2*a^2*(x+y)

theorem mass_separation : mass_separation_stmt := by
  intro x y a hx hy
  have he : x-y = (√x-√y)*(√x+√y) := by
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √x+√y)]
  have ht := sq_nonneg (|√x-√y| - a*(√x+√y))
  rw [sub_sq, sq_abs, mul_pow] at ht
  have hh : (√x+√y)^2 ≤ 2*(x+y) := by
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, sq_nonneg (√x-√y)]
  unfold gap
  linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg a)]

def path_tax_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (t : History S) {x y : ℝ} (a c : ℝ), 0 ≤ x → 0 ≤ y →
    2*a*pathSum (fun u v _ => |u-v|) t x y c ≤ divergence t x y c + 2*a^2*(x+y)

theorem path_tax : path_tax_stmt := by
  intro S _ t
  induction t with
  | leaf =>
    intro x y a c hx hy
    exact mass_separation a hx hy
  | fork p q hp hq next ih =>
    intro x y a c hx hy
    have ht := sum_le_sum (s := univ) (fun i _ => ih i a (c+hel p q)
      (mul_nonneg hx (hp.1 i)) (mul_nonneg hy (hq.1 i)))
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
      hp.2, hq.2, mul_one, mul_one] at ht
    unfold divergence at *
    rw [pathSum, pathSum]
    exact ht

def trajectory_variation_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (t : History S),
    (pathSum (fun u v _ => |u-v|) t 1 1 0 / 2)^2 ≤ 7*capped t 1 1 0

theorem trajectory_variation : trajectory_variation_stmt := by
  intro S _ t
  have h := path_tax t (pathSum (fun u v _ => |u-v|) t 1 1 0 / 4) 0
    (show (0:ℝ) ≤ 1 by norm_num) (show (0:ℝ) ≤ 1 by norm_num)
  nlinarith only [h, (adaptive_hellinger t).2]

def summed_optimism_stmt : Prop :=
  ∀ {K : Type} [Fintype K] (e r t d : K → ℝ) {H A : ℝ}, 0 ≤ H →
    (∀ k, r k ≤ e k + H*t k) → (∀ k, (t k)^2 ≤ 7*d k) →
    (∑ k, e k) ≤ 1 → (∑ k, d k) ≤ A →
    (∑ k, r k) ≤ 1 + H * √(7 * Fintype.card K * A)

theorem summed_optimism : summed_optimism_stmt := by
  intro K _ e r t d H A hH hr ht he hd
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) t
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hc
  have hs := sum_le_sum (s := univ) (fun k _ => ht k)
  rw [← mul_sum] at hs
  have hu : (∑ i, t i)^2 ≤ 7 * Fintype.card K * A := by
    refine hc.trans ((mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) (Fintype.card K))]
  have hv := Real.sqrt_le_sqrt hu
  rw [Real.sqrt_sq_eq_abs] at hv
  refine (sum_le_sum (s := univ) (fun k _ => hr k)).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add he (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hv) hH)

/- Prediction before one categorical draw. The index may itself be a
context-coordinate pair. Boolean values encode the two signs. -/
def biased (e : ℝ) (b y : Bool) : ℝ := if b = y then (1+e)/2 else (1-e)/2

def signal {I : Type} [Fintype I] (e : ℝ) (θ : I → Bool) (s : I × Bool) : ℝ :=
  biased e (θ s.1) s.2 / Fintype.card I

def biased_law_stmt : Prop := ∀ {e : ℝ}, 0 ≤ e → e ≤ 1 → ∀ b, law (biased e b)

theorem biased_law : biased_law_stmt := by
  intro e he he' b
  constructor
  · intro i
    unfold biased
    split <;> linarith
  · rw [Fintype.sum_bool]
    cases b <;> simp [biased] <;> ring

def signal_law_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] {e : ℝ}, 0 ≤ e → e ≤ 1 →
    ∀ θ : I → Bool, law (signal e θ)

theorem signal_law : signal_law_stmt := by
  intro I _ _ e he he' θ
  constructor
  · exact fun i => div_nonneg ((biased_law he he' _).1 _) (Nat.cast_nonneg _)
  · change (∑ s, signal e θ s) = 1
    rw [Fintype.sum_prod_type]
    unfold signal
    simp_rw [← Finset.sum_div, fun i => (biased_law he he' (θ i)).2]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    have hc : (Fintype.card I : ℝ) ≠ 0 := by positivity
    field_simp

def score {I : Type} [Fintype I] (e : ℝ) (θ B : I → Bool) : ℝ :=
  avg (signal e θ) (fun s => if B s.1 = s.2 then 1 else 0)

def loss_identity_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (e : ℝ) (θ B : I → Bool),
    score e θ θ - score e θ B =
      ((univ.filter (fun i => θ i ≠ B i)).card : ℝ) * (e / Fintype.card I)

theorem loss_identity : loss_identity_stmt := by
  intro I _ e θ B
  have he (g : I → Bool) : score e θ g = ∑ i, biased e (θ i) (g i) / Fintype.card I := by
    unfold score avg
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    simp [signal]
  rw [he θ, he B, ← sum_sub_distrib, ← Finset.sum_boole, sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases hi : θ i = B i
  · simp [hi]
  simp [biased, hi, ← sub_div]

def gap_coin_stmt : Prop :=
  ∀ {e : ℝ}, 0 ≤ e → e ≤ 1 → ∀ b y, gap (biased e b y) (biased e (!b) y) ≤ e^2

theorem gap_coin : gap_coin_stmt := by
  intro e he he' b y
  let a := biased e b y
  let c := biased e (!b) y
  have ha : 0 ≤ a := (biased_law he he' b).1 y
  have hc : 0 ≤ c := (biased_law he he' (!b)).1 y
  have hs : a+c = 1 ∧ (a-c)^2=e^2 := by
    unfold a c
    cases b <;> cases y <;> norm_num [biased] <;> constructor <;> ring
  have hid : a-c=(√a-√c)*(√a+√c) := by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hc]
  have hsum : 1 ≤ (√a+√c)^2 := by
    nlinarith [hs.1, Real.sq_sqrt ha, Real.sq_sqrt hc, Real.sqrt_nonneg a, Real.sqrt_nonneg c]
  change (√a-√c)^2 ≤ e^2
  rw [← hs.2, hid, mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) hsum

def flip {I : Type} (i : I) (θ : I → Bool) (j : I) : Bool :=
  if j = i then !(θ j) else θ j

lemma flipping {I : Type} (i : I) (θ : I → Bool) : flip i (flip i θ) = θ := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

def bitSwap {I : Type} (i : I) : (I → Bool) ≃ (I → Bool) :=
  ⟨flip i, flip i, flipping i, flipping i⟩

def signal_distance_stmt : Prop :=
  ∀ {I : Type} [Fintype I] {e : ℝ}, 0 ≤ e → e ≤ 1 →
    ∀ (θ : I → Bool) (i : I),
      hel (signal e θ) (signal e (flip i θ)) ≤ 2*e^2 / Fintype.card I

theorem signal_distance : signal_distance_stmt := by
  intro I _ e he he' θ i
  have hv (y : Bool) :
      gap (signal e θ (i,y)) (signal e (flip i θ) (i,y)) ≤ e^2 / Fintype.card I := by
    simp only [signal, flip, if_true, gap]
    rw [Real.sqrt_div ((biased_law he he' _).1 _), Real.sqrt_div ((biased_law he he' _).1 _),
      ← sub_div, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (gap_coin he he' _ _) (Nat.cast_nonneg _)
  change (∑ z, gap (signal e θ z) (signal e (flip i θ) z)) ≤ _
  rw [Fintype.sum_prod_type, sum_eq_single i]
  · rw [Fintype.sum_bool]
    rw [mul_div_assoc, two_mul]
    exact add_le_add (hv true) (hv false)
  · intro j _ hj
    simp [signal, flip, hj, gap]
  · simp

def sample {I : Type} [Fintype I] (K : Type) [Fintype K] (e : ℝ) (θ : I → Bool) :
    (K → I × Bool) → ℝ := prodRow (fun _ => signal e θ)

def sample_distance_stmt : Prop :=
  ∀ {I K : Type} [Fintype I] [Fintype K] [Nonempty I] {e : ℝ}, 0 ≤ e → e ≤ 1 →
    64 * Fintype.card K * e^2 ≤ (Fintype.card I : ℝ) →
    ∀ (θ : I → Bool) (i : I), tax (sample K e θ) (sample K e (flip i θ)) ≤ 1/2

theorem sample_distance : sample_distance_stmt := by
  intro I K _ _ _ e he he' ht θ i
  have hp (_ : K) := signal_law he he' θ
  have hq (_ : K) := signal_law he he' (flip i θ)
  have hu := (hellinger_product hp hq).trans
    (sum_le_sum (s := univ) (fun _ _ => signal_distance he he' θ i))
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc] at hu
  have hh : (Fintype.card K : ℝ) * (2 * e^2) / Fintype.card I ≤ 1/16 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card I)]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  have hl := Real.sqrt_le_iff.mpr
    (And.intro (by norm_num : (0:ℝ) ≤ 1/4) ((hu.trans hh).trans (by norm_num)))
  refine (variation (independent hp) (independent hq)).trans ?_
  linarith

def mistaken (b : Bool) (t : ℝ) : ℝ := if b then 1-t else t

def testing_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p q f : S → ℝ}, law p → (∀ i, 0 ≤ f i ∧ f i ≤ 1) →
    ∀ b : Bool, 1 - tax p q ≤
      avg p (fun i => mistaken b (f i)) + avg q (fun i => mistaken (!b) (f i))

theorem testing : testing_stmt := by
  intro S _ p q f hp hf b
  unfold avg tax
  rw [← hp.2, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have ht : 0 ≤ mistaken (!b) (f i) ∧ mistaken (!b) (f i) ≤ 1 := by
    cases b <;> simp [mistaken] <;> constructor <;> linarith [(hf i).1, (hf i).2]
  have he : mistaken b (f i) + mistaken (!b) (f i) = 1 := by
    cases b <;> simp [mistaken]
  have h := (mul_le_mul_of_nonneg_right (le_abs_self (p i - q i)) ht.1).trans
    (mul_le_of_le_one_right (abs_nonneg _) ht.2)
  linarith [congrArg (fun t => p i * t) he]

def errorRate {I K : Type} [Fintype I] [Fintype K]
    (e : ℝ) (θ : I → Bool) (i : I) (f : (K → I × Bool) → ℝ) : ℝ :=
  avg (sample K e θ) (fun z => mistaken (θ i) (f z))

def sign_pair_stmt : Prop :=
  ∀ {I K : Type} [Fintype I] [Fintype K] [Nonempty I] {e : ℝ}, 0 ≤ e → e ≤ 1 →
    64 * Fintype.card K * e^2 ≤ (Fintype.card I : ℝ) →
    ∀ (θ : I → Bool) (i : I) (f : (K → I × Bool) → ℝ), (∀ z, 0 ≤ f z ∧ f z ≤ 1) →
    1/2 ≤ errorRate e θ i f + errorRate e (flip i θ) i f

theorem sign_pair : sign_pair_stmt := by
  intro I K _ _ _ e he he' ht θ i f hf
  have hp : law (sample K e θ) := independent (fun _ => signal_law he he' θ)
  have hs := testing (q := sample K e (flip i θ)) hp hf (θ i)
  have hj : flip i θ i = !(θ i) := by simp [flip]
  unfold errorRate
  rw [hj]
  exact le_trans (by linarith [sample_distance (K := K) he he' ht θ i]) hs

def sign_average_stmt : Prop :=
  ∀ {I K : Type} [Fintype I] [Fintype K] [Nonempty I] {e : ℝ}, 0 ≤ e → e ≤ 1 →
    64 * Fintype.card K * e^2 ≤ (Fintype.card I : ℝ) →
    ∀ (i : I) (f : (K → I × Bool) → ℝ), (∀ z, 0 ≤ f z ∧ f z ≤ 1) →
    (∑ _ : I → Bool, (1:ℝ)/4) ≤ ∑ θ, errorRate e θ i f

theorem sign_average : sign_average_stmt := by
  intro I K _ _ _ e he he' ht i f hf
  have hp := sum_le_sum (s := univ)
    (fun θ _ => sign_pair he he' ht θ i f hf)
  have hs : (∑ θ, errorRate e (flip i θ) i f) = ∑ θ, errorRate e θ i f :=
    Equiv.sum_comp (bitSwap i) (fun θ => errorRate e θ i f)
  rw [sum_add_distrib, hs, sum_const, nsmul_eq_mul] at hp
  rw [sum_const, nsmul_eq_mul]
  linarith

def predicted_loss {I K : Type} [Fintype I] [Fintype K]
    (e : ℝ) (θ : I → Bool) (f : K → I → (K → I × Bool) → ℝ) : ℝ :=
  ∑ k, ∑ i, errorRate e θ i (f k i)

def one_hard_table_stmt : Prop :=
  ∀ {I K : Type} [Fintype I] [Fintype K] [Nonempty I] {e : ℝ}, 0 ≤ e → e ≤ 1 →
    64 * Fintype.card K * e^2 ≤ (Fintype.card I : ℝ) →
    ∀ (f : K → I → (K → I × Bool) → ℝ), (∀ k i z, 0 ≤ f k i z ∧ f k i z ≤ 1) →
    ∃ θ, (Fintype.card K : ℝ) * Fintype.card I / 4 ≤ predicted_loss e θ f

theorem one_hard_table : one_hard_table_stmt := by
  intro I K _ _ _ e he he' ht f hf
  have hh (k : K) (i : I) := sign_average he he' ht i (f k i) (hf k i)
  have hs := sum_le_sum (s := univ) fun k _ =>
    sum_le_sum (s := univ) fun i _ => hh k i
  have heq (g : K → I → (I → Bool) → ℝ) :
      (∑ k, ∑ i, ∑ θ, g k i θ) = ∑ θ, ∑ k, ∑ i, g k i θ := by
    simp_rw [fun k => sum_comm (f := fun i θ => g k i θ) (s := univ) (t := univ)]
    rw [sum_comm]
  rw [heq (fun _ _ _ => 1/4), heq (fun k i θ => errorRate e θ i (f k i))] at hs
  have he₁ : (∑ _ : K, ∑ _ : I, (1:ℝ)/4) =
      (Fintype.card K : ℝ) * Fintype.card I / 4 := by simp; ring
  simp_rw [he₁] at hs
  obtain ⟨θ,_,hθ⟩ := exists_le_of_sum_le univ_nonempty hs
  exact ⟨θ,hθ⟩

def gapSize (d k : ℝ) : ℝ := min 1 (√(d/k)) / 8

def gap_size_stmt : Prop :=
  ∀ {d k : ℝ}, 0 < d → 0 < k →
    0 ≤ gapSize d k ∧ gapSize d k ≤ 1/8 ∧
    64*k*(gapSize d k)^2 ≤ d ∧ k*gapSize d k = min k (√(d*k))/8

theorem gap_size : gap_size_stmt := by
  intro d k hd hk
  let z := min 1 (√(d/k))
  have hz : 0 ≤ z := le_min (by norm_num) (Real.sqrt_nonneg _)
  have hu : z ≤ 1 := min_le_left _ _
  have ht := pow_le_pow_left₀ hz (show z ≤ √(d/k) from min_le_right _ _) 2
  rw [Real.sq_sqrt (by positivity), le_div_iff₀ hk] at ht
  change 0 ≤ z/8 ∧ z/8 ≤ 1/8 ∧ 64*k*(z/8)^2 ≤ d ∧ k*(z/8) = _
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have he : k * √(d/k) = √(d*k) := by
    rw [← Real.sqrt_sq hk.le, ← Real.sqrt_mul (sq_nonneg _)]
    rw [Real.sqrt_sq hk.le]
    congr 1
    field_simp
  unfold z
  rw [← mul_div_assoc, mul_min_of_nonneg _ _ hk.le, mul_one, he]

def prediction_lower_stmt : Prop :=
  ∀ {I K : Type} [Fintype I] [Fintype K] [Nonempty I] [Nonempty K]
    (f : K → I → (K → I × Bool) → ℝ) {M : ℝ}, 0 ≤ M →
    (∀ k i z, 0 ≤ f k i z ∧ f k i z ≤ 1) →
    let d := (Fintype.card I : ℝ)
    let k := (Fintype.card K : ℝ)
    let e := gapSize d k
    ∃ θ, M * min k (√(d*k)) / 32 ≤ M * e / d * predicted_loss e θ f

theorem prediction_lower : prediction_lower_stmt := by
  intro I K _ _ _ _ f M hM hf d k e
  have hd : 0 < d := by unfold d; positivity
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨he,he',h₁,h₂⟩ := gap_size hd hk
  obtain ⟨θ,hθ⟩ := one_hard_table he (by linarith) h₁ f hf
  refine ⟨θ, le_trans ?_ (mul_le_mul_of_nonneg_left hθ (by positivity : 0 ≤ M*e/d))⟩
  change M * min k (√(d*k)) / 32 ≤ M*e/d*(k*d/4)
  rw [show M*e/d*(k*d/4) = M*(k*e)/4 by field_simp]
  unfold e
  rw [h₂]
  exact le_of_eq (by ring)

/- Clocked acyclic constructions. Each link reads a preceding layer. -/
def delay {A : Type} (z : A) (x : ℕ → A) : ℕ → ℕ → A
  | 0, t => x t
  | _+1, 0 => z
  | n+1, t+1 => delay z x n t

def shift_stmt : Prop :=
  ∀ {A : Type} (z : A) (x : ℕ → A) (s t : ℕ),
    delay z x s t = if s ≤ t then x (t-s) else z

theorem shift : shift_stmt := by
  intro A z x s
  induction s with
  | zero => intro t; simp [delay]
  | succ s ih =>
    intro t
    cases t with
    | zero => simp [delay]
    | succ t => simp [delay, ih]

def fixed_taps_stmt : Prop :=
  ∀ {A : Type} (z : A) (x : ℕ → A) (r b : ℕ), b < r →
    ∀ j, 1 ≤ j → j ≤ b → 1 ≤ r-j ∧ r-j ≤ r ∧ delay z x (r-j) r = x j

theorem fixed_taps : fixed_taps_stmt := by
  intro A z x r b h j h₁ h₂
  rw [shift, if_pos (by omega : r-j ≤ r), show r-(r-j) = j by omega]
  exact ⟨by omega, by omega, rfl⟩

def clock_gate_stmt : Prop :=
  ∀ (r M t : ℕ),
    (∃ i < M, delay false (fun s => decide (s = r)) i t = true) ↔ r ≤ t ∧ t < r+M

theorem clock_gate : clock_gate_stmt := by
  intro r M t
  constructor
  · rintro ⟨i,hi,he⟩
    rw [shift] at he
    split at he
    · have ht := of_decide_eq_true he
      omega
    · contradiction
  · rintro ⟨h₁,h₂⟩
    refine ⟨t-r, by omega, ?_⟩
    rw [shift, if_pos (by omega : t-r ≤ t)]
    exact decide_eq_true (by omega)

def reward_timing_stmt : Prop :=
  ∀ (b k p H M : ℕ), p ≤ k → b ≤ 2^k → H = 16*(b+k+6) → M = 2^((H/4).log2) →
    let L := b+2
    let f := L+p+1
    let r := f+1+k
    b < f+1 ∧ f+1 ≤ r ∧ H/8 ≤ M ∧ M ≤ H/4 ∧
      r + b.log2 + M.log2 + M < H

theorem reward_timing : reward_timing_stmt := by
  intro b k p H M hp hb hH hM L f r
  have hu : M ≤ H/4 := by rw [hM]; exact Nat.log2_self_le (by omega)
  have hl : H/4 < 2*M := by
    rw [hM, mul_comm, ← pow_succ]
    exact (Nat.log2_lt (by omega : H/4 ≠ 0)).mp (by omega)
  have ht := Nat.log2_le_self b
  have hm := Nat.log2_le_self M
  unfold r f L
  omega

def gate {I A : Type} (selected : I) (v : A) (pulse : Bool) (i : I) : Option A :=
  if pulse = true ∧ i = selected then some v else none

def unique_draw_stmt : Prop :=
  ∀ {I A : Type} (selected : I) (v : A) (r : ℕ),
    ∀ t i, gate selected v (decide (t = r)) i ≠ none ↔ t = r ∧ i = selected

theorem unique_draw : unique_draw_stmt := by
  intro I A selected v r t i
  simp [gate]

abbrev Hidden (I A : Type) [Fintype I] (m : ℕ) :=
  (t : ↥(univ.powersetCard m : Finset (Finset I))) × (↥t.val → A)

def hidden_count_stmt : Prop :=
  ∀ (I A : Type) [Fintype I] [Fintype A] (m : ℕ),
    Fintype.card (Hidden I A m) = (Fintype.card I).choose m * Fintype.card A ^ m

theorem hidden_count : hidden_count_stmt := by
  intro I A _ _ m
  unfold Hidden
  rw [Fintype.card_sigma]
  have hc (t : ↥(univ.powersetCard m : Finset (Finset I))) :
      Fintype.card (↥t.val → A) = Fintype.card A ^ m := by
    rw [Fintype.card_fun, Fintype.card_coe, (mem_powersetCard.mp t.property).2]
  simp_rw [hc]
  simp [card_powersetCard]

def active {I A : Type} [Fintype I] (x : I → Option A) := univ.filter fun i => x i ≠ none
def matchesWord {I A : Type} [Fintype I] {m : ℕ} (x : I → Option A) (k : Hidden I A m) :=
  ∀ i : ↥k.1.val, x i.val = some (k.2 i)

def target_scope_stmt : Prop :=
  ∀ {I A : Type} [Fintype I] {m : ℕ} (x : I → Option A) (k : Hidden I A m),
    (active x).card ≤ m → matchesWord x k → k.1.val = active x

theorem target_scope : target_scope_stmt := by
  intro I A _ m x k hx hk
  refine eq_of_subset_of_card_le ?_ (hx.trans (mem_powersetCard.mp k.1.property).2.ge)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, by rw [hk ⟨i,hi⟩]; simp⟩

def masked_uniqueness_stmt : Prop :=
  ∀ {I A : Type} [Fintype I] {m : ℕ} (x : I → Option A), (active x).card ≤ m →
    ∀ a b : Hidden I A m, matchesWord x a → matchesWord x b → a = b

theorem masked_uniqueness : masked_uniqueness_stmt := by
  rintro I A _ m x hx ⟨t,v⟩ ⟨u,w⟩ hv hw
  have he : t = u := Subtype.ext ((target_scope x ⟨t,v⟩ hx hv).trans
    (target_scope x ⟨u,w⟩ hx hw).symm)
  subst u
  have hf : v = w := funext fun i => Option.some.inj ((hv i).symm.trans (hw i))
  rw [hf]

def mask {I A : Type} [Fintype I] (x : I → Option A) (m : ℕ) (enable : Bool) : I → Option A :=
  if enable = true ∧ (active x).card = m then x else fun _ => none

def validity_mask_stmt : Prop :=
  ∀ {I A : Type} [Fintype I] {m : ℕ}, 0 < m → ∀ x : I → Option A, ∀ b (k : Hidden I A m),
    matchesWord (mask x m b) k ↔ b = true ∧ (active x).card = m ∧ matchesWord x k

theorem validity_mask : validity_mask_stmt := by
  intro I A _ m hm x b k
  unfold mask
  split
  next h => simp [h.1,h.2]
  next h =>
    have hpos : 0 < k.1.val.card := by rw [(mem_powersetCard.mp k.1.property).2]; exact hm
    obtain ⟨i,hi⟩ := card_pos.mp hpos
    constructor
    · intro hh
      exact False.elim (Option.noConfusion (hh ⟨i,hi⟩))
    · rintro ⟨hb,hc,_⟩
      exact (h ⟨hb,hc⟩).elim

def fair_divergence_stmt : Prop :=
  ∀ {e : ℝ}, 0 ≤ e → e ≤ 1/4 →
    -Real.log (1-4*e^2)/2 ≤ 4*e^2

theorem fair_divergence : fair_divergence_stmt := by
  intro e he hh
  have ht : 0 ≤ 4*e^2 := by positivity
  have hu : 4*e^2 ≤ 1/2 := by nlinarith
  have h := log_tolerance (p := 1) (q := 1-4*e^2) (by norm_num) ht hu (by linarith)
  rw [one_div, Real.log_inv] at h
  linarith

def average_test_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (a b n : I → ℝ) {K e : ℝ}, (2:ℝ) ≤ Fintype.card I →
    (∑ i, a i) ≤ 1 → (∀ i, 0 ≤ n i) → (∑ i, n i) ≤ K →
    64*K*e^2 ≤ (Fintype.card I : ℝ) →
    (∀ i, b i ≤ a i + √(2*e^2*n i)) →
    (∑ i, b i) ≤ 3 * Fintype.card I / 4

theorem average_test : average_test_stmt := by
  intro I _ a b n K e hd ha hn hK he hb
  let f := fun i => √(2*e^2*n i)
  have ht := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) f
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at ht
  have hf (i : I) : f i ^ 2 = 2*e^2*n i :=
    Real.sq_sqrt (mul_nonneg (by positivity) (hn i))
  simp_rw [hf] at ht
  rw [← mul_sum] at ht
  have hlim : 2*e^2*(∑ i, n i) ≤ Fintype.card I / 16 := by
    nlinarith only [mul_le_mul_of_nonneg_left hK (sq_nonneg e), he, hd]
  have hu : ∑ i, f i ≤ Fintype.card I / 4 := by
    have he' := ht.trans (mul_le_mul_of_nonneg_left hlim (Nat.cast_nonneg _))
    nlinarith
  have hs := sum_le_sum (s := univ) (fun i _ => hb i)
  rw [sum_add_distrib] at hs
  change (∑ i, b i) ≤ (∑ i, a i) + ∑ i, f i at hs
  linarith

def hidden_search_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (a b n : I → ℝ) {K M : ℝ},
    0 < K → 0 ≤ M → (2:ℝ) ≤ Fintype.card I →
    (∑ i, a i) ≤ 1 → (∀ i, 0 ≤ n i) → (∑ i, n i) ≤ K →
    let d := (Fintype.card I : ℝ)
    let e := gapSize d K
    (∀ i, b i ≤ a i + √(2*e^2*n i)) →
    ∃ i, M * min K (√(d*K)) / 32 ≤ M * K * e * (1 - b i)

theorem hidden_search : hidden_search_stmt := by
  intro I _ _ a b n K M hk hm hd ha hn hK d e hb
  obtain ⟨he,_,ht,hg⟩ := gap_size (lt_of_lt_of_le (by norm_num) hd) hk
  have h := average_test a b n hd ha hn hK ht hb
  have hs : (∑ i, b i) ≤ ∑ _ : I, (3:ℝ)/4 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    linarith
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty hs
  refine ⟨i, le_trans ?_ (mul_le_mul_of_nonneg_left (show 1/4 ≤ 1-b i by linarith)
    (mul_nonneg (mul_nonneg hm hk.le) he))⟩
  rw [mul_assoc M K, hg]
  exact le_of_eq (by unfold d; ring)

def adaptation_count_stmt : Prop :=
  ∀ {a b n D : ℝ}, 0 ≤ D → 0 ≤ n → a ≤ 1/4 → 3/4 ≤ b →
    b ≤ a + √(8*D^2*n) → 1 ≤ 32*D^2*n

theorem adaptation_count : adaptation_count_stmt := by
  intro a b n D _ hn ha hb h
  have ht : 1/2 ≤ √(8*D^2*n) := by linarith
  have hu := pow_le_pow_left₀ (by norm_num) ht 2
  rw [Real.sq_sqrt (by positivity)] at hu
  linarith

def few_large_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (a : I → ℝ), (∀ i, 0 ≤ a i) → (∑ i, a i) ≤ 1 →
    (univ.filter (fun i => 1/4 < a i)).card ≤ 3

theorem few_large : few_large_stmt := by
  intro I _ a h hsum
  let s := univ.filter fun i => 1/4 < a i
  by_contra! ht
  change 3 < s.card at ht
  have hn : s.Nonempty := card_pos.mp (by omega)
  have hs := sum_lt_sum_of_nonempty (f := fun _ => (1:ℝ)/4) (g := a) hn
    (fun i hi => (mem_filter.mp hi).2)
  rw [sum_const, nsmul_eq_mul] at hs
  have hh := sum_le_sum_of_subset_of_nonneg (f := a) (subset_univ s) (fun i _ _ => h i)
  have hc : (4:ℝ) ≤ s.card := by exact_mod_cast ht
  linarith

def adaptation_cost_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (a b n : I → ℝ) {D M : ℝ},
    0 < D → 0 ≤ M → (∀ i, 0 ≤ a i) → (∑ i, a i) ≤ 1 → (∀ i, 0 ≤ n i) →
    (∀ i, 3/4 ≤ b i) → (∀ i, b i ≤ a i + √(8*D^2*n i)) →
    M * (Fintype.card I - (3:ℝ)) / (32*D) ≤ M * D * ∑ i, n i

theorem adaptation_cost : adaptation_cost_stmt := by
  intro I _ a b n D M hD hM ha hs hn hb h
  let s := univ.filter fun i => 1/4 < a i
  have hsmall : (s.card : ℝ) ≤ 3 := by exact_mod_cast few_large a ha hs
  have ht (i : I) (_ : i ∈ univ) :
      (1:ℝ) ≤ (if 1/4 < a i then 1 else 0) + 32*D^2*n i := by
    split
    · linarith [mul_nonneg (sq_nonneg D) (hn i)]
    · rename_i hi
      rw [zero_add]
      exact adaptation_count hD.le (hn i) (le_of_not_gt hi) (hb i) (h i)
  have hc := sum_le_sum ht
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one, sum_add_distrib, sum_boole, ← mul_sum] at hc
  change (Fintype.card I:ℝ) ≤ (s.card:ℝ) + _ at hc
  rw [div_le_iff₀ (by positivity : 0 < 32*D)]
  linarith [mul_le_mul_of_nonneg_left hc hM, mul_le_mul_of_nonneg_left hsmall hM]

def adaptation_scale_stmt : Prop :=
  ∀ {d K C M : ℝ}, 6 ≤ d → 0 < K → 0 < C → 0 ≤ M →
    let D := 4*C*√(d/K)
    C*M*√(d*K) = M*K*D/4 ∧ M*√(d*K)/(256*C) ≤ M*(d-3)/(32*D)

theorem adaptation_scale : adaptation_scale_stmt := by
  intro d K C M hd hK hC hM D
  have hd' : 0 < d := by linarith
  have he : K * √(d/K) = √(d*K) := by
    calc
      _ = √(K^2*(d/K)) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK.le]
      _ = _ := by congr 1; field_simp
  have hf : 0 < D := by unfold D; positivity
  constructor
  · unfold D
    rw [← he]
    ring
  · rw [div_le_div_iff₀ (by positivity) (by positivity), ← he]
    unfold D
    have ht : K * (√(d/K))^2 = d := by rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hK.ne']
    nlinarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg hM hC.le),
      congrArg (fun z => M*C*z) ht]

/- Finite Bayes experiment. Terminal vectors already include likelihoods.
At an observation the next contingent plan can depend on the branch. -/
inductive Experiment (I A : Type) where
  | reward (x : I → ℝ)
  | observe (t : A → Experiment I A)
  | choose (t : A → Experiment I A)

def attainable {I A : Type} [Fintype A] :
    Experiment I A → (I → ℝ) → Prop
  | .reward x, r => r = x
  | .observe t, r => ∃ g : A → I → ℝ, (∀ a, attainable (t a) (g a)) ∧ r = fun i => ∑ a, g a i
  | .choose t, r => ∃ a, attainable (t a) r

def envelope {I A : Type} [Fintype I] [Fintype A] [Nonempty A] (w : I → ℝ) :
    Experiment I A → ℝ
  | .reward x => avg w x
  | .observe t => ∑ a, envelope w (t a)
  | .choose t => univ.sup' univ_nonempty fun a => envelope w (t a)

def epigraph {I A : Type} [Fintype I] [Fintype A] (w : I → ℝ) :
    Experiment I A → ℝ → Prop
  | .reward x, b => b = avg w x
  | .observe t, b => ∃ u : A → ℝ, (∀ a, epigraph w (t a) (u a)) ∧ (∑ a, u a) ≤ b
  | .choose t, b => ∃ u : A → ℝ, (∀ a, epigraph w (t a) (u a)) ∧ (∀ a, u a ≤ b)

def bayes_policy_stmt : Prop :=
  ∀ {I A : Type} [Fintype I] [Fintype A] [Nonempty A] (w : I → ℝ) (t : Experiment I A),
    ∃ r, attainable t r ∧ avg w r = envelope w t

theorem bayes_policy : bayes_policy_stmt := by
  intro I A _ _ _ w t
  induction t with
  | reward x => exact ⟨x, rfl, rfl⟩
  | observe t ih =>
    choose g hg he using ih
    refine ⟨fun i => ∑ a, g a i, ⟨g,hg,rfl⟩, ?_⟩
    rw [exchange w g, envelope]
    exact sum_congr rfl (fun a _ => he a)
  | choose t ih =>
    obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup' univ_nonempty (fun a => envelope w (t a))
    obtain ⟨r,hr,he⟩ := ih a
    refine ⟨r, ⟨a,hr⟩, ?_⟩
    rw [envelope, ha, he]

def bayes_optimal_stmt : Prop :=
  ∀ {I A : Type} [Fintype I] [Fintype A] [Nonempty A] (w : I → ℝ) (t : Experiment I A)
    (r : I → ℝ), attainable t r → avg w r ≤ envelope w t

theorem bayes_optimal : bayes_optimal_stmt := by
  intro I A _ _ _ w t
  induction t with
  | reward x =>
    intro r hr
    rw [attainable] at hr
    rw [hr, envelope]
  | observe t ih =>
    intro r hr
    rw [attainable] at hr
    obtain ⟨g,hg,rfl⟩ := hr
    rw [envelope, exchange w g]
    exact sum_le_sum fun i _ => ih i _ (hg i)
  | choose t ih =>
    intro r hr
    rw [attainable] at hr
    obtain ⟨a,ha⟩ := hr
    rw [envelope]
    exact (ih a _ ha).trans (le_sup' (fun b => envelope w (t b)) (mem_univ a))

def bayes_epigraph_stmt : Prop :=
  ∀ {I A : Type} [Fintype I] [Fintype A] [Nonempty A] (w : I → ℝ) (t : Experiment I A),
    epigraph w t (envelope w t) ∧ ∀ b, epigraph w t b → envelope w t ≤ b

theorem bayes_epigraph : bayes_epigraph_stmt := by
  intro I A _ _ _ w t
  induction t with
  | reward x =>
    simp only [epigraph, envelope]
    exact ⟨trivial,fun _ h => h.ge⟩
  | observe t ih =>
    rw [envelope, epigraph]
    refine ⟨⟨fun i => envelope w (t i), fun i => (ih i).1, le_rfl⟩, ?_⟩
    intro b hb
    rw [epigraph] at hb
    obtain ⟨u,hu,hb⟩ := hb
    exact (sum_le_sum (fun i _ => (ih i).2 _ (hu i))).trans hb
  | choose t ih =>
    rw [envelope, epigraph]
    refine ⟨⟨fun i => envelope w (t i), fun i => (ih i).1,
      fun i => le_sup' (fun j => envelope w (t j)) (mem_univ i)⟩, ?_⟩
    intro b hb
    rw [epigraph] at hb
    obtain ⟨u,hu,hb⟩ := hb
    exact sup'_le _ _ (fun i _ => ((ih i).2 _ (hu i)).trans (hb i))

lemma linear_const {S : Type} [Fintype S] {p : S → ℝ} (hp : law p) (c : ℝ) :
    avg p (fun _ => c) = c := by
  unfold avg
  rw [← sum_mul, hp.2, one_mul]

lemma avg_le {S : Type} [Fintype S] {p : S → ℝ} (hp : law p)
    {f g : S → ℝ} (h : ∀ i, f i ≤ g i) : avg p f ≤ avg p g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)

def strategy_lower_stmt : Prop :=
  ∀ {I A J : Type} [Fintype I] [Fintype A] [Nonempty A] [Fintype J]
    {w : I → ℝ} {z : J → ℝ} (t : Experiment I A) (b : I → ℝ) (r : J → I → ℝ)
    {B : ℝ}, law w → law z → (∀ j, attainable t (r j)) →
    (∀ i, b i - avg z (fun j => r j i) ≤ B) →
    avg w b - envelope w t ≤ B

theorem strategy_lower : strategy_lower_stmt := by
  intro I A J _ _ _ _ w z t b r B hw hz hr hb
  have ha := avg_le hw (g := fun _ => B) (f := fun i => b i - avg z (fun j => r j i)) hb
  rw [linear_const hw] at ha
  have hd := avg_le hz (f := fun j => avg w (r j)) (g := fun _ => envelope w t)
    (fun j => bayes_optimal w t _ (hr j))
  rw [linear_const hz] at hd
  have he : avg w (fun i => b i - avg z (fun j => r j i)) =
      avg w b - avg z (fun j => avg w (r j)) := by
    unfold avg
    simp_rw [mul_sub, mul_sum]
    rw [sum_sub_distrib, sum_comm (f := fun i j => w i * (z j * r j i))]
    congr 1
    apply sum_congr rfl
    intro j _
    exact sum_congr rfl (fun _ _ => by ring)
  linarith

def log_floor_stmt : Prop :=
  ∀ {x : ℝ}, 0 ≤ x → x-x^2 ≤ Real.log (1+x)

theorem log_floor : log_floor_stmt := by
  intro x hx
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1+x by positivity))
  rw [Real.log_inv, ← one_div, le_sub_iff_add_le,
    le_div_iff₀ (show 0 < 1+x by positivity)] at h
  by_contra! hn
  nlinarith [mul_lt_mul_of_pos_right hn (show 0 < 1+x by positivity),
    mul_nonneg (sq_nonneg x) hx]

def weights {I : Type} (l : ℕ → I → ℝ) (a : ℝ) : ℕ → I → ℝ
  | 0, _ => 1
  | n+1, i => weights l a n i * (1 + a*l n i)

def weights_pos_stmt : Prop :=
  ∀ {I : Type} {l : ℕ → I → ℝ} {a : ℝ}, 0 ≤ a → (∀ n i, 0 ≤ l n i ∧ l n i ≤ 1) →
    ∀ n i, 0 < weights l a n i

theorem weights_pos : weights_pos_stmt := by
  intro I l a ha hl n i
  induction n with
  | zero => simp [weights]
  | succ n ih =>
    rw [weights]
    exact mul_pos ih (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha (hl n i).1))

def single_weight_stmt : Prop :=
  ∀ {I : Type} {l : ℕ → I → ℝ} {a : ℝ}, 0 ≤ a → (∀ n i, 0 ≤ l n i ∧ l n i ≤ 1) →
    ∀ n i, a * (∑ t ∈ range n, l t i) - n*a^2 ≤ Real.log (weights l a n i)

theorem single_weight : single_weight_stmt := by
  intro I l a ha hl n i
  induction n with
  | zero => simp [weights]
  | succ n ih =>
    have hx := mul_nonneg ha (hl n i).1
    have ht := log_floor hx
    have hs := pow_le_pow_left₀ hx (mul_le_of_le_one_right ha (hl n i).2) 2
    rw [weights, Real.log_mul (weights_pos ha hl n i).ne'
      (add_pos_of_pos_of_nonneg zero_lt_one hx).ne', sum_range_succ, Nat.cast_succ]
    linarith

def weight_step_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] {l : ℕ → I → ℝ} {a : ℝ}, 0 ≤ a →
    (∀ n i, 0 ≤ l n i ∧ l n i ≤ 1) → ∀ (n : ℕ) {B : ℝ},
    avg (weights l a n) (l n) ≤ B * (∑ i, weights l a n i) →
    Real.log (∑ i, weights l a (n+1) i) ≤ Real.log (∑ i, weights l a n i) + a*B

theorem weight_step : weight_step_stmt := by
  intro I _ _ l a ha hl n B hb
  let Z := fun k => ∑ i, weights l a k i
  have hz (k : ℕ) : 0 < Z k := sum_pos (fun i _ => weights_pos ha hl k i) univ_nonempty
  have hid : Z (n+1) = Z n + a * avg (weights l a n) (l n) := by
    unfold Z avg
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [weights]
    ring
  have ht := Real.log_le_sub_one_of_pos (div_pos (hz (n+1)) (hz n))
  rw [Real.log_div (hz _).ne' (hz _).ne'] at ht
  have hu : Z (n+1) / Z n ≤ 1 + a*B := by
    rw [div_le_iff₀ (hz n), hid]
    change _ ≤ B*Z n at hb
    linarith [mul_le_mul_of_nonneg_left hb ha]
  change Real.log (Z (n+1)) ≤ Real.log (Z n) + a*B
  linarith

def best_response_mix_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] {l : ℕ → I → ℝ} {a B : ℝ}, 0 < a →
    (∀ n i, 0 ≤ l n i ∧ l n i ≤ 1) → ∀ (J : ℕ), 0 < J →
    (∀ n < J, avg (weights l a n) (l n) ≤ B * (∑ i, weights l a n i)) →
    ∀ i, (∑ t ∈ range J, l t i) / J ≤ B + a + Real.log (Fintype.card I) / (a*J)

theorem best_response_mix : best_response_mix_stmt := by
  intro I _ _ l a B ha hl J hJ hb i
  let Z := fun k => ∑ j, weights l a k j
  have h₀ : Z 0 = Fintype.card I := by simp [Z, weights]
  have hs (n : ℕ) (hn : n ∈ range J) :
      Real.log (Z (n+1)) - Real.log (Z n) ≤ a*B :=
    sub_le_iff_le_add'.mpr (weight_step ha.le hl n (hb n (mem_range.mp hn)))
  have ht := sum_le_sum hs
  rw [sum_range_sub (fun n => Real.log (Z n)), h₀, sum_const, card_range, nsmul_eq_mul] at ht
  have hi : weights l a J i ≤ Z J :=
    single_le_sum (f := weights l a J) (fun j _ => (weights_pos ha.le hl J j).le) (mem_univ i)
  have hc := (single_weight ha.le hl J i).trans (Real.log_le_log (weights_pos ha.le hl J i) hi)
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  field_simp
  linarith

def prior_normalize_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] {w : I → ℝ}, (∀ i, 0 < w i) →
    law (fun i => w i / ∑ j, w j)

theorem prior_normalize : prior_normalize_stmt := by
  intro I _ _ w hw
  have ht := sum_pos (s := univ) (fun i _ => hw i) univ_nonempty
  exact ⟨fun i => (div_pos (hw i) ht).le, by rw [← sum_div, div_self ht.ne']⟩

def prior_bound_stmt : Prop :=
  ∀ {I A : Type} [Fintype I] [Fintype A] [Nonempty A] [Nonempty I]
    (t : Experiment I A) (b : I → ℝ) {w : I → ℝ} {B : ℝ}, (∀ i, 0 < w i) →
    (∀ p, law p → avg p b - envelope p t ≤ B) →
    ∃ r, attainable t r ∧ avg w (fun i => b i - r i) ≤ B * ∑ i, w i

theorem prior_bound : prior_bound_stmt := by
  intro I A _ _ _ _ t b w B hw hb
  let z := ∑ i, w i
  let p := fun i => w i/z
  have hz : 0 < z := sum_pos (fun i _ => hw i) univ_nonempty
  obtain ⟨r,hr,he⟩ := bayes_policy p t
  have ht := hb p (prior_normalize hw)
  rw [← he] at ht
  have hh : avg w (fun i => b i - r i) = (avg p b - avg p r)*z := by
    unfold avg p
    rw [← sum_sub_distrib, sum_mul]
    apply sum_congr rfl
    intro i _
    field_simp
  refine ⟨r,hr,?_⟩
  rw [hh]
  exact mul_le_mul_of_nonneg_right ht hz.le

def responseWeights {I : Type} (g : (I → ℝ) → I → ℝ) (b : I → ℝ) (a : ℝ) :
    ℕ → I → ℝ
  | 0, _ => 1
  | n+1, i => responseWeights g b a n i * (1 + a*(b i - g (responseWeights g b a n) i))

def grid_minimax_stmt : Prop :=
  ∀ {I A : Type} [Fintype I] [Fintype A] [Nonempty A] [Nonempty I]
    (t : Experiment I A) (b : I → ℝ) {B a : ℝ} {J : ℕ}, 0 < a → 0 < J →
    (∀ r, attainable t r → ∀ i, 0 ≤ b i - r i ∧ b i - r i ≤ 1) →
    (∀ p, law p → avg p b - envelope p t ≤ B) →
    ∃ r : ℕ → I → ℝ, (∀ j, attainable t (r j)) ∧
      ∀ i, (∑ j ∈ range J, (b i - r j i)) / J ≤
        B + a + Real.log (Fintype.card I) / (a*J)

theorem grid_minimax : grid_minimax_stmt := by
  intro I A _ _ _ _ t b B a J ha hJ hr hb
  have he (w : I → ℝ) : ∃ v, attainable t v ∧
      ((∀ i, 0 < w i) → avg w (fun i => b i - v i) ≤ B * ∑ i, w i) := by
    by_cases hw : ∀ i, 0 < w i
    · obtain ⟨v,hv,h⟩ := prior_bound t b hw hb
      exact ⟨v,hv,fun _ => h⟩
    obtain ⟨v,hv,_⟩ := bayes_policy w t
    exact ⟨v,hv,fun h => (hw h).elim⟩
  choose g hg hg' using he
  let W := responseWeights g b a
  let r := fun j => g (W j)
  let l := fun j i => b i - r j i
  have hl (j : ℕ) : ∀ i, 0 ≤ l j i ∧ l j i ≤ 1 := hr _ (hg (W j))
  have hw (j : ℕ) : weights l a j = W j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      funext i
      rw [weights, ih]
      rfl
  refine ⟨r, fun j => hg (W j), best_response_mix ha hl J hJ ?_⟩
  intro n _
  have hp : ∀ i, 0 < W n i := by rw [← hw]; exact weights_pos ha.le hl n
  rw [hw]
  exact hg' _ hp

def rate_tolerance_stmt : Prop :=
  ∀ {T ξ a n J : ℝ}, 0 < T → 0 < ξ → 0 < a → 0 < J →
    a ≤ ξ/(8*T) → 8*T*(1+n)/(a*ξ) ≤ J →
    T * (a + n/(a*J)) ≤ ξ/4

theorem rate_tolerance : rate_tolerance_stmt := by
  intro T ξ a n J hT hξ ha hJ hu hv
  rw [le_div_iff₀ (by positivity)] at hu
  rw [div_le_iff₀ (by positivity)] at hv
  have hh : T*(n/(a*J)) ≤ ξ/8 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  rw [mul_add]
  linarith

def rounded_plan_stmt : Prop :=
  ∀ {I A Θ : Type} [Fintype I] [Fintype A] [Nonempty A] [Nonempty I]
    (t : Experiment I A) (b : I → ℝ) (near : Θ → I)
    (cost : Θ → (I → ℝ) → ℝ) {B a δ : ℝ} {J : ℕ}, 0 < a → 0 < J →
    (∀ r, attainable t r → ∀ i, 0 ≤ b i - r i ∧ b i - r i ≤ 1) →
    (∀ p, law p → avg p b - envelope p t ≤ B) →
    (∀ θ r, attainable t r → cost θ r ≤ b (near θ) - r (near θ) + δ) →
    ∃ r : ℕ → I → ℝ, (∀ j, attainable t (r j)) ∧
      ∀ θ, (∑ j ∈ range J, cost θ (r j)) / J ≤
        B + a + Real.log (Fintype.card I) / (a*J) + δ

theorem rounded_plan : rounded_plan_stmt := by
  intro I A Θ _ _ _ _ t b near cost B a δ J ha hJ hr hb hc
  obtain ⟨r,h,risk⟩ := grid_minimax t b ha hJ hr hb
  refine ⟨r,h,fun θ => ?_⟩
  have hp : (0:ℝ) < J := by exact_mod_cast hJ
  have hs := sum_le_sum (s := range J) (fun j _ => hc θ (r j) (h j))
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  refine (div_le_div_of_nonneg_right hs hp.le).trans ?_
  rw [add_div, mul_div_cancel_left₀ _ hp.ne']
  exact add_le_add (risk _) le_rfl

def uniform_transfer_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (v u : I → ℝ) {δ : ℝ},
    (∀ i, |v i - u i| ≤ δ) →
    |univ.sup' univ_nonempty v - univ.sup' univ_nonempty u| ≤ δ

theorem uniform_transfer : uniform_transfer_stmt := by
  intro I _ _ v u δ h
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' univ_nonempty v
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' univ_nonempty u
  have h₁ := le_sup' v (mem_univ j)
  have h₂ := le_sup' u (mem_univ i)
  apply abs_le.mpr
  constructor
  · linarith [(abs_le.mp (h j)).1]
  · linarith [(abs_le.mp (h i)).2]

def model_transfer_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (v u : I → ℝ) {δ : ℝ},
    (∀ i, |v i - u i| ≤ δ) →
    ∀ i, univ.sup' univ_nonempty v - v i ≤ univ.sup' univ_nonempty u - u i + 2*δ

theorem model_transfer : model_transfer_stmt := by
  intro I _ _ v u δ h i
  linarith [(abs_le.mp (uniform_transfer v u h)).2, (abs_le.mp (h i)).1]

def domination_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p q : S → ℝ} {δ : ℝ}, law p → law q → 0 ≤ δ →
    (∀ i, (1-δ)*p i ≤ q i) → tax p q ≤ 2*δ

theorem domination : domination_stmt := by
  intro S _ p q δ hp hq hδ h
  have he (i : S) (_ : i ∈ univ) : |p i - q i| ≤
      q i - p i + 2*δ*p i := by
    exact abs_le.mpr ⟨by nlinarith [(hp.1 i)], by linarith [h i]⟩
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hp.2, hq.2]
  linarith

def positive_grid_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [Nonempty S] {p : S → ℝ} {M : ℕ}, law p →
    Fintype.card S ≤ M →
    ∃ n : S → ℕ, (∑ i, n i) = M ∧
      let q := fun i => (n i : ℝ)/M
      law q ∧ (∀ i, 1/(M:ℝ) ≤ q i) ∧
      (∀ i, (1-Fintype.card S/(M:ℝ))*p i ≤ q i) ∧
      tax p q ≤ 2 * (Fintype.card S / (M:ℝ))

theorem positive_grid : positive_grid_stmt := by
  intro S _ _ p M hp hm
  obtain ⟨i₀⟩ := ‹Nonempty S›
  let m := M - Fintype.card S
  let f := fun i => ⌊(m:ℝ)*p i⌋₊
  have hf : (∑ i, f i) ≤ m := by
    have h : (∑ i, (f i:ℝ)) ≤ m := by
      calc
        _ ≤ ∑ i, (m:ℝ)*p i := sum_le_sum fun i _ =>
          Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hp.1 i))
        _ = m := by rw [← mul_sum, hp.2, mul_one]
    rw [← Nat.cast_sum] at h
    exact_mod_cast h
  let n := fun i => f i + 1 + if i = i₀ then m - ∑ i, f i else 0
  have hn : ∑ i, n i = M := by
    unfold n
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
    simp only [Finset.sum_ite_eq', mem_univ, if_true]
    unfold m at *
    omega
  have hM : (0:ℝ) < M := by exact_mod_cast (Fintype.card_pos (α := S)).trans_le hm
  let q := fun i => (n i:ℝ) / M
  have hq : law q := by
    refine ⟨fun i => by unfold q; positivity, ?_⟩
    unfold q
    rw [← sum_div, ← Nat.cast_sum, hn, div_self hM.ne']
  have he (i : S) : (1 - Fintype.card S / (M:ℝ)) * p i ≤ q i := by
    have h₀ : (m:ℝ) = (M:ℝ) - Fintype.card S := Nat.cast_sub hm
    have h₁ : (m:ℝ)*p i ≤ (f i:ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have h₂ : (f i:ℝ)+1 ≤ n i := by
      exact_mod_cast (Nat.le_add_right (f i+1) (if i = i₀ then m - ∑ i, f i else 0))
    unfold q
    rw [show (1 - Fintype.card S / (M:ℝ)) * p i = (m:ℝ)*p i/M by rw [h₀]; field_simp]
    exact div_le_div_of_nonneg_right (h₁.trans h₂) hM.le
  refine ⟨n,hn,hq,?_,he,domination hp hq (by positivity) he⟩
  intro i
  apply div_le_div_of_nonneg_right _ hM.le
  exact_mod_cast (show 1 ≤ n i by unfold n; omega)

def value_transport_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p q v : S → ℝ} {H : ℝ}, law p → law q →
    (∀ i, 0 ≤ v i ∧ v i ≤ H) →
    |avg p v - avg q v| ≤ H * (tax p q/2)

theorem value_transport : value_transport_stmt := by
  intro S _ p q v H hp hq hv
  have ht : avg p v - avg q v =
      ∑ i, (p i - q i) * (v i - H/2) := by
    rw [show (∑ i, (p i - q i) * (v i - H/2)) =
        avg p (fun i => v i - H/2) - avg q (fun i => v i - H/2) by
      unfold avg
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => sub_mul _ _ _]
    rw [offset hp, offset hq]
    ring
  rw [ht]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, |p i - q i| * (H/2) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [(hv i).1], by linarith [(hv i).2]⟩) (abs_nonneg _)
    _ = _ := by rw [← sum_mul]; unfold tax; ring

def simulation_step_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p q u v : S → ℝ} {H e : ℝ}, law p → law q →
    (∀ i, 0 ≤ v i ∧ v i ≤ H) → (∀ i, |u i - v i| ≤ e) →
    |avg p u - avg q v| ≤ e + H*(tax p q/2)

theorem simulation_step : simulation_step_stmt := by
  intro S _ p q u v H e hp hq hv he
  refine (abs_sub_le _ (avg p v) _).trans (add_le_add ?_ (value_transport hp hq hv))
  unfold avg
  rw [← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h₁ (i : S) : |p i * u i - p i * v i| ≤ p i * e := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (hp.1 i)]
    exact mul_le_mul_of_nonneg_left (he i) (hp.1 i)
  exact (sum_le_sum (fun i _ => h₁ i)).trans (linear_const hp e).le

def trajectory_grid_stmt : Prop :=
  ∀ (T : ℕ) (d : ℕ → ℝ) (W M : ℝ),
    d T = 0 → (∀ t < T, d t ≤ d (t+1) + T*(W/M)) → d 0 ≤ (T:ℝ)^2 * W / M

theorem trajectory_grid : trajectory_grid_stmt := by
  intro T d W M hT h
  have ht := sum_le_sum (s := range T)
    (fun i hi => sub_le_iff_le_add'.mpr (h i (mem_range.mp hi)))
  rw [sum_range_sub', hT, sub_zero, sum_const, card_range, nsmul_eq_mul] at ht
  exact ht.trans (le_of_eq (by ring))

/- Propagation under the same external noise. An edge into a factor is
usable at the next stage, never within the current layer. -/
def influenced {I : Type} (input : I → Prop) (edge : I → I → Prop) : ℕ → I → Prop
  | 0, _ => False
  | n+1, i => input i ∨ ∃ j, edge j i ∧ influenced input edge n j

def autonomous {I S A : Type} (input : I → Prop) (edge : I → I → Prop)
    (step : ℕ → (I → S) → A → I → S) : Prop :=
  ∀ n x y a b i, ¬input i → (∀ j, edge j i → x j = y j) → step n x a i = step n y b i

def no_influence_stmt : Prop :=
  ∀ {I S A : Type} {input : I → Prop} {edge : I → I → Prop}
    {step : ℕ → (I → S) → A → I → S}, autonomous input edge step →
    ∀ (x y : ℕ → I → S) (a b : ℕ → A), x 0 = y 0 →
    (∀ n, x (n+1) = step n (x n) (a n)) → (∀ n, y (n+1) = step n (y n) (b n)) →
    ∀ n, (fun i : {i // ¬influenced input edge n i} => x n i.val) =
      (fun i : {i // ¬influenced input edge n i} => y n i.val)

theorem no_influence : no_influence_stmt := by
  intro I S A input edge step hs x y a b h₀ hx hy n
  induction n with
  | zero => rw [h₀]
  | succ n ih =>
    funext j
    obtain ⟨i,h⟩ := j
    rw [influenced] at h
    rw [hx,hy]
    exact hs n _ _ _ _ i (fun hi => h (Or.inl hi))
      (fun j hj => congrFun ih ⟨j,fun h₁ => h (Or.inr ⟨j,hj,h₁⟩)⟩)

def greedy_zero_stmt : Prop :=
  ∀ {I S A : Type} {input : I → Prop} {edge : I → I → Prop}
    {step : ℕ → (I → S) → A → I → S}, autonomous input edge step →
    ∀ (H : ℕ) (reads : I → Prop) (r : ℕ → (I → S) → A → ℝ),
    (∀ n < H, ∀ i, reads i → ¬influenced input edge n i) →
    (∀ n u v c, (∀ i, reads i → u i = v i) → r n u c = r n v c) →
    ∀ (x y : ℕ → I → S) (a b : ℕ → A), x 0 = y 0 →
    (∀ n, x (n+1) = step n (x n) (a n)) → (∀ n, y (n+1) = step n (y n) (b n)) →
    (∀ n < H, ∀ c, r n (x n) c ≤ r n (x n) (a n)) →
    (∑ n ∈ range H, r n (y n) (b n)) ≤ ∑ n ∈ range H, r n (x n) (a n)

theorem greedy_zero : greedy_zero_stmt := by
  intro I S A input edge step hs H reads r hgraph hr x y a b h₀ hx hy hgreedy
  have ht := no_influence hs x y a b h₀ hx hy
  apply sum_le_sum
  intro n hn
  have h := mem_range.mp hn
  rw [← hr n (x n) (y n) (b n) (fun i hi => congrFun (ht n) ⟨i,hgraph n h i hi⟩)]
  exact hgreedy n h _

def copy_path_stmt : Prop :=
  ∀ (H l : ℕ) (x : ℕ → ℕ → ℝ) (p : ℕ → ℝ),
    (∀ n, x 0 (n+1) = p n) → (∀ i < l, ∀ n, x (i+1) (n+1) = x i n) →
    (∑ n ∈ range H, x l (n+l+1)) = ∑ n ∈ range H, p n

theorem copy_path : copy_path_stmt := by
  intro H l x p h₀ hx
  have ht (i : ℕ) (hi : i ≤ l) (n : ℕ) : x i (n+i+1) = p n := by
    induction i with
    | zero => simpa using h₀ n
    | succ i ih =>
      rw [Nat.add_succ, hx i (by omega)]
      exact ih (by omega)
  exact sum_congr rfl fun n _ => ht l le_rfl n

def path_errors_stmt : Prop :=
  ∀ {H K l m C A : ℝ}, l ≤ H → 0 < K → 0 < H → 0 < m → 0 < C → 2 ≤ A →
    let e := gapSize (C*A) (K*H)
    ∀ {p : ℝ}, p ≤ 1/A + √(2*e^2*K*H/(C*A)) →
    K*(H-l)/m * min 1 (√(C*A/(K*H))) / 32 ≤ K*(H-l)/m * e * (1-p)

theorem path_errors : path_errors_stmt := by
  intro H K l m C A hl hK hH hm hC hA e p hp
  have hA' : 0 < A := by linarith
  have hd := mul_pos hC hA'
  obtain ⟨he,_,ht,_⟩ := gap_size hd (mul_pos hK hH)
  have hpos : 0 ≤ K*(H-l)/m := div_nonneg (mul_nonneg hK.le (sub_nonneg.mpr hl)) hm.le
  have hs : √(2*e^2*K*H/(C*A)) ≤ 1/4 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ hd]
    unfold e
    linarith
  have hv : 1/A ≤ 1/2 := (div_le_iff₀ hA').mpr (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show (1:ℝ)/4 ≤ 1-p by linarith)
    (mul_nonneg hpos he))
  exact le_of_eq (by unfold e gapSize; ring)

end

end FactoredExperiment

-- Public statement comparisons and dependency reports.
example : FactoredExperiment.half_step_stmt := FactoredExperiment.half_step
#print axioms FactoredExperiment.half_step
example : FactoredExperiment.game_bound_stmt := FactoredExperiment.game_bound
#print axioms FactoredExperiment.game_bound
example : FactoredExperiment.game_true_stmt := FactoredExperiment.game_true
#print axioms FactoredExperiment.game_true
example : FactoredExperiment.game_false_stmt := FactoredExperiment.game_false
#print axioms FactoredExperiment.game_false
example : FactoredExperiment.exact_oracle_stmt := FactoredExperiment.exact_oracle
#print axioms FactoredExperiment.exact_oracle
example : FactoredExperiment.aff_range_stmt := FactoredExperiment.aff_range
#print axioms FactoredExperiment.aff_range
example : FactoredExperiment.norm_triangle_stmt := FactoredExperiment.norm_triangle
#print axioms FactoredExperiment.norm_triangle
example : FactoredExperiment.variation_stmt := FactoredExperiment.variation
#print axioms FactoredExperiment.variation
example : FactoredExperiment.hel_triangle_stmt := FactoredExperiment.hel_triangle
#print axioms FactoredExperiment.hel_triangle
example : FactoredExperiment.indicator_stmt := FactoredExperiment.indicator
#print axioms FactoredExperiment.indicator
example : FactoredExperiment.independent_stmt := FactoredExperiment.independent
#print axioms FactoredExperiment.independent
example : FactoredExperiment.affinity_product_stmt := FactoredExperiment.affinity_product
#print axioms FactoredExperiment.affinity_product
example : FactoredExperiment.hellinger_product_stmt := FactoredExperiment.hellinger_product
#print axioms FactoredExperiment.hellinger_product
example : FactoredExperiment.row_radius_stmt := FactoredExperiment.row_radius
#print axioms FactoredExperiment.row_radius
example : FactoredExperiment.signed_estimate_stmt := FactoredExperiment.signed_estimate
#print axioms FactoredExperiment.signed_estimate
example : FactoredExperiment.increment_stmt := FactoredExperiment.increment
#print axioms FactoredExperiment.increment
example : FactoredExperiment.mixed_difference_stmt := FactoredExperiment.mixed_difference
#print axioms FactoredExperiment.mixed_difference
example : FactoredExperiment.slope_error_stmt := FactoredExperiment.slope_error
#print axioms FactoredExperiment.slope_error
example : FactoredExperiment.taylor_product_stmt := FactoredExperiment.taylor_product
#print axioms FactoredExperiment.taylor_product
example : FactoredExperiment.proj_test_stmt := FactoredExperiment.proj_test
#print axioms FactoredExperiment.proj_test
example : FactoredExperiment.slope_test_stmt := FactoredExperiment.slope_test
#print axioms FactoredExperiment.slope_test
example : FactoredExperiment.proj_average_stmt := FactoredExperiment.proj_average
#print axioms FactoredExperiment.proj_average
example : FactoredExperiment.centered_mean_stmt := FactoredExperiment.centered_mean
#print axioms FactoredExperiment.centered_mean
example : FactoredExperiment.single_test_stmt := FactoredExperiment.single_test
#print axioms FactoredExperiment.single_test
example : FactoredExperiment.pair_test_stmt := FactoredExperiment.pair_test
#print axioms FactoredExperiment.pair_test
example : FactoredExperiment.project_zero_stmt := FactoredExperiment.project_zero
#print axioms FactoredExperiment.project_zero
example : FactoredExperiment.centered_cross_stmt := FactoredExperiment.centered_cross
#print axioms FactoredExperiment.centered_cross
example : FactoredExperiment.projection_orthogonal_stmt := FactoredExperiment.projection_orthogonal
#print axioms FactoredExperiment.projection_orthogonal
example : FactoredExperiment.projection_variance_stmt := FactoredExperiment.projection_variance
#print axioms FactoredExperiment.projection_variance
example : FactoredExperiment.linear_bernstein_stmt := FactoredExperiment.linear_bernstein
#print axioms FactoredExperiment.linear_bernstein
example : FactoredExperiment.tax_budget_stmt := FactoredExperiment.tax_budget
#print axioms FactoredExperiment.tax_budget
example : FactoredExperiment.fixed_estimate_stmt := FactoredExperiment.fixed_estimate
#print axioms FactoredExperiment.fixed_estimate
example : FactoredExperiment.bias_variance_stmt := FactoredExperiment.bias_variance
#print axioms FactoredExperiment.bias_variance
example : FactoredExperiment.least_center_stmt := FactoredExperiment.least_center
#print axioms FactoredExperiment.least_center
example : FactoredExperiment.norm_transfer_stmt := FactoredExperiment.norm_transfer
#print axioms FactoredExperiment.norm_transfer
example : FactoredExperiment.spread_transfer_stmt := FactoredExperiment.spread_transfer
#print axioms FactoredExperiment.spread_transfer
example : FactoredExperiment.spread_bracket_stmt := FactoredExperiment.spread_bracket
#print axioms FactoredExperiment.spread_bracket
example : FactoredExperiment.hel_symm_stmt := FactoredExperiment.hel_symm
#print axioms FactoredExperiment.hel_symm
example : FactoredExperiment.local_shift_stmt := FactoredExperiment.local_shift
#print axioms FactoredExperiment.local_shift
example : FactoredExperiment.bonus_control_stmt := FactoredExperiment.bonus_control
#print axioms FactoredExperiment.bonus_control
example : FactoredExperiment.budget_scale_stmt := FactoredExperiment.budget_scale
#print axioms FactoredExperiment.budget_scale
example : FactoredExperiment.young_width_stmt := FactoredExperiment.young_width
#print axioms FactoredExperiment.young_width
example : FactoredExperiment.width_step_stmt := FactoredExperiment.width_step
#print axioms FactoredExperiment.width_step
example : FactoredExperiment.variance_drop_stmt := FactoredExperiment.variance_drop
#print axioms FactoredExperiment.variance_drop
example : FactoredExperiment.episode_variance_stmt := FactoredExperiment.episode_variance
#print axioms FactoredExperiment.episode_variance
example : FactoredExperiment.rec_unroll_stmt := FactoredExperiment.rec_unroll
#print axioms FactoredExperiment.rec_unroll
example : FactoredExperiment.secants_stmt := FactoredExperiment.secants
#print axioms FactoredExperiment.secants
example : FactoredExperiment.bounded_moment_stmt := FactoredExperiment.bounded_moment
#print axioms FactoredExperiment.bounded_moment
example : FactoredExperiment.density_step_stmt := FactoredExperiment.density_step
#print axioms FactoredExperiment.density_step
example : FactoredExperiment.forward_moment_stmt := FactoredExperiment.forward_moment
#print axioms FactoredExperiment.forward_moment
example : FactoredExperiment.finite_tail_stmt := FactoredExperiment.finite_tail
#print axioms FactoredExperiment.finite_tail
example : FactoredExperiment.bump_law_stmt := FactoredExperiment.bump_law
#print axioms FactoredExperiment.bump_law
example : FactoredExperiment.removable_stmt := FactoredExperiment.removable
#print axioms FactoredExperiment.removable
example : FactoredExperiment.multinomial_mass_stmt := FactoredExperiment.multinomial_mass
#print axioms FactoredExperiment.multinomial_mass
example : FactoredExperiment.laplace_step_stmt := FactoredExperiment.laplace_step
#print axioms FactoredExperiment.laplace_step
example : FactoredExperiment.laplace_competition_stmt := FactoredExperiment.laplace_competition
#print axioms FactoredExperiment.laplace_competition
example : FactoredExperiment.mixture_identity_stmt := FactoredExperiment.mixture_identity
#print axioms FactoredExperiment.mixture_identity
example : FactoredExperiment.mixture_regret_stmt := FactoredExperiment.mixture_regret
#print axioms FactoredExperiment.mixture_regret
example : FactoredExperiment.log_tolerance_stmt := FactoredExperiment.log_tolerance
#print axioms FactoredExperiment.log_tolerance
example : FactoredExperiment.likelihood_sum_stmt := FactoredExperiment.likelihood_sum
#print axioms FactoredExperiment.likelihood_sum
example : FactoredExperiment.partition_sum_stmt := FactoredExperiment.partition_sum
#print axioms FactoredExperiment.partition_sum
example : FactoredExperiment.suffix_accounting_stmt := FactoredExperiment.suffix_accounting
#print axioms FactoredExperiment.suffix_accounting
example : FactoredExperiment.total_budget_stmt := FactoredExperiment.total_budget
#print axioms FactoredExperiment.total_budget
example : FactoredExperiment.prefix_distance_stmt := FactoredExperiment.prefix_distance
#print axioms FactoredExperiment.prefix_distance
example : FactoredExperiment.batch_comparison_stmt := FactoredExperiment.batch_comparison
#print axioms FactoredExperiment.batch_comparison
example : FactoredExperiment.log_increment_stmt := FactoredExperiment.log_increment
#print axioms FactoredExperiment.log_increment
example : FactoredExperiment.stale_charge_stmt := FactoredExperiment.stale_charge
#print axioms FactoredExperiment.stale_charge
example : FactoredExperiment.stale_sum_stmt := FactoredExperiment.stale_sum
#print axioms FactoredExperiment.stale_sum
example : FactoredExperiment.capped_rows_stmt := FactoredExperiment.capped_rows
#print axioms FactoredExperiment.capped_rows
example : FactoredExperiment.guard_range_stmt := FactoredExperiment.guard_range
#print axioms FactoredExperiment.guard_range
example : FactoredExperiment.root_high_stmt := FactoredExperiment.root_high
#print axioms FactoredExperiment.root_high
example : FactoredExperiment.gap_identity_stmt := FactoredExperiment.gap_identity
#print axioms FactoredExperiment.gap_identity
example : FactoredExperiment.split_gap_stmt := FactoredExperiment.split_gap
#print axioms FactoredExperiment.split_gap
example : FactoredExperiment.guard_split_stmt := FactoredExperiment.guard_split
#print axioms FactoredExperiment.guard_split
example : FactoredExperiment.exhausted_stmt := FactoredExperiment.exhausted
#print axioms FactoredExperiment.exhausted
example : FactoredExperiment.full_mass_stmt := FactoredExperiment.full_mass
#print axioms FactoredExperiment.full_mass
example : FactoredExperiment.uncapped_tree_stmt := FactoredExperiment.uncapped_tree
#print axioms FactoredExperiment.uncapped_tree
example : FactoredExperiment.capped_tree_stmt := FactoredExperiment.capped_tree
#print axioms FactoredExperiment.capped_tree
example : FactoredExperiment.adaptive_hellinger_stmt := FactoredExperiment.adaptive_hellinger
#print axioms FactoredExperiment.adaptive_hellinger
example : FactoredExperiment.mass_separation_stmt := FactoredExperiment.mass_separation
#print axioms FactoredExperiment.mass_separation
example : FactoredExperiment.path_tax_stmt := FactoredExperiment.path_tax
#print axioms FactoredExperiment.path_tax
example : FactoredExperiment.trajectory_variation_stmt := FactoredExperiment.trajectory_variation
#print axioms FactoredExperiment.trajectory_variation
example : FactoredExperiment.summed_optimism_stmt := FactoredExperiment.summed_optimism
#print axioms FactoredExperiment.summed_optimism
example : FactoredExperiment.biased_law_stmt := FactoredExperiment.biased_law
#print axioms FactoredExperiment.biased_law
example : FactoredExperiment.signal_law_stmt := FactoredExperiment.signal_law
#print axioms FactoredExperiment.signal_law
example : FactoredExperiment.loss_identity_stmt := FactoredExperiment.loss_identity
#print axioms FactoredExperiment.loss_identity
example : FactoredExperiment.gap_coin_stmt := FactoredExperiment.gap_coin
#print axioms FactoredExperiment.gap_coin
example : FactoredExperiment.signal_distance_stmt := FactoredExperiment.signal_distance
#print axioms FactoredExperiment.signal_distance
example : FactoredExperiment.sample_distance_stmt := FactoredExperiment.sample_distance
#print axioms FactoredExperiment.sample_distance
example : FactoredExperiment.testing_stmt := FactoredExperiment.testing
#print axioms FactoredExperiment.testing
example : FactoredExperiment.sign_pair_stmt := FactoredExperiment.sign_pair
#print axioms FactoredExperiment.sign_pair
example : FactoredExperiment.sign_average_stmt := FactoredExperiment.sign_average
#print axioms FactoredExperiment.sign_average
example : FactoredExperiment.one_hard_table_stmt := FactoredExperiment.one_hard_table
#print axioms FactoredExperiment.one_hard_table
example : FactoredExperiment.gap_size_stmt := FactoredExperiment.gap_size
#print axioms FactoredExperiment.gap_size
example : FactoredExperiment.prediction_lower_stmt := FactoredExperiment.prediction_lower
#print axioms FactoredExperiment.prediction_lower
example : FactoredExperiment.shift_stmt := FactoredExperiment.shift
#print axioms FactoredExperiment.shift
example : FactoredExperiment.fixed_taps_stmt := FactoredExperiment.fixed_taps
#print axioms FactoredExperiment.fixed_taps
example : FactoredExperiment.clock_gate_stmt := FactoredExperiment.clock_gate
#print axioms FactoredExperiment.clock_gate
example : FactoredExperiment.reward_timing_stmt := FactoredExperiment.reward_timing
#print axioms FactoredExperiment.reward_timing
example : FactoredExperiment.unique_draw_stmt := FactoredExperiment.unique_draw
#print axioms FactoredExperiment.unique_draw
example : FactoredExperiment.hidden_count_stmt := FactoredExperiment.hidden_count
#print axioms FactoredExperiment.hidden_count
example : FactoredExperiment.target_scope_stmt := FactoredExperiment.target_scope
#print axioms FactoredExperiment.target_scope
example : FactoredExperiment.masked_uniqueness_stmt := FactoredExperiment.masked_uniqueness
#print axioms FactoredExperiment.masked_uniqueness
example : FactoredExperiment.validity_mask_stmt := FactoredExperiment.validity_mask
#print axioms FactoredExperiment.validity_mask
example : FactoredExperiment.fair_divergence_stmt := FactoredExperiment.fair_divergence
#print axioms FactoredExperiment.fair_divergence
example : FactoredExperiment.average_test_stmt := FactoredExperiment.average_test
#print axioms FactoredExperiment.average_test
example : FactoredExperiment.hidden_search_stmt := FactoredExperiment.hidden_search
#print axioms FactoredExperiment.hidden_search
example : FactoredExperiment.adaptation_count_stmt := FactoredExperiment.adaptation_count
#print axioms FactoredExperiment.adaptation_count
example : FactoredExperiment.few_large_stmt := FactoredExperiment.few_large
#print axioms FactoredExperiment.few_large
example : FactoredExperiment.adaptation_cost_stmt := FactoredExperiment.adaptation_cost
#print axioms FactoredExperiment.adaptation_cost
example : FactoredExperiment.adaptation_scale_stmt := FactoredExperiment.adaptation_scale
#print axioms FactoredExperiment.adaptation_scale
example : FactoredExperiment.bayes_policy_stmt := FactoredExperiment.bayes_policy
#print axioms FactoredExperiment.bayes_policy
example : FactoredExperiment.bayes_optimal_stmt := FactoredExperiment.bayes_optimal
#print axioms FactoredExperiment.bayes_optimal
example : FactoredExperiment.bayes_epigraph_stmt := FactoredExperiment.bayes_epigraph
#print axioms FactoredExperiment.bayes_epigraph
example : FactoredExperiment.strategy_lower_stmt := FactoredExperiment.strategy_lower
#print axioms FactoredExperiment.strategy_lower
example : FactoredExperiment.log_floor_stmt := FactoredExperiment.log_floor
#print axioms FactoredExperiment.log_floor
example : FactoredExperiment.weights_pos_stmt := FactoredExperiment.weights_pos
#print axioms FactoredExperiment.weights_pos
example : FactoredExperiment.single_weight_stmt := FactoredExperiment.single_weight
#print axioms FactoredExperiment.single_weight
example : FactoredExperiment.weight_step_stmt := FactoredExperiment.weight_step
#print axioms FactoredExperiment.weight_step
example : FactoredExperiment.best_response_mix_stmt := FactoredExperiment.best_response_mix
#print axioms FactoredExperiment.best_response_mix
example : FactoredExperiment.prior_normalize_stmt := FactoredExperiment.prior_normalize
#print axioms FactoredExperiment.prior_normalize
example : FactoredExperiment.prior_bound_stmt := FactoredExperiment.prior_bound
#print axioms FactoredExperiment.prior_bound
example : FactoredExperiment.grid_minimax_stmt := FactoredExperiment.grid_minimax
#print axioms FactoredExperiment.grid_minimax
example : FactoredExperiment.rate_tolerance_stmt := FactoredExperiment.rate_tolerance
#print axioms FactoredExperiment.rate_tolerance
example : FactoredExperiment.rounded_plan_stmt := FactoredExperiment.rounded_plan
#print axioms FactoredExperiment.rounded_plan
example : FactoredExperiment.uniform_transfer_stmt := FactoredExperiment.uniform_transfer
#print axioms FactoredExperiment.uniform_transfer
example : FactoredExperiment.model_transfer_stmt := FactoredExperiment.model_transfer
#print axioms FactoredExperiment.model_transfer
example : FactoredExperiment.domination_stmt := FactoredExperiment.domination
#print axioms FactoredExperiment.domination
example : FactoredExperiment.positive_grid_stmt := FactoredExperiment.positive_grid
#print axioms FactoredExperiment.positive_grid
example : FactoredExperiment.value_transport_stmt := FactoredExperiment.value_transport
#print axioms FactoredExperiment.value_transport
example : FactoredExperiment.simulation_step_stmt := FactoredExperiment.simulation_step
#print axioms FactoredExperiment.simulation_step
example : FactoredExperiment.trajectory_grid_stmt := FactoredExperiment.trajectory_grid
#print axioms FactoredExperiment.trajectory_grid
example : FactoredExperiment.no_influence_stmt := FactoredExperiment.no_influence
#print axioms FactoredExperiment.no_influence
example : FactoredExperiment.greedy_zero_stmt := FactoredExperiment.greedy_zero
#print axioms FactoredExperiment.greedy_zero
example : FactoredExperiment.copy_path_stmt := FactoredExperiment.copy_path
#print axioms FactoredExperiment.copy_path
example : FactoredExperiment.path_errors_stmt := FactoredExperiment.path_errors
#print axioms FactoredExperiment.path_errors

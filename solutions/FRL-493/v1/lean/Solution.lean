import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

set_option autoImplicit false

-- Standalone Lean 4.24.0 + Mathlib formalization of FRL-493
-- (Cha, Lee, Yun, ICML 2023): Negative resolution (Theorem 1 + Corollary 2).

namespace FrontierRL.SGDOrdering493
-- Exact absolute constant c_abs = 1 / (729 * 2^28) from Theorem 1.
noncomputable def cAbs : ℝ := (1 : ℝ) / ((729 : ℝ) * (2 : ℝ) ^ (28 : ℕ))

lemma cAbs_pos : 0 < cAbs := by
  unfold cAbs
  positivity

lemma cAbs_lt_one : cAbs < 1 := by
  unfold cAbs
  norm_num

-- Elementary exponential bounds proved purely from Real.add_one_le_exp.

lemma one_third_lt_exp_neg_one : (1 / 3 : ℝ) < Real.exp (-1) := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 6 : ℝ))
    linarith
  have h2 : (5 / 6 : ℝ) ^ (6 : ℕ) ≤ (Real.exp (-(1 / 6 : ℝ))) ^ (6 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) h1 6
  have h3 : (Real.exp (-(1 / 6 : ℝ))) ^ (6 : ℕ) = Real.exp (-1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [h3] at h2
  have h4 : (1 / 3 : ℝ) < (5 / 6 : ℝ) ^ (6 : ℕ) := by norm_num
  linarith

lemma exp_neg_half_lt_two_thirds : Real.exp (-(1 / 2 : ℝ)) < 2 / 3 := by
  have h1 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by
    have h := Real.add_one_le_exp (1 / 4 : ℝ)
    linarith
  have h2 : (5 / 4 : ℝ) ^ (2 : ℕ) ≤ (Real.exp (1 / 4 : ℝ)) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) h1 2
  have h3 : (Real.exp (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [h3] at h2
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < (5 / 4 : ℝ) ^ (2 : ℕ) := by norm_num
  have hinv : (Real.exp (1 / 2 : ℝ))⁻¹ ≤ ((5 / 4 : ℝ) ^ (2 : ℕ))⁻¹ :=
    inv_anti₀ hpos h2
  have h4 : ((5 / 4 : ℝ) ^ (2 : ℕ))⁻¹ < 2 / 3 := by norm_num
  linarith

lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1 : 1 + 2 * u ≤ Real.exp (2 * u) := by
    have h := Real.add_one_le_exp (2 * u)
    linarith
  have h2 : 1 ≤ (1 - u) * (1 + 2 * u) := by
    nlinarith
  have h3 : 1 ≤ (1 - u) * Real.exp (2 * u) := by
    have hsub : 0 ≤ 1 - u := by linarith
    nlinarith
  have h4 : Real.exp (-2 * u) * Real.exp (2 * u) = 1 := by
    rw [← Real.exp_add]
    simp
  have hexp : 0 < Real.exp (2 * u) := Real.exp_pos (2 * u)
  nlinarith

-- Lemma 1: Balanced simplex partition and vectors in R^p.

def groupIdx (p : ℕ) (hp : 0 < p) {n : ℕ} (i : Fin n) : Fin p :=
  ⟨i.val % p, Nat.mod_lt i.val hp⟩

def groupCard (n p : ℕ) (j : Fin p) : ℕ :=
  if j.val < n % p then n / p + 1 else n / p

lemma card_filter_groupIdx {n p : ℕ} (hp : 0 < p) (j : Fin p) :
    (Finset.univ.filter (fun i : Fin n => groupIdx p hp i = j)).card = groupCard n p j := by
  rw [← Fintype.card_fin (groupCard n p j), ← Finset.card_univ]
  refine Finset.card_bij
    (fun (i : Fin n) hi => (⟨i.val / p, ?_⟩ : Fin (groupCard n p j)))
    (fun _ _ => Finset.mem_univ _)
    ?_ ?_
  · have hmod : i.val % p = j.val := by
      have h := (Finset.mem_filter.mp hi).2
      exact congrArg Fin.val h
    have hdiv_mod : p * (i.val / p) + i.val % p = i.val := Nat.div_add_mod i.val p
    have hn_mod : p * (n / p) + n % p = n := Nat.div_add_mod n p
    unfold groupCard
    split_ifs with hlt
    · have : p * (i.val / p) < p * (n / p + 1) := by
        have := i.isLt
        have := j.isLt
        have := Nat.mod_lt n hp
        nlinarith
      exact Nat.lt_of_mul_lt_mul_left this
    · have : p * (i.val / p) < p * (n / p) := by
        have := i.isLt
        nlinarith
      exact Nat.lt_of_mul_lt_mul_left this
  · intro i1 hi1 i2 hi2 hdiv
    have hmod1 : i1.val % p = j.val := congrArg Fin.val (Finset.mem_filter.mp hi1).2
    have hmod2 : i2.val % p = j.val := congrArg Fin.val (Finset.mem_filter.mp hi2).2
    have hq : i1.val / p = i2.val / p := by simpa using congrArg Fin.val hdiv
    apply Fin.ext
    have h1 := Nat.div_add_mod i1.val p
    have h2 := Nat.div_add_mod i2.val p
    rw [← h1, ← h2, hq, hmod1, hmod2]
  · intro k _
    have hlt_n : p * k.val + j.val < n := by
      have hn_mod : p * (n / p) + n % p = n := Nat.div_add_mod n p
      have hk := k.isLt
      have hj := j.isLt
      unfold groupCard at hk
      split_ifs at hk with hlt
      · have hle : k.val ≤ n / p := Nat.lt_succ_iff.mp hk
        have : p * k.val ≤ p * (n / p) := Nat.mul_le_mul_left p hle
        omega
      · have hle : k.val + 1 ≤ n / p := hk
        have hmul : p * (k.val + 1) ≤ p * (n / p) := Nat.mul_le_mul_left p hle
        have hmul' : p * k.val + p ≤ p * (n / p) := by simpa [Nat.mul_add] using hmul
        omega
    refine ⟨⟨p * k.val + j.val, hlt_n⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Fin.ext
      change (p * k.val + j.val) % p = j.val
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    · apply Fin.ext
      change (p * k.val + j.val) / p = k.val
      rw [Nat.mul_add_div hp, Nat.div_eq_of_lt j.isLt, add_zero]

lemma sum_groupCard {n p : ℕ} (hp : 0 < p) :
    ∑ j : Fin p, groupCard n p j = n := by
  have h1 : ∑ j : Fin p, groupCard n p j =
      ∑ j : Fin p, (Finset.univ.filter (fun i : Fin n => groupIdx p hp i = j)).card := by
    refine Finset.sum_congr rfl (fun j _ => (card_filter_groupIdx hp j).symm)
  rw [h1]
  have h2 := Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin p)))
    (g := groupIdx p hp)
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h2
  exact h2

noncomputable def piCoord (n p : ℕ) (j : Fin p) : ℝ :=
  (groupCard n p j : ℝ) / (n : ℝ)

lemma piCoord_nonneg (n p : ℕ) (j : Fin p) : 0 ≤ piCoord n p j := by
  unfold piCoord
  positivity

lemma sum_piCoord {n p : ℕ} (hp : 0 < p) (hn : 0 < n) :
    ∑ j : Fin p, piCoord n p j = 1 := by
  unfold piCoord
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_groupCard hp]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  exact div_self hn'

lemma groupCard_le_succ (n p : ℕ) (j : Fin p) : groupCard n p j ≤ n / p + 1 := by
  unfold groupCard
  split_ifs <;> omega

lemma div_le_groupCard (n p : ℕ) (j : Fin p) : n / p ≤ groupCard n p j := by
  unfold groupCard
  split_ifs <;> omega

lemma piCoord_le_two_div_p {n p : ℕ} (hp : 0 < p) (hpn : p ≤ n) (j : Fin p) :
    piCoord n p j ≤ 2 / (p : ℝ) := by
  have hq : 1 ≤ n / p := Nat.div_pos hpn hp
  have hcard : groupCard n p j ≤ n / p + 1 := groupCard_le_succ n p j
  have hq_mul : (n / p) * p ≤ n := Nat.div_mul_le_self n p
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le hp hpn
    exact Nat.cast_pos.mpr this
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  unfold piCoord
  rw [div_le_div_iff₀ hn_pos hp_pos]
  have h1 : (groupCard n p j : ℝ) ≤ (n / p : ℕ) + 1 := by exact_mod_cast hcard
  have h2 : (1 : ℝ) ≤ (n / p : ℕ) := by exact_mod_cast hq
  have h3 : ((n / p : ℕ) : ℝ) * (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hq_mul
  nlinarith

lemma piCoord_le_two_mul {n p : ℕ} (hp : 0 < p) (hpn : p ≤ n) (j l : Fin p) :
    piCoord n p l ≤ 2 * piCoord n p j := by
  have hq : 1 ≤ n / p := Nat.div_pos hpn hp
  have hcard_l : groupCard n p l ≤ n / p + 1 := groupCard_le_succ n p l
  have hcard_j : n / p ≤ groupCard n p j := div_le_groupCard n p j
  have hle : groupCard n p l ≤ 2 * groupCard n p j := by omega
  unfold piCoord
  have hleR : (groupCard n p l : ℝ) ≤ 2 * (groupCard n p j : ℝ) := by exact_mod_cast hle
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hleR hn_nonneg

-- Explicit balanced simplex vector b_i = nu * (e_{g(i)} - pi) in R^p.
noncomputable def simplexVec (n p : ℕ) (hp : 0 < p) (ν : ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin p) :=
  (WithLp.equiv 2 (Fin p → ℝ)).symm (fun j =>
    ν * ((if groupIdx p hp i = j then (1 : ℝ) else 0) - piCoord n p j))

lemma simplexVec_apply (n p : ℕ) (hp : 0 < p) (ν : ℝ) (i : Fin n) (j : Fin p) :
    simplexVec n p hp ν i j =
      ν * ((if groupIdx p hp i = j then (1 : ℝ) else 0) - piCoord n p j) := rfl

lemma sum_apply_euclidean {ι : Type*} {p : ℕ} (s : Finset ι)
    (v : ι → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    (∑ i ∈ s, v i) j = ∑ i ∈ s, v i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (v a) j + (∑ i ∈ s, v i) j = v a j + ∑ i ∈ s, v i j
      rw [ih]

-- Lemma 1(1): sum_{i=1}^n b_i = 0.
lemma sum_simplexVec {n p : ℕ} (hp : 0 < p) (hn : 0 < n) (ν : ℝ) :
    ∑ i : Fin n, simplexVec n p hp ν i = 0 := by
  ext j
  change (∑ i : Fin n, simplexVec n p hp ν i) j = 0
  rw [sum_apply_euclidean]
  simp_rw [simplexVec_apply, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hcnt : (∑ i : Fin n, (if groupIdx p hp i = j then (1 : ℝ) else 0)) =
      (groupCard n p j : ℝ) := by
    rw [Finset.sum_boole, card_filter_groupIdx hp j]
  have hpi : ∑ _i : Fin n, piCoord n p j = (groupCard n p j : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold piCoord
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    field_simp [hn']
  rw [hcnt, hpi, sub_self]

-- Lemma 1(2): ||b_i||_2 <= nu for every i.
lemma norm_simplexVec_le {n p : ℕ} (hp : 0 < p) (hpn : p ≤ n) {ν : ℝ} (hν : 0 ≤ ν)
    (i : Fin n) :
    ‖simplexVec n p hp ν i‖ ≤ ν := by
  have hn : 0 < n := lt_of_lt_of_le hp hpn
  have hsq : ‖simplexVec n p hp ν i‖ ^ 2 ≤ ν ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ j : Fin p, ‖simplexVec n p hp ν i j‖ ^ 2 =
        ν ^ 2 * ((if groupIdx p hp i = j then (1 : ℝ) else 0) - piCoord n p j) ^ 2 := by
      intro j
      rw [Real.norm_eq_abs, sq_abs, simplexVec_apply, mul_pow]
    simp_rw [hcoord, ← Finset.mul_sum]
    have hsum_le : ∑ j : Fin p,
        ((if groupIdx p hp i = j then (1 : ℝ) else 0) - piCoord n p j) ^ 2 ≤ 1 := by
      have hexp : ∀ j : Fin p,
          ((if groupIdx p hp i = j then (1 : ℝ) else 0) - piCoord n p j) ^ 2 =
          (if groupIdx p hp i = j then (1 : ℝ) else 0) -
          2 * (if groupIdx p hp i = j then piCoord n p j else 0) +
          (piCoord n p j) ^ 2 := by
        intro j
        split_ifs <;> ring
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : ∑ j : Fin p, (if groupIdx p hp i = j then (1 : ℝ) else 0) = 1 := by
        simp
      have h2 : ∑ j : Fin p, (if groupIdx p hp i = j then piCoord n p j else 0) =
          piCoord n p (groupIdx p hp i) := by
        simp
      have h3 : ∑ j : Fin p, (piCoord n p j) ^ 2 ≤ 2 * piCoord n p (groupIdx p hp i) := by
        calc ∑ j : Fin p, (piCoord n p j) ^ 2
            = ∑ j : Fin p, piCoord n p j * piCoord n p j := by
                refine Finset.sum_congr rfl (fun j _ => sq (piCoord n p j))
          _ ≤ ∑ j : Fin p, (2 * piCoord n p (groupIdx p hp i)) * piCoord n p j := by
                refine Finset.sum_le_sum (fun j _ => ?_)
                exact mul_le_mul_of_nonneg_right (piCoord_le_two_mul hp hpn (groupIdx p hp i) j)
                  (piCoord_nonneg n p j)
          _ = (2 * piCoord n p (groupIdx p hp i)) * ∑ j : Fin p, piCoord n p j := by
                rw [← Finset.mul_sum]
          _ = 2 * piCoord n p (groupIdx p hp i) := by
                rw [sum_piCoord hp hn, mul_one]
      rw [h1, h2]
      linarith
    nlinarith [sq_nonneg ν]
  nlinarith [norm_nonneg (simplexVec n p hp ν i)]

-- Helper: coordinate of a weighted sum in EuclideanSpace.
lemma sum_smul_apply {p m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin p))
    (a : Fin m → ℝ) (j : Fin p) :
    (∑ l : Fin m, a l • v l) j = ∑ l : Fin m, a l * (v l j) := by
  rw [sum_apply_euclidean]
  rfl

-- Lemma 1(3): Weighted block-sum lower bound for any 1 <= m <= floor(p/8).
lemma weighted_block_sum_sq_ge {n p m : ℕ} (hp : 0 < p) (hpn : p ≤ n)
    (hm1 : 1 ≤ m) (hm8 : 8 * m ≤ p) (ν : ℝ)
    (idx : Fin m → Fin n) (a : Fin m → ℝ)
    (ha_lo : ∀ l : Fin m, (1 / 2 : ℝ) ≤ a l) :
    ((m : ℝ) / 8) * ν ^ 2 ≤ ‖∑ l : Fin m, a l • simplexVec n p hp ν (idx l)‖ ^ 2 := by
  let c : Fin p → ℝ := fun j =>
    ∑ l ∈ Finset.univ.filter (fun l : Fin m => groupIdx p hp (idx l) = j), a l
  let A : ℝ := ∑ l : Fin m, a l
  let S : Finset (Fin p) := Finset.univ.image (fun l : Fin m => groupIdx p hp (idx l))
  have ha_nonneg : ∀ l : Fin m, 0 ≤ a l := fun l => le_trans (by norm_num) (ha_lo l)
  have hc_nonneg : ∀ j : Fin p, 0 ≤ c j := fun j =>
    Finset.sum_nonneg (fun l _ => ha_nonneg l)
  have hA_lo : (m : ℝ) / 2 ≤ A := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
      (f := fun _ => (1 / 2 : ℝ)) (g := a) (fun l _ => ha_lo l)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith
  have hsum_c : ∑ j : Fin p, c j = A := by
    have h := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin p)))
      (g := fun l => groupIdx p hp (idx l)) (f := a) (fun _ _ => Finset.mem_univ _)
    exact h
  have hc_zero : ∀ j : Fin p, j ∉ S → c j = 0 := by
    intro j hj
    have hemp : Finset.univ.filter (fun l : Fin m => groupIdx p hp (idx l) = j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro l _ hEq
      exact hj (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, hEq⟩)
    simp [c, hemp]
  have hS_card : S.card ≤ m := by
    calc S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
  have hsum_c_S : ∑ j ∈ S, c j = A := by
    rw [← hsum_c]
    exact Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => hc_zero j hj)
  have hsum_csq_S : ∑ j ∈ S, (c j) ^ 2 ≤ ∑ j : Fin p, (c j) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun j => sq_nonneg (c j))
  -- Cauchy-Schwarz on S.
  have hcs : A ^ 2 ≤ (m : ℝ) * ∑ j : Fin p, (c j) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) c
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    rw [hsum_c_S] at h1
    have hcardR : (S.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hS_card
    have hsq_nonneg : 0 ≤ ∑ j ∈ S, (c j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (c j))
    calc A ^ 2 ≤ (S.card : ℝ) * ∑ j ∈ S, (c j) ^ 2 := h1
      _ ≤ (m : ℝ) * ∑ j ∈ S, (c j) ^ 2 := mul_le_mul_of_nonneg_right hcardR hsq_nonneg
      _ ≤ (m : ℝ) * ∑ j : Fin p, (c j) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_csq_S (Nat.cast_nonneg m)
  -- Coordinate expression of the weighted sum.
  have hcoord : ∀ j : Fin p,
      (∑ l : Fin m, a l • simplexVec n p hp ν (idx l)) j = ν * (c j - A * piCoord n p j) := by
    intro j
    rw [sum_smul_apply]
    simp_rw [simplexVec_apply]
    have hrew : ∀ l : Fin m,
        a l * (ν * ((if groupIdx p hp (idx l) = j then (1 : ℝ) else 0) - piCoord n p j)) =
        ν * ((if groupIdx p hp (idx l) = j then a l else 0) - a l * piCoord n p j) := by
      intro l
      split_ifs <;> ring
    simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1
    congr 1
    rw [← Finset.sum_filter]
  -- Expand squared norm.
  rw [EuclideanSpace.norm_sq_eq]
  have hnorm_eq : ∑ j : Fin p, ‖(∑ l : Fin m, a l • simplexVec n p hp ν (idx l)) j‖ ^ 2 =
      ν ^ 2 * (∑ j : Fin p, (c j) ^ 2 - 2 * A * ∑ j : Fin p, c j * piCoord n p j +
        A ^ 2 * ∑ j : Fin p, (piCoord n p j) ^ 2) := by
    have hterm : ∀ j : Fin p,
        ‖(∑ l : Fin m, a l • simplexVec n p hp ν (idx l)) j‖ ^ 2 =
        ν ^ 2 * ((c j) ^ 2 - 2 * A * (c j * piCoord n p j) + A ^ 2 * (piCoord n p j) ^ 2) := by
      intro j
      rw [hcoord j, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hnorm_eq]
  -- Upper bound on cross term 2 * A * sum c_j pi_j.
  have hcross : ∑ j : Fin p, c j * piCoord n p j ≤ (2 / (p : ℝ)) * A := by
    calc ∑ j : Fin p, c j * piCoord n p j
        ≤ ∑ j : Fin p, c j * (2 / (p : ℝ)) := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            exact mul_le_mul_of_nonneg_left (piCoord_le_two_div_p hp hpn j) (hc_nonneg j)
      _ = (∑ j : Fin p, c j) * (2 / (p : ℝ)) := by rw [← Finset.sum_mul]
      _ = (2 / (p : ℝ)) * A := by rw [hsum_c, mul_comm]
  have hpi_sq_nonneg : 0 ≤ A ^ 2 * ∑ j : Fin p, (piCoord n p j) ^ 2 :=
    mul_nonneg (sq_nonneg A) (Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hm8R : 8 * (m : ℝ) ≤ (p : ℝ) := by exact_mod_cast hm8
  have hA_nonneg : 0 ≤ A := by linarith
  have hcs_div : A ^ 2 / (m : ℝ) ≤ ∑ j : Fin p, (c j) ^ 2 := by
    rw [div_le_iff₀ hm_pos]
    linarith
  have h4p : 4 / (p : ℝ) ≤ 1 / (2 * (m : ℝ)) := by
    rw [div_le_div_iff₀ hp_pos (by positivity)]
    linarith
  have hinner : (m : ℝ) / 8 ≤
      ∑ j : Fin p, (c j) ^ 2 - 2 * A * ∑ j : Fin p, c j * piCoord n p j +
        A ^ 2 * ∑ j : Fin p, (piCoord n p j) ^ 2 := by
    have hstep1 : 2 * A * ∑ j : Fin p, c j * piCoord n p j ≤ (4 / (p : ℝ)) * A ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hcross (by linarith : 0 ≤ 2 * A)
      have heq : 2 * A * (2 / (p : ℝ) * A) = (4 / (p : ℝ)) * A ^ 2 := by ring
      linarith
    have hstep2 : (4 / (p : ℝ)) * A ^ 2 ≤ (1 / (2 * (m : ℝ))) * A ^ 2 :=
      mul_le_mul_of_nonneg_right h4p (sq_nonneg A)
    have hstep3 : A ^ 2 / (m : ℝ) - (1 / (2 * (m : ℝ))) * A ^ 2 = A ^ 2 / (2 * (m : ℝ)) := by
      field_simp [ne_of_gt hm_pos]
      ring
    have hstep4 : (m : ℝ) / 8 ≤ A ^ 2 / (2 * (m : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) (by positivity)]
      nlinarith
    linarith
  calc ((m : ℝ) / 8) * ν ^ 2 = ν ^ 2 * ((m : ℝ) / 8) := mul_comm _ _
    _ ≤ ν ^ 2 * (∑ j : Fin p, (c j) ^ 2 - 2 * A * ∑ j : Fin p, c j * piCoord n p j +
        A ^ 2 * ∑ j : Fin p, (piCoord n p j) ^ 2) :=
        mul_le_mul_of_nonneg_left hinner (sq_nonneg ν)

-- Basic calculus lemmas for EuclideanSpace norm-squared.

lemma norm_sq_eq_sum_sq {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    ‖x‖ ^ 2 = ∑ j : Fin p, (x j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Real.norm_eq_abs, sq_abs]

lemma inner_eq_sum_mul {p : ℕ} (x y : EuclideanSpace ℝ (Fin p)) :
    inner ℝ x y = ∑ j : Fin p, x j * y j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [mul_comm]

noncomputable def coordCLM {p : ℕ} (j : Fin p) : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ :=
  EuclideanSpace.proj j

lemma coordCLM_apply {p : ℕ} (j : Fin p) (x : EuclideanSpace ℝ (Fin p)) :
    coordCLM j x = x j := rfl

lemma contDiff_norm_sq {p : ℕ} :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin p) => ‖x‖ ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin p) => ‖x‖ ^ 2) =
      fun x => ∑ j : Fin p, (coordCLM j x) ^ 2 := by
    ext x
    exact norm_sq_eq_sum_sq x
  rw [heq]
  exact ContDiff.sum (fun j _ => (coordCLM j).contDiff.pow 2)

lemma hasFDerivAt_norm_sq {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin p) => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hsub : ∀ h : EuclideanSpace ℝ (Fin p),
      ‖x + h‖ ^ 2 - ‖x‖ ^ 2 - ((2 : ℝ) • innerSL ℝ x) h = ‖h‖ ^ 2 := by
    intro h
    rw [norm_add_sq_real]
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply, smul_eq_mul]
    ring
  simp_rw [hsub]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨c, hc, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖), sq]
  exact mul_le_mul_of_nonneg_right (le_of_lt hh) (norm_nonneg h)

-- Lemma 2: Smooth radial saturation function psi on R^p.

noncomputable def psi {p : ℕ} (c0 Rx : ℝ) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  c0 * Rx ^ 2 * (‖x‖ ^ 2 / (Rx ^ 2 + ‖x‖ ^ 2))

noncomputable def gradPsi {p : ℕ} (c0 Rx : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  (2 * c0 * Rx ^ 4 / (Rx ^ 2 + ‖x‖ ^ 2) ^ 2) • x

noncomputable def hessPsi {p : ℕ} (c0 Rx : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  (2 * c0 * Rx ^ 4 / (Rx ^ 2 + ‖x‖ ^ 2) ^ 2) • ContinuousLinearMap.id ℝ _ -
  (8 * c0 * Rx ^ 4 / (Rx ^ 2 + ‖x‖ ^ 2) ^ 3) • ((innerSL ℝ x).smulRight x)

lemma denom_psi_pos {p : ℕ} {Rx : ℝ} (hRx : 0 < Rx) (x : EuclideanSpace ℝ (Fin p)) :
    0 < Rx ^ 2 + ‖x‖ ^ 2 := by
  positivity

lemma contDiff_psi {p : ℕ} (c0 : ℝ) {Rx : ℝ} (hRx : 0 < Rx) :
    ContDiff ℝ ⊤ (psi (p := p) c0 Rx) := by
  unfold psi
  refine contDiff_const.mul (contDiff_norm_sq.div (contDiff_const.add contDiff_norm_sq) ?_)
  intro x
  exact ne_of_gt (denom_psi_pos hRx x)

lemma psi_zero {p : ℕ} (c0 Rx : ℝ) : psi (p := p) c0 Rx 0 = 0 := by
  simp [psi]

lemma psi_nonneg {p : ℕ} {c0 Rx : ℝ} (hc0 : 0 ≤ c0) (hRx : 0 < Rx)
    (x : EuclideanSpace ℝ (Fin p)) : 0 ≤ psi c0 Rx x := by
  unfold psi
  have hd : 0 < Rx ^ 2 + ‖x‖ ^ 2 := denom_psi_pos hRx x
  positivity

lemma psi_lt {p : ℕ} {c0 Rx : ℝ} (hc0 : 0 < c0) (hRx : 0 < Rx)
    (x : EuclideanSpace ℝ (Fin p)) : psi c0 Rx x < c0 * Rx ^ 2 := by
  unfold psi
  have hd : 0 < Rx ^ 2 + ‖x‖ ^ 2 := denom_psi_pos hRx x
  have hfrac : ‖x‖ ^ 2 / (Rx ^ 2 + ‖x‖ ^ 2) < 1 := by
    rw [div_lt_one hd]
    nlinarith
  have hcR : 0 < c0 * Rx ^ 2 := by positivity
  nlinarith

lemma psi_ge_half_of_norm_ge {p : ℕ} {c0 Rx : ℝ} (hc0 : 0 ≤ c0) (hRx : 0 < Rx)
    {x : EuclideanSpace ℝ (Fin p)} (hx : Rx ≤ ‖x‖) :
    (1 / 2 : ℝ) * c0 * Rx ^ 2 ≤ psi c0 Rx x := by
  unfold psi
  have hd : 0 < Rx ^ 2 + ‖x‖ ^ 2 := denom_psi_pos hRx x
  have hsq : Rx ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith
  have hfrac : (1 / 2 : ℝ) ≤ ‖x‖ ^ 2 / (Rx ^ 2 + ‖x‖ ^ 2) := by
    rw [le_div_iff₀ hd]
    nlinarith
  have hcR : 0 ≤ c0 * Rx ^ 2 := by positivity
  nlinarith

lemma gradPsi_zero {p : ℕ} (c0 Rx : ℝ) : gradPsi (p := p) c0 Rx 0 = 0 := by
  simp [gradPsi]

lemma hasFDerivAt_psi {p : ℕ} (c0 : ℝ) {Rx : ℝ} (hRx : 0 < Rx)
    (x : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (psi c0 Rx) (innerSL ℝ (gradPsi c0 Rx x)) x := by
  have hd : 0 < Rx ^ 2 + ‖x‖ ^ 2 := denom_psi_pos hRx x
  have hd_ne : Rx ^ 2 + ‖x‖ ^ 2 ≠ 0 := ne_of_gt hd
  let g : ℝ → ℝ := fun r => c0 * Rx ^ 2 * (r / (Rx ^ 2 + r))
  have hg : HasDerivAt g (c0 * Rx ^ 4 / (Rx ^ 2 + ‖x‖ ^ 2) ^ 2) (‖x‖ ^ 2) := by
    have hid : HasDerivAt (fun r : ℝ => r) 1 (‖x‖ ^ 2) := hasDerivAt_id (‖x‖ ^ 2)
    have hden : HasDerivAt (fun r : ℝ => Rx ^ 2 + r) 1 (‖x‖ ^ 2) := by
      simpa using hid.const_add (Rx ^ 2)
    have hdiv : HasDerivAt (fun r : ℝ => r / (Rx ^ 2 + r))
        ((1 * (Rx ^ 2 + ‖x‖ ^ 2) - ‖x‖ ^ 2 * 1) / (Rx ^ 2 + ‖x‖ ^ 2) ^ 2) (‖x‖ ^ 2) :=
      hid.div hden hd_ne
    have hmul : HasDerivAt g (c0 * Rx ^ 2 *
        ((1 * (Rx ^ 2 + ‖x‖ ^ 2) - ‖x‖ ^ 2 * 1) / (Rx ^ 2 + ‖x‖ ^ 2) ^ 2)) (‖x‖ ^ 2) :=
      hdiv.const_mul (c0 * Rx ^ 2)
    convert hmul using 1
    field_simp [hd_ne]
    ring
  have hcomp := HasDerivAt.comp_hasFDerivAt x hg (hasFDerivAt_norm_sq x)
  have heq_fn : g ∘ (fun z : EuclideanSpace ℝ (Fin p) => ‖z‖ ^ 2) = psi c0 Rx := rfl
  rw [heq_fn] at hcomp
  convert hcomp using 1
  ext h
  simp only [gradPsi, innerSL_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    real_inner_smul_left]
  ring

lemma hasFDerivAt_gradPsi {p : ℕ} (c0 : ℝ) {Rx : ℝ} (hRx : 0 < Rx)
    (x : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (gradPsi c0 Rx) (hessPsi c0 Rx x) x := by
  have hd : 0 < Rx ^ 2 + ‖x‖ ^ 2 := denom_psi_pos hRx x
  have hd_ne : Rx ^ 2 + ‖x‖ ^ 2 ≠ 0 := ne_of_gt hd
  let a : ℝ → ℝ := fun r => 2 * c0 * Rx ^ 4 / (Rx ^ 2 + r) ^ 2
  have ha : HasDerivAt a (-4 * c0 * Rx ^ 4 / (Rx ^ 2 + ‖x‖ ^ 2) ^ 3) (‖x‖ ^ 2) := by
    have h1 : HasDerivAt (fun r : ℝ => Rx ^ 2 + r) 1 (‖x‖ ^ 2) := by
      simpa using (hasDerivAt_id (‖x‖ ^ 2)).const_add (Rx ^ 2)
    have hpow : HasDerivAt (fun r : ℝ => (Rx ^ 2 + r) ^ 2) (2 * (Rx ^ 2 + ‖x‖ ^ 2)) (‖x‖ ^ 2) := by
      have hp := h1.pow 2
      convert hp using 1
      ring
    have hdiv := (hasDerivAt_const (‖x‖ ^ 2) (2 * c0 * Rx ^ 4)).div hpow (pow_ne_zero 2 hd_ne)
    convert hdiv using 1
    field_simp [hd_ne]
    ring
  have ha_comp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin p) => a (‖z‖ ^ 2))
      ((-4 * c0 * Rx ^ 4 / (Rx ^ 2 + ‖x‖ ^ 2) ^ 3) • ((2 : ℝ) • innerSL ℝ x)) x := by
    have hc := HasDerivAt.comp_hasFDerivAt x ha (hasFDerivAt_norm_sq x)
    exact hc
  have hsmul := ha_comp.smul (hasFDerivAt_id x)
  convert hsmul using 1
  ext u j
  simp only [hessPsi, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply, smul_eq_mul, a, id_eq,
    PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
  ring

lemma norm_gradPsi_le {p : ℕ} {c0 Rx : ℝ} (hc0 : 0 ≤ c0) (hRx : 0 < Rx)
    (x : EuclideanSpace ℝ (Fin p)) :
    ‖gradPsi c0 Rx x‖ ≤ c0 * Rx := by
  unfold gradPsi
  rw [norm_smul, Real.norm_eq_abs]
  have hd : 0 < Rx ^ 2 + ‖x‖ ^ 2 := denom_psi_pos hRx x
  have hcoeff_nonneg : 0 ≤ 2 * c0 * Rx ^ 4 / (Rx ^ 2 + ‖x‖ ^ 2) ^ 2 := by positivity
  rw [abs_of_nonneg hcoeff_nonneg]
  have hpoly : 2 * Rx ^ 3 * ‖x‖ ≤ (Rx ^ 2 + ‖x‖ ^ 2) ^ 2 := by
    have hident : (Rx ^ 2 + ‖x‖ ^ 2) ^ 2 - 2 * Rx ^ 3 * ‖x‖ =
        Rx ^ 2 * (Rx - ‖x‖) ^ 2 + Rx ^ 2 * ‖x‖ ^ 2 + ‖x‖ ^ 4 := by ring
    nlinarith [sq_nonneg (Rx - ‖x‖), sq_nonneg (Rx * ‖x‖), sq_nonneg (‖x‖ ^ 2)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hd)]
  have hmul := mul_le_mul_of_nonneg_left hpoly (mul_nonneg hc0 (le_of_lt hRx))
  have heq : c0 * Rx * (2 * Rx ^ 3 * ‖x‖) = 2 * c0 * Rx ^ 4 * ‖x‖ := by ring
  linarith

lemma hessPsi_symm {p : ℕ} (c0 Rx : ℝ) (x u v : EuclideanSpace ℝ (Fin p)) :
    inner ℝ (hessPsi c0 Rx x u) v = inner ℝ u (hessPsi c0 Rx x v) := by
  simp only [hessPsi, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u x]
  ring

lemma abs_inner_hessPsi_le {p : ℕ} {c0 Rx : ℝ} (hc0 : 0 ≤ c0) (hRx : 0 < Rx)
    (x u : EuclideanSpace ℝ (Fin p)) :
    |inner ℝ u (hessPsi c0 Rx x u)| ≤ 2 * c0 * ‖u‖ ^ 2 := by
  have hd : 0 < Rx ^ 2 + ‖x‖ ^ 2 := denom_psi_pos hRx x
  have hd_ne : Rx ^ 2 + ‖x‖ ^ 2 ≠ 0 := ne_of_gt hd
  have hquad : inner ℝ u (hessPsi c0 Rx x u) =
      (2 * c0 * Rx ^ 4 / (Rx ^ 2 + ‖x‖ ^ 2) ^ 3) *
        ((Rx ^ 2 + ‖x‖ ^ 2) * ‖u‖ ^ 2 - 4 * (inner ℝ x u) ^ 2) := by
    simp only [hessPsi, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm u x]
    field_simp [hd_ne]
    ring
  rw [hquad, abs_mul]
  have hcoeff_nonneg : 0 ≤ 2 * c0 * Rx ^ 4 / (Rx ^ 2 + ‖x‖ ^ 2) ^ 3 := by positivity
  rw [abs_of_nonneg hcoeff_nonneg]
  have hcs : (inner ℝ x u) ^ 2 ≤ ‖x‖ ^ 2 * ‖u‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm x u
    have h2 : |inner ℝ x u| ^ 2 ≤ (‖x‖ * ‖u‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    simpa [sq_abs, mul_pow] using h2
  have hupper : Rx ^ 4 * ((Rx ^ 2 + ‖x‖ ^ 2) * ‖u‖ ^ 2 - 4 * (inner ℝ x u) ^ 2) ≤
      (Rx ^ 2 + ‖x‖ ^ 2) ^ 3 * ‖u‖ ^ 2 := by
    have h1 : (Rx ^ 2 + ‖x‖ ^ 2) * ‖u‖ ^ 2 - 4 * (inner ℝ x u) ^ 2 ≤
        (Rx ^ 2 + ‖x‖ ^ 2) * ‖u‖ ^ 2 := by nlinarith [sq_nonneg (inner ℝ x u)]
    have h2 : Rx ^ 4 ≤ (Rx ^ 2 + ‖x‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖x‖]
    have h3 : 0 ≤ (Rx ^ 2 + ‖x‖ ^ 2) * ‖u‖ ^ 2 := by positivity
    nlinarith [pow_nonneg (le_of_lt hRx) 4]
  have hlower : -((Rx ^ 2 + ‖x‖ ^ 2) ^ 3 * ‖u‖ ^ 2) ≤
      Rx ^ 4 * ((Rx ^ 2 + ‖x‖ ^ 2) * ‖u‖ ^ 2 - 4 * (inner ℝ x u) ^ 2) := by
    have h1 : (Rx ^ 2 - 3 * ‖x‖ ^ 2) * ‖u‖ ^ 2 ≤
        (Rx ^ 2 + ‖x‖ ^ 2) * ‖u‖ ^ 2 - 4 * (inner ℝ x u) ^ 2 := by nlinarith
    have hpoly : 0 ≤ (Rx ^ 2 + ‖x‖ ^ 2) ^ 3 + Rx ^ 4 * (Rx ^ 2 - 3 * ‖x‖ ^ 2) := by
      have hident : (Rx ^ 2 + ‖x‖ ^ 2) ^ 3 + Rx ^ 4 * (Rx ^ 2 - 3 * ‖x‖ ^ 2) =
          2 * Rx ^ 6 + 3 * Rx ^ 2 * ‖x‖ ^ 4 + ‖x‖ ^ 6 := by ring
      rw [hident]
      positivity
    have h2 : 0 ≤ ((Rx ^ 2 + ‖x‖ ^ 2) ^ 3 + Rx ^ 4 * (Rx ^ 2 - 3 * ‖x‖ ^ 2)) * ‖u‖ ^ 2 :=
      mul_nonneg hpoly (sq_nonneg ‖u‖)
    nlinarith [pow_nonneg (le_of_lt hRx) 4]
  have habs : Rx ^ 4 * |(Rx ^ 2 + ‖x‖ ^ 2) * ‖u‖ ^ 2 - 4 * (inner ℝ x u) ^ 2| ≤
      (Rx ^ 2 + ‖x‖ ^ 2) ^ 3 * ‖u‖ ^ 2 := by
    rw [← abs_of_nonneg (pow_nonneg (le_of_lt hRx) 4), ← abs_mul, abs_le]
    exact ⟨hlower, hupper⟩
  have hmain : (2 * c0 * Rx ^ 4 / (Rx ^ 2 + ‖x‖ ^ 2) ^ 3) *
      |(Rx ^ 2 + ‖x‖ ^ 2) * ‖u‖ ^ 2 - 4 * (inner ℝ x u) ^ 2| =
      (2 * c0) * (Rx ^ 4 * |(Rx ^ 2 + ‖x‖ ^ 2) * ‖u‖ ^ 2 - 4 * (inner ℝ x u) ^ 2| /
        (Rx ^ 2 + ‖x‖ ^ 2) ^ 3) := by ring
  rw [hmain]
  have hdiv : Rx ^ 4 * |(Rx ^ 2 + ‖x‖ ^ 2) * ‖u‖ ^ 2 - 4 * (inner ℝ x u) ^ 2| /
      (Rx ^ 2 + ‖x‖ ^ 2) ^ 3 ≤ ‖u‖ ^ 2 := by
    rw [div_le_iff₀ (pow_pos hd 3)]
    linarith [habs]
  nlinarith

-- Lemma 2: Smooth scalar saturation function chi on R.

noncomputable def chi (Ry y : ℝ) : ℝ :=
  Ry * y / Real.sqrt (Ry ^ 2 + y ^ 2)

noncomputable def chi' (Ry y : ℝ) : ℝ :=
  Ry ^ 3 / (Real.sqrt (Ry ^ 2 + y ^ 2)) ^ 3

noncomputable def chi'' (Ry y : ℝ) : ℝ :=
  -3 * Ry ^ 3 * y / (Real.sqrt (Ry ^ 2 + y ^ 2)) ^ 5

lemma sqrt_chi_pos {Ry : ℝ} (hRy : 0 < Ry) (y : ℝ) :
    0 < Real.sqrt (Ry ^ 2 + y ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

lemma sq_sqrt_chi (Ry y : ℝ) :
    (Real.sqrt (Ry ^ 2 + y ^ 2)) ^ 2 = Ry ^ 2 + y ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma contDiff_chi {Ry : ℝ} (hRy : 0 < Ry) : ContDiff ℝ ⊤ (chi Ry) := by
  unfold chi
  have hinner : ContDiff ℝ ⊤ (fun y : ℝ => Ry ^ 2 + y ^ 2) :=
    contDiff_const.add (contDiff_id.pow 2)
  have hsqrt : ContDiff ℝ ⊤ (fun y : ℝ => Real.sqrt (Ry ^ 2 + y ^ 2)) :=
    hinner.sqrt (fun y => by positivity)
  exact (contDiff_const.mul contDiff_id).div hsqrt (fun y => ne_of_gt (sqrt_chi_pos hRy y))

lemma chi_zero (Ry : ℝ) : chi Ry 0 = 0 := by
  simp [chi]

lemma abs_chi_lt {Ry : ℝ} (hRy : 0 < Ry) (y : ℝ) : |chi Ry y| < Ry := by
  unfold chi
  have hs : 0 < Real.sqrt (Ry ^ 2 + y ^ 2) := sqrt_chi_pos hRy y
  rw [abs_div, abs_mul, abs_of_pos hRy, abs_of_pos hs, div_lt_iff₀ hs]
  have h1 : |y| < Real.sqrt (Ry ^ 2 + y ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg y) (by nlinarith)
  nlinarith

lemma hasDerivAt_sqrt_chi {Ry : ℝ} (hRy : 0 < Ry) (y : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sqrt (Ry ^ 2 + t ^ 2))
      (y / Real.sqrt (Ry ^ 2 + y ^ 2)) y := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
    convert hasDerivAt_pow 2 y using 1
    ring
  have hinner : HasDerivAt (fun t : ℝ => Ry ^ 2 + t ^ 2) (2 * y) y := by
    convert (hasDerivAt_const y (Ry ^ 2)).add hsq using 1
    ring
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (Ry ^ 2 + y ^ 2))) (Ry ^ 2 + y ^ 2) :=
    Real.hasDerivAt_sqrt (by positivity)
  have hcomp := hsqrt.comp y hinner
  convert hcomp using 1
  have hs : Real.sqrt (Ry ^ 2 + y ^ 2) ≠ 0 := ne_of_gt (sqrt_chi_pos hRy y)
  field_simp [hs]

lemma hasDerivAt_chi {Ry : ℝ} (hRy : 0 < Ry) (y : ℝ) :
    HasDerivAt (chi Ry) (chi' Ry y) y := by
  unfold chi chi'
  have hs : 0 < Real.sqrt (Ry ^ 2 + y ^ 2) := sqrt_chi_pos hRy y
  have hs_ne : Real.sqrt (Ry ^ 2 + y ^ 2) ≠ 0 := ne_of_gt hs
  have hnum : HasDerivAt (fun t : ℝ => Ry * t) Ry y := by
    simpa using (hasDerivAt_id y).const_mul Ry
  have hdiv := hnum.div (hasDerivAt_sqrt_chi hRy y) hs_ne
  convert hdiv using 1
  have hsq : (Real.sqrt (Ry ^ 2 + y ^ 2)) ^ 2 = Ry ^ 2 + y ^ 2 := sq_sqrt_chi Ry y
  field_simp [hs_ne]
  nlinarith [hsq]

lemma hasDerivAt_chi' {Ry : ℝ} (hRy : 0 < Ry) (y : ℝ) :
    HasDerivAt (chi' Ry) (chi'' Ry y) y := by
  unfold chi' chi''
  have hs : 0 < Real.sqrt (Ry ^ 2 + y ^ 2) := sqrt_chi_pos hRy y
  have hs_ne : Real.sqrt (Ry ^ 2 + y ^ 2) ≠ 0 := ne_of_gt hs
  have hden : HasDerivAt (fun t : ℝ => (Real.sqrt (Ry ^ 2 + t ^ 2)) ^ 3)
      (3 * (Real.sqrt (Ry ^ 2 + y ^ 2)) ^ 2 * (y / Real.sqrt (Ry ^ 2 + y ^ 2))) y := by
    simpa using (hasDerivAt_sqrt_chi hRy y).pow 3
  have hdiv := (hasDerivAt_const y (Ry ^ 3)).div hden (pow_ne_zero 3 hs_ne)
  convert hdiv using 1
  field_simp [hs_ne]
  ring

lemma chi'_pos {Ry : ℝ} (hRy : 0 < Ry) (y : ℝ) : 0 < chi' Ry y := by
  unfold chi'
  have hs : 0 < Real.sqrt (Ry ^ 2 + y ^ 2) := sqrt_chi_pos hRy y
  positivity

lemma chi'_le_one {Ry : ℝ} (hRy : 0 < Ry) (y : ℝ) : chi' Ry y ≤ 1 := by
  unfold chi'
  have hs : 0 < Real.sqrt (Ry ^ 2 + y ^ 2) := sqrt_chi_pos hRy y
  rw [div_le_one (pow_pos hs 3)]
  have hle : Ry ≤ Real.sqrt (Ry ^ 2 + y ^ 2) := by
    have hsq : Ry ^ 2 ≤ Ry ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
    calc Ry = Real.sqrt (Ry ^ 2) := (Real.sqrt_sq (le_of_lt hRy)).symm
      _ ≤ Real.sqrt (Ry ^ 2 + y ^ 2) := Real.sqrt_le_sqrt hsq
  exact pow_le_pow_left₀ (le_of_lt hRy) hle 3

lemma chi'_even (Ry y : ℝ) : chi' Ry (-y) = chi' Ry y := by
  unfold chi'
  simp

lemma one_third_le_chi'_of_abs_le {Ry : ℝ} (hRy : 0 < Ry) {y : ℝ} (hy : |y| ≤ Ry) :
    (1 / 3 : ℝ) ≤ chi' Ry y := by
  unfold chi'
  have hs : 0 < Real.sqrt (Ry ^ 2 + y ^ 2) := sqrt_chi_pos hRy y
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) (pow_pos hs 3)]
  have hysq : y ^ 2 ≤ Ry ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg y) hy 2
    simpa [sq_abs] using h
  have hs_sq : (Real.sqrt (Ry ^ 2 + y ^ 2)) ^ 2 ≤ 2 * Ry ^ 2 := by
    rw [sq_sqrt_chi]
    linarith
  have hs6 : ((Real.sqrt (Ry ^ 2 + y ^ 2)) ^ 3) ^ 2 ≤ (3 * Ry ^ 3) ^ 2 := by
    have hcube : ((Real.sqrt (Ry ^ 2 + y ^ 2)) ^ 2) ^ 3 ≤ (2 * Ry ^ 2) ^ 3 :=
      pow_le_pow_left₀ (sq_nonneg _) hs_sq 3
    have heq1 : ((Real.sqrt (Ry ^ 2 + y ^ 2)) ^ 3) ^ 2 = ((Real.sqrt (Ry ^ 2 + y ^ 2)) ^ 2) ^ 3 := by
      ring
    rw [heq1]
    have h2 : (2 * Ry ^ 2) ^ 3 ≤ (3 * Ry ^ 3) ^ 2 := by
      have hpos : 0 ≤ Ry ^ 6 := by positivity
      nlinarith [show (2 * Ry ^ 2) ^ 3 = 8 * Ry ^ 6 by ring,
                 show (3 * Ry ^ 3) ^ 2 = 9 * Ry ^ 6 by ring]
    linarith
  nlinarith [pow_pos hs 3, pow_pos hRy 3]

lemma abs_chi''_le {Ry : ℝ} (hRy : 0 < Ry) (y : ℝ) : |chi'' Ry y| ≤ 1 / Ry := by
  unfold chi''
  have hs : 0 < Real.sqrt (Ry ^ 2 + y ^ 2) := sqrt_chi_pos hRy y
  rw [abs_div, abs_of_pos (pow_pos hs 5), div_le_div_iff₀ (pow_pos hs 5) hRy]
  have h1 : |-3 * Ry ^ 3 * y| * Ry = 3 * Ry ^ 4 * |y| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (pow_pos hRy 3)]
    ring
  rw [h1, one_mul]
  have hsq : (3 * Ry ^ 4 * |y|) ^ 2 ≤ ((Real.sqrt (Ry ^ 2 + y ^ 2)) ^ 5) ^ 2 := by
    have heq1 : (3 * Ry ^ 4 * |y|) ^ 2 = 9 * Ry ^ 8 * y ^ 2 := by
      rw [mul_pow, sq_abs]
      ring
    have heq2 : ((Real.sqrt (Ry ^ 2 + y ^ 2)) ^ 5) ^ 2 = (Ry ^ 2 + y ^ 2) ^ 5 := by
      have h2 : ((Real.sqrt (Ry ^ 2 + y ^ 2)) ^ 5) ^ 2 = ((Real.sqrt (Ry ^ 2 + y ^ 2)) ^ 2) ^ 5 := by
        ring
      rw [h2, sq_sqrt_chi]
    rw [heq1, heq2]
    have hident : (Ry ^ 2 + y ^ 2) ^ 5 - 9 * Ry ^ 8 * y ^ 2 =
        Ry ^ 6 * (Ry ^ 2 - 3 * y ^ 2) ^ 2 + 2 * Ry ^ 8 * y ^ 2 + Ry ^ 6 * y ^ 4 +
        10 * Ry ^ 4 * y ^ 6 + 5 * Ry ^ 2 * y ^ 8 + y ^ 10 := by ring
    have hnonneg : 0 ≤ (Ry ^ 2 + y ^ 2) ^ 5 - 9 * Ry ^ 8 * y ^ 2 := by
      rw [hident]
      positivity
    linarith
  nlinarith [pow_pos hs 5, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (pow_nonneg (le_of_lt hRy) 4)) (abs_nonneg y)]

-- Canonical Euclidean gradient via Riesz representation of the Frechet derivative.

noncomputable def grad {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f w)

lemma toDual_eq_innerSL {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) g = innerSL ℝ g := by
  ext h
  simp [InnerProductSpace.toDual_apply, innerSL_apply]

lemma grad_eq_of_hasFDerivAt {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g w : EuclideanSpace ℝ (Fin d)} (hf : HasFDerivAt f (innerSL ℝ g) w) :
    grad f w = g := by
  unfold grad
  rw [hf.fderiv, ← toDual_eq_innerSL]
  simp

noncomputable def avgObj {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n, f i w

lemma hasFDerivAt_avgObj {n d : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : Fin n, HasFDerivAt (f i) (innerSL ℝ (g i)) w) :
    HasFDerivAt (avgObj f) (innerSL ℝ (((n : ℝ)⁻¹) • ∑ i : Fin n, g i)) w := by
  have hsum : HasFDerivAt (fun z => ∑ i : Fin n, f i z)
      (∑ i : Fin n, innerSL ℝ (g i)) w := by
    convert HasFDerivAt.sum (u := (Finset.univ : Finset (Fin n))) (fun i _ => hf i) using 1
    ext z
    simp
  have hmul : HasFDerivAt (fun z => ((n : ℝ)⁻¹) * ∑ i : Fin n, f i z)
      (((n : ℝ)⁻¹) • ∑ i : Fin n, innerSL ℝ (g i)) w :=
    hsum.const_mul ((n : ℝ)⁻¹)
  convert hmul using 1
  ext h
  simp only [innerSL_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    smul_eq_mul, real_inner_smul_left, sum_inner]

lemma grad_avgObj_eq {n d : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : Fin n, HasFDerivAt (f i) (innerSL ℝ (g i)) w) :
    grad (avgObj f) w = ((n : ℝ)⁻¹) • ∑ i : Fin n, g i :=
  grad_eq_of_hasFDerivAt (hasFDerivAt_avgObj hf)

-- Orthogonal block decomposition of EuclideanSpace R (Fin d) for p + 3 <= d.

lemma sum_fin_decomp {p d : ℕ} (hp3 : p + 3 ≤ d) (g : Fin d → ℝ) :
    ∑ k : Fin d, g k =
      (∑ j : Fin p, g ⟨j.val, by omega⟩) +
      g ⟨p, by omega⟩ + g ⟨p + 1, by omega⟩ + g ⟨p + 2, by omega⟩ +
      ∑ j : Fin (d - p - 3), g ⟨p + 3 + j.val, by omega⟩ := by
  let extG : ℕ → ℝ := fun k => if hk : k < d then g ⟨k, hk⟩ else 0
  have hmain : ∑ k : Fin d, g k = ∑ k ∈ Finset.range d, extG k := by
    rw [← Fin.sum_univ_eq_sum_range extG d]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [extG, k.isLt]
  rw [hmain]
  have hd_eq : d = (((p + 1) + 1) + 1) + (d - p - 3) := by omega
  conv_lhs => rw [hd_eq]
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  simp only [Finset.sum_range_one, add_zero]
  have h1 : ∑ k ∈ Finset.range p, extG k = ∑ j : Fin p, g ⟨j.val, by omega⟩ := by
    rw [← Fin.sum_univ_eq_sum_range extG p]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hjd : j.val < d := by omega
    simp [extG, hjd]
  have h2 : extG p = g ⟨p, by omega⟩ := by
    have hlt : p < d := by omega
    simp [extG, hlt]
  have h3 : extG (p + 1) = g ⟨p + 1, by omega⟩ := by
    have hlt : p + 1 < d := by omega
    simp [extG, hlt]
  have h4 : extG (p + 1 + 1) = g ⟨p + 2, by omega⟩ := by
    have hlt : p + 2 < d := by omega
    simp [extG, hlt]
  have h5 : ∑ k ∈ Finset.range (d - p - 3), extG (p + 1 + 1 + 1 + k) =
      ∑ j : Fin (d - p - 3), g ⟨p + 3 + j.val, by omega⟩ := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => extG (p + 1 + 1 + 1 + k)) (d - p - 3)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hkd : p + 3 + j.val < d := by omega
    have heq : p + 1 + 1 + 1 + j.val = p + 3 + j.val := by omega
    simp [extG, heq, hkd]
  rw [h1, h2, h3, h4, h5]

noncomputable def projX {p d : ℕ} (hp3 : p + 3 ≤ d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearMap.mkContinuous
    { toFun := fun w => (WithLp.equiv 2 (Fin p → ℝ)).symm (fun j => w ⟨j.val, by omega⟩)
      map_add' := fun _ _ => by ext j; rfl
      map_smul' := fun _ _ => by ext j; rfl }
    1
    (fun w => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      have hsq : ‖((WithLp.equiv 2 (Fin p → ℝ)).symm (fun j : Fin p => w ⟨j.val, by omega⟩))‖ ^ 2 ≤
          ‖w‖ ^ 2 := by
        rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq, sum_fin_decomp hp3]
        have hnonneg : 0 ≤ (w ⟨p, by omega⟩) ^ 2 + (w ⟨p + 1, by omega⟩) ^ 2 +
            (w ⟨p + 2, by omega⟩) ^ 2 +
            ∑ j : Fin (d - p - 3), (w ⟨p + 3 + j.val, by omega⟩) ^ 2 := by
          have hsum : 0 ≤ ∑ j : Fin (d - p - 3), (w ⟨p + 3 + j.val, by omega⟩) ^ 2 :=
            Finset.sum_nonneg (fun j _ => sq_nonneg _)
          nlinarith [sq_nonneg (w ⟨p, by omega⟩), sq_nonneg (w ⟨p + 1, by omega⟩),
            sq_nonneg (w ⟨p + 2, by omega⟩)]
        have hmatch : ∑ j : Fin p,
            ((WithLp.equiv 2 (Fin p → ℝ)).symm (fun j : Fin p => w ⟨j.val, by omega⟩) j) ^ 2 =
            ∑ j : Fin p, (w ⟨j.val, by omega⟩) ^ 2 := rfl
        linarith
      nlinarith [norm_nonneg w,
        norm_nonneg ((WithLp.equiv 2 (Fin p → ℝ)).symm (fun j : Fin p => w ⟨j.val, by omega⟩))])

noncomputable def projY {p d : ℕ} (hp3 : p + 3 ≤ d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  coordCLM ⟨p, by omega⟩

noncomputable def projZ1 {p d : ℕ} (hp3 : p + 3 ≤ d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  coordCLM ⟨p + 1, by omega⟩

noncomputable def projZ2 {p d : ℕ} (hp3 : p + 3 ≤ d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  coordCLM ⟨p + 2, by omega⟩

noncomputable def projZeta {p d : ℕ} (hp3 : p + 3 ≤ d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - p - 3)) :=
  LinearMap.mkContinuous
    { toFun := fun w =>
        (WithLp.equiv 2 (Fin (d - p - 3) → ℝ)).symm (fun j => w ⟨p + 3 + j.val, by omega⟩)
      map_add' := fun _ _ => by ext j; rfl
      map_smul' := fun _ _ => by ext j; rfl }
    1
    (fun w => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      have hsq : ‖((WithLp.equiv 2 (Fin (d - p - 3) → ℝ)).symm
            (fun j : Fin (d - p - 3) => w ⟨p + 3 + j.val, by omega⟩))‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq, sum_fin_decomp hp3]
        have hsum : 0 ≤ ∑ j : Fin p, (w ⟨j.val, by omega⟩) ^ 2 :=
          Finset.sum_nonneg (fun j _ => sq_nonneg _)
        have hmatch : ∑ j : Fin (d - p - 3),
            ((WithLp.equiv 2 (Fin (d - p - 3) → ℝ)).symm
              (fun j : Fin (d - p - 3) => w ⟨p + 3 + j.val, by omega⟩) j) ^ 2 =
            ∑ j : Fin (d - p - 3), (w ⟨p + 3 + j.val, by omega⟩) ^ 2 := rfl
        nlinarith [sq_nonneg (w ⟨p, by omega⟩), sq_nonneg (w ⟨p + 1, by omega⟩),
          sq_nonneg (w ⟨p + 2, by omega⟩)]
      nlinarith [norm_nonneg w,
        norm_nonneg ((WithLp.equiv 2 (Fin (d - p - 3) → ℝ)).symm
          (fun j : Fin (d - p - 3) => w ⟨p + 3 + j.val, by omega⟩))])

lemma inner_decomp {p d : ℕ} (hp3 : p + 3 ≤ d) (w w' : EuclideanSpace ℝ (Fin d)) :
    inner ℝ w w' =
      inner ℝ (projX hp3 w) (projX hp3 w') +
      projY hp3 w * projY hp3 w' +
      projZ1 hp3 w * projZ1 hp3 w' +
      projZ2 hp3 w * projZ2 hp3 w' +
      inner ℝ (projZeta hp3 w) (projZeta hp3 w') := by
  rw [inner_eq_sum_mul, sum_fin_decomp hp3, inner_eq_sum_mul, inner_eq_sum_mul]
  rfl

lemma norm_sq_decomp {p d : ℕ} (hp3 : p + 3 ≤ d) (w : EuclideanSpace ℝ (Fin d)) :
    ‖w‖ ^ 2 =
      ‖projX hp3 w‖ ^ 2 +
      (projY hp3 w) ^ 2 +
      (projZ1 hp3 w) ^ 2 +
      (projZ2 hp3 w) ^ 2 +
      ‖projZeta hp3 w‖ ^ 2 := by
  have h := inner_decomp hp3 w w
  simp only [real_inner_self_eq_norm_sq] at h
  linarith [sq (projY hp3 w), sq (projZ1 hp3 w), sq (projZ2 hp3 w)]

-- Orthogonal block embeddings into EuclideanSpace R (Fin d).

noncomputable def embedX {p d : ℕ} (hp3 : p + 3 ≤ d) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        (WithLp.equiv 2 (Fin d → ℝ)).symm (fun k => if hk : k.val < p then x ⟨k.val, hk⟩ else 0)
      map_add' := fun x y => by
        ext k
        change (if hk : k.val < p then (x + y) ⟨k.val, hk⟩ else 0) =
          (if hk : k.val < p then x ⟨k.val, hk⟩ else 0) + (if hk : k.val < p then y ⟨k.val, hk⟩ else 0)
        split_ifs with hk <;> simp
      map_smul' := fun c x => by
        ext k
        change (if hk : k.val < p then (c • x) ⟨k.val, hk⟩ else 0) =
          c * (if hk : k.val < p then x ⟨k.val, hk⟩ else 0)
        split_ifs with hk <;> simp }
    1
    (fun x => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      have hsq : ‖((WithLp.equiv 2 (Fin d → ℝ)).symm
          (fun k : Fin d => if hk : k.val < p then x ⟨k.val, hk⟩ else 0))‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_eq_sum_sq, sum_fin_decomp hp3, norm_sq_eq_sum_sq]
        have h1 : ∑ j : Fin p,
            ((WithLp.equiv 2 (Fin d → ℝ)).symm
              (fun k : Fin d => if hk : k.val < p then x ⟨k.val, hk⟩ else 0)
              ⟨j.val, by omega⟩) ^ 2 = ∑ j : Fin p, (x j) ^ 2 := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          change (if hk : j.val < p then x ⟨j.val, hk⟩ else 0) ^ 2 = (x j) ^ 2
          simp [j.isLt]
        have h2 : ((WithLp.equiv 2 (Fin d → ℝ)).symm
            (fun k : Fin d => if hk : k.val < p then x ⟨k.val, hk⟩ else 0)
            ⟨p, by omega⟩) ^ 2 = 0 := by
          change (if hk : p < p then x ⟨p, hk⟩ else 0) ^ 2 = 0
          simp
        have h3 : ((WithLp.equiv 2 (Fin d → ℝ)).symm
            (fun k : Fin d => if hk : k.val < p then x ⟨k.val, hk⟩ else 0)
            ⟨p + 1, by omega⟩) ^ 2 = 0 := by
          change (if hk : p + 1 < p then x ⟨p + 1, hk⟩ else 0) ^ 2 = 0
          simp
        have h4 : ((WithLp.equiv 2 (Fin d → ℝ)).symm
            (fun k : Fin d => if hk : k.val < p then x ⟨k.val, hk⟩ else 0)
            ⟨p + 2, by omega⟩) ^ 2 = 0 := by
          change (if hk : p + 2 < p then x ⟨p + 2, hk⟩ else 0) ^ 2 = 0
          simp
        have h5 : ∑ j : Fin (d - p - 3),
            ((WithLp.equiv 2 (Fin d → ℝ)).symm
              (fun k : Fin d => if hk : k.val < p then x ⟨k.val, hk⟩ else 0)
              ⟨p + 3 + j.val, by omega⟩) ^ 2 = 0 := by
          refine Finset.sum_eq_zero (fun j _ => ?_)
          change (if hk : p + 3 + j.val < p then x ⟨p + 3 + j.val, hk⟩ else 0) ^ 2 = 0
          have hnot : ¬ (p + 3 + j.val < p) := by omega
          simp [hnot]
        rw [h1, h2, h3, h4, h5]
        ring
      nlinarith [norm_nonneg x,
        norm_nonneg ((WithLp.equiv 2 (Fin d → ℝ)).symm
          (fun k : Fin d => if hk : k.val < p then x ⟨k.val, hk⟩ else 0))])

noncomputable def embedScalar {d : ℕ} (idx : Fin d) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single idx (1 : ℝ))

noncomputable def embedY {p d : ℕ} (hp3 : p + 3 ≤ d) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  embedScalar ⟨p, by omega⟩

noncomputable def embedZ1 {p d : ℕ} (hp3 : p + 3 ≤ d) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  embedScalar ⟨p + 1, by omega⟩

noncomputable def embedZ2 {p d : ℕ} (hp3 : p + 3 ≤ d) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  embedScalar ⟨p + 2, by omega⟩

noncomputable def embedZeta {p d : ℕ} (hp3 : p + 3 ≤ d) :
    EuclideanSpace ℝ (Fin (d - p - 3)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun ζ =>
        (WithLp.equiv 2 (Fin d → ℝ)).symm
          (fun k => if hk : p + 3 ≤ k.val then ζ ⟨k.val - (p + 3), by omega⟩ else 0)
      map_add' := fun a b => by
        ext k
        change (if hk : p + 3 ≤ k.val then (a + b) ⟨k.val - (p + 3), by omega⟩ else 0) =
          (if hk : p + 3 ≤ k.val then a ⟨k.val - (p + 3), by omega⟩ else 0) +
          (if hk : p + 3 ≤ k.val then b ⟨k.val - (p + 3), by omega⟩ else 0)
        split_ifs with hk <;> simp
      map_smul' := fun c a => by
        ext k
        change (if hk : p + 3 ≤ k.val then (c • a) ⟨k.val - (p + 3), by omega⟩ else 0) =
          c * (if hk : p + 3 ≤ k.val then a ⟨k.val - (p + 3), by omega⟩ else 0)
        split_ifs with hk <;> simp }
    1
    (fun ζ => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      have hsq : ‖((WithLp.equiv 2 (Fin d → ℝ)).symm
          (fun k : Fin d => if hk : p + 3 ≤ k.val then ζ ⟨k.val - (p + 3), by omega⟩ else 0))‖ ^ 2 =
          ‖ζ‖ ^ 2 := by
        rw [norm_sq_eq_sum_sq, sum_fin_decomp hp3, norm_sq_eq_sum_sq]
        have h1 : ∑ j : Fin p,
            ((WithLp.equiv 2 (Fin d → ℝ)).symm
              (fun k : Fin d => if hk : p + 3 ≤ k.val then ζ ⟨k.val - (p + 3), by omega⟩ else 0)
              ⟨j.val, by omega⟩) ^ 2 = 0 := by
          refine Finset.sum_eq_zero (fun j _ => ?_)
          change (if hk : p + 3 ≤ j.val then _ else 0) ^ 2 = 0
          have hnot : ¬ (p + 3 ≤ j.val) := by omega
          simp [hnot]
        have h2 : ((WithLp.equiv 2 (Fin d → ℝ)).symm
            (fun k : Fin d => if hk : p + 3 ≤ k.val then ζ ⟨k.val - (p + 3), by omega⟩ else 0)
            ⟨p, by omega⟩) ^ 2 = 0 := by
          change (if hk : p + 3 ≤ p then _ else 0) ^ 2 = 0
          have hnot : ¬ (p + 3 ≤ p) := by omega
          simp [hnot]
        have h3 : ((WithLp.equiv 2 (Fin d → ℝ)).symm
            (fun k : Fin d => if hk : p + 3 ≤ k.val then ζ ⟨k.val - (p + 3), by omega⟩ else 0)
            ⟨p + 1, by omega⟩) ^ 2 = 0 := by
          change (if hk : p + 3 ≤ p + 1 then _ else 0) ^ 2 = 0
          have hnot : ¬ (p + 3 ≤ p + 1) := by omega
          simp [hnot]
        have h4 : ((WithLp.equiv 2 (Fin d → ℝ)).symm
            (fun k : Fin d => if hk : p + 3 ≤ k.val then ζ ⟨k.val - (p + 3), by omega⟩ else 0)
            ⟨p + 2, by omega⟩) ^ 2 = 0 := by
          change (if hk : p + 3 ≤ p + 2 then _ else 0) ^ 2 = 0
          have hnot : ¬ (p + 3 ≤ p + 2) := by omega
          simp [hnot]
        have h5 : ∑ j : Fin (d - p - 3),
            ((WithLp.equiv 2 (Fin d → ℝ)).symm
              (fun k : Fin d => if hk : p + 3 ≤ k.val then ζ ⟨k.val - (p + 3), by omega⟩ else 0)
              ⟨p + 3 + j.val, by omega⟩) ^ 2 = ∑ j : Fin (d - p - 3), (ζ j) ^ 2 := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          change (if hk : p + 3 ≤ p + 3 + j.val then
            ζ ⟨p + 3 + j.val - (p + 3), by omega⟩ else 0) ^ 2 = (ζ j) ^ 2
          have hle : p + 3 ≤ p + 3 + j.val := by omega
          rw [dif_pos hle]
          congr 2
          apply Fin.ext
          dsimp
          omega
        rw [h1, h2, h3, h4, h5]
        ring
      nlinarith [norm_nonneg ζ,
        norm_nonneg ((WithLp.equiv 2 (Fin d → ℝ)).symm
          (fun k : Fin d => if hk : p + 3 ≤ k.val then ζ ⟨k.val - (p + 3), by omega⟩ else 0))])

noncomputable def mkVec {p d : ℕ} (hp3 : p + 3 ≤ d)
    (x : EuclideanSpace ℝ (Fin p)) (y z1 z2 : ℝ) (ζ : EuclideanSpace ℝ (Fin (d - p - 3))) :
    EuclideanSpace ℝ (Fin d) :=
  embedX hp3 x + embedY hp3 y + embedZ1 hp3 z1 + embedZ2 hp3 z2 + embedZeta hp3 ζ

lemma projX_mkVec {p d : ℕ} (hp3 : p + 3 ≤ d) (x : EuclideanSpace ℝ (Fin p)) (y z1 z2 : ℝ)
    (ζ : EuclideanSpace ℝ (Fin (d - p - 3))) :
    projX hp3 (mkVec hp3 x y z1 z2 ζ) = x := by
  ext j
  simp only [mkVec, map_add]
  have h1 : (projX hp3 (embedX hp3 x)) j = x j := by
    change (if hk : j.val < p then x ⟨j.val, hk⟩ else 0) = x j
    simp [j.isLt]
  have h2 : (projX hp3 (embedY hp3 y)) j = 0 := by
    change y * (EuclideanSpace.single (⟨p, by omega⟩ : Fin d) (1 : ℝ)) ⟨j.val, by omega⟩ = 0
    have hne : (⟨j.val, by omega⟩ : Fin d) ≠ ⟨p, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [EuclideanSpace.single_apply, hne]
  have h3 : (projX hp3 (embedZ1 hp3 z1)) j = 0 := by
    change z1 * (EuclideanSpace.single (⟨p + 1, by omega⟩ : Fin d) (1 : ℝ)) ⟨j.val, by omega⟩ = 0
    have hne : (⟨j.val, by omega⟩ : Fin d) ≠ ⟨p + 1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [EuclideanSpace.single_apply, hne]
  have h4 : (projX hp3 (embedZ2 hp3 z2)) j = 0 := by
    change z2 * (EuclideanSpace.single (⟨p + 2, by omega⟩ : Fin d) (1 : ℝ)) ⟨j.val, by omega⟩ = 0
    have hne : (⟨j.val, by omega⟩ : Fin d) ≠ ⟨p + 2, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [EuclideanSpace.single_apply, hne]
  have h5 : (projX hp3 (embedZeta hp3 ζ)) j = 0 := by
    change (if hk : p + 3 ≤ j.val then _ else 0) = 0
    have hnot : ¬ (p + 3 ≤ j.val) := by omega
    simp [hnot]
  simp only [PiLp.add_apply, h1, h2, h3, h4, h5, add_zero]

lemma projY_mkVec {p d : ℕ} (hp3 : p + 3 ≤ d) (x : EuclideanSpace ℝ (Fin p)) (y z1 z2 : ℝ)
    (ζ : EuclideanSpace ℝ (Fin (d - p - 3))) :
    projY hp3 (mkVec hp3 x y z1 z2 ζ) = y := by
  simp only [mkVec, map_add]
  have h1 : projY hp3 (embedX hp3 x) = 0 := by
    change (if hk : p < p then x ⟨p, hk⟩ else 0) = 0; simp
  have h2 : projY hp3 (embedY hp3 y) = y := by
    change y * (EuclideanSpace.single (⟨p, by omega⟩ : Fin d) (1 : ℝ)) ⟨p, by omega⟩ = y
    simp [EuclideanSpace.single_apply]
  have h3 : projY hp3 (embedZ1 hp3 z1) = 0 := by
    change z1 * (EuclideanSpace.single (⟨p + 1, by omega⟩ : Fin d) (1 : ℝ)) ⟨p, by omega⟩ = 0
    have hne : (⟨p, by omega⟩ : Fin d) ≠ ⟨p + 1, by omega⟩ := by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [EuclideanSpace.single_apply, hne]
  have h4 : projY hp3 (embedZ2 hp3 z2) = 0 := by
    change z2 * (EuclideanSpace.single (⟨p + 2, by omega⟩ : Fin d) (1 : ℝ)) ⟨p, by omega⟩ = 0
    have hne : (⟨p, by omega⟩ : Fin d) ≠ ⟨p + 2, by omega⟩ := by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [EuclideanSpace.single_apply, hne]
  have h5 : projY hp3 (embedZeta hp3 ζ) = 0 := by
    change (if hk : p + 3 ≤ p then _ else 0) = 0
    have hnot : ¬ (p + 3 ≤ p) := by omega
    simp [hnot]
  linarith

lemma projZ1_mkVec {p d : ℕ} (hp3 : p + 3 ≤ d) (x : EuclideanSpace ℝ (Fin p)) (y z1 z2 : ℝ)
    (ζ : EuclideanSpace ℝ (Fin (d - p - 3))) :
    projZ1 hp3 (mkVec hp3 x y z1 z2 ζ) = z1 := by
  simp only [mkVec, map_add]
  have h1 : projZ1 hp3 (embedX hp3 x) = 0 := by
    change (if hk : p + 1 < p then _ else 0) = 0; simp
  have h2 : projZ1 hp3 (embedY hp3 y) = 0 := by
    change y * (EuclideanSpace.single (⟨p, by omega⟩ : Fin d) (1 : ℝ)) ⟨p + 1, by omega⟩ = 0
    have hne : (⟨p + 1, by omega⟩ : Fin d) ≠ ⟨p, by omega⟩ := by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [EuclideanSpace.single_apply, hne]
  have h3 : projZ1 hp3 (embedZ1 hp3 z1) = z1 := by
    change z1 * (EuclideanSpace.single (⟨p + 1, by omega⟩ : Fin d) (1 : ℝ)) ⟨p + 1, by omega⟩ = z1
    simp [EuclideanSpace.single_apply]
  have h4 : projZ1 hp3 (embedZ2 hp3 z2) = 0 := by
    change z2 * (EuclideanSpace.single (⟨p + 2, by omega⟩ : Fin d) (1 : ℝ)) ⟨p + 1, by omega⟩ = 0
    have hne : (⟨p + 1, by omega⟩ : Fin d) ≠ ⟨p + 2, by omega⟩ := by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [EuclideanSpace.single_apply, hne]
  have h5 : projZ1 hp3 (embedZeta hp3 ζ) = 0 := by
    change (if hk : p + 3 ≤ p + 1 then _ else 0) = 0
    have hnot : ¬ (p + 3 ≤ p + 1) := by omega
    simp [hnot]
  linarith

lemma projZ2_mkVec {p d : ℕ} (hp3 : p + 3 ≤ d) (x : EuclideanSpace ℝ (Fin p)) (y z1 z2 : ℝ)
    (ζ : EuclideanSpace ℝ (Fin (d - p - 3))) :
    projZ2 hp3 (mkVec hp3 x y z1 z2 ζ) = z2 := by
  simp only [mkVec, map_add]
  have h1 : projZ2 hp3 (embedX hp3 x) = 0 := by
    change (if hk : p + 2 < p then _ else 0) = 0; simp
  have h2 : projZ2 hp3 (embedY hp3 y) = 0 := by
    change y * (EuclideanSpace.single (⟨p, by omega⟩ : Fin d) (1 : ℝ)) ⟨p + 2, by omega⟩ = 0
    have hne : (⟨p + 2, by omega⟩ : Fin d) ≠ ⟨p, by omega⟩ := by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [EuclideanSpace.single_apply, hne]
  have h3 : projZ2 hp3 (embedZ1 hp3 z1) = 0 := by
    change z1 * (EuclideanSpace.single (⟨p + 1, by omega⟩ : Fin d) (1 : ℝ)) ⟨p + 2, by omega⟩ = 0
    have hne : (⟨p + 2, by omega⟩ : Fin d) ≠ ⟨p + 1, by omega⟩ := by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [EuclideanSpace.single_apply, hne]
  have h4 : projZ2 hp3 (embedZ2 hp3 z2) = z2 := by
    change z2 * (EuclideanSpace.single (⟨p + 2, by omega⟩ : Fin d) (1 : ℝ)) ⟨p + 2, by omega⟩ = z2
    simp [EuclideanSpace.single_apply]
  have h5 : projZ2 hp3 (embedZeta hp3 ζ) = 0 := by
    change (if hk : p + 3 ≤ p + 2 then _ else 0) = 0
    have hnot : ¬ (p + 3 ≤ p + 2) := by omega
    simp [hnot]
  linarith

lemma projZeta_mkVec {p d : ℕ} (hp3 : p + 3 ≤ d) (x : EuclideanSpace ℝ (Fin p)) (y z1 z2 : ℝ)
    (ζ : EuclideanSpace ℝ (Fin (d - p - 3))) :
    projZeta hp3 (mkVec hp3 x y z1 z2 ζ) = ζ := by
  ext j
  simp only [mkVec, map_add]
  have h1 : (projZeta hp3 (embedX hp3 x)) j = 0 := by
    change (if hk : p + 3 + j.val < p then _ else 0) = 0
    have hnot : ¬ (p + 3 + j.val < p) := by omega
    simp [hnot]
  have h2 : (projZeta hp3 (embedY hp3 y)) j = 0 := by
    change y * (EuclideanSpace.single (⟨p, by omega⟩ : Fin d) (1 : ℝ)) ⟨p + 3 + j.val, by omega⟩ = 0
    have hne : (⟨p + 3 + j.val, by omega⟩ : Fin d) ≠ ⟨p, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [EuclideanSpace.single_apply, hne]
  have h3 : (projZeta hp3 (embedZ1 hp3 z1)) j = 0 := by
    change z1 * (EuclideanSpace.single (⟨p + 1, by omega⟩ : Fin d) (1 : ℝ)) ⟨p + 3 + j.val, by omega⟩ = 0
    have hne : (⟨p + 3 + j.val, by omega⟩ : Fin d) ≠ ⟨p + 1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [EuclideanSpace.single_apply, hne]
  have h4 : (projZeta hp3 (embedZ2 hp3 z2)) j = 0 := by
    change z2 * (EuclideanSpace.single (⟨p + 2, by omega⟩ : Fin d) (1 : ℝ)) ⟨p + 3 + j.val, by omega⟩ = 0
    have hne : (⟨p + 3 + j.val, by omega⟩ : Fin d) ≠ ⟨p + 2, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [EuclideanSpace.single_apply, hne]
  have h5 : (projZeta hp3 (embedZeta hp3 ζ)) j = ζ j := by
    change (if hk : p + 3 ≤ p + 3 + j.val then ζ ⟨p + 3 + j.val - (p + 3), by omega⟩ else 0) = ζ j
    have hle : p + 3 ≤ p + 3 + j.val := by omega
    rw [dif_pos hle]
    congr 1
    apply Fin.ext
    dsimp
    omega
  simp only [PiLp.add_apply, h1, h2, h3, h4, h5, zero_add]

lemma mkVec_proj {p d : ℕ} (hp3 : p + 3 ≤ d) (w : EuclideanSpace ℝ (Fin d)) :
    mkVec hp3 (projX hp3 w) (projY hp3 w) (projZ1 hp3 w) (projZ2 hp3 w) (projZeta hp3 w) = w := by
  have hsub : ‖mkVec hp3 (projX hp3 w) (projY hp3 w) (projZ1 hp3 w) (projZ2 hp3 w) (projZeta hp3 w) - w‖ ^ 2 = 0 := by
    rw [norm_sq_decomp hp3]
    simp [projX_mkVec, projY_mkVec, projZ1_mkVec, projZ2_mkVec, projZeta_mkVec]
  have hzero : ‖mkVec hp3 (projX hp3 w) (projY hp3 w) (projZ1 hp3 w) (projZ2 hp3 w) (projZeta hp3 w) - w‖ = 0 :=
    sq_eq_zero_iff.mp hsub
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

-- Parameters of the Theorem 1 construction.

structure Params where
  L : ℝ
  μ : ℝ
  ν : ℝ
  n : ℕ
  d : ℕ
  K : ℕ
  hμ : 0 < μ
  hν : 0 < ν
  hκ : 16 * μ ≤ L
  hn : 8 ≤ n
  hd : 11 ≤ d
  hK : 1 ≤ K
  hKκ : L / μ ≤ (K : ℝ)

namespace Params

def p (P : Params) : ℕ := min (P.d - 3) P.n

lemma hp_ge_8 (P : Params) : 8 ≤ P.p := by
  unfold p
  have := P.hn
  have := P.hd
  omega

lemma hp_pos (P : Params) : 0 < P.p := lt_of_lt_of_le (by omega) P.hp_ge_8

lemma hp_le_n (P : Params) : P.p ≤ P.n := min_le_right _ _

lemma hp3_le_d (P : Params) : P.p + 3 ≤ P.d := by
  unfold p
  have := P.hd
  omega

lemma hn_pos (P : Params) : 0 < P.n := lt_of_lt_of_le (by omega) P.hn

lemma hL_pos (P : Params) : 0 < P.L := by linarith [P.hμ, P.hκ]

noncomputable def α (P : Params) : ℝ := P.L / 4
noncomputable def μTilde (P : Params) : ℝ := 2 * P.μ
noncomputable def ηMin (P : Params) : ℝ := 1 / (4 * P.μ * (P.n : ℝ) * (P.K : ℝ))
noncomputable def Rx (P : Params) : ℝ :=
  P.ν * Real.sqrt (P.p : ℝ) / (96 * P.μ * (P.n : ℝ) * (P.K : ℝ))
noncomputable def c0 (P : Params) : ℝ := Real.sqrt (P.α * P.μTilde) / (8 * P.Rx)
noncomputable def Ry (P : Params) : ℝ := 4 * P.c0 * P.Rx ^ 2 / P.μTilde

lemma α_pos (P : Params) : 0 < P.α := by unfold α; linarith [P.hL_pos]
lemma μTilde_pos (P : Params) : 0 < P.μTilde := by unfold μTilde; linarith [P.hμ]

lemma ηMin_pos (P : Params) : 0 < P.ηMin := by
  unfold ηMin
  have hn : (0 : ℝ) < (P.n : ℝ) := Nat.cast_pos.mpr P.hn_pos
  have hK : (0 : ℝ) < (P.K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one P.hK)
  have hμ := P.hμ
  positivity

lemma Rx_pos (P : Params) : 0 < P.Rx := by
  unfold Rx
  have hp : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_pos
  have hn : (0 : ℝ) < (P.n : ℝ) := Nat.cast_pos.mpr P.hn_pos
  have hK : (0 : ℝ) < (P.K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one P.hK)
  have hμ := P.hμ
  have hν := P.hν
  positivity

lemma c0_pos (P : Params) : 0 < P.c0 := by
  unfold c0
  have hα := P.α_pos
  have hμt := P.μTilde_pos
  have hRx := P.Rx_pos
  positivity

lemma Ry_pos (P : Params) : 0 < P.Ry := by
  unfold Ry
  have hc0 := P.c0_pos
  have hRx := P.Rx_pos
  have hμt := P.μTilde_pos
  positivity

-- Exact algebraic identities (1).

lemma c0_mul_Rx (P : Params) : P.c0 * P.Rx = Real.sqrt (P.α * P.μTilde) / 8 := by
  unfold c0
  have hRx : P.Rx ≠ 0 := ne_of_gt P.Rx_pos
  field_simp [hRx]

lemma c0_mul_Ry (P : Params) : P.c0 * P.Ry = P.α / 16 := by
  unfold Ry
  have hα := P.α_pos
  have hμt_pos := P.μTilde_pos
  have hμt : P.μTilde ≠ 0 := ne_of_gt hμt_pos
  have hsq : (P.c0 * P.Rx) ^ 2 = P.α * P.μTilde / 64 := by
    rw [P.c0_mul_Rx, div_pow, Real.sq_sqrt (by positivity)]
    ring
  have h1 : P.c0 * (4 * P.c0 * P.Rx ^ 2 / P.μTilde) = 4 * (P.c0 * P.Rx) ^ 2 / P.μTilde := by ring
  rw [h1, hsq]
  field_simp [hμt]
  ring

lemma c0_Rx_sq_div_Ry (P : Params) : P.c0 * P.Rx ^ 2 / P.Ry = P.μTilde / 4 := by
  unfold Ry
  have hc0 : P.c0 ≠ 0 := ne_of_gt P.c0_pos
  have hRx : P.Rx ≠ 0 := ne_of_gt P.Rx_pos
  have hμt : P.μTilde ≠ 0 := ne_of_gt P.μTilde_pos
  field_simp [hc0, hRx, hμt]

lemma c0_Rx_sq_div_μTilde (P : Params) :
    P.c0 * P.Rx ^ 2 / P.μTilde = Real.sqrt (P.L / P.μ) / (16 * Real.sqrt 2) * P.Rx := by
  have h1 : P.c0 * P.Rx ^ 2 / P.μTilde = (P.c0 * P.Rx) / P.μTilde * P.Rx := by ring
  rw [h1, P.c0_mul_Rx]
  congr 1
  unfold α μTilde
  have hμ : 0 < P.μ := P.hμ
  have hL : 0 < P.L := P.hL_pos
  have h2 : (P.L / 4) * (2 * P.μ) = (P.L / P.μ) * (P.μ ^ 2 / 2) := by
    field_simp [ne_of_gt hμ]
    ring
  rw [h2, Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg P.μ),
    Real.sqrt_sq (le_of_lt hμ)]
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [ne_of_gt hμ, hs2]
  ring

-- Simplex vectors for P.

noncomputable def bVec (P : Params) (i : Fin P.n) : EuclideanSpace ℝ (Fin P.p) :=
  simplexVec P.n P.p P.hp_pos P.ν i

lemma sum_bVec (P : Params) : ∑ i : Fin P.n, P.bVec i = 0 :=
  sum_simplexVec P.hp_pos P.hn_pos P.ν

lemma norm_bVec_le (P : Params) (i : Fin P.n) : ‖P.bVec i‖ ≤ P.ν :=
  norm_simplexVec_le P.hp_pos P.hp_le_n (le_of_lt P.hν) i

-- Component functions f_i, explicit gradient, explicit Hessian, and initial point w_0.

noncomputable def compFn (P : Params) (i : Fin P.n) (w : EuclideanSpace ℝ (Fin P.d)) : ℝ :=
  (P.α / 2) * ‖projX P.hp3_le_d w‖ ^ 2 +
  inner ℝ (P.bVec i) (projX P.hp3_le_d w) +
  (P.μTilde / 2) * (projY P.hp3_le_d w) ^ 2 +
  chi P.Ry (projY P.hp3_le_d w) * psi P.c0 P.Rx (projX P.hp3_le_d w) +
  (P.μ / 2) * (projZ1 P.hp3_le_d w) ^ 2 +
  (P.L / 2) * (projZ2 P.hp3_le_d w) ^ 2 +
  (P.μ / 2) * ‖projZeta P.hp3_le_d w‖ ^ 2

noncomputable def avgFnClosed (P : Params) (w : EuclideanSpace ℝ (Fin P.d)) : ℝ :=
  (P.α / 2) * ‖projX P.hp3_le_d w‖ ^ 2 +
  (P.μTilde / 2) * (projY P.hp3_le_d w) ^ 2 +
  chi P.Ry (projY P.hp3_le_d w) * psi P.c0 P.Rx (projX P.hp3_le_d w) +
  (P.μ / 2) * (projZ1 P.hp3_le_d w) ^ 2 +
  (P.L / 2) * (projZ2 P.hp3_le_d w) ^ 2 +
  (P.μ / 2) * ‖projZeta P.hp3_le_d w‖ ^ 2

lemma avgObj_compFn_eq (P : Params) (w : EuclideanSpace ℝ (Fin P.d)) :
    avgObj P.compFn w = P.avgFnClosed w := by
  unfold avgObj compFn avgFnClosed
  have hsum_b : ∑ i : Fin P.n, inner ℝ (P.bVec i) (projX P.hp3_le_d w) = 0 := by
    rw [← sum_inner, P.sum_bVec, inner_zero_left]
  have hsplit : ∑ i : Fin P.n,
      ((P.α / 2) * ‖projX P.hp3_le_d w‖ ^ 2 +
       inner ℝ (P.bVec i) (projX P.hp3_le_d w) +
       (P.μTilde / 2) * (projY P.hp3_le_d w) ^ 2 +
       chi P.Ry (projY P.hp3_le_d w) * psi P.c0 P.Rx (projX P.hp3_le_d w) +
       (P.μ / 2) * (projZ1 P.hp3_le_d w) ^ 2 +
       (P.L / 2) * (projZ2 P.hp3_le_d w) ^ 2 +
       (P.μ / 2) * ‖projZeta P.hp3_le_d w‖ ^ 2) =
      (P.n : ℝ) *
        ((P.α / 2) * ‖projX P.hp3_le_d w‖ ^ 2 +
         (P.μTilde / 2) * (projY P.hp3_le_d w) ^ 2 +
         chi P.Ry (projY P.hp3_le_d w) * psi P.c0 P.Rx (projX P.hp3_le_d w) +
         (P.μ / 2) * (projZ1 P.hp3_le_d w) ^ 2 +
         (P.L / 2) * (projZ2 P.hp3_le_d w) ^ 2 +
         (P.μ / 2) * ‖projZeta P.hp3_le_d w‖ ^ 2) +
      ∑ i : Fin P.n, inner ℝ (P.bVec i) (projX P.hp3_le_d w) := by
    have hrew : ∀ i : Fin P.n,
        (P.α / 2) * ‖projX P.hp3_le_d w‖ ^ 2 +
        inner ℝ (P.bVec i) (projX P.hp3_le_d w) +
        (P.μTilde / 2) * (projY P.hp3_le_d w) ^ 2 +
        chi P.Ry (projY P.hp3_le_d w) * psi P.c0 P.Rx (projX P.hp3_le_d w) +
        (P.μ / 2) * (projZ1 P.hp3_le_d w) ^ 2 +
        (P.L / 2) * (projZ2 P.hp3_le_d w) ^ 2 +
        (P.μ / 2) * ‖projZeta P.hp3_le_d w‖ ^ 2 =
        ((P.α / 2) * ‖projX P.hp3_le_d w‖ ^ 2 +
         (P.μTilde / 2) * (projY P.hp3_le_d w) ^ 2 +
         chi P.Ry (projY P.hp3_le_d w) * psi P.c0 P.Rx (projX P.hp3_le_d w) +
         (P.μ / 2) * (projZ1 P.hp3_le_d w) ^ 2 +
         (P.L / 2) * (projZ2 P.hp3_le_d w) ^ 2 +
         (P.μ / 2) * ‖projZeta P.hp3_le_d w‖ ^ 2) +
        inner ℝ (P.bVec i) (projX P.hp3_le_d w) := fun _ => by ring
    simp_rw [hrew]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsplit, hsum_b, add_zero]
  have hn' : (P.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt P.hn_pos)
  field_simp [hn']

noncomputable def compGrad (P : Params) (i : Fin P.n) (w : EuclideanSpace ℝ (Fin P.d)) :
    EuclideanSpace ℝ (Fin P.d) :=
  mkVec P.hp3_le_d
    (P.α • projX P.hp3_le_d w +
      chi P.Ry (projY P.hp3_le_d w) • gradPsi P.c0 P.Rx (projX P.hp3_le_d w) +
      P.bVec i)
    (P.μTilde * projY P.hp3_le_d w +
      chi' P.Ry (projY P.hp3_le_d w) * psi P.c0 P.Rx (projX P.hp3_le_d w))
    (P.μ * projZ1 P.hp3_le_d w)
    (P.L * projZ2 P.hp3_le_d w)
    (P.μ • projZeta P.hp3_le_d w)

noncomputable def avgGrad (P : Params) (w : EuclideanSpace ℝ (Fin P.d)) :
    EuclideanSpace ℝ (Fin P.d) :=
  mkVec P.hp3_le_d
    (P.α • projX P.hp3_le_d w +
      chi P.Ry (projY P.hp3_le_d w) • gradPsi P.c0 P.Rx (projX P.hp3_le_d w))
    (P.μTilde * projY P.hp3_le_d w +
      chi' P.Ry (projY P.hp3_le_d w) * psi P.c0 P.Rx (projX P.hp3_le_d w))
    (P.μ * projZ1 P.hp3_le_d w)
    (P.L * projZ2 P.hp3_le_d w)
    (P.μ • projZeta P.hp3_le_d w)

noncomputable def compHess (P : Params) (w : EuclideanSpace ℝ (Fin P.d)) :
    EuclideanSpace ℝ (Fin P.d) →L[ℝ] EuclideanSpace ℝ (Fin P.d) :=
  let x := projX P.hp3_le_d w
  let y := projY P.hp3_le_d w
  let hX : EuclideanSpace ℝ (Fin P.d) →L[ℝ] EuclideanSpace ℝ (Fin P.p) :=
    P.α • projX P.hp3_le_d +
    chi P.Ry y • (hessPsi P.c0 P.Rx x).comp (projX P.hp3_le_d) +
    (chi' P.Ry y • projY P.hp3_le_d).smulRight (gradPsi P.c0 P.Rx x)
  let hY : EuclideanSpace ℝ (Fin P.d) →L[ℝ] ℝ :=
    (P.μTilde + chi'' P.Ry y * psi P.c0 P.Rx x) • projY P.hp3_le_d +
    chi' P.Ry y • (innerSL ℝ (gradPsi P.c0 P.Rx x)).comp (projX P.hp3_le_d)
  let hZ1 : EuclideanSpace ℝ (Fin P.d) →L[ℝ] ℝ := P.μ • projZ1 P.hp3_le_d
  let hZ2 : EuclideanSpace ℝ (Fin P.d) →L[ℝ] ℝ := P.L • projZ2 P.hp3_le_d
  let hZeta : EuclideanSpace ℝ (Fin P.d) →L[ℝ] EuclideanSpace ℝ (Fin (P.d - P.p - 3)) :=
    P.μ • projZeta P.hp3_le_d
  (embedX P.hp3_le_d).comp hX +
  (embedY P.hp3_le_d).comp hY +
  (embedZ1 P.hp3_le_d).comp hZ1 +
  (embedZ2 P.hp3_le_d).comp hZ2 +
  (embedZeta P.hp3_le_d).comp hZeta

noncomputable def initPt (P : Params) : EuclideanSpace ℝ (Fin P.d) :=
  mkVec P.hp3_le_d 0 0
    (Real.sqrt (P.ν ^ 2 / (2 * P.μ * P.L)))
    (Real.sqrt (P.ν ^ 2 / (2 * P.L ^ 2)))
    0

-- Lemma 3: C^infty smoothness of every component function.

lemma contDiff_compFn (P : Params) (i : Fin P.n) : ContDiff ℝ ⊤ (P.compFn i) := by
  unfold compFn
  have hX : ContDiff ℝ ⊤ (projX P.hp3_le_d) := (projX P.hp3_le_d).contDiff
  have hY : ContDiff ℝ ⊤ (projY P.hp3_le_d) := (projY P.hp3_le_d).contDiff
  have hZ1 : ContDiff ℝ ⊤ (projZ1 P.hp3_le_d) := (projZ1 P.hp3_le_d).contDiff
  have hZ2 : ContDiff ℝ ⊤ (projZ2 P.hp3_le_d) := (projZ2 P.hp3_le_d).contDiff
  have hZeta : ContDiff ℝ ⊤ (projZeta P.hp3_le_d) := (projZeta P.hp3_le_d).contDiff
  have h1 : ContDiff ℝ ⊤ (fun w => (P.α / 2) * ‖projX P.hp3_le_d w‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq.comp hX)
  have h2 : ContDiff ℝ ⊤ (fun w => inner ℝ (P.bVec i) (projX P.hp3_le_d w)) :=
    ((innerSL ℝ (P.bVec i)).comp (projX P.hp3_le_d)).contDiff
  have h3 : ContDiff ℝ ⊤ (fun w => (P.μTilde / 2) * (projY P.hp3_le_d w) ^ 2) :=
    contDiff_const.mul (hY.pow 2)
  have h4 : ContDiff ℝ ⊤ (fun w => chi P.Ry (projY P.hp3_le_d w) * psi P.c0 P.Rx (projX P.hp3_le_d w)) :=
    ((contDiff_chi P.Ry_pos).comp hY).mul ((contDiff_psi P.c0 P.Rx_pos).comp hX)
  have h5 : ContDiff ℝ ⊤ (fun w => (P.μ / 2) * (projZ1 P.hp3_le_d w) ^ 2) :=
    contDiff_const.mul (hZ1.pow 2)
  have h6 : ContDiff ℝ ⊤ (fun w => (P.L / 2) * (projZ2 P.hp3_le_d w) ^ 2) :=
    contDiff_const.mul (hZ2.pow 2)
  have h7 : ContDiff ℝ ⊤ (fun w => (P.μ / 2) * ‖projZeta P.hp3_le_d w‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq.comp hZeta)
  exact (((((h1.add h2).add h3).add h4).add h5).add h6).add h7

-- Exact gradient of compFn and avgObj.

lemma hasFDerivAt_compFn (P : Params) (i : Fin P.n) (w : EuclideanSpace ℝ (Fin P.d)) :
    HasFDerivAt (P.compFn i) (innerSL ℝ (P.compGrad i w)) w := by
  let x := projX P.hp3_le_d w
  let y := projY P.hp3_le_d w
  let z1 := projZ1 P.hp3_le_d w
  let z2 := projZ2 P.hp3_le_d w
  let ζ := projZeta P.hp3_le_d w
  have h1 : HasFDerivAt (fun u => (P.α / 2) * ‖projX P.hp3_le_d u‖ ^ 2)
      ((P.α / 2) • (((2 : ℝ) • innerSL ℝ x).comp (projX P.hp3_le_d))) w :=
    ((hasFDerivAt_norm_sq x).comp w (projX P.hp3_le_d).hasFDerivAt).const_mul (P.α / 2)
  have h2 : HasFDerivAt (fun u => inner ℝ (P.bVec i) (projX P.hp3_le_d u))
      ((innerSL ℝ (P.bVec i)).comp (projX P.hp3_le_d)) w :=
    ((innerSL ℝ (P.bVec i)).comp (projX P.hp3_le_d)).hasFDerivAt
  have h3 : HasFDerivAt (fun u => (P.μTilde / 2) * (projY P.hp3_le_d u) ^ 2)
      ((P.μTilde / 2) • ((2 * y) • projY P.hp3_le_d)) w := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
      convert hasDerivAt_pow 2 y using 1; ring
    exact (hp.comp_hasFDerivAt w (projY P.hp3_le_d).hasFDerivAt).const_mul (P.μTilde / 2)
  have hchi : HasFDerivAt (fun u => chi P.Ry (projY P.hp3_le_d u))
      ((chi' P.Ry y) • projY P.hp3_le_d) w := by
    simpa [Function.comp] using (hasDerivAt_chi P.Ry_pos y).comp_hasFDerivAt w (projY P.hp3_le_d).hasFDerivAt
  have hpsi : HasFDerivAt (fun u => psi P.c0 P.Rx (projX P.hp3_le_d u))
      ((innerSL ℝ (gradPsi P.c0 P.Rx x)).comp (projX P.hp3_le_d)) w := by
    simpa [Function.comp] using (hasFDerivAt_psi P.c0 P.Rx_pos x).comp w (projX P.hp3_le_d).hasFDerivAt
  have h4 := hchi.mul hpsi
  have h5 : HasFDerivAt (fun u => (P.μ / 2) * (projZ1 P.hp3_le_d u) ^ 2)
      ((P.μ / 2) • ((2 * z1) • projZ1 P.hp3_le_d)) w := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z1) z1 := by
      convert hasDerivAt_pow 2 z1 using 1; ring
    exact (hp.comp_hasFDerivAt w (projZ1 P.hp3_le_d).hasFDerivAt).const_mul (P.μ / 2)
  have h6 : HasFDerivAt (fun u => (P.L / 2) * (projZ2 P.hp3_le_d u) ^ 2)
      ((P.L / 2) • ((2 * z2) • projZ2 P.hp3_le_d)) w := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z2) z2 := by
      convert hasDerivAt_pow 2 z2 using 1; ring
    exact (hp.comp_hasFDerivAt w (projZ2 P.hp3_le_d).hasFDerivAt).const_mul (P.L / 2)
  have h7 : HasFDerivAt (fun u => (P.μ / 2) * ‖projZeta P.hp3_le_d u‖ ^ 2)
      ((P.μ / 2) • (((2 : ℝ) • innerSL ℝ ζ).comp (projZeta P.hp3_le_d))) w :=
    ((hasFDerivAt_norm_sq ζ).comp w (projZeta P.hp3_le_d).hasFDerivAt).const_mul (P.μ / 2)
  have htot := (((((h1.add h2).add h3).add h4).add h5).add h6).add h7
  convert htot using 1
  ext h
  simp only [innerSL_apply, compGrad, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]
  rw [inner_decomp P.hp3_le_d, projX_mkVec, projY_mkVec, projZ1_mkVec, projZ2_mkVec, projZeta_mkVec]
  simp only [inner_add_left, real_inner_smul_left, x, y, z1, z2, ζ]
  ring

lemma grad_compFn (P : Params) (i : Fin P.n) (w : EuclideanSpace ℝ (Fin P.d)) :
    grad (P.compFn i) w = P.compGrad i w :=
  grad_eq_of_hasFDerivAt (P.hasFDerivAt_compFn i w)

lemma grad_avgObj_compFn (P : Params) (w : EuclideanSpace ℝ (Fin P.d)) :
    grad (avgObj P.compFn) w = P.avgGrad w := by
  rw [grad_avgObj_eq (fun i => P.hasFDerivAt_compFn i w)]
  have hsum : ∑ i : Fin P.n, P.compGrad i w = (P.n : ℝ) • P.avgGrad w := by
    have hdiff : ∀ i : Fin P.n, P.compGrad i w = P.avgGrad w + embedX P.hp3_le_d (P.bVec i) := by
      intro i
      unfold compGrad avgGrad mkVec
      simp only [map_add]
      abel
    simp_rw [hdiff]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, ← map_sum, P.sum_bVec, map_zero, add_zero]
  rw [hsum, smul_smul]
  have hn' : (P.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt P.hn_pos)
  rw [inv_mul_cancel₀ hn', one_smul]

-- Claim 3: Globally bounded gradient deviation ||grad f_i(w) - grad F(w)|| <= nu.

lemma grad_dev_le (P : Params) (i : Fin P.n) (w : EuclideanSpace ℝ (Fin P.d)) :
    ‖grad (P.compFn i) w - grad (avgObj P.compFn) w‖ ≤ P.ν := by
  rw [P.grad_compFn i w, P.grad_avgObj_compFn w]
  have hsub : P.compGrad i w - P.avgGrad w = embedX P.hp3_le_d (P.bVec i) := by
    unfold compGrad avgGrad mkVec
    simp only [map_add]
    abel
  rw [hsub]
  have hnorm : ‖embedX P.hp3_le_d (P.bVec i)‖ ≤ ‖P.bVec i‖ := by
    have hsq : ‖embedX P.hp3_le_d (P.bVec i)‖ ^ 2 = ‖P.bVec i‖ ^ 2 := by
      rw [norm_sq_decomp P.hp3_le_d]
      have hx : projX P.hp3_le_d (embedX P.hp3_le_d (P.bVec i)) = P.bVec i := by
        have h := projX_mkVec P.hp3_le_d (P.bVec i) 0 0 0 0
        simpa [mkVec] using h
      have hy : projY P.hp3_le_d (embedX P.hp3_le_d (P.bVec i)) = 0 := by
        have h := projY_mkVec P.hp3_le_d (P.bVec i) 0 0 0 0
        simpa [mkVec] using h
      have hz1 : projZ1 P.hp3_le_d (embedX P.hp3_le_d (P.bVec i)) = 0 := by
        have h := projZ1_mkVec P.hp3_le_d (P.bVec i) 0 0 0 0
        simpa [mkVec] using h
      have hz2 : projZ2 P.hp3_le_d (embedX P.hp3_le_d (P.bVec i)) = 0 := by
        have h := projZ2_mkVec P.hp3_le_d (P.bVec i) 0 0 0 0
        simpa [mkVec] using h
      have hζ : projZeta P.hp3_le_d (embedX P.hp3_le_d (P.bVec i)) = 0 := by
        have h := projZeta_mkVec P.hp3_le_d (P.bVec i) 0 0 0 0
        simpa [mkVec] using h
      rw [hx, hy, hz1, hz2, hζ]
      simp
    nlinarith [norm_nonneg (embedX P.hp3_le_d (P.bVec i)), norm_nonneg (P.bVec i)]
  exact le_trans hnorm (P.norm_bVec_le i)

-- Exact Hessian of compFn i and avgObj.

lemma hasFDerivAt_compGrad (P : Params) (i : Fin P.n) (w : EuclideanSpace ℝ (Fin P.d)) :
    HasFDerivAt (P.compGrad i) (P.compHess w) w := by
  let x := projX P.hp3_le_d w
  let y := projY P.hp3_le_d w
  have hchi : HasFDerivAt (fun u => chi P.Ry (projY P.hp3_le_d u))
      ((chi' P.Ry y) • projY P.hp3_le_d) w := by
    simpa [Function.comp] using (hasDerivAt_chi P.Ry_pos y).comp_hasFDerivAt w (projY P.hp3_le_d).hasFDerivAt
  have hgpsi : HasFDerivAt (fun u => gradPsi P.c0 P.Rx (projX P.hp3_le_d u))
      ((hessPsi P.c0 P.Rx x).comp (projX P.hp3_le_d)) w := by
    simpa [Function.comp] using (hasFDerivAt_gradPsi P.c0 P.Rx_pos x).comp w (projX P.hp3_le_d).hasFDerivAt
  have hX1 : HasFDerivAt (fun u => P.α • projX P.hp3_le_d u) (P.α • projX P.hp3_le_d) w :=
    (projX P.hp3_le_d).hasFDerivAt.const_smul P.α
  have hX2 := hchi.smul hgpsi
  have hX3 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin P.d) => P.bVec i)
      (0 : EuclideanSpace ℝ (Fin P.d) →L[ℝ] EuclideanSpace ℝ (Fin P.p)) w :=
    hasFDerivAt_const (P.bVec i) w
  have hX := (embedX P.hp3_le_d).hasFDerivAt.comp w ((hX1.add hX2).add hX3)
  have hchi' : HasFDerivAt (fun u => chi' P.Ry (projY P.hp3_le_d u))
      ((chi'' P.Ry y) • projY P.hp3_le_d) w := by
    simpa [Function.comp] using (hasDerivAt_chi' P.Ry_pos y).comp_hasFDerivAt w (projY P.hp3_le_d).hasFDerivAt
  have hpsi : HasFDerivAt (fun u => psi P.c0 P.Rx (projX P.hp3_le_d u))
      ((innerSL ℝ (gradPsi P.c0 P.Rx x)).comp (projX P.hp3_le_d)) w := by
    simpa [Function.comp] using (hasFDerivAt_psi P.c0 P.Rx_pos x).comp w (projX P.hp3_le_d).hasFDerivAt
  have hY1 : HasFDerivAt (fun u => P.μTilde * projY P.hp3_le_d u) (P.μTilde • projY P.hp3_le_d) w :=
    (projY P.hp3_le_d).hasFDerivAt.const_mul P.μTilde
  have hY2 := hchi'.mul hpsi
  have hY := (embedY P.hp3_le_d).hasFDerivAt.comp w (hY1.add hY2)
  have hZ1 := (embedZ1 P.hp3_le_d).hasFDerivAt.comp w ((projZ1 P.hp3_le_d).hasFDerivAt.const_mul P.μ)
  have hZ2 := (embedZ2 P.hp3_le_d).hasFDerivAt.comp w ((projZ2 P.hp3_le_d).hasFDerivAt.const_mul P.L)
  have hZeta := (embedZeta P.hp3_le_d).hasFDerivAt.comp w
    ((projZeta P.hp3_le_d).hasFDerivAt.const_smul P.μ)
  have htot := (((hX.add hY).add hZ1).add hZ2).add hZeta
  convert htot using 1
  ext h k
  simp only [compHess, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply, smul_eq_mul, add_zero, x, y]
  have hXeq :
      P.α • projX P.hp3_le_d h +
        chi P.Ry (projY P.hp3_le_d w) • hessPsi P.c0 P.Rx (projX P.hp3_le_d w) (projX P.hp3_le_d h) +
        (chi' P.Ry (projY P.hp3_le_d w) * projY P.hp3_le_d h) •
          gradPsi P.c0 P.Rx (projX P.hp3_le_d w) =
      P.α • projX P.hp3_le_d h +
        (chi P.Ry (projY P.hp3_le_d w) • hessPsi P.c0 P.Rx (projX P.hp3_le_d w) (projX P.hp3_le_d h) +
        (chi' P.Ry (projY P.hp3_le_d w) * projY P.hp3_le_d h) •
          gradPsi P.c0 P.Rx (projX P.hp3_le_d w)) := by abel
  have hYeq :
      (P.μTilde + chi'' P.Ry (projY P.hp3_le_d w) * psi P.c0 P.Rx (projX P.hp3_le_d w)) *
          projY P.hp3_le_d h +
        chi' P.Ry (projY P.hp3_le_d w) *
          inner ℝ (gradPsi P.c0 P.Rx (projX P.hp3_le_d w)) (projX P.hp3_le_d h) =
      P.μTilde * projY P.hp3_le_d h +
        (chi' P.Ry (projY P.hp3_le_d w) *
          inner ℝ (gradPsi P.c0 P.Rx (projX P.hp3_le_d w)) (projX P.hp3_le_d h) +
        psi P.c0 P.Rx (projX P.hp3_le_d w) *
          (chi'' P.Ry (projY P.hp3_le_d w) * projY P.hp3_le_d h)) := by ring
  rw [hXeq, hYeq]

lemma hasFDerivAt_avgGrad (P : Params) (w : EuclideanSpace ℝ (Fin P.d)) :
    HasFDerivAt P.avgGrad (P.compHess w) w := by
  have h0 := P.hasFDerivAt_compGrad ⟨0, P.hn_pos⟩ w
  have heq : P.avgGrad = fun u => P.compGrad ⟨0, P.hn_pos⟩ u - embedX P.hp3_le_d (P.bVec ⟨0, P.hn_pos⟩) := by
    ext u k
    have hsub : P.compGrad ⟨0, P.hn_pos⟩ u - P.avgGrad u = embedX P.hp3_le_d (P.bVec ⟨0, P.hn_pos⟩) := by
      unfold compGrad avgGrad mkVec
      simp only [map_add]
      abel
    have havg : P.avgGrad u = P.compGrad ⟨0, P.hn_pos⟩ u - embedX P.hp3_le_d (P.bVec ⟨0, P.hn_pos⟩) := by
      rw [← hsub]; abel
    rw [havg]
  rw [heq]
  convert h0.sub (hasFDerivAt_const (embedX P.hp3_le_d (P.bVec ⟨0, P.hn_pos⟩)) w) using 1
  simp

-- Hessian symmetry and quadratic form bounds mu ||h||^2 <= <h, H h> <= L ||h||^2.

lemma compHess_apply_eq (P : Params) (w h : EuclideanSpace ℝ (Fin P.d)) :
    P.compHess w h =
      mkVec P.hp3_le_d
        (P.α • projX P.hp3_le_d h +
          chi P.Ry (projY P.hp3_le_d w) • hessPsi P.c0 P.Rx (projX P.hp3_le_d w) (projX P.hp3_le_d h) +
          (chi' P.Ry (projY P.hp3_le_d w) * projY P.hp3_le_d h) •
            gradPsi P.c0 P.Rx (projX P.hp3_le_d w))
        ((P.μTilde + chi'' P.Ry (projY P.hp3_le_d w) * psi P.c0 P.Rx (projX P.hp3_le_d w)) *
          projY P.hp3_le_d h +
          chi' P.Ry (projY P.hp3_le_d w) *
            inner ℝ (gradPsi P.c0 P.Rx (projX P.hp3_le_d w)) (projX P.hp3_le_d h))
        (P.μ * projZ1 P.hp3_le_d h)
        (P.L * projZ2 P.hp3_le_d h)
        (P.μ • projZeta P.hp3_le_d h) := by
  unfold compHess mkVec
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply, smul_eq_mul]

lemma compHess_symm (P : Params) (w g h : EuclideanSpace ℝ (Fin P.d)) :
    inner ℝ (P.compHess w g) h = inner ℝ g (P.compHess w h) := by
  rw [P.compHess_apply_eq w g, P.compHess_apply_eq w h]
  rw [inner_decomp P.hp3_le_d, inner_decomp P.hp3_le_d]
  simp only [projX_mkVec, projY_mkVec, projZ1_mkVec, projZ2_mkVec, projZeta_mkVec,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [hessPsi_symm, real_inner_comm (projX P.hp3_le_d g) (gradPsi P.c0 P.Rx (projX P.hp3_le_d w))]
  ring

lemma compHess_quad_bounds (P : Params) (w h : EuclideanSpace ℝ (Fin P.d)) :
    P.μ * ‖h‖ ^ 2 ≤ inner ℝ h (P.compHess w h) ∧
    inner ℝ h (P.compHess w h) ≤ P.L * ‖h‖ ^ 2 := by
  let x := projX P.hp3_le_d w
  let y := projY P.hp3_le_d w
  let u := projX P.hp3_le_d h
  let v := projY P.hp3_le_d h
  let h1 := projZ1 P.hp3_le_d h
  let h2 := projZ2 P.hp3_le_d h
  let hζ := projZeta P.hp3_le_d h
  have hquad : inner ℝ h (P.compHess w h) =
      (P.α * ‖u‖ ^ 2 +
        chi P.Ry y * inner ℝ u (hessPsi P.c0 P.Rx x u) +
        2 * v * chi' P.Ry y * inner ℝ (gradPsi P.c0 P.Rx x) u +
        (P.μTilde + chi'' P.Ry y * psi P.c0 P.Rx x) * v ^ 2) +
      P.μ * h1 ^ 2 + P.L * h2 ^ 2 + P.μ * ‖hζ‖ ^ 2 := by
    rw [P.compHess_apply_eq w h, inner_decomp P.hp3_le_d]
    simp only [projX_mkVec, projY_mkVec, projZ1_mkVec, projZ2_mkVec, projZeta_mkVec,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, x, y, u, v, h1, h2, hζ]
    rw [real_inner_comm u (gradPsi P.c0 P.Rx x)]
    ring
  -- Bound the three perturbation terms in Q_core.
  have hterm1 : |chi P.Ry y * inner ℝ u (hessPsi P.c0 P.Rx x u)| ≤ (1 / 8 : ℝ) * P.α * ‖u‖ ^ 2 := by
    rw [abs_mul]
    have hchi : |chi P.Ry y| ≤ P.Ry := le_of_lt (abs_chi_lt P.Ry_pos y)
    have hhess : |inner ℝ u (hessPsi P.c0 P.Rx x u)| ≤ 2 * P.c0 * ‖u‖ ^ 2 :=
      abs_inner_hessPsi_le (le_of_lt P.c0_pos) P.Rx_pos x u
    have hprod : |chi P.Ry y| * |inner ℝ u (hessPsi P.c0 P.Rx x u)| ≤
        P.Ry * (2 * P.c0 * ‖u‖ ^ 2) :=
      mul_le_mul hchi hhess (abs_nonneg _) (le_of_lt P.Ry_pos)
    have hval : P.Ry * (2 * P.c0 * ‖u‖ ^ 2) = (1 / 8 : ℝ) * P.α * ‖u‖ ^ 2 := by
      have hc := P.c0_mul_Ry
      nlinarith
    linarith
  have hterm2 : |chi'' P.Ry y * psi P.c0 P.Rx x| * v ^ 2 ≤ (1 / 4 : ℝ) * P.μTilde * v ^ 2 := by
    rw [abs_mul]
    have hchi2 : |chi'' P.Ry y| ≤ 1 / P.Ry := abs_chi''_le P.Ry_pos y
    have hpsi : |psi P.c0 P.Rx x| ≤ P.c0 * P.Rx ^ 2 := by
      rw [abs_of_nonneg (psi_nonneg (le_of_lt P.c0_pos) P.Rx_pos x)]
      exact le_of_lt (psi_lt P.c0_pos P.Rx_pos x)
    have hRy := P.Ry_pos
    have hprod : |chi'' P.Ry y| * |psi P.c0 P.Rx x| ≤ (1 / P.Ry) * (P.c0 * P.Rx ^ 2) :=
      mul_le_mul hchi2 hpsi (abs_nonneg _) (by positivity)
    have hval : (1 / P.Ry) * (P.c0 * P.Rx ^ 2) = (1 / 4 : ℝ) * P.μTilde := by
      calc (1 / P.Ry) * (P.c0 * P.Rx ^ 2) = P.c0 * P.Rx ^ 2 / P.Ry := by ring
        _ = P.μTilde / 4 := P.c0_Rx_sq_div_Ry
        _ = (1 / 4 : ℝ) * P.μTilde := by ring
    have hle : |chi'' P.Ry y| * |psi P.c0 P.Rx x| ≤ (1 / 4 : ℝ) * P.μTilde := by linarith
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg v)
  have hterm3 : |2 * v * chi' P.Ry y * inner ℝ (gradPsi P.c0 P.Rx x) u| ≤
      (1 / 8 : ℝ) * P.α * ‖u‖ ^ 2 + (1 / 8 : ℝ) * P.μTilde * v ^ 2 := by
    have hstep1 : |2 * v * chi' P.Ry y * inner ℝ (gradPsi P.c0 P.Rx x) u| ≤
        (1 / 4 : ℝ) * Real.sqrt (P.α * P.μTilde) * ‖u‖ * |v| := by
      have habs : |2 * v * chi' P.Ry y * inner ℝ (gradPsi P.c0 P.Rx x) u| =
          2 * |v| * |chi' P.Ry y| * |inner ℝ (gradPsi P.c0 P.Rx x) u| := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [habs]
      have hchi' : |chi' P.Ry y| ≤ 1 := by
        rw [abs_of_pos (chi'_pos P.Ry_pos y)]
        exact chi'_le_one P.Ry_pos y
      have hcs : |inner ℝ (gradPsi P.c0 P.Rx x) u| ≤ P.c0 * P.Rx * ‖u‖ :=
        le_trans (abs_real_inner_le_norm _ _)
          (mul_le_mul_of_nonneg_right (norm_gradPsi_le (le_of_lt P.c0_pos) P.Rx_pos x) (norm_nonneg u))
      have hmul1 : 2 * |v| * |chi' P.Ry y| ≤ 2 * |v| * 1 :=
        mul_le_mul_of_nonneg_left hchi' (by positivity)
      have hmul2 : 2 * |v| * |chi' P.Ry y| * |inner ℝ (gradPsi P.c0 P.Rx x) u| ≤
          (2 * |v| * 1) * (P.c0 * P.Rx * ‖u‖) :=
        mul_le_mul hmul1 hcs (abs_nonneg _) (by positivity)
      calc 2 * |v| * |chi' P.Ry y| * |inner ℝ (gradPsi P.c0 P.Rx x) u|
          ≤ (2 * |v| * 1) * (P.c0 * P.Rx * ‖u‖) := hmul2
        _ = (1 / 4 : ℝ) * Real.sqrt (P.α * P.μTilde) * ‖u‖ * |v| := by
            rw [P.c0_mul_Rx]; ring
    have hstep2 : (1 / 4 : ℝ) * Real.sqrt (P.α * P.μTilde) * ‖u‖ * |v| ≤
        (1 / 8 : ℝ) * P.α * ‖u‖ ^ 2 + (1 / 8 : ℝ) * P.μTilde * v ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt (P.α / 8) * ‖u‖ - Real.sqrt (P.μTilde / 8) * |v|) ^ 2 :=
        sq_nonneg _
      have hαp := P.α_pos
      have hμtp := P.μTilde_pos
      have hα8 : (Real.sqrt (P.α / 8)) ^ 2 = P.α / 8 := Real.sq_sqrt (by positivity)
      have hμ8 : (Real.sqrt (P.μTilde / 8)) ^ 2 = P.μTilde / 8 :=
        Real.sq_sqrt (by positivity)
      have hprod : Real.sqrt (P.α / 8) * Real.sqrt (P.μTilde / 8) =
          Real.sqrt (P.α * P.μTilde) / 8 := by
        rw [← Real.sqrt_mul (by positivity)]
        have heq : (P.α / 8) * (P.μTilde / 8) = (P.α * P.μTilde) / 64 := by ring
        rw [heq, Real.sqrt_div (by positivity)]
        have h64 : Real.sqrt 64 = 8 := by
          rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h64]
      have hvsq : |v| ^ 2 = v ^ 2 := sq_abs v
      have hexp : (Real.sqrt (P.α / 8) * ‖u‖ - Real.sqrt (P.μTilde / 8) * |v|) ^ 2 =
          (1 / 8 : ℝ) * P.α * ‖u‖ ^ 2 + (1 / 8 : ℝ) * P.μTilde * v ^ 2 -
          (1 / 4 : ℝ) * Real.sqrt (P.α * P.μTilde) * ‖u‖ * |v| := by
        calc (Real.sqrt (P.α / 8) * ‖u‖ - Real.sqrt (P.μTilde / 8) * |v|) ^ 2
            = (Real.sqrt (P.α / 8)) ^ 2 * ‖u‖ ^ 2 + (Real.sqrt (P.μTilde / 8)) ^ 2 * |v| ^ 2 -
              2 * (Real.sqrt (P.α / 8) * Real.sqrt (P.μTilde / 8)) * ‖u‖ * |v| := by ring
          _ = (P.α / 8) * ‖u‖ ^ 2 + (P.μTilde / 8) * v ^ 2 -
              2 * (Real.sqrt (P.α * P.μTilde) / 8) * ‖u‖ * |v| := by
              rw [hα8, hμ8, hprod, hvsq]
          _ = (1 / 8 : ℝ) * P.α * ‖u‖ ^ 2 + (1 / 8 : ℝ) * P.μTilde * v ^ 2 -
              (1 / 4 : ℝ) * Real.sqrt (P.α * P.μTilde) * ‖u‖ * |v| := by ring
      linarith [hsq, hexp]
    linarith
  have ht1_lo := (abs_le.mp hterm1).1
  have ht1_hi := (abs_le.mp hterm1).2
  have ht2_abs : |chi'' P.Ry y * psi P.c0 P.Rx x * v ^ 2| ≤ (1 / 4 : ℝ) * P.μTilde * v ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg v)]
    exact hterm2
  have ht2_lo := (abs_le.mp ht2_abs).1
  have ht2_hi := (abs_le.mp ht2_abs).2
  have ht3_lo := (abs_le.mp hterm3).1
  have ht3_hi := (abs_le.mp hterm3).2
  have hnorm : ‖h‖ ^ 2 = ‖u‖ ^ 2 + v ^ 2 + h1 ^ 2 + h2 ^ 2 + ‖hζ‖ ^ 2 :=
    norm_sq_decomp P.hp3_le_d h
  have hα_def : P.α = P.L / 4 := rfl
  have hμt_def : P.μTilde = 2 * P.μ := rfl
  have hκ := P.hκ
  have hμ := P.hμ
  have hL_ge_μ : P.μ ≤ P.L := by linarith
  have hα_lo : P.μ * ‖u‖ ^ 2 ≤ (3 / 4 : ℝ) * P.α * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖u‖)
  have hμt_lo : P.μ * v ^ 2 ≤ (5 / 8 : ℝ) * P.μTilde * v ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg v)
  have h2_lo : P.μ * h2 ^ 2 ≤ P.L * h2 ^ 2 :=
    mul_le_mul_of_nonneg_right hL_ge_μ (sq_nonneg h2)
  have hα_hi : (5 / 4 : ℝ) * P.α * ‖u‖ ^ 2 ≤ P.L * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖u‖)
  have hμt_hi : (11 / 8 : ℝ) * P.μTilde * v ^ 2 ≤ P.L * v ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg v)
  have h1_hi : P.μ * h1 ^ 2 ≤ P.L * h1 ^ 2 :=
    mul_le_mul_of_nonneg_right hL_ge_μ (sq_nonneg h1)
  have hζ_hi : P.μ * ‖hζ‖ ^ 2 ≤ P.L * ‖hζ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hL_ge_μ (sq_nonneg ‖hζ‖)
  constructor
  · rw [hquad, hnorm]
    linarith
  · rw [hquad, hnorm]
    linarith

-- 2-line PSD Cauchy-Schwarz operator norm bound ||compHess P w|| <= L.

lemma opNorm_compHess_le (P : Params) (w : EuclideanSpace ℝ (Fin P.d)) :
    ‖P.compHess w‖ ≤ P.L := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_of_lt P.hL_pos) (fun h => ?_)
  have hpsd_cs : ∀ a b : EuclideanSpace ℝ (Fin P.d),
      (inner ℝ a (P.compHess w b)) ^ 2 ≤
        inner ℝ a (P.compHess w a) * inner ℝ b (P.compHess w b) := by
    intro a b
    have hpoly : ∀ t : ℝ, 0 ≤ inner ℝ (a + t • b) (P.compHess w (a + t • b)) := by
      intro t
      have hlo := (P.compHess_quad_bounds w (a + t • b)).1
      nlinarith [P.hμ, sq_nonneg ‖a + t • b‖]
    have hexp : ∀ t : ℝ, inner ℝ (a + t • b) (P.compHess w (a + t • b)) =
        inner ℝ a (P.compHess w a) + 2 * t * inner ℝ a (P.compHess w b) +
        t ^ 2 * inner ℝ b (P.compHess w b) := by
      intro t
      simp only [map_add, map_smul, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right]
      rw [← P.compHess_symm w a b, real_inner_comm (P.compHess w a) b, P.compHess_symm w a b]
      ring
    by_cases hbb : inner ℝ b (P.compHess w b) = 0
    · by_contra hgt
      push_neg at hgt
      rw [hbb, mul_zero] at hgt
      have hne : inner ℝ a (P.compHess w b) ≠ 0 := by
        intro hz; rw [hz] at hgt; norm_num at hgt
      let t := -(inner ℝ a (P.compHess w a) + 1) / (2 * inner ℝ a (P.compHess w b))
      have ht := hpoly t
      rw [hexp t, hbb] at ht
      have hcancel : 2 * t * inner ℝ a (P.compHess w b) = -(inner ℝ a (P.compHess w a) + 1) := by
        dsimp [t]; field_simp [hne]
      linarith
    · have hbb_pos : 0 < inner ℝ b (P.compHess w b) := by
        have hlo := (P.compHess_quad_bounds w b).1
        have hnn : 0 ≤ inner ℝ b (P.compHess w b) := by nlinarith [P.hμ, sq_nonneg ‖b‖]
        exact lt_of_le_of_ne hnn (Ne.symm hbb)
      let t := -(inner ℝ a (P.compHess w b)) / inner ℝ b (P.compHess w b)
      have ht := hpoly t
      rw [hexp t] at ht
      have hmul := mul_nonneg ht (le_of_lt hbb_pos)
      have hsimp : (inner ℝ a (P.compHess w a) + 2 * t * inner ℝ a (P.compHess w b) +
          t ^ 2 * inner ℝ b (P.compHess w b)) * inner ℝ b (P.compHess w b) =
          inner ℝ a (P.compHess w a) * inner ℝ b (P.compHess w b) -
          (inner ℝ a (P.compHess w b)) ^ 2 := by
        dsimp [t]; field_simp [hbb]; ring
      linarith
  let g := P.compHess w h
  have hcs := hpsd_cs h g
  have hhg : inner ℝ h (P.compHess w g) = ‖g‖ ^ 2 := by
    rw [← P.compHess_symm w h g, real_inner_self_eq_norm_sq]
  rw [hhg] at hcs
  have hha := (P.compHess_quad_bounds w h).2
  have hga := (P.compHess_quad_bounds w g).2
  have hha_nn : 0 ≤ inner ℝ h (P.compHess w h) := by
    have := (P.compHess_quad_bounds w h).1; nlinarith [P.hμ, sq_nonneg ‖h‖]
  have hga_nn : 0 ≤ inner ℝ g (P.compHess w g) := by
    have := (P.compHess_quad_bounds w g).1; nlinarith [P.hμ, sq_nonneg ‖g‖]
  have hL := P.hL_pos
  have h4 : (‖g‖ ^ 2) ^ 2 ≤ (P.L * ‖h‖ ^ 2) * (P.L * ‖g‖ ^ 2) :=
    le_trans hcs (mul_le_mul hha hga hga_nn (by positivity))
  have h2 : ‖g‖ ^ 2 ≤ (P.L * ‖h‖) ^ 2 := by
    by_cases hg0 : ‖g‖ = 0
    · rw [hg0, zero_pow two_ne_zero]; positivity
    · have hg2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0))
      nlinarith
  change ‖g‖ ≤ P.L * ‖h‖
  have hLh : 0 ≤ P.L * ‖h‖ := mul_nonneg (le_of_lt hL) (norm_nonneg h)
  nlinarith [norm_nonneg g, hLh, h2]

-- Claim 1 (Part A): L-Lipschitz gradient of every component f_i.

lemma grad_compFn_lipschitz (P : Params) (i : Fin P.n)
    (w w' : EuclideanSpace ℝ (Fin P.d)) :
    ‖grad (P.compFn i) w - grad (P.compFn i) w'‖ ≤ P.L * ‖w - w'‖ := by
  have heq : grad (P.compFn i) = P.compGrad i := funext (P.grad_compFn i)
  rw [heq]
  have hdiff : ∀ u ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin P.d))),
      DifferentiableAt ℝ (P.compGrad i) u :=
    fun u _ => (P.hasFDerivAt_compGrad i u).differentiableAt
  have hnorm : ∀ u ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin P.d))),
      ‖fderiv ℝ (P.compGrad i) u‖ ≤ P.L := by
    intro u _
    rw [(P.hasFDerivAt_compGrad i u).fderiv]
    exact P.opNorm_compHess_le u
  exact Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hnorm convex_univ
    (Set.mem_univ w') (Set.mem_univ w)

-- Helper: twice-monotone first-order strong convexity from Hessian lower bound.

lemma strongConvex_first_order_of_hess {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {μ : ℝ}
    (hf : ∀ u, HasFDerivAt f (innerSL ℝ (g u)) u)
    (hg : ∀ u, HasFDerivAt g (H u) u)
    (hH : ∀ u h, μ * ‖h‖ ^ 2 ≤ inner ℝ h (H u h))
    (w w' : EuclideanSpace ℝ (Fin d)) :
    f w + inner ℝ (g w) (w' - w) + (μ / 2) * ‖w' - w‖ ^ 2 ≤ f w' := by
  let dir := w' - w
  let line : ℝ → EuclideanSpace ℝ (Fin d) := fun t => w + t • dir
  let φ : ℝ → ℝ := fun t => f (line t) - f w - t * inner ℝ (g w) dir - (μ / 2) * t ^ 2 * ‖dir‖ ^ 2
  let φ' : ℝ → ℝ := fun t => inner ℝ (g (line t)) dir - inner ℝ (g w) dir - μ * t * ‖dir‖ ^ 2
  have hline : ∀ t : ℝ, HasDerivAt line dir t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s • dir) ((1 : ℝ) • dir) t :=
      (hasDerivAt_id t).smul_const dir
    simpa [line] using h1.const_add w
  have hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have h1 : HasDerivAt (fun s => f (line s)) (inner ℝ (g (line t)) dir) t := by
      have hc := (hf (line t)).comp_hasDerivAt t (hline t)
      simpa [innerSL_apply] using hc
    have h2 : HasDerivAt (fun _ : ℝ => f w) 0 t := hasDerivAt_const t (f w)
    have h3 : HasDerivAt (fun s : ℝ => s * inner ℝ (g w) dir) (inner ℝ (g w) dir) t := by
      simpa using (hasDerivAt_id t).mul_const (inner ℝ (g w) dir)
    have h4 : HasDerivAt (fun s : ℝ => (μ / 2) * s ^ 2 * ‖dir‖ ^ 2) (μ * t * ‖dir‖ ^ 2) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        convert hasDerivAt_pow 2 t using 1; ring
      have hmul := (hp.const_mul (μ / 2)).mul_const (‖dir‖ ^ 2)
      convert hmul using 1
      ring
    have htot := ((h1.sub h2).sub h3).sub h4
    convert htot using 1
    dsimp [φ']
    ring
  have hφ' : ∀ t : ℝ, HasDerivAt φ' (inner ℝ dir (H (line t) dir) - μ * ‖dir‖ ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun s => g (line s)) (H (line t) dir) t :=
      (hg (line t)).comp_hasDerivAt t (hline t)
    have h2 : HasDerivAt (fun s => inner ℝ (g (line s)) dir) (inner ℝ dir (H (line t) dir)) t := by
      have hc := (innerSL ℝ dir).hasFDerivAt.comp_hasDerivAt t h1
      have heq : (fun s => inner ℝ (g (line s)) dir) = (innerSL ℝ dir) ∘ (fun s => g (line s)) := by
        ext s; simp [real_inner_comm]
      rw [heq]
      simpa [innerSL_apply] using hc
    have h3 : HasDerivAt (fun _ : ℝ => inner ℝ (g w) dir) 0 t := hasDerivAt_const t _
    have h4 : HasDerivAt (fun s : ℝ => μ * s * ‖dir‖ ^ 2) (μ * ‖dir‖ ^ 2) t := by
      have h := ((hasDerivAt_id t).const_mul μ).mul_const (‖dir‖ ^ 2)
      convert h using 1
      ring
    have htot := (h2.sub h3).sub h4
    convert htot using 1
    ring
  have hmono' : Monotone φ' := monotone_of_deriv_nonneg
    (fun t => (hφ' t).differentiableAt)
    (fun t => by rw [(hφ' t).deriv]; linarith [hH (line t) dir])
  have hφ'_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ φ' t := by
    intro t ht
    have h0 : φ' 0 = 0 := by simp [φ', line]
    rw [← h0]
    exact hmono' ht
  have hmono : MonotoneOn φ (Set.Ici (0 : ℝ)) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => (hφ t).continuousAt.continuousWithinAt)
    (fun t _ => (hφ t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hφ t).deriv]
      exact hφ'_nonneg t (interior_subset ht))
  have h01 : φ 0 ≤ φ 1 := hmono (Set.left_mem_Ici) (by norm_num) (by norm_num)
  have hφ0 : φ 0 = 0 := by simp [φ, line]
  have hφ1 : φ 1 = f w' - f w - inner ℝ (g w) dir - (μ / 2) * ‖dir‖ ^ 2 := by
    simp [φ, line, dir]
  linarith

-- Claim 1 (Part B): mu-strong convexity of compFn i and avgObj (compFn).

lemma compFn_strongConvex_first_order (P : Params) (i : Fin P.n)
    (w w' : EuclideanSpace ℝ (Fin P.d)) :
    P.compFn i w + inner ℝ (grad (P.compFn i) w) (w' - w) + (P.μ / 2) * ‖w' - w‖ ^ 2 ≤
      P.compFn i w' := by
  rw [P.grad_compFn i w]
  exact strongConvex_first_order_of_hess (P.hasFDerivAt_compFn i) (P.hasFDerivAt_compGrad i)
    (fun u h => (P.compHess_quad_bounds u h).1) w w'

lemma compFn_strongConvex_midpoint (P : Params) (i : Fin P.n)
    (w w' : EuclideanSpace ℝ (Fin P.d)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    P.compFn i (a • w + b • w') ≤
      a * P.compFn i w + b * P.compFn i w' - (P.μ / 2) * a * b * ‖w - w'‖ ^ 2 := by
  let wt := a • w + b • w'
  have h1 := P.compFn_strongConvex_first_order i wt w
  have h2 := P.compFn_strongConvex_first_order i wt w'
  have hw : w - wt = b • (w - w') := by
    calc w - wt = (a + b) • w - (a • w + b • w') := by rw [hab, one_smul]
      _ = b • (w - w') := by rw [add_smul, smul_sub]; abel
  have hw' : w' - wt = (-a) • (w - w') := by
    calc w' - wt = (a + b) • w' - (a • w + b • w') := by rw [hab, one_smul]
      _ = (-a) • (w - w') := by rw [add_smul, neg_smul, smul_sub]; abel
  rw [hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, mul_pow, real_inner_smul_right] at h1
  rw [hw', norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ha, mul_pow, real_inner_smul_right] at h2
  have hm1 := mul_le_mul_of_nonneg_left h1 ha
  have hm2 := mul_le_mul_of_nonneg_left h2 hb
  have hsum_ab : a * (b ^ 2 * ‖w - w'‖ ^ 2) + b * (a ^ 2 * ‖w - w'‖ ^ 2) = a * b * ‖w - w'‖ ^ 2 := by
    calc a * (b ^ 2 * ‖w - w'‖ ^ 2) + b * (a ^ 2 * ‖w - w'‖ ^ 2)
        = (a + b) * (a * b * ‖w - w'‖ ^ 2) := by ring
      _ = a * b * ‖w - w'‖ ^ 2 := by rw [hab, one_mul]
  have hcomb : a * P.compFn i wt + b * P.compFn i wt = P.compFn i wt := by
    calc a * P.compFn i wt + b * P.compFn i wt = (a + b) * P.compFn i wt := by ring
      _ = P.compFn i wt := by rw [hab, one_mul]
  have hadd : a * (P.compFn i wt + b * inner ℝ (grad (P.compFn i) wt) (w - w') +
        P.μ / 2 * (b ^ 2 * ‖w - w'‖ ^ 2)) +
      b * (P.compFn i wt + -a * inner ℝ (grad (P.compFn i) wt) (w - w') +
        P.μ / 2 * (a ^ 2 * ‖w - w'‖ ^ 2)) =
      P.compFn i wt + (P.μ / 2) * a * b * ‖w - w'‖ ^ 2 := by
    calc a * (P.compFn i wt + b * inner ℝ (grad (P.compFn i) wt) (w - w') +
          P.μ / 2 * (b ^ 2 * ‖w - w'‖ ^ 2)) +
        b * (P.compFn i wt + -a * inner ℝ (grad (P.compFn i) wt) (w - w') +
          P.μ / 2 * (a ^ 2 * ‖w - w'‖ ^ 2))
        = (a * P.compFn i wt + b * P.compFn i wt) +
          (P.μ / 2) * (a * (b ^ 2 * ‖w - w'‖ ^ 2) + b * (a ^ 2 * ‖w - w'‖ ^ 2)) := by ring
      _ = P.compFn i wt + (P.μ / 2) * a * b * ‖w - w'‖ ^ 2 := by rw [hcomb, hsum_ab]; ring
  linarith [hm1, hm2, hadd]

lemma avgObj_strongConvex_first_order (P : Params) (w w' : EuclideanSpace ℝ (Fin P.d)) :
    avgObj P.compFn w + inner ℝ (grad (avgObj P.compFn) w) (w' - w) + (P.μ / 2) * ‖w' - w‖ ^ 2 ≤
      avgObj P.compFn w' := by
  have hf : ∀ u, HasFDerivAt (avgObj P.compFn) (innerSL ℝ (P.avgGrad u)) u := by
    intro u
    have h := hasFDerivAt_avgObj (fun i => P.hasFDerivAt_compFn i u)
    have hg := P.grad_avgObj_compFn u
    rw [grad_avgObj_eq (fun i => P.hasFDerivAt_compFn i u)] at hg
    rwa [hg] at h
  rw [P.grad_avgObj_compFn w]
  exact strongConvex_first_order_of_hess hf P.hasFDerivAt_avgGrad
    (fun u h => (P.compHess_quad_bounds u h).1) w w'

-- Claim 2: Finite infimum F* = F(0) = 0, blockwise lower bound (5), and global mu-PL.

lemma avgObj_zero (P : Params) : avgObj P.compFn 0 = 0 := by
  rw [P.avgObj_compFn_eq]
  simp [avgFnClosed, psi_zero, chi_zero]

lemma avgGrad_zero (P : Params) : P.avgGrad 0 = 0 := by
  unfold avgGrad mkVec
  simp [gradPsi_zero, psi_zero, chi_zero]

lemma avgObj_ge_quad (P : Params) (w : EuclideanSpace ℝ (Fin P.d)) :
    (P.μ / 2) * ‖w‖ ^ 2 ≤ avgObj P.compFn w := by
  have h := P.avgObj_strongConvex_first_order 0 w
  rw [P.avgObj_zero, P.grad_avgObj_compFn 0, P.avgGrad_zero] at h
  simpa using h

lemma avgObj_nonneg (P : Params) (w : EuclideanSpace ℝ (Fin P.d)) : 0 ≤ avgObj P.compFn w := by
  have h := P.avgObj_ge_quad w
  have hμ := P.hμ
  nlinarith [sq_nonneg ‖w‖]

lemma avgObj_isGLB_zero (P : Params) : IsGLB (Set.range (avgObj P.compFn)) 0 := by
  constructor
  · rintro _ ⟨w, rfl⟩
    exact P.avgObj_nonneg w
  · intro b hb
    have h0 : (0 : ℝ) ∈ Set.range (avgObj P.compFn) := ⟨0, P.avgObj_zero⟩
    exact hb h0

lemma avgObj_PL (P : Params) (w : EuclideanSpace ℝ (Fin P.d)) :
    P.μ * (avgObj P.compFn w - 0) ≤ (1 / 2 : ℝ) * ‖grad (avgObj P.compFn) w‖ ^ 2 := by
  have h := P.avgObj_strongConvex_first_order w 0
  rw [P.avgObj_zero, zero_sub] at h
  have hsq : 0 ≤ ‖(-w) + (P.μ⁻¹) • grad (avgObj P.compFn) w‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr P.hμ),
    real_inner_smul_right, real_inner_comm (grad (avgObj P.compFn) w) (-w)] at hsq
  have hμ := P.hμ
  have hmul := mul_nonneg (le_of_lt hμ) hsq
  have hsimp : P.μ * (‖-w‖ ^ 2 + 2 * (P.μ⁻¹ * inner ℝ (grad (avgObj P.compFn) w) (-w)) +
      (P.μ⁻¹ * ‖grad (avgObj P.compFn) w‖) ^ 2) =
      P.μ * ‖-w‖ ^ 2 + 2 * inner ℝ (grad (avgObj P.compFn) w) (-w) +
      P.μ⁻¹ * ‖grad (avgObj P.compFn) w‖ ^ 2 := by
    field_simp [ne_of_gt hμ]
  rw [hsimp] at hmul
  have hmain : avgObj P.compFn w ≤ (1 / (2 * P.μ)) * ‖grad (avgObj P.compFn) w‖ ^ 2 := by
    have h1 : (1 / (2 * P.μ)) * ‖grad (avgObj P.compFn) w‖ ^ 2 =
        (1 / 2) * (P.μ⁻¹ * ‖grad (avgObj P.compFn) w‖ ^ 2) := by
      field_simp [ne_of_gt hμ]
    linarith
  have hmul2 := mul_le_mul_of_nonneg_left hmain (le_of_lt hμ)
  have hsimp2 : P.μ * ((1 / (2 * P.μ)) * ‖grad (avgObj P.compFn) w‖ ^ 2) =
      (1 / 2 : ℝ) * ‖grad (avgObj P.compFn) w‖ ^ 2 := by
    field_simp [ne_of_gt hμ]
  linarith

-- Blockwise lower bounds (5).

lemma avgObj_core_ge (P : Params) (w : EuclideanSpace ℝ (Fin P.d)) :
    (P.μ / 2) * (‖projX P.hp3_le_d w‖ ^ 2 + (projY P.hp3_le_d w) ^ 2) ≤
      (P.α / 2) * ‖projX P.hp3_le_d w‖ ^ 2 +
      (P.μTilde / 2) * (projY P.hp3_le_d w) ^ 2 +
      chi P.Ry (projY P.hp3_le_d w) * psi P.c0 P.Rx (projX P.hp3_le_d w) := by
  let wCore := mkVec P.hp3_le_d (projX P.hp3_le_d w) (projY P.hp3_le_d w) 0 0 0
  have h := P.avgObj_ge_quad wCore
  rw [P.avgObj_compFn_eq, norm_sq_decomp P.hp3_le_d] at h
  simp only [wCore, avgFnClosed, projX_mkVec, projY_mkVec, projZ1_mkVec, projZ2_mkVec,
    projZeta_mkVec, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    norm_zero, add_zero] at h
  exact h

lemma avgObj_ge_y_sq (P : Params) (w : EuclideanSpace ℝ (Fin P.d)) :
    (P.μ / 2) * (projY P.hp3_le_d w) ^ 2 ≤ avgObj P.compFn w := by
  rw [P.avgObj_compFn_eq]
  unfold avgFnClosed
  have hc := P.avgObj_core_ge w
  have hμ := P.hμ
  have hL := P.hL_pos
  nlinarith [sq_nonneg ‖projX P.hp3_le_d w‖, sq_nonneg (projZ1 P.hp3_le_d w),
    sq_nonneg (projZ2 P.hp3_le_d w), sq_nonneg ‖projZeta P.hp3_le_d w‖]

lemma avgObj_ge_z1_sq (P : Params) (w : EuclideanSpace ℝ (Fin P.d)) :
    (P.μ / 2) * (projZ1 P.hp3_le_d w) ^ 2 ≤ avgObj P.compFn w := by
  rw [P.avgObj_compFn_eq]
  unfold avgFnClosed
  have hc := P.avgObj_core_ge w
  have hμ := P.hμ
  have hL := P.hL_pos
  nlinarith [sq_nonneg ‖projX P.hp3_le_d w‖, sq_nonneg (projY P.hp3_le_d w),
    sq_nonneg (projZ2 P.hp3_le_d w), sq_nonneg ‖projZeta P.hp3_le_d w‖]

lemma avgObj_ge_z2_sq (P : Params) (w : EuclideanSpace ℝ (Fin P.d)) :
    (P.L / 2) * (projZ2 P.hp3_le_d w) ^ 2 ≤ avgObj P.compFn w := by
  rw [P.avgObj_compFn_eq]
  unfold avgFnClosed
  have hc := P.avgObj_core_ge w
  have hμ := P.hμ
  have hL := P.hL_pos
  nlinarith [sq_nonneg ‖projX P.hp3_le_d w‖, sq_nonneg (projY P.hp3_le_d w),
    sq_nonneg (projZ1 P.hp3_le_d w), sq_nonneg ‖projZeta P.hp3_le_d w‖]

-- Claim 4: Initial suboptimality F(w_0) - F* = nu^2 / (2 L) <= nu^2 / L.

lemma avgObj_initPt (P : Params) : avgObj P.compFn P.initPt = P.ν ^ 2 / (2 * P.L) := by
  rw [P.avgObj_compFn_eq]
  unfold avgFnClosed initPt
  simp only [projX_mkVec, projY_mkVec, projZ1_mkVec, projZ2_mkVec, projZeta_mkVec,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    psi_zero, chi_zero, zero_add, add_zero]
  have hμ := P.hμ
  have hL := P.hL_pos
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp [ne_of_gt hμ, ne_of_gt hL]
  ring

lemma avgObj_initPt_le (P : Params) : avgObj P.compFn P.initPt ≤ P.ν ^ 2 / P.L := by
  rw [P.avgObj_initPt]
  have hL := P.hL_pos
  have hnn : 0 ≤ P.ν ^ 2 / P.L := by positivity
  have heq : P.ν ^ 2 / (2 * P.L) = (1 / 2 : ℝ) * (P.ν ^ 2 / P.L) := by ring
  linarith

end Params

-- Constant-step-size SGD recursion for an arbitrary index sequence idx : N -> Fin n.

noncomputable def sgdIterate {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w0 : EuclideanSpace ℝ (Fin d)) (η : ℝ) (idx : ℕ → Fin n) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w0
  | t + 1 => sgdIterate f w0 η idx t - η • grad (f (idx t)) (sgdIterate f w0 η idx t)

namespace Params

-- Coordinate projections along the SGD trajectory for P.

noncomputable def trajW (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) (t : ℕ) :
    EuclideanSpace ℝ (Fin P.d) :=
  sgdIterate P.compFn P.initPt η idx t

noncomputable def trajX (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) (t : ℕ) :
    EuclideanSpace ℝ (Fin P.p) :=
  projX P.hp3_le_d (P.trajW η idx t)

noncomputable def trajY (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) (t : ℕ) : ℝ :=
  projY P.hp3_le_d (P.trajW η idx t)

noncomputable def trajZ1 (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) (t : ℕ) : ℝ :=
  projZ1 P.hp3_le_d (P.trajW η idx t)

noncomputable def trajZ2 (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) (t : ℕ) : ℝ :=
  projZ2 P.hp3_le_d (P.trajW η idx t)

noncomputable def rFactor (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) (t : ℕ) : ℝ :=
  1 - η * (P.α + 2 * P.c0 * P.Rx ^ 4 * chi P.Ry (P.trajY η idx t) /
    (P.Rx ^ 2 + ‖P.trajX η idx t‖ ^ 2) ^ 2)

-- Equations (6)-(8): Exact decoupled coordinate updates.

lemma trajX_zero (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) :
    P.trajX η idx 0 = 0 := by
  simp [trajX, trajW, sgdIterate, initPt, projX_mkVec]

lemma trajY_zero (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) :
    P.trajY η idx 0 = 0 := by
  simp [trajY, trajW, sgdIterate, initPt, projY_mkVec]

lemma trajZ1_zero (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) :
    P.trajZ1 η idx 0 = Real.sqrt (P.ν ^ 2 / (2 * P.μ * P.L)) := by
  simp [trajZ1, trajW, sgdIterate, initPt, projZ1_mkVec]

lemma trajZ2_zero (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) :
    P.trajZ2 η idx 0 = Real.sqrt (P.ν ^ 2 / (2 * P.L ^ 2)) := by
  simp [trajZ2, trajW, sgdIterate, initPt, projZ2_mkVec]

lemma trajX_succ (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) (t : ℕ) :
    P.trajX η idx (t + 1) = P.rFactor η idx t • P.trajX η idx t - η • P.bVec (idx t) := by
  unfold trajX trajW
  simp only [sgdIterate, map_sub, map_smul, P.grad_compFn, compGrad, projX_mkVec]
  unfold gradPsi rFactor trajX trajY trajW
  ext j
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma trajY_succ (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) (t : ℕ) :
    P.trajY η idx (t + 1) =
      (1 - η * P.μTilde) * P.trajY η idx t -
      η * chi' P.Ry (P.trajY η idx t) * psi P.c0 P.Rx (P.trajX η idx t) := by
  unfold trajY trajW
  simp only [sgdIterate, map_sub, map_smul, P.grad_compFn, compGrad, projY_mkVec, smul_eq_mul]
  unfold trajX trajW
  ring

lemma trajZ1_succ (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) (t : ℕ) :
    P.trajZ1 η idx (t + 1) = (1 - η * P.μ) * P.trajZ1 η idx t := by
  unfold trajZ1 trajW
  simp only [sgdIterate, map_sub, map_smul, P.grad_compFn, compGrad, projZ1_mkVec, smul_eq_mul]
  ring

lemma trajZ2_succ (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) (t : ℕ) :
    P.trajZ2 η idx (t + 1) = (1 - η * P.L) * P.trajZ2 η idx t := by
  unfold trajZ2 trajW
  simp only [sgdIterate, map_sub, map_smul, P.grad_compFn, compGrad, projZ2_mkVec, smul_eq_mul]
  ring

lemma trajZ1_closed (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) (t : ℕ) :
    P.trajZ1 η idx t = (1 - η * P.μ) ^ t * Real.sqrt (P.ν ^ 2 / (2 * P.μ * P.L)) := by
  induction t with
  | zero => simp [P.trajZ1_zero]
  | succ k ih =>
      rw [P.trajZ1_succ, ih, pow_succ]
      ring

lemma trajZ2_closed (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) (t : ℕ) :
    P.trajZ2 η idx t = (1 - η * P.L) ^ t * Real.sqrt (P.ν ^ 2 / (2 * P.L ^ 2)) := by
  induction t with
  | zero => simp [P.trajZ2_zero]
  | succ k ih =>
      rw [P.trajZ2_succ, ih, pow_succ]
      ring

-- Lemma 4: Step-size trapping (Cases I and II).

lemma caseI_lower (P : Params) {η : ℝ} (hη : 2 / P.L ≤ η) (idx : ℕ → Fin P.n) :
    P.ν ^ 2 / (4 * P.L) ≤ avgObj P.compFn (P.trajW η idx (P.n * P.K)) := by
  have hL := P.hL_pos
  have h1 : 1 ≤ |1 - η * P.L| := by
    have hηL : 2 ≤ η * P.L := by
      have h := mul_le_mul_of_nonneg_right hη (le_of_lt hL)
      rwa [div_mul_cancel₀ _ (ne_of_gt hL)] at h
    rw [abs_of_neg (by linarith)]
    linarith
  have hpow : 1 ≤ ((1 - η * P.L) ^ (P.n * P.K)) ^ 2 := by
    have h2 : 1 ≤ |1 - η * P.L| ^ (P.n * P.K) := one_le_pow₀ h1
    have h3 : |1 - η * P.L| ^ (P.n * P.K) = |(1 - η * P.L) ^ (P.n * P.K)| := (abs_pow _ _).symm
    rw [h3] at h2
    have h4 : 1 ^ 2 ≤ |(1 - η * P.L) ^ (P.n * P.K)| ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    simpa [sq_abs] using h4
  have hz2_sq : P.ν ^ 2 / (2 * P.L ^ 2) ≤ (P.trajZ2 η idx (P.n * P.K)) ^ 2 := by
    rw [P.trajZ2_closed, mul_pow, Real.sq_sqrt (by positivity)]
    have hnn : 0 ≤ P.ν ^ 2 / (2 * P.L ^ 2) := by positivity
    nlinarith
  have hobj := P.avgObj_ge_z2_sq (P.trajW η idx (P.n * P.K))
  change (P.L / 2) * (P.trajZ2 η idx (P.n * P.K)) ^ 2 ≤ _ at hobj
  have hmul := mul_le_mul_of_nonneg_left hz2_sq (by positivity : 0 ≤ P.L / 2)
  have hval : (P.L / 2) * (P.ν ^ 2 / (2 * P.L ^ 2)) = P.ν ^ 2 / (4 * P.L) := by
    field_simp [ne_of_gt hL]
    ring
  linarith

lemma caseII_lower (P : Params) {η : ℝ} (hη0 : 0 < η) (hη : η < P.ηMin) (idx : ℕ → Fin P.n) :
    P.ν ^ 2 / (12 * P.L) ≤ avgObj P.compFn (P.trajW η idx (P.n * P.K)) := by
  have hμ := P.hμ
  have hL := P.hL_pos
  have hn8 : (8 : ℝ) ≤ (P.n : ℝ) := by exact_mod_cast P.hn
  have hK1 : (1 : ℝ) ≤ (P.K : ℝ) := by exact_mod_cast P.hK
  have hnK_pos : (0 : ℝ) < (P.n : ℝ) * (P.K : ℝ) := by positivity
  have h4η : 4 * η * P.μ * ((P.n : ℝ) * (P.K : ℝ)) < 1 := by
    unfold ηMin at hη
    have hden : 0 < 4 * P.μ * (P.n : ℝ) * (P.K : ℝ) := by positivity
    have h := (lt_div_iff₀ hden).mp hη
    linarith
  have hu0 : 0 ≤ η * P.μ := by positivity
  have hu1 : η * P.μ ≤ 1 / 2 := by nlinarith
  have hexp1 : Real.exp (-2 * (η * P.μ)) ≤ 1 - η * P.μ :=
    exp_neg_two_mul_le_one_sub hu0 hu1
  have hpow : Real.exp (-4 * η * P.μ * ((P.n : ℝ) * (P.K : ℝ))) ≤
      ((1 - η * P.μ) ^ (P.n * P.K)) ^ 2 := by
    have h2 : (Real.exp (-2 * (η * P.μ))) ^ (2 * (P.n * P.K)) ≤ (1 - η * P.μ) ^ (2 * (P.n * P.K)) :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp1 (2 * (P.n * P.K))
    have hLhs : (Real.exp (-2 * (η * P.μ))) ^ (2 * (P.n * P.K)) =
        Real.exp (-4 * η * P.μ * ((P.n : ℝ) * (P.K : ℝ))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hRhs : (1 - η * P.μ) ^ (2 * (P.n * P.K)) = ((1 - η * P.μ) ^ (P.n * P.K)) ^ 2 := by
      rw [mul_comm 2 (P.n * P.K), pow_mul]
    rw [hLhs, hRhs] at h2
    exact h2
  have hexp_ge : (1 / 3 : ℝ) ≤ ((1 - η * P.μ) ^ (P.n * P.K)) ^ 2 := by
    have hmono : Real.exp (-1) ≤ Real.exp (-4 * η * P.μ * ((P.n : ℝ) * (P.K : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith [one_third_lt_exp_neg_one]
  have hz1_sq : (1 / 3 : ℝ) * (P.ν ^ 2 / (2 * P.μ * P.L)) ≤
      (P.trajZ1 η idx (P.n * P.K)) ^ 2 := by
    rw [P.trajZ1_closed, mul_pow, Real.sq_sqrt (by positivity)]
    have hnn : 0 ≤ P.ν ^ 2 / (2 * P.μ * P.L) := by positivity
    nlinarith
  have hobj := P.avgObj_ge_z1_sq (P.trajW η idx (P.n * P.K))
  change (P.μ / 2) * (P.trajZ1 η idx (P.n * P.K)) ^ 2 ≤ _ at hobj
  have hmul := mul_le_mul_of_nonneg_left hz1_sq (by positivity : 0 ≤ P.μ / 2)
  have hval : (P.μ / 2) * ((1 / 3 : ℝ) * (P.ν ^ 2 / (2 * P.μ * P.L))) = P.ν ^ 2 / (12 * P.L) := by
    field_simp [ne_of_gt hμ, ne_of_gt hL]
    ring
  linarith

-- Lemma 5: Block length m, contraction bounds, and unavoidable x-excursions in Case III.

noncomputable def blockLen (P : Params) (η : ℝ) : ℕ :=
  max 1 (min (P.p / 8) (Nat.floor (4 / (9 * η * P.α))))

lemma blockLen_ge_one (P : Params) (η : ℝ) : 1 ≤ P.blockLen η :=
  le_max_left _ _

lemma blockLen_le_div8 (P : Params) (η : ℝ) : P.blockLen η ≤ P.p / 8 := by
  unfold blockLen
  have h1 : 1 ≤ P.p / 8 := by have := P.hp_ge_8; omega
  exact max_le h1 (min_le_left _ _)

lemma eight_mul_blockLen_le_p (P : Params) (η : ℝ) : 8 * P.blockLen η ≤ P.p := by
  have h := P.blockLen_le_div8 η
  omega

lemma rFactor_bounds (P : Params) {η : ℝ} (hη0 : 0 < η) (hη : η < 2 / P.L)
    (idx : ℕ → Fin P.n) (t : ℕ) :
    (1 - (9 / 8 : ℝ) * η * P.α ≤ P.rFactor η idx t ∧
     P.rFactor η idx t ≤ 1 - (7 / 8 : ℝ) * η * P.α) ∧
    ((7 / 16 : ℝ) < P.rFactor η idx t ∧ P.rFactor η idx t < 1) := by
  unfold rFactor
  set x := P.trajX η idx t
  set y := P.trajY η idx t
  have hRx := P.Rx_pos
  have hc0 := P.c0_pos
  have hd : 0 < P.Rx ^ 2 + ‖x‖ ^ 2 := denom_psi_pos hRx x
  have hfrac_le : P.Rx ^ 4 / (P.Rx ^ 2 + ‖x‖ ^ 2) ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hd)]
    nlinarith [sq_nonneg ‖x‖]
  have hfrac_nn : 0 ≤ P.Rx ^ 4 / (P.Rx ^ 2 + ‖x‖ ^ 2) ^ 2 := by positivity
  have hchi : |chi P.Ry y| ≤ P.Ry := le_of_lt (abs_chi_lt P.Ry_pos y)
  have hpert : |2 * P.c0 * P.Rx ^ 4 * chi P.Ry y / (P.Rx ^ 2 + ‖x‖ ^ 2) ^ 2| ≤ P.α / 8 := by
    have heq : 2 * P.c0 * P.Rx ^ 4 * chi P.Ry y / (P.Rx ^ 2 + ‖x‖ ^ 2) ^ 2 =
        (2 * P.c0) * (P.Rx ^ 4 / (P.Rx ^ 2 + ‖x‖ ^ 2) ^ 2) * chi P.Ry y := by ring
    rw [heq, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * P.c0),
      abs_of_nonneg hfrac_nn]
    have h1 : (2 * P.c0) * (P.Rx ^ 4 / (P.Rx ^ 2 + ‖x‖ ^ 2) ^ 2) ≤ 2 * P.c0 := by nlinarith
    have h2 : (2 * P.c0) * (P.Rx ^ 4 / (P.Rx ^ 2 + ‖x‖ ^ 2) ^ 2) * |chi P.Ry y| ≤
        (2 * P.c0) * P.Ry :=
      mul_le_mul h1 hchi (abs_nonneg _) (by positivity)
    have hval : (2 * P.c0) * P.Ry = P.α / 8 := by
      have hc := P.c0_mul_Ry
      linarith
    linarith
  have hlo := (abs_le.mp hpert).1
  have hhi := (abs_le.mp hpert).2
  have hL := P.hL_pos
  have hηL : η * P.L < 2 := (lt_div_iff₀ hL).mp hη
  have hα_def : P.α = P.L / 4 := rfl
  have hα_pos := P.α_pos
  have hηα : 0 < η * P.α := by positivity
  have hηα_hi : η * P.α < 1 / 2 := by rw [hα_def]; linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

lemma rho_bounds (P : Params) {η : ℝ} (hη0 : 0 < η) (hη : η < 2 / P.L) :
    (3 / 4 : ℝ) < 1 - η * P.μTilde ∧ 1 - η * P.μTilde < 1 := by
  have hL := P.hL_pos
  have hμ := P.hμ
  have hκ := P.hκ
  have hηL : η * P.L < 2 := (lt_div_iff₀ hL).mp hη
  have hμt : P.μTilde = 2 * P.μ := rfl
  have hμtp := P.μTilde_pos
  have hημt : η * P.μTilde < 1 / 4 := by
    have h1 : η * (16 * P.μ) ≤ η * P.L := mul_le_mul_of_nonneg_left hκ (le_of_lt hη0)
    rw [hμt]; linarith
  have hημt_pos : 0 < η * P.μTilde := by positivity
  exact ⟨by linarith, by linarith⟩

lemma rho_pow_blockLen_ge_half (P : Params) {η : ℝ} (hη0 : 0 < η) (hη : η < 2 / P.L) :
    (1 / 2 : ℝ) ≤ (1 - η * P.μTilde) ^ (P.blockLen η) := by
  have hrho := P.rho_bounds hη0 hη
  by_cases hm1 : P.blockLen η = 1
  · rw [hm1, pow_one]
    linarith [hrho.1]
  · have hm_ge2 : 2 ≤ P.blockLen η := by
      have hge1 := P.blockLen_ge_one η
      omega
    have hm_le_floor : P.blockLen η ≤ Nat.floor (4 / (9 * η * P.α)) := by
      unfold blockLen at hm_ge2 ⊢
      have hmin : 2 ≤ min (P.p / 8) (Nat.floor (4 / (9 * η * P.α))) := by omega
      have hmax : max 1 (min (P.p / 8) (Nat.floor (4 / (9 * η * P.α)))) =
          min (P.p / 8) (Nat.floor (4 / (9 * η * P.α))) := by omega
      rw [hmax]
      exact min_le_right _ _
    have hα := P.α_pos
    have hm_le_real : (P.blockLen η : ℝ) ≤ 4 / (9 * η * P.α) := by
      have h1 : (P.blockLen η : ℝ) ≤ (Nat.floor (4 / (9 * η * P.α)) : ℝ) := by
        exact_mod_cast hm_le_floor
      exact le_trans h1 (Nat.floor_le (by positivity))
    have h9 : (P.blockLen η : ℝ) * (9 * η * P.α) ≤ 4 :=
      (le_div_iff₀ (by positivity : 0 < 9 * η * P.α)).mp hm_le_real
    have hα_def : P.α = P.L / 4 := rfl
    have hμt_def : P.μTilde = 2 * P.μ := rfl
    have hκ := P.hκ
    have hprod_le : (P.blockLen η : ℝ) * (η * P.μTilde) ≤ 2 / 9 := by
      have hηm : 0 ≤ (P.blockLen η : ℝ) * η := by positivity
      have h1 : (P.blockLen η : ℝ) * η * P.μTilde * 8 ≤ (P.blockLen η : ℝ) * η * P.L := by
        nlinarith
      nlinarith
    have hbern := one_add_mul_le_pow (a := -(η * P.μTilde)) (by linarith [hrho.1]) (P.blockLen η)
    have hrew : (1 + -(η * P.μTilde)) ^ (P.blockLen η) = (1 - η * P.μTilde) ^ (P.blockLen η) := by
      ring
    rw [hrew] at hbern
    linarith

-- Linear unrolling of the x-recursion from s to s + m.

noncomputable def rProd (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) (s m : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico s (s + m), P.rFactor η idx j

noncomputable def rWeight (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) (s m : ℕ) (l : Fin m) : ℝ :=
  ∏ j ∈ Finset.Ico (s + l.val + 1) (s + m), P.rFactor η idx j

lemma trajX_unroll (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) (s m : ℕ) :
    P.trajX η idx (s + m) =
      P.rProd η idx s m • P.trajX η idx s -
      η • ∑ l : Fin m, P.rWeight η idx s m l • P.bVec (idx (s + l.val)) := by
  induction m with
  | zero =>
      simp [rProd]
  | succ k ih =>
      have hstep : P.trajX η idx (s + (k + 1)) =
          P.rFactor η idx (s + k) • P.trajX η idx (s + k) - η • P.bVec (idx (s + k)) := by
        simpa [Nat.add_assoc] using P.trajX_succ η idx (s + k)
      rw [hstep, ih]
      have hrProd_succ : P.rProd η idx s (k + 1) = P.rFactor η idx (s + k) * P.rProd η idx s k := by
        unfold rProd
        have hle : s ≤ s + k := Nat.le_add_right s k
        rw [show s + (k + 1) = (s + k) + 1 by omega, Finset.prod_Ico_succ_top hle, mul_comm]
      have hsum_succ :
          ∑ l : Fin (k + 1), P.rWeight η idx s (k + 1) l • P.bVec (idx (s + l.val)) =
          P.rFactor η idx (s + k) •
            (∑ l : Fin k, P.rWeight η idx s k l • P.bVec (idx (s + l.val))) +
          P.bVec (idx (s + k)) := by
        rw [Fin.sum_univ_castSucc, Finset.smul_sum]
        congr 1
        · refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [smul_smul]
          congr 1
          unfold rWeight
          change ∏ j ∈ Finset.Ico (s + l.val + 1) (s + (k + 1)), P.rFactor η idx j =
            P.rFactor η idx (s + k) * ∏ j ∈ Finset.Ico (s + l.val + 1) (s + k), P.rFactor η idx j
          have hle : s + l.val + 1 ≤ s + k := by omega
          rw [show s + (k + 1) = (s + k) + 1 by omega, Finset.prod_Ico_succ_top hle, mul_comm]
        · unfold rWeight
          simp only [Fin.val_last, show s + (k + 1) = s + k + 1 by omega, Finset.Ico_self,
            Finset.prod_empty, one_smul]
      rw [hrProd_succ, hsum_succ, smul_sub, smul_smul, smul_add, smul_comm (P.rFactor η idx (s + k)) η]
      abel

lemma rProd_lt_one (P : Params) {η : ℝ} (hη0 : 0 < η) (hη : η < 2 / P.L)
    (idx : ℕ → Fin P.n) (s : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    0 < P.rProd η idx s m ∧ P.rProd η idx s m < 1 := by
  unfold rProd
  have hpos : ∀ j ∈ Finset.Ico s (s + m), 0 < P.rFactor η idx j := by
    intro j _
    linarith [(P.rFactor_bounds hη0 hη idx j).2.1]
  have hlt1 : ∀ j ∈ Finset.Ico s (s + m), P.rFactor η idx j < 1 := by
    intro j _
    exact (P.rFactor_bounds hη0 hη idx j).2.2
  constructor
  · exact Finset.prod_pos hpos
  · have hsplit : Finset.Ico s (s + m) = insert s (Finset.Ico (s + 1) (s + m)) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit, Finset.prod_insert (by simp)]
    have hrest_le : ∏ j ∈ Finset.Ico (s + 1) (s + m), P.rFactor η idx j ≤ 1 :=
      Finset.prod_le_one
        (fun j hj => le_of_lt (hpos j (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hj).1; omega, (Finset.mem_Ico.mp hj).2⟩)))
        (fun j hj => le_of_lt (hlt1 j (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hj).1; omega, (Finset.mem_Ico.mp hj).2⟩)))
    have hrest_nn : 0 ≤ ∏ j ∈ Finset.Ico (s + 1) (s + m), P.rFactor η idx j :=
      Finset.prod_nonneg
        (fun j hj => le_of_lt (hpos j (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hj).1; omega, (Finset.mem_Ico.mp hj).2⟩)))
    have hrs := hlt1 s (Finset.mem_Ico.mpr ⟨le_refl s, by omega⟩)
    have hrs_pos := hpos s (Finset.mem_Ico.mpr ⟨le_refl s, by omega⟩)
    nlinarith

lemma rWeight_ge_half (P : Params) {η : ℝ} (hη0 : 0 < η) (hη : η < 2 / P.L)
    (idx : ℕ → Fin P.n) (s : ℕ) (l : Fin (P.blockLen η)) :
    (1 / 2 : ℝ) ≤ P.rWeight η idx s (P.blockLen η) l := by
  by_cases hm1 : P.blockLen η = 1
  · unfold rWeight
    have hemp : Finset.Ico (s + l.val + 1) (s + P.blockLen η) = ∅ :=
      Finset.Ico_eq_empty (by omega)
    rw [hemp]
    norm_num
  · have hm_ge2 : 2 ≤ P.blockLen η := by have := P.blockLen_ge_one η; omega
    have hm_le_floor : P.blockLen η ≤ Nat.floor (4 / (9 * η * P.α)) := by
      unfold blockLen at hm_ge2 ⊢
      have hmax : max 1 (min (P.p / 8) (Nat.floor (4 / (9 * η * P.α)))) =
          min (P.p / 8) (Nat.floor (4 / (9 * η * P.α))) := by omega
      rw [hmax]
      exact min_le_right _ _
    have hα := P.α_pos
    have hm_le_real : (P.blockLen η : ℝ) ≤ 4 / (9 * η * P.α) :=
      le_trans (by exact_mod_cast hm_le_floor) (Nat.floor_le (by positivity))
    have h9 : (P.blockLen η : ℝ) * (9 * η * P.α) ≤ 4 :=
      (le_div_iff₀ (by positivity : 0 < 9 * η * P.α)).mp hm_le_real
    have hbase_nn : 0 ≤ 1 - (9 / 8 : ℝ) * η * P.α := by
      have hL := P.hL_pos
      have hηL : η * P.L < 2 := (lt_div_iff₀ hL).mp hη
      have hα_def : P.α = P.L / 4 := rfl
      rw [hα_def]
      linarith
    have hprod_ge : (1 - (9 / 8 : ℝ) * η * P.α) ^ (Finset.Ico (s + l.val + 1) (s + P.blockLen η)).card ≤
        P.rWeight η idx s (P.blockLen η) l := by
      unfold rWeight
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => hbase_nn)
        (fun j _ => (P.rFactor_bounds hη0 hη idx j).1.1)
    have hcard_le : (Finset.Ico (s + l.val + 1) (s + P.blockLen η)).card ≤ P.blockLen η := by
      rw [Nat.card_Ico]
      omega
    have hcardR : ((Finset.Ico (s + l.val + 1) (s + P.blockLen η)).card : ℝ) ≤ (P.blockLen η : ℝ) := by
      exact_mod_cast hcard_le
    have hbern := one_add_mul_le_pow (a := -((9 / 8 : ℝ) * η * P.α)) (by linarith)
      (Finset.Ico (s + l.val + 1) (s + P.blockLen η)).card
    have hrew : (1 + -((9 / 8 : ℝ) * η * P.α)) ^ (Finset.Ico (s + l.val + 1) (s + P.blockLen η)).card =
        (1 - (9 / 8 : ℝ) * η * P.α) ^ (Finset.Ico (s + l.val + 1) (s + P.blockLen η)).card := by
      ring
    rw [hrew] at hbern
    have hηα_pos : 0 < (9 / 8 : ℝ) * η * P.α := by positivity
    have hmul : ((Finset.Ico (s + l.val + 1) (s + P.blockLen η)).card : ℝ) * ((9 / 8 : ℝ) * η * P.α) ≤
        (P.blockLen η : ℝ) * ((9 / 8 : ℝ) * η * P.α) :=
      mul_le_mul_of_nonneg_right hcardR (le_of_lt hηα_pos)
    linarith

-- Sub-regime lower bound (1 / (4 sqrt 2)) * eta * nu * sqrt m >= Rx.

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

private lemma block_excursion_regime_a (P : Params) {η : ℝ} (hη_lo : P.ηMin ≤ η)
    (hA : η ≤ 4 / (9 * P.α * ((P.p / 8 : ℕ) : ℝ))) :
    P.Rx ≤ (1 / (4 * Real.sqrt 2)) * η * P.ν * Real.sqrt (P.blockLen η : ℝ) := by
  have hη0 : 0 < η := lt_of_lt_of_le P.ηMin_pos hη_lo
  have hα := P.α_pos
  have hμ := P.hμ
  have hν := P.hν
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_pos
  have hn_pos : (0 : ℝ) < (P.n : ℝ) := Nat.cast_pos.mpr P.hn_pos
  have hK_pos : (0 : ℝ) < (P.K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one P.hK)
  have hp8_pos : (0 : ℝ) < ((P.p / 8 : ℕ) : ℝ) := by
    have : 1 ≤ P.p / 8 := by have := P.hp_ge_8; omega
    exact Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (P.blockLen η : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (P.blockLen_ge_one η))
  have hfl : P.p / 8 ≤ Nat.floor (4 / (9 * η * P.α)) := by
    rw [Nat.le_floor_iff (by positivity)]
    rw [le_div_iff₀ (by positivity : 0 < 9 * η * P.α)]
    have h1 := (le_div_iff₀ (by positivity : 0 < 9 * P.α * ((P.p / 8 : ℕ) : ℝ))).mp hA
    linarith
  have hm_eq : P.blockLen η = P.p / 8 := by
    unfold blockLen
    have h1 : 1 ≤ P.p / 8 := by have := P.hp_ge_8; omega
    rw [min_eq_left hfl, max_eq_right h1]
  have hm_ge_p15 : (P.p : ℝ) / 15 ≤ (P.blockLen η : ℝ) := by
    rw [hm_eq]
    have hnat : P.p ≤ 15 * (P.p / 8) := by have := P.hp_ge_8; omega
    have hR : (P.p : ℝ) ≤ 15 * ((P.p / 8 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hsq : P.Rx ^ 2 ≤ ((1 / (4 * Real.sqrt 2)) * η * P.ν * Real.sqrt (P.blockLen η : ℝ)) ^ 2 := by
    have hRhs : ((1 / (4 * Real.sqrt 2)) * η * P.ν * Real.sqrt (P.blockLen η : ℝ)) ^ 2 =
        η ^ 2 * P.ν ^ 2 * (P.blockLen η : ℝ) / 32 := by
      rw [mul_pow, mul_pow, mul_pow, one_div, inv_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (le_of_lt hm_pos)]
      ring
    have hLhs : P.Rx ^ 2 = P.ν ^ 2 * (P.p : ℝ) / (9216 * (P.μ * (P.n : ℝ) * (P.K : ℝ)) ^ 2) := by
      unfold Rx
      rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hp_pos)]
      ring
    rw [hRhs, hLhs]
    have hη_sq : (1 / (16 * (P.μ * (P.n : ℝ) * (P.K : ℝ)) ^ 2)) ≤ η ^ 2 := by
      have h1 : P.ηMin ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (le_of_lt P.ηMin_pos) hη_lo 2
      have h2 : P.ηMin ^ 2 = 1 / (16 * (P.μ * (P.n : ℝ) * (P.K : ℝ)) ^ 2) := by
        unfold ηMin
        ring
      linarith
    have hden_pos : 0 < (P.μ * (P.n : ℝ) * (P.K : ℝ)) ^ 2 := by positivity
    have hmul1 : (1 / (16 * (P.μ * (P.n : ℝ) * (P.K : ℝ)) ^ 2)) * (P.ν ^ 2 * ((P.p : ℝ) / 15)) ≤
        η ^ 2 * (P.ν ^ 2 * (P.blockLen η : ℝ)) := by
      have hνm : P.ν ^ 2 * ((P.p : ℝ) / 15) ≤ P.ν ^ 2 * (P.blockLen η : ℝ) :=
        mul_le_mul_of_nonneg_left hm_ge_p15 (sq_nonneg P.ν)
      exact mul_le_mul hη_sq hνm (by positivity) (sq_nonneg η)
    have h7680 : P.ν ^ 2 * (P.p : ℝ) / (9216 * (P.μ * (P.n : ℝ) * (P.K : ℝ)) ^ 2) ≤
        ((1 / (16 * (P.μ * (P.n : ℝ) * (P.K : ℝ)) ^ 2)) * (P.ν ^ 2 * ((P.p : ℝ) / 15))) / 32 := by
      have heq : ((1 / (16 * (P.μ * (P.n : ℝ) * (P.K : ℝ)) ^ 2)) * (P.ν ^ 2 * ((P.p : ℝ) / 15))) / 32 =
          P.ν ^ 2 * (P.p : ℝ) / (7680 * (P.μ * (P.n : ℝ) * (P.K : ℝ)) ^ 2) := by ring
      rw [heq]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      linarith
    have h32 : ((1 / (16 * (P.μ * (P.n : ℝ) * (P.K : ℝ)) ^ 2)) * (P.ν ^ 2 * ((P.p : ℝ) / 15))) / 32 ≤
        η ^ 2 * P.ν ^ 2 * (P.blockLen η : ℝ) / 32 := by
      have heq : η ^ 2 * P.ν ^ 2 * (P.blockLen η : ℝ) = η ^ 2 * (P.ν ^ 2 * (P.blockLen η : ℝ)) := by ring
      rw [heq]
      linarith
    linarith
  have hRhs_nn : 0 ≤ (1 / (4 * Real.sqrt 2)) * η * P.ν * Real.sqrt (P.blockLen η : ℝ) := by positivity
  exact le_of_sq_le_sq_nonneg hRhs_nn hsq

private lemma block_excursion_regime_b (P : Params) {η : ℝ} (hη0 : 0 < η)
    (hA : 4 / (9 * P.α * ((P.p / 8 : ℕ) : ℝ)) < η) (hB : η ≤ 4 / (9 * P.α)) :
    P.Rx ≤ (1 / (4 * Real.sqrt 2)) * η * P.ν * Real.sqrt (P.blockLen η : ℝ) := by
  have hα := P.α_pos
  have hL := P.hL_pos
  have hμ := P.hμ
  have hν := P.hν
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_pos
  have hn_pos : (0 : ℝ) < (P.n : ℝ) := Nat.cast_pos.mpr P.hn_pos
  have hK_pos : (0 : ℝ) < (P.K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one P.hK)
  have hp8_pos : (0 : ℝ) < ((P.p / 8 : ℕ) : ℝ) := by
    have : 1 ≤ P.p / 8 := by have := P.hp_ge_8; omega
    exact Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (P.blockLen η : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (P.blockLen_ge_one η))
  have hu_ge1 : (1 : ℝ) ≤ 4 / (9 * η * P.α) := by
    rw [le_div_iff₀ (by positivity : 0 < 9 * η * P.α)]
    have h1 := (le_div_iff₀ (by positivity : 0 < 9 * P.α)).mp hB
    linarith
  have hfl_ge1 : 1 ≤ Nat.floor (4 / (9 * η * P.α)) :=
    (Nat.le_floor_iff (by positivity : 0 ≤ 4 / (9 * η * P.α))).mpr (by simpa using hu_ge1)
  have hfl_lt : Nat.floor (4 / (9 * η * P.α)) ≤ P.p / 8 := by
    have hlt : 4 / (9 * η * P.α) < ((P.p / 8 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ (by positivity : 0 < 9 * η * P.α)]
      have h1 := (div_lt_iff₀ (by positivity : 0 < 9 * P.α * ((P.p / 8 : ℕ) : ℝ))).mp hA
      linarith
    exact le_of_lt ((Nat.floor_lt' (by have := P.hp_ge_8; omega)).mpr hlt)
  have hm_eq : P.blockLen η = Nat.floor (4 / (9 * η * P.α)) := by
    unfold blockLen
    rw [min_eq_right hfl_lt, max_eq_right hfl_ge1]
  have hm_gt : 8 / (9 * η * P.L) < (P.blockLen η : ℝ) := by
    rw [hm_eq]
    have h1 : 4 / (9 * η * P.α) < (Nat.floor (4 / (9 * η * P.α)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : (1 : ℝ) ≤ (Nat.floor (4 / (9 * η * P.α)) : ℝ) := by exact_mod_cast hfl_ge1
    have hα_def : P.α = P.L / 4 := rfl
    have h3 : 4 / (9 * η * P.α) = 2 * (8 / (9 * η * P.L)) := by
      rw [hα_def]; field_simp [ne_of_gt hη0, ne_of_gt hL]; ring
    linarith
  have hη_gt : 128 / (9 * P.L * (P.p : ℝ)) < η := by
    have hp8_le : ((P.p / 8 : ℕ) : ℝ) ≤ (P.p : ℝ) / 8 := by
      have hnat : 8 * (P.p / 8) ≤ P.p := by omega
      have hR : 8 * ((P.p / 8 : ℕ) : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast hnat
      linarith
    have hα_def : P.α = P.L / 4 := rfl
    have hbound : 128 / (9 * P.L * (P.p : ℝ)) ≤ 4 / (9 * P.α * ((P.p / 8 : ℕ) : ℝ)) := by
      rw [hα_def, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hp8_le (by positivity : 0 ≤ 128 * (9 * (P.L / 4)))
      have heq : 128 * (9 * (P.L / 4)) * ((P.p : ℝ) / 8) = 4 * (9 * P.L * (P.p : ℝ)) := by ring
      linarith
    linarith
  have hsq : P.Rx ^ 2 ≤ ((1 / (4 * Real.sqrt 2)) * η * P.ν * Real.sqrt (P.blockLen η : ℝ)) ^ 2 := by
    have hRhs : ((1 / (4 * Real.sqrt 2)) * η * P.ν * Real.sqrt (P.blockLen η : ℝ)) ^ 2 =
        η ^ 2 * P.ν ^ 2 * (P.blockLen η : ℝ) / 32 := by
      rw [mul_pow, mul_pow, mul_pow, one_div, inv_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (le_of_lt hm_pos)]
      ring
    rw [hRhs]
    have hstep1 : η * P.ν ^ 2 / (36 * P.L) ≤ η ^ 2 * P.ν ^ 2 * (P.blockLen η : ℝ) / 32 := by
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt hm_gt) (by positivity : 0 ≤ η ^ 2 * P.ν ^ 2)
      have hsimp : η ^ 2 * P.ν ^ 2 * (8 / (9 * η * P.L)) = 8 * η * P.ν ^ 2 / (9 * P.L) := by
        field_simp [ne_of_gt hη0, ne_of_gt hL]
      rw [hsimp] at hmul
      have hdiv : (8 * η * P.ν ^ 2 / (9 * P.L)) / 32 = η * P.ν ^ 2 / (36 * P.L) := by ring
      linarith
    have hstep2 : P.ν ^ 2 / (4 * P.L ^ 2 * (P.p : ℝ)) ≤ η * P.ν ^ 2 / (36 * P.L) := by
      have hmul := mul_le_mul_of_nonneg_right (le_of_lt hη_gt) (sq_nonneg P.ν)
      have h32 : P.ν ^ 2 / (4 * P.L ^ 2 * (P.p : ℝ)) ≤
          (128 / (9 * P.L * (P.p : ℝ))) * P.ν ^ 2 / (36 * P.L) := by
        have heq : (128 / (9 * P.L * (P.p : ℝ))) * P.ν ^ 2 / (36 * P.L) =
            32 * P.ν ^ 2 / (81 * P.L ^ 2 * (P.p : ℝ)) := by
          field_simp [ne_of_gt hL, ne_of_gt hp_pos]
          ring
        rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
        have hnn : 0 ≤ P.ν ^ 2 * (P.L ^ 2 * (P.p : ℝ)) := by positivity
        have h81 : P.ν ^ 2 * (81 * P.L ^ 2 * (P.p : ℝ)) = 81 * (P.ν ^ 2 * (P.L ^ 2 * (P.p : ℝ))) := by ring
        have h128 : 32 * P.ν ^ 2 * (4 * P.L ^ 2 * (P.p : ℝ)) = 128 * (P.ν ^ 2 * (P.L ^ 2 * (P.p : ℝ))) := by ring
        linarith
      have hdiv2 : (128 / (9 * P.L * (P.p : ℝ))) * P.ν ^ 2 / (36 * P.L) ≤
          η * P.ν ^ 2 / (36 * P.L) :=
        div_le_div_of_nonneg_right hmul (by positivity)
      linarith
    have hstep3 : P.Rx ^ 2 ≤ P.ν ^ 2 / (4 * P.L ^ 2 * (P.p : ℝ)) := by
      unfold Rx
      rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hp_pos)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hp_le_n : (P.p : ℝ) ≤ (P.n : ℝ) := by exact_mod_cast P.hp_le_n
      have hL_le_μK : P.L ≤ P.μ * (P.K : ℝ) := by linarith [(div_le_iff₀ hμ).mp P.hKκ]
      have hLp : P.L * (P.p : ℝ) ≤ P.μ * (P.n : ℝ) * (P.K : ℝ) := by
        have h1 : P.L * (P.p : ℝ) ≤ (P.μ * (P.K : ℝ)) * (P.n : ℝ) :=
          mul_le_mul hL_le_μK hp_le_n (le_of_lt hp_pos) (by positivity)
        linarith
      have hLp2 : (P.L * (P.p : ℝ)) ^ 2 ≤ (P.μ * (P.n : ℝ) * (P.K : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hLp 2
      have h1 : P.ν ^ 2 * (P.p : ℝ) * (4 * P.L ^ 2 * (P.p : ℝ)) =
          4 * P.ν ^ 2 * (P.L * (P.p : ℝ)) ^ 2 := by ring
      have h2 : P.ν ^ 2 * (96 * P.μ * (P.n : ℝ) * (P.K : ℝ)) ^ 2 =
          9216 * P.ν ^ 2 * (P.μ * (P.n : ℝ) * (P.K : ℝ)) ^ 2 := by ring
      rw [h1, h2]
      have hmulA : 4 * P.ν ^ 2 * (P.L * (P.p : ℝ)) ^ 2 ≤
          4 * P.ν ^ 2 * (P.μ * (P.n : ℝ) * (P.K : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hLp2 (by positivity)
      have hnn : 0 ≤ P.ν ^ 2 * (P.μ * (P.n : ℝ) * (P.K : ℝ)) ^ 2 := by positivity
      linarith
    linarith
  have hRhs_nn : 0 ≤ (1 / (4 * Real.sqrt 2)) * η * P.ν * Real.sqrt (P.blockLen η : ℝ) := by positivity
  exact le_of_sq_le_sq_nonneg hRhs_nn hsq

private lemma block_excursion_regime_c (P : Params) {η : ℝ} (hη0 : 0 < η)
    (hB : 4 / (9 * P.α) < η) :
    P.Rx ≤ (1 / (4 * Real.sqrt 2)) * η * P.ν * Real.sqrt (P.blockLen η : ℝ) := by
  have hL := P.hL_pos
  have hμ := P.hμ
  have hν := P.hν
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_pos
  have hn_pos : (0 : ℝ) < (P.n : ℝ) := Nat.cast_pos.mpr P.hn_pos
  have hK_pos : (0 : ℝ) < (P.K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one P.hK)
  have hm_pos : (0 : ℝ) < (P.blockLen η : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (P.blockLen_ge_one η))
  have hα_def : P.α = P.L / 4 := rfl
  have hη_gt : 16 / (9 * P.L) < η := by
    have heq : 4 / (9 * P.α) = 16 / (9 * P.L) := by
      rw [hα_def]; field_simp [ne_of_gt hL]; ring
    linarith
  have hm_ge1 : (1 : ℝ) ≤ (P.blockLen η : ℝ) := by exact_mod_cast P.blockLen_ge_one η
  have hsq : P.Rx ^ 2 ≤ ((1 / (4 * Real.sqrt 2)) * η * P.ν * Real.sqrt (P.blockLen η : ℝ)) ^ 2 := by
    have hRhs : ((1 / (4 * Real.sqrt 2)) * η * P.ν * Real.sqrt (P.blockLen η : ℝ)) ^ 2 =
        η ^ 2 * P.ν ^ 2 * (P.blockLen η : ℝ) / 32 := by
      rw [mul_pow, mul_pow, mul_pow, one_div, inv_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (le_of_lt hm_pos)]
      ring
    rw [hRhs]
    have hη_sq : (16 / (9 * P.L)) ^ 2 ≤ η ^ 2 :=
      pow_le_pow_left₀ (by positivity) (le_of_lt hη_gt) 2
    have hstep1 : P.ν ^ 2 / (16 * P.L ^ 2) ≤ η ^ 2 * P.ν ^ 2 * (P.blockLen η : ℝ) / 32 := by
      have h1 : (16 / (9 * P.L)) ^ 2 * P.ν ^ 2 * 1 ≤ η ^ 2 * P.ν ^ 2 * (P.blockLen η : ℝ) := by
        have ha : (16 / (9 * P.L)) ^ 2 * P.ν ^ 2 ≤ η ^ 2 * P.ν ^ 2 :=
          mul_le_mul_of_nonneg_right hη_sq (sq_nonneg P.ν)
        exact mul_le_mul ha hm_ge1 (by norm_num) (by positivity)
      have h2 : P.ν ^ 2 / (16 * P.L ^ 2) ≤ ((16 / (9 * P.L)) ^ 2 * P.ν ^ 2 * 1) / 32 := by
        have heq : ((16 / (9 * P.L)) ^ 2 * P.ν ^ 2 * 1) / 32 = 8 * P.ν ^ 2 / (81 * P.L ^ 2) := by
          field_simp [ne_of_gt hL]; ring
        rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
        have hnn : 0 ≤ P.ν ^ 2 * P.L ^ 2 := by positivity
        have h81 : P.ν ^ 2 * (81 * P.L ^ 2) = 81 * (P.ν ^ 2 * P.L ^ 2) := by ring
        have h128 : 8 * P.ν ^ 2 * (16 * P.L ^ 2) = 128 * (P.ν ^ 2 * P.L ^ 2) := by ring
        linarith
      linarith
    have hstep2 : P.Rx ^ 2 ≤ P.ν ^ 2 / (16 * P.L ^ 2) := by
      unfold Rx
      rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hp_pos)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hp_le_n : (P.p : ℝ) ≤ (P.n : ℝ) := by exact_mod_cast P.hp_le_n
      have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by
        have := P.hp_ge_8; exact_mod_cast (by omega : 1 ≤ P.p)
      have hL_le_μK : P.L ≤ P.μ * (P.K : ℝ) := by linarith [(div_le_iff₀ hμ).mp P.hKκ]
      have hLp : P.L * (P.p : ℝ) ≤ P.μ * (P.n : ℝ) * (P.K : ℝ) := by
        have h1 : P.L * (P.p : ℝ) ≤ (P.μ * (P.K : ℝ)) * (P.n : ℝ) :=
          mul_le_mul hL_le_μK hp_le_n (le_of_lt hp_pos) (by positivity)
        linarith
      have hLp2 : (P.L * (P.p : ℝ)) ^ 2 ≤ (P.μ * (P.n : ℝ) * (P.K : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hLp 2
      have hp_le_p2 : (P.p : ℝ) ≤ (P.p : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hp_ge1 (le_of_lt hp_pos)
        linarith [sq (P.p : ℝ)]
      have h1 : P.ν ^ 2 * (P.p : ℝ) * (16 * P.L ^ 2) ≤ 16 * P.ν ^ 2 * (P.L * (P.p : ℝ)) ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hp_le_p2 (by positivity : 0 ≤ 16 * P.ν ^ 2 * P.L ^ 2)
        have heqL : 16 * P.ν ^ 2 * P.L ^ 2 * (P.p : ℝ) = P.ν ^ 2 * (P.p : ℝ) * (16 * P.L ^ 2) := by ring
        have heqR : 16 * P.ν ^ 2 * P.L ^ 2 * (P.p : ℝ) ^ 2 = 16 * P.ν ^ 2 * (P.L * (P.p : ℝ)) ^ 2 := by ring
        linarith
      have h2 : P.ν ^ 2 * (96 * P.μ * (P.n : ℝ) * (P.K : ℝ)) ^ 2 =
          9216 * P.ν ^ 2 * (P.μ * (P.n : ℝ) * (P.K : ℝ)) ^ 2 := by ring
      rw [h2]
      have hmulA : 16 * P.ν ^ 2 * (P.L * (P.p : ℝ)) ^ 2 ≤
          16 * P.ν ^ 2 * (P.μ * (P.n : ℝ) * (P.K : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hLp2 (by positivity)
      have hnn : 0 ≤ P.ν ^ 2 * (P.μ * (P.n : ℝ) * (P.K : ℝ)) ^ 2 := by positivity
      linarith
    linarith
  have hRhs_nn : 0 ≤ (1 / (4 * Real.sqrt 2)) * η * P.ν * Real.sqrt (P.blockLen η : ℝ) := by positivity
  exact le_of_sq_le_sq_nonneg hRhs_nn hsq

lemma block_excursion_scale_ge_Rx (P : Params) {η : ℝ} (hη_lo : P.ηMin ≤ η) :
    P.Rx ≤ (1 / (4 * Real.sqrt 2)) * η * P.ν * Real.sqrt (P.blockLen η : ℝ) := by
  have hη0 : 0 < η := lt_of_lt_of_le P.ηMin_pos hη_lo
  by_cases hA : η ≤ 4 / (9 * P.α * ((P.p / 8 : ℕ) : ℝ))
  · exact P.block_excursion_regime_a hη_lo hA
  · push_neg at hA
    by_cases hB : η ≤ 4 / (9 * P.α)
    · exact P.block_excursion_regime_b hη0 hA hB
    · push_neg at hB
      exact P.block_excursion_regime_c hη0 hB

-- Lemma 5(4): Unavoidable x-excursion and psi-lower bound on every pair (s, s + m).

lemma excursion_max_norm_ge_Rx (P : Params) {η : ℝ} (hη_lo : P.ηMin ≤ η) (hη_hi : η < 2 / P.L)
    (idx : ℕ → Fin P.n) (s : ℕ) :
    P.Rx ≤ max ‖P.trajX η idx s‖ ‖P.trajX η idx (s + P.blockLen η)‖ := by
  have hη0 : 0 < η := lt_of_lt_of_le P.ηMin_pos hη_lo
  set m := P.blockLen η
  have hm1 : 1 ≤ m := P.blockLen_ge_one η
  have hm8 : 8 * m ≤ P.p := P.eight_mul_blockLen_le_p η
  have hunroll := P.trajX_unroll η idx s m
  set Svec := ∑ l : Fin m, P.rWeight η idx s m l • P.bVec (idx (s + l.val))
  have hSvec_sq : ((m : ℝ) / 8) * P.ν ^ 2 ≤ ‖Svec‖ ^ 2 :=
    weighted_block_sum_sq_ge P.hp_pos P.hp_le_n hm1 hm8 P.ν
      (fun l => idx (s + l.val)) (P.rWeight η idx s m) (P.rWeight_ge_half hη0 hη_hi idx s)
  have hSvec : (Real.sqrt (m : ℝ) / (2 * Real.sqrt 2)) * P.ν ≤ ‖Svec‖ := by
    have hLhs_sq : ((Real.sqrt (m : ℝ) / (2 * Real.sqrt 2)) * P.ν) ^ 2 = ((m : ℝ) / 8) * P.ν ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hLhs_nn : 0 ≤ (Real.sqrt (m : ℝ) / (2 * Real.sqrt 2)) * P.ν := by
      have := P.hν; positivity
    nlinarith [norm_nonneg Svec, hLhs_nn, hSvec_sq, hLhs_sq]
  have hrP := P.rProd_lt_one hη0 hη_hi idx s hm1
  have htri : η * ‖Svec‖ ≤ ‖P.trajX η idx (s + m)‖ + ‖P.trajX η idx s‖ := by
    have hdiff : P.rProd η idx s m • P.trajX η idx s - P.trajX η idx (s + m) = η • Svec := by
      rw [hunroll]; abel
    have h1 : η * ‖Svec‖ = ‖η • Svec‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
    rw [h1, ← hdiff]
    have h2 : ‖P.rProd η idx s m • P.trajX η idx s - P.trajX η idx (s + m)‖ ≤
        ‖P.rProd η idx s m • P.trajX η idx s‖ + ‖P.trajX η idx (s + m)‖ := norm_sub_le _ _
    have h3 : ‖P.rProd η idx s m • P.trajX η idx s‖ ≤ ‖P.trajX η idx s‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrP.1]
      nlinarith [norm_nonneg (P.trajX η idx s), hrP.2]
    linarith
  have hmax : (1 / (4 * Real.sqrt 2)) * η * P.ν * Real.sqrt (m : ℝ) ≤
      max ‖P.trajX η idx s‖ ‖P.trajX η idx (s + m)‖ := by
    have hsum_le : ‖P.trajX η idx (s + m)‖ + ‖P.trajX η idx s‖ ≤
        2 * max ‖P.trajX η idx s‖ ‖P.trajX η idx (s + m)‖ := by
      linarith [le_max_left ‖P.trajX η idx s‖ ‖P.trajX η idx (s + m)‖,
                le_max_right ‖P.trajX η idx s‖ ‖P.trajX η idx (s + m)‖]
    have hmul := mul_le_mul_of_nonneg_left hSvec (le_of_lt hη0)
    have heq : η * ((Real.sqrt (m : ℝ) / (2 * Real.sqrt 2)) * P.ν) =
        2 * ((1 / (4 * Real.sqrt 2)) * η * P.ν * Real.sqrt (m : ℝ)) := by ring
    linarith
  exact le_trans (P.block_excursion_scale_ge_Rx hη_lo) hmax

lemma excursion_max_psi_ge (P : Params) {η : ℝ} (hη_lo : P.ηMin ≤ η) (hη_hi : η < 2 / P.L)
    (idx : ℕ → Fin P.n) (s : ℕ) :
    (1 / 2 : ℝ) * P.c0 * P.Rx ^ 2 ≤
      max (psi P.c0 P.Rx (P.trajX η idx s)) (psi P.c0 P.Rx (P.trajX η idx (s + P.blockLen η))) := by
  have h := P.excursion_max_norm_ge_Rx hη_lo hη_hi idx s
  rcases le_max_iff.mp h with h1 | h2
  · exact le_trans (psi_ge_half_of_norm_ge (le_of_lt P.c0_pos) P.Rx_pos h1) (le_max_left _ _)
  · exact le_trans (psi_ge_half_of_norm_ge (le_of_lt P.c0_pos) P.Rx_pos h2) (le_max_right _ _)

end Params

namespace Params

-- Lemma 6: Monotone signed drift u_t = -y_t and geometric tail accumulation.

noncomputable def trajU (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) (t : ℕ) : ℝ :=
  -(P.trajY η idx t)

lemma trajU_zero (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) :
    P.trajU η idx 0 = 0 := by
  simp [trajU, P.trajY_zero]

lemma trajU_succ (P : Params) (η : ℝ) (idx : ℕ → Fin P.n) (t : ℕ) :
    P.trajU η idx (t + 1) =
      (1 - η * P.μTilde) * P.trajU η idx t +
      η * chi' P.Ry (P.trajU η idx t) * psi P.c0 P.Rx (P.trajX η idx t) := by
  unfold trajU
  rw [P.trajY_succ, chi'_even]
  ring

-- Lemma 6(1): u_t >= 0 for all t.

lemma trajU_nonneg (P : Params) {η : ℝ} (hη0 : 0 < η) (hη : η < 2 / P.L)
    (idx : ℕ → Fin P.n) (t : ℕ) :
    0 ≤ P.trajU η idx t := by
  have hrho_pos : 0 < 1 - η * P.μTilde := by linarith [(P.rho_bounds hη0 hη).1]
  induction t with
  | zero => rw [P.trajU_zero]
  | succ k ih =>
      rw [P.trajU_succ]
      have hchi := chi'_pos P.Ry_pos (P.trajU η idx k)
      have hpsi := psi_nonneg (le_of_lt P.c0_pos) P.Rx_pos (P.trajX η idx k)
      positivity

-- Unrolling inequality (12) valid for every t0 <= N (including t0 = N with empty sum).

lemma trajU_unroll_ge (P : Params) {η : ℝ} (hη0 : 0 < η) (hη : η < 2 / P.L)
    (idx : ℕ → Fin P.n) {t0 N : ℕ} (ht0 : t0 ≤ N)
    (hle : ∀ t, t0 ≤ t → t < N → P.trajU η idx t ≤ P.Ry) :
    (1 - η * P.μTilde) ^ (N - t0) * P.trajU η idx t0 +
      (η / 3) * ∑ t ∈ Finset.Ico t0 N,
        (1 - η * P.μTilde) ^ (N - 1 - t) * psi P.c0 P.Rx (P.trajX η idx t) ≤
      P.trajU η idx N := by
  set ρ := 1 - η * P.μTilde
  have hrho_pos : 0 < ρ := by linarith [(P.rho_bounds hη0 hη).1]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht0
  clear ht0
  induction k with
  | zero =>
      simp
  | succ d ih =>
      have hle_d : ∀ t, t0 ≤ t → t < t0 + d → P.trajU η idx t ≤ P.Ry :=
        fun t ht1 ht2 => hle t ht1 (by omega)
      have hIH := ih hle_d
      have hstep : P.trajU η idx (t0 + d + 1) =
          ρ * P.trajU η idx (t0 + d) +
          η * chi' P.Ry (P.trajU η idx (t0 + d)) * psi P.c0 P.Rx (P.trajX η idx (t0 + d)) := by
        simpa [Nat.add_assoc] using P.trajU_succ η idx (t0 + d)
      have hu_nn : 0 ≤ P.trajU η idx (t0 + d) := P.trajU_nonneg hη0 hη idx (t0 + d)
      have hu_le : P.trajU η idx (t0 + d) ≤ P.Ry := hle (t0 + d) (by omega) (by omega)
      have hchi_ge : (1 / 3 : ℝ) ≤ chi' P.Ry (P.trajU η idx (t0 + d)) :=
        one_third_le_chi'_of_abs_le P.Ry_pos (by rw [abs_of_nonneg hu_nn]; exact hu_le)
      have hpsi_nn : 0 ≤ psi P.c0 P.Rx (P.trajX η idx (t0 + d)) :=
        psi_nonneg (le_of_lt P.c0_pos) P.Rx_pos _
      have hterm_ge : (η / 3) * psi P.c0 P.Rx (P.trajX η idx (t0 + d)) ≤
          η * chi' P.Ry (P.trajU η idx (t0 + d)) * psi P.c0 P.Rx (P.trajX η idx (t0 + d)) := by
        have h1 : η * (1 / 3 : ℝ) ≤ η * chi' P.Ry (P.trajU η idx (t0 + d)) :=
          mul_le_mul_of_nonneg_left hchi_ge (le_of_lt hη0)
        have h2 := mul_le_mul_of_nonneg_right h1 hpsi_nn
        linarith
      have hmul_IH := mul_le_mul_of_nonneg_left hIH (le_of_lt hrho_pos)
      have hsum_eq :
          ∑ t ∈ Finset.Ico t0 (t0 + (d + 1)),
            ρ ^ (t0 + (d + 1) - 1 - t) * psi P.c0 P.Rx (P.trajX η idx t) =
          ρ * ∑ t ∈ Finset.Ico t0 (t0 + d),
            ρ ^ (t0 + d - 1 - t) * psi P.c0 P.Rx (P.trajX η idx t) +
          psi P.c0 P.Rx (P.trajX η idx (t0 + d)) := by
        rw [show t0 + (d + 1) = (t0 + d) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega : t0 ≤ t0 + d), Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl (fun t ht => ?_)
          have ht_lt : t < t0 + d := (Finset.mem_Ico.mp ht).2
          have hexp : t0 + d + 1 - 1 - t = (t0 + d - 1 - t) + 1 := by omega
          rw [hexp, pow_succ]
          ring
        · have hexp : t0 + d + 1 - 1 - (t0 + d) = 0 := by omega
          rw [hexp, pow_zero, one_mul]
      have hpow_eq : ρ ^ (t0 + (d + 1) - t0) = ρ * ρ ^ (t0 + d - t0) := by
        have h1 : t0 + (d + 1) - t0 = (t0 + d - t0) + 1 := by omega
        rw [h1, pow_succ]
        ring
      rw [hsum_eq, hpow_eq]
      have hrew : P.trajU η idx (t0 + (d + 1)) = P.trajU η idx (t0 + d + 1) := by
        rw [Nat.add_assoc]
      rw [hrew, hstep]
      linarith

-- Geometric weight sum helper: sum_{t in Ico a (a + L)} rho^(a + L - 1 - t) = (1 - rho^L) / (1 - rho).

private lemma sum_Ico_rev_pow (ρ : ℝ) (a L : ℕ) :
    ∑ t ∈ Finset.Ico a (a + L), ρ ^ (a + L - 1 - t) = ∑ j ∈ Finset.range L, ρ ^ j := by
  induction L with
  | zero => simp
  | succ k ih =>
      rw [show a + (k + 1) = (a + k) + 1 by omega, Finset.sum_Ico_succ_top (by omega : a ≤ a + k),
        Finset.sum_range_succ']
      congr 1
      · have h1 : ∑ t ∈ Finset.Ico a (a + k), ρ ^ (a + k + 1 - 1 - t) =
            ρ * ∑ t ∈ Finset.Ico a (a + k), ρ ^ (a + k - 1 - t) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t ht => ?_)
          have ht_lt : t < a + k := (Finset.mem_Ico.mp ht).2
          have hexp : a + k + 1 - 1 - t = (a + k - 1 - t) + 1 := by omega
          rw [hexp, pow_succ]
          ring
        rw [h1, ih, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [pow_succ]
        ring
      · have hexp : a + k + 1 - 1 - (a + k) = 0 := by omega
        rw [hexp, pow_zero]

private lemma sum_Ico_weights_eq {ρ : ℝ} (hρ : ρ ≠ 1) {t0 N : ℕ} (ht0 : t0 ≤ N) :
    ∑ t ∈ Finset.Ico t0 N, ρ ^ (N - 1 - t) = (1 - ρ ^ (N - t0)) / (1 - ρ) := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le ht0
  have h1 := sum_Ico_rev_pow ρ t0 L
  have h2 : t0 + L - t0 = L := by omega
  rw [h2, h1, geom_sum_eq hρ]
  have hne : 1 - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ)
  have hne' : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ
  field_simp [hne, hne']
  ring

-- Single 2m-block pairing bound inside [0, N).

private lemma block_2m_weighted_psi_ge (P : Params) {η : ℝ} (hη_lo : P.ηMin ≤ η)
    (hη_hi : η < 2 / P.L) (idx : ℕ → Fin P.n) {N a : ℕ} (ha : a + 2 * P.blockLen η ≤ N) :
    (1 / 8 : ℝ) * P.c0 * P.Rx ^ 2 *
      ∑ t ∈ Finset.Ico a (a + 2 * P.blockLen η), (1 - η * P.μTilde) ^ (N - 1 - t) ≤
    ∑ t ∈ Finset.Ico a (a + 2 * P.blockLen η),
      (1 - η * P.μTilde) ^ (N - 1 - t) * psi P.c0 P.Rx (P.trajX η idx t) := by
  have hη0 : 0 < η := lt_of_lt_of_le P.ηMin_pos hη_lo
  set m := P.blockLen η
  set ρ := 1 - η * P.μTilde
  have hrho := P.rho_bounds hη0 hη_hi
  have hrho_pos : 0 < ρ := by linarith [hrho.1]
  have hrho_m : (1 / 2 : ℝ) ≤ ρ ^ m := P.rho_pow_blockLen_ge_half hη0 hη_hi
  -- Split Ico a (a + 2*m) into two halves of length m and reindex by j in range m.
  have hsplit_fn : ∀ f : ℕ → ℝ,
      ∑ t ∈ Finset.Ico a (a + 2 * m), f t =
      ∑ j ∈ Finset.range m, (f (a + j) + f (a + m + j)) := by
    intro f
    have hconsec : ∑ t ∈ Finset.Ico a (a + 2 * m), f t =
        ∑ t ∈ Finset.Ico a (a + m), f t + ∑ t ∈ Finset.Ico (a + m) (a + 2 * m), f t :=
      (Finset.sum_Ico_consecutive f (by omega : a ≤ a + m) (by omega : a + m ≤ a + 2 * m)).symm
    have hshift1 : ∑ t ∈ Finset.Ico a (a + m), f t = ∑ j ∈ Finset.range m, f (a + j) := by
      rw [← Nat.Ico_zero_eq_range]
      have h := (Finset.sum_Ico_add (f := f) (a := 0) (b := m) (c := a)).symm
      simpa [add_comm] using h
    have hshift2 : ∑ t ∈ Finset.Ico (a + m) (a + 2 * m), f t =
        ∑ j ∈ Finset.range m, f (a + m + j) := by
      rw [← Nat.Ico_zero_eq_range, show a + 2 * m = (a + m) + m by omega]
      have h := (Finset.sum_Ico_add (f := f) (a := 0) (b := m) (c := a + m)).symm
      simpa [add_comm] using h
    rw [hconsec, hshift1, hshift2, ← Finset.sum_add_distrib]
  rw [hsplit_fn, hsplit_fn, Finset.mul_sum]
  refine Finset.sum_le_sum (fun j hj => ?_)
  have hj_lt : j < m := Finset.mem_range.mp hj
  set t1 := a + j
  set t2 := a + m + j
  have ht2_eq : t2 = t1 + m := by omega
  have hW1 : ρ ^ (N - 1 - t1) = ρ ^ m * ρ ^ (N - 1 - t2) := by
    have hexp : N - 1 - t1 = m + (N - 1 - t2) := by omega
    rw [hexp, pow_add]
  have hW2_pos : 0 < ρ ^ (N - 1 - t2) := pow_pos hrho_pos _
  have hW1_le_W2 : ρ ^ (N - 1 - t1) ≤ ρ ^ (N - 1 - t2) := by
    rw [hW1]
    have hpow_le : ρ ^ m ≤ 1 := pow_le_one₀ (le_of_lt hrho_pos) (le_of_lt hrho.2)
    nlinarith
  have hW1_ge_qtr : (1 / 4 : ℝ) * (ρ ^ (N - 1 - t1) + ρ ^ (N - 1 - t2)) ≤ ρ ^ (N - 1 - t1) := by
    have h1 : (1 / 2 : ℝ) * ρ ^ (N - 1 - t2) ≤ ρ ^ (N - 1 - t1) := by
      rw [hW1]; nlinarith
    linarith
  have hW2_ge_qtr : (1 / 4 : ℝ) * (ρ ^ (N - 1 - t1) + ρ ^ (N - 1 - t2)) ≤ ρ ^ (N - 1 - t2) := by
    linarith
  have hpsi1_nn : 0 ≤ psi P.c0 P.Rx (P.trajX η idx t1) := psi_nonneg (le_of_lt P.c0_pos) P.Rx_pos _
  have hpsi2_nn : 0 ≤ psi P.c0 P.Rx (P.trajX η idx t2) := psi_nonneg (le_of_lt P.c0_pos) P.Rx_pos _
  have hW1_nn : 0 ≤ ρ ^ (N - 1 - t1) := le_of_lt (pow_pos hrho_pos _)
  have hW2_nn : 0 ≤ ρ ^ (N - 1 - t2) := le_of_lt hW2_pos
  have hex := P.excursion_max_psi_ge hη_lo hη_hi idx t1
  rw [← ht2_eq] at hex
  have hcR_nn : 0 ≤ (1 / 2 : ℝ) * P.c0 * P.Rx ^ 2 := by
    have := P.c0_pos; have := P.Rx_pos; positivity
  rcases le_max_iff.mp hex with h1 | h2
  · have hm1 : (1 / 4 : ℝ) * (ρ ^ (N - 1 - t1) + ρ ^ (N - 1 - t2)) * ((1 / 2 : ℝ) * P.c0 * P.Rx ^ 2) ≤
        ρ ^ (N - 1 - t1) * psi P.c0 P.Rx (P.trajX η idx t1) :=
      mul_le_mul hW1_ge_qtr h1 hcR_nn hW1_nn
    have hm2 : 0 ≤ ρ ^ (N - 1 - t2) * psi P.c0 P.Rx (P.trajX η idx t2) := mul_nonneg hW2_nn hpsi2_nn
    linarith
  · have hm2 : (1 / 4 : ℝ) * (ρ ^ (N - 1 - t1) + ρ ^ (N - 1 - t2)) * ((1 / 2 : ℝ) * P.c0 * P.Rx ^ 2) ≤
        ρ ^ (N - 1 - t2) * psi P.c0 P.Rx (P.trajX η idx t2) :=
      mul_le_mul hW2_ge_qtr h2 hcR_nn hW2_nn
    have hm1 : 0 ≤ ρ ^ (N - 1 - t1) * psi P.c0 P.Rx (P.trajX η idx t1) := mul_nonneg hW1_nn hpsi1_nn
    linarith

-- Induction over q contiguous blocks of length 2*m.

private lemma multi_block_2m_weighted_psi_ge (P : Params) {η : ℝ} (hη_lo : P.ηMin ≤ η)
    (hη_hi : η < 2 / P.L) (idx : ℕ → Fin P.n) {N start q : ℕ}
    (hq : start + 2 * P.blockLen η * q ≤ N) :
    (1 / 8 : ℝ) * P.c0 * P.Rx ^ 2 *
      ∑ t ∈ Finset.Ico start (start + 2 * P.blockLen η * q), (1 - η * P.μTilde) ^ (N - 1 - t) ≤
    ∑ t ∈ Finset.Ico start (start + 2 * P.blockLen η * q),
      (1 - η * P.μTilde) ^ (N - 1 - t) * psi P.c0 P.Rx (P.trajX η idx t) := by
  induction q with
  | zero =>
      simp
  | succ k ih =>
      have h1 : start + 2 * P.blockLen η * (k + 1) =
          (start + 2 * P.blockLen η * k) + 2 * P.blockLen η := by ring
      have hk : start + 2 * P.blockLen η * k ≤ N := by omega
      have hIH := ih hk
      have hstep := P.block_2m_weighted_psi_ge hη_lo hη_hi idx (N := N)
        (a := start + 2 * P.blockLen η * k) (by omega)
      rw [h1]
      have hL := (Finset.sum_Ico_consecutive
        (fun t => (1 - η * P.μTilde) ^ (N - 1 - t))
        (by omega : start ≤ start + 2 * P.blockLen η * k) (by omega : start + 2 * P.blockLen η * k ≤ start + 2 * P.blockLen η * k + 2 * P.blockLen η)).symm
      have hR := (Finset.sum_Ico_consecutive
        (fun t => (1 - η * P.μTilde) ^ (N - 1 - t) * psi P.c0 P.Rx (P.trajX η idx t))
        (by omega : start ≤ start + 2 * P.blockLen η * k) (by omega : start + 2 * P.blockLen η * k ≤ start + 2 * P.blockLen η * k + 2 * P.blockLen η)).symm
      rw [hL, hR]
      linarith

-- Lemma 6(2): Tail accumulation over [t0, N) whenever N - t0 >= 2 * m.

lemma tail_sum_lower (P : Params) {η : ℝ} (hη_lo : P.ηMin ≤ η) (hη_hi : η < 2 / P.L)
    (idx : ℕ → Fin P.n) {t0 N : ℕ} (htail : 2 * P.blockLen η ≤ N - t0) :
    (P.c0 * P.Rx ^ 2 / (48 * P.μTilde)) * (1 - (1 - η * P.μTilde) ^ (N - t0)) ≤
      (η / 3) * ∑ t ∈ Finset.Ico t0 N,
        (1 - η * P.μTilde) ^ (N - 1 - t) * psi P.c0 P.Rx (P.trajX η idx t) := by
  have hη0 : 0 < η := lt_of_lt_of_le P.ηMin_pos hη_lo
  set m := P.blockLen η
  set ρ := 1 - η * P.μTilde
  have hm1 : 1 ≤ m := P.blockLen_ge_one η
  have hrho := P.rho_bounds hη0 hη_hi
  have hrho_pos : 0 < ρ := by linarith [hrho.1]
  set Ltail := N - t0
  set q' := Ltail / (2 * m)
  set B := 2 * m * q'
  have hq'_ge1 : 1 ≤ q' := Nat.div_pos htail (by omega)
  have hB_le_L : B ≤ Ltail := Nat.mul_div_le Ltail (2 * m)
  have hB_ge_2m : 2 * m ≤ B := by
    have h := Nat.mul_le_mul_left (2 * m) hq'_ge1
    simpa [B] using h
  have hrem_lt_2m : Ltail - B < 2 * m := by
    have hdm : B + Ltail % (2 * m) = Ltail := Nat.div_add_mod Ltail (2 * m)
    have hmod := Nat.mod_lt Ltail (by omega : 0 < 2 * m)
    omega
  have ht0_le_NB : t0 ≤ N - B := by omega
  have hNB_le_N : N - B ≤ N := Nat.sub_le N B
  -- Weight monotonicity using W_{N - B} (avoiding underflow when Ltail = B).
  have hW_mono : ∀ t1 t2 : ℕ, t1 ≤ t2 → t2 < N → ρ ^ (N - 1 - t1) ≤ ρ ^ (N - 1 - t2) := by
    intro t1 t2 h12 h2N
    exact pow_le_pow_of_le_one (le_of_lt hrho_pos) (le_of_lt hrho.2) (by omega)
  have hleft_le : ∑ t ∈ Finset.Ico t0 (N - B), ρ ^ (N - 1 - t) ≤
      ((Ltail - B : ℕ) : ℝ) * ρ ^ (N - 1 - (N - B)) := by
    calc ∑ t ∈ Finset.Ico t0 (N - B), ρ ^ (N - 1 - t)
        ≤ ∑ _t ∈ Finset.Ico t0 (N - B), ρ ^ (N - 1 - (N - B)) := by
            refine Finset.sum_le_sum (fun t ht => ?_)
            have ht_lt : t < N - B := (Finset.mem_Ico.mp ht).2
            exact hW_mono t (N - B) (le_of_lt ht_lt) (by omega)
      _ = ((Finset.Ico t0 (N - B)).card : ℝ) * ρ ^ (N - 1 - (N - B)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((Ltail - B : ℕ) : ℝ) * ρ ^ (N - 1 - (N - B)) := by
            rw [Nat.card_Ico]
            congr 2
            omega
  have hright_ge : (B : ℝ) * ρ ^ (N - 1 - (N - B)) ≤
      ∑ t ∈ Finset.Ico (N - B) N, ρ ^ (N - 1 - t) := by
    calc (B : ℝ) * ρ ^ (N - 1 - (N - B))
        = ((Finset.Ico (N - B) N).card : ℝ) * ρ ^ (N - 1 - (N - B)) := by
            rw [Nat.card_Ico]
            congr 2
            omega
      _ = ∑ _t ∈ Finset.Ico (N - B) N, ρ ^ (N - 1 - (N - B)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.Ico (N - B) N, ρ ^ (N - 1 - t) := by
            refine Finset.sum_le_sum (fun t ht => ?_)
            exact hW_mono (N - B) t (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2
  have hleft_le_right : ∑ t ∈ Finset.Ico t0 (N - B), ρ ^ (N - 1 - t) ≤
      ∑ t ∈ Finset.Ico (N - B) N, ρ ^ (N - 1 - t) := by
    have hcard : ((Ltail - B : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : Ltail - B ≤ B)
    have hWnn : 0 ≤ ρ ^ (N - 1 - (N - B)) := le_of_lt (pow_pos hrho_pos _)
    have hmid : ((Ltail - B : ℕ) : ℝ) * ρ ^ (N - 1 - (N - B)) ≤ (B : ℝ) * ρ ^ (N - 1 - (N - B)) :=
      mul_le_mul_of_nonneg_right hcard hWnn
    linarith
  have hsum_split : ∑ t ∈ Finset.Ico t0 N, ρ ^ (N - 1 - t) =
      ∑ t ∈ Finset.Ico t0 (N - B), ρ ^ (N - 1 - t) + ∑ t ∈ Finset.Ico (N - B) N, ρ ^ (N - 1 - t) :=
    (Finset.sum_Ico_consecutive _ ht0_le_NB hNB_le_N).symm
  have hright_half : (1 - ρ ^ Ltail) / (2 * η * P.μTilde) ≤
      ∑ t ∈ Finset.Ico (N - B) N, ρ ^ (N - 1 - t) := by
    have hgeom := sum_Ico_weights_eq (ne_of_lt hrho.2) (by omega : t0 ≤ N)
    have h1ρ : 1 - ρ = η * P.μTilde := by dsimp [ρ]; ring
    rw [h1ρ] at hgeom
    have hhalf : (1 / 2 : ℝ) * ((1 - ρ ^ Ltail) / (η * P.μTilde)) ≤
        ∑ t ∈ Finset.Ico (N - B) N, ρ ^ (N - 1 - t) := by
      linarith
    have heq : (1 / 2 : ℝ) * ((1 - ρ ^ Ltail) / (η * P.μTilde)) =
        (1 - ρ ^ Ltail) / (2 * η * P.μTilde) := by ring
    linarith
  -- Drop nonnegative terms before N - B and apply multi-block bound on [N - B, N).
  have hdrop : ∑ t ∈ Finset.Ico (N - B) N, ρ ^ (N - 1 - t) * psi P.c0 P.Rx (P.trajX η idx t) ≤
      ∑ t ∈ Finset.Ico t0 N, ρ ^ (N - 1 - t) * psi P.c0 P.Rx (P.trajX η idx t) := by
    rw [← Finset.sum_Ico_consecutive _ ht0_le_NB hNB_le_N]
    have hnn : 0 ≤ ∑ t ∈ Finset.Ico t0 (N - B),
        ρ ^ (N - 1 - t) * psi P.c0 P.Rx (P.trajX η idx t) :=
      Finset.sum_nonneg (fun t _ =>
        mul_nonneg (le_of_lt (pow_pos hrho_pos _)) (psi_nonneg (le_of_lt P.c0_pos) P.Rx_pos _))
    linarith
  have hNB_end : (N - B) + 2 * m * q' = N := by
    change (N - B) + B = N
    omega
  have hmulti := P.multi_block_2m_weighted_psi_ge hη_lo hη_hi idx (N := N) (start := N - B) (q := q')
    (le_of_eq hNB_end)
  rw [hNB_end] at hmulti
  have hcomb : (η / 3) * ((1 / 8 : ℝ) * P.c0 * P.Rx ^ 2 * ((1 - ρ ^ Ltail) / (2 * η * P.μTilde))) ≤
      (η / 3) * ∑ t ∈ Finset.Ico t0 N, ρ ^ (N - 1 - t) * psi P.c0 P.Rx (P.trajX η idx t) := by
    have h1 : (1 / 8 : ℝ) * P.c0 * P.Rx ^ 2 * ((1 - ρ ^ Ltail) / (2 * η * P.μTilde)) ≤
        (1 / 8 : ℝ) * P.c0 * P.Rx ^ 2 * ∑ t ∈ Finset.Ico (N - B) N, ρ ^ (N - 1 - t) :=
      mul_le_mul_of_nonneg_left hright_half (by have := P.c0_pos; have := P.Rx_pos; positivity)
    exact mul_le_mul_of_nonneg_left (le_trans h1 (le_trans hmulti hdrop)) (by positivity)
  have hcancel : (η / 3) * ((1 / 8 : ℝ) * P.c0 * P.Rx ^ 2 * ((1 - ρ ^ Ltail) / (2 * η * P.μTilde))) =
      (P.c0 * P.Rx ^ 2 / (48 * P.μTilde)) * (1 - ρ ^ Ltail) := by
    have hμt := P.μTilde_pos
    field_simp [ne_of_gt hη0, ne_of_gt hμt]
    ring
  linarith

-- Lemma 6(3): Final negative y-drift u_{nK} >= c_0 R_x^2 / (144 mu_tilde).

lemma trajU_final_lower (P : Params) {η : ℝ} (hη_lo : P.ηMin ≤ η) (hη_hi : η < 2 / P.L)
    (idx : ℕ → Fin P.n) :
    P.c0 * P.Rx ^ 2 / (144 * P.μTilde) ≤ P.trajU η idx (P.n * P.K) := by
  have hη0 : 0 < η := lt_of_lt_of_le P.ηMin_pos hη_lo
  set N := P.n * P.K
  set m := P.blockLen η
  set ρ := 1 - η * P.μTilde
  have hrho := P.rho_bounds hη0 hη_hi
  have hrho_pos : 0 < ρ := by linarith [hrho.1]
  have hbase_pos : 0 < P.c0 * P.Rx ^ 2 / P.μTilde := by
    have := P.c0_pos; have := P.Rx_pos; have := P.μTilde_pos; positivity
  have h48_eq : P.c0 * P.Rx ^ 2 / (48 * P.μTilde) = (1 / 48 : ℝ) * (P.c0 * P.Rx ^ 2 / P.μTilde) := by
    ring
  have h144_eq : P.c0 * P.Rx ^ 2 / (144 * P.μTilde) = (1 / 144 : ℝ) * (P.c0 * P.Rx ^ 2 / P.μTilde) := by
    ring
  have h48_nn : 0 ≤ P.c0 * P.Rx ^ 2 / (48 * P.μTilde) := by linarith
  by_cases hAll : ∀ t ≤ N, P.trajU η idx t ≤ P.Ry
  · -- Subcase A: u_t <= R_y for all t in {0, ..., N}.
    have hunroll := P.trajU_unroll_ge hη0 hη_hi idx (t0 := 0) (N := N) (Nat.zero_le N)
      (fun t _ ht => hAll t (le_of_lt ht))
    rw [P.trajU_zero, mul_zero, zero_add] at hunroll
    have h2m_le_N : 2 * m ≤ N - 0 := by
      have hm8 := P.eight_mul_blockLen_le_p η
      have hpn := P.hp_le_n
      have hK1 := P.hK
      have hN_ge_n : P.n ≤ N := Nat.le_mul_of_pos_right P.n (by omega)
      omega
    have htail := P.tail_sum_lower hη_lo hη_hi idx (t0 := 0) (N := N) h2m_le_N
    rw [Nat.sub_zero] at htail
    -- (1 - eta * mu_tilde)^N <= exp(-1/2) < 2/3.
    have hρN_le : ρ ^ N ≤ 2 / 3 := by
      have h1 : ρ ≤ Real.exp (-(η * P.μTilde)) := by
        have h := Real.add_one_le_exp (-(η * P.μTilde))
        linarith
      have h2 : ρ ^ N ≤ (Real.exp (-(η * P.μTilde))) ^ N :=
        pow_le_pow_left₀ (le_of_lt hrho_pos) h1 N
      rw [← Real.exp_nat_mul] at h2
      have harg : (1 / 2 : ℝ) ≤ (N : ℝ) * (η * P.μTilde) := by
        have hμ := P.hμ
        have hn_pos : (0 : ℝ) < (P.n : ℝ) := Nat.cast_pos.mpr P.hn_pos
        have hK_pos : (0 : ℝ) < (P.K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one P.hK)
        have hmul := mul_le_mul_of_nonneg_right hη_lo (by positivity : 0 ≤ 2 * P.μ * ((P.n : ℝ) * (P.K : ℝ)))
        have hLhs : P.ηMin * (2 * P.μ * ((P.n : ℝ) * (P.K : ℝ))) = 1 / 2 := by
          unfold ηMin
          field_simp [ne_of_gt hμ, ne_of_gt hn_pos, ne_of_gt hK_pos]
          ring
        have hRhs : η * (2 * P.μ * ((P.n : ℝ) * (P.K : ℝ))) = (N : ℝ) * (η * P.μTilde) := by
          have hNcast : (N : ℝ) = (P.n : ℝ) * (P.K : ℝ) := by dsimp [N]; push_cast; ring
          unfold μTilde
          rw [hNcast]
          ring
        linarith
      have h3 : Real.exp ((N : ℝ) * (-(η * P.μTilde))) ≤ Real.exp (-(1 / 2 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith [exp_neg_half_lt_two_thirds]
    have hfac : (1 / 3 : ℝ) ≤ 1 - ρ ^ N := by linarith
    have hmul := mul_le_mul_of_nonneg_left hfac h48_nn
    have hval : (P.c0 * P.Rx ^ 2 / (48 * P.μTilde)) * (1 / 3 : ℝ) = P.c0 * P.Rx ^ 2 / (144 * P.μTilde) := by
      ring
    linarith
  · -- Subcase B: exists t <= N with u_t > R_y; take the largest such index tStar.
    push_neg at hAll
    let S : Finset ℕ := (Finset.range (N + 1)).filter (fun t => P.Ry < P.trajU η idx t)
    have hS : S.Nonempty := by
      rcases hAll with ⟨t, htN, hgt⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt⟩⟩
    set tStar := S.max' hS
    have htStar_mem : tStar ∈ S := Finset.max'_mem S hS
    have htStar_le_N : tStar ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp htStar_mem).1)
    have htStar_gt : P.Ry < P.trajU η idx tStar := (Finset.mem_filter.mp htStar_mem).2
    have hRy_eq : P.Ry = 4 * (P.c0 * P.Rx ^ 2 / P.μTilde) := by unfold Ry; ring
    by_cases hEqN : tStar = N
    · rw [← hEqN]
      have h1 : P.c0 * P.Rx ^ 2 / (144 * P.μTilde) ≤ P.Ry := by
        rw [hRy_eq, h144_eq]; linarith
      linarith
    · have htStar_lt_N : tStar < N := lt_of_le_of_ne htStar_le_N hEqN
      set t0 := tStar + 1
      have ht0_le_N : t0 ≤ N := by omega
      have hmax : ∀ t, t0 ≤ t → t < N → P.trajU η idx t ≤ P.Ry := by
        intro t ht1 ht2
        by_contra hgt
        push_neg at hgt
        have hmem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt⟩
        have hle := Finset.le_max' S t hmem
        omega
      have hu_t0_gt : ρ * P.Ry < P.trajU η idx t0 := by
        have hstep := P.trajU_succ η idx tStar
        have hpsi_nn : 0 ≤ psi P.c0 P.Rx (P.trajX η idx tStar) :=
          psi_nonneg (le_of_lt P.c0_pos) P.Rx_pos _
        have hchi_pos := chi'_pos P.Ry_pos (P.trajU η idx tStar)
        have hterm_nn : 0 ≤ η * chi' P.Ry (P.trajU η idx tStar) * psi P.c0 P.Rx (P.trajX η idx tStar) := by
          positivity
        have hmul : ρ * P.Ry < ρ * P.trajU η idx tStar :=
          mul_lt_mul_of_pos_left htStar_gt hrho_pos
        change ρ * P.Ry < P.trajU η idx (tStar + 1)
        linarith
      have hunroll := P.trajU_unroll_ge hη0 hη_hi idx ht0_le_N hmax
      have hfirst : ρ ^ (N - tStar) * P.Ry ≤ ρ ^ (N - t0) * P.trajU η idx t0 := by
        have hexp : N - tStar = (N - t0) + 1 := by omega
        rw [hexp, pow_succ]
        have hmul := mul_le_mul_of_nonneg_left (le_of_lt hu_t0_gt) (le_of_lt (pow_pos hrho_pos (N - t0)))
        linarith
      have hsum_nn : 0 ≤ (η / 3) * ∑ t ∈ Finset.Ico t0 N,
          ρ ^ (N - 1 - t) * psi P.c0 P.Rx (P.trajX η idx t) := by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun t _ => ?_))
        exact mul_nonneg (le_of_lt (pow_pos hrho_pos _)) (psi_nonneg (le_of_lt P.c0_pos) P.Rx_pos _)
      by_cases hBig : (1 / 4 : ℝ) ≤ ρ ^ (N - tStar)
      · have h1 : (1 / 4 : ℝ) * P.Ry ≤ ρ ^ (N - tStar) * P.Ry :=
          mul_le_mul_of_nonneg_right hBig (le_of_lt P.Ry_pos)
        have h2 : P.c0 * P.Rx ^ 2 / (144 * P.μTilde) ≤ (1 / 4 : ℝ) * P.Ry := by
          rw [hRy_eq, h144_eq]; linarith
        linarith
      · push_neg at hBig
        have hρ2m : (1 / 4 : ℝ) ≤ ρ ^ (2 * m) := by
          have h1 := P.rho_pow_blockLen_ge_half hη0 hη_hi
          have h2 : ((1 / 2 : ℝ)) ^ 2 ≤ (ρ ^ m) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
          rw [← pow_mul, mul_comm m 2] at h2
          linarith
        have htail_ge : 2 * m ≤ N - t0 := by
          by_contra hlt
          push_neg at hlt
          have hle : N - tStar ≤ 2 * m := by omega
          have hpow : ρ ^ (2 * m) ≤ ρ ^ (N - tStar) :=
            pow_le_pow_of_le_one (le_of_lt hrho_pos) (le_of_lt hrho.2) hle
          linarith
        have hρL_lt : ρ ^ (N - t0) < 1 / 3 := by
          have hexp : N - tStar = (N - t0) + 1 := by omega
          rw [hexp, pow_succ] at hBig
          have h1 : (3 / 4 : ℝ) * ρ ^ (N - t0) < ρ ^ (N - t0) * ρ := by
            have hpos := pow_pos hrho_pos (N - t0)
            nlinarith [hrho.1]
          linarith
        have htail := P.tail_sum_lower hη_lo hη_hi idx htail_ge
        have hfac : (2 / 3 : ℝ) ≤ 1 - ρ ^ (N - t0) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hfac h48_nn
        have hval : P.c0 * P.Rx ^ 2 / (144 * P.μTilde) ≤
            (P.c0 * P.Rx ^ 2 / (48 * P.μTilde)) * (2 / 3 : ℝ) := by
          rw [h48_eq, h144_eq]; linarith
        have hfirst_nn : 0 ≤ ρ ^ (N - t0) * P.trajU η idx t0 :=
          mul_nonneg (le_of_lt (pow_pos hrho_pos _)) (P.trajU_nonneg hη0 hη_hi idx t0)
        linarith

-- Case III lower bound on F(w_{nK}) - F*.

lemma caseIII_lower (P : Params) {η : ℝ} (hη_lo : P.ηMin ≤ η) (hη_hi : η < 2 / P.L)
    (idx : ℕ → Fin P.n) :
    cAbs * ((P.p : ℝ) * P.L * P.ν ^ 2 / (P.μ ^ 2 * (P.n : ℝ) ^ 2 * (P.K : ℝ) ^ 2)) ≤
      avgObj P.compFn (P.trajW η idx (P.n * P.K)) := by
  have hu := P.trajU_final_lower hη_lo hη_hi idx
  have hμ := P.hμ
  have hL := P.hL_pos
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_pos
  have hn_pos : (0 : ℝ) < (P.n : ℝ) := Nat.cast_pos.mpr P.hn_pos
  have hK_pos : (0 : ℝ) < (P.K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one P.hK)
  have hbase_nn : 0 ≤ P.c0 * P.Rx ^ 2 / (144 * P.μTilde) := by
    have := P.c0_pos; have := P.Rx_pos; have := P.μTilde_pos; positivity
  have hu_sq : (P.c0 * P.Rx ^ 2 / (144 * P.μTilde)) ^ 2 ≤ (P.trajU η idx (P.n * P.K)) ^ 2 :=
    pow_le_pow_left₀ hbase_nn hu 2
  have hobj := P.avgObj_ge_y_sq (P.trajW η idx (P.n * P.K))
  have hy_sq : (projY P.hp3_le_d (P.trajW η idx (P.n * P.K))) ^ 2 = (P.trajU η idx (P.n * P.K)) ^ 2 := by
    unfold trajU trajY
    ring
  rw [hy_sq] at hobj
  have hclosed : (P.μ / 2) * (P.c0 * P.Rx ^ 2 / (144 * P.μTilde)) ^ 2 =
      cAbs * ((P.p : ℝ) * P.L * P.ν ^ 2 / (P.μ ^ 2 * (P.n : ℝ) ^ 2 * (P.K : ℝ) ^ 2)) := by
    have h1 : P.c0 * P.Rx ^ 2 / (144 * P.μTilde) = (1 / 144 : ℝ) * (P.c0 * P.Rx ^ 2 / P.μTilde) := by
      ring
    rw [h1, P.c0_Rx_sq_div_μTilde]
    unfold Rx cAbs
    simp only [mul_pow, div_pow,
      Real.sq_sqrt (by positivity : 0 ≤ P.L / P.μ),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (le_of_lt hp_pos)]
    field_simp [ne_of_gt hμ, ne_of_gt hn_pos, ne_of_gt hK_pos]
    ring
  have hmul := mul_le_mul_of_nonneg_left hu_sq (by positivity : 0 ≤ P.μ / 2)
  linarith

-- Theorem 1(5): Universal deterministic lower bound for every constant step size eta > 0
-- and every index sequence idx : N -> Fin n.

lemma universal_lower_bound (P : Params) {η : ℝ} (hη : 0 < η) (idx : ℕ → Fin P.n) :
    cAbs * ((P.p : ℝ) * P.L * P.ν ^ 2 / (P.μ ^ 2 * (P.n : ℝ) ^ 2 * (P.K : ℝ) ^ 2)) ≤
      avgObj P.compFn (sgdIterate P.compFn P.initPt η idx (P.n * P.K)) := by
  have hrate_le : (P.p : ℝ) * P.L * P.ν ^ 2 / (P.μ ^ 2 * (P.n : ℝ) ^ 2 * (P.K : ℝ) ^ 2) ≤
      P.ν ^ 2 / (8 * P.L) := by
    have hμ := P.hμ
    have hL := P.hL_pos
    have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_pos
    have hn_pos : (0 : ℝ) < (P.n : ℝ) := Nat.cast_pos.mpr P.hn_pos
    have hK_pos : (0 : ℝ) < (P.K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one P.hK)
    have hp_le_n : (P.p : ℝ) ≤ (P.n : ℝ) := by exact_mod_cast P.hp_le_n
    have hn8 : (8 : ℝ) ≤ (P.n : ℝ) := by exact_mod_cast P.hn
    have hL_le_μK : P.L ≤ P.μ * (P.K : ℝ) := by linarith [(div_le_iff₀ hμ).mp P.hKκ]
    have hL2 : P.L ^ 2 ≤ (P.μ * (P.K : ℝ)) ^ 2 := pow_le_pow_left₀ (le_of_lt hL) hL_le_μK 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (8 : ℝ) * (P.p : ℝ) ≤ (P.n : ℝ) ^ 2 := by nlinarith
    have h2 : (8 : ℝ) * (P.p : ℝ) * P.L ^ 2 ≤ (P.n : ℝ) ^ 2 * (P.μ * (P.K : ℝ)) ^ 2 :=
      mul_le_mul h1 hL2 (sq_nonneg P.L) (sq_nonneg (P.n : ℝ))
    have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg P.ν)
    have hLhs : (P.p : ℝ) * P.L * P.ν ^ 2 * (8 * P.L) = P.ν ^ 2 * (8 * (P.p : ℝ) * P.L ^ 2) := by ring
    have hRhs : P.ν ^ 2 * (P.μ ^ 2 * (P.n : ℝ) ^ 2 * (P.K : ℝ) ^ 2) =
        P.ν ^ 2 * ((P.n : ℝ) ^ 2 * (P.μ * (P.K : ℝ)) ^ 2) := by ring
    linarith
  have hcAbs_compare :
      cAbs * ((P.p : ℝ) * P.L * P.ν ^ 2 / (P.μ ^ 2 * (P.n : ℝ) ^ 2 * (P.K : ℝ) ^ 2)) ≤
      P.ν ^ 2 / (12 * P.L) := by
    have h1 := mul_le_mul_of_nonneg_left hrate_le (le_of_lt cAbs_pos)
    have h2 : cAbs * (P.ν ^ 2 / (8 * P.L)) ≤ P.ν ^ 2 / (12 * P.L) := by
      have hL := P.hL_pos
      have hnn : 0 ≤ P.ν ^ 2 / P.L := by positivity
      have hc : cAbs / 8 ≤ (1 / 12 : ℝ) := by unfold cAbs; norm_num
      have heq1 : cAbs * (P.ν ^ 2 / (8 * P.L)) = (cAbs / 8) * (P.ν ^ 2 / P.L) := by ring
      have heq2 : P.ν ^ 2 / (12 * P.L) = (1 / 12 : ℝ) * (P.ν ^ 2 / P.L) := by ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_right hc hnn
    linarith
  by_cases hI : 2 / P.L ≤ η
  · have h := P.caseI_lower hI idx
    have hL := P.hL_pos
    have h12 : P.ν ^ 2 / (12 * P.L) ≤ P.ν ^ 2 / (4 * P.L) := by
      have hnn : 0 ≤ P.ν ^ 2 / P.L := by positivity
      have heq1 : P.ν ^ 2 / (12 * P.L) = (1 / 12 : ℝ) * (P.ν ^ 2 / P.L) := by ring
      have heq2 : P.ν ^ 2 / (4 * P.L) = (1 / 4 : ℝ) * (P.ν ^ 2 / P.L) := by ring
      linarith
    exact le_trans hcAbs_compare (le_trans h12 h)
  · push_neg at hI
    by_cases hII : η < P.ηMin
    · exact le_trans hcAbs_compare (P.caseII_lower hη hII idx)
    · push_neg at hII
      exact P.caseIII_lower hII hI idx

end Params

-- Full Theorem 1 packaged cleanly in terms of raw parameters (L, mu, nu, n, d, K).

theorem theorem1_dimension_lower_bound
    (L μ ν : ℝ) (n d K : ℕ)
    (hμ : 0 < μ) (hν : 0 < ν) (hκ : 16 * μ ≤ L)
    (hn : 8 ≤ n) (hd : 11 ≤ d) (hK : 1 ≤ K) (hKκ : L / μ ≤ (K : ℝ)) :
    ∃ (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (w0 : EuclideanSpace ℝ (Fin d)),
      (∀ i, ContDiff ℝ ⊤ (f i)) ∧
      (∀ i w w', ‖grad (f i) w - grad (f i) w'‖ ≤ L * ‖w - w'‖) ∧
      (∀ i w w', f i w + inner ℝ (grad (f i) w) (w' - w) + (μ / 2) * ‖w' - w‖ ^ 2 ≤ f i w') ∧
      (∀ i w w' a b, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f i (a • w + b • w') ≤ a * f i w + b * f i w' - (μ / 2) * a * b * ‖w - w'‖ ^ 2) ∧
      IsGLB (Set.range (avgObj f)) 0 ∧
      avgObj f 0 = 0 ∧
      (∀ w, μ * (avgObj f w - 0) ≤ (1 / 2 : ℝ) * ‖grad (avgObj f) w‖ ^ 2) ∧
      (∀ i w, ‖grad (f i) w - grad (avgObj f) w‖ ≤ ν) ∧
      avgObj f w0 - 0 = ν ^ 2 / (2 * L) ∧
      avgObj f w0 - 0 ≤ ν ^ 2 / L ∧
      (∀ (η : ℝ), 0 < η → ∀ (idx : ℕ → Fin n),
        cAbs * (((min (d - 3) n : ℕ) : ℝ) * L * ν ^ 2 /
          (μ ^ 2 * (n : ℝ) ^ 2 * (K : ℝ) ^ 2)) ≤
          avgObj f (sgdIterate f w0 η idx (n * K)) - 0) := by
  let P : Params := ⟨L, μ, ν, n, d, K, hμ, hν, hκ, hn, hd, hK, hKκ⟩
  refine ⟨P.compFn, P.initPt, P.contDiff_compFn, P.grad_compFn_lipschitz,
    P.compFn_strongConvex_first_order,
    fun i w w' a b ha hb hab => P.compFn_strongConvex_midpoint i w w' ha hb hab,
    P.avgObj_isGLB_zero, P.avgObj_zero, P.avgObj_PL, P.grad_dev_le, ?_, ?_, ?_⟩
  · simpa using P.avgObj_initPt
  · simpa using P.avgObj_initPt_le
  · intro η hη idx
    simpa [Params.p] using P.universal_lower_bound hη idx

-- Adaptive, history-dependent epoch-wise permutation SGD model matching question.json.

noncomputable def runEpoch {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (π : Equiv.Perm (Fin n)) (wStart : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => wStart
  | j + 1 =>
      let w := runEpoch f η π wStart j
      if hj : j < n then w - η • grad (f (π ⟨j, hj⟩)) w else w

noncomputable def adaptiveRun {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w0 : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (choose : (k : ℕ) → (ℕ → EuclideanSpace ℝ (Fin d)) → Equiv.Perm (Fin n)) :
    ℕ → (ℕ → EuclideanSpace ℝ (Fin d))
  | 0 => fun _ => w0
  | k + 1 =>
      let hist := adaptiveRun f w0 η choose k
      let π := choose k hist
      fun t => if t ≤ n * k then hist t else runEpoch f η π (hist (n * k)) (t - n * k)

noncomputable def adaptiveFinalIterate {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w0 : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (choose : (k : ℕ) → (ℕ → EuclideanSpace ℝ (Fin d)) → Equiv.Perm (Fin n))
    (K : ℕ) : EuclideanSpace ℝ (Fin d) :=
  adaptiveRun f w0 η choose K (n * K)

lemma sgdIterate_congr {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w0 : EuclideanSpace ℝ (Fin d)) (η : ℝ) {idx1 idx2 : ℕ → Fin n} {T : ℕ}
    (h : ∀ t < T, idx1 t = idx2 t) :
    ∀ t ≤ T, sgdIterate f w0 η idx1 t = sgdIterate f w0 η idx2 t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ k ih =>
      have hk : k < T := by omega
      simp only [sgdIterate, ih (le_of_lt hk), h k hk]

lemma adaptiveRun_eq_sgdIterate {n d : ℕ} (hn : 0 < n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w0 : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (choose : (k : ℕ) → (ℕ → EuclideanSpace ℝ (Fin d)) → Equiv.Perm (Fin n))
    (K : ℕ) :
    ∃ idx : ℕ → Fin n, ∀ t ≤ n * K,
      adaptiveRun f w0 η choose K t = sgdIterate f w0 η idx t := by
  induction K with
  | zero =>
      refine ⟨fun _ => ⟨0, hn⟩, fun t ht => ?_⟩
      have ht0 : t = 0 := by omega
      subst ht0
      rfl
  | succ k ih =>
      rcases ih with ⟨idxk, hidxk⟩
      let hist := adaptiveRun f w0 η choose k
      let π := choose k hist
      let idx' : ℕ → Fin n := fun t =>
        if t < n * k then idxk t
        else if ht : t - n * k < n then π ⟨t - n * k, ht⟩
        else ⟨0, hn⟩
      refine ⟨idx', fun t ht => ?_⟩
      have hprefix : ∀ s ≤ n * k, sgdIterate f w0 η idx' s = sgdIterate f w0 η idxk s := by
        refine sgdIterate_congr f w0 η (fun s hs => ?_)
        simp [idx', hs]
      by_cases hle : t ≤ n * k
      · change (if t ≤ n * k then hist t else runEpoch f η π (hist (n * k)) (t - n * k)) =
          sgdIterate f w0 η idx' t
        rw [if_pos hle, hprefix t hle]
        exact hidxk t hle
      · push_neg at hle
        change (if t ≤ n * k then hist t else runEpoch f η π (hist (n * k)) (t - n * k)) =
          sgdIterate f w0 η idx' t
        rw [if_neg (not_le.mpr hle)]
        have hepoch : ∀ j ≤ n,
            runEpoch f η π (hist (n * k)) j = sgdIterate f w0 η idx' (n * k + j) := by
          intro j hj
          induction j with
          | zero =>
              simp only [runEpoch, add_zero]
              rw [hprefix (n * k) (le_refl _)]
              exact hidxk (n * k) (le_refl _)
          | succ m ihm =>
              have hm_lt : m < n := by omega
              have hstep : runEpoch f η π (hist (n * k)) (m + 1) =
                  runEpoch f η π (hist (n * k)) m -
                  η • grad (f (π ⟨m, hm_lt⟩)) (runEpoch f η π (hist (n * k)) m) := by
                simp only [runEpoch, dif_pos hm_lt]
              have hidx_eq : idx' (n * k + m) = π ⟨m, hm_lt⟩ := by
                dsimp only [idx']
                rw [if_neg (by omega), dif_pos (by omega)]
                congr 1
                apply Fin.ext
                dsimp
                omega
              rw [hstep, ihm (le_of_lt hm_lt), show n * k + (m + 1) = (n * k + m) + 1 by omega]
              simp only [sgdIterate, hidx_eq]
        have hdiff_le : t - n * k ≤ n := by
          have hmul : n * (k + 1) = n * k + n := Nat.mul_succ n k
          omega
        have hadd : n * k + (t - n * k) = t := by omega
        rw [hepoch (t - n * k) hdiff_le, hadd]

lemma adaptiveFinalIterate_eq_sgdIterate {n d : ℕ} (hn : 0 < n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w0 : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (choose : (k : ℕ) → (ℕ → EuclideanSpace ℝ (Fin d)) → Equiv.Perm (Fin n))
    (K : ℕ) :
    ∃ idx : ℕ → Fin n,
      adaptiveFinalIterate f w0 η choose K = sgdIterate f w0 η idx (n * K) := by
  rcases adaptiveRun_eq_sgdIterate hn f w0 η choose K with ⟨idx, hidx⟩
  exact ⟨idx, hidx (n * K) (le_refl _)⟩

-- Elementary logarithmic growth bound for Corollary 2.

private lemma log_rpow_lt_mul_rpow_quarter {x c : ℝ} (hx : 1 < x) (hc : 0 < c) :
    (Real.log x) ^ c < (4 * c) ^ c * x ^ ((1 : ℝ) / 4) := by
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  let u : ℝ := Real.log x / (4 * c)
  have hu_pos : 0 < u := by positivity
  have hexp : u < Real.exp u := by
    have h := Real.add_one_le_exp u
    linarith
  have hexp_eq : Real.exp u = x ^ ((1 : ℝ) / (4 * c)) := by
    rw [Real.rpow_def_of_pos hx_pos]
    congr 1
    dsimp [u]
    ring
  rw [hexp_eq] at hexp
  have hlog_lt : Real.log x < (4 * c) * x ^ ((1 : ℝ) / (4 * c)) := by
    have hmul := mul_lt_mul_of_pos_left hexp (by positivity : 0 < 4 * c)
    have hLhs : (4 * c) * u = Real.log x := by
      dsimp [u]
      field_simp [ne_of_gt hc]
    linarith
  have hrpow := Real.rpow_lt_rpow (le_of_lt hlog_pos) hlog_lt hc
  have hRhs : ((4 * c) * x ^ ((1 : ℝ) / (4 * c))) ^ c = (4 * c) ^ c * x ^ ((1 : ℝ) / 4) := by
    rw [Real.mul_rpow (by positivity) (le_of_lt (Real.rpow_pos_of_pos hx_pos _)),
      ← Real.rpow_mul (le_of_lt hx_pos)]
    congr 2
    field_simp [ne_of_gt hc]
  rwa [hRhs] at hrpow

-- Admissibility predicate bundling every FRL-493 problem hypothesis (plus C^infty strong convexity).

def AdmissibleInstance {n d : ℕ} (L μ ν : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w0 : EuclideanSpace ℝ (Fin d)) (Fstar : ℝ) : Prop :=
  2 ≤ n ∧
  0 < μ ∧ μ ≤ L ∧ 0 < ν ∧
  (∀ i, ContDiff ℝ ⊤ (f i)) ∧
  (∀ i w w', ‖grad (f i) w - grad (f i) w'‖ ≤ L * ‖w - w'‖) ∧
  (∀ i w w', f i w + inner ℝ (grad (f i) w) (w' - w) + (μ / 2) * ‖w' - w‖ ^ 2 ≤ f i w') ∧
  IsGLB (Set.range (avgObj f)) Fstar ∧
  (∀ w, μ * (avgObj f w - Fstar) ≤ (1 / 2 : ℝ) * ‖grad (avgObj f) w‖ ^ 2) ∧
  (∀ i w, ‖grad (f i) w - grad (avgObj f) w‖ ≤ ν) ∧
  avgObj f w0 - Fstar ≤ ν ^ 2 / L

-- Corollary 2: Negative resolution of FRL-493 for every universal C > 0, c > 0, log base b > 1,
-- and every (possibly randomized, computationally unbounded, instance-aware, history-aware)
-- adaptive epoch-wise permutation rule with constant step size eta > 0.

theorem corollary2_disproof_FRL493
    (C c b : ℝ) (hC : 0 < C) (hc : 0 < c) (hb : 1 < b) :
    ∃ (d n K : ℕ) (L μ ν : ℝ)
      (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (w0 : EuclideanSpace ℝ (Fin d)) (Fstar : ℝ),
      AdmissibleInstance L μ ν f w0 Fstar ∧
      1 ≤ K ∧
      C * (L / μ) * (Real.logb b (2 + (n : ℝ) * (K : ℝ) * (L / μ))) ^ c ≤ (K : ℝ) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (prob : MeasureTheory.Measure Ω)
         [MeasureTheory.IsProbabilityMeasure prob]
         (η : Ω → ℝ) (_hη : ∀ ω, 0 < η ω)
         (choose : Ω → (k : ℕ) → (ℕ → EuclideanSpace ℝ (Fin d)) → Equiv.Perm (Fin n)),
         (∀ ω : Ω,
           C * (L ^ 2 * ν ^ 2 / (μ ^ 3 * (n : ℝ) ^ 2 * (K : ℝ) ^ 2)) *
             (Real.logb b (2 + (n : ℝ) * (K : ℝ) * (L / μ))) ^ c <
           avgObj f (adaptiveFinalIterate f w0 (η ω) (choose ω) K) - Fstar) ∧
         {ω : Ω | avgObj f (adaptiveFinalIterate f w0 (η ω) (choose ω) K) - Fstar ≤
           C * (L ^ 2 * ν ^ 2 / (μ ^ 3 * (n : ℝ) ^ 2 * (K : ℝ) ^ 2)) *
             (Real.logb b (2 + (n : ℝ) * (K : ℝ) * (L / μ))) ^ c} = ∅ ∧
         prob {ω : Ω | avgObj f (adaptiveFinalIterate f w0 (η ω) (choose ω) K) - Fstar ≤
           C * (L ^ 2 * ν ^ 2 / (μ ^ 3 * (n : ℝ) ^ 2 * (K : ℝ) ^ 2)) *
             (Real.logb b (2 + (n : ℝ) * (K : ℝ) * (L / μ))) ^ c} = 0 ∧
         prob {ω : Ω | avgObj f (adaptiveFinalIterate f w0 (η ω) (choose ω) K) - Fstar ≤
           C * (L ^ 2 * ν ^ 2 / (μ ^ 3 * (n : ℝ) ^ 2 * (K : ℝ) ^ 2)) *
             (Real.logb b (2 + (n : ℝ) * (K : ℝ) * (L / μ))) ^ c} < (1 / 2 : ENNReal)) := by
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb
  let Cb : ℝ := C * (Real.log b) ^ (-c)
  have hCb_pos : 0 < Cb := by
    dsimp [Cb]
    exact mul_pos hC (Real.rpow_pos_of_pos hlogb_pos (-c))
  let M : ℝ := (48 * (4 * c) ^ c * Cb) / cAbs
  have hM_pos : 0 < M := by
    dsimp [M]
    have h4c : 0 < (4 * c) ^ c := Real.rpow_pos_of_pos (by positivity) c
    have hcAbs := cAbs_pos
    positivity
  let n : ℕ := max 17 (Nat.floor (M ^ 2) + 1)
  have hn17 : 17 ≤ n := le_max_left _ _
  have hn16 : 16 ≤ n := by omega
  have hn8 : 8 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hM_sq_lt : M ^ 2 < (n : ℝ) := by
    have h1 : M ^ 2 < (Nat.floor (M ^ 2) : ℝ) + 1 := Nat.lt_floor_add_one (M ^ 2)
    have h2 : Nat.floor (M ^ 2) + 1 ≤ n := le_max_right _ _
    have h2R : (Nat.floor (M ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h2
    linarith
  have hM_lt_sqrt : M < Real.sqrt (n : ℝ) := by
    have hsq : M ^ 2 < (Real.sqrt (n : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hnR_pos)]
      exact hM_sq_lt
    nlinarith [hM_pos, Real.sqrt_nonneg (n : ℝ)]
  -- Set L = 16, mu = 1, nu = 1, K = n, d = n + 3.
  let P : Params :=
    { L := 16
      μ := 1
      ν := 1
      n := n
      d := n + 3
      K := n
      hμ := by norm_num
      hν := by norm_num
      hκ := by norm_num
      hn := hn8
      hd := by omega
      hK := by omega
      hKκ := by simpa using hn16R }
  -- Key strict inequality (14): 16 * C * log_b^c(2 + 16 * n^2) < cAbs * n.
  let X : ℝ := 2 + (n : ℝ) * (n : ℝ) * ((16 : ℝ) / 1)
  have hX_eq : X = 2 + 16 * (n : ℝ) ^ 2 := by dsimp [X]; ring
  have hX_gt1 : 1 < X := by rw [hX_eq]; nlinarith [sq_nonneg (n : ℝ)]
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX_gt1
  have hlogb_eq : C * (Real.logb b X) ^ c = Cb * (Real.log X) ^ c := by
    rw [Real.logb, Real.div_rpow (le_of_lt hlogX_pos) (le_of_lt hlogb_pos) c]
    dsimp [Cb]
    rw [Real.rpow_neg (le_of_lt hlogb_pos)]
    ring
  have hX_rpow_le : X ^ ((1 : ℝ) / 4) ≤ 3 * Real.sqrt (n : ℝ) := by
    have hX_le : X ≤ (3 * Real.sqrt (n : ℝ)) ^ (4 : ℕ) := by
      rw [hX_eq, mul_pow]
      have hsq4 : (Real.sqrt (n : ℝ)) ^ (4 : ℕ) = (n : ℝ) ^ 2 := by
        have h1 : (Real.sqrt (n : ℝ)) ^ (4 : ℕ) = ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 := by ring
        rw [h1, Real.sq_sqrt (le_of_lt hnR_pos)]
      rw [hsq4]
      norm_num
      nlinarith
    have hrpow := Real.rpow_le_rpow (le_of_lt hX_pos) hX_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hsimp : ((3 * Real.sqrt (n : ℝ)) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 3 * Real.sqrt (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [hsimp] at hrpow
  have hlog_bound : 16 * C * (Real.logb b X) ^ c < cAbs * (n : ℝ) := by
    have h1 : (Real.log X) ^ c < (4 * c) ^ c * X ^ ((1 : ℝ) / 4) :=
      log_rpow_lt_mul_rpow_quarter hX_gt1 hc
    have h2 : (4 * c) ^ c * X ^ ((1 : ℝ) / 4) ≤ (4 * c) ^ c * (3 * Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hX_rpow_le (le_of_lt (Real.rpow_pos_of_pos (by positivity) c))
    have h3 : (Real.log X) ^ c < 3 * (4 * c) ^ c * Real.sqrt (n : ℝ) := by linarith
    have h4 : 16 * Cb * (Real.log X) ^ c < 48 * (4 * c) ^ c * Cb * Real.sqrt (n : ℝ) := by
      have hm := mul_lt_mul_of_pos_left h3 (by positivity : 0 < 16 * Cb)
      have heq : 16 * Cb * (3 * (4 * c) ^ c * Real.sqrt (n : ℝ)) =
          48 * (4 * c) ^ c * Cb * Real.sqrt (n : ℝ) := by ring
      linarith
    have h5 : 48 * (4 * c) ^ c * Cb * Real.sqrt (n : ℝ) < cAbs * (n : ℝ) := by
      have hM_mul : 48 * (4 * c) ^ c * Cb = cAbs * M := by
        dsimp [M]
        field_simp [ne_of_gt cAbs_pos]
      rw [hM_mul]
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
      have hm := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hM_lt_sqrt cAbs_pos) hsqrt_pos
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hnR_pos)
      have hRhs : cAbs * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = cAbs * (n : ℝ) := by
        rw [mul_assoc, hsq]
      linarith
    have hLhs : 16 * C * (Real.logb b X) ^ c = 16 * Cb * (Real.log X) ^ c := by
      calc 16 * C * (Real.logb b X) ^ c = 16 * (C * (Real.logb b X) ^ c) := by ring
        _ = 16 * (Cb * (Real.log X) ^ c) := by rw [hlogb_eq]
        _ = 16 * Cb * (Real.log X) ^ c := by ring
    linarith
  -- Package the counterexample witness.
  refine ⟨n + 3, n, n, 16, 1, 1, P.compFn, P.initPt, 0, ?_, ?_, ?_, ?_⟩
  · -- AdmissibleInstance.
    refine ⟨hn2, by norm_num, by norm_num, by norm_num,
      P.contDiff_compFn, P.grad_compFn_lipschitz, P.compFn_strongConvex_first_order,
      P.avgObj_isGLB_zero, P.avgObj_PL, P.grad_dev_le, ?_⟩
    simpa [P] using P.avgObj_initPt_le
  · omega
  · -- Epoch threshold K >= C * kappa * log_b^c(2 + n * K * kappa).
    have h1 : cAbs * (n : ℝ) < (n : ℝ) := by
      have := mul_lt_mul_of_pos_right cAbs_lt_one hnR_pos
      linarith
    have hLhs : C * ((16 : ℝ) / 1) * (Real.logb b (2 + (n : ℝ) * (n : ℝ) * ((16 : ℝ) / 1))) ^ c =
        16 * C * (Real.logb b X) ^ c := by
      dsimp [X]; ring
    rw [hLhs]
    linarith
  · -- Universal failure for every probability space and randomized adaptive rule.
    intro Ω _ prob _ η hη choose
    have hpointwise : ∀ ω : Ω,
        C * ((16 : ℝ) ^ 2 * 1 ^ 2 / (1 ^ 3 * (n : ℝ) ^ 2 * (n : ℝ) ^ 2)) *
          (Real.logb b (2 + (n : ℝ) * (n : ℝ) * ((16 : ℝ) / 1))) ^ c <
        avgObj P.compFn (adaptiveFinalIterate P.compFn P.initPt (η ω) (choose ω) n) - 0 := by
      intro ω
      rcases adaptiveFinalIterate_eq_sgdIterate hn_pos P.compFn P.initPt (η ω) (choose ω) n with
        ⟨idx, hidx⟩
      rw [hidx, sub_zero]
      have hlb := P.universal_lower_bound (hη ω) idx
      have hp_eq : P.p = n := by
        unfold Params.p
        change min (n + 3 - 3) n = n
        omega
      rw [hp_eq] at hlb
      have hlb_eq : cAbs * ((n : ℝ) * 16 * 1 ^ 2 / (1 ^ 2 * (n : ℝ) ^ 2 * (n : ℝ) ^ 2)) =
          16 * (cAbs * (n : ℝ)) / (n : ℝ) ^ 4 := by
        field_simp [ne_of_gt hnR_pos]
      have hbound_eq :
          C * ((16 : ℝ) ^ 2 * 1 ^ 2 / (1 ^ 3 * (n : ℝ) ^ 2 * (n : ℝ) ^ 2)) *
            (Real.logb b (2 + (n : ℝ) * (n : ℝ) * ((16 : ℝ) / 1))) ^ c =
          16 * (16 * C * (Real.logb b X) ^ c) / (n : ℝ) ^ 4 := by
        dsimp [X]
        ring
      rw [hbound_eq]
      rw [hlb_eq] at hlb
      have hstrict : 16 * (16 * C * (Real.logb b X) ^ c) / (n : ℝ) ^ 4 <
          16 * (cAbs * (n : ℝ)) / (n : ℝ) ^ 4 := by
        refine div_lt_div_of_pos_right ?_ (pow_pos hnR_pos 4)
        linarith
      exact lt_of_lt_of_le hstrict hlb
    have hemp : {ω : Ω | avgObj P.compFn (adaptiveFinalIterate P.compFn P.initPt (η ω) (choose ω) n) - 0 ≤
        C * ((16 : ℝ) ^ 2 * 1 ^ 2 / (1 ^ 3 * (n : ℝ) ^ 2 * (n : ℝ) ^ 2)) *
          (Real.logb b (2 + (n : ℝ) * (n : ℝ) * ((16 : ℝ) / 1))) ^ c} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hpointwise ω
    have hmeas0 : prob {ω : Ω | avgObj P.compFn (adaptiveFinalIterate P.compFn P.initPt (η ω) (choose ω) n) - 0 ≤
        C * ((16 : ℝ) ^ 2 * 1 ^ 2 / (1 ^ 3 * (n : ℝ) ^ 2 * (n : ℝ) ^ 2)) *
          (Real.logb b (2 + (n : ℝ) * (n : ℝ) * ((16 : ℝ) / 1))) ^ c} = 0 := by
      rw [hemp, MeasureTheory.measure_empty]
    have hlt_half : (0 : ENNReal) < (1 / 2 : ENNReal) := by
      norm_num
    refine ⟨hpointwise, hemp, hmeas0, ?_⟩
    rw [hmeas0]
    exact hlt_half

-- Direct negation of the existential question of FRL-493.

theorem no_universal_dimension_free_rule (b : ℝ) (hb : 1 < b) :
    ¬ ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ (d n K : ℕ) (L μ ν : ℝ)
        (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
        (w0 : EuclideanSpace ℝ (Fin d)) (Fstar : ℝ),
        AdmissibleInstance L μ ν f w0 Fstar →
        1 ≤ K →
        C * (L / μ) * (Real.logb b (2 + (n : ℝ) * (K : ℝ) * (L / μ))) ^ c ≤ (K : ℝ) →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (prob : MeasureTheory.Measure Ω)
          (_ : MeasureTheory.IsProbabilityMeasure prob)
          (η : Ω → ℝ) (_ : ∀ ω, 0 < η ω)
          (choose : Ω → (k : ℕ) → (ℕ → EuclideanSpace ℝ (Fin d)) → Equiv.Perm (Fin n)),
          (1 / 2 : ENNReal) ≤
            prob {ω : Ω | avgObj f (adaptiveFinalIterate f w0 (η ω) (choose ω) K) - Fstar ≤
              C * (L ^ 2 * ν ^ 2 / (μ ^ 3 * (n : ℝ) ^ 2 * (K : ℝ) ^ 2)) *
                (Real.logb b (2 + (n : ℝ) * (K : ℝ) * (L / μ))) ^ c} := by
  rintro ⟨C, c, hC, hc, hAll⟩
  rcases corollary2_disproof_FRL493 C c b hC hc hb with
    ⟨d, n, K, L, μ, ν, f, w0, Fstar, hAdm, hK1, hThresh, hFail⟩
  rcases hAll d n K L μ ν f w0 Fstar hAdm hK1 hThresh with
    ⟨Ω, mΩ, prob, hProb, η, hη, choose, hGeHalf⟩
  have hLtHalf := (@hFail Ω mΩ prob hProb η hη choose).2.2.2
  exact not_lt_of_ge hGeHalf hLtHalf

-- Public Certificate targets for publication verification.

namespace Certificate

def simplexBlockBoundSpec : Prop :=
  ∀ (n p : ℕ) (hp : 0 < p) (_hpn : p ≤ n) (ν : ℝ) (_hν : 0 ≤ ν),
    (∑ i : Fin n, simplexVec n p hp ν i = 0) ∧
    (∀ i : Fin n, ‖simplexVec n p hp ν i‖ ≤ ν) ∧
    (∀ (m : ℕ), 1 ≤ m → 8 * m ≤ p →
      ∀ (idx : Fin m → Fin n) (a : Fin m → ℝ),
        (∀ l, (1 / 2 : ℝ) ≤ a l) →
        ((m : ℝ) / 8) * ν ^ 2 ≤ ‖∑ l : Fin m, a l • simplexVec n p hp ν (idx l)‖ ^ 2)

theorem checkedSimplexBlockBound : simplexBlockBoundSpec := by
  intro n p hp hpn ν hν
  refine ⟨sum_simplexVec hp (lt_of_lt_of_le hp hpn) ν,
    norm_simplexVec_le hp hpn hν,
    fun m hm1 hm8 idx a ha => weighted_block_sum_sq_ge hp hpn hm1 hm8 ν idx a ha⟩

def objectiveHypothesesSpec : Prop :=
  ∀ (P : Params),
    AdmissibleInstance P.L P.μ P.ν P.compFn P.initPt 0 ∧
    avgObj P.compFn 0 = 0 ∧
    avgObj P.compFn P.initPt = P.ν ^ 2 / (2 * P.L) ∧
    (∀ i w w' a b, 0 ≤ a → 0 ≤ b → a + b = 1 →
      P.compFn i (a • w + b • w') ≤
        a * P.compFn i w + b * P.compFn i w' - (P.μ / 2) * a * b * ‖w - w'‖ ^ 2)

theorem checkedObjectiveHypotheses : objectiveHypothesesSpec := by
  intro P
  refine ⟨⟨by have := P.hn; omega, P.hμ, by linarith [P.hμ, P.hκ], P.hν,
      P.contDiff_compFn, P.grad_compFn_lipschitz, P.compFn_strongConvex_first_order,
      P.avgObj_isGLB_zero, P.avgObj_PL, P.grad_dev_le, by simpa using P.avgObj_initPt_le⟩,
    P.avgObj_zero, P.avgObj_initPt,
    fun i w w' a b ha hb hab => P.compFn_strongConvex_midpoint i w w' ha hb hab⟩

def stepSizeTrappingSpec : Prop :=
  ∀ (P : Params) (η : ℝ) (idx : ℕ → Fin P.n),
    (2 / P.L ≤ η → P.ν ^ 2 / (4 * P.L) ≤ avgObj P.compFn (P.trajW η idx (P.n * P.K))) ∧
    (0 < η → η < P.ηMin → P.ν ^ 2 / (12 * P.L) ≤ avgObj P.compFn (P.trajW η idx (P.n * P.K)))

theorem checkedStepSizeTrapping : stepSizeTrappingSpec := by
  intro P η idx
  exact ⟨fun h => P.caseI_lower h idx, fun h0 h => P.caseII_lower h0 h idx⟩

def excursionAndDriftSpec : Prop :=
  ∀ (P : Params) (η : ℝ), P.ηMin ≤ η → η < 2 / P.L → ∀ (idx : ℕ → Fin P.n),
    (∀ s : ℕ, P.Rx ≤ max ‖P.trajX η idx s‖ ‖P.trajX η idx (s + P.blockLen η)‖) ∧
    P.c0 * P.Rx ^ 2 / (144 * P.μTilde) ≤ P.trajU η idx (P.n * P.K)

theorem checkedExcursionAndDrift : excursionAndDriftSpec := by
  intro P η hlo hhi idx
  exact ⟨fun s => P.excursion_max_norm_ge_Rx hlo hhi idx s,
    P.trajU_final_lower hlo hhi idx⟩

def theorem1Spec : Prop :=
  ∀ (L μ ν : ℝ) (n d K : ℕ),
    0 < μ → 0 < ν → 16 * μ ≤ L → 8 ≤ n → 11 ≤ d → 1 ≤ K → L / μ ≤ (K : ℝ) →
    ∃ (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (w0 : EuclideanSpace ℝ (Fin d)),
      (∀ i, ContDiff ℝ ⊤ (f i)) ∧
      (∀ i w w', ‖grad (f i) w - grad (f i) w'‖ ≤ L * ‖w - w'‖) ∧
      (∀ i w w', f i w + inner ℝ (grad (f i) w) (w' - w) + (μ / 2) * ‖w' - w‖ ^ 2 ≤ f i w') ∧
      (∀ i w w' a b, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f i (a • w + b • w') ≤ a * f i w + b * f i w' - (μ / 2) * a * b * ‖w - w'‖ ^ 2) ∧
      IsGLB (Set.range (avgObj f)) 0 ∧
      avgObj f 0 = 0 ∧
      (∀ w, μ * (avgObj f w - 0) ≤ (1 / 2 : ℝ) * ‖grad (avgObj f) w‖ ^ 2) ∧
      (∀ i w, ‖grad (f i) w - grad (avgObj f) w‖ ≤ ν) ∧
      avgObj f w0 - 0 = ν ^ 2 / (2 * L) ∧
      avgObj f w0 - 0 ≤ ν ^ 2 / L ∧
      (∀ (η : ℝ), 0 < η → ∀ (idx : ℕ → Fin n),
        cAbs * (((min (d - 3) n : ℕ) : ℝ) * L * ν ^ 2 /
          (μ ^ 2 * (n : ℝ) ^ 2 * (K : ℝ) ^ 2)) ≤
          avgObj f (sgdIterate f w0 η idx (n * K)) - 0)

theorem checkedTheorem1 : theorem1Spec :=
  theorem1_dimension_lower_bound

def corollary2Spec : Prop :=
  ∀ (C c b : ℝ), 0 < C → 0 < c → 1 < b →
    ∃ (d n K : ℕ) (L μ ν : ℝ)
      (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (w0 : EuclideanSpace ℝ (Fin d)) (Fstar : ℝ),
      AdmissibleInstance L μ ν f w0 Fstar ∧
      1 ≤ K ∧
      C * (L / μ) * (Real.logb b (2 + (n : ℝ) * (K : ℝ) * (L / μ))) ^ c ≤ (K : ℝ) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (prob : MeasureTheory.Measure Ω)
         [MeasureTheory.IsProbabilityMeasure prob]
         (η : Ω → ℝ) (_hη : ∀ ω, 0 < η ω)
         (choose : Ω → (k : ℕ) → (ℕ → EuclideanSpace ℝ (Fin d)) → Equiv.Perm (Fin n)),
         (∀ ω : Ω,
           C * (L ^ 2 * ν ^ 2 / (μ ^ 3 * (n : ℝ) ^ 2 * (K : ℝ) ^ 2)) *
             (Real.logb b (2 + (n : ℝ) * (K : ℝ) * (L / μ))) ^ c <
           avgObj f (adaptiveFinalIterate f w0 (η ω) (choose ω) K) - Fstar) ∧
         {ω : Ω | avgObj f (adaptiveFinalIterate f w0 (η ω) (choose ω) K) - Fstar ≤
           C * (L ^ 2 * ν ^ 2 / (μ ^ 3 * (n : ℝ) ^ 2 * (K : ℝ) ^ 2)) *
             (Real.logb b (2 + (n : ℝ) * (K : ℝ) * (L / μ))) ^ c} = ∅ ∧
         prob {ω : Ω | avgObj f (adaptiveFinalIterate f w0 (η ω) (choose ω) K) - Fstar ≤
           C * (L ^ 2 * ν ^ 2 / (μ ^ 3 * (n : ℝ) ^ 2 * (K : ℝ) ^ 2)) *
             (Real.logb b (2 + (n : ℝ) * (K : ℝ) * (L / μ))) ^ c} = 0 ∧
         prob {ω : Ω | avgObj f (adaptiveFinalIterate f w0 (η ω) (choose ω) K) - Fstar ≤
           C * (L ^ 2 * ν ^ 2 / (μ ^ 3 * (n : ℝ) ^ 2 * (K : ℝ) ^ 2)) *
             (Real.logb b (2 + (n : ℝ) * (K : ℝ) * (L / μ))) ^ c} < (1 / 2 : ENNReal))

theorem checkedCorollary2 : corollary2Spec :=
  corollary2_disproof_FRL493

def noDimensionFreeRuleSpec : Prop :=
  ∀ (b : ℝ), 1 < b →
    ¬ ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ (d n K : ℕ) (L μ ν : ℝ)
        (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
        (w0 : EuclideanSpace ℝ (Fin d)) (Fstar : ℝ),
        AdmissibleInstance L μ ν f w0 Fstar →
        1 ≤ K →
        C * (L / μ) * (Real.logb b (2 + (n : ℝ) * (K : ℝ) * (L / μ))) ^ c ≤ (K : ℝ) →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (prob : MeasureTheory.Measure Ω)
          (_ : MeasureTheory.IsProbabilityMeasure prob)
          (η : Ω → ℝ) (_ : ∀ ω, 0 < η ω)
          (choose : Ω → (k : ℕ) → (ℕ → EuclideanSpace ℝ (Fin d)) → Equiv.Perm (Fin n)),
          (1 / 2 : ENNReal) ≤
            prob {ω : Ω | avgObj f (adaptiveFinalIterate f w0 (η ω) (choose ω) K) - Fstar ≤
              C * (L ^ 2 * ν ^ 2 / (μ ^ 3 * (n : ℝ) ^ 2 * (K : ℝ) ^ 2)) *
                (Real.logb b (2 + (n : ℝ) * (K : ℝ) * (L / μ))) ^ c}

theorem checkedNoDimensionFreeRule : noDimensionFreeRuleSpec :=
  no_universal_dimension_free_rule

end Certificate

end FrontierRL.SGDOrdering493

-- Public target comparisons and axiom reports.
example : FrontierRL.SGDOrdering493.Certificate.simplexBlockBoundSpec := FrontierRL.SGDOrdering493.Certificate.checkedSimplexBlockBound
#print axioms FrontierRL.SGDOrdering493.Certificate.checkedSimplexBlockBound
example : FrontierRL.SGDOrdering493.Certificate.objectiveHypothesesSpec := FrontierRL.SGDOrdering493.Certificate.checkedObjectiveHypotheses
#print axioms FrontierRL.SGDOrdering493.Certificate.checkedObjectiveHypotheses
example : FrontierRL.SGDOrdering493.Certificate.stepSizeTrappingSpec := FrontierRL.SGDOrdering493.Certificate.checkedStepSizeTrapping
#print axioms FrontierRL.SGDOrdering493.Certificate.checkedStepSizeTrapping
example : FrontierRL.SGDOrdering493.Certificate.excursionAndDriftSpec := FrontierRL.SGDOrdering493.Certificate.checkedExcursionAndDrift
#print axioms FrontierRL.SGDOrdering493.Certificate.checkedExcursionAndDrift
example : FrontierRL.SGDOrdering493.Certificate.theorem1Spec := FrontierRL.SGDOrdering493.Certificate.checkedTheorem1
#print axioms FrontierRL.SGDOrdering493.Certificate.checkedTheorem1
example : FrontierRL.SGDOrdering493.Certificate.corollary2Spec := FrontierRL.SGDOrdering493.Certificate.checkedCorollary2
#print axioms FrontierRL.SGDOrdering493.Certificate.checkedCorollary2
example : FrontierRL.SGDOrdering493.Certificate.noDimensionFreeRuleSpec := FrontierRL.SGDOrdering493.Certificate.checkedNoDimensionFreeRule
#print axioms FrontierRL.SGDOrdering493.Certificate.checkedNoDimensionFreeRule

import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval

set_option autoImplicit false

namespace FrontierRL.Offline

open scoped BigOperators
open Polynomial

namespace Match

noncomputable section

-- Natural indices in each range are ordered in the same way as the Chebyshev nodes in §3.1.
def basis (d : ℕ) (node : ℕ → ℝ) (j : ℕ) : ℝ[X] :=
  ∏ k ∈ (Finset.range (d + 1)).erase j,
    C ((node j - node k)⁻¹) * (X - C (node k))

def coef (d : ℕ) (node : ℕ → ℝ) (y : ℝ) (j : ℕ) : ℝ :=
  (basis d node j).eval y

theorem coef_formula (d : ℕ) (node : ℕ → ℝ) (y : ℝ) (j : ℕ) :
    coef d node y j = ∏ k ∈ (Finset.range (d + 1)).erase j,
      (node j - node k)⁻¹ * (y - node k) := by
  simp [coef, basis, eval_prod]

theorem basis_degree (d : ℕ) (node : ℕ → ℝ) (j : ℕ) (hj : j ≤ d) :
    (basis d node j).natDegree ≤ d := by
  unfold basis
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ k ∈ (Finset.range (d + 1)).erase j, 1 := by
      apply Finset.sum_le_sum
      intro k _
      exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le _)
    _ = d := by
      have hm : j ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      simp [Finset.card_erase_of_mem hm]

theorem basis_eval_eq (d : ℕ) (node : ℕ → ℝ) (hinj : Set.InjOn node (Set.Iic d))
    (j k : ℕ) (hj : j ≤ d) (hk : k ≤ d) :
    (basis d node j).eval (node k) = if j = k then 1 else 0 := by
  classical
  change coef d node (node k) j = _
  rw [coef_formula]
  split_ifs with heq
  · subst k
    apply Finset.prod_eq_one
    intro i hi
    have hi_ne : i ≠ j := (Finset.mem_erase.mp hi).1
    have hi_le : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
    have hdist : node j - node i ≠ 0 := sub_ne_zero.mpr (fun he => hi_ne (hinj hj hi_le he).symm)
    exact inv_mul_cancel₀ hdist
  · apply Finset.prod_eq_zero (i := k)
    · exact Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩
    · simp

theorem equal_of_values (d : ℕ) (node : ℕ → ℝ) (hinj : Set.InjOn node (Set.Iic d))
    (p q : ℝ[X]) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (heval : ∀ i ≤ d, p.eval (node i) = q.eval (node i)) : p = q := by
  classical
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (p - q).natDegree ≤ d := (Polynomial.natDegree_sub_le p q).trans (max_le hp hq)
  let indices := Finset.range (d + 1)
  let values := indices.image node
  have hvaluecard : values.card = d + 1 := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro i hi j hj h
      exact hinj (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) h
  have hs : values.val ⊆ (p - q).roots := by
    intro x hx
    have hx' : x ∈ values := by simpa using hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'
    apply (Polynomial.mem_roots hsub).mpr
    change (p - q).eval (node i) = 0
    rw [eval_sub, heval i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), sub_self]
  have hle := (Polynomial.card_le_degree_of_subset_roots hs).trans hdeg
  rw [hvaluecard] at hle
  exact (Nat.not_succ_le_self d) hle

theorem reproduction (d : ℕ) (node : ℕ → ℝ) (hinj : Set.InjOn node (Set.Iic d))
    (p : ℝ[X]) (hp : p.natDegree ≤ d) (y : ℝ) :
    ∑ j ∈ Finset.range (d + 1), coef d node y j * p.eval (node j) = p.eval y := by
  classical
  let q : ℝ[X] := ∑ j ∈ Finset.range (d + 1), C (p.eval (node j)) * basis d node j
  have hq : q.natDegree ≤ d := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_C_mul_le _ _).trans (basis_degree d node j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hvalues : ∀ k ≤ d, p.eval (node k) = q.eval (node k) := by
    intro k hk
    symm
    change (∑ j ∈ Finset.range (d + 1), C (p.eval (node j)) * basis d node j).eval (node k) = _
    simp only [eval_finset_sum, eval_mul, eval_C]
    rw [Finset.sum_eq_single k]
    · rw [basis_eval_eq d node hinj k k hk hk, if_pos rfl, mul_one]
    · intro j hj hne
      rw [basis_eval_eq d node hinj j k (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hk, if_neg hne, mul_zero]
    · exact fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  have hpq : p = q := equal_of_values d node hinj p q hp hq hvalues
  calc
    _ = q.eval y := by
      simp only [q, eval_finset_sum, eval_mul, eval_C, coef]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = p.eval y := by rw [← hpq]

theorem coef_sign (d : ℕ) (node : ℕ → ℝ) (y : ℝ) (j : ℕ) (hj : j ≤ d)
    (hdesc : ∀ i k, i < k → k ≤ d → node k < node i)
    (hy : ∀ i ≤ d, node i < y) :
    |coef d node y j| = coef d node y j * (-1 : ℝ) ^ j := by
  classical
  let indices := (Finset.range (d + 1)).erase j
  let factor (i : ℕ) := (node j - node i)⁻¹ * (y - node i)
  have hfactor : ∀ i ∈ indices,
      |factor i| = factor i * (if i < j then -1 else 1) := by
    intro i hi
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    have hi_le : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
    by_cases hlt : i < j
    · have hn : factor i < 0 := mul_neg_of_neg_of_pos
        (inv_lt_zero.mpr (sub_neg.mpr (hdesc i j hlt hj))) (sub_pos.mpr (hy i hi_le))
      rw [abs_of_neg hn, if_pos hlt, mul_neg_one]
    · have hgt : j < i := by omega
      have hp : 0 < factor i := mul_pos
        (inv_pos.mpr (sub_pos.mpr (hdesc j i hgt hi_le))) (sub_pos.mpr (hy i hi_le))
      rw [abs_of_pos hp, if_neg hlt, mul_one]
  have hfilter : indices.filter (fun i => i < j) = Finset.range j := by
    ext i
    simp only [indices, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    omega
  have hsign : ∏ i ∈ indices, (if i < j then (-1 : ℝ) else 1) = (-1 : ℝ) ^ j := by
    rw [← Finset.prod_filter, hfilter]
    simp
  rw [coef_formula]
  change |∏ i ∈ indices, factor i| = (∏ i ∈ indices, factor i) * (-1 : ℝ) ^ j
  rw [Finset.abs_prod, ← hsign, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl hfactor

theorem coef_first (d : ℕ) (node : ℕ → ℝ) (y : ℝ)
    (hdesc : ∀ i k, i < k → k ≤ d → node k < node i) (hy : node 0 < y) :
    1 ≤ coef d node y 0 := by
  rw [coef_formula]
  calc
    1 = ∏ i ∈ (Finset.range (d + 1)).erase 0, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num) ?_
  intro i hi
  have hi_ne : i ≠ 0 := (Finset.mem_erase.mp hi).1
  have hi_le : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
  have hp : 0 < node 0 - node i := sub_pos.mpr (hdesc 0 i (Nat.pos_of_ne_zero hi_ne) hi_le)
  rw [← div_eq_inv_mul]
  exact (one_le_div hp).mpr (by linarith)

-- The pinned cache does not contain a built Chebyshev module. The defining recurrence
-- below supplies the needed degree and trigonometric identities in the checked file.
def cheb : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => C 2 * X * cheb (n + 1) - cheb n

theorem cheb_degree (n : ℕ) : (cheb n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more n h0 h1 =>
    rw [cheb]
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · apply (Polynomial.natDegree_mul_le).trans
      have h2 : (C (2 : ℝ) * X).natDegree ≤ 1 := by
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      omega
    · omega

theorem cheb_cos (n : ℕ) (x : ℝ) : (cheb n).eval (Real.cos x) = Real.cos ((n : ℝ) * x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more n h0 h1 =>
    rw [cheb]
    simp only [eval_sub, eval_mul, eval_C, eval_X, h0, h1]
    have hs := Real.cos_add ((n + 1 : ℕ) * x) x
    have ht := Real.cos_sub ((n + 1 : ℕ) * x) x
    push_cast at hs ht ⊢
    have hsarg : ((n : ℝ) + 1) * x + x = ((n : ℝ) + 2) * x := by ring
    have htarg : ((n : ℝ) + 1) * x - x = (n : ℝ) * x := by ring
    rw [hsarg] at hs
    rw [htarg] at ht
    nlinarith

def angle (d j : ℕ) : ℝ := (j : ℝ) * Real.pi / d

def node (d j : ℕ) : ℝ := Real.cos (angle d j)

theorem angle_mem (d j : ℕ) (hd : 0 < d) (hj : j ≤ d) : angle d j ∈ Set.Icc 0 Real.pi := by
  constructor
  · unfold angle
    positivity
  · unfold angle
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    apply (div_le_iff₀ hd').mpr
    have hj' : (j : ℝ) ≤ d := by exact_mod_cast hj
    nlinarith [mul_le_mul_of_nonneg_right hj' Real.pi_pos.le]

theorem node_desc (d : ℕ) (hd : 0 < d) (i k : ℕ) (hik : i < k) (hk : k ≤ d) :
    node d k < node d i := by
  apply Real.strictAntiOn_cos (angle_mem d i hd (hik.le.trans hk)) (angle_mem d k hd hk)
  unfold angle
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hik' : (i : ℝ) < k := by exact_mod_cast hik
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hik' Real.pi_pos) hd'

theorem node_inj (d : ℕ) (hd : 0 < d) : Set.InjOn (node d) (Set.Iic d) := by
  intro i hi k hk heq
  rcases lt_trichotomy i k with h | h | h
  · exact False.elim ((node_desc d hd i k h hk).ne heq.symm)
  · exact h
  · exact False.elim ((node_desc d hd k i h hi).ne heq)

theorem node_range (d j : ℕ) : -1 ≤ node d j ∧ node d j ≤ 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

theorem node_zero (d : ℕ) : node d 0 = 1 := by simp [node, angle]

theorem cheb_node (d j : ℕ) (hd : 0 < d) :
    (cheb d).eval (node d j) = (-1 : ℝ) ^ j := by
  rw [node, cheb_cos]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have harg : (d : ℝ) * angle d j = j * Real.pi := by
    unfold angle
    field_simp
  rw [harg]
  simpa using (Real.cos_add_nat_mul_pi 0 j)

theorem abs_sum (d : ℕ) (hd : 0 < d) (y : ℝ) (hy : 1 < y) :
    ∑ j ∈ Finset.range (d + 1), |coef d (node d) y j| = (cheb d).eval y := by
  have hrep := reproduction d (node d) (node_inj d hd) (cheb d) (cheb_degree d) y
  rw [← hrep]
  apply Finset.sum_congr rfl
  intro j hj
  rw [cheb_node d j hd]
  exact coef_sign d (node d) y j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    (node_desc d hd) (fun i _ => (node_range d i).2.trans_lt hy)

theorem sum_coef (d : ℕ) (hd : 0 < d) (y : ℝ) :
    ∑ j ∈ Finset.range (d + 1), coef d (node d) y j = 1 := by
  simpa using reproduction d (node d) (node_inj d hd) 1 (by simp) y

-- The small-shift estimate needs only the polynomial recurrence: the consecutive
-- increments increase by 4*s times the current value. This avoids exponential
-- estimates and gives the same constant as the hyperbolic-cosine proof.
def chebValue (n : ℕ) (s : ℝ) : ℝ := (cheb n).eval (1 + 2 * s)

theorem value_recurrence (n : ℕ) (s : ℝ) :
    chebValue (n + 2) s - chebValue (n + 1) s =
      chebValue (n + 1) s - chebValue n s + 4 * s * chebValue (n + 1) s := by
  unfold chebValue
  rw [cheb]
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  ring

theorem value_bound_step (n : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hsmall : ((n : ℝ) + 1) ^ 2 * s ≤ 1 / 4) :
    chebValue (n + 1) s ≤ 1 + 4 * ((n : ℝ) + 1) ^ 2 * s ∧
    chebValue (n + 1) s - chebValue n s ≤ (8 * (n : ℝ) + 2) * s := by
  induction n with
  | zero =>
    simp [chebValue, cheb]
    linarith
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) := by positivity
    have hsmall' : ((n : ℝ) + 1) ^ 2 * s ≤ 1 / 4 := by
      apply le_trans _ hsmall
      push_cast
      apply mul_le_mul_of_nonneg_right _ hs
      nlinarith
    obtain ⟨hbound, hdiff⟩ := ih hsmall'
    have htwo : chebValue (n + 1) s ≤ 2 := by linarith
    have hinc : 4 * s * chebValue (n + 1) s ≤ 4 * s * 2 :=
      mul_le_mul_of_nonneg_left htwo (by positivity)
    have hnextdiff : chebValue (n + 2) s - chebValue (n + 1) s ≤
        (8 * ((n : ℝ) + 1) + 2) * s := by
      rw [value_recurrence]
      calc
        _ ≤ (8 * (n : ℝ) + 2) * s + 4 * s * 2 := add_le_add hdiff hinc
        _ = _ := by ring
    push_cast
    constructor
    · calc
        chebValue (n + 2) s ≤ chebValue (n + 1) s + (8 * ((n : ℝ) + 1) + 2) * s := by linarith
        _ ≤ (1 + 4 * ((n : ℝ) + 1) ^ 2 * s) + (8 * ((n : ℝ) + 1) + 2) * s :=
          add_le_add_right hbound _
        _ ≤ _ := by nlinarith
    · exact hnextdiff

theorem value_bound (d : ℕ) (s : ℝ) (hs : 0 ≤ s) (hd : 0 < d)
    (hsmall : (d : ℝ) ^ 2 * s ≤ 1 / 4) : chebValue d s ≤ 1 + 4 * (d : ℝ) ^ 2 * s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  push_cast at hsmall ⊢
  exact (value_bound_step n s hs hsmall).1

-- The affine image of the Chebyshev nodes lies in [-1,0], with node zero at 0.
def scaledNode (d j : ℕ) : ℝ := (node d j - 1) / 2

theorem scaled_range (d j : ℕ) : -1 ≤ scaledNode d j ∧ scaledNode d j ≤ 0 := by
  obtain ⟨hlo, hhi⟩ := node_range d j
  unfold scaledNode
  constructor <;> linarith

theorem scaled_zero (d : ℕ) : scaledNode d 0 = 0 := by simp [scaledNode, node_zero]

theorem scaled_moment (d : ℕ) (hd : 0 < d) (s : ℝ) (q : ℕ) (hq : q ≤ d) :
    ∑ j ∈ Finset.range (d + 1), coef d (node d) (1 + 2*s) j * scaledNode d j ^ q = s ^ q := by
  let polynomial : ℝ[X] := ((X - C 1) * C (1 / 2)) ^ q
  have hdegree : polynomial.natDegree ≤ d := by
    apply (Polynomial.natDegree_pow_le).trans
    have hbase : ((X - C (1 : ℝ)) * C (1 / 2)).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_X_sub_C_le _)
    calc
      _ ≤ q * 1 := Nat.mul_le_mul_left _ hbase
      _ ≤ d := by simpa using hq
  have heval (x : ℝ) : polynomial.eval x = ((x - 1) / 2) ^ q := by
    simp only [polynomial, eval_pow, eval_mul, eval_sub, eval_X, eval_C]
    congr 1
    ring
  have h := reproduction d (node d) (node_inj d hd) polynomial hdegree (1 + 2*s)
  simp_rw [heval] at h
  have he : (1 + 2*s - 1) / 2 = s := by ring
  rw [he] at h
  exact h

def weightPositive (c : ℝ) : ℝ := (|c| + c) / 2

def weightNegative (c : ℝ) : ℝ := (|c| - c) / 2

theorem positive_nonneg (c : ℝ) : 0 ≤ weightPositive c := by
  unfold weightPositive
  linarith [neg_abs_le c]

theorem negative_nonneg (c : ℝ) : 0 ≤ weightNegative c := by
  unfold weightNegative
  linarith [le_abs_self c]

theorem weight_difference (c : ℝ) : weightPositive c - weightNegative c = c := by
  unfold weightPositive weightNegative
  ring

theorem positive_mass (d : ℕ) (hd : 0 < d) (s : ℝ) (hs : 0 < s) :
    ∑ j ∈ Finset.range (d + 1), weightPositive (coef d (node d) (1+2*s) j) =
      (chebValue d s + 1) / 2 := by
  unfold weightPositive chebValue
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [abs_sum d hd _ (by linarith), sum_coef d hd]

theorem negative_mass (d : ℕ) (hd : 0 < d) (s : ℝ) (hs : 0 < s) :
    ∑ j ∈ Finset.range (d + 1), weightNegative (coef d (node d) (1+2*s) j) =
      (chebValue d s + 1) / 2 - 1 := by
  unfold weightNegative chebValue
  simp only [← Finset.sum_div, Finset.sum_sub_distrib]
  rw [abs_sum d hd _ (by linarith), sum_coef d hd]
  ring

theorem normalizer_ge_one (d : ℕ) (hd : 0 < d) (s : ℝ) (hs : 0 < s) :
    1 ≤ (chebValue d s + 1) / 2 := by
  rw [← sub_nonneg, ← negative_mass d hd s hs]
  exact Finset.sum_nonneg (fun j _ => negative_nonneg _)

end
end Match

open Match

-- The two finite discrete distributions are weights on the d+1 scaled nodes, with
-- a separate atom at s on the second side. The bound on 1-atom controls bad labels.
def matchedMoments : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (s : ℝ), 0 < s → (d : ℝ)^2*s ≤ 1/4 →
    ∃ (first second : ℕ → ℝ) (atom : ℝ),
      (∀ j ≤ d, -1 ≤ scaledNode d j ∧ scaledNode d j ≤ 0) ∧
      scaledNode d 0 = 0 ∧
      (∀ j ≤ d, 0 < j → scaledNode d j < 0) ∧
      (∀ j ≤ d, first j = weightPositive (coef d (node d) (1+2*s) j) / ((chebValue d s+1)/2) ∧
        second j = weightNegative (coef d (node d) (1+2*s) j) / ((chebValue d s+1)/2)) ∧
      (∀ j ≤ d, 0 ≤ first j ∧ 0 ≤ second j) ∧
      atom = 1 / ((chebValue d s + 1) / 2) ∧
      0 < atom ∧ atom ≤ 1 ∧
      (∑ j ∈ Finset.range (d + 1), first j) = 1 ∧
      (∑ j ∈ Finset.range (d + 1), second j) + atom = 1 ∧
      atom ≤ first 0 ∧
      1 - atom ≤ 2 * (d : ℝ)^2 * s ∧
      1 - first 0 ≤ 2 * (d : ℝ)^2 * s ∧
      (∀ q ≤ d, (∑ j ∈ Finset.range (d + 1), first j * scaledNode d j ^ q) =
        (∑ j ∈ Finset.range (d + 1), second j * scaledNode d j ^ q) + atom * s ^ q)

theorem checkedMoments : matchedMoments := by
  intro d hd s hs hsmall
  let c (j : ℕ) := coef d (node d) (1 + 2*s) j
  let P := (chebValue d s + 1) / 2
  have hP : 1 ≤ P := normalizer_ge_one d hd s hs
  have hPpos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hPne : P ≠ 0 := ne_of_gt hPpos
  let first (j : ℕ) := weightPositive (c j) / P
  let second (j : ℕ) := weightNegative (c j) / P
  let atom := 1 / P
  have hatom : 0 < atom := one_div_pos.mpr hPpos
  have hatom_le : atom ≤ 1 := (div_le_one hPpos).mpr hP
  have hsumPos : ∑ j ∈ Finset.range (d + 1), first j = 1 := by
    simp only [first, ← Finset.sum_div, c, positive_mass, hd, hs]
    change P / P = 1
    exact div_self hPne
  have hsumNeg : (∑ j ∈ Finset.range (d + 1), second j) + atom = 1 := by
    simp only [second, ← Finset.sum_div, c, negative_mass, hd, hs, atom]
    change (P - 1) / P + 1 / P = 1
    field_simp
    ring
  have hfirst : atom ≤ first 0 := by
    apply div_le_div_of_nonneg_right _ hPpos.le
    have hc : 1 ≤ c 0 := by
      apply coef_first d (node d) _ (node_desc d hd)
      rw [node_zero]
      linarith
    unfold weightPositive
    rw [abs_of_pos (zero_lt_one.trans_le hc)]
    linarith
  have hbad : 1 - atom ≤ 2 * (d : ℝ)^2*s := by
    have hval := value_bound d s hs.le hd hsmall
    have hsub : 1 - atom = (P - 1) / P := by
      change 1 - 1/P = (P-1)/P
      field_simp
    rw [hsub]
    apply le_trans (div_le_self (by linarith : 0 ≤ P - 1) hP)
    change (chebValue d s + 1) / 2 - 1 ≤ _
    linarith
  have hstrict : ∀ j ≤ d, 0 < j → scaledNode d j < 0 := by
    intro j hj hpos
    have h := node_desc d hd 0 j hpos hj
    rw [node_zero] at h
    unfold scaledNode
    linarith
  refine ⟨first, second, atom, (fun j _ => scaled_range d j), scaled_zero d, hstrict,
    (fun _ _ => ⟨rfl, rfl⟩), (fun j _ => ⟨div_nonneg (positive_nonneg (c j)) hPpos.le,
      div_nonneg (negative_nonneg (c j)) hPpos.le⟩), rfl, hatom, hatom_le,
    hsumPos, hsumNeg, hfirst, hbad, (by linarith), ?_⟩
  intro q hq
  have hmoment := scaled_moment d hd s q hq
  have hdiff : (∑ j ∈ Finset.range (d + 1), weightPositive (c j) * scaledNode d j ^ q) -
      (∑ j ∈ Finset.range (d + 1), weightNegative (c j) * scaledNode d j ^ q) = s ^ q := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul, weight_difference]
    exact hmoment
  simp only [first, second, atom, div_mul_eq_mul_div, ← Finset.sum_div, one_mul]
  field_simp
  linarith

-- After matching first moments, the second nominal gap is at least the upward
-- shift. The atom itself contributes zero gap to the second distribution.
def matchedMomentGap : Prop :=
  ∀ (d : ℕ) (s : ℝ) (first second : ℕ → ℝ) (atom : ℝ),
    (∀ j ≤ d, 0 ≤ first j) →
    (∑ j ∈ Finset.range (d + 1), second j) + atom = 1 →
    (∑ j ∈ Finset.range (d + 1), first j * scaledNode d j) =
      (∑ j ∈ Finset.range (d + 1), second j * scaledNode d j) + atom*s →
    s ≤ ∑ j ∈ Finset.range (d + 1), second j * (s - scaledNode d j)

theorem checkedMomentGap : matchedMomentGap := by
  intro d s first second atom hpos hsum hm
  have hnonpos : ∑ j ∈ Finset.range (d + 1), first j * scaledNode d j ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    exact mul_nonpos_of_nonneg_of_nonpos (hpos j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      (scaled_range d j).2
  have hsum' : (∑ j ∈ Finset.range (d + 1), second j) = 1 - atom := by linarith
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum']
  nlinarith

-- This transfer covers any positive physical shift radius a used by a logged arm.
def rescaledMoments : Prop :=
  ∀ (d : ℕ) (s a : ℝ) (first second : ℕ → ℝ) (atom : ℝ),
    0 < a →
    (∀ q ≤ d, (∑ j ∈ Finset.range (d + 1), first j * scaledNode d j ^ q) =
      (∑ j ∈ Finset.range (d + 1), second j * scaledNode d j ^ q) + atom * s ^ q) →
    (∀ j ≤ d, -a ≤ a * scaledNode d j ∧ a * scaledNode d j ≤ 0) ∧
    (∀ q ≤ d, (∑ j ∈ Finset.range (d + 1), first j * (a * scaledNode d j) ^ q) =
      (∑ j ∈ Finset.range (d + 1), second j * (a * scaledNode d j) ^ q) + atom * (a * s) ^ q)

theorem checkedRescaledMoments : rescaledMoments := by
  intro d s a first second atom ha hm
  constructor
  · intro j _
    obtain ⟨hlo, hhi⟩ := scaled_range d j
    constructor
    · calc
        -a = a * (-1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlo ha.le
    · exact mul_nonpos_of_nonneg_of_nonpos ha.le hhi
  · intro q hq
    have scale (weights : ℕ → ℝ) :
        (∑ j ∈ Finset.range (d + 1), weights j * (a * scaledNode d j)^q) =
          a^q * (∑ j ∈ Finset.range (d + 1), weights j * scaledNode d j^q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow]
      ring
    rw [scale first, scale second, hm q hq, mul_pow]
    ring

end FrontierRL.Offline

namespace FrontierRL.Offline

open scoped BigOperators

namespace Likelihood

noncomputable section

-- Signed coefficients represent the difference of two finite probability measures on
-- their combined atom list; positive and negative entries may have duplicate locations.
def moment {ι : Type*} (points : Finset ι) (weight location : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ points, weight i * location i ^ j

def kernel {ι : Type*} (points : Finset ι) (weight location : ι → ℝ) (N : ℝ) : ℝ :=
  ∑ i ∈ points, ∑ k ∈ points, weight i * weight k * Real.exp (N * location i * location k)

def term {ι : Type*} (points : Finset ι) (weight location : ι → ℝ) (N : ℝ) (j : ℕ) : ℝ :=
  N ^ j / (j.factorial : ℝ) * moment points weight location j ^ 2

theorem exp_hasSum (x : ℝ) : HasSum (fun j : ℕ => x ^ j / (j.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ x

theorem exp_absolute (x : ℝ) : Summable (fun j : ℕ => |x ^ j / (j.factorial : ℝ)|) := by
  have h := (exp_hasSum |x|).summable
  convert h using 1
  ext j
  rw [abs_div, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ (j.factorial : ℝ) by positivity)]

theorem expand_term {ι : Type*} (points : Finset ι) (weight location : ι → ℝ) (N : ℝ) (j : ℕ) :
    (∑ i ∈ points, ∑ k ∈ points,
      weight i * weight k * ((N * location i * location k) ^ j / (j.factorial : ℝ))) =
      term points weight location N j := by
  unfold term moment
  rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [mul_pow]
  ring

theorem kernel_hasSum {ι : Type*} (points : Finset ι) (weight location : ι → ℝ) (N : ℝ) :
    HasSum (term points weight location N) (kernel points weight location N) := by
  have hex : HasSum (fun j : ℕ => ∑ i ∈ points, ∑ k ∈ points,
      weight i * weight k * ((N * location i * location k) ^ j / (j.factorial : ℝ)))
      (kernel points weight location N) := by
    unfold kernel
    apply hasSum_sum
    intro i _
    apply hasSum_sum
    intro k _
    exact (exp_hasSum (N * location i * location k)).mul_left (weight i * weight k)
  convert hex using 1
  ext j
  exact (expand_term points weight location N j).symm

theorem moment_bound {ι : Type*} (points : Finset ι) (weight location : ι → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (hsupport : ∀ i ∈ points, |location i| ≤ a)
    (hmass : (∑ i ∈ points, |weight i|) ≤ 2) (j : ℕ) :
    |moment points weight location j| ≤ 2 * a ^ j := by
  unfold moment
  calc
    |∑ i ∈ points, weight i * location i ^ j| ≤ ∑ i ∈ points, |weight i * location i ^ j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ points, |weight i| * a ^ j := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hsupport i hi) _) (abs_nonneg _)
    _ = (∑ i ∈ points, |weight i|) * a^j := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass (pow_nonneg ha _)

theorem term_nonneg {ι : Type*} (points : Finset ι) (weight location : ι → ℝ) (N : ℝ)
    (hN : 0 ≤ N) (j : ℕ) : 0 ≤ term points weight location N j := by
  unfold term
  positivity

theorem term_factorial_bound {ι : Type*} (points : Finset ι) (weight location : ι → ℝ) (N a : ℝ)
    (hN : 0 ≤ N) (ha : 0 ≤ a) (hsupport : ∀ i ∈ points, |location i| ≤ a)
    (hmass : (∑ i ∈ points, |weight i|) ≤ 2) (j : ℕ) :
    term points weight location N j ≤ 4 * ((N * a ^ 2) ^ j / (j.factorial : ℝ)) := by
  have hm := moment_bound points weight location a ha hsupport hmass j
  have hm2 : moment points weight location j ^ 2 ≤ 4 * (a ^ j) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (moment points weight location j)) hm 2
    rw [sq_abs] at h
    nlinarith
  unfold term
  calc
    _ ≤ (N ^ j / (j.factorial : ℝ)) * (4 * (a ^ j) ^ 2) :=
      mul_le_mul_of_nonneg_left hm2 (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring

theorem term_bound {ι : Type*} (points : Finset ι) (weight location : ι → ℝ) (N a : ℝ)
    (hN : 0 ≤ N) (ha : 0 ≤ a) (hsupport : ∀ i ∈ points, |location i| ≤ a)
    (hmass : (∑ i ∈ points, |weight i|) ≤ 2) (j : ℕ) :
    term points weight location N j ≤ 4 * (N * a ^ 2) ^ j := by
  have hfac : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  exact (term_factorial_bound points weight location N a hN ha hsupport hmass j).trans
    (mul_le_mul_of_nonneg_left (div_le_self (by positivity) hfac) (by norm_num))

theorem kernel_tail_eq {ι : Type*} (points : Finset ι) (weight location : ι → ℝ)
    (N : ℝ) (d : ℕ) (hmatch : ∀ j ≤ d, moment points weight location j = 0) :
    kernel points weight location N = ∑' j : ℕ, term points weight location N (j + (d + 1)) := by
  have hsum := kernel_hasSum points weight location N
  have hsplit := hsum.summable.sum_add_tsum_nat_add (d + 1)
  rw [hsum.tsum_eq] at hsplit
  have hz : ∑ j ∈ Finset.range (d + 1), term points weight location N j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    unfold term
    rw [hmatch j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    simp
  rw [hz, zero_add] at hsplit
  exact hsplit.symm

theorem scaled_tsum_bound (f g : ℕ → ℝ) (hf : Summable f) (hg : Summable g)
    (h : ∀ j, f j ≤ 4*g j) : (∑' j, f j) ≤ 4 * ∑' j, g j := by
  calc
    _ ≤ ∑' j, 4*g j := Summable.tsum_le_tsum h hf (hg.mul_left 4)
    _ = _ := hg.tsum_mul_left 4

def factorialTail (r : ℝ) (d : ℕ) : ℝ :=
  ∑' j : ℕ, r ^ (j + (d + 1)) / ((j + (d + 1)).factorial : ℝ)

theorem kernel_factorial_tail {ι : Type*} (points : Finset ι) (weight location : ι → ℝ)
    (N a : ℝ) (d : ℕ) (hN : 0 ≤ N) (ha : 0 ≤ a)
    (hsupport : ∀ i ∈ points, |location i| ≤ a) (hmass : (∑ i ∈ points, |weight i|) ≤ 2)
    (hmatch : ∀ j ≤ d, moment points weight location j = 0) :
    kernel points weight location N ≤ 4 * factorialTail (N*a^2) d := by
  let f (j : ℕ) : ℝ := term points weight location N (j + (d+1))
  let g (j : ℕ) : ℝ := (N * a ^ 2) ^ (j + (d + 1)) / ((j + (d + 1)).factorial : ℝ)
  have ht : Summable f := by
    change Summable (fun j => term points weight location N (j+(d+1)))
    exact (summable_nat_add_iff (f := term points weight location N) (d+1)).mpr
      (kernel_hasSum points weight location N).summable
  have hg : Summable g := by
    change Summable (fun j : ℕ => (N*a^2)^(j+(d+1)) / ((j+(d+1)).factorial : ℝ))
    exact (summable_nat_add_iff (f := fun j : ℕ => (N*a^2)^j / (j.factorial : ℝ)) (d+1)).mpr
      (exp_hasSum (N*a^2)).summable
  have heq : kernel points weight location N = ∑' j, f j := by
    change kernel points weight location N = ∑' j : ℕ, term points weight location N (j+(d+1))
    exact kernel_tail_eq points weight location N d hmatch
  have hpoint (j : ℕ) : f j ≤ 4*g j := by
    change term points weight location N (j+(d+1)) ≤ 4*((N*a^2)^(j+(d+1)) / ((j+(d+1)).factorial : ℝ))
    exact term_factorial_bound points weight location N a hN ha hsupport hmass (j+(d+1))
  change kernel points weight location N ≤ 4 * ∑' j, g j
  rw [heq]
  exact scaled_tsum_bound f g ht hg hpoint

theorem kernel_tail {ι : Type*} (points : Finset ι) (weight location : ι → ℝ)
    (N a : ℝ) (d : ℕ) (hN : 0 ≤ N) (ha : 0 ≤ a) (hsmall : N * a ^ 2 < 1)
    (hsupport : ∀ i ∈ points, |location i| ≤ a) (hmass : (∑ i ∈ points, |weight i|) ≤ 2)
    (hmatch : ∀ j ≤ d, moment points weight location j = 0) :
    kernel points weight location N ≤ 4 * (N * a ^ 2) ^ (d + 1) / (1 - N * a ^ 2) := by
  let r := N * a^2
  have hr : 0 ≤ r := by positivity
  have hsum := kernel_hasSum points weight location N
  have hcut := kernel_tail_eq points weight location N d hmatch
  rw [hcut]
  have ht : Summable (fun j : ℕ => term points weight location N (j + (d+1))) :=
    (summable_nat_add_iff (d+1)).mpr hsum.summable
  have hg : Summable (fun j : ℕ => 4 * r ^ (d+1) * r ^ j) :=
    (summable_geometric_of_lt_one hr hsmall).mul_left _
  calc
    _ ≤ ∑' j : ℕ, 4 * r ^ (d+1) * r ^ j := by
      apply Summable.tsum_le_tsum _ ht hg
      intro j
      have h := term_bound points weight location N a hN ha hsupport hmass (j + (d+1))
      change term points weight location N (j + (d+1)) ≤ 4 * r^(j+(d+1)) at h
      rw [pow_add] at h
      linarith
    _ = _ := by
      rw [(summable_geometric_of_lt_one hr hsmall).tsum_mul_left,
        tsum_geometric_of_lt_one hr hsmall]
      exact (div_eq_mul_inv _ _).symm

end
end Likelihood
end FrontierRL.Offline

namespace FrontierRL.Offline

open scoped BigOperators
open MeasureTheory

namespace Likelihood

noncomputable section

-- The scalar statistic is the sum of the N centered rewards conditional on the log's actions.
def gaussianMGF {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N : ℝ) (statistic : Ω → ℝ) : Prop :=
  ∀ t : ℝ, Integrable (fun x => Real.exp (t * statistic x)) μ ∧
    (∫ x, Real.exp (t * statistic x) ∂μ) = Real.exp (N * t ^ 2 / 2)

def likelihood {Ω : Type*} (N u : ℝ) (statistic : Ω → ℝ) (x : Ω) : ℝ :=
  Real.exp (u * statistic x - N * u ^ 2 / 2)

def difference {ι Ω : Type*} (points : Finset ι) (weight location : ι → ℝ)
    (N : ℝ) (statistic : Ω → ℝ) (x : Ω) : ℝ :=
  ∑ i ∈ points, weight i * likelihood N (location i) statistic x

theorem likelihood_zero {Ω : Type*} (N : ℝ) (statistic : Ω → ℝ) (x : Ω) :
    likelihood N 0 statistic x = 1 := by simp [likelihood]

theorem likelihood_product {Ω : Type*} (N u v : ℝ) (statistic : Ω → ℝ) (x : Ω) :
    likelihood N u statistic x * likelihood N v statistic x =
      Real.exp (-N * (u ^ 2 + v ^ 2) / 2) * Real.exp ((u+v) * statistic x) := by
  unfold likelihood
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem likelihood_product_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N u v : ℝ) (statistic : Ω → ℝ) (hmgf : gaussianMGF μ N statistic) :
    Integrable (fun x => likelihood N u statistic x * likelihood N v statistic x) μ := by
  simp_rw [likelihood_product]
  exact (hmgf (u+v)).1.const_mul _

theorem likelihood_product_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N u v : ℝ) (statistic : Ω → ℝ) (hmgf : gaussianMGF μ N statistic) :
    (∫ x, likelihood N u statistic x * likelihood N v statistic x ∂μ) = Real.exp (N * u * v) := by
  simp_rw [likelihood_product, integral_const_mul, (hmgf (u+v)).2]
  rw [← Real.exp_add]
  congr 1
  ring

theorem likelihood_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N u : ℝ) (statistic : Ω → ℝ) (hmgf : gaussianMGF μ N statistic) :
    Integrable (likelihood N u statistic) μ := by
  have h := likelihood_product_integrable μ N u 0 statistic hmgf
  simpa only [likelihood_zero, mul_one] using h

theorem likelihood_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N u : ℝ) (statistic : Ω → ℝ) (hmgf : gaussianMGF μ N statistic) :
    (∫ x, likelihood N u statistic x ∂μ) = 1 := by
  simpa only [likelihood_zero, mul_one, mul_zero, Real.exp_zero] using
    likelihood_product_integral μ N u 0 statistic hmgf

theorem difference_integrable {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (points : Finset ι) (weight location : ι → ℝ) (N : ℝ) (statistic : Ω → ℝ)
    (hmgf : gaussianMGF μ N statistic) : Integrable (difference points weight location N statistic) μ := by
  unfold difference
  apply integrable_finset_sum
  intro i _
  exact (likelihood_integrable μ N (location i) statistic hmgf).const_mul _

theorem difference_integral {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (points : Finset ι) (weight location : ι → ℝ) (N : ℝ) (statistic : Ω → ℝ)
    (hmgf : gaussianMGF μ N statistic) :
    (∫ x, difference points weight location N statistic x ∂μ) = ∑ i ∈ points, weight i := by
  unfold difference
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul, likelihood_integral μ N _ statistic hmgf, mul_one]
  · intro i _
    exact (likelihood_integrable μ N (location i) statistic hmgf).const_mul _

theorem difference_square {ι Ω : Type*} (points : Finset ι) (weight location : ι → ℝ)
    (N : ℝ) (statistic : Ω → ℝ) (x : Ω) :
    difference points weight location N statistic x ^ 2 =
      ∑ i ∈ points, ∑ k ∈ points, weight i * weight k *
        (likelihood N (location i) statistic x * likelihood N (location k) statistic x) := by
  unfold difference
  rw [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem difference_square_integrable {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (points : Finset ι) (weight location : ι → ℝ) (N : ℝ) (statistic : Ω → ℝ)
    (hmgf : gaussianMGF μ N statistic) :
    Integrable (fun x => difference points weight location N statistic x ^ 2) μ := by
  simp_rw [difference_square]
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro k _
  exact (likelihood_product_integrable μ N (location i) (location k) statistic hmgf).const_mul _

theorem difference_square_integral {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (points : Finset ι) (weight location : ι → ℝ) (N : ℝ) (statistic : Ω → ℝ)
    (hmgf : gaussianMGF μ N statistic) :
    (∫ x, difference points weight location N statistic x ^ 2 ∂μ) = kernel points weight location N := by
  simp_rw [difference_square]
  unfold kernel
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum]
    · simp_rw [integral_const_mul, likelihood_product_integral μ N _ _ statistic hmgf]
    · intro k _
      exact (likelihood_product_integrable μ N (location i) (location k) statistic hmgf).const_mul _
  · intro i _
    apply integrable_finset_sum
    intro k _
    exact (likelihood_product_integrable μ N (location i) (location k) statistic hmgf).const_mul _

-- Cauchy-Schwarz for a real integrable f with square integrable under a probability.
-- Derive it directly from nonnegativity of the integral of the squared centered value.
theorem l1_sq_le_l2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Integrable f μ) (hsq : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, |f x| ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let m := ∫ x, |f x| ∂μ
  have hfa : Integrable (fun x => |f x|) μ := hf.abs
  have hlin : Integrable (fun x => 2*m*|f x|) μ := hfa.const_mul _
  have hident (x : Ω) : (|f x|-m)^2 = f x ^ 2 - 2*m*|f x| + m^2 := by
    rw [← sq_abs (f x)]
    ring
  have hnonneg : 0 ≤ ∫ x, (|f x|-m)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  simp_rw [hident] at hnonneg
  have hsub : Integrable (fun x => f x ^ 2 - 2*m*|f x|) μ := hsq.sub hlin
  rw [integral_add hsub (integrable_const (m^2)), integral_sub hsq hlin,
    integral_const_mul, integral_const] at hnonneg
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hnonneg
  change 0 ≤ (∫ x, f x ^ 2 ∂μ) - 2*m*m + m^2 at hnonneg
  change m ^ 2 ≤ _
  nlinarith

theorem event_le_half_l1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (hf : Integrable f μ) (hmasszero : ∫ x, f x ∂μ = 0)
    (event : Set Ω) (he : MeasurableSet event) :
    |∫ x in event, f x ∂μ| ≤ (∫ x, |f x| ∂μ) / 2 := by
  have hsplit := integral_add_compl he hf
  rw [hmasszero] at hsplit
  have hop : (∫ x in eventᶜ, f x ∂μ) = -(∫ x in event, f x ∂μ) := by linarith
  have ha := abs_integral_le_integral_abs (μ := μ.restrict event) (f := f)
  have hb := abs_integral_le_integral_abs (μ := μ.restrict eventᶜ) (f := f)
  rw [hop, abs_neg] at hb
  have hsum := integral_add_compl he hf.abs
  linarith

end
end Likelihood
end FrontierRL.Offline
namespace FrontierRL.Offline

open scoped BigOperators
open MeasureTheory
open Likelihood

noncomputable section

-- The likelihood calculation is applicable for a probability law with the stated
-- centered Gaussian MGF and integrability; no independence of atom draws is needed
-- beyond the finite product of the two coefficient sums used in its proof.
def mixtureL2Expansion : Prop :=
  ∀ {ι Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (points : Finset ι)
    (weight location : ι → ℝ) (N : ℝ) (statistic : Ω → ℝ),
    gaussianMGF μ N statistic →
    HasSum (term points weight location N) (∫ x, difference points weight location N statistic x ^ 2 ∂μ)

theorem checkedMixtureL2Expansion : mixtureL2Expansion := by
  intro ι Ω _ μ points weight location N statistic hmgf
  rw [difference_square_integral μ points weight location N statistic hmgf]
  exact kernel_hasSum points weight location N

-- Both the factorial tail and its simpler geometric estimate hold for signed atom
-- weights with total absolute mass at most two and vanishing moments through d.
def mixtureTailBound : Prop :=
  ∀ {ι Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (points : Finset ι)
    (weight location : ι → ℝ) (N a : ℝ) (d : ℕ) (statistic : Ω → ℝ),
    gaussianMGF μ N statistic → 0 ≤ N → 0 ≤ a → N*a^2 < 1 →
    (∀ i ∈ points, |location i| ≤ a) → (∑ i ∈ points, |weight i|) ≤ 2 →
    (∀ j ≤ d, moment points weight location j = 0) →
    (∫ x, difference points weight location N statistic x ^ 2 ∂μ) =
      (∑' j : ℕ, term points weight location N (j + (d+1))) ∧
    (∫ x, difference points weight location N statistic x ^ 2 ∂μ) ≤
      4 * factorialTail (N*a^2) d ∧
    (∫ x, difference points weight location N statistic x ^ 2 ∂μ) ≤
      4 * (N*a^2)^(d+1) / (1-N*a^2)

theorem checkedMixtureTailBound : mixtureTailBound := by
  intro ι Ω _ μ points weight location N a d statistic hmgf hN ha hsmall hsupport hmass hmatch
  simp only [difference_square_integral μ points weight location N statistic hmgf]
  exact ⟨kernel_tail_eq points weight location N d hmatch,
    kernel_factorial_tail points weight location N a d hN ha hsupport hmass hmatch,
    kernel_tail points weight location N a d hN ha hsmall hsupport hmass hmatch⟩

namespace Likelihood

theorem geometric_quarter_bound (r : ℝ) (d : ℕ) (hr : 0 ≤ r) (hsmall : r ≤ 1/4) :
    4 * r^(d+1) / (1-r) ≤ (4/3 : ℝ) * (1/4 : ℝ)^d := by
  apply (div_le_iff₀ (show 0 < 1-r by linarith)).mpr
  calc
    4*r^(d+1) ≤ 4*(1/4 : ℝ)^(d+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hsmall _) (by norm_num)
    _ = (4/3 : ℝ) * (1/4 : ℝ)^d * (3/4 : ℝ) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem half_l1_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Integrable f μ) (hsq : Integrable (fun x => f x^2) μ)
    (d : ℕ) (hbound : (∫ x, f x^2 ∂μ) ≤ (4/3 : ℝ) * (1/4 : ℝ)^d) :
    (∫ x, |f x| ∂μ) / 2 < (1/2 : ℝ)^d := by
  let m := ∫ x, |f x| ∂μ
  let t := (1/2 : ℝ)^d
  have ht : 0 < t := by positivity
  have htsq : t^2 = (1/4 : ℝ)^d := by
    unfold t
    rw [← pow_mul, mul_comm d 2, pow_mul]
    norm_num
  have hmsq : m^2 ≤ (4/3 : ℝ)*t^2 := by
    rw [htsq]
    exact (l1_sq_le_l2 μ f hf hsq).trans hbound
  by_contra hnot
  push_neg at hnot
  change t ≤ m/2 at hnot
  have hpow : t^2 ≤ (m/2)^2 := pow_le_pow_left₀ ht.le hnot 2
  nlinarith [sq_pos_of_pos ht]

-- A common finite list may contain atoms from either or both of two priors.
-- Its two normalized nonnegative weights give actual signed density differences.
def twoPriorMomentMatch {ι : Type*} (points : Finset ι) (first second location : ι → ℝ) (d : ℕ) : Prop :=
  (∀ i ∈ points, 0 ≤ first i ∧ 0 ≤ second i) ∧
  (∑ i ∈ points, first i) = 1 ∧ (∑ i ∈ points, second i) = 1 ∧
  (∀ j ≤ d, moment points first location j = moment points second location j)

theorem signed_mass_bound {ι : Type*} (points : Finset ι) (first second location : ι → ℝ) (d : ℕ)
    (hprior : twoPriorMomentMatch points first second location d) :
    (∑ i ∈ points, |first i - second i|) ≤ 2 := by
  obtain ⟨hpos, hfirst, hsecond, _⟩ := hprior
  calc
    _ ≤ ∑ i ∈ points, (first i + second i) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨h₁, h₂⟩ := hpos i hi
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = 2 := by rw [Finset.sum_add_distrib, hfirst, hsecond]; norm_num

theorem signed_moments_zero {ι : Type*} (points : Finset ι) (first second location : ι → ℝ) (d : ℕ)
    (hprior : twoPriorMomentMatch points first second location d) :
    ∀ j ≤ d, moment points (fun i => first i - second i) location j = 0 := by
  intro j hj
  unfold moment
  simp only [sub_mul, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (hprior.2.2.2 j hj)

theorem signed_difference_eq {ι Ω : Type*} (points : Finset ι) (first second location : ι → ℝ)
    (N : ℝ) (statistic : Ω → ℝ) (x : Ω) :
    difference points (fun i => first i - second i) location N statistic x =
      difference points first location N statistic x - difference points second location N statistic x := by
  simp [difference, sub_mul, Finset.sum_sub_distrib]

end Likelihood

-- The event discrepancy is the difference of the two mixture masses on each
-- measurable event. The bound holds uniformly, and hence bounds total variation.
def matchedMixtureTV : Prop :=
  ∀ {ι Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (points : Finset ι) (first second location : ι → ℝ) (N a : ℝ) (d : ℕ) (statistic : Ω → ℝ),
    gaussianMGF μ N statistic → 0 ≤ N → 0 ≤ a → N*a^2 ≤ 1/4 →
    (∀ i ∈ points, |location i| ≤ a) → twoPriorMomentMatch points first second location d →
    (∫ x, |difference points first location N statistic x - difference points second location N statistic x| ∂μ) / 2 < (1/2 : ℝ)^d ∧
    (∀ event : Set Ω, MeasurableSet event →
      |(∫ x in event, difference points first location N statistic x ∂μ) -
        (∫ x in event, difference points second location N statistic x ∂μ)| < (1/2 : ℝ)^d)

theorem checkedMatchedMixtureTV : matchedMixtureTV := by
  intro ι Ω _ μ _ points first second location N a d statistic hmgf hN ha hsmall hsupport hprior
  let w (i : ι) := first i - second i
  let f := difference points w location N statistic
  have hf : Integrable f μ := difference_integrable μ points w location N statistic hmgf
  have hsq : Integrable (fun x => f x^2) μ := difference_square_integrable μ points w location N statistic hmgf
  have hmass := signed_mass_bound points first second location d hprior
  have hmatch := signed_moments_zero points first second location d hprior
  have hbound : (∫ x, f x^2 ∂μ) ≤ (4/3 : ℝ) * (1/4 : ℝ)^d := by
    rw [difference_square_integral μ points w location N statistic hmgf]
    exact (kernel_tail points w location N a d hN ha (by linarith) hsupport hmass hmatch).trans
      (geometric_quarter_bound (N*a^2) d (by positivity) hsmall)
  have hl1 := half_l1_bound μ f hf hsq d hbound
  have hdiff (x : Ω) : f x = difference points first location N statistic x -
      difference points second location N statistic x :=
    signed_difference_eq points first second location N statistic x
  constructor
  · simpa only [hdiff] using hl1
  · intro event he
    have hz : ∫ x, f x ∂μ = 0 := by
      rw [difference_integral μ points w location N statistic hmgf]
      have h := hmatch 0 (Nat.zero_le d)
      simpa only [moment, pow_zero, mul_one] using h
    have h := (event_le_half_l1 μ f hf hz event he).trans_lt hl1
    have hfirst := difference_integrable μ points first location N statistic hmgf
    have hsecond := difference_integrable μ points second location N statistic hmgf
    simp only [hdiff] at h
    rw [integral_sub hfirst.integrableOn hsecond.integrableOn] at h
    exact h

end
end FrontierRL.Offline

namespace FrontierRL.Offline

open MeasureTheory
open scoped BigOperators
open Likelihood

noncomputable section

-- The normalizer c may be supplied without needing the closed form Gaussian integral.
-- Its only statistical requirements are positivity, integrability and unit integral.
def centeredGaussianDensity (N c x : ℝ) : ℝ := c * Real.exp (-x^2/(2*N))

def centeredGaussianReference (N c : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (centeredGaussianDensity N c x))

theorem density_complete_square (N c t x : ℝ) (hN : 0 < N) :
    centeredGaussianDensity N c x * Real.exp (t*x) =
      Real.exp (N*t^2/2) * centeredGaussianDensity N c (x-N*t) := by
  unfold centeredGaussianDensity
  have hsq : -x^2/(2*N) + t*x = N*t^2/2 + (-(x-N*t)^2/(2*N)) := by
    field_simp [ne_of_gt hN]
    ring
  rw [mul_assoc, ← Real.exp_add, hsq, Real.exp_add]
  exact mul_left_comm _ _ _

def normalizedGaussianDensityMGF : Prop :=
  ∀ (N c : ℝ), 0 < N → 0 ≤ c → Integrable (centeredGaussianDensity N c) volume →
    (∫ x : ℝ, centeredGaussianDensity N c x) = 1 →
    IsProbabilityMeasure (centeredGaussianReference N c) ∧
      gaussianMGF (centeredGaussianReference N c) N id

theorem checkedNormalizedGaussianDensityMGF : normalizedGaussianDensityMGF := by
  intro N c hN hc hint hnorm
  constructor
  · constructor
    unfold centeredGaussianReference
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · rw [hnorm]
      norm_num
    · exact ae_of_all _ (fun _ => mul_nonneg hc (Real.exp_pos _).le)
  intro t
  let density := centeredGaussianDensity N c
  let weight (x : ℝ) := ENNReal.ofReal (density x)
  have hcont : Continuous density := by
    unfold density centeredGaussianDensity
    exact continuous_const.mul (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const _))
  have hmeas : Measurable weight := hcont.measurable.ennreal_ofReal
  have hfinite : ∀ᵐ x ∂(volume : Measure ℝ), weight x < ⊤ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have hreal (x : ℝ) : (weight x).toReal = density x := by
    unfold weight density centeredGaussianDensity
    rw [ENNReal.toReal_ofReal (mul_nonneg hc (Real.exp_pos _).le)]
  have htrans := measurePreserving_add_right (volume : Measure ℝ) (-(N*t))
  have hshift : Integrable (fun x : ℝ => density (x-N*t)) volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using htrans.integrable_comp_of_integrable hint
  have hshiftInt : (∫ x : ℝ, density (x-N*t)) = 1 := by
    have h := htrans.integral_comp (measurableEmbedding_addRight (-(N*t))) density
    have hnorm' : (∫ x : ℝ, density x) = 1 := hnorm
    rw [← hnorm']
    simpa only [sub_eq_add_neg] using h
  have hpoint (x : ℝ) : (weight x).toReal • Real.exp (t*x) =
      Real.exp (N*t^2/2) * density (x-N*t) := by
    rw [hreal, smul_eq_mul]
    exact density_complete_square N c t x hN
  constructor
  · change Integrable (fun x : ℝ => Real.exp (t*x)) (volume.withDensity weight)
    rw [integrable_withDensity_iff_integrable_smul' hmeas hfinite]
    simp_rw [hpoint]
    exact hshift.const_mul _
  · change (∫ x : ℝ, Real.exp (t*x) ∂volume.withDensity weight) = Real.exp (N*t^2/2)
    rw [integral_withDensity_eq_integral_toReal_smul hmeas hfinite]
    simp_rw [hpoint, integral_const_mul, hshiftInt, mul_one]

-- The likelihood for one standard-variance Gaussian observation is its exact
-- shifted-density ratio in the form used by the finite mixture calculation.
theorem density_shift_product (c u x : ℝ) :
    centeredGaussianDensity 1 c (x-u) =
      centeredGaussianDensity 1 c x * likelihood 1 u id x := by
  unfold centeredGaussianDensity likelihood
  simp only [mul_one, one_mul, id_eq]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

-- Conditional on a count, the product of individual likelihoods is the scalar
-- likelihood of the sum statistic, with variance scale equal to the count.
theorem repeatedLikelihoodProduct {ι : Type*} (samples : Finset ι) (u : ℝ) (reward : ι → ℝ) :
    (∏ i ∈ samples, likelihood 1 u reward i) =
      likelihood (samples.card : ℝ) u (fun _ : Unit => ∑ i ∈ samples, reward i) () := by
  unfold likelihood
  rw [← Real.exp_sum]
  congr 1
  simp only [one_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  ring

end
end FrontierRL.Offline

namespace FrontierRL.Offline

open MeasureTheory
open scoped BigOperators ENNReal

namespace Telescope

noncomputable section

-- Unit-width magnitude bands provide an elementary geometric envelope for
-- Gaussian tails, with no need to evaluate the Gaussian normalizing integral.
def magnitudeBand (k : ℕ) : Set ℝ := {x : ℝ | (k : ℝ) ≤ |x| ∧ |x| < (k : ℝ)+1}

theorem magnitudeBand_measurable (k : ℕ) : MeasurableSet (magnitudeBand k) := by
  exact (measurableSet_le measurable_const continuous_id.abs.measurable).inter
    (measurableSet_lt continuous_id.abs.measurable measurable_const)

theorem magnitudeBand_volume (k : ℕ) : volume (magnitudeBand k) ≤ 2 := by
  have hsub : magnitudeBand k ⊆ Set.Icc (k : ℝ) ((k : ℝ)+1) ∪ Set.Icc (-((k : ℝ)+1)) (-(k : ℝ)) := by
    intro x hx
    obtain ⟨hlo,hhi⟩ := hx
    by_cases hp : 0 ≤ x
    · left
      rw [abs_of_nonneg hp] at hlo hhi
      exact ⟨hlo, hhi.le⟩
    · right
      rw [abs_of_neg (lt_of_not_ge hp)] at hlo hhi
      exact ⟨by linarith, by linarith⟩
  calc
    _ ≤ volume (Set.Icc (k : ℝ) ((k : ℝ)+1) ∪ Set.Icc (-((k : ℝ)+1)) (-(k : ℝ))) := measure_mono hsub
    _ ≤ volume (Set.Icc (k : ℝ) ((k : ℝ)+1)) + volume (Set.Icc (-((k : ℝ)+1)) (-(k : ℝ))) :=
      measure_union_le _ _
    _ = _ := by
      rw [Real.volume_Icc, Real.volume_Icc]
      have h₁ : (k : ℝ)+1-(k : ℝ)=1 := by ring
      have h₂ : -(k : ℝ) - (-((k : ℝ)+1))=1 := by ring
      rw [h₁,h₂]
      norm_num

theorem band_square_lower (k : ℕ) (x : ℝ) (hx : x ∈ magnitudeBand k) : (k : ℝ) ≤ x^2 := by
  have hlo : (k : ℝ) ≤ |x| := hx.1
  have hsq : (k : ℝ)^2 ≤ x^2 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _ : (0:ℝ) ≤ (k:ℝ)) hlo 2
    simpa only [sq_abs] using h
  rcases Nat.eq_zero_or_pos k with hk | hk
  · simp [hk, sq_nonneg]
  · have hpos : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hh : (k : ℝ) ≤ (k : ℝ)^2 := by nlinarith
    exact hh.trans hsq

theorem gaussianKernel_integrable (N : ℝ) (hN : 0 < N) :
    Integrable (fun x : ℝ => Real.exp (-x^2/(2*N))) volume := by
  let f (x : ℝ) := Real.exp (-x^2/(2*N))
  let c (k : ℕ) := Real.exp (-(k : ℝ)/(2*N))
  let upper (k : ℕ) (x : ℝ) : ℝ≥0∞ := (magnitudeBand k).indicator (fun _ => ENNReal.ofReal (c k)) x
  have hcont : Continuous f := Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const _)
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _ => Real.exp_nonneg _))]
  have hd (x : ℝ) : ENNReal.ofReal (f x) ≤ ∑' k, upper k x := by
    let k := Nat.floor |x|
    have hk : x ∈ magnitudeBand k := ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
    have hb : f x ≤ c k := by
      apply Real.exp_le_exp_of_le
      exact div_le_div_of_nonneg_right (neg_le_neg (band_square_lower k x hk)) (by positivity)
    calc
      _ ≤ upper k x := by
        unfold upper
        rw [Set.indicator_of_mem hk]
        exact ENNReal.ofReal_le_ofReal hb
      _ ≤ _ := ENNReal.le_tsum k
  have hmeas (k : ℕ) : AEMeasurable (upper k) (volume : Measure ℝ) :=
    (measurable_const.indicator (magnitudeBand_measurable k)).aemeasurable
  have hupper (k : ℕ) : (∫⁻ x, upper k x ∂(volume : Measure ℝ)) ≤ ENNReal.ofReal (2*c k) := by
    have hc : 0 ≤ c k := Real.exp_nonneg _
    calc
      _ = ENNReal.ofReal (c k) * volume (magnitudeBand k) := lintegral_indicator_const (magnitudeBand_measurable k) _
      _ ≤ ENNReal.ofReal (c k) * 2 := mul_le_mul_left' (magnitudeBand_volume k) _
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]; norm_num; ring
  have hgeom : Summable (fun k : ℕ => 2*c k) := by
    let r := Real.exp (-(1:ℝ)/(2*N))
    have hr : 0 ≤ r := Real.exp_nonneg _
    have hr' : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
    have hs := (summable_geometric_of_lt_one hr hr').mul_left 2
    convert hs using 1
    ext k
    unfold c r
    rw [← Real.exp_nat_mul]
    congr 2
    ring
  calc
    (∫⁻ x, ENNReal.ofReal (f x) ∂(volume : Measure ℝ)) ≤ ∫⁻ x, ∑' k, upper k x ∂(volume : Measure ℝ) := lintegral_mono hd
    _ = ∑' k, ∫⁻ x, upper k x ∂(volume : Measure ℝ) := lintegral_tsum hmeas
    _ ≤ ∑' k, ENNReal.ofReal (2*c k) := ENNReal.tsum_le_tsum hupper
    _ < ⊤ := hgeom.tsum_ofReal_lt_top

end
end Telescope

open Telescope Likelihood

-- A positive finite normalizer exists at every strictly positive variance, and
-- the resulting normalized Gaussian reference is a probability with exact MGF.
def normalizedGaussianExists : Prop :=
  ∀ N : ℝ, 0 < N → ∃ c : ℝ, 0 < c ∧ Integrable (centeredGaussianDensity N c) volume ∧
    (∫ x : ℝ, centeredGaussianDensity N c x) = 1 ∧
    IsProbabilityMeasure (centeredGaussianReference N c) ∧ gaussianMGF (centeredGaussianReference N c) N id

theorem checkedNormalizedGaussianExists : normalizedGaussianExists := by
  intro N hN
  let f (x : ℝ) := Real.exp (-x^2/(2*N))
  have hfi : Integrable f volume := gaussianKernel_integrable N hN
  let Z := ∫ x, f x
  have hZ : 0 < Z := integral_exp_pos hfi
  let c := 1/Z
  have hc : 0 < c := one_div_pos.mpr hZ
  have hint : Integrable (centeredGaussianDensity N c) volume := hfi.const_mul c
  have hnorm : (∫ x : ℝ, centeredGaussianDensity N c x) = 1 := by
    unfold centeredGaussianDensity
    rw [integral_const_mul]
    change c*Z = 1
    unfold c
    exact one_div_mul_cancel (ne_of_gt hZ)
  exact ⟨c,hc,hint,hnorm,checkedNormalizedGaussianDensityMGF N c hN hc.le hint hnorm⟩

end FrontierRL.Offline

namespace FrontierRL.Offline
namespace Upper

open Finset
noncomputable section

variable {G I : Type}

def weight (z : ℝ) : ℝ := max 1 (Real.sqrt z)

theorem weight_ge_one (z : ℝ) : 1 ≤ weight z := le_max_left _ _

theorem weight_pos (z : ℝ) : 0 < weight z :=
  lt_of_lt_of_le zero_lt_one (weight_ge_one z)

def demand (groupsArms : G → Finset I) (z : G → ℝ) (t : ℝ) (g : G) : ℝ :=
  ((groupsArms g).card : ℝ) * min 1 (t * weight (z g))

def active (groups : Finset G) (groupsArms : G → Finset I) (z : G → ℝ)
    (t : ℝ) : Finset G := by
  classical
  exact groups.filter (fun g => 1 ≤ z g * ((groupsArms g).card : ℝ) * t ^ 2)

def totalDemand (groups : Finset G) (groupsArms : G → Finset I) (z : G → ℝ)
    (t : ℝ) : ℝ :=
  ∑ g ∈ active groups groupsArms z t, demand groupsArms z t g

def feasible (groups : Finset G) (groupsArms : G → Finset I) (z : G → ℝ)
    (K : ℝ) (t : ℝ) : Prop :=
  0 < t ∧ t ≤ 1 ∧ totalDemand groups groupsArms z t ≤ K ∧
    (∀ g ∈ groups, demand groupsArms z t g ≤ K)

def rate (groups : Finset G) (groupsArms : G → Finset I) (z : G → ℝ)
    (K : ℝ) : ℝ :=
  sSup {t | feasible groups groupsArms z K t}

theorem demand_mono (groupsArms : G → Finset I) (z : G → ℝ) (g : G)
    (t r : ℝ) (h : t ≤ r) : demand groupsArms z t g ≤ demand groupsArms z r g := by
  unfold demand
  exact mul_le_mul_of_nonneg_left
    (min_le_min_left _ (mul_le_mul_of_nonneg_right h (weight_pos _).le))
    (Nat.cast_nonneg _)

theorem active_mono (groups : Finset G) (groupsArms : G → Finset I) (z : G → ℝ)
    (t r : ℝ) (ht : 0 ≤ t) (htr : t ≤ r) (hz : ∀ g ∈ groups, 0 ≤ z g) :
    active groups groupsArms z t ⊆ active groups groupsArms z r := by
  classical
  intro g hg
  have hm : g ∈ groups ∧ 1 ≤ z g * ((groupsArms g).card : ℝ) * t ^ 2 := by
    simpa [active] using hg
  have hsq := (sq_le_sq₀ ht (ht.trans htr)).2 htr
  have hmul := mul_le_mul_of_nonneg_left hsq
    (mul_nonneg (hz g hm.1) (Nat.cast_nonneg (α := ℝ) (groupsArms g).card))
  have hnew := And.intro hm.1 (hm.2.trans hmul)
  simpa [active] using hnew

theorem totalDemand_mono (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (t r : ℝ) (ht : 0 ≤ t) (htr : t ≤ r)
    (hz : ∀ g ∈ groups, 0 ≤ z g) :
    totalDemand groups groupsArms z t ≤ totalDemand groups groupsArms z r := by
  unfold totalDemand
  calc
    ∑ g ∈ active groups groupsArms z t, demand groupsArms z t g
        ≤ ∑ g ∈ active groups groupsArms z t, demand groupsArms z r g := by
      apply Finset.sum_le_sum
      intro g _
      exact demand_mono groupsArms z g t r htr
    _ ≤ ∑ g ∈ active groups groupsArms z r, demand groupsArms z r g := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (active_mono groups groupsArms z t r ht htr hz)
      intro g _ _
      unfold demand
      exact mul_nonneg (Nat.cast_nonneg _)
        (le_min zero_le_one (mul_nonneg (ht.trans htr) (weight_pos _).le))

def confidenceBudget (A n : ℝ) : ℝ := 1 / (100 * A * (n + 1)) ^ 3

theorem confidenceBudget_le_witness (A n : ℝ) (hA : 1 ≤ A) (hn : 1 ≤ n) :
    confidenceBudget A n ≤ 1 / (4 * A * (1 + Real.sqrt n)) := by
  have hApos : 0 < A := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hsqrt : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr
    ⟨hn0, by nlinarith [mul_nonneg hn0 (sub_nonneg.mpr hn)]⟩
  let q := 100 * A * (n + 1)
  have hq1 : 1 ≤ q := by
    dsimp [q]
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hn)]
  have hqpos : 0 < q := by linarith
  have hq2 : 1 ≤ q ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hq1 hqpos.le
    nlinarith
  have hqCube : q ≤ q ^ 3 := by
    calc
      q = q * 1 := by ring
      _ ≤ q * q ^ 2 := mul_le_mul_of_nonneg_left hq2 hqpos.le
      _ = q ^ 3 := by ring
  have hsmall : 4 * A * (1 + Real.sqrt n) ≤ q := by
    dsimp [q]
    have h := mul_le_mul_of_nonneg_left hsqrt hApos.le
    nlinarith [mul_nonneg hApos.le hn0]
  change 1 / q ^ 3 ≤ 1 / (4 * A * (1 + Real.sqrt n))
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  simpa using hsmall.trans hqCube

theorem rate_bddAbove (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (K : ℝ) :
    BddAbove {t | feasible groups groupsArms z K t} :=
  ⟨1, fun _ ht => ht.2.1⟩

theorem feasible_small (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (A n K : ℝ) (hA : 1 ≤ A) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hM : ∀ g ∈ groups, ((groupsArms g).card : ℝ) ≤ A)
    (hz : ∀ g ∈ groups, 0 ≤ z g ∧ z g ≤ n)
    (hmass : ∀ g ∈ groups, z g * ((groupsArms g).card : ℝ) ≤ n) :
    feasible groups groupsArms z K (1 / (4 * A * (1 + Real.sqrt n))) := by
  classical
  let t : ℝ := 1 / (4 * A * (1 + Real.sqrt n))
  have hsqrt : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hsquare : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt (by linarith)
  have hapos : 0 < A := by linarith
  have hdenom : 0 < 4 * A * (1 + Real.sqrt n) := by positivity
  have ht : 0 < t := one_div_pos.mpr hdenom
  have hdenomLower : 1 ≤ 4 * A * (1 + Real.sqrt n) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) hsqrt]
  have ht1 : t ≤ 1 := (div_le_one hdenom).2 hdenomLower
  have htweight : t * (1 + Real.sqrt n) = 1 / (4 * A) := by
    dsimp [t]
    field_simp
  have hweight : ∀ g ∈ groups, weight (z g) ≤ 1 + Real.sqrt n := by
    intro g hg
    unfold weight
    apply max_le
    · linarith
    · linarith [Real.sqrt_le_sqrt (hz g hg).2]
  have hactive : active groups groupsArms z t = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro g hg
    have hm : g ∈ groups ∧ 1 ≤ z g * ((groupsArms g).card : ℝ) * t ^ 2 := by
      simpa [active] using hg
    have hnt : n * t ^ 2 < 1 := by
      have hleft : Real.sqrt n * t < 1 := by
        have hsmall : 1 / (4 * A) ≤ (1 : ℝ) / 4 := by
          apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
          linarith
        nlinarith
      have hnon : 0 ≤ Real.sqrt n * t := mul_nonneg hsqrt ht.le
      have hsq : (Real.sqrt n * t) ^ 2 < (1 : ℝ) ^ 2 :=
        (sq_lt_sq₀ hnon (by norm_num)).2 hleft
      calc
        n * t ^ 2 = (Real.sqrt n) ^ 2 * t ^ 2 := congrArg (fun v => v * t ^ 2) hsquare.symm
        _ = (Real.sqrt n * t) ^ 2 := by ring
        _ < 1 := by simpa using hsq
    exact (not_lt_of_ge hm.2)
      ((mul_le_mul_of_nonneg_right (hmass g hm.1) (sq_nonneg t)).trans_lt hnt)
  change feasible groups groupsArms z K t
  refine ⟨ht, ht1, ?_, ?_⟩
  · simp [totalDemand, hactive]
    linarith
  · intro g hg
    have hcard : 0 ≤ ((groupsArms g).card : ℝ) := by positivity
    calc
      demand groupsArms z t g
          ≤ ((groupsArms g).card : ℝ) * (t * weight (z g)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hcard
      _ ≤ A * (t * (1 + Real.sqrt n)) := by
        exact mul_le_mul (hM g hg) (mul_le_mul_of_nonneg_left (hweight g hg) ht.le)
          (mul_nonneg ht.le (weight_pos _).le) hapos.le
      _ = 1 / 4 := by rw [htweight]; field_simp
      _ ≤ K := by linarith

theorem rate_range (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (K t₀ : ℝ) (h : feasible groups groupsArms z K t₀) :
    0 < rate groups groupsArms z K ∧ rate groups groupsArms z K ≤ 1 := by
  have hmem : t₀ ∈ {t | feasible groups groupsArms z K t} := h
  have hle : t₀ ≤ rate groups groupsArms z K :=
    le_csSup (rate_bddAbove groups groupsArms z K) hmem
  constructor
  · exact h.1.trans_le hle
  · apply csSup_le ⟨t₀, hmem⟩
    intro t ht
    exact ht.2.1

theorem failure_at_double (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (K : ℝ)
    (hpositive : 0 < rate groups groupsArms z K)
    (hsmall : rate groups groupsArms z K < 1 / 4) :
    (∃ g ∈ groups, K < demand groupsArms z (2 * rate groups groupsArms z K) g) ∨
      K < totalDemand groups groupsArms z (2 * rate groups groupsArms z K) := by
  classical
  let t := 2 * rate groups groupsArms z K
  change (∃ g ∈ groups, K < demand groupsArms z t g) ∨
    K < totalDemand groups groupsArms z t
  by_cases hex : ∃ g ∈ groups, K < demand groupsArms z t g
  · exact Or.inl hex
  · right
    by_contra htotal
    have hfeasible : feasible groups groupsArms z K t := by
      refine ⟨?_, ?_, le_of_not_gt htotal, ?_⟩
      · dsimp [t]; linarith
      · dsimp [t]; linarith
      · intro g hg
        exact le_of_not_gt (fun h => hex ⟨g, hg, h⟩)
    have hle : t ≤ rate groups groupsArms z K :=
      le_csSup (rate_bddAbove groups groupsArms z K) hfeasible
    dsimp [t] at hle
    linarith

def radius (ell z : ℝ) : ℝ := min 1 (12 * ell / weight z)

theorem radius_nonneg (ell z : ℝ) (h : 0 ≤ ell) : 0 ≤ radius ell z :=
  le_min zero_le_one (div_nonneg (mul_nonneg (by norm_num) h) (weight_pos z).le)

def screen (arms : Finset I) (estimate : I → ℝ) (u : ℝ) : Finset I := by
  classical
  exact arms.filter (fun i => ∀ j ∈ arms, estimate j ≤ estimate i + 2 * u)

theorem mem_screen (arms : Finset I) (estimate : I → ℝ) (u : ℝ) (i : I) :
    i ∈ screen arms estimate u ↔
      i ∈ arms ∧ ∀ j ∈ arms, estimate j ≤ estimate i + 2 * u := by
  classical
  simp [screen]

theorem screen_subset (arms : Finset I) (estimate : I → ℝ) (u : ℝ) :
    screen arms estimate u ⊆ arms :=
  fun i hi => ((mem_screen arms estimate u i).mp hi).1

theorem screen_nonempty (arms : Finset I) (estimate : I → ℝ) (u : ℝ)
    (h : arms.Nonempty) (hu : 0 ≤ u) : (screen arms estimate u).Nonempty := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image arms estimate h
  refine ⟨i, (mem_screen arms estimate u i).mpr ⟨hi, ?_⟩⟩
  intro j hj
  linarith [hmax j hj]

theorem screen_optimal (arms : Finset I) (mean estimate : I → ℝ) (theta u : ℝ)
    (hmean : ∀ i ∈ arms, mean i ≤ theta)
    (hconf : ∀ i ∈ arms, |estimate i - mean i| ≤ u)
    (i : I) (hi : i ∈ arms) (hopt : mean i = theta) :
    i ∈ screen arms estimate u := by
  refine (mem_screen arms estimate u i).mpr ⟨hi, ?_⟩
  intro j hj
  have h1 := (abs_le.mp (hconf i hi)).1
  have h2 := (abs_le.mp (hconf j hj)).2
  linarith [hmean j hj]

theorem screen_gap (arms : Finset I) (mean estimate : I → ℝ) (theta u : ℝ)
    (hconf : ∀ i ∈ arms, |estimate i - mean i| ≤ u)
    (i j : I) (hopt : i ∈ arms) (heq : mean i = theta)
    (hj : j ∈ screen arms estimate u) : theta - mean j ≤ 4 * u := by
  have hm := (mem_screen arms estimate u j).mp hj
  have h1 := (abs_le.mp (hconf i hopt)).1
  have h2 := (abs_le.mp (hconf j hm.1)).2
  linarith [hm.2 i hopt]

def bad (arms : Finset I) (mean : I → ℝ) (theta : ℝ) : Finset I := by
  classical
  exact arms.filter (fun i => mean i < theta)

def good (arms : Finset I) (mean : I → ℝ) (theta : ℝ) : Finset I := by
  classical
  exact arms.filter (fun i => ¬ mean i < theta)

theorem mem_bad (arms : Finset I) (mean : I → ℝ) (theta : ℝ) (i : I) :
    i ∈ bad arms mean theta ↔ i ∈ arms ∧ mean i < theta := by
  classical
  simp [bad]

theorem mem_good (arms : Finset I) (mean : I → ℝ) (theta : ℝ) (i : I) :
    i ∈ good arms mean theta ↔ i ∈ arms ∧ ¬ mean i < theta := by
  classical
  simp [good]

theorem bad_subset (arms : Finset I) (mean : I → ℝ) (theta : ℝ) :
    bad arms mean theta ⊆ arms :=
  fun i hi => ((mem_bad arms mean theta i).mp hi).1

theorem bad_card_le (arms retained : Finset I) (mean : I → ℝ) (theta : ℝ)
    (hsub : retained ⊆ arms) :
    (bad retained mean theta).card ≤ (bad arms mean theta).card := by
  apply Finset.card_le_card
  intro i hi
  have hm := (mem_bad retained mean theta i).mp hi
  exact (mem_bad arms mean theta i).mpr ⟨hsub hm.1, hm.2⟩

theorem bad_good_card (arms : Finset I) (mean : I → ℝ) (theta : ℝ) :
    (bad arms mean theta).card + (good arms mean theta).card = arms.card := by
  classical
  unfold bad good
  exact Finset.filter_card_add_filter_neg_card_eq_card (fun i => mean i < theta)

theorem good_preserved (arms retained : Finset I) (mean : I → ℝ) (theta : ℝ)
    (hsub : retained ⊆ arms) (hmean : ∀ i ∈ arms, mean i ≤ theta)
    (hkeep : ∀ i ∈ arms, mean i = theta → i ∈ retained) :
    good retained mean theta = good arms mean theta := by
  classical
  ext i
  simp only [mem_good]
  constructor
  · exact fun h => ⟨hsub h.1, h.2⟩
  · intro h
    have heq : mean i = theta := le_antisymm (hmean i h.1) (le_of_not_gt h.2)
    exact ⟨hkeep i h.1 heq, h.2⟩

theorem retained_card_lower (arms retained : Finset I) (mean : I → ℝ) (theta : ℝ)
    (hsub : retained ⊆ arms) (hmean : ∀ i ∈ arms, mean i ≤ theta)
    (hkeep : ∀ i ∈ arms, mean i = theta → i ∈ retained) :
    (arms.card : ℝ) - ((bad arms mean theta).card : ℝ) ≤ (retained.card : ℝ) := by
  have hgood := good_preserved arms retained mean theta hsub hmean hkeep
  have h1 : ((bad arms mean theta).card : ℝ) + ((good arms mean theta).card : ℝ)
      = (arms.card : ℝ) := by exact_mod_cast bad_good_card arms mean theta
  have h2 : ((bad retained mean theta).card : ℝ) + ((good retained mean theta).card : ℝ)
      = (retained.card : ℝ) := by exact_mod_cast bad_good_card retained mean theta
  rw [hgood] at h2
  linarith [Nat.cast_nonneg (α := ℝ) (bad retained mean theta).card]

theorem bad_fraction (arms retained : Finset I) (mean : I → ℝ) (theta : ℝ)
    (hret : retained.Nonempty) (hsub : retained ⊆ arms)
    (hmean : ∀ i ∈ arms, mean i ≤ theta)
    (hkeep : ∀ i ∈ arms, mean i = theta → i ∈ retained) :
    ((bad retained mean theta).card : ℝ) / (retained.card : ℝ) ≤
      ((bad arms mean theta).card : ℝ) / (arms.card : ℝ) := by
  have hgood := good_preserved arms retained mean theta hsub hmean hkeep
  have h1 : ((bad arms mean theta).card : ℝ) + ((good arms mean theta).card : ℝ)
      = (arms.card : ℝ) := by exact_mod_cast bad_good_card arms mean theta
  have h2 : ((bad retained mean theta).card : ℝ) + ((good retained mean theta).card : ℝ)
      = (retained.card : ℝ) := by exact_mod_cast bad_good_card retained mean theta
  rw [hgood] at h2
  have hretPos : 0 < (retained.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hret
  have harmsPos : 0 < (arms.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (hret.mono hsub)
  have hbadle : ((bad retained mean theta).card : ℝ) ≤ ((bad arms mean theta).card : ℝ) :=
    by exact_mod_cast bad_card_le arms retained mean theta hsub
  apply (div_le_div_iff₀ hretPos harmsPos).2
  rw [← h1, ← h2]
  nlinarith [mul_le_mul_of_nonneg_right hbadle
    (Nat.cast_nonneg (α := ℝ) (good arms mean theta).card)]

def value (arms : Finset I) (mean : I → ℝ) : ℝ :=
  (∑ i ∈ arms, mean i) / (arms.card : ℝ)

theorem gap_eq_avg (arms : Finset I) (mean : I → ℝ) (theta : ℝ)
    (h : arms.Nonempty) :
    theta - value arms mean = (∑ i ∈ arms, (theta - mean i)) / (arms.card : ℝ) := by
  have hcard : 0 < (arms.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr h
  unfold value
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem good_exists (arms : Finset I) (mean : I → ℝ) (theta d : ℝ)
    (hmean : ∀ i ∈ arms, mean i ≤ theta)
    (hbad : ((bad arms mean theta).card : ℝ) < (arms.card : ℝ) * min 1 d) :
    ∃ i ∈ arms, mean i = theta := by
  classical
  by_contra h
  have hEq : bad arms mean theta = arms := by
    ext i
    constructor
    · exact fun hi => bad_subset arms mean theta hi
    · intro hi
      refine (mem_bad arms mean theta i).mpr ⟨hi, ?_⟩
      exact lt_of_le_of_ne (hmean i hi) fun heq => h ⟨i, hi, heq⟩
  rw [hEq] at hbad
  have hle := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) d)
    (Nat.cast_nonneg (α := ℝ) arms.card)
  linarith

theorem good_group_gap (arms : Finset I) (mean estimate : I → ℝ)
    (theta ell z t : ℝ) (hell : 0 ≤ ell)
    (harms : arms.Nonempty) (hmean : ∀ i ∈ arms, mean i ≤ theta)
    (hconf : ∀ i ∈ arms, |estimate i - mean i| ≤ radius ell z)
    (hbad : ((bad arms mean theta).card : ℝ) <
      (arms.card : ℝ) * min 1 (t * weight z)) :
    theta - value (screen arms estimate (radius ell z)) mean ≤ 48 * ell * t := by
  classical
  let u := radius ell z
  let retained := screen arms estimate u
  obtain ⟨opt, hopt, heq⟩ := good_exists arms mean theta (t * weight z) hmean hbad
  have hsub : retained ⊆ arms := screen_subset arms estimate u
  have hret : retained.Nonempty := screen_nonempty arms estimate u harms
    (radius_nonneg ell z hell)
  have hx : 0 < (retained.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hret
  have hM : 0 < (arms.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr harms
  have hkeep : ∀ i ∈ arms, mean i = theta → i ∈ retained :=
    screen_optimal arms mean estimate theta u hmean hconf
  have hFrac := bad_fraction arms retained mean theta hret hsub hmean hkeep
  have hr : 0 ≤ 48 * ell / weight z :=
    div_nonneg (mul_nonneg (by norm_num) hell) (weight_pos z).le
  have hgap : ∀ i ∈ retained, theta - mean i ≤ 48 * ell / weight z := by
    intro i hi
    have h := screen_gap arms mean estimate theta u hconf opt i hopt heq hi
    have hradius : u ≤ 12 * ell / weight z := min_le_right _ _
    calc
      theta - mean i ≤ 4 * u := h
      _ ≤ 4 * (12 * ell / weight z) := mul_le_mul_of_nonneg_left hradius (by norm_num)
      _ = 48 * ell / weight z := by ring
  have hsum : ∑ i ∈ retained, (theta - mean i) ≤
      ((bad retained mean theta).card : ℝ) * (48 * ell / weight z) := by
    calc
      ∑ i ∈ retained, (theta - mean i) = ∑ i ∈ bad retained mean theta, (theta - mean i) := by
        symm
        apply Finset.sum_subset (bad_subset retained mean theta)
        intro i hi hn
        have hnlt : ¬ mean i < theta := fun hlt =>
          hn ((mem_bad retained mean theta i).mpr ⟨hi, hlt⟩)
        have he : mean i = theta := le_antisymm (hmean i (hsub hi)) (le_of_not_gt hnlt)
        rw [he, sub_self]
      _ ≤ ∑ i ∈ bad retained mean theta, (48 * ell / weight z) := by
        apply Finset.sum_le_sum
        intro i hi
        exact hgap i (bad_subset retained mean theta hi)
      _ = _ := by simp [nsmul_eq_mul]
  have hfracBound : ((bad arms mean theta).card : ℝ) / (arms.card : ℝ) ≤
      t * weight z := by
    apply (div_le_iff₀ hM).2
    exact hbad.le.trans (by
      rw [mul_comm (t * weight z) _]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le)
  change theta - value retained mean ≤ _
  calc
    theta - value retained mean =
        (∑ i ∈ retained, (theta - mean i)) / (retained.card : ℝ) :=
      gap_eq_avg retained mean theta hret
    _ ≤ (((bad retained mean theta).card : ℝ) * (48 * ell / weight z)) /
        (retained.card : ℝ) := div_le_div_of_nonneg_right hsum hx.le
    _ = (48 * ell / weight z) *
        (((bad retained mean theta).card : ℝ) / (retained.card : ℝ)) := by ring
    _ ≤ (48 * ell / weight z) * (t * weight z) :=
      mul_le_mul_of_nonneg_left (hFrac.trans hfracBound) hr
    _ = 48 * ell * t := by field_simp [(weight_pos z).ne']

theorem validation_size (arms retained : Finset I) (mean : I → ℝ) (theta z t : ℝ)
    (hz : 0 ≤ z) (ht : 0 < t) (htsmall : t < 1 / 2)
    (harms : arms.Nonempty) (hret : retained.Nonempty) (hsub : retained ⊆ arms)
    (hmean : ∀ i ∈ arms, mean i ≤ theta)
    (hkeep : ∀ i ∈ arms, mean i = theta → i ∈ retained)
    (hbad : ((bad arms mean theta).card : ℝ) <
      (arms.card : ℝ) * min 1 (t * weight z))
    (hactive : 1 ≤ z * (arms.card : ℝ) * t ^ 2) :
    1 / 4 ≤ z * (retained.card : ℝ) * t ^ 2 := by
  by_cases hsmall : t * weight z < 1 / 2
  · have hM : 0 < (arms.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr harms
    have hb : ((bad arms mean theta).card : ℝ) < (arms.card : ℝ) / 2 := by
      calc
        ((bad arms mean theta).card : ℝ) <
          (arms.card : ℝ) * min 1 (t * weight z) := hbad
        _ ≤ (arms.card : ℝ) * (t * weight z) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
        _ < (arms.card : ℝ) * (1 / 2) := mul_lt_mul_of_pos_left hsmall hM
        _ = _ := by ring
    have hx := retained_card_lower arms retained mean theta hsub hmean hkeep
    have hxhalf : (arms.card : ℝ) / 2 ≤ (retained.card : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxhalf hz)
      (sq_nonneg t)
    nlinarith
  · have htw : 1 / 2 ≤ t * weight z := le_of_not_gt hsmall
    have hw : 1 < weight z := by
      by_contra h
      have hm := mul_le_mul_of_nonneg_left (le_of_not_gt h) ht.le
      linarith
    have hw_eq : weight z = Real.sqrt z := by
      unfold weight
      apply max_eq_right
      by_contra h
      have he : weight z = 1 := max_eq_left (le_of_not_ge h)
      linarith
    have hsq : weight z ^ 2 = z := by rw [hw_eq, Real.sq_sqrt hz]
    have hsq_tw : (1 / 2 : ℝ) ^ 2 ≤ (t * weight z) ^ 2 :=
      (sq_le_sq₀ (by norm_num) (mul_nonneg ht.le (weight_pos z).le)).2 htw
    have hz_t : 1 / 4 ≤ z * t ^ 2 := by
      calc
        1 / 4 = (1 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ (t * weight z) ^ 2 := hsq_tw
        _ = weight z ^ 2 * t ^ 2 := by ring
        _ = z * t ^ 2 := by rw [hsq]
    have hx : 1 ≤ (retained.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hret
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hz) (sq_nonneg t)
    linarith

theorem aggregate_group (groups : Finset G) (groupsArms : G → Finset I)
    (mean : I → ℝ) (theta : ℝ) (z : G → ℝ) (K t : ℝ)
    (hbudget : ∑ g ∈ groups, ((bad (groupsArms g) mean theta).card : ℝ) = K)
    (hP : K < totalDemand groups groupsArms z t) :
    ∃ g ∈ active groups groupsArms z t,
      ((bad (groupsArms g) mean theta).card : ℝ) < demand groupsArms z t g := by
  classical
  by_contra h
  have hsum : totalDemand groups groupsArms z t ≤
      ∑ g ∈ active groups groupsArms z t, ((bad (groupsArms g) mean theta).card : ℝ) := by
    unfold totalDemand
    apply Finset.sum_le_sum
    intro g hg
    exact le_of_not_gt (fun hlt => h ⟨g, hg, hlt⟩)
  have hsub : active groups groupsArms z t ⊆ groups := by
    unfold active
    exact Finset.filter_subset _ _
  have hall : (∑ g ∈ active groups groupsArms z t,
      ((bad (groupsArms g) mean theta).card : ℝ)) ≤ K := by
    rw [← hbudget]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro g _ _
    positivity
  linarith

def survivors (groupsArms : G → Finset I) (z : G → ℝ) (estimate : I → ℝ)
    (ell : ℝ) (g : G) : Finset I :=
  screen (groupsArms g) estimate (radius ell (z g))

def directGroups (groups : Finset G) (groupsArms : G → Finset I) (z : G → ℝ)
    (K t : ℝ) : Finset G := by
  classical
  exact groups.filter (fun g => K < demand groupsArms z t g)

def validationGroups (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (estimate : I → ℝ) (ell t : ℝ) : Finset G := by
  classical
  exact (active groups groupsArms z t).filter
    (fun g => 1 / 4 ≤ z g * ((survivors groupsArms z estimate ell g).card : ℝ) * t ^ 2)

def selectGroup (direct validation : Finset G) (score : G → ℝ) : Option G := by
  classical
  exact if hd : direct.Nonempty then some (Classical.choose hd) else
    if hv : validation.Nonempty then
      some (Classical.choose (Finset.exists_max_image validation score hv))
    else none

theorem select_direct (direct validation : Finset G) (score : G → ℝ)
    (hd : direct.Nonempty) :
    ∃ g ∈ direct, selectGroup direct validation score = some g := by
  classical
  refine ⟨Classical.choose hd, Classical.choose_spec hd, ?_⟩
  simp [selectGroup, hd]

theorem select_validation (direct validation : Finset G) (score : G → ℝ)
    (hd : ¬ direct.Nonempty) (hv : validation.Nonempty) :
    ∃ g ∈ validation, selectGroup direct validation score = some g ∧
      ∀ j ∈ validation, score j ≤ score g := by
  classical
  let hmax := Finset.exists_max_image validation score hv
  refine ⟨Classical.choose hmax, (Classical.choose_spec hmax).1, ?_, (Classical.choose_spec hmax).2⟩
  simp [selectGroup, hd, hv]

theorem selection_bound (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (mean estimate : I → ℝ) (score : G → ℝ)
    (theta ell K t : ℝ)
    (hell : 0 ≤ ell) (ht : 0 < t) (htsmall : t < 1 / 2)
    (harms : ∀ g ∈ groups, (groupsArms g).Nonempty)
    (hz : ∀ g ∈ groups, 0 ≤ z g)
    (hmean : ∀ g ∈ groups, ∀ i ∈ groupsArms g, mean i ≤ theta)
    (hconf : ∀ g ∈ groups, ∀ i ∈ groupsArms g,
      |estimate i - mean i| ≤ radius ell (z g))
    (hbudget : ∑ g ∈ groups, ((bad (groupsArms g) mean theta).card : ℝ) = K)
    (hfail : (∃ g ∈ groups, K < demand groupsArms z t g) ∨
      K < totalDemand groups groupsArms z t)
    (hvalidation : ∀ g ∈ validationGroups groups groupsArms z estimate ell t,
      |score g - value (survivors groupsArms z estimate ell g) mean| ≤ 16 * ell * t) :
    ∃ g ∈ groups,
      selectGroup (directGroups groups groupsArms z K t)
        (validationGroups groups groupsArms z estimate ell t) score = some g ∧
      (survivors groupsArms z estimate ell g).Nonempty ∧
      theta - value (survivors groupsArms z estimate ell g) mean ≤ 80 * ell * t := by
  classical
  let direct := directGroups groups groupsArms z K t
  let validation := validationGroups groups groupsArms z estimate ell t
  let retained := survivors groupsArms z estimate ell
  have hRet : ∀ g ∈ groups, (retained g).Nonempty := by
    intro g hg
    exact screen_nonempty (groupsArms g) estimate _ (harms g hg)
      (radius_nonneg ell (z g) hell)
  have hGap : ∀ g ∈ groups,
      ((bad (groupsArms g) mean theta).card : ℝ) < demand groupsArms z t g →
      theta - value (retained g) mean ≤ 48 * ell * t := by
    intro g hg hb
    exact good_group_gap (groupsArms g) mean estimate theta ell (z g) t hell
      (harms g hg) (hmean g hg) (hconf g hg) hb
  change ∃ g ∈ groups, selectGroup direct validation score = some g ∧
    (retained g).Nonempty ∧ theta - value (retained g) mean ≤ 80 * ell * t
  by_cases hd : direct.Nonempty
  · obtain ⟨g, hg, hselect⟩ := select_direct direct validation score hd
    have hm : g ∈ groups ∧ K < demand groupsArms z t g := by
      simpa [direct, directGroups] using hg
    have hb : ((bad (groupsArms g) mean theta).card : ℝ) ≤ K := by
      rw [← hbudget]
      exact Finset.single_le_sum (fun j _ => Nat.cast_nonneg
        (α := ℝ) (bad (groupsArms j) mean theta).card) hm.1
    have hgap := hGap g hm.1 (hb.trans_lt hm.2)
    refine ⟨g, hm.1, hselect, hRet g hm.1, ?_⟩
    nlinarith [mul_nonneg hell ht.le]
  · have hP : K < totalDemand groups groupsArms z t := by
      rcases hfail with ⟨g, hg, hgt⟩ | hP
      · exact False.elim (hd ⟨g, by
          simpa [direct, directGroups] using And.intro hg hgt⟩)
      · exact hP
    obtain ⟨g, hg, hb⟩ := aggregate_group groups groupsArms mean theta z K t hbudget hP
    have hgactive : g ∈ groups ∧ 1 ≤ z g * ((groupsArms g).card : ℝ) * t ^ 2 := by
      simpa [active] using hg
    have hgsize : (1 / 4 : ℝ) ≤ z g * ((retained g).card : ℝ) * t ^ 2 := by
      apply validation_size (groupsArms g) (retained g) mean theta (z g) t
        (hz g hgactive.1) ht htsmall (harms g hgactive.1) (hRet g hgactive.1)
        (screen_subset _ _ _) (hmean g hgactive.1)
      · exact screen_optimal _ mean estimate theta _ (hmean g hgactive.1)
          (hconf g hgactive.1)
      · exact hb
      · exact hgactive.2
    have hgvalid : g ∈ validation := by
      have hpair := And.intro hg hgsize
      simpa [validation, validationGroups, retained] using hpair
    obtain ⟨chosen, hchosen, hselect, hmax⟩ :=
      select_validation direct validation score hd ⟨g, hgvalid⟩
    have hcActive : chosen ∈ active groups groupsArms z t := by
      have hpair : chosen ∈ active groups groupsArms z t ∧
          1 / 4 ≤ z chosen * ((retained chosen).card : ℝ) * t ^ 2 := by
        simpa [validation, validationGroups, retained] using hchosen
      exact hpair.1
    have hc : chosen ∈ groups := by
      have hp : chosen ∈ groups ∧
          1 ≤ z chosen * ((groupsArms chosen).card : ℝ) * t ^ 2 := by
        simpa [active] using hcActive
      exact hp.1
    have hestChosen := (abs_le.mp (hvalidation chosen hchosen)).2
    have hestGood := (abs_le.mp (hvalidation g hgvalid)).1
    have hgap := hGap g hgactive.1 hb
    refine ⟨chosen, hc, hselect, hRet chosen hc, ?_⟩
    change score chosen - value (retained chosen) mean ≤ _ at hestChosen
    change -(16 * ell * t) ≤ score g - value (retained g) mean at hestGood
    linarith [hmax g hgvalid]

theorem rejection_weight (p z n : ℝ) (hp : 0 < p) (hn : 0 < n)
    (hz : 0 ≤ z) (hcap : z ≤ n * p) :
    0 ≤ z / (n * p) ∧ z / (n * p) ≤ 1 ∧
      p * (z / (n * p)) = z / n := by
  have hden : 0 < n * p := mul_pos hn hp
  refine ⟨div_nonneg hz hden.le, (div_le_one hden).2 hcap, ?_⟩
  field_simp

theorem acceptance_mass (arms : Finset I) (p : I → ℝ) (z n : ℝ)
    (hn : 0 < n) (hz : 0 ≤ z)
    (hp : ∀ i ∈ arms, 0 < p i) (hcap : ∀ i ∈ arms, z ≤ n * p i) :
    ∑ i ∈ arms, p i * (z / (n * p i)) = (arms.card : ℝ) * (z / n) := by
  calc
    ∑ i ∈ arms, p i * (z / (n * p i)) = ∑ i ∈ arms, z / n := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (rejection_weight (p i) z n (hp i hi) hn hz (hcap i hi)).2.2
    _ = _ := by simp [nsmul_eq_mul]

theorem accepted_arm_uniform (arms : Finset I) (p : I → ℝ)
    (z n : ℝ) (hn : 0 < n) (hz : 0 < z)
    (hp : ∀ i ∈ arms, 0 < p i) (hcap : ∀ i ∈ arms, z ≤ n * p i)
    (i : I) (hi : i ∈ arms) :
    (p i * (z / (n * p i))) /
      (∑ j ∈ arms, p j * (z / (n * p j))) = 1 / (arms.card : ℝ) := by
  rw [acceptance_mass arms p z n hn hz.le hp hcap,
    (rejection_weight (p i) z n (hp i hi) hn hz.le (hcap i hi)).2.2]
  have hcard : 0 < (arms.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
  field_simp

theorem validation_count (z x n n₂ t : ℝ)
    (hz : 0 ≤ z) (hx : 0 ≤ x) (hn : 0 < n) (hcount : n / 2 ≤ n₂)
    (ht : 0 < t) (hsize : 1 / 4 ≤ z * x * t ^ 2) :
    1 / (8 * t ^ 2) ≤ n₂ * (x * (z / n)) := by
  have ht2 : 0 < t ^ 2 := by positivity
  have hm : 1 / (4 * t ^ 2) ≤ z * x := by
    apply (div_le_iff₀ (mul_pos (by norm_num) ht2)).2
    linarith
  have hRatio : (1 / 2 : ℝ) ≤ n₂ / n :=
    (le_div_iff₀ hn).2 (by linarith)
  calc
    1 / (8 * t ^ 2) = 1 / 2 * (1 / (4 * t ^ 2)) := by
      field_simp
      norm_num
    _ ≤ 1 / 2 * (z * x) := mul_le_mul_of_nonneg_left hm (by norm_num)
    _ ≤ (n₂ / n) * (z * x) := mul_le_mul_of_nonneg_right hRatio (mul_nonneg hz hx)
    _ = n₂ * (x * (z / n)) := by ring

theorem trivial_branch (s ell : ℝ) (hell : 1 ≤ ell)
    (h : 1 / 4 ≤ s ∨ 1 / 16 ≤ 2 * s * ell) :
    1 ≤ 161 * ell * s := by
  rcases h with hs | hs
  · have hmul : s ≤ ell * s := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hell) (show 0 ≤ s by linarith)]
    linarith
  · linarith

end
end Upper

open Finset
noncomputable section

-- The exact two-test rate uses all original bins. Finite arm sets encode the actual within-bin means.
def upperBound : Prop :=
  ∀ (G I : Type) (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (mean estimate : I → ℝ) (score : G → ℝ) (A n K theta ell : ℝ),
    1 ≤ A → 1 ≤ n → 1 ≤ K → 1 ≤ ell →
    (∀ g ∈ groups, (groupsArms g).Nonempty) →
    (∀ g ∈ groups, ((groupsArms g).card : ℝ) ≤ A) →
    (∀ g ∈ groups, 0 ≤ z g ∧ z g ≤ n) →
    (∀ g ∈ groups, z g * ((groupsArms g).card : ℝ) ≤ n) →
    (∀ g ∈ groups, ∀ i ∈ groupsArms g, mean i ≤ theta) →
    (∀ g ∈ groups, ∀ i ∈ groupsArms g,
      |estimate i - mean i| ≤ Upper.radius ell (z g)) →
    (∑ g ∈ groups, ((Upper.bad (groupsArms g) mean theta).card : ℝ) = K) →
    let s := Upper.rate groups groupsArms z K
    let t := 2 * s
    0 < s ∧ s ≤ 1 ∧ Upper.confidenceBudget A n ≤ s ∧
    ((1 / 4 ≤ s ∨ 1 / 16 ≤ t * ell) → 1 ≤ 161 * ell * s) ∧
    (s < 1 / 4 →
      (∀ g ∈ Upper.validationGroups groups groupsArms z estimate ell t,
        |score g - Upper.value (Upper.survivors groupsArms z estimate ell g) mean| ≤
          16 * ell * t) →
      ∃ g ∈ groups,
        Upper.selectGroup (Upper.directGroups groups groupsArms z K t)
          (Upper.validationGroups groups groupsArms z estimate ell t) score = some g ∧
        (Upper.survivors groupsArms z estimate ell g).Nonempty ∧
        theta - Upper.value (Upper.survivors groupsArms z estimate ell g) mean ≤
          160 * ell * s)

theorem checkedUpper : upperBound := by
  intro G I groups groupsArms z mean estimate score A n K theta ell
    hA hn hK hell harms hM hz hmass hmean hconf hbudget
  let s := Upper.rate groups groupsArms z K
  let t := 2 * s
  have hwitness := Upper.feasible_small groups groupsArms z A n K hA hn hK hM hz hmass
  have hrange := Upper.rate_range groups groupsArms z K _ hwitness
  have hwitnessLower : 1 / (4 * A * (1 + Real.sqrt n)) ≤ s :=
    le_csSup (Upper.rate_bddAbove groups groupsArms z K) hwitness
  have hconfidence := (Upper.confidenceBudget_le_witness A n hA hn).trans hwitnessLower
  refine ⟨hrange.1, hrange.2, hconfidence, Upper.trivial_branch s ell hell, ?_⟩
  intro hsmall hvalidation
  have hfail := Upper.failure_at_double groups groupsArms z K hrange.1 hsmall
  have ht : 0 < t := by
    dsimp [t, s]
    linarith [hrange.1]
  have htSmall : t < 1 / 2 := by
    dsimp [t, s]
    linarith
  obtain ⟨g, hg, hselect, hret, hgap⟩ :=
    Upper.selection_bound groups groupsArms z mean estimate score theta ell K t
      (by linarith) ht htSmall harms (fun g hg => (hz g hg).1) hmean hconf
      hbudget hfail hvalidation
  refine ⟨g, hg, hselect, hret, ?_⟩
  calc
    theta - Upper.value (Upper.survivors groupsArms z estimate ell g) mean ≤
        80 * ell * t := hgap
    _ = 160 * ell * s := by dsimp [t]; ring

-- Conditional confidence accounting for a finite probability law of data and internal decisions.
def upperRiskBound : Prop :=
  ∀ (O : Type) [DecidableEq O], ∀ (outcomes failure : Finset O)
    (probability loss : O → ℝ) (s ell delta : ℝ),
    0 ≤ s → 1 ≤ ell → delta ≤ s →
    (∀ o ∈ outcomes, 0 ≤ probability o) →
    (∑ o ∈ outcomes, probability o) = 1 →
    (∑ o ∈ outcomes, if o ∈ failure then probability o else 0) ≤ delta →
    (∀ o ∈ outcomes, loss o ≤ 1) →
    (∀ o ∈ outcomes, o ∉ failure → loss o ≤ 160 * ell * s) →
    ∑ o ∈ outcomes, probability o * loss o ≤ 161 * ell * s

theorem checkedUpperRisk : upperRiskBound := by
  intro O inst outcomes failure probability loss s ell delta hs hell hdelta hp htotal
    hfail hmax hgood
  have hscale : 0 ≤ 160 * ell * s := by
    have : 0 ≤ ell := by linarith
    positivity
  have hsl : s ≤ ell * s := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hell) hs]
  calc
    ∑ o ∈ outcomes, probability o * loss o ≤
        ∑ o ∈ outcomes, (probability o * (160 * ell * s) +
          if o ∈ failure then probability o else 0) := by
      apply Finset.sum_le_sum
      intro o ho
      by_cases hmem : o ∈ failure
      · rw [if_pos hmem]
        have h1 := mul_le_mul_of_nonneg_left (hmax o ho) (hp o ho)
        have h2 := mul_nonneg (hp o ho) hscale
        linarith
      · rw [if_neg hmem, add_zero]
        exact mul_le_mul_of_nonneg_left (hgood o ho hmem) (hp o ho)
    _ = 160 * ell * s + (∑ o ∈ outcomes, if o ∈ failure then probability o else 0) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, htotal, one_mul]
    _ ≤ 161 * ell * s := by linarith

end
end FrontierRL.Offline

namespace FrontierRL.Offline

open Finset
open scoped BigOperators

namespace Hard

noncomputable def observableCost {G : Type*} (groups : Finset G)
    (size : G → ℕ) (scale weight : G → ℝ) (t : ℝ) : ℝ := by
  classical
  exact ∑ g ∈ groups, if 1 ≤ (size g : ℝ) * scale g * t ^ 2
    then (size g : ℝ) * min 1 (t * weight g) else 0

noncomputable def saturatedCount {G : Type*} (groups : Finset G)
    (size : G → ℕ) (scale weight : G → ℝ) (t : ℝ) : ℝ := by
  classical
  exact ∑ g ∈ groups, if 1 ≤ (size g : ℝ) * scale g * t ^ 2 ∧ 1 ≤ t * weight g
    then (size g : ℝ) else 0

noncomputable def moderateWeight {G : Type*} (groups : Finset G)
    (size : G → ℕ) (scale weight : G → ℝ) (t : ℝ) : ℝ := by
  classical
  exact ∑ g ∈ groups, if 1 ≤ (size g : ℝ) * scale g * t ^ 2 ∧ t * weight g < 1
    then (size g : ℝ) * weight g else 0

noncomputable def weakWeight {G : Type*} (groups : Finset G)
    (size : G → ℕ) (scale weight : G → ℝ) (t : ℝ) : ℝ := by
  classical
  exact ∑ g ∈ groups, if (size g : ℝ) * scale g * t ^ 2 < 1
    then (size g : ℝ) * weight g else 0

noncomputable def weakExposure {G : Type*} (groups : Finset G)
    (size : G → ℕ) (scale : G → ℝ) (t : ℝ) : ℝ := by
  classical
  exact ∑ g ∈ groups, if (size g : ℝ) * scale g * t ^ 2 < 1
    then (size g : ℝ) * scale g else 0

theorem weakUnsaturated (size : ℕ) (scale t : ℝ)
    (hsize : 0 < size) (hscale : 0 ≤ scale) (htOne : t ≤ 1)
    (hweak : (size : ℝ) * scale * t ^ 2 < 1) :
    t * max 1 (Real.sqrt scale) ≤ 1 := by
  by_cases hs : Real.sqrt scale ≤ 1
  · rw [max_eq_left hs, mul_one]
    exact htOne
  · rw [max_eq_right (le_of_lt (lt_of_not_ge hs))]
    by_contra h
    have hlarge : 1 < t * Real.sqrt scale := lt_of_not_ge h
    have hone : (1 : ℝ) ≤ (t * Real.sqrt scale) ^ 2 := by nlinarith
    have hcast : (1 : ℝ) ≤ (size : ℝ) := by exact_mod_cast hsize
    have hcompare := mul_le_mul_of_nonneg_right hcast (mul_nonneg hscale (sq_nonneg t))
    rw [mul_pow, Real.sq_sqrt hscale] at hone
    nlinarith

theorem groupBudgets {G : Type*} (groups : Finset G) (size : G → ℕ)
    (scale weight : G → ℝ) (t K : ℝ)
    (hsize : ∀ g ∈ groups, 0 < size g)
    (hscale : ∀ g ∈ groups, 0 ≤ scale g)
    (hweight : ∀ g ∈ groups, weight g = max 1 (Real.sqrt (scale g)))
    (ht : 0 < t) (htOne : t ≤ 1) (hK : 0 ≤ K)
    (hP : observableCost groups size scale weight t ≤ K)
    (hD : ∀ g ∈ groups, (size g : ℝ) * min 1 (t * weight g) ≤ K) :
    saturatedCount groups size scale weight t + t * moderateWeight groups size scale weight t ≤ K ∧
    t * weakWeight groups size scale weight t ≤ (groups.card : ℝ) * K ∧
    weakExposure groups size scale t ≤ (groups.card : ℝ) / t ^ 2 := by
  classical
  have hsplit : observableCost groups size scale weight t =
      saturatedCount groups size scale weight t + t * moderateWeight groups size scale weight t := by
    unfold observableCost saturatedCount moderateWeight
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    by_cases ho : 1 ≤ (size g : ℝ) * scale g * t ^ 2
    · by_cases hw : 1 ≤ t * weight g
      · simp [ho, hw, not_lt.mpr hw]
      · have hlt := lt_of_not_ge hw
        simp [ho, hw, hlt, min_eq_right hlt.le]
        ring
    · simp [ho]
  constructor
  · rwa [← hsplit]
  constructor
  · unfold weakWeight
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _g ∈ groups, K := by
        apply Finset.sum_le_sum
        intro g hg
        by_cases hw : (size g : ℝ) * scale g * t ^ 2 < 1
        · have htw : t * weight g ≤ 1 := by
            rw [hweight g hg]
            exact weakUnsaturated (size g) (scale g) t (hsize g hg) (hscale g hg) htOne hw
          rw [if_pos hw]
          calc
            t * ((size g : ℝ) * weight g) = (size g : ℝ) * min 1 (t * weight g) := by
              rw [min_eq_right htw]; ring
            _ ≤ K := hD g hg
        · simpa [hw] using hK
      _ = (groups.card : ℝ) * K := by simp
  · unfold weakExposure
    calc
      _ ≤ ∑ _g ∈ groups, (1 : ℝ) / t ^ 2 := by
        apply Finset.sum_le_sum
        intro g _
        by_cases hw : (size g : ℝ) * scale g * t ^ 2 < 1
        · rw [if_pos hw, le_div_iff₀ (sq_pos_of_pos ht)]
          exact hw.le
        · simp [hw, ht.le]
      _ = (groups.card : ℝ) / t ^ 2 := by simp [div_eq_mul_inv]

theorem weakActualExposure {G : Type*} (groups : Finset G) (size : G → ℕ)
    (scale actual extra : G → ℝ) (t : ℝ)
    (hexposure : weakExposure groups size scale t ≤ (groups.card : ℝ) / t ^ 2)
    (hactual : ∀ g ∈ groups, actual g ≤ 2 * (size g : ℝ) * scale g + extra g)
    (hextra : ∑ g ∈ groups, (if (size g : ℝ) * scale g * t ^ 2 < 1 then extra g else 0) ≤ 1) :
    (∑ g ∈ groups, if (size g : ℝ) * scale g * t ^ 2 < 1 then actual g else 0) ≤
      2 * (groups.card : ℝ) / t ^ 2 + 1 := by
  classical
  calc
    _ ≤ ∑ g ∈ groups, ((if (size g : ℝ) * scale g * t ^ 2 < 1
        then 2 * ((size g : ℝ) * scale g) else 0) +
        (if (size g : ℝ) * scale g * t ^ 2 < 1 then extra g else 0)) := by
      apply Finset.sum_le_sum
      intro g hg
      by_cases hgWeak : (size g : ℝ) * scale g * t ^ 2 < 1
      · simp only [if_pos hgWeak]
        linarith only [hactual g hg, mul_assoc (2 : ℝ) (size g : ℝ) (scale g)]
      · simp [hgWeak]
    _ = 2 * weakExposure groups size scale t +
        ∑ g ∈ groups, (if (size g : ℝ) * scale g * t ^ 2 < 1 then extra g else 0) := by
      unfold weakExposure
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      split <;> simp_all
    _ ≤ 2 * (groups.card : ℝ) / t ^ 2 + 1 := by
      calc
        _ ≤ 2 * ((groups.card : ℝ) / t ^ 2) + 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hexposure (by norm_num)) hextra
        _ = _ := by ring

theorem strongerScaleRatios (L t w d : ℝ) (hL : 0 < L) (ht : 0 ≤ t)
    (hw : 0 < w) (hd : 0 ≤ d) (hdMax : d ≤ 5 * L) :
    let rho := t / (10000000000 * L ^ 3)
    let a := 1 / (100 * w * L)
    rho / a = t * w / (100000000 * L ^ 2) ∧
    d ^ 2 * (rho / a) ≤ (25 / 100000000) * t * w := by
  dsimp only
  have hratio : (t / (10000000000 * L ^ 3)) / (1 / (100 * w * L)) =
      t * w / (100000000 * L ^ 2) := by
    field_simp
    ring
  refine ⟨hratio, ?_⟩
  rw [hratio]
  calc
    _ ≤ (5 * L) ^ 2 * (t * w / (100000000 * L ^ 2)) :=
      mul_le_mul_of_nonneg_right ((sq_le_sq₀ hd (by positivity)).mpr hdMax) (by positivity)
    _ = _ := by
      field_simp
      ring

theorem strongerBudgetArithmetic (L J K h t moderate weak : ℝ)
    (hL : 5 ≤ L) (hJ : J ≤ 4 * L) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hmoderate : 0 ≤ moderate) (hP : h + t * moderate ≤ K) (hD : t * weak ≤ J * K) :
    (50 / 100000000) * t * moderate ≤ (K - h) / 1000 ∧
    t * weak / (100000000 * L ^ 2) ≤ K / 1000 := by
  have hgap : 0 ≤ K - h := by nlinarith [mul_nonneg ht hmoderate]
  constructor
  · calc
      _ ≤ (50 / 100000000) * (K - h) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      _ ≤ (K - h) / 1000 := by linarith
  · apply (div_le_iff₀ (by positivity : 0 < 100000000 * L ^ 2)).mpr
    have hJmul := mul_le_mul_of_nonneg_right hJ hK
    have hLbig : 4 * L ≤ 100000 * L ^ 2 := by nlinarith [sq_nonneg (L - 5)]
    have hKmul := mul_le_mul_of_nonneg_right hLbig hK
    nlinarith only [hD, hJmul, hKmul]

section FinitePosterior

variable {Ω : Type*} [Fintype Ω]

noncomputable def expectation (mass : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ x, mass x * f x

theorem expectationMono (mass f g : Ω → ℝ) (hmass : ∀ x, 0 ≤ mass x)
    (hfg : ∀ x, f x ≤ g x) : expectation mass f ≤ expectation mass g := by
  unfold expectation
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x) (hmass x)

theorem expectationNonneg (mass f : Ω → ℝ) (hmass : ∀ x, 0 ≤ mass x)
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ expectation mass f := by
  unfold expectation
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hmass x) (hf x)

theorem expectationMul (mass f : Ω → ℝ) (c : ℝ) :
    expectation mass (fun x => c * f x) = c * expectation mass f := by
  unfold expectation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem expectationAdd (mass f g : Ω → ℝ) :
    expectation mass (fun x => f x + g x) = expectation mass f + expectation mass g := by
  simp [expectation, mul_add, Finset.sum_add_distrib]

theorem expectationSum {I : Type*} (mass : Ω → ℝ) (s : Finset I) (f : I → Ω → ℝ) :
    expectation mass (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expectation mass (f i) := by
  simp only [expectation, Finset.mul_sum]
  exact Finset.sum_comm

noncomputable def posterior (prior likelihood : Ω → ℝ) (x : Ω) : ℝ :=
  prior x * likelihood x / expectation prior likelihood

theorem posteriorBounds (prior likelihood : Ω → ℝ) (lo hi : ℝ)
    (hprior : ∀ x, 0 ≤ prior x) (hnorm : ∑ x, prior x = 1)
    (hlo : 0 < lo) (hhi : 0 < hi)
    (hlike : ∀ x, lo ≤ likelihood x ∧ likelihood x ≤ hi) :
    (∀ x, 0 ≤ posterior prior likelihood x) ∧ (∑ x, posterior prior likelihood x = 1) ∧
    ∀ x, lo / hi * prior x ≤ posterior prior likelihood x ∧
      posterior prior likelihood x ≤ hi / lo * prior x := by
  have hdenLo : lo ≤ expectation prior likelihood := by
    calc
      lo = expectation prior (fun _ => lo) := by simp [expectation, ← Finset.sum_mul, hnorm]
      _ ≤ expectation prior likelihood := expectationMono prior _ _ hprior fun x => (hlike x).1
  have hdenHi : expectation prior likelihood ≤ hi := by
    calc
      _ ≤ expectation prior (fun _ => hi) := expectationMono prior _ _ hprior fun x => (hlike x).2
      _ = hi := by simp [expectation, ← Finset.sum_mul, hnorm]
  have hd : 0 < expectation prior likelihood := hlo.trans_le hdenLo
  constructor
  · intro x
    exact div_nonneg (mul_nonneg (hprior x) (hlo.le.trans (hlike x).1)) hd.le
  constructor
  · unfold posterior
    rw [← Finset.sum_div]
    exact div_self hd.ne'
  · intro x
    unfold posterior
    constructor
    · rw [le_div_iff₀ hd]
      calc
        lo / hi * prior x * expectation prior likelihood ≤ lo / hi * prior x * hi :=
          mul_le_mul_of_nonneg_left hdenHi (mul_nonneg (div_nonneg hlo.le hhi.le) (hprior x))
        _ = prior x * lo := by field_simp
        _ ≤ prior x * likelihood x := mul_le_mul_of_nonneg_left (hlike x).1 (hprior x)
    · rw [div_le_iff₀ hd]
      calc
        prior x * likelihood x ≤ prior x * hi := mul_le_mul_of_nonneg_left (hlike x).2 (hprior x)
        _ = hi / lo * prior x * lo := by field_simp
        _ ≤ hi / lo * prior x * expectation prior likelihood :=
          mul_le_mul_of_nonneg_left hdenLo (mul_nonneg (div_nonneg hhi.le hlo.le) (hprior x))

theorem posteriorExpectationBounds (prior likelihood f : Ω → ℝ) (lo hi : ℝ)
    (hprior : ∀ x, 0 ≤ prior x) (hnorm : ∑ x, prior x = 1)
    (hlo : 0 < lo) (hhi : 0 < hi)
    (hlike : ∀ x, lo ≤ likelihood x ∧ likelihood x ≤ hi) (hf : ∀ x, 0 ≤ f x) :
    lo / hi * expectation prior f ≤ expectation (posterior prior likelihood) f ∧
    expectation (posterior prior likelihood) f ≤ hi / lo * expectation prior f := by
  have hb := (posteriorBounds prior likelihood lo hi hprior hnorm hlo hhi hlike).2.2
  constructor
  · rw [← expectationMul]
    unfold expectation
    apply Finset.sum_le_sum
    intro x _
    calc
      prior x * (lo / hi * f x) = lo / hi * prior x * f x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb x).1 (hf x)
  · rw [← expectationMul]
    unfold expectation
    apply Finset.sum_le_sum
    intro x _
    calc
      posterior prior likelihood x * f x ≤ hi / lo * prior x * f x :=
        mul_le_mul_of_nonneg_right (hb x).2 (hf x)
      _ = _ := by ring

noncomputable def positiveLabel (x : ℝ) : ℝ := by
  classical
  exact if 0 < x then 1 else 0

theorem positiveLabelNonneg (x : ℝ) : 0 ≤ positiveLabel x := by
  classical
  unfold positiveLabel
  split <;> norm_num

section Cardinality

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def badCount (gap : I → Ω → ℝ) (x : Ω) : ℕ := by
  classical
  exact ∑ i, if 0 < gap i x then 1 else 0

omit [Fintype Ω] [DecidableEq I] in theorem castBadCount (gap : I → Ω → ℝ) (x : Ω) :
    (badCount gap x : ℝ) = ∑ i, positiveLabel (gap i x) := by
  classical
  unfold badCount positiveLabel
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

noncomputable def budgetMass (mass : Ω → ℝ) (gap : I → Ω → ℝ) (b : ℕ) : ℝ := by
  classical
  exact expectation mass fun x => if badCount gap x ≤ b then 1 else 0

noncomputable def conditionedGap (mass : Ω → ℝ) (gap : I → Ω → ℝ) (b : ℕ) (i : I) : ℝ := by
  classical
  exact expectation mass (fun x => if badCount gap x ≤ b then gap i x else 0) / budgetMass mass gap b

theorem conditioningPreservesGap (mass : Ω → ℝ) (gap : I → Ω → ℝ) (b : ℕ) (q : ℝ)
    (hmass : ∀ x, 0 ≤ mass x) (hnorm : ∑ x, mass x = 1)
    (hgap : ∀ i x, 0 ≤ gap i x) (hb : 0 < b) (hq : q < 1)
    (hbudget : ∑ j, expectation mass (fun x => positiveLabel (gap j x)) ≤ q * b)
    (hindependent : ∀ i j : I, i ≠ j →
      expectation mass (fun x => gap i x * positiveLabel (gap j x)) =
        expectation mass (gap i) * expectation mass (fun x => positiveLabel (gap j x))) :
    0 < budgetMass mass gap b ∧ budgetMass mass gap b ≤ 1 ∧
      ∀ i, (1 - q) * expectation mass (gap i) ≤ conditionedGap mass gap b i := by
  classical
  let bad : Ω → ℝ := fun x => if badCount gap x ≤ b then 0 else 1
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hcount : expectation mass (fun x => (badCount gap x : ℝ)) ≤ q * b := by
    simp_rw [castBadCount]
    rw [expectationSum]
    exact hbudget
  have hbadBound : (b : ℝ) * expectation mass bad ≤ expectation mass (fun x => (badCount gap x : ℝ)) := by
    rw [← expectationMul]
    apply expectationMono mass _ _ hmass
    intro x
    by_cases hx : badCount gap x ≤ b
    · simp [bad, hx]
    · have hcast : (b : ℝ) ≤ badCount gap x := by exact_mod_cast (le_of_lt (lt_of_not_ge hx))
      simpa [bad, hx] using hcast
  have hbadQ : expectation mass bad ≤ q := by nlinarith
  have hpart : budgetMass mass gap b + expectation mass bad = 1 := by
    unfold budgetMass
    rw [← expectationAdd]
    unfold expectation
    calc
      _ = ∑ x, mass x := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : badCount gap x ≤ b <;> simp [bad, hx]
      _ = 1 := hnorm
  have hbadNonneg : 0 ≤ expectation mass bad := by
    apply expectationNonneg mass _ hmass
    intro x
    by_cases hx : badCount gap x ≤ b <;> simp [bad, hx]
  have hmassPos : 0 < budgetMass mass gap b := by linarith
  have hmassOne : budgetMass mass gap b ≤ 1 := by linarith
  refine ⟨hmassPos, hmassOne, ?_⟩
  intro i
  let lost : Ω → ℝ := fun x => if badCount gap x ≤ b then 0 else gap i x
  have hpointwise : ∀ x, (b : ℝ) * lost x ≤
      ∑ j ∈ Finset.univ.erase i, gap i x * positiveLabel (gap j x) := by
    intro x
    by_cases hx : badCount gap x ≤ b
    · simp only [lost, hx, if_true, mul_zero]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hgap i x) (positiveLabelNonneg (gap j x))
    · by_cases hi : 0 < gap i x
      · have hother : (b : ℝ) ≤ ∑ j ∈ Finset.univ.erase i, positiveLabel (gap j x) := by
          have hsplitNat := Finset.sum_erase_add (s := (Finset.univ : Finset I))
            (f := fun j => if 0 < gap j x then (1 : ℕ) else 0) (Finset.mem_univ i)
          have hsumNat : b ≤ ∑ j ∈ Finset.univ.erase i, if 0 < gap j x then (1 : ℕ) else 0 := by
            unfold badCount at hx
            simp only [hi, if_true] at hsplitNat
            omega
          have hcast : (b : ℝ) ≤ ((∑ j ∈ Finset.univ.erase i, if 0 < gap j x then (1 : ℕ) else 0) : ℕ) := by
            exact_mod_cast hsumNat
          push_cast at hcast
          simpa [positiveLabel] using hcast
        rw [← Finset.mul_sum]
        simp only [lost, hx, if_false]
        rw [mul_comm (b : ℝ)]
        exact mul_le_mul_of_nonneg_left hother (hgap i x)
      · have hzero : gap i x = 0 := le_antisymm (le_of_not_gt hi) (hgap i x)
        simp [lost, hx, hzero]
  have hlost : (b : ℝ) * expectation mass lost ≤
      ∑ j ∈ Finset.univ.erase i, expectation mass (fun x => gap i x * positiveLabel (gap j x)) := by
    rw [← expectationMul, ← expectationSum]
    exact expectationMono mass _ _ hmass hpointwise
  have hrest : (∑ j ∈ Finset.univ.erase i, expectation mass (fun x => positiveLabel (gap j x))) ≤ q * b := by
    calc
      _ ≤ ∑ j, expectation mass (fun x => positiveLabel (gap j x)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _)
        intro j _ _
        exact expectationNonneg mass _ hmass fun x => positiveLabelNonneg (gap j x)
      _ ≤ _ := hbudget
  have hlost' : (b : ℝ) * expectation mass lost ≤ expectation mass (gap i) * (q * b) := by
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, expectation mass (fun x => gap i x * positiveLabel (gap j x)) := hlost
      _ = ∑ j ∈ Finset.univ.erase i, expectation mass (gap i) * expectation mass (fun x => positiveLabel (gap j x)) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hindependent i j (Ne.symm (Finset.mem_erase.mp hj).1)
      _ = expectation mass (gap i) * ∑ j ∈ Finset.univ.erase i, expectation mass (fun x => positiveLabel (gap j x)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hrest (expectationNonneg mass _ hmass (hgap i))
  have hlostQ : expectation mass lost ≤ q * expectation mass (gap i) := by
    apply (mul_le_mul_iff_right₀ hbR).mp
    calc
      (b : ℝ) * expectation mass lost ≤ expectation mass (gap i) * (q * b) := hlost'
      _ = (b : ℝ) * (q * expectation mass (gap i)) := by ring
  have hpartition : expectation mass (fun x => if badCount gap x ≤ b then gap i x else 0) +
      expectation mass lost = expectation mass (gap i) := by
    rw [← expectationAdd]
    unfold expectation
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : badCount gap x ≤ b <;> simp [lost, hx]
  unfold conditionedGap
  rw [le_div_iff₀ hmassPos]
  have hnonneg : 0 ≤ (1 - q) * expectation mass (gap i) :=
    mul_nonneg (sub_nonneg.mpr hq.le) (expectationNonneg mass _ hmass (hgap i))
  calc
    _ ≤ (1 - q) * expectation mass (gap i) * 1 := mul_le_mul_of_nonneg_left hmassOne hnonneg
    _ ≤ _ := by nlinarith

end Cardinality
end FinitePosterior

theorem countControlsShift (N z w L c : ℝ) (hw : 1 ≤ w) (hL : 1 ≤ L)
    (hz : z ≤ 2 * w ^ 2) (hcount : N ≤ 2 * z + 4 * L) :
    N * (c / (w * L)) ^ 2 ≤ 8 * c ^ 2 / L := by
  have hwPos : 0 < w := by linarith
  have hLPos : 0 < L := by linarith
  have hwSq : 1 ≤ w ^ 2 := by nlinarith
  have hwSqL := mul_le_mul_of_nonneg_left hL (sq_nonneg w)
  have hLwSq := mul_le_mul_of_nonneg_right hwSq hLPos.le
  have hN : N ≤ 8 * w ^ 2 * L := by nlinarith only [hz, hcount, hwSqL, hLwSq]
  calc
    _ ≤ (8 * w ^ 2 * L) * (c / (w * L)) ^ 2 := mul_le_mul_of_nonneg_right hN (sq_nonneg _)
    _ = _ := by field_simp

theorem likelihoodLogBound (N a L S u c : ℝ)
    (hN : 0 ≤ N) (ha : 0 ≤ a) (hL : 0 < L) (hc : 0 ≤ c)
    (hu : |u| ≤ a) (hcount : N * a ^ 2 ≤ 8 * c ^ 2 / L)
    (hS : |S| ≤ N * a + Real.sqrt (8 * N * L)) :
    |u * S - N * u ^ 2 / 2| ≤ 12 * c ^ 2 / L + 8 * c := by
  have hs : 0 ≤ 8 * N * L := by positivity
  have hleft : |u * S| ≤ a * (N * a + Real.sqrt (8 * N * L)) := by
    rw [abs_mul]
    exact mul_le_mul hu hS (abs_nonneg S) ha
  have husq : u ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs u]
    exact (sq_le_sq₀ (abs_nonneg u) ha).mpr hu
  have hsqrt : a * Real.sqrt (8 * N * L) ≤ 8 * c := by
    apply (sq_le_sq₀ (mul_nonneg ha (Real.sqrt_nonneg _)) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hs]
    have hcountMul := (le_div_iff₀ hL).mp hcount
    nlinarith
  have hright : |N * u ^ 2 / 2| ≤ N * a ^ 2 / 2 := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left husq hN) (by norm_num)
  calc
    _ ≤ |u * S| + |N * u ^ 2 / 2| := abs_sub _ _
    _ ≤ a * (N * a + Real.sqrt (8 * N * L)) + N * a ^ 2 / 2 := add_le_add hleft hright
    _ = (3 / 2) * (N * a ^ 2) + a * Real.sqrt (8 * N * L) := by ring
    _ ≤ (3 / 2) * (8 * c ^ 2 / L) + 8 * c :=
      add_le_add (mul_le_mul_of_nonneg_left hcount (by norm_num)) hsqrt
    _ = _ := by ring

theorem likelihoodRatioBounds (N a L S u c : ℝ)
    (hN : 0 ≤ N) (ha : 0 ≤ a) (hL : 0 < L) (hc : 0 ≤ c)
    (hu : |u| ≤ a) (hcount : N * a ^ 2 ≤ 8 * c ^ 2 / L)
    (hS : |S| ≤ N * a + Real.sqrt (8 * N * L))
    (hsmall : 12 * c ^ 2 / L + 8 * c ≤ 1) :
    Real.exp (-1) ≤ Real.exp (u * S - N * u ^ 2 / 2) ∧
    Real.exp (u * S - N * u ^ 2 / 2) ≤ Real.exp 1 := by
  have habs := (likelihoodLogBound N a L S u c hN ha hL hc hu hcount hS).trans hsmall
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp habs).1, Real.exp_le_exp.mpr (abs_le.mp habs).2⟩

theorem rationalLikelihoodBounds (x : ℝ) (hx : |x| ≤ 1 / 2) :
    (1 / 3 : ℝ) ≤ Real.exp x ∧ Real.exp x ≤ 3 := by
  have he : Real.exp (1 / 2) ≤ 3 := by
    have h := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num at h
    linarith
  have hneg : (1 / 3 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
    linarith
  exact ⟨hneg.trans (Real.exp_le_exp.mpr (abs_le.mp hx).1),
    (Real.exp_le_exp.mpr (abs_le.mp hx).2).trans he⟩

theorem auditLikelihoodBounds (N z w L S u : ℝ)
    (hN : 0 ≤ N) (hw : 1 ≤ w) (hL : 5 ≤ L) (hz : z ≤ 2 * w ^ 2)
    (hcount : N ≤ 2 * z + 4 * L)
    (hu : |u| ≤ (1 / 100) / (w * L))
    (hS : |S| ≤ N * ((1 / 100) / (w * L)) + Real.sqrt (8 * N * L)) :
    (1 / 3 : ℝ) ≤ Real.exp (u * S - N * u ^ 2 / 2) ∧
    Real.exp (u * S - N * u ^ 2 / 2) ≤ 3 := by
  have hLPos : 0 < L := by linarith
  have hwPos : 0 < w := by linarith
  have hsmall : 12 * (1 / 100 : ℝ) ^ 2 / L + 8 * (1 / 100 : ℝ) ≤ 1 / 2 := by
    have ha : 12 * (1 / 100 : ℝ) ^ 2 / L ≤ 1 / 100 := by
      apply (div_le_iff₀ hLPos).mpr
      norm_num
      linarith
    linarith
  have hc := countControlsShift N z w L (1 / 100) hw (by linarith) hz hcount
  have hb := likelihoodLogBound N ((1 / 100) / (w * L)) L S u (1 / 100)
    hN (by positivity) hLPos (by norm_num) hu hc hS
  exact rationalLikelihoodBounds _ (hb.trans hsmall)

section PosteriorAssembly

variable {I Ω V : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype V]

-- Each joint marginal is obtained by Bayes reweighting of the corresponding finite prior.
-- Cross-arm independence is needed only for a gap times another arm's positive label.
theorem posteriorConditionedGap (joint : Ω → ℝ) (gap : I → Ω → ℝ)
    (prior likelihood localGap : I → V → ℝ) (b : ℕ) (ε lo hi : ℝ)
    (hjoint : ∀ x, 0 ≤ joint x) (hjNorm : ∑ x, joint x = 1)
    (hgap : ∀ i x, 0 ≤ gap i x) (hloc : ∀ i x, 0 ≤ localGap i x)
    (hprior : ∀ i x, 0 ≤ prior i x) (hpNorm : ∀ i, ∑ x, prior i x = 1)
    (hlo : 0 < lo) (hhi : 0 < hi)
    (hlike : ∀ i x, lo ≤ likelihood i x ∧ likelihood i x ≤ hi)
    (hb : 0 < b) (hsmall : hi / lo * ε < 1)
    (hbudget : ∑ i, expectation (prior i) (fun x => positiveLabel (localGap i x)) ≤ ε * b)
    (hgapMarginal : ∀ i, expectation joint (gap i) =
      expectation (posterior (prior i) (likelihood i)) (localGap i))
    (hbadMarginal : ∀ i, expectation joint (fun x => positiveLabel (gap i x)) =
      expectation (posterior (prior i) (likelihood i)) (fun x => positiveLabel (localGap i x)))
    (hindependent : ∀ i j : I, i ≠ j →
      expectation joint (fun x => gap i x * positiveLabel (gap j x)) =
        expectation joint (gap i) * expectation joint (fun x => positiveLabel (gap j x))) :
    0 < budgetMass joint gap b ∧
    ∀ i, (1 - hi / lo * ε) * (lo / hi) * expectation (prior i) (localGap i) ≤
      conditionedGap joint gap b i := by
  have hb' : ∑ i, expectation joint (fun x => positiveLabel (gap i x)) ≤ (hi / lo * ε) * b := by
    calc
      _ ≤ ∑ i, hi / lo * expectation (prior i) (fun x => positiveLabel (localGap i x)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [hbadMarginal i]
        exact (posteriorExpectationBounds (prior i) (likelihood i) _ lo hi (hprior i) (hpNorm i)
          hlo hhi (hlike i) (fun x => positiveLabelNonneg (localGap i x))).2
      _ = hi / lo * ∑ i, expectation (prior i) (fun x => positiveLabel (localGap i x)) := by
        rw [Finset.mul_sum]
      _ ≤ hi / lo * (ε * b) := mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by ring
  have hcondition := conditioningPreservesGap joint gap b (hi / lo * ε)
    hjoint hjNorm hgap hb hsmall hb' hindependent
  refine ⟨hcondition.1, fun i => ?_⟩
  have hgapBound := (posteriorExpectationBounds (prior i) (likelihood i) (localGap i) lo hi
    (hprior i) (hpNorm i) hlo hhi (hlike i) (hloc i)).1
  rw [← hgapMarginal i] at hgapBound
  calc
    _ = (1 - hi / lo * ε) * (lo / hi * expectation (prior i) (localGap i)) := by ring
    _ ≤ (1 - hi / lo * ε) * expectation joint (gap i) :=
      mul_le_mul_of_nonneg_left hgapBound (sub_nonneg.mpr hsmall.le)
    _ ≤ _ := hcondition.2.2 i

theorem posteriorTenth (joint : Ω → ℝ) (gap : I → Ω → ℝ)
    (prior likelihood localGap : I → V → ℝ) (b : ℕ) (rho : ℝ)
    (hjoint : ∀ x, 0 ≤ joint x) (hjNorm : ∑ x, joint x = 1)
    (hgap : ∀ i x, 0 ≤ gap i x) (hloc : ∀ i x, 0 ≤ localGap i x)
    (hprior : ∀ i x, 0 ≤ prior i x) (hpNorm : ∀ i, ∑ x, prior i x = 1)
    (hlike : ∀ i x, (1 / 3 : ℝ) ≤ likelihood i x ∧ likelihood i x ≤ 3)
    (hb : 0 < b) (hrho : 0 ≤ rho)
    (hbudget : ∑ i, expectation (prior i) (fun x => positiveLabel (localGap i x)) ≤ (1 / 500 : ℝ) * b)
    (hgapMarginal : ∀ i, expectation joint (gap i) =
      expectation (posterior (prior i) (likelihood i)) (localGap i))
    (hbadMarginal : ∀ i, expectation joint (fun x => positiveLabel (gap i x)) =
      expectation (posterior (prior i) (likelihood i)) (fun x => positiveLabel (localGap i x)))
    (hindependent : ∀ i j : I, i ≠ j →
      expectation joint (fun x => gap i x * positiveLabel (gap j x)) =
        expectation joint (gap i) * expectation joint (fun x => positiveLabel (gap j x))) :
    0 < budgetMass joint gap b ∧
    ∀ i, rho ≤ expectation (prior i) (localGap i) → rho / 10 ≤ conditionedGap joint gap b i := by
  have h := posteriorConditionedGap joint gap prior likelihood localGap b (1 / 500) (1 / 3) 3
    hjoint hjNorm hgap hloc hprior hpNorm (by norm_num) (by norm_num) hlike hb (by norm_num)
    hbudget hgapMarginal hbadMarginal hindependent
  refine ⟨h.1, fun i hi => ?_⟩
  have hbound := h.2 i
  have hfactor : (1 / 10 : ℝ) ≤ (1 - 3 / (1 / 3) * (1 / 500)) * ((1 / 3) / 3) := by norm_num
  calc
    rho / 10 = (1 / 10 : ℝ) * rho := by ring
    _ ≤ (1 - 3 / (1 / 3) * (1 / 500)) * ((1 / 3) / 3) * rho :=
      mul_le_mul_of_nonneg_right hfactor hrho
    _ ≤ _ := (mul_le_mul_of_nonneg_left hi (by norm_num)).trans hbound

end PosteriorAssembly

section ExactCardinality

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def badArms (gap : I → ℝ) : Finset I := by
  classical
  exact Finset.univ.filter fun i => 0 < gap i

theorem exactCardinalityPadding (gap : I → ℝ) (K : ℕ) (θ η : ℝ)
    (hgap : ∀ i, 0 ≤ gap i ∧ gap i ≤ θ) (hη : 0 < η) (hηθ : η ≤ θ)
    (hcard : (badArms gap).card ≤ K) (hK : K < Fintype.card I) :
    ∃ newGap : I → ℝ, (badArms newGap).card = K ∧ (∃ i, newGap i = 0) ∧
      ∀ i, gap i ≤ newGap i ∧ newGap i ≤ gap i + η ∧ newGap i ≤ θ := by
  classical
  let oldBad := badArms gap
  have hcardOld : oldBad.card ≤ K := hcard
  have hroom : K - oldBad.card ≤ ((Finset.univ : Finset I) \ oldBad).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  obtain ⟨fill, hfill, hfillCard⟩ := Finset.exists_subset_card_eq hroom
  let updated : I → ℝ := fun i => if i ∈ fill then η else gap i
  have hzero (i : I) (hi : i ∈ fill) : gap i = 0 := by
    have hnot := (Finset.mem_sdiff.mp (hfill hi)).2
    have hnot' : ¬0 < gap i := by simpa [oldBad, badArms] using hnot
    exact le_antisymm (le_of_not_gt hnot') (hgap i).1
  have hnewBad : badArms updated = oldBad ∪ fill := by
    ext i
    by_cases hi : i ∈ fill
    · simp [badArms, updated, hi, hη]
    · simp [badArms, updated, hi, oldBad]
  have hdisjoint : Disjoint oldBad fill := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp (hfill hj)).2 hi
  have hnewCard : (badArms updated).card = K := by
    rw [hnewBad, Finset.card_union_of_disjoint hdisjoint, hfillCard]
    omega
  have hpoint : ∀ i, gap i ≤ updated i ∧ updated i ≤ gap i + η ∧ updated i ≤ θ := by
    intro i
    by_cases hi : i ∈ fill
    · simp [updated, hi, hzero i hi, hη.le, hηθ]
    · simp [updated, hi, hη.le, (hgap i).2]
  refine ⟨updated, hnewCard, ?_, hpoint⟩
  by_contra hno
  have hall : badArms updated = Finset.univ := by
    ext i
    have hn : updated i ≠ 0 := fun h => hno ⟨i, h⟩
    have hp : 0 < updated i := lt_of_le_of_ne ((hgap i).1.trans (hpoint i).1) (Ne.symm hn)
    simp [badArms, hp]
  rw [hall, Finset.card_univ] at hnewCard
  omega

end ExactCardinality

section RealRisk

open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X]

theorem riskOnGoodChoice (μ : Measure X) [IsProbabilityMeasure μ]
    (chosen good : Set X) (loss : X → ℝ) (c : ℝ)
    (hchosen : MeasurableSet chosen) (hgood : MeasurableSet good)
    (hInt : Integrable loss μ) (hnonneg : ∀ x, 0 ≤ loss x) (hc : 0 ≤ c)
    (hgap : ∀ x ∈ chosen ∩ good, c ≤ loss x) :
    c * (μ.real chosen - μ.real goodᶜ) ≤ ∫ x, loss x ∂μ := by
  have hpartition := measureReal_inter_add_diff (μ := μ) (s := chosen) hgood
  have hdiff : μ.real (chosen \ good) ≤ μ.real goodᶜ :=
    measureReal_mono fun _ hx => hx.2
  have hprob : μ.real chosen - μ.real goodᶜ ≤ μ.real (chosen ∩ good) := by linarith
  calc
    _ ≤ c * μ.real (chosen ∩ good) := mul_le_mul_of_nonneg_left hprob hc
    _ = ∫ x, (chosen ∩ good).indicator (fun _ : X => c) x ∂μ := by
      rw [integral_indicator_const c (hchosen.inter hgood), smul_eq_mul, mul_comm]
    _ ≤ _ := by
      have hIndicator : 0 ≤ᵐ[μ] (chosen ∩ good).indicator (fun _ : X => c) := by
        apply ae_of_all
        intro x
        by_cases hx : x ∈ chosen ∩ good <;> simp [hx, hc]
      have hCompare : (chosen ∩ good).indicator (fun _ : X => c) ≤ᵐ[μ] loss := by
        apply ae_of_all
        intro x
        by_cases hx : x ∈ chosen ∩ good
        · simpa [hx] using hgap x hx
        · simpa [hx] using hnonneg x
      exact integral_mono_of_nonneg hIndicator hInt hCompare

theorem decisionRisk (first second : Measure X)
    [IsProbabilityMeasure first] [IsProbabilityMeasure second]
    (chooseWeak goodFirst goodSecond : Set X) (lossFirst lossSecond : X → ℝ)
    (c ε δ : ℝ)
    (hChoose : MeasurableSet chooseWeak) (hGoodFirst : MeasurableSet goodFirst)
    (hGoodSecond : MeasurableSet goodSecond)
    (hIntFirst : Integrable lossFirst first) (hIntSecond : Integrable lossSecond second)
    (hnonnegFirst : ∀ x, 0 ≤ lossFirst x) (hnonnegSecond : ∀ x, 0 ≤ lossSecond x)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hfailFirst : first.real goodFirstᶜ ≤ ε) (hfailSecond : second.real goodSecondᶜ ≤ ε)
    (htv : ∀ s : Set X, MeasurableSet s → |first.real s - second.real s| ≤ δ)
    (hgapFirst : ∀ x ∈ chooseWeak ∩ goodFirst, c ≤ lossFirst x)
    (hgapSecond : ∀ x ∈ chooseWeakᶜ ∩ goodSecond, c ≤ lossSecond x) :
    c * (1 / 2 - δ - ε) ≤ max (∫ x, lossFirst x ∂first) (∫ x, lossSecond x ∂second) := by
  by_cases hchoose : (1 / 2 : ℝ) ≤ first.real chooseWeak
  · calc
      _ ≤ c * (first.real chooseWeak - first.real goodFirstᶜ) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
      _ ≤ ∫ x, lossFirst x ∂first := riskOnGoodChoice first chooseWeak goodFirst lossFirst c
        hChoose hGoodFirst hIntFirst hnonnegFirst hc hgapFirst
      _ ≤ _ := le_max_left _ _
  · have hcomplement : first.real chooseWeakᶜ = 1 - first.real chooseWeak := by
      rw [measureReal_compl hChoose, measureReal_univ_eq_one]
    have htransfer := (abs_le.mp (htv chooseWeakᶜ hChoose.compl)).2
    have hsecond : (1 / 2 : ℝ) - δ ≤ second.real chooseWeakᶜ := by linarith
    calc
      _ ≤ c * (second.real chooseWeakᶜ - second.real goodSecondᶜ) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
      _ ≤ ∫ x, lossSecond x ∂second := riskOnGoodChoice second chooseWeakᶜ goodSecond
        lossSecond c hChoose.compl hGoodSecond hIntSecond hnonnegSecond hc hgapSecond
      _ ≤ _ := le_max_right _ _

-- The joint law couples old and padded data with the common latent old parameter.
theorem paddingRiskTransfer (μ : Measure X) [IsProbabilityMeasure μ]
    (agree : Set X) (oldLoss newLoss : X → ℝ)
    (hAgree : MeasurableSet agree) (hOld : Integrable oldLoss μ) (hNew : Integrable newLoss μ)
    (hOldBound : ∀ x, oldLoss x ≤ 1) (hNewNonneg : ∀ x, 0 ≤ newLoss x)
    (hMonotone : ∀ x ∈ agree, oldLoss x ≤ newLoss x) :
    (∫ x, oldLoss x ∂μ) ≤ (∫ x, newLoss x ∂μ) + μ.real agreeᶜ := by
  have hIndicator : Integrable (agreeᶜ.indicator (1 : X → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hAgree.compl
  have hcompare : ∀ x, oldLoss x ≤ newLoss x + agreeᶜ.indicator (1 : X → ℝ) x := by
    intro x
    by_cases hx : x ∈ agree
    · simpa [hx] using hMonotone x hx
    · simp [hx]
      linarith [hOldBound x, hNewNonneg x]
  have h := integral_mono hOld (hNew.add hIndicator) hcompare
  change (∫ x, oldLoss x ∂μ) ≤ ∫ x, newLoss x + agreeᶜ.indicator (1 : X → ℝ) x ∂μ at h
  rwa [integral_add hNew hIndicator, integral_indicator_one hAgree.compl] at h

end RealRisk

end Hard

open MeasureTheory Set Hard

-- The remaining inputs are the two conditioned data laws and their posterior losses,
-- plus the bounded-loss transfer for each exact-cardinality perturbation.
def lowerBound : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (first second : Measure X)
    [IsProbabilityMeasure first] [IsProbabilityMeasure second]
    (chooseWeak goodFirst goodSecond : Set X) (lossFirst lossSecond : X → ℝ)
    (rho paddedFirst paddedSecond : ℝ),
    0 ≤ rho → MeasurableSet chooseWeak → MeasurableSet goodFirst → MeasurableSet goodSecond →
    Integrable lossFirst first → Integrable lossSecond second →
    (∀ x, 0 ≤ lossFirst x) → (∀ x, 0 ≤ lossSecond x) →
    first.real goodFirstᶜ ≤ 1 / 100 → second.real goodSecondᶜ ≤ 1 / 100 →
    (∀ s : Set X, MeasurableSet s → |first.real s - second.real s| ≤ 1 / 10) →
    (∀ x ∈ chooseWeak ∩ goodFirst, rho / 10 ≤ lossFirst x) →
    (∀ x ∈ chooseWeakᶜ ∩ goodSecond, rho / 10 ≤ lossSecond x) →
    (∫ x, lossFirst x ∂first) ≤ paddedFirst + rho / 200 →
    (∫ x, lossSecond x ∂second) ≤ paddedSecond + rho / 200 →
    rho / 40 ≤ max paddedFirst paddedSecond

theorem checkedLower : lowerBound := by
  intro X _ first second _ _ chooseWeak goodFirst goodSecond lossFirst lossSecond
    rho paddedFirst paddedSecond hrho hChoose hGoodFirst hGoodSecond hIntFirst hIntSecond
    hnonnegFirst hnonnegSecond hfailFirst hfailSecond htv hgapFirst hgapSecond hpadFirst hpadSecond
  have h := decisionRisk first second chooseWeak goodFirst goodSecond lossFirst lossSecond
    (rho / 10) (1 / 100) (1 / 10) hChoose hGoodFirst hGoodSecond hIntFirst hIntSecond
    hnonnegFirst hnonnegSecond (by positivity) (by norm_num) hfailFirst hfailSecond htv
    hgapFirst hgapSecond
  have hmax : max (∫ x, lossFirst x ∂first) (∫ x, lossSecond x ∂second) ≤
      max paddedFirst paddedSecond + rho / 200 := by
    apply max_le
    · exact hpadFirst.trans (add_le_add_right (le_max_left _ _) _)
    · exact hpadSecond.trans (add_le_add_right (le_max_right _ _) _)
  linarith only [h, hmax, hrho]

theorem finitePriorWorstRisk {Ω : Type*} [Fintype Ω] (prior loss : Ω → ℝ) (worst : ℝ)
    (hprior : ∀ x, 0 ≤ prior x) (hnorm : ∑ x, prior x = 1)
    (hbound : ∀ x, 0 < prior x → loss x ≤ worst) : expectation prior loss ≤ worst := by
  unfold expectation
  calc
    _ ≤ ∑ x, prior x * worst := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hp : 0 < prior x
      · exact mul_le_mul_of_nonneg_left (hbound x hp) (hprior x)
      · have hz : prior x = 0 := le_antisymm (le_of_not_gt hp) (hprior x)
        simp [hz]
    _ = _ := by rw [← Finset.sum_mul, hnorm, one_mul]

theorem scaleInfimumTransfer {Algorithm : Type*} [Nonempty Algorithm]
    (worstRisk : Algorithm → ℝ) (feasible : Set ℝ) (s coefficient : ℝ)
    (hs : IsLUB feasible s) (hc : 0 < coefficient)
    (hbound : ∀ algorithm t, t ∈ feasible → coefficient * t ≤ worstRisk algorithm) :
    coefficient * s ≤ ⨅ algorithm, worstRisk algorithm := by
  apply le_ciInf
  intro algorithm
  have hub : worstRisk algorithm / coefficient ∈ upperBounds feasible := by
    intro t ht
    apply (le_div_iff₀ hc).mpr
    simpa [mul_comm] using hbound algorithm t ht
  have hle := hs.2 hub
  calc
    _ ≤ coefficient * (worstRisk algorithm / coefficient) := mul_le_mul_of_nonneg_left hle hc.le
    _ = _ := by field_simp

end FrontierRL.Offline

namespace FrontierRL.Offline.Weak

open Finset
open scoped BigOperators

noncomputable def bernoulliMass (q : ℝ) (b : Bool) : ℝ :=
  if b then q else 1 - q

theorem bernoulliNonneg (q : ℝ) (b : Bool) (hq : 0 ≤ q) (hqOne : q ≤ 1) :
    0 ≤ bernoulliMass q b := by
  cases b <;> simp [bernoulliMass, hq, hqOne]

noncomputable def negativeShift (a : ℝ) (b : Bool) : ℝ :=
  if b then -a else 0

noncomputable def overlapIncrement (a : ℝ) (flags : Bool × Bool) : ℝ :=
  if flags.1 && flags.2 then Real.exp (a ^ 2) - 1 else 0

theorem overlapNonneg (a : ℝ) (flags : Bool × Bool) :
    0 ≤ overlapIncrement a flags := by
  unfold overlapIncrement
  split
  · exact sub_nonneg.mpr (Real.one_le_exp (sq_nonneg a))
  · norm_num

theorem shiftProductMoment (a : ℝ) (flags : Bool × Bool) :
    Real.exp (negativeShift a flags.1 * negativeShift a flags.2) = 1 + overlapIncrement a flags := by
  rcases flags with ⟨b, c⟩
  cases b <;> cases c <;> simp [negativeShift, overlapIncrement, pow_two]

theorem onePlusPow (x : ℝ) (n : ℕ) (hx : 0 ≤ x) : (1 + x) ^ n ≤ Real.exp ((n : ℝ) * x) := by
  calc
    _ ≤ (Real.exp x) ^ n := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) n
    _ = _ := (Real.exp_nat_mul x n).symm

theorem expIncrementLeTwo (x : ℝ) (hx : 0 ≤ x) (hxSmall : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have hxOne : x < 1 := by linarith
  have h := Real.exp_bound_div_one_sub_of_interval hx hxOne
  have hdiv : 1 / (1 - x) ≤ 1 + 2 * x := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - x)).mpr
    nlinarith only [mul_nonneg hx (by linarith : 0 ≤ 1 - 2 * x)]
  linarith

section FiniteArms

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def maskMass (q : I → ℝ) (mask : I → Bool) : ℝ :=
  ∏ i, bernoulliMass (q i) (mask i)

noncomputable def pairMass (q : I → ℝ) (mask : I → Bool × Bool) : ℝ :=
  ∏ i, bernoulliMass (q i) (mask i).1 * bernoulliMass (q i) (mask i).2

noncomputable def pairOneMoment (p a : I → ℝ) (mask : I → Bool × Bool) : ℝ :=
  1 + ∑ i, p i * overlapIncrement (a i) (mask i)

noncomputable def pairMoment (p q a : I → ℝ) (n : ℕ) : ℝ :=
  ∑ mask : I → Bool × Bool, pairMass q mask * (pairOneMoment p a mask) ^ n

noncomputable def exposure (p q a : I → ℝ) (n : ℕ) : ℝ :=
  ∑ i, ((n : ℝ) * p i) * (q i * a i) ^ 2

omit [DecidableEq I] in theorem maskMassNonneg (q : I → ℝ) (mask : I → Bool)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : 0 ≤ maskMass q mask := by
  unfold maskMass
  exact Finset.prod_nonneg fun i _ => bernoulliNonneg _ _ (hq i).1 (hq i).2

theorem maskMassNormalization (q : I → ℝ) : ∑ mask : I → Bool, maskMass q mask = 1 := by
  unfold maskMass
  rw [← Fintype.prod_sum]
  have hone : ∀ i : I, ∑ flag : Bool, bernoulliMass (q i) flag = 1 := by
    intro i
    simp [Fintype.univ_bool, bernoulliMass]
  simp_rw [hone]
  simp

omit [DecidableEq I] in theorem pairMassNonneg (q : I → ℝ) (mask : I → Bool × Bool)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : 0 ≤ pairMass q mask := by
  unfold pairMass
  exact Finset.prod_nonneg fun i _ =>
    mul_nonneg (bernoulliNonneg _ _ (hq i).1 (hq i).2) (bernoulliNonneg _ _ (hq i).1 (hq i).2)

omit [DecidableEq I] in theorem independentPairMass (q : I → ℝ) (b c : I → Bool) :
    pairMass q (fun i => (b i, c i)) = maskMass q b * maskMass q c := by
  simp [pairMass, maskMass, Finset.prod_mul_distrib]

omit [DecidableEq I] in theorem singleActionMoment (p a : I → ℝ) (mask : I → Bool × Bool)
    (hnorm : ∑ i, p i = 1) :
    (∑ i, p i * Real.exp (negativeShift (a i) (mask i).1 * negativeShift (a i) (mask i).2)) =
      pairOneMoment p a mask := by
  simp_rw [shiftProductMoment, mul_add, mul_one]
  simp [pairOneMoment, Finset.sum_add_distrib, hnorm]

omit [DecidableEq I] in theorem iidActionMoment (p a : I → ℝ) (mask : I → Bool × Bool) (n : ℕ)
    (hnorm : ∑ i, p i = 1) :
    (∑ actions : Fin n → I, ∏ j, p (actions j) * Real.exp
      (negativeShift (a (actions j)) (mask (actions j)).1 *
        negativeShift (a (actions j)) (mask (actions j)).2)) = (pairOneMoment p a mask) ^ n := by
  let f : I → ℝ := fun i => p i * Real.exp
    (negativeShift (a i) (mask i).1 * negativeShift (a i) (mask i).2)
  calc
    _ = (∑ i, f i) ^ n := (Fintype.sum_pow f n).symm
    _ = _ := congrArg (fun x : ℝ => x ^ n) (singleActionMoment p a mask hnorm)

omit [Fintype I] [DecidableEq I] in theorem oneOverlapFactor (q a z : ℝ) :
    (∑ flag : Bool × Bool, (bernoulliMass q flag.1 * bernoulliMass q flag.2) *
      Real.exp (z * overlapIncrement a flag)) =
      1 + q ^ 2 * (Real.exp (z * (Real.exp (a ^ 2) - 1)) - 1) := by
  rw [Fintype.sum_prod_type]
  simp [Fintype.univ_bool, bernoulliMass, overlapIncrement]
  ring

theorem overlapExpectation (q a z : I → ℝ) :
    (∑ mask : I → Bool × Bool, pairMass q mask *
      Real.exp (∑ i, z i * overlapIncrement (a i) (mask i))) =
    ∏ i, (1 + (q i) ^ 2 * (Real.exp (z i * (Real.exp ((a i) ^ 2) - 1)) - 1)) := by
  calc
    _ = ∑ mask : I → Bool × Bool, ∏ i,
        (bernoulliMass (q i) (mask i).1 * bernoulliMass (q i) (mask i).2) *
          Real.exp (z i * overlapIncrement (a i) (mask i)) := by
      apply Finset.sum_congr rfl
      intro mask _
      rw [Real.exp_sum, pairMass]
      exact Finset.prod_mul_distrib.symm
    _ = ∏ i, ∑ flag : Bool × Bool,
        (bernoulliMass (q i) flag.1 * bernoulliMass (q i) flag.2) *
          Real.exp (z i * overlapIncrement (a i) flag) := by
      let f : I → (Bool × Bool) → ℝ := fun i flag =>
        (bernoulliMass (q i) flag.1 * bernoulliMass (q i) flag.2) *
          Real.exp (z i * overlapIncrement (a i) flag)
      exact (Fintype.prod_sum (fun (i : I) (flag : Bool × Bool) => f i flag)).symm
    _ = _ := by simp_rw [oneOverlapFactor]

theorem pairMomentProductBound (p q a : I → ℝ) (n : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    pairMoment p q a n ≤ ∏ i, (1 + (q i) ^ 2 *
      (Real.exp (((n : ℝ) * p i) * (Real.exp ((a i) ^ 2) - 1)) - 1)) := by
  unfold pairMoment
  calc
    _ ≤ ∑ mask : I → Bool × Bool, pairMass q mask *
      Real.exp (∑ i, ((n : ℝ) * p i) * overlapIncrement (a i) (mask i)) := by
      apply Finset.sum_le_sum
      intro mask _
      apply mul_le_mul_of_nonneg_left _ (pairMassNonneg q mask hq)
      have hx : 0 ≤ ∑ i, p i * overlapIncrement (a i) (mask i) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (overlapNonneg _ _)
      unfold pairOneMoment
      calc
        _ ≤ Real.exp ((n : ℝ) * ∑ i, p i * overlapIncrement (a i) (mask i)) := onePlusPow _ n hx
        _ = _ := by rw [Finset.mul_sum]; simp_rw [mul_assoc]
    _ = _ := overlapExpectation q a (fun i => (n : ℝ) * p i)

omit [Fintype I] [DecidableEq I] in theorem overlapFactorBound (q a z : ℝ)
    (hz : 0 ≤ z) (haSmall : a ^ 2 ≤ 1 / 2) (hzaSmall : z * a ^ 2 ≤ 1 / 4) :
    1 + q ^ 2 * (Real.exp (z * (Real.exp (a ^ 2) - 1)) - 1) ≤
      Real.exp (4 * z * (q * a) ^ 2) := by
  have haExp : Real.exp (a ^ 2) - 1 ≤ 2 * a ^ 2 := expIncrementLeTwo _ (sq_nonneg _) haSmall
  have hzExpNonneg : 0 ≤ z * (Real.exp (a ^ 2) - 1) :=
    mul_nonneg hz (sub_nonneg.mpr (Real.one_le_exp (sq_nonneg a)))
  have hzExpBound : z * (Real.exp (a ^ 2) - 1) ≤ 1 / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left haExp hz, hzaSmall]
  have hsecond := expIncrementLeTwo _ hzExpNonneg hzExpBound
  have hinner : Real.exp (z * (Real.exp (a ^ 2) - 1)) - 1 ≤ 4 * z * a ^ 2 := by
    nlinarith only [hsecond, mul_le_mul_of_nonneg_left haExp hz]
  calc
    _ ≤ 1 + q ^ 2 * (4 * z * a ^ 2) := add_le_add_left (mul_le_mul_of_nonneg_left hinner (sq_nonneg q)) _
    _ = 4 * z * (q * a) ^ 2 + 1 := by ring
    _ ≤ _ := Real.add_one_le_exp _

theorem pairMomentExposureBound (p q a : I → ℝ) (n : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (ha : ∀ i, (a i) ^ 2 ≤ 1 / 2)
    (hza : ∀ i, ((n : ℝ) * p i) * (a i) ^ 2 ≤ 1 / 4) :
    pairMoment p q a n ≤ Real.exp (4 * exposure p q a n) := by
  calc
    _ ≤ ∏ i, (1 + (q i) ^ 2 *
      (Real.exp (((n : ℝ) * p i) * (Real.exp ((a i) ^ 2) - 1)) - 1)) :=
      pairMomentProductBound p q a n hp hq
    _ ≤ ∏ i, Real.exp (4 * ((n : ℝ) * p i) * (q i * a i) ^ 2) := by
      apply Finset.prod_le_prod
      · intro i _
        have hi : 0 ≤ ((n : ℝ) * p i) * (Real.exp ((a i) ^ 2) - 1) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (hp i))
            (sub_nonneg.mpr (Real.one_le_exp (sq_nonneg _)))
        have hnonneg := mul_nonneg (sq_nonneg (q i)) (sub_nonneg.mpr (Real.one_le_exp hi))
        linarith
      · intro i _
        exact overlapFactorBound (q i) (a i) _ (mul_nonneg (Nat.cast_nonneg n) (hp i)) (ha i) (hza i)
    _ = _ := by
      rw [← Real.exp_sum, exposure, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem exposureWeakSupport (p q a : I → ℝ) (n : ℕ) (weak : Finset I) (rho : ℝ)
    (hqa : ∀ i, q i * a i = if i ∈ weak then rho else 0) :
    exposure p q a n = rho ^ 2 * ∑ i ∈ weak, (n : ℝ) * p i := by
  classical
  unfold exposure
  calc
    _ = ∑ i, if i ∈ weak then rho ^ 2 * ((n : ℝ) * p i) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hqa]
      by_cases hi : i ∈ weak <;> simp [hi, mul_comm]
    _ = ∑ i ∈ weak, rho ^ 2 * ((n : ℝ) * p i) := by
      rw [← Finset.sum_filter]
      simp
    _ = _ := by rw [Finset.mul_sum]

omit [Fintype I] [DecidableEq I] in theorem deterministicShiftMoment (p : I → ℝ) (weak : Finset I)
    (n : ℕ) (rho : ℝ) (hp : ∀ i ∈ weak, 0 ≤ p i) (hrho : rho ^ 2 ≤ 1 / 2) :
    (1 + ∑ i ∈ weak, p i * (Real.exp (rho ^ 2) - 1)) ^ n ≤
      Real.exp (2 * (rho ^ 2 * ∑ i ∈ weak, (n : ℝ) * p i)) := by
  have hinc : 0 ≤ Real.exp (rho ^ 2) - 1 := sub_nonneg.mpr (Real.one_le_exp (sq_nonneg _))
  have hsum : 0 ≤ ∑ i ∈ weak, p i * (Real.exp (rho ^ 2) - 1) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) hinc
  calc
    _ ≤ Real.exp ((n : ℝ) * ∑ i ∈ weak, p i * (Real.exp (rho ^ 2) - 1)) := onePlusPow _ n hsum
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [Finset.mul_sum, Finset.mul_sum]
      calc
        _ ≤ ∑ i ∈ weak, 2 * (rho ^ 2 * ((n : ℝ) * p i)) := by
          apply Finset.sum_le_sum
          intro i hi
          have h := mul_le_mul_of_nonneg_left (expIncrementLeTwo (rho ^ 2) (sq_nonneg _) hrho)
            (mul_nonneg (Nat.cast_nonneg n) (hp i hi))
          nlinarith only [h]
        _ = _ := by rw [Finset.mul_sum]

def maskPairEquiv : ((I → Bool) × (I → Bool)) ≃ (I → Bool × Bool) where
  toFun masks := fun i => (masks.1 i, masks.2 i)
  invFun mask := (fun i => (mask i).1, fun i => (mask i).2)
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; funext i; simp

theorem pairMomentAsMaskSum (p q a : I → ℝ) (n : ℕ) :
    (∑ b : I → Bool, ∑ c : I → Bool, maskMass q b * maskMass q c *
      (pairOneMoment p a (fun i => (b i, c i))) ^ n) = pairMoment p q a n := by
  unfold pairMoment
  rw [← Fintype.sum_prod_type' (fun b c : I → Bool => maskMass q b * maskMass q c *
    (pairOneMoment p a (fun i => (b i, c i))) ^ n)]
  apply Fintype.sum_equiv (maskPairEquiv (I := I))
  intro masks
  rcases masks with ⟨b, c⟩
  simp [maskPairEquiv, independentPairMass]

end FiniteArms

theorem auditSmallShift (z w L : ℝ) (hw : 1 ≤ w) (hL : 5 ≤ L)
    (hzWeight : z ≤ 2 * w ^ 2) :
    let a := (1 / 100 : ℝ) / (w * L)
    a ^ 2 ≤ 1 / 2 ∧ z * a ^ 2 ≤ 1 / 4 := by
  dsimp only
  have hwPos : 0 < w := by linarith
  have hLPos : 0 < L := by linarith
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hw2 : 1 ≤ w ^ 2 := by nlinarith
  have hpow : 1 ≤ (w * L) ^ 2 := by
    rw [mul_pow]
    exact one_le_mul_of_one_le_of_one_le hw2 hL2
  constructor
  · rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos (mul_pos hwPos hLPos))).mpr
    linarith
  · calc
      _ ≤ 2 * w ^ 2 * ((1 / 100 : ℝ) / (w * L)) ^ 2 :=
        mul_le_mul_of_nonneg_right hzWeight (sq_nonneg _)
      _ = 2 / (10000 * L ^ 2) := by field_simp; ring
      _ ≤ 1 / 4 := by
        apply (div_le_iff₀ (by positivity : 0 < 10000 * L ^ 2)).mpr
        linarith

theorem auditSmallExposure (L t total : ℝ) (hL : 5 ≤ L) (ht : 0 < t)
    (htotal : total ≤ (8 * L + 1) / t ^ 2) :
    (t / (10000000000 * L ^ 3)) ^ 2 * total ≤ 1 / 100000000000000000000 := by
  have hLPos : 0 < L := by linarith
  have hL2 : 25 ≤ L ^ 2 := by nlinarith
  have hL3 : 25 * L ≤ L ^ 3 := by nlinarith only [mul_le_mul_of_nonneg_right hL2 hLPos.le]
  have hL3One : 1 ≤ L ^ 3 := by linarith
  have hL6 : L ^ 3 ≤ L ^ 6 := by nlinarith only [mul_le_mul_of_nonneg_right hL3One (by positivity : 0 ≤ L ^ 3)]
  have hpoly : 8 * L + 1 ≤ L ^ 6 := by linarith
  calc
    _ ≤ (t / (10000000000 * L ^ 3)) ^ 2 * ((8 * L + 1) / t ^ 2) :=
      mul_le_mul_of_nonneg_left htotal (sq_nonneg _)
    _ = (8 * L + 1) / (100000000000000000000 * L ^ 6) := by field_simp; ring
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : 0 < 100000000000000000000 * L ^ 6)).mpr
      calc
        _ ≤ L ^ 6 := hpoly
        _ = _ := by ring

section MeasureComparison

open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X]

noncomputable def locationRatio (score : X → ℝ) (shift : ℝ) (x : X) : ℝ :=
  Real.exp (shift * score x - shift ^ 2 / 2)

-- The scalar reference MGF is the only Gaussian fact needed for this calculation.
theorem gaussianRatioProduct (μ : Measure X) (score : X → ℝ) (u v : ℝ)
    (hmoment : ∀ t : ℝ, (∫ x, Real.exp (t * score x) ∂μ) = Real.exp (t ^ 2 / 2)) :
    (∫ x, locationRatio score u x * locationRatio score v x ∂μ) = Real.exp (u * v) := by
  have heq : (fun x => locationRatio score u x * locationRatio score v x) =
      fun x => Real.exp (-(u ^ 2 + v ^ 2) / 2) * Real.exp ((u + v) * score x) := by
    funext x
    unfold locationRatio
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [heq, integral_const_mul, hmoment, ← Real.exp_add]
  congr 1
  ring

noncomputable def loggedLocationRatio {I : Type*} (action : X → I) (score : X → ℝ)
    (shift : I → ℝ) (x : X) : ℝ := locationRatio score (shift (action x)) x

-- Integrating on the finite action fibers is the conditional Gaussian step.
theorem oneLoggedPairMoment {I : Type*} [Fintype I] (Q : Measure X) (action : X → I)
    (score : X → ℝ) (p u v : I → ℝ)
    (hMeas : ∀ i, MeasurableSet {x | action x = i})
    (hCrossInt : Integrable (fun x => loggedLocationRatio action score u x * loggedLocationRatio action score v x) Q)
    (hMGF : ∀ i t, (∫ x in {x | action x = i}, Real.exp (t * score x) ∂Q) =
      p i * Real.exp (t ^ 2 / 2)) :
    (∫ x, loggedLocationRatio action score u x * loggedLocationRatio action score v x ∂Q) =
      ∑ i, p i * Real.exp (u i * v i) := by
  classical
  let fiber : I → Set X := fun i => {x | action x = i}
  have hCover : (⋃ i, fiber i) = Set.univ := by
    ext x
    simp [fiber]
  have hDisjoint : Pairwise (fun i j => Disjoint (fiber i) (fiber j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact hij ((show action x = i from hi).symm.trans (show action x = j from hj))
  calc
    _ = ∑ i, ∫ x in fiber i, loggedLocationRatio action score u x * loggedLocationRatio action score v x ∂Q := by
      rw [← setIntegral_univ, ← hCover]
      exact integral_iUnion_fintype hMeas hDisjoint (fun _ => hCrossInt.integrableOn)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have heq : Set.EqOn (fun x => loggedLocationRatio action score u x * loggedLocationRatio action score v x)
          (fun x => Real.exp (-((u i) ^ 2 + (v i) ^ 2) / 2) * Real.exp ((u i + v i) * score x)) (fiber i) := by
        intro x hx
        have hx' : action x = i := hx
        unfold loggedLocationRatio locationRatio
        dsimp only
        rw [hx', ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [setIntegral_congr_fun (hMeas i) heq, integral_const_mul]
      change Real.exp (-((u i) ^ 2 + (v i) ^ 2) / 2) *
        (∫ x in {x | action x = i}, Real.exp ((u i + v i) * score x) ∂Q) = _
      rw [hMGF]
      calc
        _ = p i * (Real.exp (-((u i) ^ 2 + (v i) ^ 2) / 2) * Real.exp ((u i + v i) ^ 2 / 2)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring

section RepeatedLog

universe u

def SampleLog (Sample : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => Sample × SampleLog Sample n

instance sampleLogMeasurable {Sample : Type u} [MeasurableSpace Sample] :
    (n : ℕ) → MeasurableSpace (SampleLog Sample n)
  | 0 => ⊤
  | n + 1 => by
    letI := sampleLogMeasurable (Sample := Sample) n
    exact inferInstanceAs (MeasurableSpace (Sample × SampleLog Sample n))

noncomputable def sampleLogMeasure {Sample : Type u} [MeasurableSpace Sample] (Q : Measure Sample) :
    (n : ℕ) → Measure (SampleLog Sample n)
  | 0 => Measure.dirac PUnit.unit
  | n + 1 => Q.prod (sampleLogMeasure Q n)

instance sampleLogProbability {Sample : Type u} [MeasurableSpace Sample] (Q : Measure Sample)
    [IsProbabilityMeasure Q] (n : ℕ) : IsProbabilityMeasure (sampleLogMeasure Q n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac (PUnit.unit : PUnit)))
  | succ n ih => exact inferInstanceAs (IsProbabilityMeasure (Q.prod (sampleLogMeasure Q n)))

noncomputable def sampleLogWeight {Sample : Type u} (weight : Sample → ℝ) :
    (n : ℕ) → SampleLog Sample n → ℝ
  | 0, _ => 1
  | n + 1, data => weight data.1 * sampleLogWeight weight n data.2

theorem sampleLogWeightIntegral {Sample : Type u} [MeasurableSpace Sample] (Q : Measure Sample)
    [IsProbabilityMeasure Q] (weight : Sample → ℝ) (n : ℕ) :
    (∫ data, sampleLogWeight weight n data ∂sampleLogMeasure Q n) = (∫ x, weight x ∂Q) ^ n := by
  induction n with
  | zero => simp [sampleLogWeight, integral_const, measureReal_univ_eq_one]
  | succ n ih =>
    change (∫ data : Sample × SampleLog Sample n, weight data.1 * sampleLogWeight weight n data.2
      ∂Q.prod (sampleLogMeasure Q n)) = _
    rw [integral_prod_mul, ih, pow_succ']

theorem sampleLogWeightIntegrable {Sample : Type u} [MeasurableSpace Sample] (Q : Measure Sample)
    [IsProbabilityMeasure Q] (weight : Sample → ℝ) (hweight : Integrable weight Q) (n : ℕ) :
    Integrable (sampleLogWeight weight n) (sampleLogMeasure Q n) := by
  induction n with
  | zero => exact integrable_const 1
  | succ n ih => exact hweight.mul_prod ih

theorem sampleLogWeightProduct {Sample : Type u} (f g : Sample → ℝ) (n : ℕ) (data : SampleLog Sample n) :
    sampleLogWeight f n data * sampleLogWeight g n data = sampleLogWeight (fun x => f x * g x) n data := by
  induction n with
  | zero => simp [sampleLogWeight]
  | succ n ih =>
    change (f data.1 * sampleLogWeight f n data.2) * (g data.1 * sampleLogWeight g n data.2) =
      (f data.1 * g data.1) * sampleLogWeight (fun x => f x * g x) n data.2
    rw [← ih data.2]
    ring

theorem sampleLogPairIntegral {Sample : Type u} [MeasurableSpace Sample] (Q : Measure Sample)
    [IsProbabilityMeasure Q] (f g : Sample → ℝ) (n : ℕ) :
    (∫ data, sampleLogWeight f n data * sampleLogWeight g n data ∂sampleLogMeasure Q n) =
      (∫ x, f x * g x ∂Q) ^ n := by
  simp_rw [sampleLogWeightProduct]
  exact sampleLogWeightIntegral Q _ n

theorem iidLoggedMaskMoment {I : Type*} [Fintype I] {Sample : Type u} [MeasurableSpace Sample]
    (Q : Measure Sample) [IsProbabilityMeasure Q] (action : Sample → I) (score : Sample → ℝ)
    (p a : I → ℝ) (b c : I → Bool) (n : ℕ)
    (hNorm : ∑ i, p i = 1) (hMeas : ∀ i, MeasurableSet {x | action x = i})
    (hCrossInt : Integrable (fun x =>
      loggedLocationRatio action score (fun i => negativeShift (a i) (b i)) x *
      loggedLocationRatio action score (fun i => negativeShift (a i) (c i)) x) Q)
    (hMGF : ∀ i t, (∫ x in {x | action x = i}, Real.exp (t * score x) ∂Q) =
      p i * Real.exp (t ^ 2 / 2)) :
    (∫ data, sampleLogWeight (loggedLocationRatio action score (fun i => negativeShift (a i) (b i))) n data *
      sampleLogWeight (loggedLocationRatio action score (fun i => negativeShift (a i) (c i))) n data ∂sampleLogMeasure Q n) =
      (pairOneMoment p a (fun i => (b i, c i))) ^ n := by
  rw [sampleLogPairIntegral, oneLoggedPairMoment Q action score p _ _ hMeas hCrossInt hMGF]
  exact congrArg (fun x : ℝ => x ^ n) (singleActionMoment p a (fun i => (b i, c i)) hNorm)

end RepeatedLog

theorem centeredSquareIntegral (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ)
    (hf : Integrable f μ) (hfSq : Integrable (fun x => f x ^ 2) μ)
    (hnorm : (∫ x, f x ∂μ) = 1) :
    Integrable (fun x => (f x - 1) ^ 2) μ ∧
      (∫ x, (f x - 1) ^ 2 ∂μ) = (∫ x, f x ^ 2 ∂μ) - 1 := by
  have heq : (fun x => (f x - 1) ^ 2) = fun x => f x ^ 2 - 2 * f x + 1 := by
    funext x
    ring
  rw [heq]
  have hTwo := hf.const_mul (2 : ℝ)
  refine ⟨(hfSq.sub hTwo).add (integrable_const 1), ?_⟩
  calc
    _ = (∫ x, f x ^ 2 - 2 * f x ∂μ) + ∫ _ : X, (1 : ℝ) ∂μ :=
      integral_add (hfSq.sub hTwo) (integrable_const 1)
    _ = _ := by
      rw [integral_sub hfSq hTwo, integral_const_mul, hnorm, integral_const, measureReal_univ_eq_one, smul_eq_mul]
      ring

theorem unitMeasureL1Square (μ : Measure X) [IsProbabilityMeasure μ] (g : X → ℝ)
    (hg : Integrable g μ) (hgSq : Integrable (fun x => g x ^ 2) μ) :
    (∫ x, |g x| ∂μ) ≤ Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  let c : ℝ := ∫ x, |g x| ∂μ
  have hc : 0 ≤ c := integral_nonneg fun x => abs_nonneg _
  have hAbsInt : Integrable (fun x => |g x|) μ := hg.abs
  have hTwo := hAbsInt.const_mul (2 * c)
  have heq : (fun x => (|g x| - c) ^ 2) = fun x => g x ^ 2 - (2 * c) * |g x| + c ^ 2 := by
    funext x
    rw [sub_sq, sq_abs]
    ring
  have hnonneg : 0 ≤ ∫ x, (|g x| - c) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hcalc : (∫ x, (|g x| - c) ^ 2 ∂μ) = (∫ x, g x ^ 2 ∂μ) - c ^ 2 := by
    rw [heq]
    calc
      _ = (∫ x, g x ^ 2 - (2 * c) * |g x| ∂μ) + ∫ _ : X, c ^ 2 ∂μ :=
        integral_add (hgSq.sub hTwo) (integrable_const (c ^ 2))
      _ = _ := by
        rw [integral_sub hgSq hTwo, integral_const_mul, integral_const, measureReal_univ_eq_one, smul_eq_mul]
        change (∫ x, g x ^ 2 ∂μ) - (2 * c) * c + 1 * c ^ 2 = _
        ring
  have hs : c ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by linarith
  change c ≤ _
  apply (sq_le_sq₀ hc (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]
  exact hs

def eventDistance (P Q : Measure X) (δ : ℝ) : Prop :=
  ∀ s : Set X, MeasurableSet s → |P.real s - Q.real s| ≤ δ

theorem eventDistanceSymm (P Q : Measure X) (δ : ℝ) (h : eventDistance P Q δ) :
    eventDistance Q P δ := by
  intro s hs
  rw [abs_sub_comm]
  exact h s hs

theorem eventDistanceTrans (P Q R : Measure X) (a b : ℝ)
    (hpq : eventDistance P Q a) (hqr : eventDistance Q R b) : eventDistance P R (a + b) := by
  intro s hs
  calc
    _ = |(P.real s - Q.real s) + (Q.real s - R.real s)| := by congr 1; ring
    _ ≤ |P.real s - Q.real s| + |Q.real s - R.real s| := abs_add_le _ _
    _ ≤ _ := add_le_add (hpq s hs) (hqr s hs)

theorem eventDistanceMono (P Q : Measure X) (a b : ℝ) (h : eventDistance P Q a) (hab : a ≤ b) :
    eventDistance P Q b := fun s hs => (h s hs).trans hab

-- For the reference probability Q, f is the alternative's density.
theorem eventDistanceFromDensity (P Q : Measure X) [IsProbabilityMeasure Q] (f : X → ℝ)
    (hf : Integrable f Q) (hfSq : Integrable (fun x => f x ^ 2) Q)
    (hnorm : (∫ x, f x ∂Q) = 1)
    (hdensity : ∀ s : Set X, MeasurableSet s → P.real s = ∫ x in s, f x ∂Q) :
    eventDistance P Q (Real.sqrt ((∫ x, f x ^ 2 ∂Q) - 1) / 2) := by
  let g : X → ℝ := fun x => f x - 1
  have hg : Integrable g Q := hf.sub (integrable_const 1)
  have hgZero : (∫ x, g x ∂Q) = 0 := by
    unfold g
    rw [integral_sub hf (integrable_const 1), hnorm, integral_const, measureReal_univ_eq_one, smul_eq_mul]
    norm_num
  have hsquare := centeredSquareIntegral Q f hf hfSq hnorm
  have hgSq : Integrable (fun x => g x ^ 2) Q := hsquare.1
  have hgIntSq : (∫ x, g x ^ 2 ∂Q) = (∫ x, f x ^ 2 ∂Q) - 1 := hsquare.2
  have hL1 := unitMeasureL1Square Q g hg hgSq
  rw [hgIntSq] at hL1
  intro s hs
  have hgap : P.real s - Q.real s = ∫ x in s, g x ∂Q := by
    unfold g
    rw [integral_sub hf.integrableOn (integrable_const 1).integrableOn, setIntegral_const,
      smul_eq_mul, mul_one, ← hdensity s hs]
  have hComplement : (∫ x in sᶜ, g x ∂Q) = -(∫ x in s, g x ∂Q) := by
    rw [setIntegral_compl hs hg, hgZero, zero_sub]
  have h1 := abs_integral_le_integral_abs (μ := Q.restrict s) (f := g)
  have h2 := abs_integral_le_integral_abs (μ := Q.restrict sᶜ) (f := g)
  rw [hComplement, abs_neg] at h2
  have hPart := integral_add_compl hs hg.abs
  rw [hgap]
  linarith

theorem eventDistanceFromExp (P Q : Measure X) [IsProbabilityMeasure Q] (f : X → ℝ) (b : ℝ)
    (hf : Integrable f Q) (hfSq : Integrable (fun x => f x ^ 2) Q)
    (hnorm : (∫ x, f x ∂Q) = 1)
    (hdensity : ∀ s : Set X, MeasurableSet s → P.real s = ∫ x in s, f x ∂Q)
    (hb : 0 ≤ b) (hbSmall : b ≤ 1 / 2) (hSecond : (∫ x, f x ^ 2 ∂Q) ≤ Real.exp b) :
    eventDistance P Q (Real.sqrt (2 * b) / 2) := by
  apply eventDistanceMono P Q _ _ (eventDistanceFromDensity P Q f hf hfSq hnorm hdensity)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.sqrt_le_sqrt
  linarith only [hSecond, expIncrementLeTwo b hb hbSmall]

section FiniteMixture

variable {B : Type*} [Fintype B]

noncomputable def mixtureRatio (mass : B → ℝ) (ratio : B → X → ℝ) (x : X) : ℝ :=
  ∑ b, mass b * ratio b x

noncomputable def crossTerm (mass : B → ℝ) (ratio : B → X → ℝ) (b c : B) (x : X) : ℝ :=
  (mass b * mass c) * (ratio b x * ratio c x)

theorem finiteMixtureMoments (Q : Measure X) (mass : B → ℝ) (ratio : B → X → ℝ)
    (hnorm : ∑ b, mass b = 1)
    (hRatioInt : ∀ b, Integrable (ratio b) Q)
    (hRatioNorm : ∀ b, (∫ x, ratio b x ∂Q) = 1)
    (hCrossInt : ∀ b c, Integrable (fun x => ratio b x * ratio c x) Q) :
    Integrable (mixtureRatio mass ratio) Q ∧
    (∫ x, mixtureRatio mass ratio x ∂Q) = 1 ∧
    Integrable (fun x => mixtureRatio mass ratio x ^ 2) Q ∧
    (∫ x, mixtureRatio mass ratio x ^ 2 ∂Q) =
      ∑ b, ∑ c, mass b * mass c * (∫ x, ratio b x * ratio c x ∂Q) := by
  classical
  have hInt : ∀ b : B, Integrable (fun x => mass b * ratio b x) Q :=
    fun b => (hRatioInt b).const_mul _
  have hMix : Integrable (mixtureRatio mass ratio) Q :=
    integrable_finset_sum Finset.univ (fun b _ => hInt b)
  have hMixNorm : (∫ x, mixtureRatio mass ratio x ∂Q) = 1 := by
    unfold mixtureRatio
    rw [integral_finset_sum Finset.univ (fun b _ => hInt b)]
    simp_rw [integral_const_mul, hRatioNorm, mul_one]
    exact hnorm
  have hCross : ∀ b c : B, Integrable (crossTerm mass ratio b c) Q :=
    fun b c => (hCrossInt b c).const_mul _
  have hInner : ∀ b : B, Integrable (fun x => ∑ c, crossTerm mass ratio b c x) Q :=
    fun b => integrable_finset_sum Finset.univ (fun c _ => hCross b c)
  have heq : (fun x => mixtureRatio mass ratio x ^ 2) =
      fun x => ∑ b, ∑ c, crossTerm mass ratio b c x := by
    funext x
    unfold mixtureRatio crossTerm
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  refine ⟨hMix, hMixNorm, ?_, ?_⟩
  · rw [heq]
    exact integrable_finset_sum Finset.univ (fun b _ => hInner b)
  · rw [heq, integral_finset_sum Finset.univ (fun b _ => hInner b)]
    apply Finset.sum_congr rfl
    intro b _
    rw [integral_finset_sum Finset.univ (fun c _ => hCross b c)]
    apply Finset.sum_congr rfl
    intro c _
    unfold crossTerm
    rw [integral_const_mul]

end FiniteMixture

section WeakComparison

variable {I : Type*} [Fintype I] [DecidableEq I]

-- Each fixed mask's log likelihood has the one-observation Gaussian moment,
-- raised to the iid sample size. The preceding action-sum theorem computes this
-- product exactly once independent reward-coordinate integration is supplied.
theorem weakMixtureEventDistance (P Q : Measure X) [IsProbabilityMeasure Q]
    (p q a : I → ℝ) (n : ℕ) (ratio : (I → Bool) → X → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (ha : ∀ i, (a i) ^ 2 ≤ 1 / 2)
    (hza : ∀ i, ((n : ℝ) * p i) * (a i) ^ 2 ≤ 1 / 4)
    (hSmall : exposure p q a n ≤ 1 / 8)
    (hRatioInt : ∀ b, Integrable (ratio b) Q)
    (hRatioNorm : ∀ b, (∫ x, ratio b x ∂Q) = 1)
    (hCrossInt : ∀ b c, Integrable (fun x => ratio b x * ratio c x) Q)
    (hIID : ∀ b c, (∫ x, ratio b x * ratio c x ∂Q) =
      (pairOneMoment p a (fun i => (b i, c i))) ^ n)
    (hdensity : ∀ s : Set X, MeasurableSet s →
      P.real s = ∫ x in s, mixtureRatio (maskMass q) ratio x ∂Q) :
    eventDistance P Q (Real.sqrt (2 * exposure p q a n)) := by
  let T := exposure p q a n
  have hT : 0 ≤ T := by
    unfold T exposure
    exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp i)) (sq_nonneg _)
  have hMix := finiteMixtureMoments Q (maskMass q) ratio (maskMassNormalization q) hRatioInt hRatioNorm hCrossInt
  have hSecond : (∫ x, mixtureRatio (maskMass q) ratio x ^ 2 ∂Q) ≤ Real.exp (4 * T) := by
    rw [hMix.2.2.2]
    simp_rw [hIID]
    rw [pairMomentAsMaskSum]
    exact pairMomentExposureBound p q a n hp hq ha hza
  have hTV := eventDistanceFromExp P Q (mixtureRatio (maskMass q) ratio) (4 * T)
    hMix.1 hMix.2.2.1 hMix.2.1 hdensity (by positivity) (by linarith) hSecond
  apply eventDistanceMono P Q _ _ hTV
  change Real.sqrt (2 * (4 * T)) / 2 ≤ Real.sqrt (2 * T)
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring_nf
  exact le_rfl

theorem iidWeakMixtureEventDistance (Q : Measure X) [IsProbabilityMeasure Q]
    (p q a : I → ℝ) (n : ℕ) (P : Measure (SampleLog X n))
    (action : X → I) (score : X → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hpNorm : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (ha : ∀ i, (a i) ^ 2 ≤ 1 / 2)
    (hza : ∀ i, ((n : ℝ) * p i) * (a i) ^ 2 ≤ 1 / 4)
    (hSmall : exposure p q a n ≤ 1 / 8)
    (hMeas : ∀ i, MeasurableSet {x | action x = i})
    (hMGF : ∀ i t, (∫ x in {x | action x = i}, Real.exp (t * score x) ∂Q) =
      p i * Real.exp (t ^ 2 / 2))
    (hCrossInt : ∀ b c : I → Bool, Integrable (fun x =>
      loggedLocationRatio action score (fun i => negativeShift (a i) (b i)) x *
      loggedLocationRatio action score (fun i => negativeShift (a i) (c i)) x) Q)
    (hdensity : ∀ s : Set (SampleLog X n), MeasurableSet s → P.real s = ∫ data in s,
      mixtureRatio (maskMass q) (fun b => sampleLogWeight
        (loggedLocationRatio action score (fun i => negativeShift (a i) (b i))) n) data ∂sampleLogMeasure Q n) :
    eventDistance P (sampleLogMeasure Q n) (Real.sqrt (2 * exposure p q a n)) := by
  let single : (I → Bool) → X → ℝ := fun b => loggedLocationRatio action score (fun i => negativeShift (a i) (b i))
  let ratio : (I → Bool) → SampleLog X n → ℝ := fun b => sampleLogWeight (single b) n
  have hSingleZero : single (fun _ => false) = (fun _ => 1) := by
    funext x
    simp [single, loggedLocationRatio, locationRatio, negativeShift]
  have hSingleInt (b : I → Bool) : Integrable (single b) Q := by
    have h : Integrable (fun x => single b x * single (fun _ => false) x) Q := hCrossInt b (fun _ => false)
    simpa [hSingleZero] using h
  have hSingleNorm (b : I → Bool) : (∫ x, single b x ∂Q) = 1 := by
    have h := oneLoggedPairMoment Q action score p (fun i => negativeShift (a i) (b i))
      (fun i => negativeShift (a i) false) hMeas (hCrossInt b (fun _ => false)) hMGF
    change (∫ x, single b x * single (fun _ => false) x ∂Q) =
      ∑ i, p i * Real.exp (negativeShift (a i) (b i) * negativeShift (a i) false) at h
    simpa [hSingleZero, negativeShift, hpNorm] using h
  have hRatioInt (b : I → Bool) : Integrable (ratio b) (sampleLogMeasure Q n) :=
    sampleLogWeightIntegrable Q (single b) (hSingleInt b) n
  have hRatioNorm (b : I → Bool) : (∫ data, ratio b data ∂sampleLogMeasure Q n) = 1 := by
    unfold ratio
    rw [sampleLogWeightIntegral, hSingleNorm, one_pow]
  have hRatioCross (b c : I → Bool) : Integrable (fun data => ratio b data * ratio c data) (sampleLogMeasure Q n) := by
    have heq : (fun data => ratio b data * ratio c data) =
        sampleLogWeight (fun x => single b x * single c x) n := by
      funext data
      exact sampleLogWeightProduct (single b) (single c) n data
    rw [heq]
    exact sampleLogWeightIntegrable Q _ (hCrossInt b c) n
  have hIID (b c : I → Bool) : (∫ data, ratio b data * ratio c data ∂sampleLogMeasure Q n) =
      (pairOneMoment p a (fun i => (b i, c i))) ^ n :=
    iidLoggedMaskMoment Q action score p a b c n hpNorm hMeas (hCrossInt b c) hMGF
  exact weakMixtureEventDistance P (sampleLogMeasure Q n) p q a n ratio hp hq ha hza hSmall
    hRatioInt hRatioNorm hRatioCross hIID hdensity

omit [Fintype I] [DecidableEq I] in theorem weakDeterministicEventDistance (P Q : Measure X)
    [IsProbabilityMeasure Q] (p : I → ℝ) (weak : Finset I) (n : ℕ) (rho : ℝ) (ratio : X → ℝ)
    (hp : ∀ i ∈ weak, 0 ≤ p i) (hrho : rho ^ 2 ≤ 1 / 2)
    (hsmall : rho ^ 2 * ∑ i ∈ weak, (n : ℝ) * p i ≤ 1 / 8)
    (hf : Integrable ratio Q) (hSq : Integrable (fun x => ratio x ^ 2) Q)
    (hnorm : (∫ x, ratio x ∂Q) = 1)
    (hIID : (∫ x, ratio x ^ 2 ∂Q) = (1 + ∑ i ∈ weak, p i * (Real.exp (rho ^ 2) - 1)) ^ n)
    (hdensity : ∀ s : Set X, MeasurableSet s → P.real s = ∫ x in s, ratio x ∂Q) :
    eventDistance P Q (Real.sqrt (rho ^ 2 * ∑ i ∈ weak, (n : ℝ) * p i)) := by
  let T := rho ^ 2 * ∑ i ∈ weak, (n : ℝ) * p i
  have hT : 0 ≤ T := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i hi => mul_nonneg (Nat.cast_nonneg _) (hp i hi))
  have hSecond : (∫ x, ratio x ^ 2 ∂Q) ≤ Real.exp (2 * T) := by
    rw [hIID]
    exact deterministicShiftMoment p weak n rho hp hrho
  have hTV := eventDistanceFromExp P Q ratio (2 * T) hf hSq hnorm hdensity
    (by positivity) (by linarith) hSecond
  apply eventDistanceMono P Q _ _ hTV
  change Real.sqrt (2 * (2 * T)) / 2 ≤ Real.sqrt T
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hT]
  ring_nf
  exact le_rfl

theorem iidWeakDeterministicEventDistance (Q : Measure X) [IsProbabilityMeasure Q]
    (p : I → ℝ) (weak : Finset I) (rho : ℝ) (n : ℕ) (P : Measure (SampleLog X n))
    (action : X → I) (score : X → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hpNorm : ∑ i, p i = 1) (hrho : rho ^ 2 ≤ 1 / 2)
    (hSmall : rho ^ 2 * ∑ i ∈ weak, (n : ℝ) * p i ≤ 1 / 8)
    (hMeas : ∀ i, MeasurableSet {x | action x = i})
    (hMGF : ∀ i t, (∫ x in {x | action x = i}, Real.exp (t * score x) ∂Q) =
      p i * Real.exp (t ^ 2 / 2))
    (hInt : Integrable (loggedLocationRatio action score (fun i => if i ∈ weak then rho else 0)) Q)
    (hSq : Integrable (fun x => loggedLocationRatio action score (fun i => if i ∈ weak then rho else 0) x ^ 2) Q)
    (hdensity : ∀ s : Set (SampleLog X n), MeasurableSet s → P.real s = ∫ data in s,
      sampleLogWeight (loggedLocationRatio action score (fun i => if i ∈ weak then rho else 0)) n data ∂sampleLogMeasure Q n) :
    eventDistance P (sampleLogMeasure Q n) (Real.sqrt (rho ^ 2 * ∑ i ∈ weak, (n : ℝ) * p i)) := by
  let shift : I → ℝ := fun i => if i ∈ weak then rho else 0
  let single := loggedLocationRatio action score shift
  let ratio := sampleLogWeight single n
  have hZero : loggedLocationRatio action score (fun _ => 0) = (fun _ => 1) := by
    funext x
    simp [loggedLocationRatio, locationRatio]
  have hSingleNorm : (∫ x, single x ∂Q) = 1 := by
    have hCross : Integrable (fun x => single x * loggedLocationRatio action score (fun _ => 0) x) Q := by
      simpa [hZero] using hInt
    have h := oneLoggedPairMoment Q action score p shift (fun _ => 0) hMeas hCross hMGF
    simpa [single, hZero, hpNorm] using h
  have hCross : Integrable (fun x => single x * single x) Q := by simpa [pow_two] using hSq
  have hFormula : (∑ i, p i * Real.exp (shift i * shift i)) =
      1 + ∑ i ∈ weak, p i * (Real.exp (rho ^ 2) - 1) := by
    calc
      _ = ∑ i, (p i + if i ∈ weak then p i * (Real.exp (rho ^ 2) - 1) else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ weak
        · simp [shift, hi, pow_two]
          ring
        · simp [shift, hi]
      _ = _ := by rw [Finset.sum_add_distrib, hpNorm, ← Finset.sum_filter]; simp
  have hLogInt : Integrable ratio (sampleLogMeasure Q n) := sampleLogWeightIntegrable Q single hInt n
  have hLogNorm : (∫ data, ratio data ∂sampleLogMeasure Q n) = 1 := by
    unfold ratio
    rw [sampleLogWeightIntegral, hSingleNorm, one_pow]
  have hLogSq : Integrable (fun data => ratio data ^ 2) (sampleLogMeasure Q n) := by
    simp only [pow_two, ratio, sampleLogWeightProduct]
    exact sampleLogWeightIntegrable Q _ hCross n
  have hIID : (∫ data, ratio data ^ 2 ∂sampleLogMeasure Q n) =
      (1 + ∑ i ∈ weak, p i * (Real.exp (rho ^ 2) - 1)) ^ n := by
    unfold ratio
    rw [show (fun data => sampleLogWeight single n data ^ 2) =
      (fun data => sampleLogWeight single n data * sampleLogWeight single n data) from funext fun _ => pow_two _]
    rw [sampleLogPairIntegral, oneLoggedPairMoment Q action score p shift shift hMeas hCross hMGF, hFormula]
  exact weakDeterministicEventDistance P (sampleLogMeasure Q n) p weak n rho ratio
    (fun i _ => hp i) hrho hSmall hLogInt hLogSq hLogNorm hIID hdensity

end WeakComparison

theorem eventDistanceConditioned (conditioned base : Measure X) [IsProbabilityMeasure base]
    (keep : Set X) (hKeep : MeasurableSet keep) (hPositive : 0 < base.real keep)
    (hCond : ∀ s : Set X, MeasurableSet s → conditioned.real s =
      base.real (s ∩ keep) / base.real keep) :
    eventDistance conditioned base (base.real keepᶜ) := by
  have hKeepCompl : base.real keepᶜ = 1 - base.real keep := by
    rw [measureReal_compl hKeep, measureReal_univ_eq_one]
  have hKeepNonneg : 0 ≤ 1 - base.real keep := by rw [← hKeepCompl]; exact measureReal_nonneg
  intro s hs
  have hPart := measureReal_inter_add_diff (μ := base) (s := s) hKeep
  have hOtherNonneg : 0 ≤ base.real (s \ keep) := measureReal_nonneg
  have hOtherBound : base.real (s \ keep) ≤ base.real keepᶜ :=
    measureReal_mono fun _ hx => hx.2
  have hFractionNonneg : 0 ≤ base.real (s ∩ keep) / base.real keep :=
    div_nonneg measureReal_nonneg hPositive.le
  have hFractionOne : base.real (s ∩ keep) / base.real keep ≤ 1 := by
    apply (div_le_iff₀ hPositive).mpr
    simpa only [one_mul] using (measureReal_mono (μ := base) Set.inter_subset_right)
  have hProdNonneg : 0 ≤ (base.real (s ∩ keep) / base.real keep) * (1 - base.real keep) :=
    mul_nonneg hFractionNonneg hKeepNonneg
  have hProdBound : (base.real (s ∩ keep) / base.real keep) * (1 - base.real keep) ≤ 1 - base.real keep := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hFractionOne hKeepNonneg
  have hDiff : conditioned.real s - base.real s =
      (base.real (s ∩ keep) / base.real keep) * (1 - base.real keep) - base.real (s \ keep) := by
    rw [hCond s hs, ← hPart]
    field_simp
    ring
  rw [hDiff]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem eventDistanceMap {Y : Type*} [MeasurableSpace Y] (P Q : Measure X) (f : X → Y) (δ : ℝ)
    (hMeas : Measurable f) (hTV : eventDistance P Q δ) :
    eventDistance (Measure.map f P) (Measure.map f Q) δ := by
  intro s hs
  simp only [Measure.real, Measure.map_apply hMeas hs]
  exact hTV (f ⁻¹' s) (hMeas hs)

theorem momentCostBound (A L : ℝ) (degree : ℕ) (hA : 0 ≤ A) (hL : 5 ≤ L)
    (hd : 4 * L ≤ (degree : ℝ)) (hAExp : A ≤ Real.exp L / 200) :
    A / (2 : ℝ) ^ degree + A * Real.exp (-4 * L) ≤ 1 / 1000 := by
  have heHalf : Real.exp (1 / 2) ≤ 2 := by
    have hv := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num at hv
    exact hv
  have hPow : Real.exp ((degree : ℝ) / 2) ≤ (2 : ℝ) ^ degree := by
    calc
      _ = Real.exp ((degree : ℝ) * (1 / 2)) := by congr 1; ring
      _ = (Real.exp (1 / 2)) ^ degree := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) heHalf _
  have hInv : (1 : ℝ) / 2 ^ degree ≤ Real.exp (-(degree : ℝ) / 2) := by
    calc
      _ ≤ 1 / Real.exp ((degree : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hPow
      _ = _ := by rw [one_div, ← Real.exp_neg]; congr 1; ring
  have hInvL : Real.exp (-(degree : ℝ) / 2) ≤ Real.exp (-2 * L) :=
    Real.exp_le_exp.mpr (by linarith)
  have hFirst : A / (2 : ℝ) ^ degree ≤ Real.exp (-L) / 200 := by
    calc
      _ = A * (1 / 2 ^ degree) := by ring
      _ ≤ A * Real.exp (-2 * L) := mul_le_mul_of_nonneg_left (hInv.trans hInvL) hA
      _ ≤ Real.exp L / 200 * Real.exp (-2 * L) := mul_le_mul_of_nonneg_right hAExp (Real.exp_nonneg _)
      _ = _ := by
        rw [div_mul_eq_mul_div, ← Real.exp_add]
        congr 2
        ring
  have hSecond : A * Real.exp (-4 * L) ≤ Real.exp (-L) / 200 := by
    calc
      _ ≤ Real.exp L / 200 * Real.exp (-4 * L) := mul_le_mul_of_nonneg_right hAExp (Real.exp_nonneg _)
      _ = Real.exp (-3 * L) / 200 := by
        rw [div_mul_eq_mul_div, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have hExpL : (10 : ℝ) ≤ Real.exp L := by
    have hHalf : (7 / 2 : ℝ) ≤ Real.exp (L / 2) := by linarith [Real.add_one_le_exp (L / 2)]
    calc
      _ ≤ (7 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp (L / 2)) ^ 2 := (sq_le_sq₀ (by norm_num) (Real.exp_nonneg _)).mpr hHalf
      _ = _ := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hNegL : Real.exp (-L) ≤ 1 / 10 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hExpL
  linarith only [hFirst, hSecond, hNegL]

theorem auditCombinedDistance
    (conditionedZero priorZero referenceZero referenceOne priorOne conditionedOne : Measure X)
    (T middle rejectZero rejectOne : ℝ)
    (hT : 0 ≤ T) (hTSmall : T ≤ 1 / 100000000000000000000)
    (hMiddleSmall : middle ≤ 1 / 1000) (hRejectZero : rejectZero ≤ 2 / 1000) (hRejectOne : rejectOne ≤ 1 / 1000)
    (hZero : eventDistance priorZero referenceZero (Real.sqrt (2 * T)))
    (hMiddle : eventDistance referenceZero referenceOne middle)
    (hOne : eventDistance priorOne referenceOne (Real.sqrt T))
    (hCondZero : eventDistance conditionedZero priorZero rejectZero)
    (hCondOne : eventDistance conditionedOne priorOne rejectOne) :
    eventDistance conditionedZero conditionedOne (1 / 10) := by
  have h01 := eventDistanceTrans conditionedZero priorZero referenceZero _ _ hCondZero hZero
  have h02 := eventDistanceTrans conditionedZero referenceZero referenceOne _ _ h01 hMiddle
  have h03 := eventDistanceTrans conditionedZero referenceOne priorOne _ _ h02
    (eventDistanceSymm priorOne referenceOne _ hOne)
  have h04 := eventDistanceTrans conditionedZero priorOne conditionedOne _ _ h03
    (eventDistanceSymm conditionedOne priorOne _ hCondOne)
  have hsqrt : Real.sqrt T ≤ 1 / 10000000000 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt hT]
    nlinarith only [hTSmall]
  have hsqrtTwo : Real.sqrt (2 * T) ≤ 2 / 10000000000 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [hTSmall]
  apply eventDistanceMono conditionedZero conditionedOne _ _ h04
  linarith only [hsqrt, hsqrtTwo, hMiddleSmall, hRejectZero, hRejectOne]

end MeasureComparison

end FrontierRL.Offline.Weak

namespace FrontierRL.Offline.Transfer

open MeasureTheory Set Finset
open scoped BigOperators

section FiniteAction

variable {I : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]

noncomputable def actionMeasure (p : I → ℝ) : Measure I :=
  ∑ i, ENNReal.ofReal (p i) • Measure.dirac i

omit [DecidableEq I] [MeasurableSingletonClass I] in theorem actionMeasureProbability (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hNorm : ∑ i, p i = 1) : IsProbabilityMeasure (actionMeasure p) := by
  constructor
  unfold actionMeasure
  rw [Measure.finset_sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), hNorm, ENNReal.ofReal_one]

omit [DecidableEq I] [MeasurableSingletonClass I] in theorem actionMeasureSingleton (p : I → ℝ) (i : I)
    (hs : MeasurableSet ({i} : Set I)) : actionMeasure p {i} = ENNReal.ofReal (p i) := by
  classical
  unfold actionMeasure
  rw [Measure.finset_sum_apply, Finset.sum_eq_single i]
  · rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton i), mul_one]
  · intro j _ hj
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' j hs]
    simp [hj]
  · simp

omit [DecidableEq I] in theorem actionMeasureSingletonReal (p : I → ℝ) (i : I) (hp : 0 ≤ p i) :
    (actionMeasure p).real {i} = p i := by
  unfold Measure.real
  rw [actionMeasureSingleton p i (measurableSet_singleton i), ENNReal.toReal_ofReal hp]

noncomputable def referenceDraw (p : I → ℝ) (c : ℝ) : Measure (I × ℝ) :=
  (actionMeasure p).prod (centeredGaussianReference 1 c)

noncomputable def shiftedDraw (p : I → ℝ) (c : ℝ) (shift : I → ℝ) : Measure (I × ℝ) :=
  ((actionMeasure p).prod volume).withDensity (fun x => ENNReal.ofReal (centeredGaussianDensity 1 c (x.2 - shift x.1)))

noncomputable def drawRatio (shift : I → ℝ) : I × ℝ → ℝ :=
  Weak.loggedLocationRatio Prod.fst Prod.snd shift

omit [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I] in theorem drawRatioNonneg (shift : I → ℝ) (x : I × ℝ) :
    0 ≤ drawRatio shift x := Real.exp_nonneg _

omit [DecidableEq I] in theorem drawRatioMeasurable (shift : I → ℝ) : Measurable (drawRatio shift) := by
  have hshift : Measurable (fun x : I × ℝ => shift x.1) := (measurable_of_finite shift).comp measurable_fst
  unfold drawRatio Weak.loggedLocationRatio Weak.locationRatio
  exact Real.continuous_exp.measurable.comp ((hshift.mul measurable_snd).sub ((hshift.pow_const 2).div_const 2))

omit [DecidableEq I] [MeasurableSingletonClass I] in theorem referenceDrawProbability (p : I → ℝ) (c : ℝ) (hp : ∀ i, 0 ≤ p i) (hpNorm : ∑ i, p i = 1)
    (hc : 0 ≤ c) (hcInt : Integrable (centeredGaussianDensity 1 c) volume)
    (hcNorm : (∫ x : ℝ, centeredGaussianDensity 1 c x) = 1) :
    IsProbabilityMeasure (referenceDraw p c) := by
  letI := actionMeasureProbability p hp hpNorm
  letI := (checkedNormalizedGaussianDensityMGF 1 c (by norm_num) hc hcInt hcNorm).1
  exact inferInstanceAs (IsProbabilityMeasure ((actionMeasure p).prod (centeredGaussianReference 1 c)))

omit [DecidableEq I] in theorem referenceDrawMGF (p : I → ℝ) (c : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hc : 0 ≤ c) (hcInt : Integrable (centeredGaussianDensity 1 c) volume)
    (hcNorm : (∫ x : ℝ, centeredGaussianDensity 1 c x) = 1) :
    ∀ i t, (∫ x in {x : I × ℝ | x.1 = i}, Real.exp (t * x.2) ∂ referenceDraw p c) =
      p i * Real.exp (t ^ 2 / 2) := by
  intro i t
  have hG := checkedNormalizedGaussianDensityMGF 1 c (by norm_num) hc hcInt hcNorm
  letI := hG.1
  have hset : {x : I × ℝ | x.1 = i} = ({i} : Set I) ×ˢ (Set.univ : Set ℝ) := by
    ext x
    simp
  rw [hset, referenceDraw]
  calc
    _ = ∫ x in ({i} : Set I) ×ˢ (Set.univ : Set ℝ), (1 : ℝ) * Real.exp (t * x.2)
      ∂(actionMeasure p).prod (centeredGaussianReference 1 c) := by simp
    _ = (∫ _ in ({i} : Set I), (1 : ℝ) ∂actionMeasure p) *
      (∫ x in (Set.univ : Set ℝ), Real.exp (t * x) ∂centeredGaussianReference 1 c) :=
      setIntegral_prod_mul (fun _ : I => (1 : ℝ)) (fun x : ℝ => Real.exp (t * x)) _ _
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, mul_one, actionMeasureSingletonReal p i (hp i), setIntegral_univ]
      simpa using congrArg (fun y : ℝ => p i * y) (hG.2 t).2

omit [DecidableEq I] in theorem referenceDrawCrossIntegrable (p : I → ℝ) (c : ℝ) (u v : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hpNorm : ∑ i, p i = 1)
    (hc : 0 ≤ c) (hcInt : Integrable (centeredGaussianDensity 1 c) volume)
    (hcNorm : (∫ x : ℝ, centeredGaussianDensity 1 c x) = 1) :
    Integrable (fun x => drawRatio u x * drawRatio v x) (referenceDraw p c) := by
  letI := actionMeasureProbability p hp hpNorm
  have hG := checkedNormalizedGaussianDensityMGF 1 c (by norm_num) hc hcInt hcNorm
  letI := hG.1
  let fiber : I → Set (I × ℝ) := fun i => {x | x.1 = i}
  have hCover : (⋃ i, fiber i) = Set.univ := by ext x; simp [fiber]
  have hMeas (i : I) : MeasurableSet (fiber i) := measurable_fst (measurableSet_singleton i)
  have hFiber (i : I) : IntegrableOn (fun x => drawRatio u x * drawRatio v x) (fiber i) (referenceDraw p c) := by
    have hFixed := Likelihood.likelihood_product_integrable (centeredGaussianReference 1 c) 1 (u i) (v i) id hG.2
    have hProd : Integrable (fun x : I × ℝ =>
        Likelihood.likelihood 1 (u i) id x.2 * Likelihood.likelihood 1 (v i) id x.2) (referenceDraw p c) := by
      simpa [referenceDraw] using (integrable_const (1 : ℝ) (μ := actionMeasure p)).mul_prod hFixed
    refine hProd.integrableOn.congr_fun ?_ (hMeas i)
    intro x hx
    have hx' : x.1 = i := hx
    unfold drawRatio Weak.loggedLocationRatio Weak.locationRatio Likelihood.likelihood
    dsimp only
    rw [hx']
    simp
  have hUnion := (integrableOn_finite_iUnion).mpr hFiber
  rw [hCover, integrableOn_univ] at hUnion
  exact hUnion

omit [DecidableEq I] in theorem shiftedDrawDensity (p : I → ℝ) (c : ℝ) (shift : I → ℝ) (hc : 0 ≤ c) :
    shiftedDraw p c shift = (referenceDraw p c).withDensity (fun z => ENNReal.ofReal (drawRatio shift z)) := by
  have hdensMeas : Measurable (fun x : ℝ => ENNReal.ofReal (centeredGaussianDensity 1 c x)) := by
    unfold centeredGaussianDensity
    exact (continuous_const.mul (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const _))).measurable.ennreal_ofReal
  unfold shiftedDraw referenceDraw centeredGaussianReference
  rw [prod_withDensity_right hdensMeas]
  have hf : Measurable (fun z : I × ℝ => ENNReal.ofReal (centeredGaussianDensity 1 c z.2)) :=
    hdensMeas.comp measurable_snd
  rw [← withDensity_mul _ hf (drawRatioMeasurable shift).ennreal_ofReal]
  congr 1
  funext z
  have hnonneg : 0 ≤ centeredGaussianDensity 1 c z.2 := mul_nonneg hc (Real.exp_nonneg _)
  have hRatio : Likelihood.likelihood 1 (shift z.1) id z.2 = drawRatio shift z := by
    simp [drawRatio, Weak.loggedLocationRatio, Weak.locationRatio, Likelihood.likelihood]
  change ENNReal.ofReal (centeredGaussianDensity 1 c (z.2 - shift z.1)) =
    ENNReal.ofReal (centeredGaussianDensity 1 c z.2) * ENNReal.ofReal (drawRatio shift z)
  rw [density_shift_product, ENNReal.ofReal_mul hnonneg, hRatio]

end FiniteAction

section DensityLog

variable {X : Type*} [MeasurableSpace X]

theorem densityMeasureProbability (Q : Measure X) (f : X → ℝ) (hfInt : Integrable f Q)
    (hfNonneg : ∀ x, 0 ≤ f x) (hfNorm : (∫ x, f x ∂Q) = 1) :
    IsProbabilityMeasure (Q.withDensity (fun x => ENNReal.ofReal (f x))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hfInt (ae_of_all _ hfNonneg), hfNorm, ENNReal.ofReal_one]

theorem densityMeasureEvent (Q : Measure X) (f : X → ℝ) (hfInt : Integrable f Q)
    (hfNonneg : ∀ x, 0 ≤ f x) (s : Set X) (hs : MeasurableSet s) :
    (Q.withDensity (fun x => ENNReal.ofReal (f x))).real s = ∫ x in s, f x ∂Q := by
  unfold Measure.real
  rw [withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hfInt.integrableOn (ae_of_all _ hfNonneg),
    ENNReal.toReal_ofReal (integral_nonneg hfNonneg)]

theorem logRatioMeasurable (f : X → ℝ) (hf : Measurable f) (n : ℕ) :
    Measurable (Weak.sampleLogWeight f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (hf.comp measurable_fst).mul (ih.comp measurable_snd)

omit [MeasurableSpace X] in theorem logRatioNonneg (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (n : ℕ) :
    ∀ data, 0 ≤ Weak.sampleLogWeight f n data := by
  induction n with
  | zero => intro _; norm_num [Weak.sampleLogWeight]
  | succ n ih => intro data; exact mul_nonneg (hf data.1) (ih data.2)

theorem logDensity (Q : Measure X) [IsProbabilityMeasure Q] (f : X → ℝ)
    (hfMeas : Measurable f) (hfNonneg : ∀ x, 0 ≤ f x) (n : ℕ) :
    Weak.sampleLogMeasure (Q.withDensity (fun x => ENNReal.ofReal (f x))) n =
      (Weak.sampleLogMeasure Q n).withDensity (fun data => ENNReal.ofReal (Weak.sampleLogWeight f n data)) := by
  induction n with
  | zero => simp [Weak.sampleLogMeasure, Weak.sampleLogWeight]
  | succ n ih =>
    change (Q.withDensity (fun x => ENNReal.ofReal (f x))).prod
      (Weak.sampleLogMeasure (Q.withDensity (fun x => ENNReal.ofReal (f x))) n) =
      (Q.prod (Weak.sampleLogMeasure Q n)).withDensity
        (fun data : X × Weak.SampleLog X n => ENNReal.ofReal (f data.1 * Weak.sampleLogWeight f n data.2))
    rw [ih, prod_withDensity hfMeas.ennreal_ofReal (logRatioMeasurable f hfMeas n).ennreal_ofReal]
    congr 1
    funext data
    rw [ENNReal.ofReal_mul (hfNonneg data.1)]

end DensityLog

section FiniteMixtures

variable {X B : Type*} [MeasurableSpace X] [Fintype B]

noncomputable def finiteMeasureMixture (mass : B → ℝ) (law : B → Measure X) : Measure X :=
  ∑ b, ENNReal.ofReal (mass b) • law b

theorem finiteMixtureProbability (mass : B → ℝ) (law : B → Measure X)
    (hMass : ∀ b, 0 ≤ mass b) (hNorm : ∑ b, mass b = 1) [∀ b, IsProbabilityMeasure (law b)] :
    IsProbabilityMeasure (finiteMeasureMixture mass law) := by
  constructor
  unfold finiteMeasureMixture
  rw [Measure.finset_sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hMass b), hNorm, ENNReal.ofReal_one]

theorem finiteMixtureEventMass (mass : B → ℝ) (law : B → Measure X) [∀ b, IsProbabilityMeasure (law b)]
    (hMass : ∀ b, 0 ≤ mass b) (s : Set X) :
    (finiteMeasureMixture mass law).real s = ∑ b, mass b * (law b).real s := by
  unfold finiteMeasureMixture Measure.real
  rw [Measure.finset_sum_apply]
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro b _
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hMass b)]
  · intro b _
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

theorem finiteMixtureDensityEvent (Q : Measure X) (mass : B → ℝ) (law : B → Measure X)
    [∀ b, IsProbabilityMeasure (law b)] (ratio : B → X → ℝ)
    (hMass : ∀ b, 0 ≤ mass b) (hInt : ∀ b, Integrable (ratio b) Q)
    (hDensity : ∀ b s, MeasurableSet s → (law b).real s = ∫ x in s, ratio b x ∂Q)
    (s : Set X) (hs : MeasurableSet s) :
    (finiteMeasureMixture mass law).real s = ∫ x in s, Weak.mixtureRatio mass ratio x ∂Q := by
  rw [finiteMixtureEventMass mass law hMass s]
  unfold Weak.mixtureRatio
  rw [integral_finset_sum Finset.univ (fun b _ => (hInt b).integrableOn.const_mul (mass b))]
  apply Finset.sum_congr rfl
  intro b _
  rw [hDensity b s hs, integral_const_mul]

theorem finiteMixtureComparison (mass : B → ℝ) (P Q : B → Measure X)
    [∀ b, IsProbabilityMeasure (P b)] [∀ b, IsProbabilityMeasure (Q b)]
    (hMass : ∀ b, 0 ≤ mass b) (hNorm : ∑ b, mass b = 1) (δ : ℝ)
    (hBound : ∀ b, Weak.eventDistance (P b) (Q b) δ) :
    Weak.eventDistance (finiteMeasureMixture mass P) (finiteMeasureMixture mass Q) δ := by
  intro s hs
  rw [finiteMixtureEventMass mass P hMass s, finiteMixtureEventMass mass Q hMass s,
    ← Finset.sum_sub_distrib]
  calc
    _ = |∑ b, mass b * ((P b).real s - (Q b).real s)| := by
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ ≤ ∑ b, |mass b * ((P b).real s - (Q b).real s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b, mass b * δ := by
      apply Finset.sum_le_sum
      intro b _
      rw [abs_mul, abs_of_nonneg (hMass b)]
      exact mul_le_mul_of_nonneg_left (hBound b s hs) (hMass b)
    _ = _ := by rw [← Finset.sum_mul, hNorm, one_mul]

end FiniteMixtures

section RandomizedTransfer

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem productEventMassIntegral (R : Measure Y) (P : Measure X) [IsProbabilityMeasure P]
    (s : Set (Y × X)) (hs : MeasurableSet s) :
    (R.prod P).real s = ∫ y, P.real (Prod.mk y ⁻¹' s) ∂R := by
  unfold Measure.real
  rw [Measure.prod_apply hs]
  exact (integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
    (ae_of_all _ (fun _ => measure_lt_top _ _))).symm

theorem eventDistanceProductSeed (R : Measure Y) (P Q : Measure X)
    [IsProbabilityMeasure R] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (δ : ℝ) (hTV : Weak.eventDistance P Q δ) : Weak.eventDistance (R.prod P) (R.prod Q) δ := by
  intro s hs
  rw [productEventMassIntegral R P s hs, productEventMassIntegral R Q s hs]
  have hP := Measure.integrable_measure_prodMk_left (μ := R) (ν := P) hs (measure_ne_top _ _)
  have hQ := Measure.integrable_measure_prodMk_left (μ := R) (ν := Q) hs (measure_ne_top _ _)
  rw [← integral_sub hP hQ]
  calc
    _ ≤ ∫ y, |P.real (Prod.mk y ⁻¹' s) - Q.real (Prod.mk y ⁻¹' s)| ∂R :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _ : Y, δ ∂R := by
      apply integral_mono (hP.sub hQ).abs (integrable_const _)
      intro y
      exact hTV (Prod.mk y ⁻¹' s) (measurable_prodMk_left hs)
    _ = _ := by simp [integral_const]

theorem eventDistanceProductRight (P Q : Measure X) (R : Measure Y)
    [IsProbabilityMeasure R] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (δ : ℝ) (hTV : Weak.eventDistance P Q δ) : Weak.eventDistance (P.prod R) (Q.prod R) δ := by
  have h := Weak.eventDistanceMap (R.prod P) (R.prod Q) Prod.swap δ measurable_swap
    (eventDistanceProductSeed R P Q δ hTV)
  simpa only [Measure.prod_swap] using h

theorem randomizedRecommendationTransfer {Arm : Type*} [MeasurableSpace Arm]
    (P Q : Measure X) (R : Measure Y) [IsProbabilityMeasure R] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (recommend : Y × X → Arm) (hMeas : Measurable recommend) (δ : ℝ) (hTV : Weak.eventDistance P Q δ) :
    Weak.eventDistance (Measure.map recommend (R.prod P)) (Measure.map recommend (R.prod Q)) δ :=
  Weak.eventDistanceMap (R.prod P) (R.prod Q) recommend δ hMeas (eventDistanceProductSeed R P Q δ hTV)

noncomputable def unitUniform : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance unitUniformProbability : IsProbabilityMeasure unitUniform := by
  constructor
  unfold unitUniform
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num

theorem unitUniformIicReal (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    unitUniform.real (Set.Iic x) = x := by
  unfold unitUniform Measure.real
  rw [Measure.restrict_apply measurableSet_Iic]
  have heq : Set.Iic x ∩ Set.Icc 0 1 = Set.Icc 0 x := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor <;> intro h
    · exact ⟨h.2.1, h.1⟩
    · exact ⟨h.2, h.1, h.2.trans h1⟩
  rw [heq, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal h0]

theorem boundedObservableEvent (P : Measure X) (f : X → ℝ) (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    (P.prod unitUniform).real {z : X × ℝ | z.2 ≤ f z.1} = ∫ x, f x ∂P := by
  let s : Set (X × ℝ) := {z : X × ℝ | z.2 ≤ f z.1}
  have hs : MeasurableSet s := measurableSet_le measurable_snd (hf.comp measurable_fst)
  change (P.prod unitUniform).real s = _
  rw [productEventMassIntegral P unitUniform s hs]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change unitUniform.real (Set.Iic (f x)) = f x
  exact unitUniformIicReal _ (h0 x) (h1 x)

theorem boundedObservableTransfer (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : X → ℝ) (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (δ : ℝ) (hTV : Weak.eventDistance P Q δ) :
    |(∫ x, f x ∂P) - (∫ x, f x ∂Q)| ≤ δ := by
  have h := eventDistanceProductRight P Q unitUniform δ hTV
  have hs : MeasurableSet {z : X × ℝ | z.2 ≤ f z.1} := measurableSet_le measurable_snd (hf.comp measurable_fst)
  have hbound := h _ hs
  rwa [boundedObservableEvent P f hf h0 h1, boundedObservableEvent Q f hf h0 h1] at hbound

theorem boundedIntegrable (P : Measure X) [IsProbabilityMeasure P] (f : X → ℝ) (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) : Integrable f P := by
  apply (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
  apply ae_of_all
  intro x
  simpa [Real.norm_eq_abs, abs_of_nonneg (h0 x)] using h1 x

theorem monotoneLossTransfer (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (oldLoss newLoss : X → ℝ) (hOld : Measurable oldLoss) (hNew : Measurable newLoss)
    (hOldRange : ∀ x, 0 ≤ oldLoss x ∧ oldLoss x ≤ 1)
    (hNewUpper : ∀ x, newLoss x ≤ 1) (hIncrease : ∀ x, oldLoss x ≤ newLoss x)
    (δ : ℝ) (hTV : Weak.eventDistance P Q δ) :
    (∫ x, oldLoss x ∂P) ≤ (∫ x, newLoss x ∂Q) + δ := by
  have hBound := boundedObservableTransfer P Q oldLoss hOld (fun x => (hOldRange x).1)
    (fun x => (hOldRange x).2) δ hTV
  have hOldInt := boundedIntegrable Q oldLoss hOld (fun x => (hOldRange x).1) (fun x => (hOldRange x).2)
  have hNewInt := boundedIntegrable Q newLoss hNew (fun x => (hOldRange x).1.trans (hIncrease x)) hNewUpper
  have hMono := integral_mono hOldInt hNewInt hIncrease
  linarith only [(abs_le.mp hBound).2, hMono]

end RandomizedTransfer

section GaussianModel

structure GaussianLogger (I : Type*) [Fintype I] where
  p : I → ℝ
  c : ℝ
  pNonneg : ∀ i, 0 ≤ p i
  pNorm : ∑ i, p i = 1
  cNonneg : 0 ≤ c
  cIntegrable : Integrable (centeredGaussianDensity 1 c) volume
  cNorm : (∫ x : ℝ, centeredGaussianDensity 1 c x) = 1

variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

noncomputable def modelReference (G : GaussianLogger I) : Measure (I × ℝ) := referenceDraw G.p G.c

omit [MeasurableSingletonClass I] in instance modelReferenceProbability (G : GaussianLogger I) :
    IsProbabilityMeasure (modelReference G) :=
  referenceDrawProbability G.p G.c G.pNonneg G.pNorm G.cNonneg G.cIntegrable G.cNorm

theorem modelReferenceMGF (G : GaussianLogger I) :
    ∀ i t, (∫ x in {x : I × ℝ | x.1 = i}, Real.exp (t * x.2) ∂ modelReference G) =
      G.p i * Real.exp (t ^ 2 / 2) :=
  referenceDrawMGF G.p G.c G.pNonneg G.cNonneg G.cIntegrable G.cNorm

theorem modelReferenceCross (G : GaussianLogger I) (u v : I → ℝ) :
    Integrable (fun x => drawRatio u x * drawRatio v x) (modelReference G) :=
  referenceDrawCrossIntegrable G.p G.c u v G.pNonneg G.pNorm G.cNonneg G.cIntegrable G.cNorm

theorem modelDrawRatioFacts (G : GaussianLogger I) (u : I → ℝ) :
    Integrable (drawRatio u) (modelReference G) ∧
    (∫ x, drawRatio u x ∂ modelReference G) = 1 := by
  have hZero : drawRatio (fun _ : I => 0) = (fun _ : I × ℝ => 1) := by
    funext x
    simp [drawRatio, Weak.loggedLocationRatio, Weak.locationRatio]
  have hCross := modelReferenceCross G u (fun _ => 0)
  have hInt : Integrable (drawRatio u) (modelReference G) := by simpa [hZero] using hCross
  have hMoment := Weak.oneLoggedPairMoment (modelReference G) Prod.fst Prod.snd G.p u (fun _ => 0)
    (fun i => measurable_fst (measurableSet_singleton i)) hCross (modelReferenceMGF G)
  change (∫ x, drawRatio u x * drawRatio (fun _ => 0) x ∂ modelReference G) = _ at hMoment
  refine ⟨hInt, ?_⟩
  simpa [hZero, G.pNorm] using hMoment

noncomputable def modelShiftedDraw (G : GaussianLogger I) (u : I → ℝ) : Measure (I × ℝ) :=
  shiftedDraw G.p G.c u

theorem modelShiftedDrawDensity (G : GaussianLogger I) (u : I → ℝ) :
    modelShiftedDraw G u = (modelReference G).withDensity (fun x => ENNReal.ofReal (drawRatio u x)) :=
  shiftedDrawDensity G.p G.c u G.cNonneg

instance modelShiftedDrawProbability (G : GaussianLogger I) (u : I → ℝ) :
    IsProbabilityMeasure (modelShiftedDraw G u) := by
  rw [modelShiftedDrawDensity]
  exact densityMeasureProbability (modelReference G) (drawRatio u) (modelDrawRatioFacts G u).1
    (drawRatioNonneg u) (modelDrawRatioFacts G u).2

noncomputable def modelLog (G : GaussianLogger I) (u : I → ℝ) (n : ℕ) : Measure (Weak.SampleLog (I × ℝ) n) :=
  Weak.sampleLogMeasure (modelShiftedDraw G u) n

noncomputable def modelReferenceLog (G : GaussianLogger I) (n : ℕ) : Measure (Weak.SampleLog (I × ℝ) n) :=
  Weak.sampleLogMeasure (modelReference G) n

instance modelLogProbability (G : GaussianLogger I) (u : I → ℝ) (n : ℕ) :
    IsProbabilityMeasure (modelLog G u n) := Weak.sampleLogProbability _ n

omit [MeasurableSingletonClass I] in instance modelReferenceLogProbability (G : GaussianLogger I) (n : ℕ) :
    IsProbabilityMeasure (modelReferenceLog G n) := Weak.sampleLogProbability _ n

noncomputable def modelLogRatio (u : I → ℝ) (n : ℕ) : Weak.SampleLog (I × ℝ) n → ℝ :=
  Weak.sampleLogWeight (drawRatio u) n

theorem modelLogRatioInt (G : GaussianLogger I) (u : I → ℝ) (n : ℕ) :
    Integrable (modelLogRatio u n) (modelReferenceLog G n) :=
  Weak.sampleLogWeightIntegrable (modelReference G) (drawRatio u) (modelDrawRatioFacts G u).1 n

theorem modelLogDensity (G : GaussianLogger I) (u : I → ℝ) (n : ℕ) :
    modelLog G u n = (modelReferenceLog G n).withDensity (fun data => ENNReal.ofReal (modelLogRatio u n data)) := by
  unfold modelLog modelReferenceLog modelLogRatio
  rw [modelShiftedDrawDensity]
  exact logDensity (modelReference G) (drawRatio u) (drawRatioMeasurable u) (drawRatioNonneg u) n

theorem modelLogDensityEvent (G : GaussianLogger I) (u : I → ℝ) (n : ℕ)
    (s : Set (Weak.SampleLog (I × ℝ) n)) (hs : MeasurableSet s) :
    (modelLog G u n).real s = ∫ data in s, modelLogRatio u n data ∂ modelReferenceLog G n := by
  rw [modelLogDensity]
  exact densityMeasureEvent (modelReferenceLog G n) (modelLogRatio u n) (modelLogRatioInt G u n)
    (logRatioNonneg (drawRatio u) (drawRatioNonneg u) n) s hs

section Masks

variable [DecidableEq I]

noncomputable def modelMaskLaw (G : GaussianLogger I) (q a : I → ℝ) (n : ℕ) : Measure (Weak.SampleLog (I × ℝ) n) :=
  finiteMeasureMixture (Weak.maskMass q) (fun b => modelLog G (fun i => Weak.negativeShift (a i) (b i)) n)

theorem modelMaskLawProbability (G : GaussianLogger I) (q a : I → ℝ) (n : ℕ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : IsProbabilityMeasure (modelMaskLaw G q a n) :=
  finiteMixtureProbability (Weak.maskMass q) (fun b => modelLog G (fun i => Weak.negativeShift (a i) (b i)) n)
    (fun b => Weak.maskMassNonneg q b hq) (Weak.maskMassNormalization q)

theorem gaussianWeakMixtureBound (G : GaussianLogger I) (q a : I → ℝ) (n : ℕ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (ha : ∀ i, (a i) ^ 2 ≤ 1 / 2)
    (hza : ∀ i, ((n : ℝ) * G.p i) * (a i) ^ 2 ≤ 1 / 4)
    (hSmall : Weak.exposure G.p q a n ≤ 1 / 8) :
    Weak.eventDistance (modelMaskLaw G q a n) (modelReferenceLog G n) (Real.sqrt (2 * Weak.exposure G.p q a n)) := by
  apply Weak.iidWeakMixtureEventDistance (modelReference G) G.p q a n (modelMaskLaw G q a n) Prod.fst Prod.snd
    G.pNonneg G.pNorm hq ha hza hSmall (fun i => measurable_fst (measurableSet_singleton i))
    (modelReferenceMGF G)
    (fun b c => modelReferenceCross G (fun i => Weak.negativeShift (a i) (b i)) (fun i => Weak.negativeShift (a i) (c i)))
  intro s hs
  exact finiteMixtureDensityEvent (modelReferenceLog G n) (Weak.maskMass q)
    (fun b => modelLog G (fun i => Weak.negativeShift (a i) (b i)) n)
    (fun b => modelLogRatio (fun i => Weak.negativeShift (a i) (b i)) n)
    (fun b => Weak.maskMassNonneg q b hq)
    (fun b => modelLogRatioInt G (fun i => Weak.negativeShift (a i) (b i)) n)
    (fun b s hs => modelLogDensityEvent G (fun i => Weak.negativeShift (a i) (b i)) n s hs) s hs

theorem gaussianWeakDeterministicBound (G : GaussianLogger I) (weak : Finset I) (rho : ℝ) (n : ℕ)
    (hrho : rho ^ 2 ≤ 1 / 2)
    (hSmall : rho ^ 2 * ∑ i ∈ weak, (n : ℝ) * G.p i ≤ 1 / 8) :
    Weak.eventDistance (modelLog G (fun i => if i ∈ weak then rho else 0) n) (modelReferenceLog G n)
      (Real.sqrt (rho ^ 2 * ∑ i ∈ weak, (n : ℝ) * G.p i)) := by
  let u : I → ℝ := fun i => if i ∈ weak then rho else 0
  have hCross := modelReferenceCross G u u
  have hSq : Integrable (fun x => drawRatio u x ^ 2) (modelReference G) := by simpa only [pow_two] using hCross
  exact Weak.iidWeakDeterministicEventDistance (modelReference G) G.p weak rho n (modelLog G u n)
    Prod.fst Prod.snd G.pNonneg G.pNorm hrho hSmall (fun i => measurable_fst (measurableSet_singleton i))
    (modelReferenceMGF G) (modelDrawRatioFacts G u).1 hSq (modelLogDensityEvent G u n)

end Masks
end GaussianModel

section Translation

variable {I : Type*} [MeasurableSpace I]

def translateDraw (base : I → ℝ) (z : I × ℝ) : I × ℝ := (z.1, z.2 + base z.1)

theorem translateDrawMeasurable (base : I → ℝ) (hBase : Measurable base) : Measurable (translateDraw base) :=
  measurable_fst.prodMk (measurable_snd.add (hBase.comp measurable_fst))

theorem translateBasePreserving (μ : Measure I) (base : I → ℝ) (hBase : Measurable base) :
    MeasurePreserving (translateDraw base) (μ.prod volume) (μ.prod volume) := by
  have hMeas := translateDrawMeasurable base hBase
  refine ⟨hMeas, ?_⟩
  ext1 s hs
  rw [Measure.map_apply hMeas hs, Measure.prod_apply (hMeas hs), Measure.prod_apply hs]
  apply lintegral_congr
  intro i
  have hSection : MeasurableSet (Prod.mk i ⁻¹' s) := measurable_prodMk_left hs
  change volume ((fun y : ℝ => y + base i) ⁻¹' (Prod.mk i ⁻¹' s)) = volume (Prod.mk i ⁻¹' s)
  have hTransMeas : Measurable (fun y : ℝ => y + base i) := measurable_id.add measurable_const
  rw [← Measure.map_apply hTransMeas hSection, (measurePreserving_add_right (volume : Measure ℝ) (base i)).map_eq]

variable [Fintype I] [MeasurableSingletonClass I]

theorem translatedShiftedDraw (G : GaussianLogger I) (base u : I → ℝ) :
    (modelShiftedDraw G u).map (translateDraw base) = modelShiftedDraw G (fun i => base i + u i) := by
  let μ : Measure (I × ℝ) := (actionMeasure G.p).prod volume
  let oldDensity : I × ℝ → ENNReal := fun z => ENNReal.ofReal (centeredGaussianDensity 1 G.c (z.2 - u z.1))
  let newDensity : I × ℝ → ENNReal := fun z => ENNReal.ofReal (centeredGaussianDensity 1 G.c (z.2 - (base z.1 + u z.1)))
  have hMeas := translateDrawMeasurable base (measurable_of_finite base)
  have hMP := translateBasePreserving (actionMeasure G.p) base (measurable_of_finite base)
  have hDens : Measurable (centeredGaussianDensity 1 G.c) := by
    unfold centeredGaussianDensity
    exact (continuous_const.mul (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const _))).measurable
  have hNewMeas : Measurable newDensity :=
    (hDens.comp (measurable_snd.sub ((measurable_of_finite (fun i => base i + u i)).comp measurable_fst))).ennreal_ofReal
  have hPoint (z : I × ℝ) : oldDensity z = newDensity (translateDraw base z) := by
    unfold oldDensity newDensity translateDraw
    dsimp only
    congr 2
    ring
  change (μ.withDensity oldDensity).map (translateDraw base) = μ.withDensity newDensity
  ext1 s hs
  rw [Measure.map_apply hMeas hs, withDensity_apply _ (hMeas hs), withDensity_apply _ hs]
  calc
    _ = ∫⁻ z in translateDraw base ⁻¹' s, newDensity (translateDraw base z) ∂μ := lintegral_congr hPoint
    _ = _ := hMP.setLIntegral_comp_preimage hs hNewMeas

theorem modelShiftedDrawZero (G : GaussianLogger I) : modelShiftedDraw G (fun _ => 0) = modelReference G := by
  rw [modelShiftedDrawDensity]
  have hZero : (fun x : I × ℝ => ENNReal.ofReal (drawRatio (fun _ => 0) x)) = fun _ => 1 := by
    funext x
    simp [drawRatio, Weak.loggedLocationRatio, Weak.locationRatio]
  rw [hZero]
  change (modelReference G).withDensity 1 = modelReference G
  exact withDensity_one

theorem modelLogZero (G : GaussianLogger I) (n : ℕ) : modelLog G (fun _ => 0) n = modelReferenceLog G n := by
  unfold modelLog modelReferenceLog
  rw [modelShiftedDrawZero]

end Translation

section LogMap

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def mapSampleLog (f : X → Y) : (n : ℕ) → Weak.SampleLog X n → Weak.SampleLog Y n
  | 0, _ => PUnit.unit
  | n + 1, data => (f data.1, mapSampleLog f n data.2)

theorem mapSampleLogMeasurable (f : X → Y) (hf : Measurable f) (n : ℕ) : Measurable (mapSampleLog f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (hf.comp measurable_fst).prodMk (ih.comp measurable_snd)

theorem mapSampleLogMeasure (Q : Measure X) [IsProbabilityMeasure Q] (f : X → Y) (hf : Measurable f) (n : ℕ) :
    (Weak.sampleLogMeasure Q n).map (mapSampleLog f n) = Weak.sampleLogMeasure (Q.map f) n := by
  induction n with
  | zero => exact Measure.map_dirac measurable_const PUnit.unit
  | succ n ih =>
    change (Q.prod (Weak.sampleLogMeasure Q n)).map (Prod.map f (mapSampleLog f n)) =
      (Q.map f).prod (Weak.sampleLogMeasure (Q.map f) n)
    rw [← Measure.map_prod_map Q (Weak.sampleLogMeasure Q n) hf (mapSampleLogMeasurable f hf n), ih]

end LogMap

section TranslationLog

variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem translatedModelLog (G : GaussianLogger I) (base u : I → ℝ) (n : ℕ) :
    (modelLog G u n).map (mapSampleLog (translateDraw base) n) = modelLog G (fun i => base i + u i) n := by
  unfold modelLog
  rw [mapSampleLogMeasure _ _ (translateDrawMeasurable base (measurable_of_finite base)), translatedShiftedDraw]

theorem translatedModelReferenceLog (G : GaussianLogger I) (base : I → ℝ) (n : ℕ) :
    (modelReferenceLog G n).map (mapSampleLog (translateDraw base) n) = modelLog G base n := by
  rw [← modelLogZero G n, translatedModelLog]
  simp

end TranslationLog

section MapMixture

variable {X Y B : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype B]

theorem mapFiniteMixture (mass : B → ℝ) (law : B → Measure X) (f : X → Y) (hf : Measurable f) :
    (finiteMeasureMixture mass law).map f = finiteMeasureMixture mass (fun b => (law b).map f) := by
  ext1 s hs
  unfold finiteMeasureMixture
  rw [Measure.map_apply hf hs, Measure.finset_sum_apply, Measure.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [Measure.smul_apply, Measure.smul_apply, Measure.map_apply hf hs]

end MapMixture

section CommonBaseline

variable {I : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]

noncomputable def modelMaskBaselineLaw (G : GaussianLogger I) (base q a : I → ℝ) (n : ℕ) :
    Measure (Weak.SampleLog (I × ℝ) n) :=
  finiteMeasureMixture (Weak.maskMass q) (fun b => modelLog G (fun i => base i + Weak.negativeShift (a i) (b i)) n)

theorem modelMaskBaselineLawProbability (G : GaussianLogger I) (base q a : I → ℝ) (n : ℕ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : IsProbabilityMeasure (modelMaskBaselineLaw G base q a n) :=
  finiteMixtureProbability (Weak.maskMass q) (fun b => modelLog G (fun i => base i + Weak.negativeShift (a i) (b i)) n)
    (fun b => Weak.maskMassNonneg q b hq) (Weak.maskMassNormalization q)

theorem weakMixtureWithBaseline (G : GaussianLogger I) (base q a : I → ℝ) (n : ℕ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (ha : ∀ i, (a i) ^ 2 ≤ 1 / 2)
    (hza : ∀ i, ((n : ℝ) * G.p i) * (a i) ^ 2 ≤ 1 / 4)
    (hSmall : Weak.exposure G.p q a n ≤ 1 / 8) :
    Weak.eventDistance (modelMaskBaselineLaw G base q a n) (modelLog G base n) (Real.sqrt (2 * Weak.exposure G.p q a n)) := by
  let transform := mapSampleLog (translateDraw base) n
  have hMeas : Measurable transform := mapSampleLogMeasurable _ (translateDrawMeasurable base (measurable_of_finite base)) _
  have hMap : (modelMaskLaw G q a n).map transform = modelMaskBaselineLaw G base q a n := by
    unfold modelMaskLaw modelMaskBaselineLaw
    rw [mapFiniteMixture _ _ transform hMeas]
    congr 1
    funext b
    exact translatedModelLog G base (fun i => Weak.negativeShift (a i) (b i)) n
  have h := Weak.eventDistanceMap (modelMaskLaw G q a n) (modelReferenceLog G n) transform _ hMeas
    (gaussianWeakMixtureBound G q a n hq ha hza hSmall)
  rw [hMap, translatedModelReferenceLog G base n] at h
  exact h

theorem weakDeterministicWithBaseline (G : GaussianLogger I) (base : I → ℝ) (weak : Finset I) (rho : ℝ) (n : ℕ)
    (hrho : rho ^ 2 ≤ 1 / 2) (hSmall : rho ^ 2 * ∑ i ∈ weak, (n : ℝ) * G.p i ≤ 1 / 8) :
    Weak.eventDistance (modelLog G (fun i => base i + if i ∈ weak then rho else 0) n) (modelLog G base n)
      (Real.sqrt (rho ^ 2 * ∑ i ∈ weak, (n : ℝ) * G.p i)) := by
  let transform := mapSampleLog (translateDraw base) n
  have hMeas : Measurable transform := mapSampleLogMeasurable _ (translateDrawMeasurable base (measurable_of_finite base)) _
  have h := Weak.eventDistanceMap (modelLog G (fun i => if i ∈ weak then rho else 0) n)
    (modelReferenceLog G n) transform _ hMeas (gaussianWeakDeterministicBound G weak rho n hrho hSmall)
  rw [translatedModelLog G base (fun i => if i ∈ weak then rho else 0) n,
    translatedModelReferenceLog G base n] at h
  exact h

-- The independent means of the other arms may be drawn from an arbitrary finite common prior.
theorem weakMixtureCommonBaseline {B : Type*} [Fintype B] (G : GaussianLogger I)
    (base : B → I → ℝ) (mass : B → ℝ) (q a : I → ℝ) (n : ℕ)
    (hMass : ∀ b, 0 ≤ mass b) (hNorm : ∑ b, mass b = 1)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (ha : ∀ i, (a i) ^ 2 ≤ 1 / 2)
    (hza : ∀ i, ((n : ℝ) * G.p i) * (a i) ^ 2 ≤ 1 / 4)
    (hSmall : Weak.exposure G.p q a n ≤ 1 / 8) :
    Weak.eventDistance (finiteMeasureMixture mass (fun b => modelMaskBaselineLaw G (base b) q a n))
      (finiteMeasureMixture mass (fun b => modelLog G (base b) n)) (Real.sqrt (2 * Weak.exposure G.p q a n)) := by
  letI : ∀ b, IsProbabilityMeasure (modelMaskBaselineLaw G (base b) q a n) :=
    fun b => modelMaskBaselineLawProbability G (base b) q a n hq
  exact finiteMixtureComparison mass _ _ hMass hNorm _
    (fun b => weakMixtureWithBaseline G (base b) q a n hq ha hza hSmall)

theorem weakDeterministicCommonBaseline {B : Type*} [Fintype B] (G : GaussianLogger I)
    (base : B → I → ℝ) (mass : B → ℝ) (weak : Finset I) (rho : ℝ) (n : ℕ)
    (hMass : ∀ b, 0 ≤ mass b) (hNorm : ∑ b, mass b = 1)
    (hrho : rho ^ 2 ≤ 1 / 2) (hSmall : rho ^ 2 * ∑ i ∈ weak, (n : ℝ) * G.p i ≤ 1 / 8) :
    Weak.eventDistance (finiteMeasureMixture mass (fun b => modelLog G (fun i => base b i + if i ∈ weak then rho else 0) n))
      (finiteMeasureMixture mass (fun b => modelLog G (base b) n)) (Real.sqrt (rho ^ 2 * ∑ i ∈ weak, (n : ℝ) * G.p i)) :=
  finiteMixtureComparison mass _ _ hMass hNorm _ (fun b => weakDeterministicWithBaseline G (base b) weak rho n hrho hSmall)

end CommonBaseline

section Padding

variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem gaussianUniformShiftBound (G : GaussianLogger I) (u : I → ℝ) (n : ℕ) (η : ℝ)
    (hη : 0 ≤ η) (hShift : ∀ i, |u i| ≤ η) (hηSmall : η ^ 2 ≤ 1 / 2)
    (hTSmall : (n : ℝ) * η ^ 2 ≤ 1 / 8) :
    Weak.eventDistance (modelLog G u n) (modelReferenceLog G n) (Real.sqrt ((n : ℝ) * η ^ 2)) := by
  let T := (n : ℝ) * η ^ 2
  have hT : 0 ≤ T := by positivity
  have hCross := modelReferenceCross G u u
  have hSum := Weak.oneLoggedPairMoment (modelReference G) Prod.fst Prod.snd G.p u u
    (fun i => measurable_fst (measurableSet_singleton i)) hCross (modelReferenceMGF G)
  change (∫ x, drawRatio u x * drawRatio u x ∂modelReference G) = _ at hSum
  have hSingle : (∫ x, drawRatio u x * drawRatio u x ∂modelReference G) ≤ 1 + 2 * η ^ 2 := by
    rw [hSum]
    calc
      _ ≤ ∑ i, G.p i * (1 + 2 * η ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        have huSq : (u i) ^ 2 ≤ η ^ 2 := by
          rw [← sq_abs (u i)]
          exact (sq_le_sq₀ (abs_nonneg _) hη).mpr (hShift i)
        have hExp := Weak.expIncrementLeTwo ((u i) ^ 2) (sq_nonneg _) (huSq.trans hηSmall)
        apply mul_le_mul_of_nonneg_left _ (G.pNonneg i)
        rw [← pow_two]
        linarith
      _ = _ := by rw [← Finset.sum_mul, G.pNorm, one_mul]
  have hSingleNonneg : 0 ≤ ∫ x, drawRatio u x * drawRatio u x ∂modelReference G :=
    integral_nonneg fun x => mul_nonneg (drawRatioNonneg u x) (drawRatioNonneg u x)
  have hRatioSq : Integrable (fun data => modelLogRatio u n data ^ 2) (modelReferenceLog G n) := by
    simp only [modelLogRatio, pow_two, Weak.sampleLogWeightProduct]
    exact Weak.sampleLogWeightIntegrable _ _ hCross n
  have hRatioNorm : (∫ data, modelLogRatio u n data ∂modelReferenceLog G n) = 1 := by
    unfold modelLogRatio modelReferenceLog
    rw [Weak.sampleLogWeightIntegral, (modelDrawRatioFacts G u).2, one_pow]
  have hSecond : (∫ data, modelLogRatio u n data ^ 2 ∂modelReferenceLog G n) ≤ Real.exp (2 * T) := by
    unfold modelLogRatio modelReferenceLog
    rw [show (fun data => Weak.sampleLogWeight (drawRatio u) n data ^ 2) =
      (fun data => Weak.sampleLogWeight (drawRatio u) n data * Weak.sampleLogWeight (drawRatio u) n data) from funext fun _ => pow_two _]
    rw [Weak.sampleLogPairIntegral]
    calc
      _ ≤ (1 + 2 * η ^ 2) ^ n := pow_le_pow_left₀ hSingleNonneg hSingle n
      _ ≤ Real.exp ((n : ℝ) * (2 * η ^ 2)) := Weak.onePlusPow _ n (by positivity)
      _ = _ := by congr 1; unfold T; ring
  have hTV := Weak.eventDistanceFromExp (modelLog G u n) (modelReferenceLog G n) (modelLogRatio u n)
    (2 * T) (modelLogRatioInt G u n) hRatioSq hRatioNorm (modelLogDensityEvent G u n)
    (by positivity) (by linarith) hSecond
  apply Weak.eventDistanceMono _ _ _ _ hTV
  change Real.sqrt (2 * (2 * T)) / 2 ≤ Real.sqrt T
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hT]
  ring_nf
  exact le_rfl

theorem gaussianUniformShiftWithBaseline (G : GaussianLogger I) (base u : I → ℝ) (n : ℕ) (η : ℝ)
    (hη : 0 ≤ η) (hShift : ∀ i, |u i| ≤ η) (hηSmall : η ^ 2 ≤ 1 / 2)
    (hTSmall : (n : ℝ) * η ^ 2 ≤ 1 / 8) :
    Weak.eventDistance (modelLog G (fun i => base i + u i) n) (modelLog G base n) (Real.sqrt ((n : ℝ) * η ^ 2)) := by
  let transform := mapSampleLog (translateDraw base) n
  have hMeas : Measurable transform := mapSampleLogMeasurable _ (translateDrawMeasurable base (measurable_of_finite base)) _
  have h := Weak.eventDistanceMap (modelLog G u n) (modelReferenceLog G n) transform _ hMeas
    (gaussianUniformShiftBound G u n η hη hShift hηSmall hTSmall)
  rw [translatedModelLog G base u n, translatedModelReferenceLog G base n] at h
  exact h

noncomputable def modelDecisionRisk {Seed : Type*} [MeasurableSpace Seed] (G : GaussianLogger I)
    (means gap : I → ℝ) (n : ℕ) (R : Measure Seed) (recommend : Seed × Weak.SampleLog (I × ℝ) n → I) : ℝ :=
  ∫ i, gap i ∂Measure.map recommend (R.prod (modelLog G means n))

variable [DecidableEq I]

theorem gaussianExactKPadding {Seed : Type*} [MeasurableSpace Seed] (G : GaussianLogger I)
    (gap : I → ℝ) (K n : ℕ) (θ η : ℝ) (R : Measure Seed) [IsProbabilityMeasure R]
    (recommend : Seed × Weak.SampleLog (I × ℝ) n → I) (hMeas : Measurable recommend)
    (hGap : ∀ i, 0 ≤ gap i ∧ gap i ≤ θ) (hθ : θ ≤ 1)
    (hη : 0 < η) (hηθ : η ≤ θ) (hηSmall : η ^ 2 ≤ 1 / 2) (hTSmall : (n : ℝ) * η ^ 2 ≤ 1 / 8)
    (hBad : (Hard.badArms gap).card ≤ K) (hK : K < Fintype.card I) :
    ∃ newGap : I → ℝ, (Hard.badArms newGap).card = K ∧ (∃ i, newGap i = 0) ∧
    (∀ i, gap i ≤ newGap i ∧ newGap i ≤ θ) ∧
    modelDecisionRisk G (fun i => θ - gap i) gap n R recommend ≤
      modelDecisionRisk G (fun i => θ - newGap i) newGap n R recommend + Real.sqrt ((n : ℝ) * η ^ 2) := by
  obtain ⟨newGap, hExact, hZero, hPoint⟩ := Hard.exactCardinalityPadding gap K θ η hGap hη hηθ hBad hK
  let base : I → ℝ := fun i => θ - gap i
  let u : I → ℝ := fun i => gap i - newGap i
  have hu : ∀ i, |u i| ≤ η := by
    intro i
    apply abs_le.mpr
    unfold u
    constructor <;> linarith [(hPoint i).1, (hPoint i).2.1]
  have hMeans : (fun i => base i + u i) = fun i => θ - newGap i := by
    funext i
    unfold base u
    ring
  have hData := gaussianUniformShiftWithBaseline G base u n η hη.le hu hηSmall hTSmall
  rw [hMeans] at hData
  let oldRec := Measure.map recommend (R.prod (modelLog G base n))
  let newRec := Measure.map recommend (R.prod (modelLog G (fun i => θ - newGap i) n))
  letI : IsProbabilityMeasure oldRec := Measure.isProbabilityMeasure_map hMeas.aemeasurable
  letI : IsProbabilityMeasure newRec := Measure.isProbabilityMeasure_map hMeas.aemeasurable
  have hRec : Weak.eventDistance oldRec newRec (Real.sqrt ((n : ℝ) * η ^ 2)) :=
    randomizedRecommendationTransfer _ _ R recommend hMeas _ (Weak.eventDistanceSymm _ _ _ hData)
  have hRisk := monotoneLossTransfer oldRec newRec gap newGap (measurable_of_finite gap) (measurable_of_finite newGap)
    (fun i => ⟨(hGap i).1, (hGap i).2.trans hθ⟩) (fun i => (hPoint i).2.2.trans hθ)
    (fun i => (hPoint i).1) _ hRec
  exact ⟨newGap, hExact, hZero, fun i => ⟨(hPoint i).1, (hPoint i).2.2⟩, hRisk⟩

omit [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I] in theorem paddingScale
    (n : ℕ) (hn : 0 < n) (θ rho : ℝ) (hθ : 0 < θ) (hrho : 0 < rho) (hrhoOne : rho ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ η ≤ θ ∧ η ^ 2 ≤ 1 / 2 ∧ (n : ℝ) * η ^ 2 ≤ 1 / 8 ∧
      Real.sqrt ((n : ℝ) * η ^ 2) ≤ rho / 200 := by
  let η := min θ (rho / (200 * (n : ℝ)))
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < n := by linarith
  have hη : 0 < η := lt_min hθ (by positivity)
  have hηθ : η ≤ θ := min_le_left _ _
  have hηN : η ≤ (n : ℝ) * η := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hnR hη.le
  have hMul : (n : ℝ) * η ≤ rho / 200 := by
    calc
      _ ≤ (n : ℝ) * (rho / (200 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (min_le_right θ _) hnPos.le
      _ = _ := by field_simp
  have hSqBound : (n : ℝ) * η ^ 2 ≤ (rho / 200) ^ 2 := by
    calc
      _ = ((n : ℝ) * η) * η := by ring
      _ ≤ ((n : ℝ) * η) * ((n : ℝ) * η) := mul_le_mul_of_nonneg_left hηN (by positivity)
      _ = ((n : ℝ) * η) ^ 2 := by ring
      _ ≤ _ := (sq_le_sq₀ (by positivity) (by positivity)).mpr hMul
  have hOne : (rho / 200) ^ 2 ≤ (1 / 200 : ℝ) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hSmall : (n : ℝ) * η ^ 2 ≤ 1 / 8 := by linarith only [hSqBound, hOne]
  have hηSq : η ^ 2 ≤ (n : ℝ) * η ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hnR (sq_nonneg η)
  refine ⟨η, hη, hηθ, by linarith, hSmall, ?_⟩
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rwa [Real.sq_sqrt (by positivity)]

theorem gaussianExactKPaddingAtAuditScale {Seed : Type*} [MeasurableSpace Seed] (G : GaussianLogger I)
    (gap : I → ℝ) (K n : ℕ) (θ rho : ℝ) (R : Measure Seed) [IsProbabilityMeasure R]
    (recommend : Seed × Weak.SampleLog (I × ℝ) n → I) (hMeas : Measurable recommend)
    (hGap : ∀ i, 0 ≤ gap i ∧ gap i ≤ θ) (hθ : 0 < θ) (hθOne : θ ≤ 1)
    (hrho : 0 < rho) (hrhoOne : rho ≤ 1) (hn : 0 < n)
    (hBad : (Hard.badArms gap).card ≤ K) (hK : K < Fintype.card I) :
    ∃ newGap : I → ℝ, (Hard.badArms newGap).card = K ∧ (∃ i, newGap i = 0) ∧
    (∀ i, gap i ≤ newGap i ∧ newGap i ≤ θ) ∧
    modelDecisionRisk G (fun i => θ - gap i) gap n R recommend ≤
      modelDecisionRisk G (fun i => θ - newGap i) newGap n R recommend + rho / 200 := by
  obtain ⟨η, hη, hηθ, hηSmall, hTSmall, hCost⟩ := paddingScale n hn θ rho hθ hrho hrhoOne
  obtain ⟨newGap, hExact, hZero, hPoint, hRisk⟩ := gaussianExactKPadding G gap K n θ η R recommend hMeas
    hGap hθOne hη hηθ hηSmall hTSmall hBad hK
  exact ⟨newGap, hExact, hZero, hPoint, hRisk.trans (add_le_add_left hCost _)⟩

theorem gaussianFinitePriorPadding {Seed B : Type*} [MeasurableSpace Seed] [Fintype B]
    (G : GaussianLogger I) (mass : B → ℝ) (gap : B → I → ℝ) (K n : ℕ) (θ rho : ℝ)
    (R : Measure Seed) [IsProbabilityMeasure R]
    (recommend : Seed × Weak.SampleLog (I × ℝ) n → I) (hMeas : Measurable recommend)
    (hMass : ∀ b, 0 ≤ mass b) (hMassNorm : ∑ b, mass b = 1)
    (hGap : ∀ b i, 0 ≤ gap b i ∧ gap b i ≤ θ) (hθ : 0 < θ) (hθOne : θ ≤ 1)
    (hrho : 0 < rho) (hrhoOne : rho ≤ 1) (hn : 0 < n)
    (hBad : ∀ b, (Hard.badArms (gap b)).card ≤ K) (hK : K < Fintype.card I) :
    ∃ newGap : B → I → ℝ, (∀ b, (Hard.badArms (newGap b)).card = K ∧ (∃ i, newGap b i = 0) ∧
      ∀ i, gap b i ≤ newGap b i ∧ newGap b i ≤ θ) ∧
    (∑ b, mass b * modelDecisionRisk G (fun i => θ - gap b i) (gap b) n R recommend) ≤
      (∑ b, mass b * modelDecisionRisk G (fun i => θ - newGap b i) (newGap b) n R recommend) + rho / 200 := by
  classical
  have hEach (b : B) := gaussianExactKPaddingAtAuditScale G (gap b) K n θ rho R recommend hMeas
    (hGap b) hθ hθOne hrho hrhoOne hn (hBad b) hK
  choose newGap hExact hZero hPoint hRisk using hEach
  refine ⟨newGap, fun b => ⟨hExact b, hZero b, hPoint b⟩, ?_⟩
  calc
    _ ≤ ∑ b, mass b * (modelDecisionRisk G (fun i => θ - newGap b i) (newGap b) n R recommend + rho / 200) := by
      apply Finset.sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_left (hRisk b) (hMass b)
    _ = _ := by simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hMassNorm]

end Padding

end FrontierRL.Offline.Transfer

namespace FrontierRL.Offline.Transfer

open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X]

-- The weak log stores an iid sample as a recursive product. The count and
-- conditional-action fragments use the canonical Fin-indexed product instead.
def sampleLogEquiv : (n : ℕ) → Weak.SampleLog X n ≃ᵐ (Fin n → X)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => PUnit.unit
      left_inv := by
        intro x
        change (PUnit.unit : PUnit) = x
        cases x
        rfl
      right_inv := fun _ => funext fun i => Fin.elim0 i
      measurable_toFun := measurable_pi_iff.mpr fun i => Fin.elim0 i
      measurable_invFun := measurable_const }
  | n + 1 => ((MeasurableEquiv.refl X).prodCongr (sampleLogEquiv n)).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm

theorem sampleLogEquivPreserving (Q : Measure X) [IsProbabilityMeasure Q] (n : ℕ) :
    MeasurePreserving (sampleLogEquiv (X := X) n) (Weak.sampleLogMeasure Q n)
      (Measure.pi (fun _ : Fin n => Q)) := by
  induction n with
  | zero =>
    refine ⟨(sampleLogEquiv (X := X) 0).measurable, ?_⟩
    ext1 s hs
    by_cases hEmpty : s = ∅
    · rw [hEmpty, measure_empty, measure_empty]
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
      have hUniv : s = Set.univ := by
        ext y
        simp only [Set.mem_univ, iff_true]
        simpa only [Subsingleton.elim y x] using hx
      rw [hUniv, Measure.map_apply (sampleLogEquiv (X := X) 0).measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ, measure_univ]
  | succ n ih =>
    let pair := (MeasurableEquiv.refl X).prodCongr (sampleLogEquiv (X := X) n)
    have hPair : MeasurePreserving pair (Q.prod (Weak.sampleLogMeasure Q n))
        (Q.prod (Measure.pi (fun _ : Fin n => Q))) := by
      refine ⟨pair.measurable, ?_⟩
      change (Q.prod (Weak.sampleLogMeasure Q n)).map (Prod.map id (sampleLogEquiv (X := X) n)) = _
      rw [← Measure.map_prod_map Q (Weak.sampleLogMeasure Q n) measurable_id ih.measurable,
        Measure.map_id, ih.map_eq]
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => Q) 0).symm.comp hPair

end FrontierRL.Offline.Transfer
namespace FrontierRL.Offline.Transfer

open MeasureTheory
open scoped BigOperators

theorem checkedGaussianLoggerExists {I : Type*} [Fintype I] (p : I → ℝ)
    (hNonneg : ∀ i, 0 ≤ p i) (hNorm : ∑ i, p i = 1) :
    ∃ G : GaussianLogger I, G.p = p := by
  obtain ⟨c, hc, hInt, hcNorm, _, _⟩ := checkedNormalizedGaussianExists 1 (by norm_num)
  exact ⟨⟨p, c, hNonneg, hNorm, hc.le, hInt, hcNorm⟩, rfl⟩

end FrontierRL.Offline.Transfer

namespace FrontierRL.Offline

open MeasureTheory
open scoped BigOperators

namespace Telescope

noncomputable section

-- A nonnegative normalized integrable function is a probability density relative
-- to its reference measure. Pointwise nonnegativity holds for the finite mixtures.
def normalized {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) : Prop :=
  Integrable f μ ∧ (∀ x, 0 ≤ f x) ∧ (∫ x, f x ∂μ) = 1

def halfL1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℝ) : ℝ :=
  (∫ x, |f x - g x| ∂μ) / 2

theorem halfL1_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℝ) :
    0 ≤ halfL1 μ f g := by
  unfold halfL1
  exact div_nonneg (integral_nonneg (fun _ => abs_nonneg _)) (by norm_num)

theorem halfL1_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℝ)
    (hf : normalized μ f) (hg : normalized μ g) : halfL1 μ f g ≤ 1 := by
  have hpoint (x : Ω) : |f x - g x| ≤ f x + g x :=
    abs_le.mpr ⟨by linarith [hf.2.1 x], by linarith [hg.2.1 x]⟩
  have hint : Integrable (fun x => |f x - g x|) μ := (hf.1.sub hg.1).abs
  have hsum : Integrable (fun x => f x + g x) μ := hf.1.add hg.1
  have h := integral_mono hint hsum hpoint
  rw [integral_add hf.1 hg.1, hf.2.2, hg.2.2] at h
  unfold halfL1
  linarith

theorem halfL1_triangle {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g h : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    halfL1 μ f h ≤ halfL1 μ f g + halfL1 μ g h := by
  have hpoint (x : Ω) : |f x - h x| ≤ |f x - g x| + |g x - h x| := by
    convert abs_add_le (f x - g x) (g x - h x) using 2
    ring
  have habs1 : Integrable (fun x => |f x - g x|) μ := (hf.sub hg).abs
  have habs2 : Integrable (fun x => |g x - h x|) μ := (hg.sub hh).abs
  have habs3 : Integrable (fun x => |f x - h x|) μ := (hf.sub hh).abs
  have hsum : Integrable (fun x => |f x - g x| + |g x - h x|) μ := habs1.add habs2
  have hle := integral_mono habs3 hsum hpoint
  rw [integral_add habs1 habs2] at hle
  unfold halfL1
  linarith

theorem binary_normalized {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) (ν : Measure Ω₂) [SFinite μ] [SFinite ν]
    (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) (hf : normalized μ f) (hg : normalized ν g) :
    normalized (μ.prod ν) (fun x => f x.1 * g x.2) := by
  refine ⟨hf.1.mul_prod hg.1, (fun x => mul_nonneg (hf.2.1 _) (hg.2.1 _)), ?_⟩
  rw [integral_prod_mul (μ := μ) (ν := ν) f g, hf.2.2, hg.2.2, mul_one]

theorem binary_bound {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) (ν : Measure Ω₂) [SFinite μ] [SFinite ν]
    (f₀ f₁ : Ω₁ → ℝ) (g₀ g₁ : Ω₂ → ℝ)
    (hf₀ : normalized μ f₀) (hf₁ : normalized μ f₁)
    (hg₀ : normalized ν g₀) (hg₁ : normalized ν g₁) :
    halfL1 (μ.prod ν) (fun x => f₀ x.1 * g₀ x.2) (fun x => f₁ x.1 * g₁ x.2) ≤
      halfL1 μ f₀ f₁ + halfL1 ν g₀ g₁ := by
  let h₀ (x : Ω₁ × Ω₂) := f₀ x.1 * g₀ x.2
  let h₁ (x : Ω₁ × Ω₂) := f₁ x.1 * g₀ x.2
  let h₂ (x : Ω₁ × Ω₂) := f₁ x.1 * g₁ x.2
  have hi₀ : Integrable h₀ (μ.prod ν) := hf₀.1.mul_prod hg₀.1
  have hi₁ : Integrable h₁ (μ.prod ν) := hf₁.1.mul_prod hg₀.1
  have hi₂ : Integrable h₂ (μ.prod ν) := hf₁.1.mul_prod hg₁.1
  have hleft : halfL1 (μ.prod ν) h₀ h₁ = halfL1 μ f₀ f₁ := by
    unfold halfL1 h₀ h₁
    simp only [← sub_mul, abs_mul, abs_of_nonneg (hg₀.2.1 _)]
    rw [integral_prod_mul (μ := μ) (ν := ν) (fun x => |f₀ x - f₁ x|) g₀, hg₀.2.2, mul_one]
  have hright : halfL1 (μ.prod ν) h₁ h₂ = halfL1 ν g₀ g₁ := by
    unfold halfL1 h₁ h₂
    simp only [← mul_sub, abs_mul, abs_of_nonneg (hf₁.2.1 _)]
    rw [integral_prod_mul (μ := μ) (ν := ν) f₁ (fun x => |g₀ x - g₁ x|), hf₁.2.2, one_mul]
  calc
    _ = halfL1 (μ.prod ν) h₀ h₂ := rfl
    _ ≤ halfL1 (μ.prod ν) h₀ h₁ + halfL1 (μ.prod ν) h₁ h₂ :=
      halfL1_triangle (μ.prod ν) h₀ h₁ h₂ hi₀ hi₁ hi₂
    _ = _ := by rw [hleft, hright]

-- These specializations of finite-product Fubini follow the decomposition of
-- Mathlib.MeasureTheory.Integral.Pi, which is not itself in the pinned cache.
theorem finite_integrable {n : ℕ} {Ω : Fin n → Type*}
    {mΩ : ∀ i, MeasurableSpace (Ω i)} (μ : (i : Fin n) → Measure (Ω i)) [∀ i, SigmaFinite (μ i)]
    (f : (i : Fin n) → Ω i → ℝ) (hf : ∀ i, Integrable (f i) (μ i)) :
    Integrable (fun (x : (i : Fin n) → Ω i) => ∏ i, f i (x i)) (Measure.pi μ) := by
  induction n with
  | zero => simp only [Finset.univ_eq_empty, Finset.prod_empty, isFiniteMeasure_iff,
      integrable_const_iff, Measure.pi_empty_univ, ENNReal.one_lt_top, or_true]
  | succ n ih =>
      have e := (measurePreserving_piFinSuccAbove μ 0).symm
      rw [← e.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.prod_univ_succ, Fin.insertNth_zero]
      simp only [Fin.zero_succAbove, cast_eq, Function.comp_def]
      have ht : Integrable (fun (x : (j : Fin n) → Ω (Fin.succ j)) => ∏ j, f (Fin.succ j) (x j))
          (Measure.pi (fun i => μ i.succ)) := ih (fun i => μ i.succ) (fun i => f i.succ) (fun i => hf _)
      exact Integrable.mul_prod (hf 0) ht

theorem finite_integral {n : ℕ} {Ω : Fin n → Type*}
    {mΩ : ∀ i, MeasurableSpace (Ω i)} (μ : (i : Fin n) → Measure (Ω i)) [∀ i, SigmaFinite (μ i)]
    (f : (i : Fin n) → Ω i → ℝ) :
    (∫ x : (i : Fin n) → Ω i, ∏ i, f i (x i) ∂(Measure.pi μ)) = ∏ i, ∫ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp [measureReal_def]
  | succ n ih =>
      calc
        _ = ∫ x : Ω 0 × ((i : Fin n) → Ω (Fin.succ i)),
            f 0 x.1 * ∏ i : Fin n, f (Fin.succ i) (x.2 i)
            ∂((μ 0).prod (Measure.pi (fun i => μ i.succ))) := by
          rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).integral_comp']
          simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
            Fin.zero_succAbove, cast_eq, Fin.cons_zero]
        _ = (∫ x, f 0 x ∂μ 0) * ∏ i : Fin n, ∫ (x : Ω (Fin.succ i)), f (Fin.succ i) x ∂(μ i.succ) := by
          rw [← ih (fun i => μ i.succ) (fun i => f i.succ), ← integral_prod_mul]
        _ = ∏ i, ∫ x, f i x ∂(μ i) := by rw [Fin.prod_univ_succ]

theorem finite_normalized {n : ℕ} {Ω : Fin n → Type*}
    {mΩ : ∀ i, MeasurableSpace (Ω i)} (μ : (i : Fin n) → Measure (Ω i)) [∀ i, SigmaFinite (μ i)]
    (f : (i : Fin n) → Ω i → ℝ) (hf : ∀ i, normalized (μ i) (f i)) :
    normalized (Measure.pi μ) (fun x => ∏ i, f i (x i)) := by
  refine ⟨finite_integrable μ f (fun i => (hf i).1), ?_, ?_⟩
  · intro x
    exact Finset.prod_nonneg (fun i _ => (hf i).2.1 _)
  · rw [finite_integral]
    simp_rw [(hf _).2.2]
    simp

theorem finite_bound {n : ℕ} {Ω : Fin n → Type*}
    {mΩ : ∀ i, MeasurableSpace (Ω i)} (μ : (i : Fin n) → Measure (Ω i)) [∀ i, SigmaFinite (μ i)]
    (f g : (i : Fin n) → Ω i → ℝ) (hf : ∀ i, normalized (μ i) (f i)) (hg : ∀ i, normalized (μ i) (g i)) :
    halfL1 (Measure.pi μ) (fun x => ∏ i, f i (x i)) (fun x => ∏ i, g i (x i)) ≤
      ∑ i, halfL1 (μ i) (f i) (g i) := by
  induction n with
  | zero => simp [halfL1]
  | succ n ih =>
      let μrest (i : Fin n) := μ i.succ
      let fRest (i : Fin n) := f i.succ
      let gRest (i : Fin n) := g i.succ
      have hnormf := finite_normalized μrest fRest (fun i => hf i.succ)
      have hnormg := finite_normalized μrest gRest (fun i => hg i.succ)
      have htransport : halfL1 (Measure.pi μ) (fun x => ∏ i, f i (x i)) (fun x => ∏ i, g i (x i)) =
          halfL1 ((μ 0).prod (Measure.pi μrest))
            (fun x : Ω 0 × ((i : Fin n) → Ω (Fin.succ i)) => f 0 x.1 * ∏ i, fRest i (x.2 i))
            (fun x : Ω 0 × ((i : Fin n) → Ω (Fin.succ i)) => g 0 x.1 * ∏ i, gRest i (x.2 i)) := by
        unfold halfL1
        rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).integral_comp']
        simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
          Fin.zero_succAbove, cast_eq, Fin.cons_zero]
        rfl
      rw [htransport, Fin.sum_univ_succ]
      apply le_trans (binary_bound (μ 0) (Measure.pi μrest) (f 0) (g 0)
        (fun x => ∏ i, fRest i (x i)) (fun x => ∏ i, gRest i (x i)) (hf 0) (hg 0) hnormf hnormg)
      exact add_le_add_left (ih μrest fRest gRest (fun i => hf i.succ) (fun i => hg i.succ)) _

end
end Telescope
end FrontierRL.Offline

namespace FrontierRL.Offline

open MeasureTheory
open scoped BigOperators

namespace Telescope

noncomputable section

theorem event_diff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ) (hf : normalized μ f) (hg : normalized μ g) (event : Set Ω) (he : MeasurableSet event) :
    |(∫ x in event, f x ∂μ) - (∫ x in event, g x ∂μ)| ≤ halfL1 μ f g := by
  have hz : ∫ x, f x - g x ∂μ = 0 := by
    rw [integral_sub hf.1 hg.1, hf.2.2, hg.2.2, sub_self]
  have hd : Integrable (fun x => f x - g x) μ := hf.1.sub hg.1
  have h := Likelihood.event_le_half_l1 μ (fun x => f x - g x) hd hz event he
  rw [integral_sub hf.1.integrableOn hg.1.integrableOn] at h
  exact h

-- Common log weights and conditional reward densities yield this expectation of
-- their conditional event masses. Reward domains may vary with the realized log.
def jointEventMass {Λ : Type*} {Ω : Λ → Type*} [∀ l, MeasurableSpace (Ω l)]
    (logs : Finset Λ) (p : Λ → ℝ) (μ : (l : Λ) → Measure (Ω l))
    (f : (l : Λ) → Ω l → ℝ) (event : (l : Λ) → Set (Ω l)) : ℝ :=
  ∑ l ∈ logs, p l * (∫ x in event l, f l x ∂μ l)

theorem joint_event_bound {Λ : Type*} {Ω : Λ → Type*} [∀ l, MeasurableSpace (Ω l)]
    (logs : Finset Λ) (p : Λ → ℝ) (μ : (l : Λ) → Measure (Ω l))
    (f g : (l : Λ) → Ω l → ℝ) (event : (l : Λ) → Set (Ω l))
    (hp : ∀ l ∈ logs, 0 ≤ p l) (hf : ∀ l ∈ logs, normalized (μ l) (f l))
    (hg : ∀ l ∈ logs, normalized (μ l) (g l)) (he : ∀ l ∈ logs, MeasurableSet (event l)) :
    |jointEventMass logs p μ f event - jointEventMass logs p μ g event| ≤
      ∑ l ∈ logs, p l * halfL1 (μ l) (f l) (g l) := by
  have hsum : jointEventMass logs p μ f event - jointEventMass logs p μ g event =
      ∑ l ∈ logs, p l * ((∫ x in event l, f l x ∂μ l) - (∫ x in event l, g l x ∂μ l)) := by
    unfold jointEventMass
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hsum]
  calc
    _ ≤ ∑ l ∈ logs, |p l * ((∫ x in event l, f l x ∂μ l) - (∫ x in event l, g l x ∂μ l))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro l hl
      rw [abs_mul, abs_of_nonneg (hp l hl)]
      exact mul_le_mul_of_nonneg_left (event_diff (μ l) (f l) (g l) (hf l hl) (hg l hl) (event l) (he l hl)) (hp l hl)

-- Exceptional log mass pays at most one, because both conditional laws have mass one.
theorem common_log_bound {Λ : Type*} {Ω : Λ → Type*} [∀ l, MeasurableSpace (Ω l)]
    (logs : Finset Λ) (p : Λ → ℝ) (μ : (l : Λ) → Measure (Ω l))
    (f g : (l : Λ) → Ω l → ℝ) (good : Λ → Prop) [DecidablePred good] (cost : ℝ)
    (hp : ∀ l ∈ logs, 0 ≤ p l) (hnorm : ∑ l ∈ logs, p l = 1)
    (hf : ∀ l ∈ logs, normalized (μ l) (f l)) (hg : ∀ l ∈ logs, normalized (μ l) (g l))
    (hcost : 0 ≤ cost) (hgood : ∀ l ∈ logs, good l → halfL1 (μ l) (f l) (g l) ≤ cost) :
    (∑ l ∈ logs, p l * halfL1 (μ l) (f l) (g l)) ≤ cost + ∑ l ∈ logs.filter (fun l => ¬good l), p l := by
  calc
    _ ≤ ∑ l ∈ logs, (p l * cost + if good l then 0 else p l) := by
      apply Finset.sum_le_sum
      intro l hl
      split_ifs with h
      · rw [add_zero]
        exact mul_le_mul_of_nonneg_left (hgood l hl h) (hp l hl)
      · have hle := mul_le_mul_of_nonneg_left (halfL1_le_one (μ l) (f l) (g l) (hf l hl) (hg l hl)) (hp l hl)
        rw [mul_one] at hle
        exact hle.trans (le_add_of_nonneg_left (mul_nonneg (hp l hl) hcost))
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hnorm, one_mul]
      rw [Finset.sum_filter]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      by_cases h : good l <;> simp [h]

theorem product_cost {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : (i : Fin n) → Measure (Ω i)) [∀ i, SigmaFinite (μ i)]
    (f g : (i : Fin n) → Ω i → ℝ) (hf : ∀ i, normalized (μ i) (f i)) (hg : ∀ i, normalized (μ i) (g i))
    (δ : ℝ) (hlocal : ∀ i, halfL1 (μ i) (f i) (g i) ≤ δ) :
    halfL1 (Measure.pi μ) (fun x => ∏ i, f i (x i)) (fun x => ∏ i, g i (x i)) ≤ (n : ℝ)*δ := by
  apply (finite_bound μ f g hf hg).trans
  calc
    _ ≤ ∑ _i : Fin n, δ := Finset.sum_le_sum (fun i _ => hlocal i)
    _ = _ := by simp

theorem product_cost_active {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : (i : Fin n) → Measure (Ω i)) [∀ i, SigmaFinite (μ i)]
    (f g : (i : Fin n) → Ω i → ℝ) (hf : ∀ i, normalized (μ i) (f i)) (hg : ∀ i, normalized (μ i) (g i))
    (active : Finset (Fin n)) (δ : ℝ) (hlocal : ∀ i ∈ active, halfL1 (μ i) (f i) (g i) ≤ δ)
    (hcommon : ∀ i ∉ active, f i = g i) :
    halfL1 (Measure.pi μ) (fun x => ∏ i, f i (x i)) (fun x => ∏ i, g i (x i)) ≤ (active.card : ℝ)*δ := by
  apply (finite_bound μ f g hf hg).trans
  calc
    _ ≤ ∑ i : Fin n, if i ∈ active then δ else 0 := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with hi
      · exact hlocal i hi
      · rw [hcommon i hi]
        simp [halfL1]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp

end
end Telescope

open Telescope

-- Actual product densities may depend on the log, including separate measurable
-- sample spaces for each arm and log. Common-density arms need no comparison.
def commonActionLogTV : Prop :=
  ∀ {Λ : Type} {A : ℕ} {Ω : Λ → Fin A → Type} [∀ l i, MeasurableSpace (Ω l i)]
    (logs : Finset Λ) (p : Λ → ℝ) (μ : (l : Λ) → (i : Fin A) → Measure (Ω l i))
    [∀ l i, SigmaFinite (μ l i)]
    (f g : (l : Λ) → (i : Fin A) → Ω l i → ℝ) (good : Λ → Prop) [DecidablePred good]
    (active : Finset (Fin A)) (d : ℕ) (ε : ℝ),
    (∀ l ∈ logs, 0 ≤ p l) → (∑ l ∈ logs, p l) = 1 →
    (∀ l ∈ logs, ∀ i, normalized (μ l i) (f l i)) →
    (∀ l ∈ logs, ∀ i, normalized (μ l i) (g l i)) →
    (∀ l ∈ logs, good l → ∀ i ∈ active, halfL1 (μ l i) (f l i) (g l i) ≤ (1/2 : ℝ)^d) →
    (∀ l ∈ logs, good l → ∀ i ∉ active, f l i = g l i) →
    (∑ l ∈ logs.filter (fun l => ¬good l), p l) ≤ ε →
    ∀ event : (l : Λ) → Set ((i : Fin A) → Ω l i), (∀ l ∈ logs, MeasurableSet (event l)) →
      |jointEventMass logs p (fun l => Measure.pi (μ l)) (fun l x => ∏ i, f l i (x i)) event -
        jointEventMass logs p (fun l => Measure.pi (μ l)) (fun l x => ∏ i, g l i (x i)) event| ≤
          (active.card : ℝ)*(1/2 : ℝ)^d + ε

theorem checkedCommonActionLogTV : commonActionLogTV := by
  intro Λ A Ω _ logs p μ _ f g good _ active d ε hp hsum hf hg hlocal hcommon hbad event he
  let base (l : Λ) := Measure.pi (μ l)
  let F (l : Λ) (x : (i : Fin A) → Ω l i) := ∏ i, f l i (x i)
  let G (l : Λ) (x : (i : Fin A) → Ω l i) := ∏ i, g l i (x i)
  have hnf : ∀ l ∈ logs, normalized (base l) (F l) := fun l hl => finite_normalized (μ l) (f l) (hf l hl)
  have hng : ∀ l ∈ logs, normalized (base l) (G l) := fun l hl => finite_normalized (μ l) (g l) (hg l hl)
  have hgood (l : Λ) (hl : l ∈ logs) (hlgood : good l) :
      halfL1 (base l) (F l) (G l) ≤ (active.card : ℝ)*(1/2 : ℝ)^d :=
    product_cost_active (μ l) (f l) (g l) (hf l hl) (hg l hl) active _ (hlocal l hl hlgood) (hcommon l hl hlgood)
  have hex := joint_event_bound logs p base F G event hp hnf hng he
  have hcl := common_log_bound logs p base F G good _ hp hsum hnf hng (by positivity) hgood
  exact (hex.trans hcl).trans (add_le_add_left hbad _)

end FrontierRL.Offline

namespace FrontierRL.Offline

open scoped BigOperators

namespace Telescope

noncomputable section

-- The learner observes an iid categorical action sequence with its common law.
def logMass {A n : ℕ} (p : Fin A → ℝ) (log : Fin n → Fin A) : ℝ := ∏ t, p (log t)

def loggedCount {A n : ℕ} (arm : Fin A) (log : Fin n → Fin A) : ℕ :=
  ∑ t, if log t = arm then 1 else 0

theorem logMass_nonneg {A n : ℕ} (p : Fin A → ℝ) (hp : ∀ i, 0 ≤ p i) (log : Fin n → Fin A) :
    0 ≤ logMass p log := Finset.prod_nonneg (fun i _ => hp (log i))

theorem logMass_total {A n : ℕ} (p : Fin A → ℝ) (hp : ∑ i, p i = 1) :
    ∑ log : Fin n → Fin A, logMass p log = 1 := by
  unfold logMass
  rw [← Fintype.sum_pow, hp, one_pow]

theorem count_mgf_one_step {A : ℕ} (p : Fin A → ℝ) (hp : ∑ i, p i = 1) (arm : Fin A) :
    ∑ j, p j * Real.exp (if j = arm then 1 else 0) = 1 + p arm * (Real.exp 1 - 1) := by
  calc
    _ = ∑ j, (p j + if j = arm then p j * (Real.exp 1 - 1) else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs with h
      · ring
      · simp
    _ = _ := by
      rw [Finset.sum_add_distrib, hp]
      simp

theorem count_mgf_exact {A n : ℕ} (p : Fin A → ℝ) (hp : ∑ i, p i = 1) (arm : Fin A) :
    ∑ log : Fin n → Fin A, logMass p log * Real.exp (loggedCount arm log : ℝ) =
      (1 + p arm * (Real.exp 1 - 1)) ^ n := by
  calc
    _ = ∑ log : Fin n → Fin A, ∏ t, p (log t) * Real.exp (if log t = arm then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro log _
      unfold logMass loggedCount
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    _ = (∑ j, p j * Real.exp (if j = arm then 1 else 0)) ^ n := by rw [Fintype.sum_pow]
    _ = _ := by rw [count_mgf_one_step p hp]

theorem count_mgf_upper {A n : ℕ} (p : Fin A → ℝ) (hp₀ : ∀ i, 0 ≤ p i)
    (hp₁ : ∑ i, p i = 1) (arm : Fin A) :
    ∑ log : Fin n → Fin A, logMass p log * Real.exp (loggedCount arm log : ℝ) ≤
      Real.exp (2 * (n : ℝ) * p arm) := by
  rw [count_mgf_exact p hp₁ arm]
  have hexp : Real.exp 1 - 1 ≤ 2 := by
    have h := Real.abs_exp_sub_one_le (x := 1) (by norm_num)
    exact (le_abs_self _).trans (by simpa using h)
  have hb : 0 ≤ 1 + p arm * (Real.exp 1 - 1) := by
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
    exact add_nonneg zero_le_one (mul_nonneg (hp₀ _) (sub_nonneg.mpr he))
  have hc : 1 + p arm * (Real.exp 1 - 1) ≤ Real.exp (2*p arm) := by
    have h := mul_le_mul_of_nonneg_left hexp (hp₀ arm)
    linarith [Real.add_one_le_exp (2*p arm)]
  calc
    _ ≤ (Real.exp (2*p arm)) ^ n := pow_le_pow_left₀ hb hc n
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

def countBad {A n : ℕ} (p : Fin A → ℝ) (L : ℝ) (arm : Fin A) (log : Fin n → Fin A) : Prop :=
  2 * (n : ℝ) * p arm + 4*L < (loggedCount arm log : ℝ)

noncomputable instance countBadDecidable {A n : ℕ} (p : Fin A → ℝ) (L : ℝ) (arm : Fin A) (log : Fin n → Fin A) :
    Decidable (countBad p L arm log) := Classical.propDecidable _

theorem one_count_failure {A n : ℕ} (p : Fin A → ℝ) (hp₀ : ∀ i, 0 ≤ p i)
    (hp₁ : ∑ i, p i = 1) (L : ℝ) (arm : Fin A) :
    (∑ log ∈ (Finset.univ : Finset (Fin n → Fin A)).filter (countBad p L arm), logMass p log) ≤ Real.exp (-4*L) := by
  classical
  let cutoff := 2 * (n : ℝ) * p arm + 4*L
  let bad := (Finset.univ : Finset (Fin n → Fin A)).filter (countBad p L arm)
  have hle : (∑ log ∈ bad, logMass p log) * Real.exp cutoff ≤ Real.exp (2 * (n : ℝ) * p arm) := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ log ∈ bad, logMass p log * Real.exp (loggedCount arm log : ℝ) := by
        apply Finset.sum_le_sum
        intro log hl
        have hc : cutoff < (loggedCount arm log : ℝ) := (Finset.mem_filter.mp hl).2
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp_of_le hc.le) (logMass_nonneg p hp₀ log)
      _ ≤ ∑ log : Fin n → Fin A, logMass p log * Real.exp (loggedCount arm log : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro log _ _
        exact mul_nonneg (logMass_nonneg p hp₀ log) (Real.exp_nonneg _)
      _ ≤ _ := count_mgf_upper (n := n) p hp₀ hp₁ arm
  change (∑ log ∈ bad, logMass p log) ≤ Real.exp (-4*L)
  apply (mul_le_mul_iff_right₀ (Real.exp_pos cutoff)).mp
  calc
    Real.exp cutoff * (∑ log ∈ bad, logMass p log) = (∑ log ∈ bad, logMass p log) * Real.exp cutoff := mul_comm _ _
    _ ≤ Real.exp (2 * (n : ℝ) * p arm) := hle
    _ = Real.exp cutoff * Real.exp (-4*L) := by
      rw [← Real.exp_add]
      congr 1
      unfold cutoff
      ring

def countGood {A n : ℕ} (p : Fin A → ℝ) (L : ℝ) (log : Fin n → Fin A) : Prop :=
  ∀ arm, (loggedCount arm log : ℝ) ≤ 2*(n : ℝ)*p arm + 4*L

noncomputable instance countGoodDecidable {A n : ℕ} (p : Fin A → ℝ) (L : ℝ) (log : Fin n → Fin A) :
    Decidable (countGood p L log) := Classical.propDecidable _

theorem all_count_failure {A n : ℕ} (p : Fin A → ℝ) (hp₀ : ∀ i, 0 ≤ p i)
    (hp₁ : ∑ i, p i = 1) (L : ℝ) :
    (∑ log ∈ (Finset.univ : Finset (Fin n → Fin A)).filter (fun log => ¬countGood p L log), logMass p log) ≤
      (A : ℝ)*Real.exp (-4*L) := by
  classical
  have hpoint (log : Fin n → Fin A) : (if ¬countGood p L log then logMass p log else 0) ≤
      ∑ arm : Fin A, if countBad p L arm log then logMass p log else 0 := by
    by_cases h : countGood p L log
    · rw [if_neg (not_not.mpr h)]
      apply Finset.sum_nonneg
      intro arm _
      split_ifs <;> first | exact logMass_nonneg p hp₀ log | rfl
    · rw [if_pos h]
      have hh : ∃ arm : Fin A, countBad p L arm log := by
        unfold countGood at h
        push_neg at h
        exact h
      obtain ⟨arm, harm⟩ := hh
      have hn : ∀ j ∈ (Finset.univ : Finset (Fin A)), 0 ≤
          (if countBad p L j log then logMass p log else 0) := by
        intro j _
        split_ifs <;> first | exact logMass_nonneg p hp₀ log | rfl
      have hs := Finset.single_le_sum hn (Finset.mem_univ arm)
      rw [if_pos harm] at hs
      exact hs
  calc
    _ = ∑ log : Fin n → Fin A, if ¬countGood p L log then logMass p log else 0 := by rw [Finset.sum_filter]
    _ ≤ ∑ log : Fin n → Fin A, ∑ arm : Fin A, if countBad p L arm log then logMass p log else 0 :=
      Finset.sum_le_sum (fun log _ => hpoint log)
    _ = ∑ arm : Fin A, ∑ log : Fin n → Fin A, if countBad p L arm log then logMass p log else 0 := Finset.sum_comm
    _ = ∑ arm : Fin A, ∑ log ∈ (Finset.univ : Finset (Fin n → Fin A)).filter (countBad p L arm), logMass p log := by
      apply Finset.sum_congr rfl
      intro arm _
      rw [Finset.sum_filter]
    _ ≤ ∑ _arm : Fin A, Real.exp (-4*L) := Finset.sum_le_sum (fun arm _ => one_count_failure p hp₀ hp₁ L arm)
    _ = _ := by simp

end
end Telescope
end FrontierRL.Offline
namespace FrontierRL.Offline

open MeasureTheory
open scoped BigOperators
open Likelihood Telescope

namespace Telescope

noncomputable section

def moderateRadius (w L : ℝ) : ℝ := (1/100)/(w*L)

theorem count_radius_small (N z w L : ℝ) (hw : 1 ≤ w) (hL : 5 ≤ L)
    (hz : z ≤ 2*w^2) (hN : N ≤ 2*z+4*L) : N * moderateRadius w L ^ 2 ≤ 1/4 := by
  calc
    _ ≤ 8*(1/100 : ℝ)^2/L := Hard.countControlsShift N z w L (1/100) hw (by linarith) hz hN
    _ ≤ _ := (div_le_iff₀ (show 0<L by linarith)).mpr (by nlinarith)

theorem moderateRadius_nonneg (w L : ℝ) (hw : 1 ≤ w) (hL : 5 ≤ L) : 0 ≤ moderateRadius w L := by
  unfold moderateRadius
  exact div_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))

theorem mixture_normalized {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (points : Finset ι) (weight location : ι → ℝ) (N : ℝ) (statistic : Ω → ℝ)
    (hmgf : gaussianMGF μ N statistic) (hweight : ∀ i ∈ points, 0 ≤ weight i)
    (hnorm : ∑ i ∈ points, weight i = 1) : normalized μ (difference points weight location N statistic) := by
  refine ⟨difference_integrable μ points weight location N statistic hmgf, ?_, ?_⟩
  · intro x
    unfold difference likelihood
    exact Finset.sum_nonneg (fun i hi => mul_nonneg (hweight i hi) (Real.exp_nonneg _))
  · rw [difference_integral μ points weight location N statistic hmgf, hnorm]

theorem exp_half_le_two : Real.exp (1/2 : ℝ) ≤ 2 := by
  have h := Real.exp_bound_div_one_sub_of_interval (x := (1/2 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem half_power_bound (d : ℕ) (L : ℝ) (hd : 4*L ≤ (d : ℝ)) :
    (1/2 : ℝ)^d ≤ Real.exp (-2*L) := by
  have hbase : (1/2 : ℝ) ≤ Real.exp (-1/2 : ℝ) := by
    rw [show (-1/2 : ℝ) = -(1/2) by ring, Real.exp_neg, ← one_div]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    linarith [exp_half_le_two]
  calc
    _ ≤ (Real.exp (-1/2 : ℝ))^d := pow_le_pow_left₀ (by norm_num) hbase _
    _ = Real.exp ((d : ℝ)*(-1/2)) := (Real.exp_nat_mul _ d).symm
    _ ≤ _ := Real.exp_le_exp_of_le (by linarith)

theorem exp_five_bound (L : ℝ) (hL : 5 ≤ L) : Real.exp (-L) < 1/10 := by
  have hb : 7/2 ≤ Real.exp (L/2) := by linarith [Real.add_one_le_exp (L/2)]
  have hp := pow_le_pow_left₀ (show (0:ℝ) ≤ 7/2 by norm_num) hb 2
  rw [← Real.exp_nat_mul] at hp
  have harg : (↑(2 : ℕ) : ℝ)*(L/2) = L := by norm_num; ring
  rw [harg] at hp
  have hten : 10 < Real.exp L := by nlinarith
  rw [Real.exp_neg, ← one_div]
  apply (div_lt_iff₀ (Real.exp_pos L)).mpr
  linarith

theorem moderate_total_bound (A d : ℕ) (L : ℝ) (hL : 5 ≤ L) (hd : 4*L ≤ (d : ℝ))
    (hA : (A : ℝ) ≤ Real.exp L / 200) :
    (A : ℝ)*(1/2 : ℝ)^d + (A : ℝ)*Real.exp (-4*L) < 1/1000 := by
  have h₁ : (A : ℝ)*(1/2 : ℝ)^d ≤ Real.exp (-L)/200 := by
    calc
      _ ≤ (A : ℝ)*Real.exp (-2*L) := mul_le_mul_of_nonneg_left (half_power_bound d L hd) (by positivity)
      _ ≤ (Real.exp L/200)*Real.exp (-2*L) := mul_le_mul_of_nonneg_right hA (Real.exp_nonneg _)
      _ = _ := by rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
  have h₂ : (A : ℝ)*Real.exp (-4*L) ≤ Real.exp (-3*L)/200 := by
    calc
      _ ≤ (Real.exp L/200)*Real.exp (-4*L) := mul_le_mul_of_nonneg_right hA (Real.exp_nonneg _)
      _ = _ := by rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
  have h₃ : Real.exp (-3*L) ≤ Real.exp (-L) := Real.exp_le_exp_of_le (by linarith)
  linarith [exp_five_bound L hL]

end
end Telescope

-- This is the moderate-bin comparison for an actual iid categorical action law.
-- For any realized log, each arm's reward-space statistic has its own count MGF.
-- The atom locations and weights are fixed per arm across all logs. Arbitrary
-- independent common factors outside the moderate set cancel by the product bound.
def moderateLogMixtureTV : Prop :=
  ∀ {A n : ℕ} {ι : Type} {Ω : (Fin n → Fin A) → Fin A → Type}
    [∀ log i, MeasurableSpace (Ω log i)]
    (μ : (log : Fin n → Fin A) → (i : Fin A) → Measure (Ω log i)) [∀ log i, IsProbabilityMeasure (μ log i)]
    (statistic : (log : Fin n → Fin A) → (i : Fin A) → Ω log i → ℝ)
    (p w : Fin A → ℝ) (L : ℝ) (d : ℕ) (active : Finset (Fin A)) (points : Finset ι)
    (first second location : Fin A → ι → ℝ),
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → 5 ≤ L →
    (∀ i ∈ active, 1 ≤ w i ∧ (n : ℝ)*p i ≤ 2*w i ^ 2) →
    (∀ log i, gaussianMGF (μ log i) (loggedCount i log : ℝ) (statistic log i)) →
    (∀ i j, j ∈ points → 0 ≤ first i j ∧ 0 ≤ second i j) →
    (∀ i, (∑ j ∈ points, first i j) = 1 ∧ (∑ j ∈ points, second i j) = 1) →
    (∀ i ∈ active, ∀ j ∈ points, |location i j| ≤ moderateRadius (w i) L) →
    (∀ i ∈ active, ∀ q ≤ d, moment points (first i) (location i) q = moment points (second i) (location i) q) →
    (∀ i ∉ active, first i = second i) →
    ∀ event : (log : Fin n → Fin A) → Set ((i : Fin A) → Ω log i), (∀ log, MeasurableSet (event log)) →
      |jointEventMass Finset.univ (logMass p) (fun log => Measure.pi (μ log))
        (fun log x => ∏ i, difference points (first i) (location i) (loggedCount i log : ℝ) (statistic log i) (x i)) event -
        jointEventMass Finset.univ (logMass p) (fun log => Measure.pi (μ log))
        (fun log x => ∏ i, difference points (second i) (location i) (loggedCount i log : ℝ) (statistic log i) (x i)) event| ≤
      (A : ℝ)*(1/2 : ℝ)^d + (A : ℝ)*Real.exp (-4*L)

theorem checkedModerateLogMixtureTV : moderateLogMixtureTV := by
  intro A n ι Ω _ μ _ statistic p w L d active points first second location hp₀ hp₁ hL hw hmgf hpos hnorm hsupp hmatch hcommon event he
  classical
  let f (log : Fin n → Fin A) (i : Fin A) := difference points (first i) (location i)
    (loggedCount i log : ℝ) (statistic log i)
  let g (log : Fin n → Fin A) (i : Fin A) := difference points (second i) (location i)
    (loggedCount i log : ℝ) (statistic log i)
  have hnf : ∀ log i, normalized (μ log i) (f log i) := fun log i =>
    mixture_normalized (μ log i) points (first i) (location i) _ _ (hmgf log i)
      (fun j hj => (hpos i j hj).1) (hnorm i).1
  have hng : ∀ log i, normalized (μ log i) (g log i) := fun log i =>
    mixture_normalized (μ log i) points (second i) (location i) _ _ (hmgf log i)
      (fun j hj => (hpos i j hj).2) (hnorm i).2
  have hlocal (log : Fin n → Fin A) (hgood : countGood p L log) (i : Fin A) (hi : i ∈ active) :
      halfL1 (μ log i) (f log i) (g log i) ≤ (1/2 : ℝ)^d := by
    let a := moderateRadius (w i) L
    have hsmall : (loggedCount i log : ℝ)*a^2 ≤ 1/4 :=
      count_radius_small (loggedCount i log : ℝ) ((n : ℝ)*p i) (w i) L (hw i hi).1 hL (hw i hi).2 (by simpa only [mul_assoc] using hgood i)
    have hprior : twoPriorMomentMatch points (first i) (second i) (location i) d :=
      ⟨hpos i, (hnorm i).1, (hnorm i).2, hmatch i hi⟩
    have h := checkedMatchedMixtureTV (μ log i) points (first i) (second i) (location i)
      (loggedCount i log : ℝ) a d (statistic log i) (hmgf log i) (by positivity)
      (moderateRadius_nonneg (w i) L (hw i hi).1 hL) hsmall (hsupp i hi) hprior
    exact h.1.le
  have hsame (log : Fin n → Fin A) (i : Fin A) (hi : i ∉ active) : f log i = g log i := by
    unfold f g
    rw [hcommon i hi]
  have htv := checkedCommonActionLogTV Finset.univ (logMass p) μ f g (countGood p L) active d
      ((A : ℝ)*Real.exp (-4*L)) (fun log _ => logMass_nonneg p hp₀ log) (logMass_total p hp₁)
      (fun log _ i => hnf log i) (fun log _ i => hng log i)
      (fun log _ hgood i hi => hlocal log hgood i hi) (fun log _ _ i hi => hsame log i hi)
      (all_count_failure p hp₀ hp₁ L) event (fun log _ => he log)
  have hc : active.card ≤ A := by simpa using Finset.card_le_univ active
  have hcard : (active.card : ℝ) ≤ (A : ℝ) := by exact_mod_cast hc
  exact htv.trans (add_le_add_right (mul_le_mul_of_nonneg_right hcard (by positivity)) _)

end FrontierRL.Offline

namespace FrontierRL.Offline

open scoped BigOperators

namespace ModerateBridge

open Match Likelihood Telescope

noncomputable section

-- The atom list consists of the d+1 Chebyshev nodes and one additional atom.
def priorPoints (d : ℕ) : Finset ℕ := Finset.range (d+2)

def appendAtom (d : ℕ) (base : ℕ → ℝ) (extra : ℝ) (j : ℕ) : ℝ :=
  if j ≤ d then base j else extra

theorem sum_append (d : ℕ) (base : ℕ → ℝ) (extra : ℝ) :
    ∑ j ∈ priorPoints d, appendAtom d base extra j =
      (∑ j ∈ Finset.range (d+1), base j) + extra := by
  unfold priorPoints
  rw [Finset.sum_range_succ]
  have he : appendAtom d base extra (d+1) = extra := by simp [appendAtom]
  rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

theorem moment_append (d q : ℕ) (weights locations : ℕ → ℝ) (atom position : ℝ) :
    moment (priorPoints d) (appendAtom d weights atom) (appendAtom d locations position) q =
      (∑ j ∈ Finset.range (d+1), weights j * locations j ^ q) + atom * position ^ q := by
  unfold moment
  rw [← sum_append d (fun j => weights j * locations j ^ q) (atom * position ^ q)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j ≤ d <;> simp [appendAtom, h]

def badMass (points : Finset ℕ) (weight location : ℕ → ℝ) (nominal : ℝ) : ℝ :=
  ∑ j ∈ points, if location j = nominal then 0 else weight j

theorem badMass_le_deficit (points : Finset ℕ) (weight location : ℕ → ℝ) (nominal : ℝ)
    (hpos : ∀ j ∈ points, 0 ≤ weight j) (hnorm : ∑ j ∈ points, weight j = 1)
    (endpoint : ℕ) (he : endpoint ∈ points) (hloc : location endpoint = nominal) :
    badMass points weight location nominal ≤ 1 - weight endpoint := by
  classical
  have hpoint (j : ℕ) (hj : j ∈ points) : (if location j = nominal then 0 else weight j) ≤
      weight j - (if j = endpoint then weight endpoint else 0) := by
    by_cases h : j = endpoint
    · subst j
      simp [hloc]
    · rw [if_neg h, sub_zero]
      by_cases h' : location j = nominal <;> simp [h', hpos j hj]
  unfold badMass
  calc
    _ ≤ ∑ j ∈ points, (weight j - (if j = endpoint then weight endpoint else 0)) := Finset.sum_le_sum hpoint
    _ = _ := by rw [Finset.sum_sub_distrib, hnorm]; simp [he]

-- The physical upward shift is shared by all retained arms.
def nominalShift (r L : ℝ) : ℝ := r / (10000000000 * L^3)

theorem radius_eq (w L : ℝ) (hw : 0 < w) (hL : 0 < L) :
    moderateRadius w L = 1/(100*w*L) := by
  unfold moderateRadius
  field_simp

theorem shift_parameters (d : ℕ) (r w L : ℝ) (hr : 0 < r) (hw : 1 ≤ w) (hL : 5 ≤ L)
    (hrw : r*w ≤ 1) (hd : 0 < d) (hdmax : (d : ℝ) ≤ 5*L) :
    let a := moderateRadius w L
    let ρ := nominalShift r L
    let s := ρ/a
    0 < a ∧ a ≤ 1/4 ∧ 0 < ρ ∧ ρ ≤ a ∧ 0 < s ∧ (d : ℝ)^2*s ≤ 1/4 ∧
      (d : ℝ)^2*s ≤ (25/100000000)*r*w := by
  dsimp only
  have hw' : 0 < w := by linarith
  have hL' : 0 < L := by linarith
  have ha : 0 < moderateRadius w L := by unfold moderateRadius; positivity
  have hρ : 0 < nominalShift r L := by unfold nominalShift; positivity
  have hs : 0 < nominalShift r L / moderateRadius w L := div_pos hρ ha
  have hratio := (Hard.strongerScaleRatios L r w (d : ℝ) hL' hr.le hw' (by positivity) hdmax).2
  rw [← radius_eq w L hw' hL'] at hratio
  change (d : ℝ)^2*(nominalShift r L/moderateRadius w L) ≤ _ at hratio
  have hsmall : (d : ℝ)^2*(nominalShift r L/moderateRadius w L) ≤ 1/4 := by
    calc
      _ ≤ (25/100000000:ℝ)*(r*w) := by simpa only [mul_assoc] using hratio
      _ ≤ (25/100000000:ℝ)*1 := mul_le_mul_of_nonneg_left hrw (by norm_num)
      _ ≤ _ := by norm_num
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2 : 1 ≤ (d : ℝ)^2 := by nlinarith
  have hsone : nominalShift r L/moderateRadius w L ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hd2 hs.le
    linarith
  have hρle : nominalShift r L ≤ moderateRadius w L := (div_le_one ha).mp hsone
  have hale : moderateRadius w L ≤ 1/4 := by
    unfold moderateRadius
    apply (div_le_iff₀ (mul_pos hw' hL')).mpr
    have hden : 5 ≤ w*L := by
      calc
        _ ≤ 1*L := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hw hL'.le
    linarith
  exact ⟨ha,hale,hρ,hρle,hs,hsmall,hratio⟩

-- This object uses one common finite atom list for the two priors.
structure Pair where
  first : ℕ → ℝ
  second : ℕ → ℝ
  location : ℕ → ℝ

structure Normalized (d : ℕ) (pair : Pair) : Prop where
  nonneg : ∀ j ∈ priorPoints d, 0 ≤ pair.first j ∧ 0 ≤ pair.second j
  total : (∑ j ∈ priorPoints d, pair.first j) = 1 ∧ (∑ j ∈ priorPoints d, pair.second j) = 1

structure ArmWitness (d : ℕ) (r w L : ℝ) (pair : Pair) : Prop where
  normalized : Normalized d pair
  firstNodes : ∀ j ≤ d, pair.first j = weightPositive
    (coef d (node d) (1+2*(nominalShift r L/moderateRadius w L)) j) /
    ((chebValue d (nominalShift r L/moderateRadius w L)+1)/2)
  secondNodes : ∀ j ≤ d, pair.second j = weightNegative
    (coef d (node d) (1+2*(nominalShift r L/moderateRadius w L)) j) /
    ((chebValue d (nominalShift r L/moderateRadius w L)+1)/2)
  locations : ∀ j ≤ d, pair.location j = moderateRadius w L * scaledNode d j
  firstExtra : pair.first (d+1) = 0
  secondExtra : pair.second (d+1) = 1 / ((chebValue d (nominalShift r L/moderateRadius w L)+1)/2)
  locationExtra : pair.location (d+1) = nominalShift r L
  support : ∀ j ∈ priorPoints d, |pair.location j| ≤ moderateRadius w L
  means : ∀ j ∈ priorPoints d, 0 ≤ 1/2 + pair.location j ∧ 1/2 + pair.location j ≤ 1
  firstNominal : ∀ j ∈ priorPoints d, 0 < pair.first j → pair.location j ≤ 0
  secondNominal : ∀ j ∈ priorPoints d, pair.location j ≤ nominalShift r L
  matching : ∀ q ≤ d, moment (priorPoints d) pair.first pair.location q = moment (priorPoints d) pair.second pair.location q
  firstBad : badMass (priorPoints d) pair.first pair.location 0 ≤ (50/100000000)*r*w
  secondBad : badMass (priorPoints d) pair.second pair.location (nominalShift r L) ≤ (50/100000000)*r*w
  secondGap : nominalShift r L ≤ ∑ j ∈ priorPoints d, pair.second j * (nominalShift r L - pair.location j)

theorem armWitness_exists (d : ℕ) (r w L : ℝ) (hr : 0 < r) (hw : 1 ≤ w) (hL : 5 ≤ L)
    (hrw : r*w ≤ 1) (hd : 0 < d) (hdmax : (d : ℝ) ≤ 5*L) :
      ∃ pair : Pair, ArmWitness d r w L pair := by
  let a := moderateRadius w L
  let ρ := nominalShift r L
  let s := ρ/a
  obtain ⟨ha,haMax,hρ,hρle,hs,hsmall,hweighted⟩ := shift_parameters d r w L hr hw hL hrw hd hdmax
  change (0:ℝ) < a at ha
  change a ≤ 1/4 at haMax
  change 0 < ρ at hρ
  change ρ ≤ a at hρle
  change 0 < s at hs
  change (d : ℝ)^2*s ≤ 1/4 at hsmall
  change (d : ℝ)^2*s ≤ (25/100000000)*r*w at hweighted
  have hscale : a*s = ρ := by
    unfold s
    field_simp
  obtain ⟨first,second,atom,_,hzero,_,hformula,hpos,hatomFormula,hatom,_,hfirst,hsecond,_,hatomBad,hfirstBad,hmatch⟩ :=
    checkedMoments d hd s hs hsmall
  obtain ⟨hnodeRange,hnodeMatch⟩ := checkedRescaledMoments d s a first second atom ha hmatch
  let pair : Pair := ⟨appendAtom d first 0, appendAtom d second atom, appendAtom d (fun j => a*scaledNode d j) ρ⟩
  have hf (j : ℕ) (hj : j ≤ d) : pair.first j = first j := if_pos hj
  have hg (j : ℕ) (hj : j ≤ d) : pair.second j = second j := if_pos hj
  have hx (j : ℕ) (hj : j ≤ d) : pair.location j = a*scaledNode d j := if_pos hj
  have hfe (j : ℕ) (hj : ¬j ≤ d) : pair.first j = 0 := if_neg hj
  have hge (j : ℕ) (hj : ¬j ≤ d) : pair.second j = atom := if_neg hj
  have hxe (j : ℕ) (hj : ¬j ≤ d) : pair.location j = ρ := if_neg hj
  have hnorm : Normalized d pair := by
    constructor
    · intro j _
      by_cases h : j ≤ d
      · rw [hf j h, hg j h]
        exact hpos j h
      · rw [hfe j h,hge j h]
        exact ⟨le_refl 0,hatom.le⟩
    · constructor
      · change ∑ j ∈ priorPoints d, appendAtom d first 0 j = 1
        rw [sum_append, hfirst, add_zero]
      · change ∑ j ∈ priorPoints d, appendAtom d second atom j = 1
        rw [sum_append, hsecond]
  have hsupport (j : ℕ) (_ : j ∈ priorPoints d) : |pair.location j| ≤ a := by
    rw [abs_le]
    by_cases h : j ≤ d
    · rw [hx j h]
      exact ⟨(hnodeRange j h).1,(hnodeRange j h).2.trans ha.le⟩
    · rw [hxe j h]
      exact ⟨by linarith,hρle⟩
  have hfirstNominal (j : ℕ) (_ : j ∈ priorPoints d) (hj : 0 < pair.first j) : pair.location j ≤ 0 := by
    by_cases h : j ≤ d
    · rw [hx j h]
      exact (hnodeRange j h).2
    · rw [hfe j h] at hj
      exact (lt_irrefl _ hj).elim
  have hsecondNominal (j : ℕ) (_ : j ∈ priorPoints d) : pair.location j ≤ ρ := by
    by_cases h : j ≤ d
    · rw [hx j h]
      exact (hnodeRange j h).2.trans hρ.le
    · rw [hxe j h]
  have hmatched : ∀ q ≤ d, moment (priorPoints d) pair.first pair.location q =
      moment (priorPoints d) pair.second pair.location q := by
    intro q hq
    change moment (priorPoints d) (appendAtom d first 0) (appendAtom d (fun j => a*scaledNode d j) ρ) q =
      moment (priorPoints d) (appendAtom d second atom) (appendAtom d (fun j => a*scaledNode d j) ρ) q
    rw [moment_append, moment_append, zero_mul, add_zero]
    simpa only [hscale] using hnodeMatch q hq
  have hbadScale : 2*(d : ℝ)^2*s ≤ (50/100000000)*r*w := by linarith only [hweighted]
  have hbadFirst : badMass (priorPoints d) pair.first pair.location 0 ≤ (50/100000000)*r*w := by
    have hmem : (0 : ℕ) ∈ priorPoints d := by simp [priorPoints]
    have hend : pair.location 0 = 0 := by rw [hx 0 (Nat.zero_le d), hzero, mul_zero]
    calc
      _ ≤ 1-pair.first 0 := badMass_le_deficit _ _ _ _ (fun j hj => (hnorm.nonneg j hj).1) hnorm.total.1 _ hmem hend
      _ = 1-first 0 := by rw [hf 0 (Nat.zero_le d)]
      _ ≤ 2*(d : ℝ)^2*s := hfirstBad
      _ ≤ _ := hbadScale
  have hextra : ¬d+1 ≤ d := by omega
  have hbadSecond : badMass (priorPoints d) pair.second pair.location ρ ≤ (50/100000000)*r*w := by
    have hmem : d+1 ∈ priorPoints d := by simp [priorPoints]
    calc
      _ ≤ 1-pair.second (d+1) := badMass_le_deficit _ _ _ _ (fun j hj => (hnorm.nonneg j hj).2) hnorm.total.2 _ hmem (hxe _ hextra)
      _ = 1-atom := by rw [hge _ hextra]
      _ ≤ 2*(d : ℝ)^2*s := hatomBad
      _ ≤ _ := hbadScale
  have hmean : ∑ j ∈ priorPoints d, pair.first j * pair.location j ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    have hn := (hnorm.nonneg j hj).1
    by_cases hp : 0 < pair.first j
    · exact mul_nonpos_of_nonneg_of_nonpos hn (hfirstNominal j hj hp)
    · rw [le_antisymm (le_of_not_gt hp) hn, zero_mul]
  have hsecondMean : ∑ j ∈ priorPoints d, pair.second j * pair.location j ≤ 0 := by
    have hm := hmatched 1 hd
    unfold moment at hm
    simp only [pow_one] at hm
    rw [← hm]
    exact hmean
  have hgap : ρ ≤ ∑ j ∈ priorPoints d, pair.second j*(ρ-pair.location j) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hnorm.total.2, one_mul]
    linarith
  refine ⟨pair,⟨hnorm,?_,?_,hx,hfe _ hextra,?_,hxe _ hextra,hsupport,?_,hfirstNominal,hsecondNominal,
    hmatched,hbadFirst,hbadSecond,hgap⟩⟩
  · intro j hj
    rw [hf j hj]
    exact (hformula j hj).1
  · intro j hj
    rw [hg j hj]
    exact (hformula j hj).2
  · rw [hge _ hextra]
    exact hatomFormula
  · intro j hj
    obtain ⟨hlo,hhi⟩ := abs_le.mp (hsupport j hj)
    constructor <;> linarith

end
end ModerateBridge
end FrontierRL.Offline
namespace FrontierRL.Offline

open MeasureTheory
open scoped BigOperators

namespace ModerateBridge

open Telescope Likelihood

noncomputable section

-- The common non-moderate priors may be fixed or finite mixtures on the same
-- atom index set. Their paired weights coincide, so they cancel in telescope.
theorem family_exists {A : ℕ} (d : ℕ) (r L : ℝ) (w : Fin A → ℝ) (active : Finset (Fin A))
    (common : Fin A → Pair) (hr : 0 < r) (hL : 5 ≤ L) (hd : 0 < d) (hdmax : (d : ℝ) ≤ 5*L)
    (hw : ∀ i ∈ active, 1 ≤ w i ∧ r*w i ≤ 1)
    (hcommon : ∀ i ∉ active, Normalized d (common i) ∧ (common i).first = (common i).second) :
    ∃ family : Fin A → Pair, (∀ i, Normalized d (family i)) ∧
      (∀ i ∈ active, ArmWitness d r (w i) L (family i)) ∧
      (∀ i ∉ active, family i = common i) ∧
      (∀ i ∉ active, (family i).first = (family i).second) := by
  classical
  have hall (i : Fin A) : ∃ pair : Pair,
      Normalized d pair ∧ (i ∈ active → ArmWitness d r (w i) L pair) ∧ (i ∉ active → pair = common i) := by
    by_cases hi : i ∈ active
    · obtain ⟨pair,hpair⟩ := armWitness_exists d r (w i) L hr (hw i hi).1 hL (hw i hi).2 hd hdmax
      exact ⟨pair,hpair.normalized,fun _ => hpair,fun h => (h hi).elim⟩
    · exact ⟨common i,(hcommon i hi).1,fun h => (hi h).elim,fun _ => rfl⟩
  choose family hnorm hactive hsame using hall
  exact ⟨family,hnorm,hactive,hsame,fun i hi => by rw [hsame i hi]; exact (hcommon i hi).2⟩

theorem family_budget {A : ℕ} (d : ℕ) (r L h k : ℝ) (w : Fin A → ℝ) (active : Finset (Fin A))
    (family : Fin A → Pair) (hr : 0 ≤ r) (hw : ∀ i ∈ active, 1 ≤ w i)
    (hactive : ∀ i ∈ active, ArmWitness d r (w i) L (family i))
    (hbudget : h + r*(∑ i ∈ active, w i) ≤ k) :
    (∑ i ∈ active, badMass (priorPoints d) (family i).first (family i).location 0) ≤ (k-h)/1000 ∧
    (∑ i ∈ active, badMass (priorPoints d) (family i).second (family i).location (nominalShift r L)) ≤ (k-h)/1000 := by
  have hwtotal : 0 ≤ ∑ i ∈ active, w i := Finset.sum_nonneg (fun i hi => by linarith [hw i hi])
  have hk : 0 ≤ k-h := by linarith [mul_nonneg hr hwtotal]
  have htotal : (50/100000000:ℝ)*r*(∑ i ∈ active, w i) ≤ (k-h)/1000 := by
    calc
      _ = (50/100000000:ℝ)*(r*(∑ i ∈ active, w i)) := by ring
      _ ≤ (50/100000000:ℝ)*(k-h) := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      _ ≤ _ := by linarith
  constructor
  · calc
      _ ≤ ∑ i ∈ active, (50/100000000:ℝ)*r*w i := Finset.sum_le_sum (fun i hi => (hactive i hi).firstBad)
      _ = (50/100000000:ℝ)*r*(∑ i ∈ active, w i) := by rw [Finset.mul_sum]
      _ ≤ _ := htotal
  · calc
      _ ≤ ∑ i ∈ active, (50/100000000:ℝ)*r*w i := Finset.sum_le_sum (fun i hi => (hactive i hi).secondBad)
      _ = (50/100000000:ℝ)*r*(∑ i ∈ active, w i) := by rw [Finset.mul_sum]
      _ ≤ _ := htotal

def modelMass {A n : ℕ} {Ω : (Fin n → Fin A) → Fin A → Type}
    [∀ log i, MeasurableSpace (Ω log i)] (μ : (log : Fin n → Fin A) → (i : Fin A) → Measure (Ω log i))
    [∀ log i, IsProbabilityMeasure (μ log i)] (statistic : (log : Fin n → Fin A) → (i : Fin A) → Ω log i → ℝ)
    (d : ℕ) (p : Fin A → ℝ) (family : Fin A → Pair) (weight : Pair → ℕ → ℝ)
    (event : (log : Fin n → Fin A) → Set ((i : Fin A) → Ω log i)) : ℝ :=
  jointEventMass Finset.univ (logMass p) (fun log => Measure.pi (μ log))
    (fun log x => ∏ i, difference (priorPoints d) (weight (family i)) (family i).location
      (loggedCount i log : ℝ) (statistic log i) (x i)) event

theorem familyTV {A n : ℕ} {Ω : (Fin n → Fin A) → Fin A → Type}
    [∀ log i, MeasurableSpace (Ω log i)] (μ : (log : Fin n → Fin A) → (i : Fin A) → Measure (Ω log i))
    [∀ log i, IsProbabilityMeasure (μ log i)] (statistic : (log : Fin n → Fin A) → (i : Fin A) → Ω log i → ℝ)
    (d : ℕ) (p w : Fin A → ℝ) (r L : ℝ) (active : Finset (Fin A)) (family : Fin A → Pair)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hL : 5 ≤ L)
    (hdmin : 4*L ≤ (d : ℝ)) (hA : (A : ℝ) ≤ Real.exp L/200)
    (hcount : ∀ i ∈ active, 1 ≤ w i ∧ (n : ℝ)*p i ≤ 2*w i^2)
    (hmgf : ∀ log i, gaussianMGF (μ log i) (loggedCount i log : ℝ) (statistic log i))
    (hnorm : ∀ i, Normalized d (family i)) (hactive : ∀ i ∈ active, ArmWitness d r (w i) L (family i))
    (hcommon : ∀ i ∉ active, (family i).first = (family i).second)
    (event : (log : Fin n → Fin A) → Set ((i : Fin A) → Ω log i)) (hevent : ∀ log, MeasurableSet (event log)) :
    |modelMass μ statistic d p family Pair.first event - modelMass μ statistic d p family Pair.second event| ≤
      (A : ℝ)*(1/2 : ℝ)^d+(A : ℝ)*Real.exp (-4*L) ∧
    |modelMass μ statistic d p family Pair.first event - modelMass μ statistic d p family Pair.second event| < 1/1000 := by
  have htv := checkedModerateLogMixtureTV μ statistic p w L d active (priorPoints d)
    (fun i => (family i).first) (fun i => (family i).second) (fun i => (family i).location)
    hp₀ hp₁ hL hcount hmgf (fun i j hj => (hnorm i).nonneg j hj) (fun i => (hnorm i).total)
    (fun i hi j hj => (hactive i hi).support j hj) (fun i hi q hq => (hactive i hi).matching q hq)
    hcommon event hevent
  change |modelMass μ statistic d p family Pair.first event - modelMass μ statistic d p family Pair.second event| ≤ _ at htv
  exact ⟨htv,htv.trans_lt (moderate_total_bound A d L hL hdmin hA)⟩

end
end ModerateBridge

open ModerateBridge Likelihood Telescope

-- Witness assembly for the same actual Chebyshev priors used in the conditional
-- likelihood comparison. The budget and TV conclusions refer to this family.
def moderatePriorBridge : Prop :=
  ∀ {A n : ℕ} {Ω : (Fin n → Fin A) → Fin A → Type}
    [∀ log i, MeasurableSpace (Ω log i)] (μ : (log : Fin n → Fin A) → (i : Fin A) → Measure (Ω log i))
    [∀ log i, IsProbabilityMeasure (μ log i)] (statistic : (log : Fin n → Fin A) → (i : Fin A) → Ω log i → ℝ)
    (d : ℕ) (p w : Fin A → ℝ) (r L h k : ℝ) (active : Finset (Fin A)) (common : Fin A → Pair),
    0 < r → 5 ≤ L → 4*L ≤ (d : ℝ) → (d : ℝ) ≤ 5*L → (A : ℝ) ≤ Real.exp L/200 →
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    (∀ i ∈ active, 1 ≤ w i ∧ r*w i ≤ 1 ∧ (n : ℝ)*p i ≤ 2*w i^2) →
    (h + r*(∑ i ∈ active, w i) ≤ k) →
    (∀ i ∉ active, Normalized d (common i) ∧ (common i).first = (common i).second) →
    (∀ log i, gaussianMGF (μ log i) (loggedCount i log : ℝ) (statistic log i)) →
    ∃ family : Fin A → Pair,
      (∀ i, Normalized d (family i)) ∧ (∀ i ∈ active, ArmWitness d r (w i) L (family i)) ∧
      (∀ i ∉ active, family i = common i) ∧
      (∑ i ∈ active, badMass (priorPoints d) (family i).first (family i).location 0) ≤ (k-h)/1000 ∧
      (∑ i ∈ active, badMass (priorPoints d) (family i).second (family i).location (nominalShift r L)) ≤ (k-h)/1000 ∧
      ∀ event : (log : Fin n → Fin A) → Set ((i : Fin A) → Ω log i), (∀ log, MeasurableSet (event log)) →
        |modelMass μ statistic d p family Pair.first event - modelMass μ statistic d p family Pair.second event| < 1/1000

theorem checkedModeratePriorBridge : moderatePriorBridge := by
  intro A n Ω _ μ _ statistic d p w r L h k active common hr hL hdmin hdmax hA hp₀ hp₁ hw hbudget hcommon hmgf
  have hdpos : 0 < d := by
    have hc : (0 : ℝ) < (d : ℝ) := by linarith
    exact_mod_cast hc
  obtain ⟨family,hnorm,hactive,hsame,houtside⟩ := family_exists d r L w active common hr hL hdpos hdmax
    (fun i hi => ⟨(hw i hi).1,(hw i hi).2.1⟩) hcommon
  obtain ⟨hfirst,hsecond⟩ := family_budget d r L h k w active family hr.le (fun i hi => (hw i hi).1) hactive hbudget
  refine ⟨family,hnorm,hactive,hsame,hfirst,hsecond,?_⟩
  intro event hevent
  exact (familyTV μ statistic d p w r L active family hp₀ hp₁ hL hdmin hA
    (fun i hi => ⟨(hw i hi).1,(hw i hi).2.2⟩) hmgf hnorm hactive houtside event hevent).2

end FrontierRL.Offline

namespace FrontierRL.Offline
namespace Confidence

open MeasureTheory
open scoped BigOperators
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω]

-- Exponential Markov on a finite measure, allowing the mgf bound to be
-- scaled by an event's probability when the measure is a restriction.
theorem exponentialTail (mu : Measure Ω) [IsFiniteMeasure mu]
    (X : Ω → ℝ) (lambda a b q : ℝ) (hlambda : 0 < lambda)
    (hint : Integrable (fun x => Real.exp (lambda * X x)) mu)
    (hmgf : (∫ x, Real.exp (lambda * X x) ∂mu) ≤ q * Real.exp b) :
    mu.real {x | a ≤ X x} ≤ q * Real.exp (b - lambda * a) := by
  have hset : {x | a ≤ X x} = {x | Real.exp (lambda * a) ≤ Real.exp (lambda * X x)} := by
    ext x
    change (a ≤ X x) ↔ Real.exp (lambda * a) ≤ Real.exp (lambda * X x)
    rw [Real.exp_le_exp, mul_le_mul_iff_right₀ hlambda]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun x => Real.exp_nonneg (lambda * X x)) hint
    (Real.exp (lambda * a))
  rw [← hset] at hmarkov
  calc
    mu.real {x | a ≤ X x} ≤ (q * Real.exp b) / Real.exp (lambda * a) := by
      apply (le_div_iff₀ (Real.exp_pos _)).2
      rw [mul_comm]
      exact hmarkov.trans hmgf
    _ = q * Real.exp (b - lambda * a) := by rw [Real.exp_sub]; ring

def ScaledMGF (mu : Measure Ω) (X : Ω → ℝ) (variance q : ℝ) : Prop :=
  ∀ lambda : ℝ,
    Integrable (fun x => Real.exp (lambda * X x)) mu ∧
      (∫ x, Real.exp (lambda * X x) ∂mu) ≤ q * Real.exp (variance * lambda ^ 2 / 2)

theorem subGaussianUpper (mu : Measure Ω) [IsFiniteMeasure mu]
    (X : Ω → ℝ) (variance q a : ℝ) (hv : 0 < variance) (ha : 0 < a)
    (hmgf : ScaledMGF mu X variance q) :
    mu.real {x | a ≤ X x} ≤ q * Real.exp (-(a ^ 2 / (2 * variance))) := by
  let lambda := a / variance
  have hlambda : 0 < lambda := div_pos ha hv
  have h := exponentialTail mu X lambda a (variance * lambda ^ 2 / 2) q hlambda
    (hmgf lambda).1 (hmgf lambda).2
  have heq : variance * lambda ^ 2 / 2 - lambda * a = -(a ^ 2 / (2 * variance)) := by
    dsimp [lambda]
    field_simp
    ring
  simpa only [heq] using h

theorem subGaussianAbsolute (mu : Measure Ω) [IsFiniteMeasure mu]
    (X : Ω → ℝ) (variance q a : ℝ) (hv : 0 < variance) (ha : 0 < a)
    (hmgf : ScaledMGF mu X variance q) :
    mu.real {x | a ≤ |X x|} ≤ 2 * q * Real.exp (-(a ^ 2 / (2 * variance))) := by
  have hneg : ScaledMGF mu (fun x => -X x) variance q := by
    intro lambda
    have heq : (fun x => Real.exp (lambda * -X x)) =
        (fun x => Real.exp ((-lambda) * X x)) := by
      funext x
      congr 1
      ring
    rw [heq]
    simpa only [neg_sq] using hmgf (-lambda)
  have h1 := subGaussianUpper mu X variance q a hv ha hmgf
  have h2 := subGaussianUpper mu (fun x => -X x) variance q a hv ha hneg
  calc
    mu.real {x | a ≤ |X x|} ≤ mu.real ({x | a ≤ X x} ∪ {x | a ≤ -X x}) := by
      refine measureReal_mono ?_ (measure_ne_top mu _)
      intro x hx
      change a ≤ |X x| at hx
      by_cases h : 0 ≤ X x
      · left
        simpa [abs_of_nonneg h] using hx
      · right
        simpa [abs_of_neg (lt_of_not_ge h)] using hx
    _ ≤ mu.real {x | a ≤ X x} + mu.real {x | a ≤ -X x} :=
      measureReal_union_le _ _
    _ ≤ 2 * q * Real.exp (-(a ^ 2 / (2 * variance))) := by linarith

theorem exp_neg_half_le : Real.exp (-(1 / 2 : ℝ)) ≤ 5 / 8 := by
  have hsmall : (9 / 8 : ℝ) ≤ Real.exp (1 / 8) := by
    linarith [Real.add_one_le_exp (1 / 8)]
  have hpow : (9 / 8 : ℝ) ^ 4 ≤ (Real.exp (1 / 8)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hsmall 4
  rw [← Real.exp_nat_mul] at hpow
  have hbase : (8 / 5 : ℝ) ≤ Real.exp (1 / 2) := by
    convert (show (8 / 5 : ℝ) ≤ (9 / 8 : ℝ) ^ 4 by norm_num).trans hpow using 1
    congr 1
    norm_num
  rw [Real.exp_neg]
  apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).2
  linarith

-- Primitive Bernoulli count mgf at -1/2 for n iid samples.
theorem binomialHalfMgf (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p + p * Real.exp (-(1 / 2 : ℝ))) ^ n ≤
      Real.exp (-(3 * (n : ℝ) * p / 8)) := by
  have hbase : 0 ≤ 1 - p + p * Real.exp (-(1 / 2 : ℝ)) :=
    add_nonneg (sub_nonneg.mpr hp1) (mul_nonneg hp0 (Real.exp_nonneg _))
  have hle : 1 - p + p * Real.exp (-(1 / 2 : ℝ)) ≤ 1 - 3 * p / 8 := by
    nlinarith [mul_le_mul_of_nonneg_left exp_neg_half_le hp0]
  have hexp : 1 - 3 * p / 8 ≤ Real.exp (-(3 * p / 8)) := by
    linarith [Real.add_one_le_exp (-(3 * p / 8))]
  calc
    (1 - p + p * Real.exp (-(1 / 2 : ℝ))) ^ n
        ≤ (Real.exp (-(3 * p / 8))) ^ n :=
      pow_le_pow_left₀ hbase (hle.trans hexp) n
    _ = Real.exp (-(3 * (n : ℝ) * p / 8)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

theorem binomialLower (mu : Measure Ω) [IsProbabilityMeasure mu]
    (count : Ω → ℕ) (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hint : Integrable (fun x => Real.exp (-(1 / 2 : ℝ) * (count x : ℝ))) mu)
    (hmgf : (∫ x, Real.exp (-(1 / 2 : ℝ) * (count x : ℝ)) ∂mu) =
      (1 - p + p * Real.exp (-(1 / 2 : ℝ))) ^ n) :
    mu.real {x | (count x : ℝ) ≤ (n : ℝ) * p / 2} ≤
      Real.exp (-((n : ℝ) * p / 8)) := by
  let X : Ω → ℝ := fun x => -(count x : ℝ)
  have heq : (fun x => Real.exp ((1 / 2 : ℝ) * X x)) =
      (fun x => Real.exp (-(1 / 2 : ℝ) * (count x : ℝ))) := by
    funext x
    dsimp [X]
    congr 1
    ring
  have hm : (∫ x, Real.exp ((1 / 2 : ℝ) * X x) ∂mu) ≤
      1 * Real.exp (-(3 * (n : ℝ) * p / 8)) := by
    rw [heq, hmgf, one_mul]
    exact binomialHalfMgf n p hp0 hp1
  have h := exponentialTail mu X (1 / 2) (-((n : ℝ) * p / 2))
    (-(3 * (n : ℝ) * p / 8)) 1 (by norm_num) (by rwa [heq]) hm
  have hset : {x | -((n : ℝ) * p / 2) ≤ X x} =
      {x | (count x : ℝ) ≤ (n : ℝ) * p / 2} := by
    ext x
    change -((n : ℝ) * p / 2) ≤ -(count x : ℝ) ↔ (count x : ℝ) ≤ (n : ℝ) * p / 2
    constructor <;> intro hx <;> linarith
  rw [hset, one_mul] at h
  convert h using 1
  congr 1
  ring

-- Restrict to each possible count. The scaled mgf bound on each fiber
-- is the primitive conditional iid property; zero-mass fibers are allowed.
theorem conditionedMeanTail (mu : Measure Ω) [IsProbabilityMeasure mu]
    (count : Ω → ℕ) (X : Ω → ℝ) (n : ℕ) (variance lower a : ℝ)
    (hc : Measurable count) (hX : Measurable X) (hcount : ∀ x, count x ≤ n)
    (hv : 0 < variance) (hlower : 0 < lower) (ha : 0 < a)
    (hmgf : ∀ k : ℕ, lower ≤ (k : ℝ) → k ≤ n →
      ScaledMGF (mu.restrict (count ⁻¹' {k})) X
        (variance * (k : ℝ)) (mu.real (count ⁻¹' {k}))) :
    mu.real {x | lower ≤ (count x : ℝ) ∧ a ≤ |X x| / (count x : ℝ)} ≤
      2 * Real.exp (-(lower * a ^ 2 / (2 * variance))) := by
  classical
  let high : Finset ℕ := (Finset.range (n + 1)).filter (fun k : ℕ => lower ≤ (k : ℝ))
  let fiber : ℕ → Set Ω := fun k => count ⁻¹' {k}
  let exceed : ℕ → Set Ω := fun k => {x | a * (k : ℝ) ≤ |X x|}
  let failure : ℕ → Set Ω := fun k => exceed k ∩ fiber k
  have hsub : {x | lower ≤ (count x : ℝ) ∧ a ≤ |X x| / (count x : ℝ)} ⊆
      ⋃ k ∈ high, failure k := by
    intro x hx
    change lower ≤ (count x : ℝ) ∧ a ≤ |X x| / (count x : ℝ) at hx
    have hpos : 0 < (count x : ℝ) := hlower.trans_le hx.1
    have hh : count x ∈ high := by
      simp only [high, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hcount x), hx.1⟩
    have hf : x ∈ failure (count x) := by
      change (a * (count x : ℝ) ≤ |X x|) ∧ count x = count x
      exact ⟨(le_div_iff₀ hpos).mp hx.2, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨count x, hh, hf⟩
  have hfiber : ∀ k, MeasurableSet (fiber k) := fun k =>
    hc (measurableSet_singleton k)
  have hterm : ∀ k ∈ high, mu.real (failure k) ≤
      2 * mu.real (fiber k) * Real.exp (-(lower * a ^ 2 / (2 * variance))) := by
    intro k hk
    have hm : k < n + 1 ∧ lower ≤ (k : ℝ) := by
      simpa [high] using hk
    have hkpos : 0 < (k : ℝ) := hlower.trans_le hm.2
    have hE : MeasurableSet (exceed k) := by
      exact measurableSet_le measurable_const (continuous_abs.measurable.comp hX)
    have htail := subGaussianAbsolute (mu.restrict (fiber k)) X
      (variance * (k : ℝ)) (mu.real (fiber k)) (a * (k : ℝ))
      (mul_pos hv hkpos) (mul_pos ha hkpos)
      (hmgf k hm.2 (Nat.le_of_lt_succ hm.1))
    rw [measureReal_restrict_apply hE] at htail
    have heq : (a * (k : ℝ)) ^ 2 / (2 * (variance * (k : ℝ))) =
        (k : ℝ) * a ^ 2 / (2 * variance) := by
      field_simp
    rw [heq] at htail
    have hexp : Real.exp (-((k : ℝ) * a ^ 2 / (2 * variance))) ≤
        Real.exp (-(lower * a ^ 2 / (2 * variance))) := by
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hm.2 (sq_nonneg a)) (by positivity)
    exact htail.trans (mul_le_mul_of_nonneg_left hexp
      (mul_nonneg (by norm_num) measureReal_nonneg))
  have hsum : (∑ k ∈ high, mu.real (fiber k)) ≤ 1 := by
    rw [sum_measureReal_preimage_singleton high (fun k _ => hfiber k)
      (fun _ _ => measure_ne_top mu _)]
    calc
      mu.real (count ⁻¹' (high : Set ℕ)) ≤ mu.real Set.univ :=
        measureReal_mono (Set.subset_univ _) (measure_ne_top mu _)
      _ = 1 := measureReal_univ_eq_one
  calc
    mu.real {x | lower ≤ (count x : ℝ) ∧ a ≤ |X x| / (count x : ℝ)}
        ≤ mu.real (⋃ k ∈ high, failure k) :=
      measureReal_mono hsub (measure_ne_top mu _)
    _ ≤ ∑ k ∈ high, mu.real (failure k) := measureReal_biUnion_finset_le high failure
    _ ≤ ∑ k ∈ high,
        2 * mu.real (fiber k) * Real.exp (-(lower * a ^ 2 / (2 * variance))) :=
      Finset.sum_le_sum hterm
    _ = 2 * (∑ k ∈ high, mu.real (fiber k)) *
        Real.exp (-(lower * a ^ 2 / (2 * variance))) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ 2 * Real.exp (-(lower * a ^ 2 / (2 * variance))) := by
      have hm := mul_le_mul_of_nonneg_right hsum
        (Real.exp_nonneg (-(lower * a ^ 2 / (2 * variance))))
      linarith

-- Clipping is harmless for a true mean in the reward range.
theorem clampError (x theta : ℝ) (h0 : 0 ≤ theta) (h1 : theta ≤ 1) :
    |max 0 (min 1 x) - theta| ≤ |x - theta| := by
  by_cases hx0 : x < 0
  · have hmin : min 1 x = x := min_eq_right (by linarith)
    rw [hmin, max_eq_left hx0.le, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · by_cases hx1 : x ≤ 1
    · rw [min_eq_right hx1, max_eq_right (le_of_not_gt hx0)]
    · have hx : 1 ≤ x := le_of_not_ge hx1
      rw [min_eq_left hx, max_eq_right zero_le_one, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith

-- The two per-observation confidence events are combined before unioning over arms.
theorem randomCountTail (mu : Measure Ω) [IsProbabilityMeasure mu]
    (count : Ω → ℕ) (X : Ω → ℝ) (n : ℕ) (p variance lower a : ℝ)
    (hc : Measurable count) (hX : Measurable X) (hcount : ∀ x, count x ≤ n)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hv : 0 < variance) (hlower : 0 < lower)
    (ha : 0 < a) (hLower : lower ≤ (n : ℝ) * p / 2)
    (hint : Integrable (fun x => Real.exp (-(1 / 2 : ℝ) * (count x : ℝ))) mu)
    (hBinomial : (∫ x, Real.exp (-(1 / 2 : ℝ) * (count x : ℝ)) ∂mu) =
      (1 - p + p * Real.exp (-(1 / 2 : ℝ))) ^ n)
    (hMGF : ∀ k : ℕ, lower ≤ (k : ℝ) → k ≤ n →
      ScaledMGF (mu.restrict (count ⁻¹' {k})) X
        (variance * (k : ℝ)) (mu.real (count ⁻¹' {k}))) :
    mu.real {x | (count x : ℝ) < lower ∨ a ≤ |X x| / (count x : ℝ)} ≤
      Real.exp (-((n : ℝ) * p / 8)) +
        2 * Real.exp (-(lower * a ^ 2 / (2 * variance))) := by
  have hset : {x | (count x : ℝ) < lower ∨ a ≤ |X x| / (count x : ℝ)}
      ⊆ {x | (count x : ℝ) ≤ (n : ℝ) * p / 2} ∪
        {x | lower ≤ (count x : ℝ) ∧ a ≤ |X x| / (count x : ℝ)} := by
    intro x hx
    change (count x : ℝ) < lower ∨ a ≤ |X x| / (count x : ℝ) at hx
    by_cases hl : (count x : ℝ) < lower
    · exact Or.inl (hl.le.trans hLower)
    · exact Or.inr ⟨le_of_not_gt hl, hx.resolve_left hl⟩
  calc
    mu.real {x | (count x : ℝ) < lower ∨ a ≤ |X x| / (count x : ℝ)}
        ≤ mu.real ({x | (count x : ℝ) ≤ (n : ℝ) * p / 2} ∪
          {x | lower ≤ (count x : ℝ) ∧ a ≤ |X x| / (count x : ℝ)}) :=
      measureReal_mono hset (measure_ne_top mu _)
    _ ≤ mu.real {x | (count x : ℝ) ≤ (n : ℝ) * p / 2} +
        mu.real {x | lower ≤ (count x : ℝ) ∧ a ≤ |X x| / (count x : ℝ)} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-((n : ℝ) * p / 8)) +
        2 * Real.exp (-(lower * a ^ 2 / (2 * variance))) :=
      add_le_add (binomialLower mu count n p hp0 hp1 hint hBinomial)
        (conditionedMeanTail mu count X n variance lower a hc hX hcount hv
          hlower ha hMGF)

theorem screeningExponents (z ell meanCount : ℝ) (hell : 0 < ell)
    (hz : 144 * ell ^ 2 < z) (hm : z / 3 ≤ meanCount) :
    z / 6 ≤ meanCount / 2 ∧
    Real.exp (-(meanCount / 8)) +
      2 * Real.exp (-((z / 6) * (12 * ell / Real.sqrt z) ^ 2 / (2 * 1))) ≤
      3 * Real.exp (-(6 * ell ^ 2)) := by
  have hzpos : 0 < z := by nlinarith [sq_nonneg ell]
  have hsqrt : 0 < Real.sqrt z := Real.sqrt_pos.mpr hzpos
  have heq : (z / 6) * (12 * ell / Real.sqrt z) ^ 2 / (2 * 1) = 12 * ell ^ 2 := by
    calc
      _ = (z / 6) * (144 * ell ^ 2 / (Real.sqrt z) ^ 2) / 2 := by ring
      _ = _ := by
        rw [Real.sq_sqrt hzpos.le]
        field_simp
        ring
  have h1 : Real.exp (-(meanCount / 8)) ≤ Real.exp (-(6 * ell ^ 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-(12 * ell ^ 2)) ≤ Real.exp (-(6 * ell ^ 2)) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ell])
  refine ⟨by linarith, ?_⟩
  rw [heq]
  linarith

theorem screeningTail (mu : Measure Ω) [IsProbabilityMeasure mu]
    (count : Ω → ℕ) (X : Ω → ℝ) (n : ℕ) (p z ell : ℝ)
    (hc : Measurable count) (hX : Measurable X) (hcount : ∀ x, count x ≤ n)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hell : 0 < ell)
    (hz : 144 * ell ^ 2 < z) (hm : z / 3 ≤ (n : ℝ) * p)
    (hint : Integrable (fun x => Real.exp (-(1 / 2 : ℝ) * (count x : ℝ))) mu)
    (hBinomial : (∫ x, Real.exp (-(1 / 2 : ℝ) * (count x : ℝ)) ∂mu) =
      (1 - p + p * Real.exp (-(1 / 2 : ℝ))) ^ n)
    (hMGF : ∀ k : ℕ, z / 6 ≤ (k : ℝ) → k ≤ n →
      ScaledMGF (mu.restrict (count ⁻¹' {k})) X
        (k : ℝ) (mu.real (count ⁻¹' {k}))) :
    mu.real {x | (count x : ℝ) < z / 6 ∨
      12 * ell / Real.sqrt z ≤ |X x| / (count x : ℝ)} ≤
      3 * Real.exp (-(6 * ell ^ 2)) := by
  have hzpos : 0 < z := by nlinarith [sq_nonneg ell]
  have hsqrt : 0 < Real.sqrt z := Real.sqrt_pos.mpr hzpos
  have he := screeningExponents z ell ((n : ℝ) * p) hell hz hm
  have hMGF' : ∀ k : ℕ, z / 6 ≤ (k : ℝ) → k ≤ n →
      ScaledMGF (mu.restrict (count ⁻¹' {k})) X
        (1 * (k : ℝ)) (mu.real (count ⁻¹' {k})) := by
    simpa only [one_mul] using hMGF
  have htail := randomCountTail mu count X n p 1 (z / 6) (12 * ell / Real.sqrt z)
    hc hX hcount hp0 hp1 (by norm_num) (by positivity) (by positivity)
    he.1 hint hBinomial hMGF'
  exact htail.trans he.2

-- Variance proxy two suffices for the stated validation confidence radius.
-- The sharper mixture proxy 5/4 gives exponent 32/5 at the same radius.
theorem validationExponents (ell t meanCount variance : ℝ)
    (hell : 0 < ell) (ht : 0 < t) (hsmall : t * ell < 1 / 16)
    (hm : 1 / (8 * t ^ 2) ≤ meanCount) (hv : 0 < variance) (hV : variance ≤ 2) :
    1 / (16 * t ^ 2) ≤ meanCount / 2 ∧
    Real.exp (-(meanCount / 8)) +
      2 * Real.exp (-((1 / (16 * t ^ 2)) * (16 * ell * t) ^ 2 / (2 * variance))) ≤
      3 * Real.exp (-(4 * ell ^ 2)) := by
  have hsquare : (t * ell) ^ 2 < (1 / 16 : ℝ) ^ 2 :=
    (sq_lt_sq₀ (mul_nonneg ht.le hell.le) (by norm_num)).2 hsmall
  have hcount : 32 * ell ^ 2 ≤ meanCount := by
    have hlt : 32 * ell ^ 2 < 1 / (8 * t ^ 2) := by
      apply (lt_div_iff₀ (by positivity)).2
      nlinarith
    exact hlt.le.trans hm
  have hLower : 1 / (16 * t ^ 2) ≤ meanCount / 2 := by
    have heq : (1 / (8 * t ^ 2)) / 2 = 1 / (16 * t ^ 2) := by
      field_simp
      norm_num
    rw [← heq]
    linarith
  have heq : (1 / (16 * t ^ 2)) * (16 * ell * t) ^ 2 / (2 * variance) =
      8 * ell ^ 2 / variance := by
    field_simp
    ring
  have hExponent : 4 * ell ^ 2 ≤ 8 * ell ^ 2 / variance := by
    apply (le_div_iff₀ hv).2
    nlinarith [mul_le_mul_of_nonneg_right hV (sq_nonneg ell)]
  have h1 : Real.exp (-(meanCount / 8)) ≤ Real.exp (-(4 * ell ^ 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-(8 * ell ^ 2 / variance)) ≤ Real.exp (-(4 * ell ^ 2)) :=
    Real.exp_le_exp.mpr (neg_le_neg hExponent)
  refine ⟨hLower, ?_⟩
  rw [heq]
  linarith

theorem validationSharpExponent (ell t : ℝ) (ht : 0 < t) :
    (1 / (16 * t ^ 2)) * (16 * ell * t) ^ 2 / (2 * (5 / 4 : ℝ)) =
      32 / 5 * ell ^ 2 := by
  field_simp
  ring

theorem validationTail (mu : Measure Ω) [IsProbabilityMeasure mu]
    (count : Ω → ℕ) (X : Ω → ℝ) (n : ℕ) (p ell t variance : ℝ)
    (hc : Measurable count) (hX : Measurable X) (hcount : ∀ x, count x ≤ n)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hell : 0 < ell) (ht : 0 < t)
    (hsmall : t * ell < 1 / 16) (hm : 1 / (8 * t ^ 2) ≤ (n : ℝ) * p)
    (hv : 0 < variance) (hV : variance ≤ 2)
    (hint : Integrable (fun x => Real.exp (-(1 / 2 : ℝ) * (count x : ℝ))) mu)
    (hBinomial : (∫ x, Real.exp (-(1 / 2 : ℝ) * (count x : ℝ)) ∂mu) =
      (1 - p + p * Real.exp (-(1 / 2 : ℝ))) ^ n)
    (hMGF : ∀ k : ℕ, 1 / (16 * t ^ 2) ≤ (k : ℝ) → k ≤ n →
      ScaledMGF (mu.restrict (count ⁻¹' {k})) X
        (variance * (k : ℝ)) (mu.real (count ⁻¹' {k}))) :
    mu.real {x | (count x : ℝ) < 1 / (16 * t ^ 2) ∨
      16 * ell * t ≤ |X x| / (count x : ℝ)} ≤
      3 * Real.exp (-(4 * ell ^ 2)) := by
  have e := validationExponents ell t ((n : ℝ) * p) variance hell ht hsmall hm hv hV
  exact (randomCountTail mu count X n p variance (1 / (16 * t ^ 2))
    (16 * ell * t) hc hX hcount hp0 hp1 hv (by positivity) (by positivity)
    e.1 hint hBinomial hMGF).trans e.2

theorem exponentialBudget (A Q ell : ℝ) (hA : 1 ≤ A) (hQ : 6 * A ≤ Q)
    (hlog : ell ^ 2 = Real.log Q) :
    3 * A * Real.exp (-(4 * ell ^ 2)) ≤ 1 / (2 * Q ^ 3) := by
  have hQpos : 0 < Q := by linarith
  have hexp : Real.exp (-(4 * ell ^ 2)) = 1 / Q ^ 4 := by
    rw [hlog, Real.exp_neg]
    have he := Real.exp_nat_mul (Real.log Q) 4
    norm_num at he
    rw [he, Real.exp_log hQpos, one_div]
  rw [hexp]
  calc
    3 * A * (1 / Q ^ 4) = (3 * A) / Q ^ 4 := by ring
    _ ≤ 1 / (2 * Q ^ 3) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_right hQ (show 0 ≤ Q ^ 3 by positivity)]

theorem confidenceUnion {J : Type} (mu : Measure Ω) [IsProbabilityMeasure mu]
    (indices : Finset J) (event : J → Set Ω) (A Q ell : ℝ)
    (hA : 1 ≤ A) (hQ : 6 * A ≤ Q) (hlog : ell ^ 2 = Real.log Q)
    (hsize : (indices.card : ℝ) ≤ A)
    (hbound : ∀ j ∈ indices, mu.real (event j) ≤ 3 * Real.exp (-(4 * ell ^ 2))) :
    mu.real (⋃ j ∈ indices, event j) ≤ 1 / (2 * Q ^ 3) := by
  calc
    mu.real (⋃ j ∈ indices, event j) ≤ ∑ j ∈ indices, mu.real (event j) :=
      measureReal_biUnion_finset_le indices event
    _ ≤ ∑ j ∈ indices, 3 * Real.exp (-(4 * ell ^ 2)) :=
      Finset.sum_le_sum hbound
    _ = (indices.card : ℝ) * (3 * Real.exp (-(4 * ell ^ 2))) := by
      simp [nsmul_eq_mul]
    _ ≤ A * (3 * Real.exp (-(4 * ell ^ 2))) :=
      mul_le_mul_of_nonneg_right hsize (by positivity)
    _ = 3 * A * Real.exp (-(4 * ell ^ 2)) := by ring
    _ ≤ 1 / (2 * Q ^ 3) := exponentialBudget A Q ell hA hQ hlog

theorem combineConfidence (mu : Measure Ω) [IsProbabilityMeasure mu]
    (first second : Set Ω) (Q : ℝ)
    (h1 : mu.real first ≤ 1 / (2 * Q ^ 3))
    (h2 : mu.real second ≤ 1 / (2 * Q ^ 3)) :
    mu.real (first ∪ second) ≤ 1 / Q ^ 3 := by
  calc
    mu.real (first ∪ second) ≤ mu.real first + mu.real second :=
      measureReal_union_le first second
    _ ≤ 1 / (2 * Q ^ 3) + 1 / (2 * Q ^ 3) := add_le_add h1 h2
    _ = 1 / Q ^ 3 := by ring

-- A product law implements sample splitting. A uniform conditional
-- bound on stage two lifts to the joint experiment by integration.
theorem productConditionalFailure {Y : Type} [MeasurableSpace Y]
    (mu : Measure Ω) [IsProbabilityMeasure mu] (nu : Measure Y) [IsProbabilityMeasure nu]
    (E : Set (Ω × Y)) (hE : MeasurableSet E) (bound : ℝ) (hbound : 0 ≤ bound)
    (h : ∀ x, nu.real (Prod.mk x ⁻¹' E) ≤ bound) :
    (mu.prod nu).real E ≤ bound := by
  have hsection : ∀ x, nu (Prod.mk x ⁻¹' E) ≤ ENNReal.ofReal bound := by
    intro x
    rw [← ofReal_measureReal (measure_ne_top nu _)]
    exact ENNReal.ofReal_le_ofReal (h x)
  have hprob : mu.prod nu E ≤ ENNReal.ofReal bound := by
    calc
      mu.prod nu E = ∫⁻ x, nu (Prod.mk x ⁻¹' E) ∂mu := Measure.prod_apply hE
      _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal bound ∂mu := lintegral_mono hsection
      _ = ENNReal.ofReal bound := by simp
  have ht := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hprob
  rwa [ENNReal.toReal_ofReal hbound] at ht

theorem productMGF {Y : Type} [MeasurableSpace Y]
    (mu : Measure Ω) [IsProbabilityMeasure mu] (nu : Measure Y) [IsProbabilityMeasure nu]
    (X : Ω → ℝ) (Z : Y → ℝ) (v w : ℝ)
    (hX : ScaledMGF mu X v 1) (hZ : ScaledMGF nu Z w 1) :
    ScaledMGF (mu.prod nu) (fun pair => X pair.1 + Z pair.2) (v + w) 1 := by
  intro lambda
  have heq : (fun pair : Ω × Y => Real.exp (lambda * (X pair.1 + Z pair.2))) =
      (fun pair : Ω × Y => Real.exp (lambda * X pair.1) * Real.exp (lambda * Z pair.2)) := by
    funext pair
    rw [mul_add, Real.exp_add]
  rw [heq]
  refine ⟨(hX lambda).1.mul_prod (hZ lambda).1, ?_⟩
  rw [integral_prod_mul (fun x => Real.exp (lambda * X x))
    (fun z => Real.exp (lambda * Z z))]
  have h2 : 0 ≤ (∫ z, Real.exp (lambda * Z z) ∂nu) :=
    integral_nonneg (fun _ => Real.exp_nonneg _)
  calc
    (∫ x, Real.exp (lambda * X x) ∂mu) * (∫ z, Real.exp (lambda * Z z) ∂nu)
        ≤ (1 * Real.exp (v * lambda ^ 2 / 2)) * (1 * Real.exp (w * lambda ^ 2 / 2)) :=
      mul_le_mul (hX lambda).2 (hZ lambda).2 h2 (by positivity)
    _ = 1 * Real.exp ((v + w) * lambda ^ 2 / 2) := by
      rw [one_mul, one_mul, one_mul, ← Real.exp_add]
      congr 1
      ring

theorem bernoulliMGF (mu : Measure Ω) [IsProbabilityMeasure mu]
    (E : Set Ω) [DecidablePred (· ∈ E)] (hE : MeasurableSet E) (lambda : ℝ) :
    let X : Ω → ℝ := fun x => if x ∈ E then 1 else 0
    Integrable (fun x => Real.exp (lambda * X x)) mu ∧
      (∫ x, Real.exp (lambda * X x) ∂mu) =
        1 - mu.real E + mu.real E * Real.exp lambda := by
  let X : Ω → ℝ := fun x => if x ∈ E then 1 else 0
  let f : Ω → ℝ := fun _ => Real.exp lambda
  let g : Ω → ℝ := fun _ => 1
  have heq : (fun x => Real.exp (lambda * X x)) = E.piecewise f g := by
    funext x
    by_cases h : x ∈ E
    · simp [X, Set.piecewise, h, f]
    · simp [X, Set.piecewise, h, g]
  have hf : Integrable f mu := integrable_const _
  have hg : Integrable g mu := integrable_const _
  change Integrable (fun x => Real.exp (lambda * X x)) mu ∧
    (∫ x, Real.exp (lambda * X x) ∂mu) = _
  rw [heq]
  refine ⟨Integrable.piecewise hE hf.integrableOn hg.integrableOn, ?_⟩
  rw [integral_piecewise hE hf.integrableOn hg.integrableOn]
  simp only [f, g, integral_const, smul_eq_mul, measureReal_restrict_apply_univ, mul_one]
  rw [measureReal_compl hE, measureReal_univ_eq_one]
  ring

-- A finite iid product is represented by nested products. The recursion
-- supplies a concrete n-sample model without an independence oracle.
def SampleSpace (O : Type) : ℕ → Type
  | 0 => PUnit
  | n + 1 => O × SampleSpace O n

instance sampleMeasurableSpace (O : Type) [MeasurableSpace O] (n : ℕ) :
    MeasurableSpace (SampleSpace O n) := by
  induction n with
  | zero => exact inferInstanceAs (MeasurableSpace PUnit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (MeasurableSpace (O × SampleSpace O n))

def iidLaw (mu : Measure Ω) : (n : ℕ) → Measure (SampleSpace Ω n)
  | 0 => Measure.dirac PUnit.unit
  | n + 1 => mu.prod (iidLaw mu n)

theorem iidProbability (mu : Measure Ω) [IsProbabilityMeasure mu] (n : ℕ) :
    IsProbabilityMeasure (iidLaw mu n) := by
  induction n with
  | zero =>
    change IsProbabilityMeasure (Measure.dirac (PUnit.unit : PUnit))
    infer_instance
  | succ n ih =>
    letI := ih
    change IsProbabilityMeasure (mu.prod (iidLaw mu n))
    infer_instance

def iidSum (X : Ω → ℝ) : (n : ℕ) → SampleSpace Ω n → ℝ
  | 0, _ => 0
  | n + 1, pair => X pair.1 + iidSum X n pair.2

theorem iidExpIntegral (mu : Measure Ω) [IsProbabilityMeasure mu] (X : Ω → ℝ)
    (lambda : ℝ) (n : ℕ) :
    (∫ x, Real.exp (lambda * iidSum X n x) ∂iidLaw mu n) =
      (∫ x, Real.exp (lambda * X x) ∂mu) ^ n := by
  induction n with
  | zero =>
    letI := iidProbability mu 0
    simp [iidSum, integral_const]
  | succ n ih =>
    letI := iidProbability mu n
    change (∫ x : Ω × SampleSpace Ω n,
      Real.exp (lambda * (X x.1 + iidSum X n x.2)) ∂mu.prod (iidLaw mu n)) = _
    simp only [mul_add, Real.exp_add]
    rw [integral_prod_mul (fun x => Real.exp (lambda * X x))
      (fun x => Real.exp (lambda * iidSum X n x)), ih, pow_succ]
    ring

theorem iidExpIntegrable (mu : Measure Ω) [IsProbabilityMeasure mu] (X : Ω → ℝ)
    (lambda : ℝ) (n : ℕ)
    (h : Integrable (fun x => Real.exp (lambda * X x)) mu) :
    Integrable (fun x => Real.exp (lambda * iidSum X n x)) (iidLaw mu n) := by
  induction n with
  | zero =>
    letI := iidProbability mu 0
    simp [iidSum]
  | succ n ih =>
    letI := iidProbability mu n
    change Integrable (fun x : Ω × SampleSpace Ω n =>
      Real.exp (lambda * (X x.1 + iidSum X n x.2))) (mu.prod (iidLaw mu n))
    simp only [mul_add, Real.exp_add]
    exact h.mul_prod ih

theorem iidSumSubGaussian (mu : Measure Ω) [IsProbabilityMeasure mu]
    (X : Ω → ℝ) (variance : ℝ) (n : ℕ) (h : ScaledMGF mu X variance 1) :
    ScaledMGF (iidLaw mu n) (iidSum X n) ((n : ℝ) * variance) 1 := by
  intro lambda
  refine ⟨iidExpIntegrable mu X lambda n (h lambda).1, ?_⟩
  rw [iidExpIntegral, one_mul]
  have h0 : 0 ≤ (∫ x, Real.exp (lambda * X x) ∂mu) :=
    integral_nonneg (fun _ => Real.exp_nonneg _)
  calc
    (∫ x, Real.exp (lambda * X x) ∂mu) ^ n
        ≤ (Real.exp (variance * lambda ^ 2 / 2)) ^ n :=
      pow_le_pow_left₀ h0 (by simpa using (h lambda).2) n
    _ = Real.exp ((n : ℝ) * variance * lambda ^ 2 / 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

def iidCount (E : Set Ω) [DecidablePred (· ∈ E)] :
    (n : ℕ) → SampleSpace Ω n → ℕ
  | 0, _ => 0
  | n + 1, pair => (if pair.1 ∈ E then 1 else 0) + iidCount E n pair.2

omit [MeasurableSpace Ω] in
theorem iidCount_cast (E : Set Ω) [DecidablePred (· ∈ E)] (n : ℕ)
    (x : SampleSpace Ω n) :
    (iidCount E n x : ℝ) = iidSum (fun y => if y ∈ E then 1 else 0) n x := by
  induction n with
  | zero => simp [iidCount, iidSum]
  | succ n ih =>
    change (((if x.1 ∈ E then 1 else 0) + iidCount E n x.2 : ℕ) : ℝ) =
      (if x.1 ∈ E then 1 else 0) + iidSum (fun y => if y ∈ E then 1 else 0) n x.2
    rw [Nat.cast_add, ih]
    by_cases h : x.1 ∈ E <;> simp [h]

omit [MeasurableSpace Ω] in
theorem iidCount_le (E : Set Ω) [DecidablePred (· ∈ E)] (n : ℕ)
    (x : SampleSpace Ω n) : iidCount E n x ≤ n := by
  induction n with
  | zero => simp [iidCount]
  | succ n ih =>
    change (if x.1 ∈ E then 1 else 0) + iidCount E n x.2 ≤ n + 1
    have h : (if x.1 ∈ E then 1 else 0) ≤ 1 := by
      by_cases hx : x.1 ∈ E <;> simp [hx]
    exact (Nat.add_le_add h (ih x.2)).trans_eq (Nat.add_comm 1 n)

theorem iidBinomialMGF (mu : Measure Ω) [IsProbabilityMeasure mu]
    (E : Set Ω) [DecidablePred (· ∈ E)] (hE : MeasurableSet E) (n : ℕ) :
    Integrable (fun x => Real.exp (-(1 / 2 : ℝ) * (iidCount E n x : ℝ))) (iidLaw mu n) ∧
    (∫ x, Real.exp (-(1 / 2 : ℝ) * (iidCount E n x : ℝ)) ∂iidLaw mu n) =
      (1 - mu.real E + mu.real E * Real.exp (-(1 / 2 : ℝ))) ^ n := by
  let X : Ω → ℝ := fun y => if y ∈ E then 1 else 0
  let lambda : ℝ := -(1 / 2)
  have hb := bernoulliMGF mu E hE lambda
  change Integrable (fun x => Real.exp (lambda * X x)) mu ∧
    (∫ x, Real.exp (lambda * X x) ∂mu) = _ at hb
  have heq : (fun x => Real.exp (lambda * (iidCount E n x : ℝ))) =
      (fun x => Real.exp (lambda * iidSum X n x)) := by
    funext x
    rw [iidCount_cast]
  change Integrable (fun x => Real.exp (lambda * (iidCount E n x : ℝ))) (iidLaw mu n) ∧
    (∫ x, Real.exp (lambda * (iidCount E n x : ℝ)) ∂iidLaw mu n) = _
  rw [heq]
  refine ⟨iidExpIntegrable mu X lambda n hb.1, ?_⟩
  rw [iidExpIntegral, hb.2]

theorem iidBinomialLower (mu : Measure Ω) [IsProbabilityMeasure mu]
    (E : Set Ω) [DecidablePred (· ∈ E)] (hE : MeasurableSet E) (n : ℕ) :
    (iidLaw mu n).real {x | (iidCount E n x : ℝ) ≤ (n : ℝ) * mu.real E / 2} ≤
      Real.exp (-((n : ℝ) * mu.real E / 8)) := by
  letI := iidProbability mu n
  have hp : mu.real E ≤ 1 := by
    calc
      mu.real E ≤ mu.real Set.univ := measureReal_mono (Set.subset_univ _) (measure_ne_top mu _)
      _ = 1 := measureReal_univ_eq_one
  have hm := iidBinomialMGF mu E hE n
  exact binomialLower (iidLaw mu n) (iidCount E n) n (mu.real E)
    measureReal_nonneg hp hm.1 hm.2

theorem splitConfidence {Y : Type} [MeasurableSpace Y]
    (mu : Measure Ω) [IsProbabilityMeasure mu] (nu : Measure Y) [IsProbabilityMeasure nu]
    (first : Set Ω) (second : Set (Ω × Y)) (hsecond : MeasurableSet second)
    (Q : ℝ) (hQ : 0 < Q)
    (hfirst : mu.real first ≤ 1 / (2 * Q ^ 3))
    (hconditional : ∀ x, nu.real (Prod.mk x ⁻¹' second) ≤ 1 / (2 * Q ^ 3)) :
    (mu.prod nu).real ((first ×ˢ Set.univ) ∪ second) ≤ 1 / Q ^ 3 := by
  have hf : (mu.prod nu).real (first ×ˢ (Set.univ : Set Y)) = mu.real first := by simp [measureReal_def]
  have hs := productConditionalFailure mu nu second hsecond (1 / (2 * Q ^ 3))
    (by positivity) hconditional
  exact combineConfidence (mu.prod nu) (first ×ˢ Set.univ) second Q
    (hf.trans_le hfirst) hs

-- The same confidence accounting applies to continuous reward noise.
theorem integralRisk (mu : Measure Ω) [IsProbabilityMeasure mu]
    (loss : Ω → ℝ) (failure : Set Ω) (hf : MeasurableSet failure)
    (s ell delta : ℝ) (hs : 0 ≤ s) (hell : 1 ≤ ell) (hdelta : delta ≤ s)
    (hfail : mu.real failure ≤ delta) (hint : Integrable loss mu)
    (hmax : ∀ x, loss x ≤ 1)
    (hgood : ∀ x ∉ failure, loss x ≤ 160 * ell * s) :
    (∫ x, loss x ∂mu) ≤ 161 * ell * s := by
  classical
  have hscale : 0 ≤ 160 * ell * s := by
    have : 0 ≤ ell := by linarith
    positivity
  have hsl : s ≤ ell * s := by nlinarith [mul_nonneg (sub_nonneg.mpr hell) hs]
  let f : Ω → ℝ := fun _ => 160 * ell * s
  let g : Ω → ℝ := failure.indicator (fun _ => (1 : ℝ))
  have hfi : Integrable f mu := integrable_const _
  have hgi : Integrable g mu := (integrable_const (1 : ℝ)).integrableOn.integrable_indicator hf
  have hpoint : ∀ x, loss x ≤ f x + g x := by
    intro x
    by_cases hmem : x ∈ failure
    · simp [f, g, hmem]
      linarith [hmax x]
    · simpa [f, g, hmem] using hgood x hmem
  have h1 := integral_mono hint (hfi.add hgi) hpoint
  have hfInt : (∫ x, f x ∂mu) = 160 * ell * s := by simp [f]
  have hgInt : (∫ x, g x ∂mu) = mu.real failure := by
    rw [show g = failure.indicator (fun _ => (1 : ℝ)) by rfl, integral_indicator hf]
    simp
  change (∫ x, loss x ∂mu) ≤ ∫ x, f x + g x ∂mu at h1
  rw [integral_add hfi hgi, hfInt, hgInt] at h1
  linarith

end
end Confidence
end FrontierRL.Offline

namespace FrontierRL.Offline.Event

open MeasureTheory
open scoped BigOperators
open Telescope Likelihood

noncomputable section

def noiseLaw (noise : Measure ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => noise)

instance noiseProbability (noise : Measure ℝ) [IsProbabilityMeasure noise] (n : ℕ) :
    IsProbabilityMeasure (noiseLaw noise n) := by
  unfold noiseLaw
  infer_instance

def armSum {A n : ℕ} (arm : Fin A) (log : Fin n → Fin A) (values : Fin n → ℝ) : ℝ :=
  ∑ t, if log t = arm then values t else 0

def centeredData {A n : ℕ} (shift : Fin A → ℝ) (log : Fin n → Fin A)
    (noise : Fin n → ℝ) : Fin n → ℝ := fun t => shift (log t) + noise t

theorem centeredSum {A n : ℕ} (shift : Fin A → ℝ) (log : Fin n → Fin A)
    (arm : Fin A) (x : Fin n → ℝ) :
    armSum arm log (centeredData shift log x) = (loggedCount arm log : ℝ) * shift arm + armSum arm log x := by
  unfold armSum centeredData loggedCount
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : log t = arm <;> simp [h]

theorem armSumZero {A n : ℕ} (arm : Fin A) (log : Fin n → Fin A)
    (h : loggedCount arm log = 0) (x : Fin n → ℝ) : armSum arm log x = 0 := by
  have hm (t : Fin n) : log t ≠ arm := by
    intro heq
    have hle : (if log t = arm then 1 else 0 : ℕ) ≤ loggedCount arm log := by
      unfold loggedCount
      exact Finset.single_le_sum (f := fun j => (if log j = arm then 1 else 0 : ℕ))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    simp [heq, h] at hle
  simp [armSum, hm]

theorem armSumMeasurable {A n : ℕ} (arm : Fin A) (log : Fin n → Fin A) :
    Measurable (armSum arm log) := by
  unfold armSum
  apply Finset.measurable_sum
  intro t _
  by_cases h : log t = arm
  · simpa only [if_pos h] using (measurable_pi_apply t : Measurable (fun x : Fin n → ℝ => x t))
  · simp [h]

theorem centeredDataMeasurable {A n : ℕ} (shift : Fin A → ℝ) (log : Fin n → Fin A) :
    Measurable (centeredData shift log) := by
  apply measurable_pi_iff.mpr
  intro t
  exact measurable_const.add (measurable_pi_apply t)

def actualArmMGF : Prop :=
  ∀ {A n : ℕ} (noise : Measure ℝ) [IsProbabilityMeasure noise]
    (log : Fin n → Fin A) (arm : Fin A),
    gaussianMGF noise 1 id →
    gaussianMGF (noiseLaw noise n) (loggedCount arm log : ℝ) (armSum arm log)

theorem checkedActualArmMGF : actualArmMGF := by
  intro A n noise _ log arm hg lambda
  let f (t : Fin n) (x : ℝ) : ℝ := Real.exp (lambda * (if log t = arm then x else 0))
  have heq (x : Fin n → ℝ) : Real.exp (lambda * armSum arm log x) = ∏ t, f t (x t) := by
    unfold armSum
    rw [Finset.mul_sum, Real.exp_sum]
  have hi (t : Fin n) : Integrable (f t) noise := by
    by_cases h : log t = arm
    · simpa [f, h, id] using (hg lambda).1
    · simp [f, h]
  have ht (t : Fin n) : (∫ x, f t x ∂noise) =
      Real.exp ((if log t = arm then 1 else 0 : ℝ) * lambda ^ 2 / 2) := by
    by_cases h : log t = arm
    · simpa [f, h, id] using (hg lambda).2
    · simp [f, h, measureReal_def]
  constructor
  · simp_rw [heq]
    exact finite_integrable (fun _ : Fin n => noise) f hi
  · simp_rw [heq]
    unfold noiseLaw
    rw [finite_integral (fun _ : Fin n => noise) f]
    simp_rw [ht]
    rw [← Real.exp_sum]
    congr 1
    unfold loggedCount
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_div, Finset.sum_mul]

def rewardGood {A n : ℕ} (active : Finset (Fin A)) (a : Fin A → ℝ) (L : ℝ)
    (log : Fin n → Fin A) (data : Fin n → ℝ) : Prop :=
  ∀ i ∈ active, |armSum i log data| ≤ (loggedCount i log : ℝ) * a i +
    Real.sqrt (8 * (loggedCount i log : ℝ) * L)

def logGood {A n : ℕ} (active : Finset (Fin A)) (p a : Fin A → ℝ) (L : ℝ)
    (log : Fin n → Fin A) (data : Fin n → ℝ) : Prop :=
  countGood p L log ∧ rewardGood active a L log data

def badEvent {A n : ℕ} (active : Finset (Fin A)) (p a shift : Fin A → ℝ) (L : ℝ)
    (log : Fin n → Fin A) : Set (Fin n → ℝ) :=
  {x | ¬logGood active p a L log (centeredData shift log x)}

theorem rewardGoodMeasurable {A n : ℕ} (active : Finset (Fin A)) (a : Fin A → ℝ)
    (L : ℝ) (log : Fin n → Fin A) : MeasurableSet {data | rewardGood active a L log data} := by
  have hset : {data | rewardGood active a L log data} =
      ⋂ i ∈ active, {data | |armSum i log data| ≤ (loggedCount i log : ℝ) * a i +
        Real.sqrt (8 * (loggedCount i log : ℝ) * L)} := by
    ext data
    simp [rewardGood]
  rw [hset]
  apply Finset.measurableSet_biInter active
  intro i _
  exact measurableSet_le (continuous_abs.measurable.comp (armSumMeasurable i log)) measurable_const

theorem logGoodMeasurable {A n : ℕ} (active : Finset (Fin A)) (p a : Fin A → ℝ)
    (L : ℝ) (log : Fin n → Fin A) : MeasurableSet {data | logGood active p a L log data} := by
  classical
  by_cases h : countGood p L log
  · simpa [logGood, h] using rewardGoodMeasurable active a L log
  · simp [logGood, h]

theorem checkedBadEventMeasurable {A n : ℕ} (active : Finset (Fin A)) (p a shift : Fin A → ℝ)
    (L : ℝ) (log : Fin n → Fin A) : MeasurableSet (badEvent active p a shift L log) := by
  exact (logGoodMeasurable active p a L log).compl.preimage (centeredDataMeasurable shift log)

theorem oneRewardFailure {A n : ℕ} (noise : Measure ℝ) [IsProbabilityMeasure noise]
    (hg : gaussianMGF noise 1 id) (a shift : Fin A → ℝ) (L : ℝ) (hL : 0 < L)
    (log : Fin n → Fin A) (arm : Fin A) (hshift : |shift arm| ≤ a arm) :
    (noiseLaw noise n).real {x | (loggedCount arm log : ℝ) * a arm +
      Real.sqrt (8 * (loggedCount arm log : ℝ) * L) < |armSum arm log (centeredData shift log x)|} ≤
      2 * Real.exp (-4 * L) := by
  let N := loggedCount arm log
  by_cases hz : N = 0
  · have hzero : loggedCount arm log = 0 := hz
    have hempty : {x : Fin n → ℝ | (loggedCount arm log : ℝ) * a arm +
        Real.sqrt (8 * (loggedCount arm log : ℝ) * L) < |armSum arm log (centeredData shift log x)|} = ∅ := by
      ext x
      simp [armSumZero arm log hzero, hzero]
    rw [hempty, measureReal_empty]
    positivity
  · have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    let threshold := Real.sqrt (8 * (N : ℝ) * L)
    have ht : 0 < threshold := by dsimp [threshold]; positivity
    have hs : {x : Fin n → ℝ | (loggedCount arm log : ℝ) * a arm +
        Real.sqrt (8 * (loggedCount arm log : ℝ) * L) < |armSum arm log (centeredData shift log x)|} ⊆
        {x | threshold ≤ |armSum arm log x|} := by
      intro x hx
      change (N : ℝ) * a arm + threshold < |armSum arm log (centeredData shift log x)| at hx
      rw [centeredSum] at hx
      have hh := (abs_add_le ((N : ℝ) * shift arm) (armSum arm log x))
      have hmul : |(N : ℝ) * shift arm| = (N : ℝ) * |shift arm| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
      rw [hmul] at hh
      have hs' := mul_le_mul_of_nonneg_left hshift (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))
      change threshold ≤ |armSum arm log x|
      linarith
    have hmgf : Confidence.ScaledMGF (noiseLaw noise n) (armSum arm log) (N : ℝ) 1 := by
      intro t
      have h := checkedActualArmMGF noise log arm hg t
      exact ⟨h.1, by simpa only [one_mul] using h.2.le⟩
    have htail := Confidence.subGaussianAbsolute (noiseLaw noise n) (armSum arm log)
      (N : ℝ) 1 threshold hN ht hmgf
    have hexp : -(threshold ^ 2 / (2 * (N : ℝ))) = -4 * L := by
      dsimp [threshold]
      rw [Real.sq_sqrt (by positivity : 0 ≤ 8 * (N : ℝ) * L)]
      field_simp
      ring
    calc
      _ ≤ (noiseLaw noise n).real {x | threshold ≤ |armSum arm log x|} :=
        measureReal_mono hs (measure_ne_top _ _)
      _ ≤ _ := by simpa [hexp] using htail

theorem allRewardFailure {A n : ℕ} (noise : Measure ℝ) [IsProbabilityMeasure noise]
    (hg : gaussianMGF noise 1 id) (active : Finset (Fin A)) (a shift : Fin A → ℝ)
    (L : ℝ) (hL : 0 < L) (log : Fin n → Fin A)
    (hshift : ∀ i ∈ active, |shift i| ≤ a i) :
    (noiseLaw noise n).real {x | ¬rewardGood active a L log (centeredData shift log x)} ≤
      2 * (A : ℝ) * Real.exp (-4 * L) := by
  let event (i : Fin A) : Set (Fin n → ℝ) := {x | (loggedCount i log : ℝ) * a i +
    Real.sqrt (8 * (loggedCount i log : ℝ) * L) < |armSum i log (centeredData shift log x)|}
  have heq : {x | ¬rewardGood active a L log (centeredData shift log x)} =
      ⋃ i ∈ active, event i := by
    ext x
    simp only [Set.mem_setOf_eq, rewardGood, Set.mem_iUnion, exists_prop, event, not_forall, not_le]
  have hcardNat : active.card ≤ A := by simpa using Finset.card_le_univ active
  have hcard : (active.card : ℝ) ≤ A := by exact_mod_cast hcardNat
  rw [heq]
  calc
    _ ≤ ∑ i ∈ active, (noiseLaw noise n).real (event i) :=
      measureReal_biUnion_finset_le active event
    _ ≤ ∑ _i ∈ active, 2 * Real.exp (-4 * L) :=
      Finset.sum_le_sum (fun i hi => oneRewardFailure noise hg a shift L hL log i (hshift i hi))
    _ = (active.card : ℝ) * (2 * Real.exp (-4 * L)) := by simp [nsmul_eq_mul]
    _ ≤ (A : ℝ) * (2 * Real.exp (-4 * L)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

-- This is the actual joint failure probability in the two-stage iid law:
-- first draw the finite log from its product categorical mass, and then draw
-- the independent Gaussian observation noises (which may be realized first).
def jointFailure {A n : ℕ} (noise : Measure ℝ) (active : Finset (Fin A))
    (p a shift : Fin A → ℝ) (L : ℝ) : ℝ :=
  ∑ log : Fin n → Fin A, logMass p log *
    (noiseLaw noise n).real (badEvent active p a shift L log)

def simultaneousLowerEvent : Prop :=
  ∀ {A n : ℕ} (noise : Measure ℝ) [IsProbabilityMeasure noise]
    (active : Finset (Fin A)) (p a shift : Fin A → ℝ) (L : ℝ),
    gaussianMGF noise 1 id → (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → 0 < L →
    (∀ i ∈ active, |shift i| ≤ a i) →
    jointFailure (n := n) noise active p a shift L ≤ 3 * (A : ℝ) * Real.exp (-4 * L)

theorem checkedSimultaneousLowerEvent : simultaneousLowerEvent := by
  intro A n noise _ active p a shift L hg hp0 hp1 hL hshift
  classical
  let cost := 2 * (A : ℝ) * Real.exp (-4 * L)
  have hcost : 0 ≤ cost := by dsimp [cost]; positivity
  have hpoint (log : Fin n → Fin A) : logMass p log *
      (noiseLaw noise n).real (badEvent active p a shift L log) ≤
      (if ¬countGood p L log then logMass p log else 0) + logMass p log * cost := by
    have hp := logMass_nonneg p hp0 log
    by_cases h : countGood p L log
    · have heq : badEvent active p a shift L log =
          {x | ¬rewardGood active a L log (centeredData shift log x)} := by
        ext x
        simp [badEvent, logGood, h]
      rw [heq, if_neg (not_not.mpr h), zero_add]
      exact mul_le_mul_of_nonneg_left (allRewardFailure noise hg active a shift L hL log hshift) hp
    · have heq : badEvent active p a shift L log = Set.univ := by
        ext x
        simp [badEvent, logGood, h]
      rw [heq, measureReal_univ_eq_one, mul_one, if_pos h]
      exact le_add_of_nonneg_right (mul_nonneg hp hcost)
  unfold jointFailure
  calc
    _ ≤ ∑ log : Fin n → Fin A,
        ((if ¬countGood p L log then logMass p log else 0) + logMass p log * cost) :=
      Finset.sum_le_sum fun log _ => hpoint log
    _ = (∑ log ∈ Finset.univ.filter (fun log : Fin n → Fin A => ¬countGood p L log), logMass p log) + cost := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul, logMass_total p hp1, one_mul]
    _ ≤ (A : ℝ) * Real.exp (-4 * L) + cost :=
      add_le_add_right (all_count_failure p hp0 hp1 L) cost
    _ = _ := by dsimp [cost]; ring

def mixedPriorEvent : Prop :=
  ∀ {A n : ℕ} {Θ : Type} [Fintype Θ] (noise : Measure ℝ) [IsProbabilityMeasure noise]
    (active : Finset (Fin A)) (p a : Fin A → ℝ) (shift : Θ → Fin A → ℝ)
    (mass : Θ → ℝ) (L : ℝ),
    gaussianMGF noise 1 id → (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → 0 < L →
    (∀ θ, 0 ≤ mass θ) → (∑ θ, mass θ) = 1 →
    (∀ θ, 0 < mass θ → ∀ i ∈ active, |shift θ i| ≤ a i) →
    (∑ θ, mass θ * jointFailure (n := n) noise active p a (shift θ) L) ≤
      3 * (A : ℝ) * Real.exp (-4 * L)

theorem checkedMixedPriorEvent : mixedPriorEvent := by
  intro A n Θ _ noise _ active p a shift mass L hg hp0 hp1 hL hm0 hm1 hshift
  calc
    _ ≤ ∑ θ, mass θ * (3 * (A : ℝ) * Real.exp (-4 * L)) := by
      apply Finset.sum_le_sum
      intro θ _
      by_cases h : mass θ = 0
      · rw [h, zero_mul, zero_mul]
      · have hm : 0 < mass θ := lt_of_le_of_ne (hm0 θ) (Ne.symm h)
        exact mul_le_mul_of_nonneg_left
          (checkedSimultaneousLowerEvent noise active p a (shift θ) L hg hp0 hp1 hL (hshift θ hm)) (hm0 θ)
    _ = _ := by rw [← Finset.sum_mul, hm1, one_mul]

theorem checkedLogBudget (A n : ℕ) (hA : 1 ≤ A) :
    3 * (A : ℝ) * Real.exp (-4 * Real.log (100 * (A : ℝ) * (n + 1))) ≤ (1 / 100 : ℝ) := by
  let Q : ℝ := 100 * (A : ℝ) * ((n : ℝ) + 1)
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hQ : 100 * (A : ℝ) ≤ Q := by
    dsimp [Q]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  have hQ1 : 100 ≤ Q := by linarith
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by linarith)
  have hs := Real.sq_sqrt hL
  have hb := Confidence.exponentialBudget (A : ℝ) Q (Real.sqrt (Real.log Q)) hA1 (by linarith) hs
  rw [hs] at hb
  have hlast : 1 / (2 * Q ^ 3) ≤ (1 / 100 : ℝ) := by
    have hpow : (100 : ℝ) ^ 3 ≤ Q ^ 3 := pow_le_pow_left₀ (by norm_num) hQ1 3
    rw [div_le_iff₀ (by positivity : 0 < 2 * Q ^ 3)]
    linarith
  simpa [Q, neg_mul] using hb.trans hlast

theorem checkedLogLarge (A n : ℕ) (hA : 2 ≤ A) (hn : 1 ≤ n) :
    5 ≤ Real.log (100 * (A : ℝ) * (n + 1)) := by
  have hA' : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb : 400 ≤ 100 * (A : ℝ) * (n + 1) := by
    have hp := mul_nonneg (sub_nonneg.mpr hA') (sub_nonneg.mpr hn')
    nlinarith
  have hExpOne : Real.exp 1 ≤ 3 := by
    have h := Real.abs_exp_sub_one_le (x := 1) (by norm_num)
    have h' : Real.exp 1 - 1 ≤ 2 := (le_abs_self _).trans (by simpa using h)
    linarith
  have hExpFive : Real.exp 5 ≤ 243 := by
    have h := pow_le_pow_left₀ (Real.exp_nonneg 1) hExpOne 5
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact h
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (hExpFive.trans (by linarith))

end
end FrontierRL.Offline.Event

namespace FrontierRL.Offline.Event

open MeasureTheory
open Telescope
open scoped BigOperators ENNReal

noncomputable section

variable {A n : ℕ} [MeasurableSpace (Fin n → Fin A)]
variable [MeasurableSingletonClass (Fin n → Fin A)]

-- The mass of a log is precisely the product of categorical probabilities,
-- so this finite atomic measure is the iid logger on all action sequences.
def actionSequenceLaw (p : Fin A → ℝ) : Measure (Fin n → Fin A) :=
  ∑ log : Fin n → Fin A, ENNReal.ofReal (logMass p log) • Measure.dirac log

omit [MeasurableSingletonClass (Fin n → Fin A)] in
theorem actionSequenceProbability (p : Fin A → ℝ) (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1) :
    IsProbabilityMeasure (actionSequenceLaw (n := n) p) := by
  constructor
  rw [actionSequenceLaw, Measure.finset_sum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun log _ => logMass_nonneg p hp log), logMass_total p hm]
  norm_num

theorem actionSequenceSingleton (p : Fin A → ℝ) (log : Fin n → Fin A) :
    actionSequenceLaw p {log} = ENNReal.ofReal (logMass p log) := by
  classical
  rw [actionSequenceLaw, Measure.finset_sum_apply, Finset.sum_eq_single log]
  · simp [Measure.smul_apply]
  · intro other _ ho
    simp [Measure.smul_apply, Set.indicator, ho]
  · intro h
    exact (h (Finset.mem_univ log)).elim

def observableBad (active : Finset (Fin A)) (p a : Fin A → ℝ) (L : ℝ) :
    Set ((Fin n → Fin A) × (Fin n → ℝ)) :=
  {pair | ¬logGood active p a L pair.1 pair.2}

theorem observableBadMeasurable (active : Finset (Fin A)) (p a : Fin A → ℝ) (L : ℝ) :
    MeasurableSet (observableBad (n := n) active p a L) := by
  have heq : observableBad (n := n) active p a L =
      ⋃ log : Fin n → Fin A, ({log} : Set (Fin n → Fin A)) ×ˢ
        {data : Fin n → ℝ | ¬logGood active p a L log data} := by
    ext pair
    simp only [observableBad, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · exact fun h => ⟨pair.1, rfl, h⟩
    · rintro ⟨log, h, hgood⟩
      simpa [h] using hgood
  rw [heq]
  apply MeasurableSet.iUnion
  intro log
  exact (measurableSet_singleton log).prod (logGoodMeasurable active p a L log).compl

def observedLog (shift : Fin A → ℝ) (pair : (Fin n → Fin A) × (Fin n → ℝ)) :
    (Fin n → Fin A) × (Fin n → ℝ) := (pair.1, centeredData shift pair.1 pair.2)

theorem observedLogMeasurable (shift : Fin A → ℝ) : Measurable (observedLog (n := n) shift) := by
  apply Measurable.prodMk measurable_fst
  apply measurable_pi_iff.mpr
  intro t
  exact (((measurable_of_finite (fun log : Fin n → Fin A => shift (log t))).comp measurable_fst).add
    ((measurable_pi_apply t).comp measurable_snd))

def dataLaw (p shift : Fin A → ℝ) (noise : Measure ℝ) : Measure ((Fin n → Fin A) × (Fin n → ℝ)) :=
  Measure.map (observedLog shift) ((actionSequenceLaw p).prod (noiseLaw noise n))

theorem checkedActualDataProbability (p shift : Fin A → ℝ) (noise : Measure ℝ)
    [IsProbabilityMeasure noise] (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1) :
    IsProbabilityMeasure (dataLaw (n := n) p shift noise) := by
  letI := actionSequenceProbability (n := n) p hp hm
  unfold dataLaw
  exact Measure.isProbabilityMeasure_map (observedLogMeasurable shift).aemeasurable

theorem actualDataFailureMass (p a shift : Fin A → ℝ) (active : Finset (Fin A)) (L : ℝ)
    (noise : Measure ℝ) [IsProbabilityMeasure noise] (hp : ∀ i, 0 ≤ p i) :
    (dataLaw (n := n) p shift noise).real (observableBad active p a L) =
      jointFailure (n := n) noise active p a shift L := by
  have hE := observableBadMeasurable (n := n) active p a L
  have hF := observedLogMeasurable (n := n) shift
  unfold dataLaw
  rw [measureReal_def, Measure.map_apply hF hE, Measure.prod_apply (hE.preimage hF)]
  unfold actionSequenceLaw
  rw [lintegral_finset_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  change (∑ log : Fin n → Fin A, ENNReal.ofReal (logMass p log) *
    noiseLaw noise n (badEvent active p a shift L log)).toReal = _
  rw [ENNReal.toReal_sum]
  · unfold jointFailure
    apply Finset.sum_congr rfl
    intro log _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (logMass_nonneg p hp log), measureReal_def]
  · intro log _
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

theorem checkedActualDataFailure (p a shift : Fin A → ℝ) (active : Finset (Fin A)) (L : ℝ)
    (noise : Measure ℝ) [IsProbabilityMeasure noise] (hg : Likelihood.gaussianMGF noise 1 id)
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1) (hL : 0 < L)
    (hshift : ∀ i ∈ active, |shift i| ≤ a i) :
    (dataLaw (n := n) p shift noise).real (observableBad active p a L) ≤
      3 * (A : ℝ) * Real.exp (-4 * L) := by
  rw [actualDataFailureMass p a shift active L noise hp]
  exact checkedSimultaneousLowerEvent noise active p a shift L hg hp hm hL hshift

def mixedDataLaw {Θ : Type} [Fintype Θ] (p : Fin A → ℝ) (mass : Θ → ℝ)
    (shift : Θ → Fin A → ℝ) (noise : Measure ℝ) : Measure ((Fin n → Fin A) × (Fin n → ℝ)) :=
  ∑ θ : Θ, ENNReal.ofReal (mass θ) • dataLaw p (shift θ) noise

theorem checkedActualMixedDataFailure {Θ : Type} [Fintype Θ] (p a : Fin A → ℝ)
    (shift : Θ → Fin A → ℝ) (mass : Θ → ℝ) (active : Finset (Fin A)) (L : ℝ)
    (noise : Measure ℝ) [IsProbabilityMeasure noise] (hg : Likelihood.gaussianMGF noise 1 id)
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1) (hL : 0 < L)
    (hmass0 : ∀ θ, 0 ≤ mass θ) (hmass1 : ∑ θ, mass θ = 1)
    (hshift : ∀ θ, 0 < mass θ → ∀ i ∈ active, |shift θ i| ≤ a i) :
    (mixedDataLaw (n := n) p mass shift noise).real (observableBad active p a L) ≤
      3 * (A : ℝ) * Real.exp (-4 * L) := by
  have heq : (mixedDataLaw (n := n) p mass shift noise).real (observableBad active p a L) =
      ∑ θ, mass θ * jointFailure (n := n) noise active p a (shift θ) L := by
    unfold mixedDataLaw
    rw [measureReal_def, Measure.finset_sum_apply]
    simp_rw [Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro θ _
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hmass0 θ)]
      exact congrArg (fun x : ℝ => mass θ * x) (actualDataFailureMass p a (shift θ) active L noise hp)
    · intro θ _
      letI := checkedActualDataProbability (n := n) p (shift θ) noise hp hm
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [heq]
  exact checkedMixedPriorEvent noise active p a shift mass L hg hp hm hL hmass0 hmass1 hshift

end
end FrontierRL.Offline.Event
namespace FrontierRL.Offline.Event

open MeasureTheory
open Telescope
open scoped BigOperators

noncomputable section

def uniformLikelihoodControl : Prop :=
  ∀ {A n : ℕ} (active : Finset (Fin A)) (p w : Fin A → ℝ) (L : ℝ)
    (log : Fin n → Fin A) (data : Fin n → ℝ),
    5 ≤ L → (∀ i ∈ active, 1 ≤ w i) → (∀ i ∈ active, (n : ℝ) * p i ≤ 2 * w i ^ 2) →
    logGood active p (fun i => (1 / 100 : ℝ) / (w i * L)) L log data →
    ∀ i ∈ active, ∀ u, |u| ≤ (1 / 100 : ℝ) / (w i * L) →
      (Real.exp (-1) ≤ Real.exp (u * armSum i log data - (loggedCount i log : ℝ) * u ^ 2 / 2) ∧
        Real.exp (u * armSum i log data - (loggedCount i log : ℝ) * u ^ 2 / 2) ≤ Real.exp 1) ∧
      ((1 / 3 : ℝ) ≤ Real.exp (u * armSum i log data - (loggedCount i log : ℝ) * u ^ 2 / 2) ∧
        Real.exp (u * armSum i log data - (loggedCount i log : ℝ) * u ^ 2 / 2) ≤ 3)

theorem checkedUniformLikelihoodControl : uniformLikelihoodControl := by
  intro A n active p w L log data hL hw hz hgood i hi u hu
  have hL0 : 0 < L := by linarith
  have hwi : 0 < w i := (show 0 < (1 : ℝ) by norm_num).trans_le (hw i hi)
  have hN : 0 ≤ (loggedCount i log : ℝ) := Nat.cast_nonneg _
  have hcount := hgood.1 i
  have hS := hgood.2 i hi
  have hsmall : 12 * (1 / 100 : ℝ) ^ 2 / L + 8 * (1 / 100 : ℝ) ≤ 1 := by
    have h : 12 * (1 / 100 : ℝ) ^ 2 / L ≤ 1 / 100 := by
      apply (div_le_iff₀ hL0).mpr
      norm_num
      linarith
    linarith
  constructor
  · have hcap := Hard.countControlsShift (loggedCount i log : ℝ) ((n : ℝ) * p i) (w i)
        L (1 / 100) (hw i hi) (by linarith) (hz i hi) (by convert hcount using 1; ring)
    exact Hard.likelihoodRatioBounds _ _ _ _ _ _ hN (by positivity) hL0 (by norm_num)
      hu hcap hS hsmall
  · exact Hard.auditLikelihoodBounds _ _ _ _ _ _ hN (hw i hi) hL (hz i hi)
      (by convert hcount using 1; ring) hu hS

end
end FrontierRL.Offline.Event

namespace FrontierRL.Offline

open scoped BigOperators

namespace PosteriorBridge

open Hard

section Product

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]

-- The common atom index type allows different arm supports through zero masses.
noncomputable def productWeight (weight : I → V → ℝ) (x : I → V) : ℝ :=
  ∏ i, weight i (x i)

omit [DecidableEq I] [Fintype V] in
theorem productWeight_nonneg (weight : I → V → ℝ) (hweight : ∀ i v, 0 ≤ weight i v) :
    ∀ x, 0 ≤ productWeight weight x := by
  intro x
  unfold productWeight
  exact Finset.prod_nonneg (fun i _ => hweight i (x i))

theorem productWeight_total (weight : I → V → ℝ) (hweight : ∀ i, ∑ v, weight i v = 1) :
    ∑ x, productWeight weight x = 1 := by
  unfold productWeight
  rw [← Fintype.prod_sum]
  simp [hweight]

omit [DecidableEq I] [Fintype V] in
theorem productWeight_pos (weight : I → V → ℝ) (hweight : ∀ i v, 0 < weight i v) :
    ∀ x, 0 < productWeight weight x := by
  intro x
  unfold productWeight
  exact Finset.prod_pos (fun i _ => hweight i (x i))

theorem productExpectation (mass factor : I → V → ℝ) :
    expectation (productWeight mass) (productWeight factor) =
      ∏ i, expectation (mass i) (factor i) := by
  unfold expectation productWeight
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib]

noncomputable def selector (i : I) (factor : V → ℝ) (j : I) (v : V) : ℝ :=
  if j = i then factor v else 1

omit [Fintype V] in
theorem productSelector (i : I) (factor : V → ℝ) (x : I → V) :
    productWeight (selector i factor) x = factor (x i) := by
  unfold productWeight
  rw [Finset.prod_eq_single i]
  · simp [selector]
  · intro j _ hj
    simp [selector,hj]
  · simp

theorem productSelectorExpectation (mass : I → V → ℝ) (hnorm : ∀ j, ∑ v, mass j v = 1)
    (i : I) (factor : V → ℝ) :
    (∏ j, expectation (mass j) (selector i factor j)) = expectation (mass i) factor := by
  calc
    _ = expectation (mass i) (selector i factor i) := by
      apply Finset.prod_eq_single_of_mem i (Finset.mem_univ i)
      intro j _ hj
      simp [expectation,selector,hj,hnorm]
    _ = _ := by
      have he : selector i factor i = factor := by
        funext v
        simp [selector]
      rw [he]

theorem productMarginal (mass : I → V → ℝ) (hnorm : ∀ j, ∑ v, mass j v = 1)
    (i : I) (factor : V → ℝ) :
    expectation (productWeight mass) (fun x => factor (x i)) = expectation (mass i) factor := by
  calc
    _ = expectation (productWeight mass) (productWeight (selector i factor)) := by
      congr 1
      funext x
      exact (productSelector i factor x).symm
    _ = ∏ j, expectation (mass j) (selector i factor j) := productExpectation _ _
    _ = _ := productSelectorExpectation mass hnorm i factor

theorem productTwoMarginals (mass : I → V → ℝ) (hnorm : ∀ k, ∑ v, mass k v = 1)
    (i j : I) (hij : i ≠ j) (f g : V → ℝ) :
    expectation (productWeight mass) (fun x => f (x i) * g (x j)) =
      expectation (mass i) f * expectation (mass j) g := by
  let factors (k : I) (v : V) := selector i f k v * selector j g k v
  have hprod (x : I → V) : productWeight factors x = f (x i)*g (x j) := by
    unfold productWeight factors
    rw [Finset.prod_mul_distrib]
    exact congrArg₂ (· * ·) (productSelector i f x) (productSelector j g x)
  have hlocal (k : I) : expectation (mass k) (factors k) =
      expectation (mass k) (selector i f k) * expectation (mass k) (selector j g k) := by
    by_cases hi : k = i
    · subst k
      simp [factors,selector,hij,expectation,hnorm]
    · by_cases hj : k = j
      · subst k
        simp [factors,selector,hij.symm,expectation,hnorm]
      · simp [factors,selector,hi,hj,expectation,hnorm]
  calc
    _ = expectation (productWeight mass) (productWeight factors) := by
      congr 1
      funext x
      exact (hprod x).symm
    _ = ∏ k, expectation (mass k) (factors k) := productExpectation _ _
    _ = ∏ k, expectation (mass k) (selector i f k)*expectation (mass k) (selector j g k) := by
      apply Finset.prod_congr rfl
      intro k _
      exact hlocal k
    _ = _ := by rw [Finset.prod_mul_distrib, productSelectorExpectation mass hnorm, productSelectorExpectation mass hnorm]

-- The joint Bayes normalizer is the product of arm-specific evidence terms.
theorem posteriorFactorization (prior likelihood : I → V → ℝ) :
    posterior (productWeight prior) (productWeight likelihood) =
      productWeight (fun i => posterior (prior i) (likelihood i)) := by
  funext x
  unfold posterior
  rw [productExpectation]
  unfold productWeight
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]

theorem expectationPositive {W : Type*} [Fintype W] (prior likelihood : W → ℝ)
    (hprior : ∀ v, 0 ≤ prior v) (hnorm : ∑ v, prior v = 1) (hlike : ∀ v, 0 < likelihood v) :
    0 < expectation prior likelihood := by
  classical
  have hex : ∃ v, 0 < prior v := by
    by_contra hn
    push_neg at hn
    have hz : ∑ v, prior v ≤ 0 := Finset.sum_nonpos (fun v _ => hn v)
    linarith
  obtain ⟨v,hv⟩ := hex
  have hsum : ∀ w ∈ (Finset.univ : Finset W), 0 ≤ prior w*likelihood w :=
    fun w _ => mul_nonneg (hprior w) (hlike w).le
  unfold expectation
  exact (mul_pos hv (hlike v)).trans_le (Finset.single_le_sum hsum (Finset.mem_univ v))

theorem posteriorNormalized {W : Type*} [Fintype W] (prior likelihood : W → ℝ)
    (hprior : ∀ v, 0 ≤ prior v) (hnorm : ∑ v, prior v = 1) (hlike : ∀ v, 0 < likelihood v) :
    (∀ v, 0 ≤ posterior prior likelihood v) ∧ (∑ v, posterior prior likelihood v) = 1 := by
  have hden := expectationPositive prior likelihood hprior hnorm hlike
  refine ⟨fun v => div_nonneg (mul_nonneg (hprior v) (hlike v).le) hden.le, ?_⟩
  unfold posterior
  rw [← Finset.sum_div]
  exact div_self hden.ne'

theorem jointPosteriorNormalized (prior likelihood : I → V → ℝ)
    (hprior : ∀ i v, 0 ≤ prior i v) (hnorm : ∀ i, ∑ v, prior i v = 1) (hlike : ∀ i v, 0 < likelihood i v) :
    (∀ x, 0 ≤ posterior (productWeight prior) (productWeight likelihood) x) ∧
    (∑ x, posterior (productWeight prior) (productWeight likelihood) x) = 1 :=
  posteriorNormalized _ _ (productWeight_nonneg prior hprior) (productWeight_total prior hnorm) (productWeight_pos likelihood hlike)

theorem posteriorMarginal (prior likelihood : I → V → ℝ)
    (hprior : ∀ i v, 0 ≤ prior i v) (hnorm : ∀ i, ∑ v, prior i v = 1) (hlike : ∀ i v, 0 < likelihood i v)
    (i : I) (f : V → ℝ) :
    expectation (posterior (productWeight prior) (productWeight likelihood)) (fun x => f (x i)) =
      expectation (posterior (prior i) (likelihood i)) f := by
  rw [posteriorFactorization]
  exact productMarginal _ (fun j => (posteriorNormalized (prior j) (likelihood j) (hprior j) (hnorm j) (hlike j)).2) i f

theorem posteriorTwoMarginals (prior likelihood : I → V → ℝ)
    (hprior : ∀ i v, 0 ≤ prior i v) (hnorm : ∀ i, ∑ v, prior i v = 1) (hlike : ∀ i v, 0 < likelihood i v)
    (i j : I) (hij : i ≠ j) (f g : V → ℝ) :
    expectation (posterior (productWeight prior) (productWeight likelihood)) (fun x => f (x i)*g (x j)) =
    expectation (posterior (productWeight prior) (productWeight likelihood)) (fun x => f (x i)) *
    expectation (posterior (productWeight prior) (productWeight likelihood)) (fun x => g (x j)) := by
  rw [posteriorMarginal prior likelihood hprior hnorm hlike i f, posteriorMarginal prior likelihood hprior hnorm hlike j g]
  rw [posteriorFactorization]
  exact productTwoMarginals _ (fun k => (posteriorNormalized (prior k) (likelihood k) (hprior k) (hnorm k) (hlike k)).2) i j hij f g

end Product
end PosteriorBridge
end FrontierRL.Offline
namespace FrontierRL.Offline

open scoped BigOperators

namespace PosteriorBridge

open Hard

section Conditioning

variable {W : Type*} [Fintype W]

noncomputable def restrictionMass (mass : W → ℝ) (good : W → Prop) [DecidablePred good] : ℝ :=
  expectation mass (fun x => if good x then 1 else 0)

noncomputable def conditionMass (mass : W → ℝ) (good : W → Prop) [DecidablePred good] (x : W) : ℝ :=
  if good x then mass x / restrictionMass mass good else 0

theorem expectation_conditionMass (mass f : W → ℝ) (good : W → Prop) [DecidablePred good] :
    expectation (conditionMass mass good) f =
      expectation mass (fun x => if good x then f x else 0) / restrictionMass mass good := by
  unfold expectation conditionMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : good x <;> simp [hx,div_mul_eq_mul_div]

theorem conditionMass_normalized (mass : W → ℝ) (good : W → Prop) [DecidablePred good]
    (hmass : ∀ x, 0 ≤ mass x) (hgood : 0 < restrictionMass mass good) :
    (∀ x, 0 ≤ conditionMass mass good x) ∧ (∑ x, conditionMass mass good x) = 1 := by
  constructor
  · intro x
    unfold conditionMass
    split_ifs with hx
    · exact div_nonneg (hmass x) hgood.le
    · rfl
  · have ht := expectation_conditionMass mass (fun _ => 1) good
    change expectation (conditionMass mass good) (fun _ => 1) = restrictionMass mass good/restrictionMass mass good at ht
    rw [div_self hgood.ne'] at ht
    simpa [expectation] using ht

theorem restrictionMass_posterior (prior likelihood : W → ℝ) (good : W → Prop) [DecidablePred good] :
    restrictionMass (posterior prior likelihood) good =
      expectation prior (fun x => if good x then likelihood x else 0) / expectation prior likelihood := by
  simp only [restrictionMass, posterior, expectation]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : good x <;> simp [hx]

-- Conditioning the prior on a latent budget and then observing data gives the
-- same posterior as first observing data and then imposing that budget.
theorem condition_bayes (prior likelihood : W → ℝ) (good : W → Prop) [DecidablePred good]
    (hprior : ∀ x, 0 ≤ prior x) (hnorm : ∑ x, prior x = 1) (hlike : ∀ x, 0 < likelihood x)
    (hgood : 0 < restrictionMass prior good) :
    0 < restrictionMass (posterior prior likelihood) good ∧
    posterior (conditionMass prior good) likelihood = conditionMass (posterior prior likelihood) good := by
  let Z := expectation prior likelihood
  let R := restrictionMass prior good
  let M := expectation prior (fun x => if good x then likelihood x else 0)
  have hZ : 0 < Z := expectationPositive prior likelihood hprior hnorm hlike
  have hR : 0 < R := hgood
  have hC := conditionMass_normalized prior good hprior hgood
  have hCpos := expectationPositive (conditionMass prior good) likelihood hC.1 hC.2 hlike
  have hCM : expectation (conditionMass prior good) likelihood = M/R := expectation_conditionMass prior likelihood good
  have hPM : restrictionMass (posterior prior likelihood) good = M/Z := restrictionMass_posterior prior likelihood good
  have hM : 0 < M := by
    rw [hCM] at hCpos
    exact (div_pos_iff_of_pos_right hR).mp hCpos
  refine ⟨by rw [hPM]; exact div_pos hM hZ,?_⟩
  funext x
  change conditionMass prior good x * likelihood x / expectation (conditionMass prior good) likelihood =
    conditionMass (posterior prior likelihood) good x
  rw [hCM]
  unfold conditionMass
  rw [hPM]
  by_cases hx : good x
  · simp only [hx,if_true,posterior]
    change (prior x/R*likelihood x)/(M/R) = (prior x*likelihood x/Z)/(M/Z)
    field_simp [hR.ne',hZ.ne',hM.ne']
  · simp [hx]

end Conditioning

section Budget

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]

noncomputable def coordinateGap (localGap : I → V → ℝ) (i : I) (x : I → V) : ℝ :=
  localGap i (x i)

def budgetEvent (localGap : I → V → ℝ) (b : ℕ) (x : I → V) : Prop :=
  badCount (coordinateGap localGap) x ≤ b

noncomputable instance budgetEventDecidable (localGap : I → V → ℝ) (b : ℕ) : DecidablePred (budgetEvent localGap b) :=
  fun _ => inferInstanceAs (Decidable (_ ≤ b))

theorem budgetEvent_mass (mass : (I → V) → ℝ) (localGap : I → V → ℝ) (b : ℕ) :
    restrictionMass mass (budgetEvent localGap b) = budgetMass mass (coordinateGap localGap) b := by
  rfl

theorem budgetMoment (mass : (I → V) → ℝ) (localGap : I → V → ℝ) (b : ℕ) (i : I) :
    expectation (conditionMass mass (budgetEvent localGap b)) (coordinateGap localGap i) =
      conditionedGap mass (coordinateGap localGap) b i := by
  rw [expectation_conditionMass]
  rfl

theorem productGapIndependent (mass localGap : I → V → ℝ) (hnorm : ∀ i, ∑ v, mass i v = 1) (i j : I) (hij : i ≠ j) :
    expectation (productWeight mass) (fun x => coordinateGap localGap i x * positiveLabel (coordinateGap localGap j x)) =
      expectation (productWeight mass) (coordinateGap localGap i) *
      expectation (productWeight mass) (fun x => positiveLabel (coordinateGap localGap j x)) := by
  unfold coordinateGap
  rw [productMarginal mass hnorm i (localGap i), productMarginal mass hnorm j (fun v => positiveLabel (localGap j v))]
  exact productTwoMarginals mass hnorm i j hij (localGap i) (fun v => positiveLabel (localGap j v))

theorem productBudgetPositive (prior localGap : I → V → ℝ) (b : ℕ)
    (hprior : ∀ i v, 0 ≤ prior i v) (hnorm : ∀ i, ∑ v, prior i v = 1) (hgap : ∀ i v, 0 ≤ localGap i v)
    (hb : 0 < b) (hbudget : ∑ i, expectation (prior i) (fun v => positiveLabel (localGap i v)) ≤ (1/500:ℝ)*b) :
      0 < budgetMass (productWeight prior) (coordinateGap localGap) b := by
  have hsum : ∑ i, expectation (productWeight prior) (fun x => positiveLabel (coordinateGap localGap i x)) ≤ (1/500:ℝ)*b := by
    calc
      _ = ∑ i, expectation (prior i) (fun v => positiveLabel (localGap i v)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact productMarginal prior hnorm i (fun v => positiveLabel (localGap i v))
      _ ≤ _ := hbudget
  exact (conditioningPreservesGap (productWeight prior) (coordinateGap localGap) b (1/500)
    (productWeight_nonneg prior hprior) (productWeight_total prior hnorm) (fun i x => hgap i (x i)) hb (by norm_num)
    hsum (productGapIndependent prior localGap hnorm)).1

end Budget
end PosteriorBridge

open Hard PosteriorBridge

-- This theorem supplies the joint normalization, marginal and independence
-- premises of the existing posterior-tenth theorem from actual product priors.
-- Its final conditional expectation is a Bayes update of the conditioned prior.
def independentPosteriorGap : Prop :=
  ∀ {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
    (prior likelihood localGap : I → V → ℝ) (b : ℕ) (rho : ℝ),
    (∀ i v, 0 ≤ prior i v) → (∀ i, ∑ v, prior i v = 1) →
    (∀ i v, 0 ≤ localGap i v) → (∀ i v, (1/3:ℝ) ≤ likelihood i v ∧ likelihood i v ≤ 3) →
    0 < b → 0 ≤ rho → (∑ i, expectation (prior i) (fun v => positiveLabel (localGap i v)) ≤ (1/500:ℝ)*b) →
    let jointPrior := productWeight prior
    let jointLikelihood := productWeight likelihood
    let joint := posterior jointPrior jointLikelihood
    let gap := coordinateGap localGap
    (∀ x, 0 ≤ joint x) ∧ (∑ x, joint x) = 1 ∧
    (joint = productWeight (fun i => posterior (prior i) (likelihood i))) ∧
    0 < budgetMass jointPrior gap b ∧ 0 < budgetMass joint gap b ∧
    (∀ x, 0 ≤ posterior (conditionMass jointPrior (budgetEvent localGap b)) jointLikelihood x) ∧
    (∑ x, posterior (conditionMass jointPrior (budgetEvent localGap b)) jointLikelihood x) = 1 ∧
    ∀ i, rho ≤ expectation (prior i) (localGap i) →
      rho/10 ≤ expectation (posterior (conditionMass jointPrior (budgetEvent localGap b)) jointLikelihood) (gap i)

theorem checkedIndependentPosteriorGap : independentPosteriorGap := by
  intro I V _ _ _ prior likelihood localGap b rho hprior hnorm hloc hlike hb hrho hbudget
  let jointPrior := productWeight prior
  let jointLikelihood := productWeight likelihood
  let joint := posterior jointPrior jointLikelihood
  let gap := coordinateGap localGap
  let good := budgetEvent localGap b
  have hlikePos (i : I) (v : V) : 0 < likelihood i v := (by norm_num : (0:ℝ)<1/3).trans_le (hlike i v).1
  have hpriorPos : 0 < budgetMass jointPrior gap b := productBudgetPositive prior localGap b hprior hnorm hloc hb hbudget
  have hlocalPost := jointPosteriorNormalized prior likelihood hprior hnorm hlikePos
  have hpost := posteriorTenth joint gap prior likelihood localGap b rho hlocalPost.1 hlocalPost.2
    (fun i x => hloc i (x i)) hloc hprior hnorm hlike hb hrho hbudget
    (fun i => posteriorMarginal prior likelihood hprior hnorm hlikePos i (localGap i))
    (fun i => posteriorMarginal prior likelihood hprior hnorm hlikePos i (fun v => positiveLabel (localGap i v)))
    (fun i j hij => posteriorTwoMarginals prior likelihood hprior hnorm hlikePos i j hij (localGap i) (fun v => positiveLabel (localGap j v)))
  have hBayes := condition_bayes jointPrior jointLikelihood good (productWeight_nonneg prior hprior)
    (productWeight_total prior hnorm) (productWeight_pos likelihood hlikePos) (by rw [budgetEvent_mass]; exact hpriorPos)
  have hcondPrior := conditionMass_normalized jointPrior good (productWeight_nonneg prior hprior) (by rw [budgetEvent_mass]; exact hpriorPos)
  have hcondPost := posteriorNormalized (conditionMass jointPrior good) jointLikelihood hcondPrior.1 hcondPrior.2 (productWeight_pos likelihood hlikePos)
  refine ⟨hlocalPost.1,hlocalPost.2,posteriorFactorization prior likelihood,hpriorPos,hpost.1,hcondPost.1,hcondPost.2,?_⟩
  intro i hi
  change rho/10 ≤ expectation (posterior (conditionMass jointPrior good) jointLikelihood) (gap i)
  rw [hBayes.2, budgetMoment]
  exact hpost.2 i hi

end FrontierRL.Offline
namespace FrontierRL.Offline

open scoped BigOperators

namespace PosteriorBridge

open Hard ModerateBridge Telescope

-- The common index list from the moderate construction as a Fintype.
theorem sum_atoms (d : ℕ) (f : ℕ → ℝ) :
    (∑ j : Fin (d+2), f j.val) = ∑ j ∈ priorPoints d, f j := by
  classical
  apply Finset.sum_bij (fun j _ => j.val)
  · intro j _
    exact Finset.mem_range.mpr j.isLt
  · intro j _ k _ h
    exact Fin.ext h
  · intro j hj
    exact ⟨⟨j,Finset.mem_range.mp hj⟩,Finset.mem_univ _,rfl⟩
  · intro j _
    rfl

noncomputable def clippedGap (nominal location : ℝ) : ℝ := max 0 (nominal-location)

theorem clippedGap_nonneg (nominal location : ℝ) : 0 ≤ clippedGap nominal location := le_max_left _ _

theorem clippedGap_eq (nominal location : ℝ) (h : location ≤ nominal) :
    clippedGap nominal location = nominal-location := max_eq_right (sub_nonneg.mpr h)

theorem weightedLabelMass (d : ℕ) (weight location : ℕ → ℝ) (nominal : ℝ)
    (hweight : ∀ j ∈ priorPoints d, 0 ≤ weight j)
    (hsupport : ∀ j ∈ priorPoints d, 0 < weight j → location j ≤ nominal) :
    expectation (fun j : Fin (d+2) => weight j.val) (fun j => positiveLabel (clippedGap nominal (location j.val))) =
      badMass (priorPoints d) weight location nominal := by
  unfold expectation badMass
  rw [sum_atoms d (fun j => weight j * positiveLabel (clippedGap nominal (location j)))]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hw : 0 < weight j
  · have hloc := hsupport j hj hw
    rw [clippedGap_eq nominal (location j) hloc]
    by_cases he : location j = nominal
    · simp [positiveLabel,he]
    · have hp : 0 < nominal-location j := sub_pos.mpr (lt_of_le_of_ne hloc he)
      simp [positiveLabel,he,hp]
  · have hz : weight j = 0 := le_antisymm (le_of_not_gt hw) (hweight j hj)
    simp [hz]

theorem moderateFirstLabelMass (d : ℕ) (r w L : ℝ) (pair : Pair) (h : ArmWitness d r w L pair) :
    expectation (fun j : Fin (d+2) => pair.first j.val) (fun j => positiveLabel (clippedGap 0 (pair.location j.val))) ≤
      (50/100000000)*r*w := by
  rw [weightedLabelMass d pair.first pair.location 0 (fun j hj => (h.normalized.nonneg j hj).1) h.firstNominal]
  exact h.firstBad

theorem moderateSecondLabelMass (d : ℕ) (r w L : ℝ) (pair : Pair) (h : ArmWitness d r w L pair) :
    expectation (fun j : Fin (d+2) => pair.second j.val)
      (fun j => positiveLabel (clippedGap (nominalShift r L) (pair.location j.val))) ≤ (50/100000000)*r*w := by
  rw [weightedLabelMass d pair.second pair.location (nominalShift r L) (fun j hj => (h.normalized.nonneg j hj).2)
    (fun j hj _ => h.secondNominal j hj)]
  exact h.secondBad

theorem moderateSecondGap (d : ℕ) (r w L : ℝ) (pair : Pair) (h : ArmWitness d r w L pair) :
    nominalShift r L ≤ expectation (fun j : Fin (d+2) => pair.second j.val)
      (fun j => clippedGap (nominalShift r L) (pair.location j.val)) := by
  unfold expectation
  rw [sum_atoms d (fun j => pair.second j * clippedGap (nominalShift r L) (pair.location j))]
  have hsum : (∑ j ∈ priorPoints d, pair.second j * clippedGap (nominalShift r L) (pair.location j)) =
      ∑ j ∈ priorPoints d, pair.second j * (nominalShift r L-pair.location j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [clippedGap_eq _ _ (h.secondNominal j hj)]
  rw [hsum]
  exact h.secondGap

section Moderate

variable {I : Type*}

noncomputable def moderatePrior (d : ℕ) (family : I → Pair) (side : Pair → ℕ → ℝ) (i : I) (j : Fin (d+2)) : ℝ :=
  side (family i) j.val

noncomputable def moderateGap (d : ℕ) (family : I → Pair) (nominal : ℝ) (i : I) (j : Fin (d+2)) : ℝ :=
  clippedGap nominal ((family i).location j.val)

noncomputable def moderateLikelihood (d : ℕ) (family : I → Pair) (N S : I → ℝ) (i : I) (j : Fin (d+2)) : ℝ :=
  Real.exp ((family i).location j.val * S i - N i * (family i).location j.val ^ 2 / 2)

theorem moderatePriorNormalized (d : ℕ) (family : I → Pair) (hfamily : ∀ i, Normalized d (family i)) :
    (∀ i j, 0 ≤ moderatePrior d family Pair.first i j) ∧ (∀ i, ∑ j, moderatePrior d family Pair.first i j = 1) ∧
    (∀ i j, 0 ≤ moderatePrior d family Pair.second i j) ∧ (∀ i, ∑ j, moderatePrior d family Pair.second i j = 1) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    exact ((hfamily i).nonneg j.val (Finset.mem_range.mpr j.isLt)).1
  · intro i
    unfold moderatePrior
    rw [sum_atoms d (family i).first]
    exact (hfamily i).total.1
  · intro i j
    exact ((hfamily i).nonneg j.val (Finset.mem_range.mpr j.isLt)).2
  · intro i
    unfold moderatePrior
    rw [sum_atoms d (family i).second]
    exact (hfamily i).total.2

theorem moderateLikelihoodBounds (d : ℕ) (family : I → Pair) (r L : ℝ) (w N z S : I → ℝ)
    (hfamily : ∀ i, ArmWitness d r (w i) L (family i)) (hL : 5 ≤ L)
    (hgood : ∀ i, 0 ≤ N i ∧ 1 ≤ w i ∧ z i ≤ 2*w i^2 ∧ N i ≤ 2*z i+4*L ∧
      |S i| ≤ N i*moderateRadius (w i) L + Real.sqrt (8*N i*L)) :
    ∀ i j, (1/3:ℝ) ≤ moderateLikelihood d family N S i j ∧ moderateLikelihood d family N S i j ≤ 3 := by
  intro i j
  obtain ⟨hN,hw,hz,hcount,hS⟩ := hgood i
  exact auditLikelihoodBounds (N i) (z i) (w i) L (S i) ((family i).location j.val) hN hw hL hz hcount
    ((hfamily i).support j.val (Finset.mem_range.mpr j.isLt)) hS

end Moderate
end PosteriorBridge

open Hard PosteriorBridge ModerateBridge Telescope

-- In prior one the random retained arms are the moderate ones. This checks
-- their actual Chebyshev product prior's Bayes gap on a good log with positive
-- budget. The zero-budget, empty-moderate case requires no gap conclusion.
def moderatePosteriorGap : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (d : ℕ) (r L : ℝ) (b : ℕ) (w N z S : I → ℝ) (family : I → Pair),
    0 < r → 5 ≤ L → 0 < b → (∀ i, ArmWitness d r (w i) L (family i)) → r*(∑ i, w i) ≤ b →
    (∀ i, 0 ≤ N i ∧ 1 ≤ w i ∧ z i ≤ 2*w i^2 ∧ N i ≤ 2*z i+4*L ∧
      |S i| ≤ N i*moderateRadius (w i) L + Real.sqrt (8*N i*L)) →
    let prior := moderatePrior d family Pair.second
    let likelihood := moderateLikelihood d family N S
    let localGap := moderateGap d family (nominalShift r L)
    let good := budgetEvent localGap b
    let conditionedPosterior := posterior (conditionMass (productWeight prior) good) (productWeight likelihood)
    0 < budgetMass (productWeight prior) (coordinateGap localGap) b ∧
    (∀ x, 0 ≤ conditionedPosterior x) ∧ (∑ x, conditionedPosterior x) = 1 ∧
    ∀ i, nominalShift r L / 10 ≤ expectation conditionedPosterior (coordinateGap localGap i)

theorem checkedModeratePosteriorGap : moderatePosteriorGap := by
  intro I _ _ d r L b w N z S family hr hL hb hfamily hbudget hgood
  let prior := moderatePrior d family Pair.second
  let likelihood := moderateLikelihood d family N S
  let localGap := moderateGap d family (nominalShift r L)
  have hnorm := (moderatePriorNormalized d family (fun i => (hfamily i).normalized)).2.2
  have hlike := moderateLikelihoodBounds d family r L w N z S hfamily hL hgood
  have hlabel : ∀ i, expectation (prior i) (fun j => positiveLabel (localGap i j)) ≤ (50/100000000)*r*w i :=
    fun i => moderateSecondLabelMass d r (w i) L (family i) (hfamily i)
  have hsum : ∑ i, expectation (prior i) (fun j => positiveLabel (localGap i j)) ≤ (1/500:ℝ)*b := by
    calc
      _ ≤ ∑ i, (50/100000000:ℝ)*r*w i := Finset.sum_le_sum (fun i _ => hlabel i)
      _ = (50/100000000:ℝ)*(r*(∑ i, w i)) := by rw [← Finset.mul_sum]; ring
      _ ≤ (50/100000000:ℝ)*(b:ℝ) := mul_le_mul_of_nonneg_left hbudget (by norm_num)
      _ ≤ _ := by nlinarith
  have hρ : 0 ≤ nominalShift r L := by unfold nominalShift; positivity
  have hin := checkedIndependentPosteriorGap prior likelihood localGap b (nominalShift r L) hnorm.1 hnorm.2
    (fun i j => clippedGap_nonneg _ _) hlike hb hρ hsum
  refine ⟨hin.2.2.2.1,hin.2.2.2.2.2.1,hin.2.2.2.2.2.2.1,?_⟩
  intro i
  exact hin.2.2.2.2.2.2.2 i (moderateSecondGap d r (w i) L (family i) (hfamily i))

end FrontierRL.Offline

namespace FrontierRL.Offline.FullLaw

open MeasureTheory Set Finset
open scoped BigOperators
open Transfer Telescope

abbrev FlatLog (A n : ℕ) := (Fin n → Fin A) × (Fin n → ℝ)

def splitLogEquiv (A n : ℕ) : Weak.SampleLog (Fin A × ℝ) n ≃ᵐ FlatLog A n :=
  (sampleLogEquiv n).trans (MeasurableEquiv.arrowProdEquivProdArrow (Fin A) ℝ (Fin n))

noncomputable def modelNoise {A : ℕ} (G : GaussianLogger (Fin A)) : Measure ℝ := centeredGaussianReference 1 G.c

instance modelNoiseProbability {A : ℕ} (G : GaussianLogger (Fin A)) : IsProbabilityMeasure (modelNoise G) :=
  (checkedNormalizedGaussianDensityMGF 1 G.c (by norm_num) G.cNonneg G.cIntegrable G.cNorm).1

theorem modelNoiseMGF {A : ℕ} (G : GaussianLogger (Fin A)) : Likelihood.gaussianMGF (modelNoise G) 1 id :=
  (checkedNormalizedGaussianDensityMGF 1 G.c (by norm_num) G.cNonneg G.cIntegrable G.cNorm).2

theorem actionArrayLaw {A n : ℕ} (G : GaussianLogger (Fin A)) :
    Measure.pi (fun _ : Fin n => actionMeasure G.p) = Event.actionSequenceLaw (n := n) G.p := by
  letI := actionMeasureProbability G.p G.pNonneg G.pNorm
  have hsingleton (log : Fin n → Fin A) :
      (Measure.pi (fun _ : Fin n => actionMeasure G.p)) {log} = ENNReal.ofReal (logMass G.p log) := by
    rw [← Set.univ_pi_singleton, Measure.pi_pi]
    simp_rw [actionMeasureSingleton G.p _ (measurableSet_singleton _)]
    rw [logMass, ENNReal.ofReal_prod_of_nonneg (fun t _ => G.pNonneg (log t))]
  calc
    _ = Measure.sum (fun log : Fin n → Fin A =>
        (Measure.pi (fun _ : Fin n => actionMeasure G.p)) {log} • Measure.dirac log) := (Measure.sum_smul_dirac _).symm
    _ = _ := by simp_rw [hsingleton]; rw [Measure.sum_fintype, Event.actionSequenceLaw]

theorem splitReferenceLaw {A n : ℕ} (G : GaussianLogger (Fin A)) :
    MeasurePreserving (splitLogEquiv A n) (modelReferenceLog G n)
      ((Event.actionSequenceLaw (n := n) G.p).prod (Event.noiseLaw (modelNoise G) n)) := by
  letI := actionMeasureProbability G.p G.pNonneg G.pNorm
  have h1 := sampleLogEquivPreserving (modelReference G) n
  have h2 := measurePreserving_arrowProdEquivProdArrow (Fin A) ℝ (Fin n)
    (fun _ => actionMeasure G.p) (fun _ => modelNoise G)
  have h := h2.comp h1
  change MeasurePreserving (splitLogEquiv A n) (modelReferenceLog G n)
    ((Measure.pi (fun _ : Fin n => actionMeasure G.p)).prod (Measure.pi (fun _ : Fin n => modelNoise G))) at h
  rw [actionArrayLaw G] at h
  exact h

section ArrayIdentity

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem sampleLogEquivMap (f : X → Y) (n : ℕ) (data : Weak.SampleLog X n) :
    sampleLogEquiv n (mapSampleLog f n data) = fun t => f ((sampleLogEquiv n data) t) := by
  induction n with
  | zero => funext t; exact Fin.elim0 t
  | succ n ih =>
    funext t
    refine Fin.cases ?_ (fun j => ?_) t
    · simp [sampleLogEquiv, mapSampleLog, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      rfl
    · simp [sampleLogEquiv, mapSampleLog, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      exact congrFun (ih data.2) j

theorem sampleLogEquivWeight (f : X → ℝ) (n : ℕ) (data : Weak.SampleLog X n) :
    Weak.sampleLogWeight f n data = ∏ t, f ((sampleLogEquiv n data) t) := by
  induction n with
  | zero => simp [Weak.sampleLogWeight]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    simp [sampleLogEquiv, Weak.sampleLogWeight, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, ih data.2]
    rfl

end ArrayIdentity

theorem splitModelLogLaw {A n : ℕ} (G : GaussianLogger (Fin A)) (u : Fin A → ℝ) :
    (modelLog G u n).map (splitLogEquiv A n) = Event.dataLaw (n := n) G.p u (modelNoise G) := by
  have hSplit := splitReferenceLaw (n := n) G
  let f := mapSampleLog (translateDraw u) n
  have hf := mapSampleLogMeasurable _ (translateDrawMeasurable u (measurable_of_finite u)) n
  have hShift := translatedModelReferenceLog G u n
  change (modelReferenceLog G n).map f = _ at hShift
  rw [← hShift, Measure.map_map (splitLogEquiv A n).measurable hf, Event.dataLaw, ← hSplit.map_eq,
    Measure.map_map (Event.observedLogMeasurable u) (splitLogEquiv A n).measurable]
  congr 1
  funext data
  unfold splitLogEquiv
  dsimp only [Function.comp_apply, MeasurableEquiv.trans_apply]
  rw [sampleLogEquivMap]
  change ((fun t => (translateDraw u ((sampleLogEquiv n data) t)).1),
    (fun t => (translateDraw u ((sampleLogEquiv n data) t)).2)) = _
  congr 1
  funext t
  change ((sampleLogEquiv n data) t).2 + u ((sampleLogEquiv n data) t).1 =
    u ((sampleLogEquiv n data) t).1 + ((sampleLogEquiv n data) t).2
  ring

section ArmFibers

variable {A n : ℕ}

abbrev Fiber (log : Fin n → Fin A) (i : Fin A) := {t : Fin n // log t = i}

abbrev ArmData (log : Fin n → Fin A) (i : Fin A) := Fiber log i → ℝ

def armRewardEquiv (log : Fin n → Fin A) : (Fin n → ℝ) ≃ᵐ ((i : Fin A) → ArmData log i) where
  toFun data i t := data t.1
  invFun data t := data (log t) ⟨t, rfl⟩
  left_inv := by intro x; rfl
  right_inv := by
    intro x
    funext i t
    rcases t with ⟨t, ht⟩
    subst i
    rfl
  measurable_toFun := measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun t => measurable_pi_apply t.1
  measurable_invFun := measurable_pi_iff.mpr fun t => (measurable_pi_apply (⟨t, rfl⟩ : Fiber log (log t))).comp
    (measurable_pi_apply (log t))

theorem fiberCount (log : Fin n → Fin A) (i : Fin A) : Fintype.card (Fiber log i) = loggedCount i log := by
  unfold Fiber loggedCount
  rw [Fintype.card_subtype, Finset.card_filter]

def armStatistic (log : Fin n → Fin A) (i : Fin A) (data : ArmData log i) : ℝ := ∑ t, data t

theorem groupedSum (log : Fin n → Fin A) (data : Fin n → ℝ) (i : Fin A) :
    armStatistic log i (armRewardEquiv log data i) = Event.armSum i log data := by
  unfold armStatistic Event.armSum
  simp only [armRewardEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  change (∑ t : Fiber log i, data t.1) = _
  calc
    _ = ∑ t ∈ Finset.univ.filter (fun t => log t = i), data t :=
      (Finset.sum_subtype _ (by simp) data).symm
    _ = _ := by rw [Finset.sum_filter]

noncomputable def armMeasure (G : GaussianLogger (Fin A)) (log : Fin n → Fin A) (i : Fin A) : Measure (ArmData log i) :=
  Measure.pi (fun _ : Fiber log i => modelNoise G)

instance armMeasureProbability (G : GaussianLogger (Fin A)) (log : Fin n → Fin A) (i : Fin A) :
    IsProbabilityMeasure (armMeasure G log i) := by unfold armMeasure; infer_instance

theorem ungroupPreserving (G : GaussianLogger (Fin A)) (log : Fin n → Fin A) :
    MeasurePreserving (armRewardEquiv log).symm (Measure.pi (armMeasure G log)) (Event.noiseLaw (modelNoise G) n) := by
  refine ⟨(armRewardEquiv log).symm.measurable, ?_⟩
  unfold Event.noiseLaw
  refine (Measure.pi_eq ?_).symm
  intro sets hs
  rw [Measure.map_apply (armRewardEquiv log).symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (armRewardEquiv log).symm ⁻¹' (Set.pi Set.univ sets) =
      Set.pi Set.univ (fun i => Set.pi Set.univ (fun t : Fiber log i => sets t.1)) := by
    ext data
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h i t
      rcases t with ⟨t, ht⟩
      subst i
      simpa [armRewardEquiv] using h t
    · intro h t
      simpa [armRewardEquiv] using h (log t) ⟨t, rfl⟩
  rw [hpre, Measure.pi_pi]
  simp_rw [armMeasure, Measure.pi_pi]
  rw [← Fintype.prod_sigma']
  exact (Equiv.sigmaFiberEquiv log).prod_comp (fun t => modelNoise G (sets t))

theorem groupPreserving (G : GaussianLogger (Fin A)) (log : Fin n → Fin A) :
    MeasurePreserving (armRewardEquiv log) (Event.noiseLaw (modelNoise G) n) (Measure.pi (armMeasure G log)) :=
  (ungroupPreserving G log).symm

theorem genericGaussianSumMGF {J : Type*} [Fintype J] (G : GaussianLogger (Fin A)) :
    Likelihood.gaussianMGF (Measure.pi (fun _ : J => modelNoise G)) (Fintype.card J : ℝ) (fun data : J → ℝ => ∑ j, data j) := by
  classical
  intro t
  let e := Fintype.equivFin J
  let map := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card J) => ℝ) e
  have hMP : MeasurePreserving map (Measure.pi (fun _ : J => modelNoise G))
      (Measure.pi (fun _ : Fin (Fintype.card J) => modelNoise G)) :=
    measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card J) => modelNoise G) e
  have hsum (data : J → ℝ) : (∑ j, map data j) = ∑ j, data j := by
    rw [← e.sum_comp (map data)]
    apply Finset.sum_congr rfl
    intro j _
    exact Equiv.piCongrLeft_apply_apply (fun _ : Fin (Fintype.card J) => ℝ) e data j
  let f : (Fin (Fintype.card J) → ℝ) → ℝ := fun data => Real.exp (t * ∑ j, data j)
  have hfactor : f = fun data => ∏ j, Real.exp (t * data j) := by
    funext data
    simp [f, Finset.mul_sum, Real.exp_sum]
  have hInt : Integrable f (Measure.pi (fun _ : Fin (Fintype.card J) => modelNoise G)) := by
    rw [hfactor]
    exact Telescope.finite_integrable (fun _ => modelNoise G) (fun _ y => Real.exp (t * y)) (fun _ => (modelNoiseMGF G t).1)
  have hVal : (∫ data, f data ∂(Measure.pi (fun _ : Fin (Fintype.card J) => modelNoise G))) =
      Real.exp ((Fintype.card J : ℝ) * t ^ 2 / 2) := by
    rw [hfactor]
    calc
      _ = ∏ _j : Fin (Fintype.card J), ∫ y, Real.exp (t * y) ∂modelNoise G :=
        Telescope.finite_integral (fun _ => modelNoise G) (fun _ y => Real.exp (t * y))
      _ = _ := by
        have hone : (∫ y, Real.exp (t * y) ∂modelNoise G) = Real.exp (t ^ 2 / 2) := by
          simpa using (modelNoiseMGF G t).2
        simp_rw [hone]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        congr 1
        ring
  have hfun : (fun data : J → ℝ => Real.exp (t * ∑ j, data j)) = f ∘ map := by
    funext data
    simp [f, hsum]
  rw [hfun]
  refine ⟨hMP.integrable_comp_of_integrable hInt, ?_⟩
  exact (hMP.integral_comp' f).trans hVal

theorem armMGF (G : GaussianLogger (Fin A)) (log : Fin n → Fin A) (i : Fin A) :
    Likelihood.gaussianMGF (armMeasure G log i) (loggedCount i log : ℝ) (armStatistic log i) := by
  rw [← fiberCount log i]
  exact genericGaussianSumMGF G

end ArmFibers

end FrontierRL.Offline.FullLaw
namespace FrontierRL.Offline.FullLaw

open MeasureTheory Set Finset
open scoped BigOperators
open Transfer Telescope Likelihood PosteriorBridge

noncomputable section

variable {A n : ℕ}

def armLikelihood (u : ℝ) (log : Fin n → Fin A) (data : Fin n → ℝ) (i : Fin A) : ℝ :=
  likelihood (loggedCount i log : ℝ) u (fun _ : Unit => Event.armSum i log data) ()

theorem regroupLikelihood (log : Fin n → Fin A) (data : Fin n → ℝ) (u : Fin A → ℝ) :
    (∏ t, drawRatio u (log t, data t)) = ∏ i, armLikelihood (u i) log data i := by
  calc
    _ = ∏ q : Sigma (Fiber log), drawRatio u (log q.2.1, data q.2.1) :=
      ((Equiv.sigmaFiberEquiv log).prod_comp (fun t => drawRatio u (log t, data t))).symm
    _ = ∏ i, ∏ t : Fiber log i, drawRatio u (i, data t.1) := by
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro t _
      rw [t.property]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      have hpoint (t : Fiber log i) : drawRatio u (i, data t.1) =
          likelihood 1 (u i) (fun t : Fiber log i => data t.1) t := by
        simp [drawRatio, Weak.loggedLocationRatio, Weak.locationRatio, likelihood]
      simp_rw [hpoint]
      rw [repeatedLikelihoodProduct, Finset.card_univ, fiberCount log i]
      unfold armLikelihood
      have hsum := groupedSum log data i
      change (∑ t : Fiber log i, data t.1) = Event.armSum i log data at hsum
      rw [hsum]

theorem modelLogFactor (u : Fin A → ℝ) (data : Weak.SampleLog (Fin A × ℝ) n) :
    modelLogRatio u n data = ∏ i, armLikelihood (u i) ((splitLogEquiv A n data).1) ((splitLogEquiv A n data).2) i := by
  unfold modelLogRatio
  rw [sampleLogEquivWeight]
  exact regroupLikelihood (fun t => (sampleLogEquiv n data t).1) (fun t => (sampleLogEquiv n data t).2) u

def atomLikelihood {V : Type*} (locations : Fin A → V → ℝ) (log : Fin n → Fin A) (data : Fin n → ℝ) : Fin A → V → ℝ :=
  fun i v => armLikelihood (locations i v) log data i

theorem finiteLatentLikelihoodFactor {V : Type*} (locations : Fin A → V → ℝ) (latent : Fin A → V)
    (data : Weak.SampleLog (Fin A × ℝ) n) :
    modelLogRatio (fun i => locations i (latent i)) n data =
      productWeight (atomLikelihood locations (splitLogEquiv A n data).1 (splitLogEquiv A n data).2) latent := by
  exact modelLogFactor _ _

theorem actualPosteriorFactorization {V : Type*} [Fintype V] (prior : Fin A → V → ℝ)
    (locations : Fin A → V → ℝ) (data : Weak.SampleLog (Fin A × ℝ) n) :
    Hard.posterior (productWeight prior) (fun latent => modelLogRatio (fun i => locations i (latent i)) n data) =
      productWeight (fun i => Hard.posterior (prior i)
        (atomLikelihood locations (splitLogEquiv A n data).1 (splitLogEquiv A n data).2 i)) := by
  have heq : (fun latent => modelLogRatio (fun i => locations i (latent i)) n data) =
      productWeight (atomLikelihood locations (splitLogEquiv A n data).1 (splitLogEquiv A n data).2) := by
    funext latent
    exact finiteLatentLikelihoodFactor locations latent data
  rw [heq, posteriorFactorization]

theorem untranslateLog (base : Fin A → ℝ) (data : Weak.SampleLog (Fin A × ℝ) n) :
    mapSampleLog (translateDraw (fun i => -base i)) n (mapSampleLog (translateDraw base) n data) = data := by
  induction n with
  | zero => cases data; rfl
  | succ n ih =>
    change (translateDraw (fun i => -base i) (translateDraw base data.1),
      mapSampleLog (translateDraw (fun i => -base i)) n (mapSampleLog (translateDraw base) n data.2)) = data
    rw [ih data.2]
    have hFirst : translateDraw (fun i => -base i) (translateDraw base data.1) = data.1 := by
      rcases data.1 with ⟨i, y⟩
      simp [translateDraw]
    rw [hFirst]
    rfl

def relativeLogRatio (base u : Fin A → ℝ) (data : Weak.SampleLog (Fin A × ℝ) n) : ℝ :=
  modelLogRatio u n (mapSampleLog (translateDraw (fun i => -base i)) n data)

theorem relativeLogRatioMeasurable (base u : Fin A → ℝ) : Measurable (relativeLogRatio (n := n) base u) :=
  (logRatioMeasurable (drawRatio u) (drawRatioMeasurable u) n).comp
    (mapSampleLogMeasurable _ (translateDrawMeasurable _ (measurable_of_finite _)) n)

theorem relativeLogDensityEvent (G : GaussianLogger (Fin A)) (base u : Fin A → ℝ)
    (s : Set (Weak.SampleLog (Fin A × ℝ) n)) (hs : MeasurableSet s) :
    (modelLog G (fun i => base i + u i) n).real s =
      ∫ data in s, relativeLogRatio base u data ∂modelLog G base n := by
  let transform := mapSampleLog (translateDraw base) n
  have hMeas : Measurable transform := mapSampleLogMeasurable _ (translateDrawMeasurable base (measurable_of_finite base)) n
  have hShift := translatedModelLog G base u n
  have hRef := translatedModelReferenceLog G base n
  change (modelLog G u n).map transform = _ at hShift
  change (modelReferenceLog G n).map transform = _ at hRef
  rw [← hShift, measureReal_def, Measure.map_apply hMeas hs, ← measureReal_def,
    modelLogDensityEvent G u n _ (hMeas hs), ← hRef]
  rw [setIntegral_map hs (relativeLogRatioMeasurable base u).aestronglyMeasurable hMeas.aemeasurable]
  apply integral_congr_ae
  apply ae_of_all
  intro data
  unfold relativeLogRatio transform
  dsimp only
  rw [untranslateLog]

theorem relativeLogRatioPositive (base u : Fin A → ℝ) (data : Weak.SampleLog (Fin A × ℝ) n) :
    0 < relativeLogRatio base u data := by
  unfold relativeLogRatio
  rw [modelLogFactor]
  exact Finset.prod_pos (fun _ _ => Real.exp_pos _)

theorem relativeLogRatioInt (G : GaussianLogger (Fin A)) (base u : Fin A → ℝ) :
    Integrable (relativeLogRatio (n := n) base u) (modelLog G base n) := by
  let transform := mapSampleLog (translateDraw base) n
  have hMeas : Measurable transform := mapSampleLogMeasurable _ (translateDrawMeasurable base (measurable_of_finite base)) n
  have hRef := translatedModelReferenceLog G base n
  change (modelReferenceLog G n).map transform = _ at hRef
  rw [← hRef, integrable_map_measure (relativeLogRatioMeasurable base u).aestronglyMeasurable hMeas.aemeasurable]
  have hEq : relativeLogRatio base u ∘ transform = modelLogRatio u n := by
    funext data
    change modelLogRatio u n (mapSampleLog (translateDraw (fun i => -base i)) n
      (mapSampleLog (translateDraw base) n data)) = modelLogRatio u n data
    rw [untranslateLog]
  rw [hEq]
  exact modelLogRatioInt G u n

theorem relativeLogRatioNorm (G : GaussianLogger (Fin A)) (base u : Fin A → ℝ) :
    (∫ data, relativeLogRatio base u data ∂modelLog G base n) = 1 := by
  have h := relativeLogDensityEvent G base u (Set.univ : Set (Weak.SampleLog (Fin A × ℝ) n)) MeasurableSet.univ
  rw [measureReal_univ_eq_one, setIntegral_univ] at h
  exact h.symm

theorem actualRelativePosteriorFactorization {V : Type*} [Fintype V] (base : Fin A → ℝ)
    (prior : Fin A → V → ℝ) (locations : Fin A → V → ℝ) (data : Weak.SampleLog (Fin A × ℝ) n) :
    Hard.posterior (productWeight prior) (fun latent => relativeLogRatio base (fun i => locations i (latent i)) data) =
      productWeight (fun i => Hard.posterior (prior i)
        (atomLikelihood locations (splitLogEquiv A n (mapSampleLog (translateDraw (fun i => -base i)) n data)).1
          (splitLogEquiv A n (mapSampleLog (translateDraw (fun i => -base i)) n data)).2 i)) :=
  actualPosteriorFactorization prior locations _

end
end FrontierRL.Offline.FullLaw
namespace FrontierRL.Offline.FullLaw

open MeasureTheory Set Finset
open scoped BigOperators
open Transfer Telescope Likelihood PosteriorBridge

noncomputable section

variable {A n : ℕ}

def eventSection (event : Set (FlatLog A n)) (log : Fin n → Fin A) : Set ((i : Fin A) → ArmData log i) :=
  (armRewardEquiv log).symm ⁻¹' (Prod.mk log ⁻¹' event)

theorem eventSectionMeasurable (event : Set (FlatLog A n)) (he : MeasurableSet event) (log : Fin n → Fin A) :
    MeasurableSet (eventSection event log) := (armRewardEquiv log).symm.measurable (measurable_prodMk_left he)

def flatReference {A : ℕ} (G : GaussianLogger (Fin A)) (n : ℕ) : Measure (FlatLog A n) :=
  (Event.actionSequenceLaw G.p).prod (Event.noiseLaw (modelNoise G) n)

instance flatReferenceProbability (G : GaussianLogger (Fin A)) (n : ℕ) : IsProbabilityMeasure (flatReference G n) := by
  letI := Event.actionSequenceProbability (n := n) G.p G.pNonneg G.pNorm
  unfold flatReference
  infer_instance

theorem finiteActionIntegral (G : GaussianLogger (Fin A)) (f : (Fin n → Fin A) → ℝ) :
    (∫ log, f log ∂Event.actionSequenceLaw G.p) = ∑ log, logMass G.p log * f log := by
  letI := Event.actionSequenceProbability (n := n) G.p G.pNonneg G.pNorm
  have hf : Integrable f (Event.actionSequenceLaw G.p) := by
    rw [← integrableOn_univ]
    exact IntegrableOn.of_finite Set.finite_univ
  rw [integral_countable' hf, tsum_fintype]
  apply Finset.sum_congr rfl
  intro log _
  rw [smul_eq_mul, measureReal_def, Event.actionSequenceSingleton, ENNReal.toReal_ofReal (logMass_nonneg G.p G.pNonneg log)]

theorem conditionalReferenceIntegral (G : GaussianLogger (Fin A)) (f : FlatLog A n → ℝ)
    (event : Set (FlatLog A n)) (hf : Integrable f (flatReference G n)) (he : MeasurableSet event) :
    (∫ x in event, f x ∂flatReference G n) = ∑ log, logMass G.p log *
      (∫ grouped in eventSection event log, f (log, (armRewardEquiv log).symm grouped) ∂Measure.pi (armMeasure G log)) := by
  letI := Event.actionSequenceProbability (n := n) G.p G.pNonneg G.pNorm
  have hInd : Integrable (event.indicator f) (flatReference G n) := hf.indicator he
  have hFiber (log : Fin n → Fin A) :
      (∫ data, event.indicator f (log, data) ∂Event.noiseLaw (modelNoise G) n) =
      ∫ data in Prod.mk log ⁻¹' event, f (log, data) ∂Event.noiseLaw (modelNoise G) n := by
    have hEq : (fun data => event.indicator f (log, data)) = (Prod.mk log ⁻¹' event).indicator (fun data => f (log, data)) := by
      funext data
      by_cases h : (log, data) ∈ event <;> simp [Set.indicator, h]
    rw [hEq, integral_indicator (measurable_prodMk_left he)]
  rw [← integral_indicator he]
  change (∫ x, event.indicator f x ∂(Event.actionSequenceLaw G.p).prod (Event.noiseLaw (modelNoise G) n)) = _
  rw [integral_prod _ hInd]
  simp_rw [hFiber]
  rw [finiteActionIntegral]
  apply Finset.sum_congr rfl
  intro log _
  congr 1
  exact ((ungroupPreserving G log).setIntegral_preimage_emb (armRewardEquiv log).symm.measurableEmbedding
    (fun data => f (log, data)) (Prod.mk log ⁻¹' event)).symm

def flatDensity (u : Fin A → ℝ) (pair : FlatLog A n) : ℝ := ∏ i, armLikelihood (u i) pair.1 pair.2 i

theorem flatDensityIntegrable (G : GaussianLogger (Fin A)) (u : Fin A → ℝ) :
    Integrable (flatDensity (n := n) u) (flatReference G n) := by
  have hSplit := splitReferenceLaw (n := n) G
  have hComp : Integrable (flatDensity u ∘ splitLogEquiv A n) (modelReferenceLog G n) := by
    have hEq : (flatDensity u ∘ splitLogEquiv A n) = modelLogRatio u n := by
      funext data
      exact (modelLogFactor u data).symm
    rw [hEq]
    exact modelLogRatioInt G u n
  exact (hSplit.integrable_comp_emb (splitLogEquiv A n).measurableEmbedding).mp hComp

theorem flatShiftDensityEvent (G : GaussianLogger (Fin A)) (u : Fin A → ℝ)
    (event : Set (FlatLog A n)) (he : MeasurableSet event) :
    (Event.dataLaw G.p u (modelNoise G)).real event =
      ∫ data in event, flatDensity u data ∂flatReference G n := by
  rw [← splitModelLogLaw G u, measureReal_def, Measure.map_apply (splitLogEquiv A n).measurable he, ← measureReal_def,
    modelLogDensityEvent G u n _ ((splitLogEquiv A n).measurable he)]
  calc
    _ = ∫ data in (splitLogEquiv A n) ⁻¹' event, flatDensity u (splitLogEquiv A n data) ∂modelReferenceLog G n := by
      apply integral_congr_ae
      apply ae_of_all
      intro data
      exact modelLogFactor u data
    _ = _ := (splitReferenceLaw (n := n) G).setIntegral_preimage_emb (splitLogEquiv A n).measurableEmbedding _ _

def conditionalDensity (u : Fin A → ℝ) (log : Fin n → Fin A) (grouped : (i : Fin A) → ArmData log i) : ℝ :=
  ∏ i, likelihood (loggedCount i log : ℝ) (u i) (armStatistic log i) (grouped i)

theorem conditionalDensityEq (u : Fin A → ℝ) (log : Fin n → Fin A) (grouped : (i : Fin A) → ArmData log i) :
    flatDensity u (log, (armRewardEquiv log).symm grouped) = conditionalDensity u log grouped := by
  unfold flatDensity conditionalDensity armLikelihood
  apply Finset.prod_congr rfl
  intro i _
  have hsum := groupedSum log ((armRewardEquiv log).symm grouped) i
  rw [MeasurableEquiv.apply_symm_apply] at hsum
  simp [likelihood, hsum]

theorem conditionalDensityInt (G : GaussianLogger (Fin A)) (u : Fin A → ℝ) (log : Fin n → Fin A) :
    Integrable (conditionalDensity u log) (Measure.pi (armMeasure G log)) := by
  unfold conditionalDensity
  exact Telescope.finite_integrable (armMeasure G log)
    (fun i => likelihood (loggedCount i log : ℝ) (u i) (armStatistic log i))
    (fun i => likelihood_integrable (armMeasure G log i) _ _ _ (armMGF G log i))

theorem fixedShiftConditionalEvent (G : GaussianLogger (Fin A)) (u : Fin A → ℝ)
    (event : Set (FlatLog A n)) (he : MeasurableSet event) :
    (Event.dataLaw G.p u (modelNoise G)).real event =
      jointEventMass Finset.univ (logMass G.p) (fun log => Measure.pi (armMeasure G log))
        (conditionalDensity u) (eventSection event) := by
  rw [flatShiftDensityEvent G u event he,
    conditionalReferenceIntegral G (flatDensity u) event (flatDensityIntegrable G u) he]
  unfold jointEventMass
  apply Finset.sum_congr rfl
  intro log _
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro grouped
  exact conditionalDensityEq u log grouped

section Prior

variable {V : Type*} [Fintype V]

def rawPriorLaw (G : GaussianLogger (Fin A)) (prior location : Fin A → V → ℝ) (n : ℕ) : Measure (Weak.SampleLog (Fin A × ℝ) n) :=
  finiteMeasureMixture (productWeight prior) (fun x => modelLog G (fun i => location i (x i)) n)

def flatPriorLaw (G : GaussianLogger (Fin A)) (prior location : Fin A → V → ℝ) (n : ℕ) : Measure (FlatLog A n) :=
  finiteMeasureMixture (productWeight prior) (fun x => Event.dataLaw G.p (fun i => location i (x i)) (modelNoise G))

theorem rawPriorProbability (G : GaussianLogger (Fin A)) (prior location : Fin A → V → ℝ) (n : ℕ)
    (hp : ∀ i v, 0 ≤ prior i v) (hn : ∀ i, ∑ v, prior i v = 1) :
    IsProbabilityMeasure (rawPriorLaw G prior location n) :=
  finiteMixtureProbability (productWeight prior) _ (productWeight_nonneg prior hp) (productWeight_total prior hn)

theorem splitPriorLaw (G : GaussianLogger (Fin A)) (prior location : Fin A → V → ℝ) (n : ℕ) :
    (rawPriorLaw G prior location n).map (splitLogEquiv A n) = flatPriorLaw G prior location n := by
  unfold rawPriorLaw flatPriorLaw
  rw [mapFiniteMixture _ _ _ (splitLogEquiv A n).measurable]
  congr 1
  funext latent
  exact splitModelLogLaw G _

def conditionalPriorDensity (prior location : Fin A → V → ℝ) (log : Fin n → Fin A)
    (grouped : (i : Fin A) → ArmData log i) : ℝ :=
  ∏ i, difference Finset.univ (prior i) (location i) (loggedCount i log : ℝ) (armStatistic log i) (grouped i)

theorem priorDensityExpansion (prior location : Fin A → V → ℝ) (log : Fin n → Fin A)
    (grouped : (i : Fin A) → ArmData log i) :
    (∑ latent : Fin A → V, productWeight prior latent * conditionalDensity (fun i => location i (latent i)) log grouped) =
      conditionalPriorDensity prior location log grouped := by
  unfold conditionalPriorDensity conditionalDensity productWeight difference
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro latent _
  rw [Finset.prod_mul_distrib]

theorem flatPriorConditionalEvent (G : GaussianLogger (Fin A)) (prior location : Fin A → V → ℝ)
    (hp : ∀ i v, 0 ≤ prior i v) (event : Set (FlatLog A n)) (he : MeasurableSet event) :
    (flatPriorLaw G prior location n).real event =
      jointEventMass Finset.univ (logMass G.p) (fun log => Measure.pi (armMeasure G log))
        (conditionalPriorDensity prior location) (eventSection event) := by
  letI : ∀ latent : Fin A → V, IsProbabilityMeasure (Event.dataLaw (n := n) G.p (fun i => location i (latent i)) (modelNoise G)) :=
    fun latent => Event.checkedActualDataProbability G.p _ (modelNoise G) G.pNonneg G.pNorm
  unfold flatPriorLaw
  rw [finiteMixtureEventMass _ _ (productWeight_nonneg prior hp)]
  simp_rw [fixedShiftConditionalEvent G _ event he]
  unfold jointEventMass
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro log _
  have hFactor : (∑ latent : Fin A → V, productWeight prior latent * logMass G.p log *
        (∫ grouped in eventSection event log, conditionalDensity (fun i => location i (latent i)) log grouped ∂Measure.pi (armMeasure G log))) =
      logMass G.p log * ∑ latent : Fin A → V, productWeight prior latent *
        (∫ grouped in eventSection event log, conditionalDensity (fun i => location i (latent i)) log grouped ∂Measure.pi (armMeasure G log)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro latent _
    ring
  rw [hFactor]
  congr 1
  calc
    _ = ∑ latent : Fin A → V, ∫ grouped in eventSection event log,
      productWeight prior latent * conditionalDensity (fun i => location i (latent i)) log grouped ∂Measure.pi (armMeasure G log) := by
      apply Finset.sum_congr rfl
      intro latent _
      rw [integral_const_mul]
    _ = ∫ grouped in eventSection event log, ∑ latent : Fin A → V,
      productWeight prior latent * conditionalDensity (fun i => location i (latent i)) log grouped ∂Measure.pi (armMeasure G log) := by
      rw [integral_finset_sum Finset.univ]
      intro latent _
      exact ((conditionalDensityInt G (fun i => location i (latent i)) log).integrableOn).const_mul _
    _ = _ := by simp_rw [priorDensityExpansion]

end Prior
end
end FrontierRL.Offline.FullLaw
namespace FrontierRL.Offline.FullLaw

open MeasureTheory Set Finset
open scoped BigOperators
open Transfer Telescope Likelihood PosteriorBridge ModerateBridge

noncomputable section

variable {A n : ℕ} {V : Type} [Fintype V]

theorem rawPriorEventViaSplit (G : GaussianLogger (Fin A)) (prior location : Fin A → V → ℝ)
    (event : Set (Weak.SampleLog (Fin A × ℝ) n)) (he : MeasurableSet event) :
    (rawPriorLaw G prior location n).real event =
      (flatPriorLaw G prior location n).real ((splitLogEquiv A n).symm ⁻¹' event) := by
  have hPre : (splitLogEquiv A n) ⁻¹' ((splitLogEquiv A n).symm ⁻¹' event) = event := by
    ext x
    simp
  rw [← splitPriorLaw G prior location n, measureReal_def, measureReal_def,
    Measure.map_apply (splitLogEquiv A n).measurable ((splitLogEquiv A n).symm.measurable he), hPre]

theorem rawPriorConditionalEvent (G : GaussianLogger (Fin A)) (prior location : Fin A → V → ℝ)
    (hp : ∀ i v, 0 ≤ prior i v) (event : Set (Weak.SampleLog (Fin A × ℝ) n)) (he : MeasurableSet event) :
    (rawPriorLaw G prior location n).real event =
      jointEventMass Finset.univ (logMass G.p) (fun log => Measure.pi (armMeasure G log))
        (conditionalPriorDensity prior location) (eventSection ((splitLogEquiv A n).symm ⁻¹' event)) := by
  rw [rawPriorEventViaSplit G prior location event he]
  exact flatPriorConditionalEvent G prior location hp _ ((splitLogEquiv A n).symm.measurable he)

theorem actualModerateDataTV (G : GaussianLogger (Fin A)) (first second location : Fin A → V → ℝ)
    (w : Fin A → ℝ) (L : ℝ) (d : ℕ) (active : Finset (Fin A))
    (hL : 5 ≤ L) (hd : 4 * L ≤ (d : ℝ)) (hA : (A : ℝ) ≤ Real.exp L / 200)
    (hw : ∀ i ∈ active, 1 ≤ w i ∧ (n : ℝ) * G.p i ≤ 2 * w i ^ 2)
    (hpos : ∀ i v, 0 ≤ first i v ∧ 0 ≤ second i v)
    (hnorm : ∀ i, (∑ v, first i v) = 1 ∧ (∑ v, second i v) = 1)
    (hsupp : ∀ i ∈ active, ∀ v, |location i v| ≤ moderateRadius (w i) L)
    (hmatch : ∀ i ∈ active, ∀ j ≤ d, moment Finset.univ (first i) (location i) j =
      moment Finset.univ (second i) (location i) j)
    (hcommon : ∀ i ∉ active, first i = second i) :
    Weak.eventDistance (rawPriorLaw G first location n) (rawPriorLaw G second location n) (1 / 1000) := by
  intro event he
  rw [rawPriorConditionalEvent G first location (fun i v => (hpos i v).1) event he,
    rawPriorConditionalEvent G second location (fun i v => (hpos i v).2) event he]
  have hTV := checkedModerateLogMixtureTV (armMeasure G) armStatistic G.p w L d active Finset.univ
    first second location G.pNonneg G.pNorm hL hw (armMGF G) (fun i v _ => hpos i v) hnorm
    (fun i hi v _ => hsupp i hi v) hmatch hcommon
    (eventSection ((splitLogEquiv A n).symm ⁻¹' event))
    (eventSectionMeasurable _ ((splitLogEquiv A n).symm.measurable he))
  exact hTV.trans (moderate_total_bound A d L hL hd hA).le

theorem actualModerateFamilyTV (G : GaussianLogger (Fin A)) (d : ℕ) (r L : ℝ) (w : Fin A → ℝ)
    (active : Finset (Fin A)) (family : Fin A → Pair)
    (hL : 5 ≤ L) (hd : 4 * L ≤ (d : ℝ)) (hA : (A : ℝ) ≤ Real.exp L / 200)
    (hw : ∀ i ∈ active, 1 ≤ w i ∧ (n : ℝ) * G.p i ≤ 2 * w i ^ 2)
    (hnorm : ∀ i, Normalized d (family i)) (hactive : ∀ i ∈ active, ArmWitness d r (w i) L (family i))
    (hcommon : ∀ i ∉ active, (family i).first = (family i).second) :
    Weak.eventDistance (rawPriorLaw G (moderatePrior d family Pair.first) (fun i (j : Fin (d+2)) => (family i).location j.val) n)
      (rawPriorLaw G (moderatePrior d family Pair.second) (fun i (j : Fin (d+2)) => (family i).location j.val) n) (1 / 1000) := by
  have h := moderatePriorNormalized d family hnorm
  apply actualModerateDataTV G _ _ _ w L d active hL hd hA hw
    (fun i v => ⟨h.1 i v, h.2.2.1 i v⟩) (fun i => ⟨h.2.1 i, h.2.2.2 i⟩)
  · intro i hi v
    exact (hactive i hi).support v.val (Finset.mem_range.mpr v.isLt)
  · intro i hi j hj
    unfold moment moderatePrior
    rw [sum_atoms d (fun v => (family i).first v * (family i).location v ^ j),
      sum_atoms d (fun v => (family i).second v * (family i).location v ^ j)]
    exact (hactive i hi).matching j hj
  · intro i hi
    unfold moderatePrior
    rw [hcommon i hi]

end
end FrontierRL.Offline.FullLaw
namespace FrontierRL.Offline.FullLaw

open MeasureTheory Set Finset
open scoped BigOperators
open Transfer Telescope Likelihood PosteriorBridge Hard

noncomputable section

section PriorConditioning

variable {X B C : Type*} [MeasurableSpace X] [Fintype B] [Fintype C]

theorem finiteMixtureFlatten (m : B → ℝ) (q : C → ℝ) (law : B → C → Measure X)
    (hm : ∀ b, 0 ≤ m b) :
    finiteMeasureMixture m (fun b => finiteMeasureMixture q (law b)) =
      finiteMeasureMixture (fun bc : B × C => m bc.1 * q bc.2) (fun bc => law bc.1 bc.2) := by
  unfold finiteMeasureMixture
  rw [Fintype.sum_prod_type' (fun b c => ENNReal.ofReal (m b * q c) • law b c)]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [ENNReal.ofReal_mul (hm b), ← smul_smul]

omit [Fintype C] in theorem finitePriorConditioningDistance (mass : B → ℝ) (law : B → Measure X)
    [∀ b, IsProbabilityMeasure (law b)] (good : B → Prop) [DecidablePred good]
    (hm : ∀ b, 0 ≤ mass b) (hn : ∑ b, mass b = 1) (hPositive : 0 < restrictionMass mass good) :
    Weak.eventDistance (finiteMeasureMixture (conditionMass mass good) law) (finiteMeasureMixture mass law)
      (1 - restrictionMass mass good) := by
  intro s _
  let value : B → ℝ := fun b => (law b).real s
  let keep := restrictionMass mass good
  have hKeepPos : 0 < keep := hPositive
  let keptValue := expectation mass (fun b => if good b then value b else 0)
  let removedValue := expectation mass (fun b => if good b then 0 else value b)
  have hValue (b : B) : 0 ≤ value b ∧ value b ≤ 1 := by
    refine ⟨measureReal_nonneg, ?_⟩
    simpa [value] using (measureReal_mono (μ := law b) (Set.subset_univ s))
  have hKeepOne : keep ≤ 1 := by
    calc
      _ ≤ expectation mass (fun _ => (1 : ℝ)) := by
        apply expectationMono mass _ _ hm
        intro b
        by_cases hb : good b <;> simp [hb]
      _ = _ := by simp [expectation, hn]
  have hRemovedMass : expectation mass (fun b => if good b then 0 else (1 : ℝ)) = 1 - keep := by
    have hEq : (fun b => (if good b then (1 : ℝ) else 0) + (if good b then 0 else 1)) = fun _ => 1 := by
      funext b
      by_cases hb : good b <;> simp [hb]
    have hPart := expectationAdd mass (fun b => if good b then 1 else 0) (fun b => if good b then 0 else 1)
    rw [hEq, show expectation mass (fun _ => 1) = 1 by simp [expectation, hn]] at hPart
    change 1 = keep + expectation mass (fun b => if good b then 0 else 1) at hPart
    linarith
  have hKept : 0 ≤ keptValue ∧ keptValue ≤ keep := by
    constructor
    · apply expectationNonneg mass _ hm
      intro b
      by_cases hb : good b <;> simp [hb, (hValue b).1]
    · apply expectationMono mass _ _ hm
      intro b
      by_cases hb : good b <;> simp [hb, (hValue b).2]
  have hRemoved : 0 ≤ removedValue ∧ removedValue ≤ 1 - keep := by
    constructor
    · apply expectationNonneg mass _ hm
      intro b
      by_cases hb : good b <;> simp [hb, (hValue b).1]
    · rw [← hRemovedMass]
      apply expectationMono mass _ _ hm
      intro b
      by_cases hb : good b <;> simp [hb, (hValue b).2]
  have hPartValue : expectation mass value = keptValue + removedValue := by
    have hEq : (fun b => (if good b then value b else 0) + (if good b then 0 else value b)) = value := by
      funext b
      by_cases hb : good b <;> simp [hb]
    have hPart := expectationAdd mass (fun b => if good b then value b else 0) (fun b => if good b then 0 else value b)
    rw [hEq] at hPart
    exact hPart
  have hFracZero : 0 ≤ keptValue / keep := div_nonneg hKept.1 hPositive.le
  have hFracOne : keptValue / keep ≤ 1 := (div_le_iff₀ hPositive).mpr (by simpa only [one_mul] using hKept.2)
  rw [finiteMixtureEventMass _ _ (conditionMass_normalized mass good hm hPositive).1,
    finiteMixtureEventMass _ _ hm]
  change |expectation (conditionMass mass good) value - expectation mass value| ≤ 1 - keep
  rw [expectation_conditionMass, hPartValue]
  change |keptValue / keep - (keptValue + removedValue)| ≤ 1 - keep
  have hDiff : keptValue / keep - (keptValue + removedValue) = keptValue / keep * (1 - keep) - removedValue := by
    field_simp [hKeepPos.ne']
    ring
  have hprod0 : 0 ≤ keptValue / keep * (1 - keep) := mul_nonneg hFracZero (by linarith)
  have hprod1 : keptValue / keep * (1 - keep) ≤ 1 - keep := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hFracOne (sub_nonneg.mpr hKeepOne)
  rw [hDiff]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end PriorConditioning

section Chain

variable {A n : ℕ} {V : Type} [Fintype V]

def zeroMass (first : Fin A → V → ℝ) (q : Fin A → ℝ) (x : (Fin A → V) × (Fin A → Bool)) : ℝ :=
  productWeight first x.1 * Weak.maskMass q x.2

def zeroLocation (location : Fin A → V → ℝ) (a : Fin A → ℝ)
    (x : (Fin A → V) × (Fin A → Bool)) (i : Fin A) : ℝ :=
  location i (x.1 i) + Weak.negativeShift (a i) (x.2 i)

def oneLocation (location : Fin A → V → ℝ) (weak : Finset (Fin A)) (rho : ℝ)
    (x : Fin A → V) (i : Fin A) : ℝ := location i (x i) + if i ∈ weak then rho else 0

def nominalBadCount (nominal : ℝ) (loc : Fin A → ℝ) : ℕ :=
  ∑ i, if loc i < nominal then 1 else 0

def zeroKeep (location : Fin A → V → ℝ) (a : Fin A → ℝ) (K : ℕ)
    (x : (Fin A → V) × (Fin A → Bool)) : Prop := nominalBadCount 0 (zeroLocation location a x) ≤ K

def oneKeep (location : Fin A → V → ℝ) (weak : Finset (Fin A)) (rho : ℝ) (K : ℕ) (x : Fin A → V) : Prop :=
  nominalBadCount rho (oneLocation location weak rho x) ≤ K

instance zeroKeepDecidable (location : Fin A → V → ℝ) (a : Fin A → ℝ) (K : ℕ) :
    DecidablePred (zeroKeep location a K) := fun x => inferInstanceAs (Decidable (nominalBadCount 0 (zeroLocation location a x) ≤ K))

instance oneKeepDecidable (location : Fin A → V → ℝ) (weak : Finset (Fin A)) (rho : ℝ) (K : ℕ) :
    DecidablePred (oneKeep location weak rho K) := fun x => inferInstanceAs (Decidable (nominalBadCount rho (oneLocation location weak rho x) ≤ K))

omit [Fintype V] in theorem zeroMassNonneg (first : Fin A → V → ℝ) (q : Fin A → ℝ)
    (hfirst : ∀ i v, 0 ≤ first i v) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : ∀ x, 0 ≤ zeroMass first q x := by
  intro x
  exact mul_nonneg (productWeight_nonneg first hfirst x.1) (Weak.maskMassNonneg q x.2 hq)

theorem zeroMassNorm (first : Fin A → V → ℝ) (q : Fin A → ℝ) (hfirst : ∀ i, ∑ v, first i v = 1) :
    ∑ x, zeroMass first q x = 1 := by
  unfold zeroMass
  rw [Fintype.sum_prod_type' (fun b c => productWeight first b * Weak.maskMass q c)]
  simp_rw [← Finset.mul_sum, Weak.maskMassNormalization q, mul_one]
  exact productWeight_total first hfirst

def zeroLaw (G : GaussianLogger (Fin A)) (first location : Fin A → V → ℝ) (q a : Fin A → ℝ) (n : ℕ) :
    Measure (Weak.SampleLog (Fin A × ℝ) n) :=
  finiteMeasureMixture (zeroMass first q) (fun x => modelLog G (zeroLocation location a x) n)

def oneLaw (G : GaussianLogger (Fin A)) (second location : Fin A → V → ℝ) (weak : Finset (Fin A)) (rho : ℝ) (n : ℕ) :
    Measure (Weak.SampleLog (Fin A × ℝ) n) :=
  finiteMeasureMixture (productWeight second) (fun x => modelLog G (oneLocation location weak rho x) n)

def conditionedZeroLaw (G : GaussianLogger (Fin A)) (first location : Fin A → V → ℝ) (q a : Fin A → ℝ) (K n : ℕ) :
    Measure (Weak.SampleLog (Fin A × ℝ) n) :=
  finiteMeasureMixture (conditionMass (zeroMass first q) (zeroKeep location a K))
    (fun x => modelLog G (zeroLocation location a x) n)

def conditionedOneLaw (G : GaussianLogger (Fin A)) (second location : Fin A → V → ℝ) (weak : Finset (Fin A))
    (rho : ℝ) (K n : ℕ) : Measure (Weak.SampleLog (Fin A × ℝ) n) :=
  finiteMeasureMixture (conditionMass (productWeight second) (oneKeep location weak rho K))
    (fun x => modelLog G (oneLocation location weak rho x) n)

theorem zeroLawComparison (G : GaussianLogger (Fin A)) (first location : Fin A → V → ℝ)
    (q a : Fin A → ℝ) (n : ℕ) (hfirst : ∀ i v, 0 ≤ first i v) (hfirstNorm : ∀ i, ∑ v, first i v = 1)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (ha : ∀ i, (a i) ^ 2 ≤ 1 / 2)
    (hza : ∀ i, ((n : ℝ) * G.p i) * (a i) ^ 2 ≤ 1 / 4) (hSmall : Weak.exposure G.p q a n ≤ 1 / 8) :
    Weak.eventDistance (zeroLaw G first location q a n) (rawPriorLaw G first location n) (Real.sqrt (2 * Weak.exposure G.p q a n)) := by
  have hZero := weakMixtureCommonBaseline G (fun x i => location i (x i)) (productWeight first) q a n
    (productWeight_nonneg first hfirst) (productWeight_total first hfirstNorm) hq ha hza hSmall
  have hEq : finiteMeasureMixture (productWeight first) (fun x => modelMaskBaselineLaw G (fun i => location i (x i)) q a n) =
      zeroLaw G first location q a n :=
    finiteMixtureFlatten (productWeight first) (Weak.maskMass q) (fun x b => modelLog G (fun i => location i (x i) + Weak.negativeShift (a i) (b i)) n)
      (productWeight_nonneg first hfirst)
  rw [hEq] at hZero
  exact hZero

theorem oneLawComparison (G : GaussianLogger (Fin A)) (second location : Fin A → V → ℝ)
    (weak : Finset (Fin A)) (rho : ℝ) (n : ℕ) (hsecond : ∀ i v, 0 ≤ second i v) (hsecondNorm : ∀ i, ∑ v, second i v = 1)
    (hrho : rho ^ 2 ≤ 1 / 2) (hSmall : rho ^ 2 * ∑ i ∈ weak, (n : ℝ) * G.p i ≤ 1 / 8) :
    Weak.eventDistance (oneLaw G second location weak rho n) (rawPriorLaw G second location n)
      (Real.sqrt (rho ^ 2 * ∑ i ∈ weak, (n : ℝ) * G.p i)) := by
  unfold oneLaw rawPriorLaw oneLocation
  exact weakDeterministicCommonBaseline G (fun x : Fin A → V => fun i => location i (x i)) (productWeight second) weak rho n
    (productWeight_nonneg second hsecond) (productWeight_total second hsecondNorm) hrho hSmall

theorem checkedActualConditionedTV (G : GaussianLogger (Fin A)) (first second location : Fin A → V → ℝ)
    (q a w : Fin A → ℝ) (weak active : Finset (Fin A)) (r L rho : ℝ) (K d : ℕ)
    (hL : 5 ≤ L) (hr : 0 < r) (hrhoEq : rho = r / (10000000000 * L ^ 3)) (hrhoSmall : rho ^ 2 ≤ 1 / 2)
    (hd : 4 * L ≤ (d : ℝ)) (hA : (A : ℝ) ≤ Real.exp L / 200)
    (hw : ∀ i ∈ active, 1 ≤ w i ∧ (n : ℝ) * G.p i ≤ 2 * w i ^ 2)
    (hpos : ∀ i v, 0 ≤ first i v ∧ 0 ≤ second i v)
    (hnorm : ∀ i, (∑ v, first i v) = 1 ∧ (∑ v, second i v) = 1)
    (hsupp : ∀ i ∈ active, ∀ v, |location i v| ≤ moderateRadius (w i) L)
    (hmatch : ∀ i ∈ active, ∀ j ≤ d, moment Finset.univ (first i) (location i) j =
      moment Finset.univ (second i) (location i) j)
    (hcommon : ∀ i ∉ active, first i = second i)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (ha : ∀ i, (a i) ^ 2 ≤ 1 / 2)
    (hza : ∀ i, ((n : ℝ) * G.p i) * (a i) ^ 2 ≤ 1 / 4)
    (hqa : ∀ i, q i * a i = if i ∈ weak then rho else 0)
    (hExposure : ∑ i ∈ weak, (n : ℝ) * G.p i ≤ (8 * L + 1) / r ^ 2)
    (hKeepZero : 1 - restrictionMass (zeroMass first q) (zeroKeep location a K) ≤ 2 / 1000)
    (hKeepOne : 1 - restrictionMass (productWeight second) (oneKeep location weak rho K) ≤ 1 / 1000) :
    Weak.eventDistance (conditionedZeroLaw G first location q a K n)
      (conditionedOneLaw G second location weak rho K n) (1 / 10) := by
  let T := Weak.exposure G.p q a n
  have hEq : T = rho ^ 2 * ∑ i ∈ weak, (n : ℝ) * G.p i := Weak.exposureWeakSupport G.p q a n weak rho hqa
  have hT : 0 ≤ T := by
    rw [hEq]
    apply mul_nonneg (sq_nonneg _)
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (G.pNonneg i)
  have hTSmall : T ≤ 1 / 100000000000000000000 := by
    rw [hEq, hrhoEq]
    exact Weak.auditSmallExposure L r _ hL hr hExposure
  have hSmall : T ≤ 1 / 8 := by linarith
  have hSmallOne : rho ^ 2 * ∑ i ∈ weak, (n : ℝ) * G.p i ≤ 1 / 8 := by linarith
  have hZero := zeroLawComparison G first location q a n (fun i v => (hpos i v).1) (fun i => (hnorm i).1) hq ha hza hSmall
  have hOne := oneLawComparison G second location weak rho n (fun i v => (hpos i v).2) (fun i => (hnorm i).2) hrhoSmall hSmallOne
  rw [← hEq] at hOne
  have hMiddle := actualModerateDataTV G first second location w L d active hL hd hA hw hpos hnorm hsupp hmatch hcommon
  have hPositiveZero : 0 < restrictionMass (zeroMass first q) (zeroKeep location a K) := by linarith
  have hPositiveOne : 0 < restrictionMass (productWeight second) (oneKeep location weak rho K) := by linarith
  have hCondZero := finitePriorConditioningDistance (zeroMass first q) (fun x => modelLog G (zeroLocation location a x) n)
    (zeroKeep location a K) (zeroMassNonneg first q (fun i v => (hpos i v).1) hq)
    (zeroMassNorm first q (fun i => (hnorm i).1)) hPositiveZero
  have hCondOne := finitePriorConditioningDistance (productWeight second) (fun x => modelLog G (oneLocation location weak rho x) n)
    (oneKeep location weak rho K) (productWeight_nonneg second (fun i v => (hpos i v).2))
    (productWeight_total second (fun i => (hnorm i).2)) hPositiveOne
  exact Weak.auditCombinedDistance _ _ _ _ _ _ T _ _ _ hT hTSmall (by norm_num) hKeepZero hKeepOne
    hZero hMiddle hOne hCondZero hCondOne

end Chain
end
end FrontierRL.Offline.FullLaw
namespace FrontierRL.Offline.FullLaw

open MeasureTheory Set Finset
open scoped BigOperators
open Transfer Telescope Likelihood PosteriorBridge Hard

noncomputable section

variable {A : ℕ} {V : Type} [Fintype V]

def pairedLatentEquiv : ((Fin A → V) × (Fin A → Bool)) ≃ (Fin A → V × Bool) where
  toFun x i := (x.1 i, x.2 i)
  invFun x := (fun i => (x i).1, fun i => (x i).2)
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; funext i; exact Prod.eta _

def pairedPrior (first : Fin A → V → ℝ) (q : Fin A → ℝ) (i : Fin A) (v : V × Bool) : ℝ :=
  first i v.1 * Weak.bernoulliMass (q i) v.2

def pairedLocation (location : Fin A → V → ℝ) (a : Fin A → ℝ) (i : Fin A) (v : V × Bool) : ℝ :=
  location i v.1 + Weak.negativeShift (a i) v.2

theorem pairedPriorNormalized (first : Fin A → V → ℝ) (q : Fin A → ℝ)
    (hfirst : ∀ i v, 0 ≤ first i v) (hNorm : ∀ i, ∑ v, first i v = 1)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    (∀ i v, 0 ≤ pairedPrior first q i v) ∧ (∀ i, ∑ v, pairedPrior first q i v = 1) := by
  constructor
  · intro i v
    exact mul_nonneg (hfirst i v.1) (Weak.bernoulliNonneg _ _ (hq i).1 (hq i).2)
  · intro i
    unfold pairedPrior
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have hBernoulli : (∑ b : Bool, Weak.bernoulliMass (q i) b) = 1 := by
      simp [Fintype.univ_bool, Weak.bernoulliMass]
    rw [hBernoulli]
    simp only [mul_one, hNorm i]

omit [Fintype V] in theorem zeroMassProduct (first : Fin A → V → ℝ) (q : Fin A → ℝ) (x : (Fin A → V) × (Fin A → Bool)) :
    zeroMass first q x = productWeight (pairedPrior first q) (pairedLatentEquiv x) := by
  unfold zeroMass productWeight Weak.maskMass pairedPrior pairedLatentEquiv
  simp [Finset.prod_mul_distrib]

theorem zeroLawProduct (G : GaussianLogger (Fin A)) (first location : Fin A → V → ℝ) (q a : Fin A → ℝ) (n : ℕ) :
    zeroLaw G first location q a n = rawPriorLaw G (pairedPrior first q) (pairedLocation location a) n := by
  unfold zeroLaw rawPriorLaw finiteMeasureMixture
  apply Fintype.sum_equiv pairedLatentEquiv
  intro x
  rw [zeroMassProduct]
  rfl

theorem nominalBadCountGap (nominal : ℝ) (loc : Fin A → ℝ) :
    nominalBadCount nominal loc = ∑ i, if 0 < max 0 (nominal - loc i) then 1 else 0 := by
  unfold nominalBadCount
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : loc i < nominal
  · have hPositive : 0 < max 0 (nominal - loc i) := (sub_pos.mpr hi).trans_le (le_max_right _ _)
    simp [hi, hPositive]
  · have hZero : max 0 (nominal - loc i) = 0 := max_eq_left (sub_nonpos.mpr (le_of_not_gt hi))
    simp [hi, hZero]

omit [Fintype V] in theorem zeroKeepBudget (location : Fin A → V → ℝ) (a : Fin A → ℝ) (K : ℕ)
    (x : (Fin A → V) × (Fin A → Bool)) :
    zeroKeep location a K x ↔ budgetEvent (fun i v => max 0 (-pairedLocation location a i v)) K (pairedLatentEquiv x) := by
  unfold zeroKeep budgetEvent badCount coordinateGap
  rw [nominalBadCountGap]
  simp [zeroLocation, pairedLocation, pairedLatentEquiv]

omit [Fintype V] in theorem oneKeepBudget (location : Fin A → V → ℝ) (weak : Finset (Fin A)) (rho : ℝ) (K : ℕ) (x : Fin A → V) :
    oneKeep location weak rho K x ↔ budgetEvent (fun i v => max 0 (rho - (location i v + if i ∈ weak then rho else 0))) K x := by
  unfold oneKeep budgetEvent badCount coordinateGap
  rw [nominalBadCountGap]
  rfl

end
end FrontierRL.Offline.FullLaw

namespace FrontierRL.Offline

open scoped BigOperators
open MeasureTheory

namespace BayesRisk

open Hard PosteriorBridge

noncomputable section

variable {Z X : Type*} [Fintype Z] [MeasurableSpace X]

def densityLaw (Q : Measure X) (weight : X → ℝ) : Measure X :=
  Q.withDensity (fun x => ENNReal.ofReal (weight x))

def predictiveWeight (mass : Z → ℝ) (likelihood : Z → X → ℝ) (x : X) : ℝ :=
  expectation mass (fun z => likelihood z x)

def predictiveLaw (Q : Measure X) (mass : Z → ℝ) (likelihood : Z → X → ℝ) : Measure X :=
  densityLaw Q (predictiveWeight mass likelihood)

def posteriorLoss (mass : Z → ℝ) (likelihood loss : Z → X → ℝ) (x : X) : ℝ :=
  expectation (posterior mass (fun z => likelihood z x)) (fun z => loss z x)

def individualRisk (Q : Measure X) (likelihood loss : Z → X → ℝ) (z : Z) : ℝ :=
  ∫ x, loss z x ∂densityLaw Q (likelihood z)

def priorRisk (Q : Measure X) (mass : Z → ℝ) (likelihood loss : Z → X → ℝ) : ℝ :=
  expectation mass (individualRisk Q likelihood loss)

theorem predictiveMeasurable (mass : Z → ℝ) (likelihood : Z → X → ℝ) (hMeas : ∀ z, Measurable (likelihood z)) :
    Measurable (predictiveWeight mass likelihood) := by
  unfold predictiveWeight expectation
  exact Finset.measurable_sum _ (fun z _ => measurable_const.mul (hMeas z))

theorem predictiveIntegrable (Q : Measure X) (mass : Z → ℝ) (likelihood : Z → X → ℝ)
    (hInt : ∀ z, Integrable (likelihood z) Q) : Integrable (predictiveWeight mass likelihood) Q := by
  unfold predictiveWeight expectation
  exact integrable_finset_sum _ (fun z _ => (hInt z).const_mul (mass z))

omit [MeasurableSpace X] in
theorem predictivePos (mass : Z → ℝ) (likelihood : Z → X → ℝ)
    (hmass : ∀ z, 0 ≤ mass z) (hnorm : ∑ z, mass z = 1) (hpos : ∀ z x, 0 < likelihood z x) :
    ∀ x, 0 < predictiveWeight mass likelihood x :=
  fun x => expectationPositive mass (fun z => likelihood z x) hmass hnorm (fun z => hpos z x)

theorem predictiveIntegral (Q : Measure X) (mass : Z → ℝ) (likelihood : Z → X → ℝ)
    (hnorm : ∑ z, mass z = 1) (hInt : ∀ z, Integrable (likelihood z) Q)
    (hUnit : ∀ z, (∫ x, likelihood z x ∂Q) = 1) : (∫ x, predictiveWeight mass likelihood x ∂Q) = 1 := by
  unfold predictiveWeight expectation
  rw [integral_finset_sum Finset.univ (fun z _ => (hInt z).const_mul (mass z))]
  simp_rw [integral_const_mul, hUnit, mul_one]
  exact hnorm

theorem predictiveProbability (Q : Measure X) (mass : Z → ℝ) (likelihood : Z → X → ℝ)
    (hmass : ∀ z, 0 ≤ mass z) (hnorm : ∑ z, mass z = 1) (hpos : ∀ z x, 0 < likelihood z x)
    (hInt : ∀ z, Integrable (likelihood z) Q) (hUnit : ∀ z, (∫ x, likelihood z x ∂Q) = 1) :
    IsProbabilityMeasure (predictiveLaw Q mass likelihood) := by
  constructor
  unfold predictiveLaw densityLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (predictiveIntegrable Q mass likelihood hInt)
    (ae_of_all _ (fun x => (predictivePos mass likelihood hmass hnorm hpos x).le)),
    predictiveIntegral Q mass likelihood hnorm hInt hUnit, ENNReal.ofReal_one]

theorem predictiveLawEqSum (Q : Measure X) (mass : Z → ℝ) (likelihood : Z → X → ℝ)
    (hmass : ∀ z, 0 ≤ mass z) (hpos : ∀ z x, 0 < likelihood z x) (hMeas : ∀ z, Measurable (likelihood z)) :
    predictiveLaw Q mass likelihood = ∑ z, ENNReal.ofReal (mass z) • densityLaw Q (likelihood z) := by
  ext1 s hs
  unfold predictiveLaw densityLaw
  rw [withDensity_apply _ hs, Measure.finset_sum_apply]
  have hpoint (x : X) : ENNReal.ofReal (predictiveWeight mass likelihood x) =
      ∑ z, ENNReal.ofReal (mass z) * ENNReal.ofReal (likelihood z x) := by
    unfold predictiveWeight expectation
    rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => mul_nonneg (hmass z) (hpos z x).le)]
    apply Finset.sum_congr rfl
    intro z _
    rw [ENNReal.ofReal_mul (hmass z)]
  simp_rw [hpoint]
  rw [lintegral_finset_sum _ (fun z _ => measurable_const.mul (hMeas z).ennreal_ofReal)]
  apply Finset.sum_congr rfl
  intro z _
  rw [lintegral_const_mul _ (hMeas z).ennreal_ofReal, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs]

def riskDensity (mass : Z → ℝ) (likelihood loss : Z → X → ℝ) (x : X) : ℝ :=
  expectation mass (fun z => likelihood z x * loss z x)

omit [MeasurableSpace X] in
theorem posteriorLossFormula (mass : Z → ℝ) (likelihood loss : Z → X → ℝ) (x : X) :
    posteriorLoss mass likelihood loss x = riskDensity mass likelihood loss x / predictiveWeight mass likelihood x := by
  unfold posteriorLoss riskDensity predictiveWeight expectation posterior
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  simp only [div_mul_eq_mul_div, mul_assoc, expectation]

omit [MeasurableSpace X] in
theorem posteriorLossMul (mass : Z → ℝ) (likelihood loss : Z → X → ℝ)
    (hmass : ∀ z, 0 ≤ mass z) (hnorm : ∑ z, mass z = 1) (hpos : ∀ z x, 0 < likelihood z x) (x : X) :
    predictiveWeight mass likelihood x * posteriorLoss mass likelihood loss x = riskDensity mass likelihood loss x := by
  rw [posteriorLossFormula]
  field_simp [(predictivePos mass likelihood hmass hnorm hpos x).ne']

omit [MeasurableSpace X] in
theorem posteriorLossBounds (mass : Z → ℝ) (likelihood loss : Z → X → ℝ)
    (hmass : ∀ z, 0 ≤ mass z) (hnorm : ∑ z, mass z = 1) (hpos : ∀ z x, 0 < likelihood z x)
    (hloss : ∀ z x, 0 ≤ loss z x ∧ loss z x ≤ 1) (x : X) :
    0 ≤ posteriorLoss mass likelihood loss x ∧ posteriorLoss mass likelihood loss x ≤ 1 := by
  have hpost := posteriorNormalized mass (fun z => likelihood z x) hmass hnorm (fun z => hpos z x)
  constructor
  · exact expectationNonneg _ _ hpost.1 (fun z => (hloss z x).1)
  · calc
      _ ≤ expectation (posterior mass (fun z => likelihood z x)) (fun _ => 1) := expectationMono _ _ _ hpost.1 (fun z => (hloss z x).2)
      _ = 1 := by simp [expectation,hpost.2]

theorem riskDensityMeasurable (mass : Z → ℝ) (likelihood loss : Z → X → ℝ)
    (hMeas : ∀ z, Measurable (likelihood z)) (hLossMeas : ∀ z, Measurable (loss z)) :
    Measurable (riskDensity mass likelihood loss) := by
  unfold riskDensity expectation
  exact Finset.measurable_sum _ (fun z _ => measurable_const.mul ((hMeas z).mul (hLossMeas z)))

theorem posteriorLossMeasurable (mass : Z → ℝ) (likelihood loss : Z → X → ℝ)
    (hMeas : ∀ z, Measurable (likelihood z)) (hLossMeas : ∀ z, Measurable (loss z)) :
    Measurable (posteriorLoss mass likelihood loss) := by
  have heq : posteriorLoss mass likelihood loss = fun x => riskDensity mass likelihood loss x/predictiveWeight mass likelihood x :=
    funext (posteriorLossFormula mass likelihood loss)
  rw [heq]
  exact (riskDensityMeasurable mass likelihood loss hMeas hLossMeas).div (predictiveMeasurable mass likelihood hMeas)

omit [Fintype Z] in
theorem weightedLossIntegrable (Q : Measure X) (likelihood loss : Z → X → ℝ)
    (hPos : ∀ z x, 0 < likelihood z x) (hMeas : ∀ z, Measurable (likelihood z)) (hInt : ∀ z, Integrable (likelihood z) Q)
    (hLossMeas : ∀ z, Measurable (loss z)) (hLoss : ∀ z x, 0 ≤ loss z x ∧ loss z x ≤ 1) (z : Z) :
    Integrable (fun x => likelihood z x * loss z x) Q := by
  apply (hInt z).mono' ((hMeas z).mul (hLossMeas z)).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hPos z x).le (hLoss z x).1)]
  exact (mul_le_mul_of_nonneg_left (hLoss z x).2 (hPos z x).le).trans_eq (mul_one _)

theorem riskDensityIntegrable (Q : Measure X) (mass : Z → ℝ) (likelihood loss : Z → X → ℝ)
    (hPos : ∀ z x, 0 < likelihood z x) (hMeas : ∀ z, Measurable (likelihood z)) (hInt : ∀ z, Integrable (likelihood z) Q)
    (hLossMeas : ∀ z, Measurable (loss z)) (hLoss : ∀ z x, 0 ≤ loss z x ∧ loss z x ≤ 1) :
    Integrable (riskDensity mass likelihood loss) Q := by
  unfold riskDensity expectation
  exact integrable_finset_sum _ (fun z _ => (weightedLossIntegrable Q likelihood loss hPos hMeas hInt hLossMeas hLoss z).const_mul (mass z))

omit [Fintype Z] in
theorem individualLossIntegrable (Q : Measure X) (likelihood loss : Z → X → ℝ)
    (hPos : ∀ z x, 0 < likelihood z x) (hMeas : ∀ z, Measurable (likelihood z)) (hInt : ∀ z, Integrable (likelihood z) Q)
    (hLossMeas : ∀ z, Measurable (loss z)) (hLoss : ∀ z x, 0 ≤ loss z x ∧ loss z x ≤ 1) (z : Z) :
    Integrable (loss z) (densityLaw Q (likelihood z)) := by
  unfold densityLaw
  rw [integrable_withDensity_iff_integrable_smul' (hMeas z).ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [smul_eq_mul, ENNReal.toReal_ofReal (hPos z _).le]
  exact weightedLossIntegrable Q likelihood loss hPos hMeas hInt hLossMeas hLoss z

theorem posteriorLossIntegrable (Q : Measure X) (mass : Z → ℝ) (likelihood loss : Z → X → ℝ)
    (hmass : ∀ z, 0 ≤ mass z) (hnorm : ∑ z, mass z = 1) (hPos : ∀ z x, 0 < likelihood z x)
    (hMeas : ∀ z, Measurable (likelihood z)) (hInt : ∀ z, Integrable (likelihood z) Q)
    (hLossMeas : ∀ z, Measurable (loss z)) (hLoss : ∀ z x, 0 ≤ loss z x ∧ loss z x ≤ 1) :
    Integrable (posteriorLoss mass likelihood loss) (predictiveLaw Q mass likelihood) := by
  unfold predictiveLaw densityLaw
  rw [integrable_withDensity_iff_integrable_smul' (predictiveMeasurable mass likelihood hMeas).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have hpoint (x : X) : (ENNReal.ofReal (predictiveWeight mass likelihood x)).toReal • posteriorLoss mass likelihood loss x =
      riskDensity mass likelihood loss x := by
    rw [smul_eq_mul, ENNReal.toReal_ofReal (predictivePos mass likelihood hmass hnorm hPos x).le]
    exact posteriorLossMul mass likelihood loss hmass hnorm hPos x
  simp_rw [hpoint]
  exact riskDensityIntegrable Q mass likelihood loss hPos hMeas hInt hLossMeas hLoss

theorem bayesRiskIdentity (Q : Measure X) (mass : Z → ℝ) (likelihood loss : Z → X → ℝ)
    (hmass : ∀ z, 0 ≤ mass z) (hnorm : ∑ z, mass z = 1) (hPos : ∀ z x, 0 < likelihood z x)
    (hMeas : ∀ z, Measurable (likelihood z)) (hInt : ∀ z, Integrable (likelihood z) Q)
    (hLossMeas : ∀ z, Measurable (loss z)) (hLoss : ∀ z x, 0 ≤ loss z x ∧ loss z x ≤ 1) :
    (∫ x, posteriorLoss mass likelihood loss x ∂predictiveLaw Q mass likelihood) = priorRisk Q mass likelihood loss := by
  unfold predictiveLaw densityLaw
  rw [integral_withDensity_eq_integral_toReal_smul (predictiveMeasurable mass likelihood hMeas).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have hpoint (x : X) : (ENNReal.ofReal (predictiveWeight mass likelihood x)).toReal • posteriorLoss mass likelihood loss x =
      riskDensity mass likelihood loss x := by
    rw [smul_eq_mul, ENNReal.toReal_ofReal (predictivePos mass likelihood hmass hnorm hPos x).le]
    exact posteriorLossMul mass likelihood loss hmass hnorm hPos x
  simp_rw [hpoint]
  unfold riskDensity priorRisk expectation individualRisk densityLaw
  rw [integral_finset_sum Finset.univ (fun z _ => (weightedLossIntegrable Q likelihood loss hPos hMeas hInt hLossMeas hLoss z).const_mul (mass z))]
  apply Finset.sum_congr rfl
  intro z _
  rw [integral_const_mul, integral_withDensity_eq_integral_toReal_smul (hMeas z).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change likelihood z x*loss z x = (ENNReal.ofReal (likelihood z x)).toReal • loss z x
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hPos z x).le]

end
end BayesRisk
end FrontierRL.Offline
namespace FrontierRL.Offline

open MeasureTheory
open scoped BigOperators

namespace BayesRisk

open Hard PosteriorBridge

noncomputable section

variable {Z : Type*} [Fintype Z]

theorem posteriorCancelCommon (mass weight : Z → ℝ) (c : ℝ)
    (hmass : ∀ z, 0 ≤ mass z) (hnorm : ∑ z, mass z = 1) (hweight : ∀ z, 0 < weight z) (hc : 0 < c) :
    posterior mass (fun z => c * weight z) = posterior mass weight := by
  have hden : 0 < expectation mass weight := expectationPositive mass weight hmass hnorm hweight
  have hnorm' : expectation mass (fun z => c*weight z) = c*expectation mass weight := by
    unfold expectation
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  funext z
  unfold posterior
  rw [hnorm']
  field_simp [hc.ne', hden.ne']

-- The latent coordinates need include only random retained arms. All other arms
-- have fixed nominal gaps, and their positive likelihood term is common.
structure Side (I V X Arm : Type) [Fintype I] [Fintype V] [DecidableEq I] [MeasurableSpace X] where
  reference : Measure X
  prior : I → V → ℝ
  localGap : I → V → ℝ
  variableArm : Arm → Option I
  fixedGap : Arm → ℝ
  commonLikelihood : X → ℝ
  armLikelihood : I → V → X → ℝ
  budget : ℕ

namespace Side

variable {I V X Arm : Type} [Fintype I] [Fintype V] [DecidableEq I] [MeasurableSpace X]

def conditionedPrior (s : Side I V X Arm) : (I → V) → ℝ :=
  conditionMass (productWeight s.prior) (budgetEvent s.localGap s.budget)

def likelihood (s : Side I V X Arm) (z : I → V) (x : X) : ℝ :=
  s.commonLikelihood x * productWeight (fun i v => s.armLikelihood i v x) z

def gap (s : Side I V X Arm) (arm : Arm) (z : I → V) : ℝ :=
  match s.variableArm arm with
  | some i => s.localGap i (z i)
  | none => s.fixedGap arm

def loss (s : Side I V X Arm) (choose : X → Arm) (z : I → V) (x : X) : ℝ :=
  s.gap (choose x) z

def dataLaw (s : Side I V X Arm) : Measure X := predictiveLaw s.reference s.conditionedPrior s.likelihood

def conditionalLoss (s : Side I V X Arm) (choose : X → Arm) : X → ℝ := posteriorLoss s.conditionedPrior s.likelihood (s.loss choose)

def weightedRisk (s : Side I V X Arm) (choose : X → Arm) : ℝ := priorRisk s.reference s.conditionedPrior s.likelihood (s.loss choose)

def targetGap (s : Side I V X Arm) (rho : ℝ) (arm : Arm) : Prop :=
  match s.variableArm arm with
  | some i => rho ≤ expectation (s.prior i) (s.localGap i)
  | none => rho/10 ≤ s.fixedGap arm

def goodLikelihood (s : Side I V X Arm) (x : X) : Prop :=
  ∀ i v, (1/3:ℝ) ≤ s.armLikelihood i v x ∧ s.armLikelihood i v x ≤ 3

structure Valid (s : Side I V X Arm) : Prop where
  priorNonneg : ∀ i v, 0 ≤ s.prior i v
  priorUnit : ∀ i, ∑ v, s.prior i v = 1
  localGapBound : ∀ i v, 0 ≤ s.localGap i v ∧ s.localGap i v ≤ 1
  fixedGapBound : ∀ a, 0 ≤ s.fixedGap a ∧ s.fixedGap a ≤ 1
  commonPos : ∀ x, 0 < s.commonLikelihood x
  armPos : ∀ i v x, 0 < s.armLikelihood i v x
  budgetPositiveOrEmpty : 0 < s.budget ∨ IsEmpty I
  labelBudget : ∑ i, expectation (s.prior i) (fun v => positiveLabel (s.localGap i v)) ≤ (1/500:ℝ)*s.budget
  likelihoodMeasurable : ∀ z, Measurable (s.likelihood z)
  likelihoodIntegrable : ∀ z, Integrable (s.likelihood z) s.reference
  likelihoodUnit : ∀ z, (∫ x, s.likelihood z x ∂s.reference) = 1

theorem budgetPositive (s : Side I V X Arm) (hs : s.Valid) :
    0 < restrictionMass (productWeight s.prior) (budgetEvent s.localGap s.budget) := by
  rw [budgetEvent_mass]
  rcases hs.budgetPositiveOrEmpty with hb | hempty
  · exact productBudgetPositive s.prior s.localGap s.budget hs.priorNonneg hs.priorUnit
      (fun i v => (hs.localGapBound i v).1) hb hs.labelBudget
  · letI := hempty
    have hz (x : I → V) : badCount (coordinateGap s.localGap) x = 0 := by simp [badCount]
    unfold budgetMass expectation
    simp_rw [hz, Nat.zero_le, if_true, mul_one]
    rw [productWeight_total s.prior hs.priorUnit]
    norm_num

theorem conditionedPriorNormalized (s : Side I V X Arm) (hs : s.Valid) :
    (∀ z, 0 ≤ s.conditionedPrior z) ∧ (∑ z, s.conditionedPrior z) = 1 :=
  conditionMass_normalized (productWeight s.prior) (budgetEvent s.localGap s.budget)
    (productWeight_nonneg s.prior hs.priorNonneg) (budgetPositive s hs)

theorem likelihoodPositive (s : Side I V X Arm) (hs : s.Valid) : ∀ z x, 0 < s.likelihood z x :=
  fun z x => mul_pos (hs.commonPos x) (productWeight_pos (fun i v => s.armLikelihood i v x) (fun i v => hs.armPos i v x) z)

theorem gapBound (s : Side I V X Arm) (hs : s.Valid) (arm : Arm) (z : I → V) :
    0 ≤ s.gap arm z ∧ s.gap arm z ≤ 1 := by
  unfold gap
  split
  · exact hs.localGapBound _ _
  · exact hs.fixedGapBound _

theorem lossMeasurable [Finite Arm] [MeasurableSpace Arm] [MeasurableSingletonClass Arm]
    (s : Side I V X Arm) (choose : X → Arm) (hChoose : Measurable choose) (z : I → V) :
    Measurable (s.loss choose z) := (measurable_of_finite (fun arm => s.gap arm z)).comp hChoose

theorem dataProbability (s : Side I V X Arm) (hs : s.Valid) : IsProbabilityMeasure s.dataLaw :=
  predictiveProbability s.reference s.conditionedPrior s.likelihood (conditionedPriorNormalized s hs).1
    (conditionedPriorNormalized s hs).2 (likelihoodPositive s hs) hs.likelihoodIntegrable hs.likelihoodUnit

theorem dataLawEqMixture (s : Side I V X Arm) (hs : s.Valid) :
    s.dataLaw = ∑ z, ENNReal.ofReal (s.conditionedPrior z) • densityLaw s.reference (s.likelihood z) :=
  predictiveLawEqSum s.reference s.conditionedPrior s.likelihood (conditionedPriorNormalized s hs).1
    (likelihoodPositive s hs) hs.likelihoodMeasurable

theorem conditionalLossFacts [Finite Arm] [MeasurableSpace Arm] [MeasurableSingletonClass Arm]
    (s : Side I V X Arm) (hs : s.Valid) (choose : X → Arm) (hChoose : Measurable choose) :
    Integrable (s.conditionalLoss choose) s.dataLaw ∧ (∀ x, 0 ≤ s.conditionalLoss choose x ∧ s.conditionalLoss choose x ≤ 1) ∧
    (∫ x, s.conditionalLoss choose x ∂s.dataLaw) = s.weightedRisk choose := by
  have hm := conditionedPriorNormalized s hs
  have hp := likelihoodPositive s hs
  have hl := fun z x => gapBound s hs (choose x) z
  have hMeas := lossMeasurable s choose hChoose
  exact ⟨posteriorLossIntegrable s.reference s.conditionedPrior s.likelihood (s.loss choose) hm.1 hm.2 hp
    hs.likelihoodMeasurable hs.likelihoodIntegrable hMeas hl,
    posteriorLossBounds s.conditionedPrior s.likelihood (s.loss choose) hm.1 hm.2 hp hl,
    bayesRiskIdentity s.reference s.conditionedPrior s.likelihood (s.loss choose) hm.1 hm.2 hp
      hs.likelihoodMeasurable hs.likelihoodIntegrable hMeas hl⟩

theorem goodChoiceGap (s : Side I V X Arm) (hs : s.Valid) (choose : X → Arm) (rho : ℝ) (hrho : 0 ≤ rho)
    (x : X) (hx : s.goodLikelihood x) (hTarget : s.targetGap rho (choose x)) :
    rho/10 ≤ s.conditionalLoss choose x := by
  let factors := fun i v => s.armLikelihood i v x
  have hm := conditionedPriorNormalized s hs
  have hcancel := posteriorCancelCommon s.conditionedPrior (productWeight factors) (s.commonLikelihood x)
    hm.1 hm.2 (productWeight_pos factors (fun i v => hs.armPos i v x)) (hs.commonPos x)
  change posterior s.conditionedPrior (fun z => s.likelihood z x) = _ at hcancel
  unfold conditionalLoss posteriorLoss
  rw [hcancel]
  unfold targetGap at hTarget
  cases hvar : s.variableArm (choose x) with
  | none =>
    have hconst : (fun z => s.loss choose z x) = fun _ => s.fixedGap (choose x) := by
      funext z
      simp [loss,gap,hvar]
    rw [hconst]
    have hpn := posteriorNormalized s.conditionedPrior (productWeight factors) hm.1 hm.2 (productWeight_pos factors (fun i v => hs.armPos i v x))
    unfold expectation
    rw [← Finset.sum_mul, hpn.2, one_mul]
    simpa [hvar] using hTarget
  | some i =>
    have hb : 0 < s.budget := hs.budgetPositiveOrEmpty.elim id (fun h => (h.false i).elim)
    have hcheck := checkedIndependentPosteriorGap s.prior factors s.localGap s.budget rho hs.priorNonneg hs.priorUnit
      (fun i v => (hs.localGapBound i v).1) hx hb hrho hs.labelBudget
    have heq : (fun z => s.loss choose z x) = coordinateGap s.localGap i := by
      funext z
      simp [loss,gap,hvar,coordinateGap]
    rw [heq]
    exact hcheck.2.2.2.2.2.2.2 i (by simpa [hvar] using hTarget)

end Side
end
end BayesRisk
end FrontierRL.Offline
namespace FrontierRL.Offline

open MeasureTheory
open scoped BigOperators
open BayesRisk

-- The two sides can have different random-arm sets and latent atom types.
-- A measurable recommendation may use the entire data, including its seed.
def bayesDecisionLower : Prop :=
  ∀ {I₀ V₀ I₁ V₁ X Arm : Type} [Fintype I₀] [Fintype V₀] [DecidableEq I₀]
    [Fintype I₁] [Fintype V₁] [DecidableEq I₁]
    [MeasurableSpace X] [Finite Arm] [MeasurableSpace Arm] [MeasurableSingletonClass Arm]
    (first : Side I₀ V₀ X Arm) (second : Side I₁ V₁ X Arm)
    (choose : X → Arm) (weak : Set Arm) (goodFirst goodSecond : Set X) (rho paddedFirst paddedSecond : ℝ),
    first.Valid → second.Valid → 0 ≤ rho → Measurable choose → MeasurableSet weak →
    MeasurableSet goodFirst → MeasurableSet goodSecond →
    (∀ arm ∈ weak, first.targetGap rho arm) → (∀ arm ∈ weakᶜ, second.targetGap rho arm) →
    (∀ x ∈ goodFirst, first.goodLikelihood x) → (∀ x ∈ goodSecond, second.goodLikelihood x) →
    first.dataLaw.real goodFirstᶜ ≤ 1/100 → second.dataLaw.real goodSecondᶜ ≤ 1/100 →
    (∀ event : Set X, MeasurableSet event → |first.dataLaw.real event - second.dataLaw.real event| ≤ 1/10) →
    first.weightedRisk choose ≤ paddedFirst + rho/200 → second.weightedRisk choose ≤ paddedSecond + rho/200 →
    (39/1000:ℝ)*rho ≤ max (first.weightedRisk choose) (second.weightedRisk choose) ∧
    rho/40 ≤ max paddedFirst paddedSecond

theorem checkedBayesDecisionLower : bayesDecisionLower := by
  intro I₀ V₀ I₁ V₁ X Arm _ _ _ _ _ _ _ _ _ _ first second choose weak goodFirst goodSecond rho paddedFirst paddedSecond
    hfirst hsecond hrho hChoose hWeak hGoodFirst hGoodSecond hTargetFirst hTargetSecond hLikeFirst hLikeSecond
    hFailFirst hFailSecond hTV hPadFirst hPadSecond
  let chooseWeak := choose ⁻¹' weak
  letI : IsProbabilityMeasure first.dataLaw := first.dataProbability hfirst
  letI : IsProbabilityMeasure second.dataLaw := second.dataProbability hsecond
  have hWeakMeas : MeasurableSet chooseWeak := hChoose hWeak
  obtain ⟨hIntFirst,hBoundFirst,hIdFirst⟩ := first.conditionalLossFacts hfirst choose hChoose
  obtain ⟨hIntSecond,hBoundSecond,hIdSecond⟩ := second.conditionalLossFacts hsecond choose hChoose
  have hGapFirst : ∀ x ∈ chooseWeak ∩ goodFirst, rho/10 ≤ first.conditionalLoss choose x := by
    intro x hx
    exact first.goodChoiceGap hfirst choose rho hrho x (hLikeFirst x hx.2) (hTargetFirst (choose x) hx.1)
  have hGapSecond : ∀ x ∈ chooseWeakᶜ ∩ goodSecond, rho/10 ≤ second.conditionalLoss choose x := by
    intro x hx
    exact second.goodChoiceGap hsecond choose rho hrho x (hLikeSecond x hx.2) (hTargetSecond (choose x) hx.1)
  have hRisk := Hard.decisionRisk first.dataLaw second.dataLaw chooseWeak goodFirst goodSecond
    (first.conditionalLoss choose) (second.conditionalLoss choose) (rho/10) (1/100) (1/10)
    hWeakMeas hGoodFirst hGoodSecond hIntFirst hIntSecond (fun x => (hBoundFirst x).1) (fun x => (hBoundSecond x).1)
    (by positivity) (by norm_num) hFailFirst hFailSecond hTV hGapFirst hGapSecond
  have hPre : (39/1000:ℝ)*rho ≤ max (first.weightedRisk choose) (second.weightedRisk choose) := by
    rw [hIdFirst,hIdSecond] at hRisk
    calc
      _ = rho/10*(1/2-1/10-1/100) := by ring
      _ ≤ _ := hRisk
  have hFinal := checkedLower X first.dataLaw second.dataLaw chooseWeak goodFirst goodSecond
    (first.conditionalLoss choose) (second.conditionalLoss choose) rho paddedFirst paddedSecond hrho
    hWeakMeas hGoodFirst hGoodSecond hIntFirst hIntSecond (fun x => (hBoundFirst x).1) (fun x => (hBoundSecond x).1)
    hFailFirst hFailSecond hTV hGapFirst hGapSecond
    (by rw [hIdFirst]; exact hPadFirst) (by rw [hIdSecond]; exact hPadSecond)
  exact ⟨hPre,hFinal⟩

end FrontierRL.Offline
namespace FrontierRL.Offline.LogEvent

open MeasureTheory Set Finset
open scoped BigOperators
open Transfer Telescope FullLaw PosteriorBridge

noncomputable section

variable {A n : ℕ}

abbrev RawLog (A n : ℕ) := Weak.SampleLog (Fin A × ℝ) n

-- Logs are measured in the common centered reward coordinates used by FullLaw.
-- The event depends only on the log and public scale and weight parameters.
def auditLength (A n : ℕ) : ℝ := Real.log (100 * (A : ℝ) * (n+1))

def rawGood (G : GaussianLogger (Fin A)) (active : Finset (Fin A)) (w : Fin A → ℝ) (L : ℝ) : Set (RawLog A n) :=
  {data | Event.logGood active G.p (fun i => moderateRadius (w i) L) L
    (splitLogEquiv A n data).1 (splitLogEquiv A n data).2}

theorem rawGoodCompl (G : GaussianLogger (Fin A)) (active : Finset (Fin A)) (w : Fin A → ℝ) (L : ℝ) :
    (rawGood (n := n) G active w L)ᶜ = (splitLogEquiv A n) ⁻¹'
      Event.observableBad (n := n) active G.p (fun i => moderateRadius (w i) L) L := rfl

theorem rawGoodMeasurable (G : GaussianLogger (Fin A)) (active : Finset (Fin A)) (w : Fin A → ℝ) (L : ℝ) :
    MeasurableSet (rawGood (n := n) G active w L) := by
  apply MeasurableSet.of_compl
  rw [rawGoodCompl]
  exact (Event.observableBadMeasurable active G.p _ L).preimage (splitLogEquiv A n).measurable

theorem rawFixedGoodFailure (G : GaussianLogger (Fin A)) (active : Finset (Fin A)) (w shift : Fin A → ℝ) (L : ℝ)
    (hL : 0 < L) (hsupport : ∀ i ∈ active, |shift i| ≤ moderateRadius (w i) L) :
    (modelLog G shift n).real (rawGood (n := n) G active w L)ᶜ ≤ 3*(A : ℝ)*Real.exp (-4*L) := by
  rw [rawGoodCompl]
  let bad := Event.observableBad (n := n) active G.p (fun i => moderateRadius (w i) L) L
  have hBad : MeasurableSet bad := Event.observableBadMeasurable active G.p _ L
  have hMap : (modelLog G shift n).real (splitLogEquiv A n ⁻¹' bad) =
      ((modelLog G shift n).map (splitLogEquiv A n)).real bad := by
    simp only [measureReal_def, Measure.map_apply (splitLogEquiv A n).measurable hBad]
  rw [hMap, splitModelLogLaw]
  exact Event.checkedActualDataFailure G.p (fun i => moderateRadius (w i) L) shift active L
    (modelNoise G) (modelNoiseMGF G) G.pNonneg G.pNorm hL hsupport

theorem rawMixedGoodFailure {B : Type*} [Fintype B] (G : GaussianLogger (Fin A))
    (active : Finset (Fin A)) (w : Fin A → ℝ) (L : ℝ) (mass : B → ℝ) (shift : B → Fin A → ℝ)
    (hL : 0 < L) (hmass : ∀ b, 0 ≤ mass b) (hnorm : ∑ b, mass b = 1)
    (hsupport : ∀ b, 0 < mass b → ∀ i ∈ active, |shift b i| ≤ moderateRadius (w i) L) :
    (finiteMeasureMixture mass (fun b => modelLog G (shift b) n)).real (rawGood (n := n) G active w L)ᶜ ≤
      3*(A : ℝ)*Real.exp (-4*L) := by
  rw [finiteMixtureEventMass mass (fun b => modelLog G (shift b) n) hmass]
  calc
    _ ≤ ∑ b, mass b * (3*(A : ℝ)*Real.exp (-4*L)) := by
      apply Finset.sum_le_sum
      intro b _
      by_cases hm : 0 < mass b
      · exact mul_le_mul_of_nonneg_left (rawFixedGoodFailure G active w (shift b) L hL (hsupport b hm)) (hmass b)
      · have hz : mass b = 0 := le_antisymm (le_of_not_gt hm) (hmass b)
        rw [hz, zero_mul, zero_mul]
    _ = _ := by rw [← Finset.sum_mul, hnorm, one_mul]

theorem rawMixedAuditGood {B : Type*} [Fintype B] (G : GaussianLogger (Fin A))
    (active : Finset (Fin A)) (w : Fin A → ℝ) (L : ℝ) (mass : B → ℝ) (shift : B → Fin A → ℝ)
    (hA : 2 ≤ A) (hn : 1 ≤ n) (hL : L = auditLength A n) (hmass : ∀ b, 0 ≤ mass b) (hnorm : ∑ b, mass b = 1)
    (hsupport : ∀ b, 0 < mass b → ∀ i ∈ active, |shift b i| ≤ moderateRadius (w i) L) :
    let law := finiteMeasureMixture mass (fun b => modelLog G (shift b) n)
    MeasurableSet (rawGood (n := n) G active w L) ∧ IsProbabilityMeasure law ∧
      law.real (rawGood (n := n) G active w L)ᶜ ≤ 1/100 ∧ 99/100 ≤ law.real (rawGood (n := n) G active w L) := by
  let law := finiteMeasureMixture mass (fun b => modelLog G (shift b) n)
  have hMeas := rawGoodMeasurable (n := n) G active w L
  letI : IsProbabilityMeasure law := finiteMixtureProbability mass (fun b => modelLog G (shift b) n) hmass hnorm
  have hLarge : 5 ≤ L := by
    rw [hL, auditLength]
    exact Event.checkedLogLarge A n hA hn
  have hFail : law.real (rawGood (n := n) G active w L)ᶜ ≤ 1/100 := by
    apply (rawMixedGoodFailure G active w L mass shift (by linarith) hmass hnorm hsupport).trans
    rw [hL, auditLength]
    exact Event.checkedLogBudget A n (by omega)
  have hCompl := measureReal_compl (μ := law) hMeas
  rw [measureReal_univ_eq_one] at hCompl
  exact ⟨hMeas,inferInstance,hFail,by linarith⟩

-- Shifting the reward coordinates by a fixed base does not change the action
-- sequence, and does not change the arm sum for any arm with base value zero.
theorem splitTranslate (base : Fin A → ℝ) (data : RawLog A n) :
    splitLogEquiv A n (mapSampleLog (translateDraw base) n data) =
      ((splitLogEquiv A n data).1,
        fun t => (splitLogEquiv A n data).2 t + base ((splitLogEquiv A n data).1 t)) := by
  unfold splitLogEquiv
  dsimp only [MeasurableEquiv.trans_apply]
  rw [sampleLogEquivMap]
  rfl

theorem translatedSum (base : Fin A → ℝ) (data : RawLog A n) (i : Fin A) (hbase : base i = 0) :
    Event.armSum i (splitLogEquiv A n (mapSampleLog (translateDraw base) n data)).1
      (splitLogEquiv A n (mapSampleLog (translateDraw base) n data)).2 =
    Event.armSum i (splitLogEquiv A n data).1 (splitLogEquiv A n data).2 := by
  rw [splitTranslate]
  unfold Event.armSum
  apply Finset.sum_congr rfl
  intro t _
  split_ifs with h
  · simp [show (splitLogEquiv A n data).1 t = i from h,hbase]
  · rfl

def actualAtomLikelihood {V : Type*} (base : Fin A → ℝ) (location : Fin A → V → ℝ)
    (data : RawLog A n) (i : Fin A) (v : V) : ℝ :=
  atomLikelihood location
    (splitLogEquiv A n (mapSampleLog (translateDraw (fun j => -base j)) n data)).1
    (splitLogEquiv A n (mapSampleLog (translateDraw (fun j => -base j)) n data)).2 i v

theorem actualLikelihoodFactorization {V : Type*} (base : Fin A → ℝ) (location : Fin A → V → ℝ)
    (data : RawLog A n) (latent : Fin A → V) :
    relativeLogRatio base (fun i => location i (latent i)) data = productWeight (actualAtomLikelihood base location data) latent := by
  exact finiteLatentLikelihoodFactor location latent _

theorem actualAtomLikelihoodEq {V : Type*} (base : Fin A → ℝ) (location : Fin A → V → ℝ)
    (data : RawLog A n) (i : Fin A) (v : V) (hbase : base i = 0) :
    actualAtomLikelihood base location data i v =
      Real.exp (location i v * Event.armSum i (splitLogEquiv A n data).1 (splitLogEquiv A n data).2 -
        (loggedCount i (splitLogEquiv A n data).1 : ℝ) * (location i v)^2/2) := by
  unfold actualAtomLikelihood atomLikelihood armLikelihood Likelihood.likelihood
  rw [translatedSum (fun j => -base j) data i (by simp [hbase]), splitTranslate]

theorem rawGoodLikelihoodBounds {V : Type*} (G : GaussianLogger (Fin A)) (active variableArms : Finset (Fin A))
    (w base : Fin A → ℝ) (L : ℝ) (prior location : Fin A → V → ℝ) (data : RawLog A n)
    (hL : 5 ≤ L) (hw : ∀ i ∈ active, 1 ≤ w i) (hz : ∀ i ∈ active, (n : ℝ)*G.p i ≤ 2*w i^2)
    (hSubset : variableArms ⊆ active) (hbase : ∀ i ∈ variableArms, base i = 0)
    (hSupport : ∀ i ∈ variableArms, ∀ v, 0 < prior i v → |location i v| ≤ moderateRadius (w i) L)
    (hgood : data ∈ rawGood G active w L) :
    ∀ i ∈ variableArms, ∀ v, 0 < prior i v →
      (1/3:ℝ) ≤ actualAtomLikelihood base location data i v ∧ actualAtomLikelihood base location data i v ≤ 3 := by
  intro i hi v hv
  have hg : Event.logGood active G.p (fun j => moderateRadius (w j) L) L
      (splitLogEquiv A n data).1 (splitLogEquiv A n data).2 := hgood
  have h := Event.checkedUniformLikelihoodControl active G.p w L (splitLogEquiv A n data).1
    (splitLogEquiv A n data).2 hL hw hz hg i (hSubset hi) (location i v) (hSupport i hi v hv)
  rw [actualAtomLikelihoodEq base location data i v (hbase i hi)]
  exact h.2

end
end FrontierRL.Offline.LogEvent
namespace FrontierRL.Offline.LogEvent

open MeasureTheory Set Finset
open scoped BigOperators
open Transfer Telescope FullLaw PosteriorBridge Hard

noncomputable section

section Support

variable {B : Type*} [Fintype B]

theorem conditionMassPositiveSource (mass : B → ℝ) (good : B → Prop) [DecidablePred good]
    (hkeep : 0 < restrictionMass mass good) (b : B) (hb : 0 < conditionMass mass good b) : 0 < mass b := by
  unfold conditionMass at hb
  split_ifs at hb with h
  · exact (div_pos_iff_of_pos_right hkeep).mp hb
  · exact (lt_irrefl _ hb).elim

end Support

section Priors

variable {A n : ℕ} {V : Type} [Fintype V]

theorem productCoordinatePositive {W : Type*} (prior : Fin A → W → ℝ) (latent : Fin A → W)
    (hprior : ∀ i v, 0 ≤ prior i v) (hpos : 0 < productWeight prior latent) (i : Fin A) :
    0 < prior i (latent i) := by
  by_contra h
  have hz : prior i (latent i) = 0 := le_antisymm (le_of_not_gt h) (hprior i (latent i))
  unfold productWeight at hpos
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz] at hpos
  exact lt_irrefl _ hpos

theorem zeroConditionedSupport (first location : Fin A → V → ℝ) (q a w : Fin A → ℝ) (K : ℕ)
    (active : Finset (Fin A)) (L : ℝ)
    (hfirst : ∀ i v, 0 ≤ first i v) (hfirstN : ∀ i, ∑ v, first i v = 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hkeep : 0 < restrictionMass (zeroMass first q) (zeroKeep location a K))
    (hSupport : ∀ i ∈ active, ∀ v, 0 < pairedPrior first q i v → |pairedLocation location a i v| ≤ moderateRadius (w i) L) :
    ∀ x, 0 < conditionMass (zeroMass first q) (zeroKeep location a K) x →
      ∀ i ∈ active, |zeroLocation location a x i| ≤ moderateRadius (w i) L := by
  intro x hx i hi
  have hp := conditionMassPositiveSource (zeroMass first q) (zeroKeep location a K) hkeep x hx
  rw [zeroMassProduct] at hp
  have hnon := (pairedPriorNormalized first q hfirst hfirstN hq).1
  exact hSupport i hi (pairedLatentEquiv x i) (productCoordinatePositive (pairedPrior first q) (pairedLatentEquiv x) hnon hp i)

theorem oneConditionedSupport (second location : Fin A → V → ℝ) (weak active : Finset (Fin A))
    (rho L : ℝ) (w : Fin A → ℝ) (K : ℕ) (hsecond : ∀ i v, 0 ≤ second i v)
    (hkeep : 0 < restrictionMass (productWeight second) (oneKeep location weak rho K))
    (hSupport : ∀ i ∈ active, ∀ v, 0 < second i v → |location i v + if i ∈ weak then rho else 0| ≤ moderateRadius (w i) L) :
    ∀ x, 0 < conditionMass (productWeight second) (oneKeep location weak rho K) x →
      ∀ i ∈ active, |oneLocation location weak rho x i| ≤ moderateRadius (w i) L := by
  intro x hx i hi
  have hp := conditionMassPositiveSource (productWeight second) (oneKeep location weak rho K) hkeep x hx
  exact hSupport i hi (x i) (productCoordinatePositive second x hsecond hp i)

-- These are the actual conditioned data measures of FullLaw, not an additional
-- approximation obtained by conditioning a data law on an event in its log.
theorem checkedConditionedGoodEvent (G : GaussianLogger (Fin A)) (first second location : Fin A → V → ℝ)
    (q a w : Fin A → ℝ) (weak active : Finset (Fin A)) (rho L : ℝ) (K : ℕ)
    (hA : 2 ≤ A) (hn : 1 ≤ n) (hL : L = auditLength A n)
    (hpos : ∀ i v, 0 ≤ first i v ∧ 0 ≤ second i v) (hnorm : ∀ i, (∑ v, first i v) = 1 ∧ (∑ v, second i v) = 1)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hKeepZero : 0 < restrictionMass (zeroMass first q) (zeroKeep location a K))
    (hKeepOne : 0 < restrictionMass (productWeight second) (oneKeep location weak rho K))
    (hSupportZero : ∀ i ∈ active, ∀ v, 0 < pairedPrior first q i v → |pairedLocation location a i v| ≤ moderateRadius (w i) L)
    (hSupportOne : ∀ i ∈ active, ∀ v, 0 < second i v → |location i v + if i ∈ weak then rho else 0| ≤ moderateRadius (w i) L) :
    let good := rawGood (n := n) G active w L
    let zero := conditionedZeroLaw G first location q a K n
    let one := conditionedOneLaw G second location weak rho K n
    MeasurableSet good ∧ IsProbabilityMeasure zero ∧ IsProbabilityMeasure one ∧
      zero.real goodᶜ ≤ 1/100 ∧ one.real goodᶜ ≤ 1/100 ∧ 99/100 ≤ zero.real good ∧ 99/100 ≤ one.real good := by
  have hzNorm := conditionMass_normalized (zeroMass first q) (zeroKeep location a K)
    (zeroMassNonneg first q (fun i v => (hpos i v).1) hq) hKeepZero
  have hoNorm := conditionMass_normalized (productWeight second) (oneKeep location weak rho K)
    (productWeight_nonneg second (fun i v => (hpos i v).2)) hKeepOne
  have hz := rawMixedAuditGood G active w L (conditionMass (zeroMass first q) (zeroKeep location a K))
    (zeroLocation location a) hA hn hL hzNorm.1 hzNorm.2
    (zeroConditionedSupport first location q a w K active L (fun i v => (hpos i v).1) (fun i => (hnorm i).1) hq hKeepZero hSupportZero)
  have ho := rawMixedAuditGood G active w L (conditionMass (productWeight second) (oneKeep location weak rho K))
    (oneLocation location weak rho) hA hn hL hoNorm.1 hoNorm.2
    (oneConditionedSupport second location weak active rho L w K (fun i v => (hpos i v).2) hKeepOne hSupportOne)
  exact ⟨hz.1,hz.2.1,ho.2.1,hz.2.2.1,ho.2.2.1,hz.2.2.2,ho.2.2.2⟩

-- A fixed baseline may shift deterministic arms, but is zero in the centered
-- coordinates on every variable arm where the likelihood interval is used.
theorem zeroSupportedLikelihood {A n : ℕ} {V : Type} (G : GaussianLogger (Fin A)) (first location : Fin A → V → ℝ)
    (q a w base : Fin A → ℝ) (active variableArms : Finset (Fin A)) (L : ℝ) (data : RawLog A n)
    (hL : 5 ≤ L) (hw : ∀ i ∈ active, 1 ≤ w i) (hz : ∀ i ∈ active, (n : ℝ)*G.p i ≤ 2*w i^2)
    (hSubset : variableArms ⊆ active) (hbase : ∀ i ∈ variableArms, base i = 0)
    (hSupport : ∀ i ∈ active, ∀ v, 0 < pairedPrior first q i v → |pairedLocation location a i v| ≤ moderateRadius (w i) L)
    (hgood : data ∈ rawGood G active w L) :
    ∀ i ∈ variableArms, ∀ v, 0 < pairedPrior first q i v →
      (1/3:ℝ) ≤ actualAtomLikelihood base (fun j b => pairedLocation location a j b - base j) data i v ∧
      actualAtomLikelihood base (fun j b => pairedLocation location a j b - base j) data i v ≤ 3 := by
  refine rawGoodLikelihoodBounds G active variableArms w base L (pairedPrior first q)
    (fun i v => pairedLocation location a i v - base i) data hL hw hz hSubset hbase ?_ hgood
  intro i hi v hv
  simp only [hbase i hi,sub_zero]
  exact hSupport i (hSubset hi) v hv

theorem oneSupportedLikelihood {A n : ℕ} {V : Type} (G : GaussianLogger (Fin A)) (second location : Fin A → V → ℝ)
    (w base : Fin A → ℝ) (weak active variableArms : Finset (Fin A)) (rho L : ℝ) (data : RawLog A n)
    (hL : 5 ≤ L) (hw : ∀ i ∈ active, 1 ≤ w i) (hz : ∀ i ∈ active, (n : ℝ)*G.p i ≤ 2*w i^2)
    (hSubset : variableArms ⊆ active) (hbase : ∀ i ∈ variableArms, base i = 0)
    (hSupport : ∀ i ∈ active, ∀ v, 0 < second i v → |location i v + if i ∈ weak then rho else 0| ≤ moderateRadius (w i) L)
    (hgood : data ∈ rawGood G active w L) :
    ∀ i ∈ variableArms, ∀ v, 0 < second i v →
      (1/3:ℝ) ≤ actualAtomLikelihood base (fun j b => (location j b + if j ∈ weak then rho else 0) - base j) data i v ∧
      actualAtomLikelihood base (fun j b => (location j b + if j ∈ weak then rho else 0) - base j) data i v ≤ 3 := by
  refine rawGoodLikelihoodBounds G active variableArms w base L second
    (fun i v => (location i v + if i ∈ weak then rho else 0)-base i) data hL hw hz hSubset hbase ?_ hgood
  intro i hi v hv
  simp only [hbase i hi,sub_zero]
  exact hSupport i (hSubset hi) v hv

end Priors

section Seed

variable {X Seed : Type*} [MeasurableSpace X] [MeasurableSpace Seed]

theorem seedGoodFailure (R : Measure Seed) (law : Measure X) [IsProbabilityMeasure R] [IsProbabilityMeasure law]
    (good : Set X) : (R.prod law).real (Prod.snd ⁻¹' good)ᶜ = law.real goodᶜ := by
  have hEq : (Prod.snd ⁻¹' good : Set (Seed × X))ᶜ = Set.univ ×ˢ goodᶜ := by ext x; simp
  rw [hEq, measureReal_def, Measure.prod_prod, measure_univ, one_mul]
  rfl

theorem seedGoodMass (R : Measure Seed) (law : Measure X) [IsProbabilityMeasure R] [IsProbabilityMeasure law]
    (good : Set X) : (R.prod law).real (Prod.snd ⁻¹' good) = law.real good := by
  have hEq : (Prod.snd ⁻¹' good : Set (Seed × X)) = Set.univ ×ˢ good := by ext x; simp
  rw [hEq, measureReal_def, Measure.prod_prod, measure_univ, one_mul]
  rfl

end Seed

end
end FrontierRL.Offline.LogEvent
namespace FrontierRL.Offline.LogEvent

open MeasureTheory Set
open scoped BigOperators
open Transfer FullLaw

noncomputable section

variable {A n : ℕ}

-- A physical reward log may differ from the common centered coordinates by a
-- known fixed reference, e.g. the scalar 1/2 on every arm.
def translatedGood (ref : Fin A → ℝ) (good : Set (RawLog A n)) : Set (RawLog A n) :=
  mapSampleLog (translateDraw (fun i => -ref i)) n ⁻¹' good

theorem translatedGoodMeasurable (ref : Fin A → ℝ) (good : Set (RawLog A n)) (hgood : MeasurableSet good) :
    MeasurableSet (translatedGood ref good) := hgood.preimage
      (mapSampleLogMeasurable _ (translateDrawMeasurable _ (measurable_of_finite _)) n)

theorem translatedGoodMass (law : Measure (RawLog A n)) (ref : Fin A → ℝ) (good : Set (RawLog A n))
    (hgood : MeasurableSet good) :
    (law.map (mapSampleLog (translateDraw ref) n)).real (translatedGood ref good) = law.real good := by
  have hForward := mapSampleLogMeasurable _ (translateDrawMeasurable ref (measurable_of_finite ref)) n
  rw [measureReal_def, Measure.map_apply hForward (translatedGoodMeasurable ref good hgood)]
  have hpre : mapSampleLog (translateDraw ref) n ⁻¹' translatedGood ref good = good := by
    ext data
    change mapSampleLog (translateDraw (fun i => -ref i)) n (mapSampleLog (translateDraw ref) n data) ∈ good ↔ data ∈ good
    rw [untranslateLog]
  rw [hpre]
  rfl

theorem translatedGoodFailure (law : Measure (RawLog A n)) (ref : Fin A → ℝ) (good : Set (RawLog A n))
    (hgood : MeasurableSet good) :
    (law.map (mapSampleLog (translateDraw ref) n)).real (translatedGood ref good)ᶜ = law.real goodᶜ := by
  have hEq : (translatedGood ref good)ᶜ = translatedGood ref goodᶜ := rfl
  rw [hEq]
  exact translatedGoodMass law ref goodᶜ hgood.compl

end
end FrontierRL.Offline.LogEvent

namespace FrontierRL.Offline.Confidence

open MeasureTheory
noncomputable section

theorem sinh_le_mul_cosh (x : ℝ) (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  let f : ℝ → ℝ := fun y => y * Real.cosh y - Real.sinh y
  have hd : ∀ y, HasDerivAt f (y * Real.sinh y) y := by
    intro y
    have hd' := ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
    convert hd' using 1
    simp only [id_eq, one_mul]
    ring
  have hD : Differentiable ℝ f := fun y => (hd y).differentiableAt
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hD.continuous.continuousOn hD.differentiableOn
      (fun y hy => by
        rw [(hd y).deriv]
        have hy0 : 0 ≤ y := Set.mem_Ici.mp (interior_subset hy)
        exact mul_nonneg hy0 (Real.sinh_nonneg_iff.mpr hy0))
  have h := hm (show (0 : ℝ) ∈ Set.Ici 0 by simp) (show x ∈ Set.Ici 0 from hx) hx
  have hf : 0 ≤ f x := by simpa [f] using h
  exact sub_nonneg.mp hf

theorem coshBound (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → Real.cosh y ≤ Real.exp (y ^ 2 / 2) := by
    intro y hy
    let f : ℝ → ℝ := fun z => Real.exp (-(z ^ 2 / 2)) * Real.cosh z
    have hd : ∀ z, HasDerivAt f
        (Real.exp (-(z ^ 2 / 2)) * (Real.sinh z - z * Real.cosh z)) z := by
      intro z
      have hpoly : HasDerivAt (fun u : ℝ => -(u ^ 2 / 2)) (-z) z := by
        have h := (((hasDerivAt_id z).pow 2).div_const 2).neg
        convert h using 1
        simp only [id_eq]
        ring
      have he := (Real.hasDerivAt_exp (-(z ^ 2 / 2))).comp z hpoly
      have hp := he.mul (Real.hasDerivAt_cosh z)
      convert hp using 1
      simp only [Function.comp_apply]
      ring
    have hD : Differentiable ℝ f := fun z => (hd z).differentiableAt
    have hm : AntitoneOn f (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0) hD.continuous.continuousOn hD.differentiableOn
        (fun z hz => by
          rw [(hd z).deriv]
          have hz0 : 0 ≤ z := Set.mem_Ici.mp (interior_subset hz)
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
            (sub_nonpos.mpr (sinh_le_mul_cosh z hz0)))
    have h := hm (show (0 : ℝ) ∈ Set.Ici 0 by simp) (show y ∈ Set.Ici 0 from hy) hy
    have h1 : Real.exp (-(y ^ 2 / 2)) * Real.cosh y ≤ 1 := by simpa [f] using h
    rw [Real.exp_neg, mul_comm, ← div_eq_mul_inv] at h1
    exact (div_le_one (Real.exp_pos _)).mp h1
  by_cases hx : 0 ≤ x
  · exact hnonneg x hx
  · simpa only [Real.cosh_neg, neg_sq] using hnonneg (-x) (by linarith)

variable {O : Type} [MeasurableSpace O]

-- A centered variable bounded in absolute value by one has variance
-- proxy one. Combining with independent reward noise permits proxy two.
theorem boundedCenteredMGF (mu : Measure O) [IsProbabilityMeasure mu]
    (X : O → ℝ) (hX : Measurable X) (hBound : ∀ x, |X x| ≤ 1)
    (hCenter : (∫ x, X x ∂mu) = 0) : ScaledMGF mu X 1 1 := by
  intro lambda
  have hi : Integrable X mu := Integrable.of_bound hX.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hBound x)
  have hExp : Integrable (fun x => Real.exp (lambda * X x)) mu := by
    apply Integrable.of_bound
      (Real.continuous_exp.measurable.comp (measurable_const.mul hX)).aestronglyMeasurable
      (Real.exp |lambda|)
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs]
    change |Real.exp (lambda * X x)| ≤ Real.exp |lambda|
    rw [abs_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    calc
      lambda * X x ≤ |lambda * X x| := le_abs_self _
      _ = |lambda| * |X x| := abs_mul _ _
      _ ≤ |lambda| := by
        simpa using mul_le_mul_of_nonneg_left (hBound x) (abs_nonneg lambda)
  let rhs : O → ℝ := fun x => Real.cosh lambda + X x * Real.sinh lambda
  have hRhs : Integrable rhs mu := (integrable_const _).add (hi.mul_const _)
  have hpoint : ∀ x, Real.exp (lambda * X x) ≤ rhs x := by
    intro x
    rw [mul_comm lambda]
    exact Real.exp_mul_le_cosh_add_mul_sinh (hBound x) lambda
  refine ⟨hExp, ?_⟩
  calc
    (∫ x, Real.exp (lambda * X x) ∂mu) ≤ ∫ x, rhs x ∂mu :=
      integral_mono hExp hRhs hpoint
    _ = Real.cosh lambda := by
      unfold rhs
      rw [integral_add (integrable_const _) (hi.mul_const _), integral_mul_const, hCenter]
      simp
    _ ≤ 1 * Real.exp (1 * lambda ^ 2 / 2) := by simpa using coshBound lambda

theorem boundedMeanPlusNoise {Y : Type} [MeasurableSpace Y]
    (mu : Measure O) [IsProbabilityMeasure mu] (nu : Measure Y) [IsProbabilityMeasure nu]
    (centeredMean : O → ℝ) (noise : Y → ℝ)
    (hX : Measurable centeredMean) (hBound : ∀ x, |centeredMean x| ≤ 1)
    (hCenter : (∫ x, centeredMean x ∂mu) = 0) (hNoise : ScaledMGF nu noise 1 1) :
    ScaledMGF (mu.prod nu) (fun pair => centeredMean pair.1 + noise pair.2) 2 1 := by
  simpa only [one_add_one_eq_two] using productMGF mu nu centeredMean noise 1 1
    (boundedCenteredMGF mu centeredMean hX hBound hCenter) hNoise

end
end FrontierRL.Offline.Confidence

namespace FrontierRL.Offline.Accept
open MeasureTheory
open Confidence
noncomputable section

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

theorem scaledProduct (mu : Measure Ω) [IsFiniteMeasure mu]
    (nu : Measure Y) [IsFiniteMeasure nu] (X : Ω → ℝ) (Z : Y → ℝ)
    (v w q r : ℝ) (hq : 0 ≤ q)
    (hX : ScaledMGF mu X v q) (hZ : ScaledMGF nu Z w r) :
    ScaledMGF (mu.prod nu) (fun pair => X pair.1 + Z pair.2) (v + w) (q * r) := by
  intro lambda
  have heq : (fun pair : Ω × Y => Real.exp (lambda * (X pair.1 + Z pair.2))) =
      (fun pair : Ω × Y => Real.exp (lambda * X pair.1) * Real.exp (lambda * Z pair.2)) := by
    funext pair
    rw [mul_add, Real.exp_add]
  rw [heq]
  refine ⟨(hX lambda).1.mul_prod (hZ lambda).1, ?_⟩
  rw [integral_prod_mul (fun x => Real.exp (lambda * X x))
    (fun z => Real.exp (lambda * Z z))]
  have h2 : 0 ≤ (∫ z, Real.exp (lambda * Z z) ∂nu) :=
    integral_nonneg (fun _ => Real.exp_nonneg _)
  calc
    (∫ x, Real.exp (lambda * X x) ∂mu) * (∫ z, Real.exp (lambda * Z z) ∂nu)
        ≤ (q * Real.exp (v * lambda ^ 2 / 2)) * (r * Real.exp (w * lambda ^ 2 / 2)) :=
      mul_le_mul (hX lambda).2 (hZ lambda).2 h2 (mul_nonneg hq (Real.exp_nonneg _))
    _ = (q * r) * Real.exp ((v + w) * lambda ^ 2 / 2) := by
      rw [show (v + w) * lambda ^ 2 / 2 =
        v * lambda ^ 2 / 2 + w * lambda ^ 2 / 2 by ring, Real.exp_add]
      ring

theorem restrictedProduct (mu : Measure Ω) [IsFiniteMeasure mu]
    (nu : Measure Y) [IsFiniteMeasure nu] (E : Set Ω) (F : Set Y)
    (X : Ω → ℝ) (Z : Y → ℝ) (v w : ℝ)
    (hX : ScaledMGF (mu.restrict E) X v (mu.real E))
    (hZ : ScaledMGF (nu.restrict F) Z w (nu.real F)) :
    ScaledMGF ((mu.prod nu).restrict (E ×ˢ F))
      (fun pair => X pair.1 + Z pair.2) (v + w) ((mu.prod nu).real (E ×ˢ F)) := by
  have hm : (mu.prod nu).real (E ×ˢ F) = mu.real E * nu.real F := by
    simp [measureReal_def, ENNReal.toReal_mul]
  rw [← Measure.prod_restrict, hm]
  exact scaledProduct (mu.restrict E) (nu.restrict F) X Z v w
    (mu.real E) (nu.real F) measureReal_nonneg hX hZ

theorem restrictedUnion (mu : Measure Ω) [IsFiniteMeasure mu] (E F : Set Ω)
    (X : Ω → ℝ) (v : ℝ) (hdis : Disjoint E F) (hF : MeasurableSet F)
    (hE : ScaledMGF (mu.restrict E) X v (mu.real E))
    (hFmgf : ScaledMGF (mu.restrict F) X v (mu.real F)) :
    ScaledMGF (mu.restrict (E ∪ F)) X v (mu.real (E ∪ F)) := by
  rw [Measure.restrict_union hdis hF, measureReal_union hdis hF (measure_ne_top mu _)
    (measure_ne_top mu _)]
  intro lambda
  refine ⟨(hE lambda).1.add_measure (hFmgf lambda).1, ?_⟩
  rw [integral_add_measure (hE lambda).1 (hFmgf lambda).1, add_mul]
  exact add_le_add (hE lambda).2 (hFmgf lambda).2

theorem restrictedZero (mu : Measure Ω) [IsFiniteMeasure mu] (E : Set Ω)
    (hE : MeasurableSet E) (X : Ω → ℝ) (hZero : ∀ x ∈ E, X x = 0) :
    ScaledMGF (mu.restrict E) X 0 (mu.real E) := by
  intro lambda
  have heq : (fun x => Real.exp (lambda * X x)) =ᵐ[mu.restrict E] fun _ => (1 : ℝ) := by
    filter_upwards [ae_restrict_mem hE] with x hx
    simp [hZero x hx]
  refine ⟨(integrable_congr heq).2 (integrable_const _), ?_⟩
  rw [integral_congr_ae heq]
  simp

def fiber (E : Set Ω) [DecidablePred (· ∈ E)] (n k : ℕ) : Set (SampleSpace Ω n) :=
  iidCount E n ⁻¹' {k}

omit [MeasurableSpace Ω] in
theorem fiberZero (E : Set Ω) [DecidablePred (· ∈ E)] (n : ℕ) :
    fiber E (n + 1) 0 = Eᶜ ×ˢ fiber E n 0 := by
  ext x
  change (if x.1 ∈ E then 1 else 0) + iidCount E n x.2 = 0 ↔
    x.1 ∉ E ∧ iidCount E n x.2 = 0
  by_cases h : x.1 ∈ E <;> simp [h]

omit [MeasurableSpace Ω] in
theorem fiberSucc (E : Set Ω) [DecidablePred (· ∈ E)] (n k : ℕ) :
    fiber E (n + 1) (k + 1) =
      (E ×ˢ fiber E n k) ∪ (Eᶜ ×ˢ fiber E n (k + 1)) := by
  ext x
  change (if x.1 ∈ E then 1 else 0) + iidCount E n x.2 = k + 1 ↔
    (x.1 ∈ E ∧ iidCount E n x.2 = k) ∨
      (x.1 ∉ E ∧ iidCount E n x.2 = k + 1)
  by_cases h : x.1 ∈ E
  · simp [h]
    omega
  · simp [h]

theorem iidCountMeasurable (E : Set Ω) [DecidablePred (· ∈ E)] (hE : MeasurableSet E)
    (n : ℕ) : Measurable (iidCount E n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun x : Ω × SampleSpace Ω n =>
      (if x.1 ∈ E then (1 : ℕ) else 0) + iidCount E n x.2)
    have h : Measurable (fun x : Ω => if x ∈ E then (1 : ℕ) else 0) :=
      measurable_const.piecewise hE measurable_const
    exact (h.comp measurable_fst).add (ih.comp measurable_snd)

theorem iidSumMeasurable (X : Ω → ℝ) (hX : Measurable X) (n : ℕ) :
    Measurable (iidSum X n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun x : Ω × SampleSpace Ω n => X x.1 + iidSum X n x.2)
    exact (hX.comp measurable_fst).add (ih.comp measurable_snd)

theorem fiberMeasurable (E : Set Ω) [DecidablePred (· ∈ E)] (hE : MeasurableSet E)
    (n k : ℕ) : MeasurableSet (fiber E n k) :=
  (iidCountMeasurable E hE n) (measurableSet_singleton k)

-- Conditioning on the number accepted introduces no extra distribution assumption.
-- Induct on the first acceptance decision, using product restriction and the
-- disjoint decomposition of each count fiber.
theorem iidCountFiberMGF (mu : Measure Ω) [IsProbabilityMeasure mu]
    (E : Set Ω) [DecidablePred (· ∈ E)] (hE : MeasurableSet E)
    (X : Ω → ℝ) (v : ℝ)
    (hA : ScaledMGF (mu.restrict E) X v (mu.real E))
    (hR : ScaledMGF (mu.restrict Eᶜ) X 0 (mu.real Eᶜ))
    (n k : ℕ) :
    ScaledMGF ((iidLaw mu n).restrict (fiber E n k)) (iidSum X n)
      (v * (k : ℝ)) ((iidLaw mu n).real (fiber E n k)) := by
  induction n generalizing k with
  | zero =>
    letI := iidProbability mu 0
    by_cases hk : k = 0
    · subst k
      have hF : fiber E 0 0 = Set.univ := by ext x; simp [fiber, iidCount]
      rw [hF, Measure.restrict_univ, measureReal_univ_eq_one]
      intro lambda
      simp [iidSum]
    · have hF : fiber E 0 k = ∅ := by
        ext x
        simp [fiber, iidCount, Ne.symm hk]
      rw [hF, Measure.restrict_empty, measureReal_empty]
      intro lambda
      simp
  | succ n ih =>
    letI := iidProbability mu n
    cases k with
    | zero =>
      rw [fiberZero E n]
      change ScaledMGF ((mu.prod (iidLaw mu n)).restrict (Eᶜ ×ˢ fiber E n 0))
        (fun pair => X pair.1 + iidSum X n pair.2)
        (v * (0 : ℕ)) ((mu.prod (iidLaw mu n)).real (Eᶜ ×ˢ fiber E n 0))
      simpa only [zero_add] using restrictedProduct mu (iidLaw mu n)
        Eᶜ (fiber E n 0) X (iidSum X n) 0 (v * (0 : ℕ)) hR (ih 0)
    | succ k =>
      rw [fiberSucc E n k]
      let left : Set (Ω × SampleSpace Ω n) := E ×ˢ fiber E n k
      let right : Set (Ω × SampleSpace Ω n) := Eᶜ ×ˢ fiber E n (k + 1)
      let sum : Ω × SampleSpace Ω n → ℝ := fun pair => X pair.1 + iidSum X n pair.2
      have hLeft : ScaledMGF ((mu.prod (iidLaw mu n)).restrict left) sum
          (v * ((k + 1 : ℕ) : ℝ)) ((mu.prod (iidLaw mu n)).real left) := by
        have heq : v + v * (k : ℝ) = v * ((k + 1 : ℕ) : ℝ) := by
          push_cast
          ring
        rw [← heq]
        exact restrictedProduct mu (iidLaw mu n) E (fiber E n k)
          X (iidSum X n) v (v * (k : ℝ)) hA (ih k)
      have hRight : ScaledMGF ((mu.prod (iidLaw mu n)).restrict right) sum
          (v * ((k + 1 : ℕ) : ℝ)) ((mu.prod (iidLaw mu n)).real right) := by
        simpa only [zero_add] using restrictedProduct mu (iidLaw mu n)
          Eᶜ (fiber E n (k + 1)) X (iidSum X n) 0 (v * ((k + 1 : ℕ) : ℝ))
          hR (ih (k + 1))
      have hdis : Disjoint left right := by
        rw [Set.disjoint_left]
        intro x hx hy
        exact hy.1 hx.1
      change ScaledMGF ((mu.prod (iidLaw mu n)).restrict (left ∪ right)) sum
        (v * ((k + 1 : ℕ) : ℝ)) ((mu.prod (iidLaw mu n)).real (left ∪ right))
      exact restrictedUnion (mu.prod (iidLaw mu n)) left right sum
        (v * ((k + 1 : ℕ) : ℝ)) hdis (hE.compl.prod (fiberMeasurable E hE n (k + 1)))
        hLeft hRight

-- Concrete iid random-count concentration with only a one-trial accepted
-- reward mgf and deterministic zero on the rejected event.
theorem iidSelectedMeanTail (mu : Measure Ω) [IsProbabilityMeasure mu]
    (E : Set Ω) [DecidablePred (· ∈ E)] (hE : MeasurableSet E)
    (X : Ω → ℝ) (hX : Measurable X) (v lower a : ℝ) (n : ℕ)
    (hv : 0 < v) (hlower : 0 < lower) (ha : 0 < a)
    (hLower : lower ≤ (n : ℝ) * mu.real E / 2)
    (hA : ScaledMGF (mu.restrict E) X v (mu.real E))
    (hR : ∀ x ∈ Eᶜ, X x = 0) :
    (iidLaw mu n).real {x | (iidCount E n x : ℝ) < lower ∨
      a ≤ |iidSum X n x| / (iidCount E n x : ℝ)} ≤
      Real.exp (-((n : ℝ) * mu.real E / 8)) +
        2 * Real.exp (-(lower * a ^ 2 / (2 * v))) := by
  letI := iidProbability mu n
  have hp : mu.real E ≤ 1 := by
    calc
      mu.real E ≤ mu.real Set.univ := measureReal_mono (Set.subset_univ _) (measure_ne_top mu _)
      _ = 1 := measureReal_univ_eq_one
  have hm := iidBinomialMGF mu E hE n
  exact randomCountTail (iidLaw mu n) (iidCount E n) (iidSum X n) n (mu.real E)
    v lower a (iidCountMeasurable E hE n) (iidSumMeasurable X hX n)
    (iidCount_le E n) measureReal_nonneg hp hv hlower ha hLower hm.1 hm.2
    (fun k _ _ => iidCountFiberMGF mu E hE X v hA
      (restrictedZero mu Eᶜ hE.compl X hR) n k)

end
end FrontierRL.Offline.Accept

namespace FrontierRL.Offline.Accept
open MeasureTheory
open Confidence
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
variable [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)]

-- A rejected record is collapsed to none; only accepted records retain the arm.
def acceptProbability (S : Finset I) (p : I → ℝ) (z n : ℝ) (i : I) : ℝ :=
  if i ∈ S then z / (n * p i) else 0

def acceptanceTotal (S : Finset I) (z n : ℝ) : ℝ := (S.card : ℝ) * (z / n)

def uniformArmLaw (S : Finset I) : Measure (Option I) :=
  ∑ i ∈ S, ENNReal.ofReal (1 / (S.card : ℝ)) • Measure.dirac (some i)

def collapsedLaw (S : Finset I) (p : I → ℝ) (z n : ℝ) : Measure (Option I) :=
  ENNReal.ofReal (∑ i : I, p i * (1 - acceptProbability S p z n i)) •
    Measure.dirac none +
    ∑ i : I, ENNReal.ofReal (p i * acceptProbability S p z n i) • Measure.dirac (some i)

omit [Fintype I] [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)] in
theorem acceptProbability_bounds (S : Finset I) (p : I → ℝ) (z n : ℝ)
    (hn : 0 < n) (hz : 0 ≤ z) (hp : ∀ i, 0 < p i)
    (hcap : ∀ i ∈ S, z ≤ n * p i) (i : I) :
    0 ≤ acceptProbability S p z n i ∧ acceptProbability S p z n i ≤ 1 := by
  by_cases hi : i ∈ S
  · have h := Upper.rejection_weight (p i) z n (hp i) hn hz (hcap i hi)
    simpa [acceptProbability, hi] using And.intro h.1 h.2.1
  · simp [acceptProbability, hi]

omit [Fintype I] [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)] in
theorem acceptedMass (S : Finset I) (p : I → ℝ) (z n : ℝ)
    (hn : 0 < n) (hp : ∀ i, 0 < p i) (i : I) :
    p i * acceptProbability S p z n i = if i ∈ S then z / n else 0 := by
  by_cases hi : i ∈ S
  · simp only [acceptProbability, hi, if_true]
    have hpi := hp i
    field_simp
  · simp [acceptProbability, hi]

omit [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)] in
theorem acceptanceTotal_eq (S : Finset I) (p : I → ℝ) (z n : ℝ)
    (hn : 0 < n) (hp : ∀ i, 0 < p i) :
    (∑ i : I, p i * acceptProbability S p z n i) = acceptanceTotal S z n := by
  calc
    (∑ i : I, p i * acceptProbability S p z n i) =
        ∑ i ∈ S, p i * acceptProbability S p z n i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hi
      simp [acceptProbability, hi]
    _ = ∑ _i ∈ S, z / n := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [acceptedMass S p z n hn hp i, hi]
    _ = acceptanceTotal S z n := by simp [acceptanceTotal, nsmul_eq_mul]

omit [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)] in
theorem acceptanceTotal_bounds (S : Finset I) (p : I → ℝ) (z n : ℝ)
    (hn : 0 < n) (hz : 0 ≤ z) (hp : ∀ i, 0 < p i)
    (hcap : ∀ i ∈ S, z ≤ n * p i) (hmass : ∑ i : I, p i = 1) :
    0 ≤ acceptanceTotal S z n ∧ acceptanceTotal S z n ≤ 1 := by
  have hle : (∑ i : I, p i * acceptProbability S p z n i) ≤ ∑ i : I, p i := by
    apply Finset.sum_le_sum
    intro i _
    simpa using mul_le_mul_of_nonneg_left
      (acceptProbability_bounds S p z n hn hz hp hcap i).2 (hp i).le
  rw [acceptanceTotal_eq S p z n hn hp, hmass] at hle
  exact ⟨by unfold acceptanceTotal; positivity, hle⟩

omit [Fintype I] [DecidableEq I] [MeasurableSingletonClass (Option I)] in
theorem uniformArmProbability (S : Finset I) (hS : S.Nonempty) :
    IsProbabilityMeasure (uniformArmLaw S) := by
  constructor
  have hcard : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  unfold uniformArmLaw
  rw [Measure.finset_sum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  simp [nsmul_eq_mul, hcard.ne']

omit [MeasurableSingletonClass (Option I)] in
theorem acceptedLawDecomposition (S : Finset I) (p : I → ℝ) (z n : ℝ)
    (hS : S.Nonempty) (hn : 0 < n) (hz : 0 ≤ z) (hp : ∀ i, 0 < p i)
    (hcap : ∀ i ∈ S, z ≤ n * p i) (hmass : ∑ i : I, p i = 1) :
    collapsedLaw S p z n =
      ENNReal.ofReal (1 - acceptanceTotal S z n) • Measure.dirac none +
      ENNReal.ofReal (acceptanceTotal S z n) • uniformArmLaw S := by
  have hbound := acceptanceTotal_bounds S p z n hn hz hp hcap hmass
  have hcard : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hreject : (∑ i : I, p i * (1 - acceptProbability S p z n i)) =
      1 - acceptanceTotal S z n := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [hmass, acceptanceTotal_eq S p z n hn hp]
  have hmeasure : (∑ i : I, ENNReal.ofReal (p i * acceptProbability S p z n i) •
        Measure.dirac (some i)) =
      ∑ i ∈ S, ENNReal.ofReal (z / n) • Measure.dirac (some i) := by
    calc
      (∑ i : I, ENNReal.ofReal (p i * acceptProbability S p z n i) • Measure.dirac (some i))
          = ∑ i ∈ S, ENNReal.ofReal (p i * acceptProbability S p z n i) •
              Measure.dirac (some i) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ S)
        intro i _ hi
        simp [acceptProbability, hi]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [acceptedMass S p z n hn hp i, hi]
  unfold collapsedLaw
  rw [hreject, hmeasure, uniformArmLaw, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul, ← ENNReal.ofReal_mul hbound.1]
  congr 2
  unfold acceptanceTotal
  field_simp

omit [MeasurableSingletonClass (Option I)] in
theorem collapsedProbability (S : Finset I) (p : I → ℝ) (z n : ℝ)
    (hS : S.Nonempty) (hn : 0 < n) (hz : 0 ≤ z) (hp : ∀ i, 0 < p i)
    (hcap : ∀ i ∈ S, z ≤ n * p i) (hmass : ∑ i : I, p i = 1) :
    IsProbabilityMeasure (collapsedLaw S p z n) := by
  letI := uniformArmProbability S hS
  have hbound := acceptanceTotal_bounds S p z n hn hz hp hcap hmass
  rw [acceptedLawDecomposition S p z n hS hn hz hp hcap hmass]
  constructor
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hbound.2) hbound.1, sub_add_cancel]
  norm_num

def acceptedArmSet : Set (Option I) := {i | i ≠ none}

omit [Fintype I] [DecidableEq I] in
theorem acceptedArmSet_measurable : MeasurableSet (acceptedArmSet (I := I)) := by
  change MeasurableSet ({none}ᶜ : Set (Option I))
  exact (measurableSet_singleton none).compl

omit [Fintype I] [DecidableEq I] in
theorem uniformArmSupport (S : Finset I) :
    (uniformArmLaw S).restrict acceptedArmSet = uniformArmLaw S := by
  classical
  ext E hE
  rw [Measure.restrict_apply hE]
  simp only [uniformArmLaw, Measure.finset_sum_apply, Measure.smul_apply, Measure.dirac_apply]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : some i ∈ E <;> simp [Set.indicator, acceptedArmSet, h]

theorem acceptedArmRestriction (S : Finset I) (p : I → ℝ) (z n : ℝ)
    (hS : S.Nonempty) (hn : 0 < n) (hz : 0 ≤ z) (hp : ∀ i, 0 < p i)
    (hcap : ∀ i ∈ S, z ≤ n * p i) (hmass : ∑ i : I, p i = 1) :
    (collapsedLaw S p z n).restrict acceptedArmSet =
      ENNReal.ofReal (acceptanceTotal S z n) • uniformArmLaw S := by
  classical
  rw [acceptedLawDecomposition S p z n hS hn hz hp hcap hmass,
    Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
    uniformArmSupport, restrict_dirac]
  simp [acceptedArmSet]

def acceptedEvent : Set (Option I × ℝ) := acceptedArmSet ×ˢ Set.univ

omit [Fintype I] [DecidableEq I] in
theorem acceptedEvent_measurable : MeasurableSet (acceptedEvent (I := I)) :=
  acceptedArmSet_measurable.prod MeasurableSet.univ

-- A conditional measure is identified by scaling its probability law by the
-- strictly positive probability of the conditioning event.
theorem acceptedRewardLaw (S : Finset I) (p : I → ℝ) (z n : ℝ)
    (noise : Measure ℝ) [IsProbabilityMeasure noise]
    (hS : S.Nonempty) (hn : 0 < n) (hz : 0 ≤ z) (hp : ∀ i, 0 < p i)
    (hcap : ∀ i ∈ S, z ≤ n * p i) (hmass : ∑ i : I, p i = 1) :
    ((collapsedLaw S p z n).prod noise).restrict acceptedEvent =
      ENNReal.ofReal (acceptanceTotal S z n) • (uniformArmLaw S).prod noise := by
  letI := collapsedProbability S p z n hS hn hz hp hcap hmass
  unfold acceptedEvent
  rw [← Measure.prod_restrict, Measure.restrict_univ,
    acceptedArmRestriction S p z n hS hn hz hp hcap hmass, Measure.prod_smul_left]

theorem acceptedEvent_mass (S : Finset I) (p : I → ℝ) (z n : ℝ)
    (noise : Measure ℝ) [IsProbabilityMeasure noise]
    (hS : S.Nonempty) (hn : 0 < n) (hz : 0 ≤ z) (hp : ∀ i, 0 < p i)
    (hcap : ∀ i ∈ S, z ≤ n * p i) (hmass : ∑ i : I, p i = 1) :
    ((collapsedLaw S p z n).prod noise).real acceptedEvent = acceptanceTotal S z n := by
  letI := uniformArmProbability S hS
  have hbound := acceptanceTotal_bounds S p z n hn hz hp hcap hmass
  rw [← measureReal_restrict_apply_univ,
    acceptedRewardLaw S p z n noise hS hn hz hp hcap hmass,
    measureReal_ennreal_smul_apply, measureReal_univ_eq_one, mul_one,
    ENNReal.toReal_ofReal hbound.1]

theorem acceptedRewardNormalized (S : Finset I) (p : I → ℝ) (z n : ℝ)
    (noise : Measure ℝ) [IsProbabilityMeasure noise]
    (hS : S.Nonempty) (hn : 0 < n) (hz : 0 < z) (hp : ∀ i, 0 < p i)
    (hcap : ∀ i ∈ S, z ≤ n * p i) (hmass : ∑ i : I, p i = 1) :
    (ENNReal.ofReal (acceptanceTotal S z n))⁻¹ •
      (((collapsedLaw S p z n).prod noise).restrict acceptedEvent) =
      (uniformArmLaw S).prod noise := by
  have hcard : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hq : 0 < acceptanceTotal S z n := by unfold acceptanceTotal; positivity
  rw [acceptedRewardLaw S p z n noise hS hn hz.le hp hcap hmass, smul_smul,
    ENNReal.inv_mul_cancel (by simp [hq]) ENNReal.ofReal_ne_top, one_smul]

omit [Fintype I] [DecidableEq I] in
theorem uniformArmSingleton (S : Finset I) (i : I) (hi : i ∈ S) :
    uniformArmLaw S {some i} = ENNReal.ofReal (1 / (S.card : ℝ)) := by
  classical
  rw [uniformArmLaw, Measure.finset_sum_apply]
  rw [Finset.sum_eq_single i]
  · simp [Measure.smul_apply]
  · intro j _ hj
    have hne : (some j : Option I) ≠ some i := by simpa using hj
    simp [Measure.smul_apply, Set.indicator, hne]
  · intro h
    exact (h hi).elim

theorem normalizedAcceptedArmMass (S : Finset I) (p : I → ℝ) (z n : ℝ)
    (noise : Measure ℝ) [IsProbabilityMeasure noise]
    (hS : S.Nonempty) (hn : 0 < n) (hz : 0 < z) (hp : ∀ i, 0 < p i)
    (hcap : ∀ i ∈ S, z ≤ n * p i) (hmass : ∑ i : I, p i = 1)
    (i : I) (hi : i ∈ S) :
    ((ENNReal.ofReal (acceptanceTotal S z n))⁻¹ •
      (((collapsedLaw S p z n).prod noise).restrict acceptedEvent))
      ({some i} ×ˢ Set.univ) = ENNReal.ofReal (1 / (S.card : ℝ)) := by
  letI := uniformArmProbability S hS
  rw [acceptedRewardNormalized S p z n noise hS hn hz hp hcap hmass,
    Measure.prod_prod, measure_univ, mul_one, uniformArmSingleton S i hi]

end
end FrontierRL.Offline.Accept

namespace FrontierRL.Offline.Accept
open MeasureTheory
open Confidence
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
variable [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)]

def centeredArm (mean : I → ℝ) (v : ℝ) : Option I → ℝ
  | none => 0
  | some i => mean i - v

omit [Fintype I] [DecidableEq I] [MeasurableSpace (Option I)]
  [MeasurableSingletonClass (Option I)] in
theorem averageRange (S : Finset I) (mean : I → ℝ) (hS : S.Nonempty)
    (hmean : ∀ i, 0 ≤ mean i ∧ mean i ≤ 1) :
    0 ≤ Upper.value S mean ∧ Upper.value S mean ≤ 1 := by
  have hcard : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  constructor
  · unfold Upper.value
    exact div_nonneg (Finset.sum_nonneg fun i _ => (hmean i).1) hcard.le
  · unfold Upper.value
    apply (div_le_one hcard).2
    calc
      ∑ i ∈ S, mean i ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hmean i).2
      _ = (S.card : ℝ) := by simp

omit [Fintype I] [DecidableEq I] [MeasurableSpace (Option I)]
  [MeasurableSingletonClass (Option I)] in
theorem centeredArmBound (S : Finset I) (mean : I → ℝ) (hS : S.Nonempty)
    (hmean : ∀ i, 0 ≤ mean i ∧ mean i ≤ 1) :
    ∀ x, |centeredArm mean (Upper.value S mean) x| ≤ 1 := by
  have h := averageRange S mean hS hmean
  intro x
  cases x with
  | none => simp [centeredArm]
  | some i =>
    change |mean i - Upper.value S mean| ≤ 1
    exact abs_le.mpr ⟨by linarith [(hmean i).1, h.2], by linarith [(hmean i).2, h.1]⟩

omit [Fintype I] [DecidableEq I] in
theorem uniformArmCenter (S : Finset I) (mean : I → ℝ) (hS : S.Nonempty) :
    (∫ x, centeredArm mean (Upper.value S mean) x ∂uniformArmLaw S) = 0 := by
  have hcard : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hint : ∀ i ∈ S, Integrable (centeredArm mean (Upper.value S mean))
      (ENNReal.ofReal (1 / (S.card : ℝ)) • Measure.dirac (some i)) := by
    intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [uniformArmLaw, integral_finset_sum_measure hint]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal (show 0 ≤ 1 / (S.card : ℝ) by positivity),
    smul_eq_mul, integral_dirac, centeredArm]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  unfold Upper.value
  field_simp
  ring

def maskedReward (mean : I → ℝ) (v : ℝ) (pair : Option I × ℝ) : ℝ := by
  classical
  exact if pair ∈ acceptedEvent then centeredArm mean v pair.1 + pair.2 else 0

omit [DecidableEq I] in
theorem maskedReward_measurable (mean : I → ℝ) (v : ℝ) :
    Measurable (maskedReward mean v) := by
  classical
  have h1 : Measurable (centeredArm mean v) := measurable_of_finite _
  exact ((h1.comp measurable_fst).add measurable_snd).piecewise
    acceptedEvent_measurable measurable_const

omit [Fintype I] [DecidableEq I] [MeasurableSpace (Option I)]
  [MeasurableSingletonClass (Option I)] in
theorem maskedReward_zero (mean : I → ℝ) (v : ℝ) (x : Option I × ℝ) (hx : x ∈ acceptedEventᶜ) :
    maskedReward mean v x = 0 := by
  classical
  change x ∉ acceptedEvent at hx
  simp [maskedReward, hx]

-- The one-trial accepted reward is a uniform mean variation plus independent noise.
theorem acceptedRewardMgf (S : Finset I) (p : I → ℝ) (z n : ℝ)
    (noise : Measure ℝ) [IsProbabilityMeasure noise]
    (mean : I → ℝ) (hmean : ∀ i, 0 ≤ mean i ∧ mean i ≤ 1)
    (hNoise : ScaledMGF noise id 1 1)
    (hS : S.Nonempty) (hn : 0 < n) (hz : 0 ≤ z) (hp : ∀ i, 0 < p i)
    (hcap : ∀ i ∈ S, z ≤ n * p i) (hmass : ∑ i : I, p i = 1) :
    ScaledMGF (((collapsedLaw S p z n).prod noise).restrict acceptedEvent)
      (maskedReward mean (Upper.value S mean)) 2
      (((collapsedLaw S p z n).prod noise).real acceptedEvent) := by
  letI := uniformArmProbability S hS
  letI := collapsedProbability S p z n hS hn hz hp hcap hmass
  let v := Upper.value S mean
  let actual := (collapsedLaw S p z n).prod noise
  let q := acceptanceTotal S z n
  let accepted := actual.restrict acceptedEvent
  let conditional := (uniformArmLaw S).prod noise
  let full : Option I × ℝ → ℝ := fun x => centeredArm mean v x.1 + x.2
  have hq : 0 ≤ q := (acceptanceTotal_bounds S p z n hn hz hp hcap hmass).1
  have hlaw : accepted = ENNReal.ofReal q • conditional :=
    acceptedRewardLaw S p z n noise hS hn hz hp hcap hmass
  have hmass' : actual.real acceptedEvent = q :=
    acceptedEvent_mass S p z n noise hS hn hz hp hcap hmass
  have hmgf : ScaledMGF conditional full 2 1 :=
    boundedMeanPlusNoise (uniformArmLaw S) noise (centeredArm mean v) id
      (measurable_of_finite _) (centeredArmBound S mean hS hmean)
      (uniformArmCenter S mean hS) hNoise
  have heq : maskedReward mean v =ᵐ[accepted] full := by
    classical
    filter_upwards [ae_restrict_mem (μ := actual) acceptedEvent_measurable] with x hx
    simp [maskedReward, full, hx]
  change ScaledMGF accepted (maskedReward mean v) 2 (actual.real acceptedEvent)
  intro lambda
  rw [hmass']
  have heq' : (fun x => Real.exp (lambda * maskedReward mean v x)) =ᵐ[accepted]
      (fun x => Real.exp (lambda * full x)) := heq.mono fun x hx => by
    change Real.exp (lambda * maskedReward mean v x) = Real.exp (lambda * full x)
    rw [hx]
  have hi : Integrable (fun x => Real.exp (lambda * full x)) accepted := by
    rw [hlaw]
    exact (hmgf lambda).1.smul_measure ENNReal.ofReal_ne_top
  refine ⟨(integrable_congr heq').2 hi, ?_⟩
  rw [integral_congr_ae heq', hlaw, integral_smul_measure,
    ENNReal.toReal_ofReal hq, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (hmgf lambda).2 hq).trans_eq (by ring)

-- A fixed candidate needs only its aggregate count and a public logging scale.
theorem acceptedValidationTail [DecidablePred (· ∈ (acceptedEvent (I := I)))] (S : Finset I) (p : I → ℝ) (z n ell t : ℝ)
    (n₂ : ℕ) (noise : Measure ℝ) [IsProbabilityMeasure noise]
    (mean : I → ℝ) (hmean : ∀ i, 0 ≤ mean i ∧ mean i ≤ 1)
    (hNoise : ScaledMGF noise id 1 1)
    (hS : S.Nonempty) (hn : 0 < n) (hz : 0 ≤ z) (hp : ∀ i, 0 < p i)
    (hcap : ∀ i ∈ S, z ≤ n * p i) (hmass : ∑ i : I, p i = 1)
    (hcount : n / 2 ≤ (n₂ : ℝ)) (hell : 0 < ell) (ht : 0 < t)
    (hsmall : t * ell < 1 / 16) (hsize : 1 / 4 ≤ z * (S.card : ℝ) * t ^ 2) :
    let law := (collapsedLaw S p z n).prod noise
    let count := iidCount acceptedEvent n₂
    let rewardSum := iidSum (maskedReward mean (Upper.value S mean)) n₂
    (iidLaw law n₂).real {x | (count x : ℝ) < 1 / (16 * t ^ 2) ∨
      16 * ell * t ≤ |rewardSum x| / (count x : ℝ)} ≤ 3 * Real.exp (-(4 * ell ^ 2)) := by
  classical
  letI := collapsedProbability S p z n hS hn hz hp hcap hmass
  let law := (collapsedLaw S p z n).prod noise
  let reward := maskedReward mean (Upper.value S mean)
  let count := iidCount (acceptedEvent (I := I)) n₂
  let rewardSum := iidSum reward n₂
  have hE := acceptedEvent_mass S p z n noise hS hn hz hp hcap hmass
  have hExpected : 1 / (8 * t ^ 2) ≤ (n₂ : ℝ) * law.real acceptedEvent := by
    rw [show law.real acceptedEvent = acceptanceTotal S z n from hE]
    exact Upper.validation_count z (S.card : ℝ) n (n₂ : ℝ) t hz (by positivity)
      hn hcount ht hsize
  have hExponent := validationExponents ell t ((n₂ : ℝ) * law.real acceptedEvent) 2
    hell ht hsmall hExpected (by norm_num) (by norm_num)
  change (iidLaw law n₂).real {x | (count x : ℝ) < 1 / (16 * t ^ 2) ∨
    16 * ell * t ≤ |rewardSum x| / (count x : ℝ)} ≤ _
  exact (iidSelectedMeanTail law acceptedEvent acceptedEvent_measurable reward
    (maskedReward_measurable mean _) 2 (1 / (16 * t ^ 2)) (16 * ell * t) n₂
    (by norm_num) (by positivity) (by positivity) hExponent.1
    (acceptedRewardMgf S p z n noise mean hmean hNoise hS hn hz hp hcap hmass)
    (maskedReward_zero mean _)).trans hExponent.2

def maskedNoise (x : Option I × ℝ) : ℝ := by
  classical
  exact if x ∈ acceptedEvent then x.2 else 0

omit [Fintype I] [DecidableEq I] in
theorem maskedNoise_measurable : Measurable (maskedNoise (I := I)) := by
  classical
  exact measurable_snd.piecewise acceptedEvent_measurable measurable_const

omit [Fintype I] [DecidableEq I] [MeasurableSpace (Option I)]
  [MeasurableSingletonClass (Option I)] in
theorem maskedNoise_zero (x : Option I × ℝ) (hx : x ∈ acceptedEventᶜ) :
    maskedNoise x = 0 := by
  classical
  change x ∉ acceptedEvent at hx
  simp [maskedNoise, hx]

-- The individual-arm screening error uses only independent noise, so the
-- one-trial variance proxy is one even though validation uses proxy two.
theorem acceptedNoiseMgf (S : Finset I) (p : I → ℝ) (z n : ℝ)
    (noise : Measure ℝ) [IsProbabilityMeasure noise] (hNoise : ScaledMGF noise id 1 1)
    (hS : S.Nonempty) (hn : 0 < n) (hz : 0 ≤ z) (hp : ∀ i, 0 < p i)
    (hcap : ∀ i ∈ S, z ≤ n * p i) (hmass : ∑ i : I, p i = 1) :
    ScaledMGF (((collapsedLaw S p z n).prod noise).restrict acceptedEvent)
      maskedNoise 1 (((collapsedLaw S p z n).prod noise).real acceptedEvent) := by
  letI := uniformArmProbability S hS
  letI := collapsedProbability S p z n hS hn hz hp hcap hmass
  let actual := (collapsedLaw S p z n).prod noise
  let q := acceptanceTotal S z n
  let accepted := actual.restrict acceptedEvent
  let conditional := (uniformArmLaw S).prod noise
  let full : Option I × ℝ → ℝ := fun x => x.2
  have hq : 0 ≤ q := (acceptanceTotal_bounds S p z n hn hz hp hcap hmass).1
  have hlaw : accepted = ENNReal.ofReal q • conditional :=
    acceptedRewardLaw S p z n noise hS hn hz hp hcap hmass
  have hmass' : actual.real acceptedEvent = q :=
    acceptedEvent_mass S p z n noise hS hn hz hp hcap hmass
  have hzero : ScaledMGF (uniformArmLaw S) (fun _ => 0) 0 1 := by
    intro lambda
    simp
  have hmgf : ScaledMGF conditional full 1 1 := by
    simpa [full] using productMGF (uniformArmLaw S) noise (fun _ => 0) id 0 1 hzero hNoise
  have heq : maskedNoise =ᵐ[accepted] full := by
    classical
    filter_upwards [ae_restrict_mem (μ := actual) acceptedEvent_measurable] with x hx
    simp [maskedNoise, full, hx]
  change ScaledMGF accepted maskedNoise 1 (actual.real acceptedEvent)
  intro lambda
  rw [hmass']
  have heq' : (fun x => Real.exp (lambda * maskedNoise x)) =ᵐ[accepted]
      (fun x => Real.exp (lambda * full x)) := heq.mono fun x hx => by
    change Real.exp (lambda * maskedNoise x) = Real.exp (lambda * full x)
    rw [hx]
  have hi : Integrable (fun x => Real.exp (lambda * full x)) accepted := by
    rw [hlaw]
    exact (hmgf lambda).1.smul_measure ENNReal.ofReal_ne_top
  refine ⟨(integrable_congr heq').2 hi, ?_⟩
  rw [integral_congr_ae heq', hlaw, integral_smul_measure,
    ENNReal.toReal_ofReal hq, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (hmgf lambda).2 hq).trans_eq (by ring)

theorem acceptedScreeningTail [DecidablePred (· ∈ (acceptedEvent (I := I)))]
    (i : I) (p : I → ℝ) (n z ell : ℝ) (n₁ : ℕ)
    (noise : Measure ℝ) [IsProbabilityMeasure noise] (hNoise : ScaledMGF noise id 1 1)
    (hn : 0 < n) (hp : ∀ j, 0 < p j) (hmass : ∑ j : I, p j = 1)
    (hell : 0 < ell) (hz : 144 * ell ^ 2 < z) (hm : z / 3 ≤ (n₁ : ℝ) * p i) :
    let law := (collapsedLaw {i} p (n * p i) n).prod noise
    let count := iidCount acceptedEvent n₁
    let rewardSum := iidSum maskedNoise n₁
    (iidLaw law n₁).real {x | (count x : ℝ) < z / 6 ∨
      12 * ell / Real.sqrt z ≤ |rewardSum x| / (count x : ℝ)} ≤ 3 * Real.exp (-(6 * ell ^ 2)) := by
  classical
  have hS : ({i} : Finset I).Nonempty := by simp
  have hscale : 0 ≤ n * p i := mul_nonneg hn.le (hp i).le
  have hcap : ∀ j ∈ ({i} : Finset I), n * p i ≤ n * p j := by
    intro j hj
    have heq : j = i := Finset.mem_singleton.mp hj
    simp [heq]
  letI := collapsedProbability {i} p (n * p i) n hS hn hscale hp hcap hmass
  let law := (collapsedLaw {i} p (n * p i) n).prod noise
  have hE : law.real acceptedEvent = p i := by
    rw [show law.real acceptedEvent = acceptanceTotal {i} (n * p i) n from
      acceptedEvent_mass {i} p (n * p i) n noise hS hn hscale hp hcap hmass]
    unfold acceptanceTotal
    simp only [Finset.card_singleton, Nat.cast_one, one_mul]
    field_simp
  have he := screeningExponents z ell ((n₁ : ℝ) * p i) hell hz hm
  have hExpected : z / 6 ≤ (n₁ : ℝ) * law.real acceptedEvent / 2 := by
    rw [hE]
    exact he.1
  have hzpos : 0 < z := by nlinarith [sq_nonneg ell]
  have hsqrt : 0 < Real.sqrt z := Real.sqrt_pos.mpr hzpos
  have ht := iidSelectedMeanTail law acceptedEvent acceptedEvent_measurable maskedNoise
    maskedNoise_measurable 1 (z / 6) (12 * ell / Real.sqrt z) n₁
    (by norm_num) (by positivity) (by positivity) hExpected
    (acceptedNoiseMgf {i} p (n * p i) n noise hNoise hS hn hscale hp hcap hmass)
    maskedNoise_zero
  rw [hE] at ht
  exact ht.trans he.2

end
end FrontierRL.Offline.Accept

namespace FrontierRL.Offline.Accept
open MeasureTheory
open Confidence
noncomputable section

variable {O Y G I : Type} [MeasurableSpace O] [MeasurableSpace Y]

-- The trivial and failed-validation branches return a fixed public arm.
-- On the successful nontrivial branch this is the conditional regret of
-- uniformly recommending a survivor in the actual selected group.
def upperLoss (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (mean estimate : I → ℝ) (score : G → ℝ)
    (theta ell K : ℝ) (fallback : I) : ℝ :=
  let s := Upper.rate groups groupsArms z K
  let t := 2 * s
  if 1 / 4 ≤ s ∨ 1 / 16 ≤ t * ell then theta - mean fallback else
    match Upper.selectGroup (Upper.directGroups groups groupsArms z K t)
      (Upper.validationGroups groups groupsArms z estimate ell t) score with
    | none => theta - mean fallback
    | some g => theta - Upper.value (Upper.survivors groupsArms z estimate ell g) mean

theorem lossCap (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (mean estimate : I → ℝ) (score : G → ℝ)
    (theta ell K : ℝ) (fallback : I) (htheta : theta ≤ 1)
    (hmean : ∀ i, 0 ≤ mean i) :
    upperLoss groups groupsArms z mean estimate score theta ell K fallback ≤ 1 := by
  let s := Upper.rate groups groupsArms z K
  let t := 2 * s
  let selected := Upper.selectGroup (Upper.directGroups groups groupsArms z K t)
    (Upper.validationGroups groups groupsArms z estimate ell t) score
  have hnonneg : ∀ arms : Finset I, 0 ≤ Upper.value arms mean := by
    intro arms
    unfold Upper.value
    exact div_nonneg (Finset.sum_nonneg fun i _ => hmean i) (Nat.cast_nonneg _)
  change (if 1 / 4 ≤ s ∨ 1 / 16 ≤ t * ell then theta - mean fallback else
    match selected with
    | none => theta - mean fallback
    | some g => theta - Upper.value (Upper.survivors groupsArms z estimate ell g) mean) ≤ 1
  by_cases htriv : 1 / 4 ≤ s ∨ 1 / 16 ≤ t * ell
  · rw [if_pos htriv]
    linarith [hmean fallback]
  · rw [if_neg htriv]
    cases selected with
    | none => linarith [hmean fallback]
    | some g =>
      linarith [hnonneg (Upper.survivors groupsArms z estimate ell g)]

theorem conditionalUpperLoss (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (mean estimate : I → ℝ) (score : G → ℝ)
    (A n theta ell K : ℝ) (fallback : I)
    (hA : 1 ≤ A) (hn : 1 ≤ n) (hK : 1 ≤ K) (hell : 1 ≤ ell)
    (htheta : theta ≤ 1) (hm0 : ∀ i, 0 ≤ mean i)
    (harms : ∀ g ∈ groups, (groupsArms g).Nonempty)
    (hM : ∀ g ∈ groups, ((groupsArms g).card : ℝ) ≤ A)
    (hz : ∀ g ∈ groups, 0 ≤ z g ∧ z g ≤ n)
    (hmass : ∀ g ∈ groups, z g * ((groupsArms g).card : ℝ) ≤ n)
    (hmean : ∀ g ∈ groups, ∀ i ∈ groupsArms g, mean i ≤ theta)
    (hconf : ∀ g ∈ groups, ∀ i ∈ groupsArms g,
      |estimate i - mean i| ≤ Upper.radius ell (z g))
    (hbudget : ∑ g ∈ groups, ((Upper.bad (groupsArms g) mean theta).card : ℝ) = K)
    (hvalidation : ∀ g ∈ Upper.validationGroups groups groupsArms z estimate ell
        (2 * Upper.rate groups groupsArms z K),
      |score g - Upper.value (Upper.survivors groupsArms z estimate ell g) mean| ≤
        16 * ell * (2 * Upper.rate groups groupsArms z K)) :
    upperLoss groups groupsArms z mean estimate score theta ell K fallback ≤
      160 * ell * Upper.rate groups groupsArms z K := by
  let s := Upper.rate groups groupsArms z K
  let t := 2 * s
  have hchecked := FrontierRL.Offline.checkedUpper G I groups groupsArms z mean estimate
    score A n K theta ell hA hn hK hell harms hM hz hmass hmean hconf hbudget
  have hs : 0 < s := hchecked.1
  by_cases htrivial : 1 / 4 ≤ s ∨ 1 / 16 ≤ t * ell
  · have hcap := lossCap groups groupsArms z mean estimate score theta ell K fallback htheta hm0
    have hone : 1 ≤ 160 * ell * s := by
      rcases htrivial with h1 | h2
      · nlinarith [mul_nonneg (sub_nonneg.mpr hell) hs.le]
      · dsimp [t] at h2
        linarith
    exact hcap.trans hone
  · have hsmall : s < 1 / 4 := lt_of_not_ge (fun h => htrivial (Or.inl h))
    obtain ⟨g, _hg, hselect, _hret, hgap⟩ := hchecked.2.2.2.2 hsmall hvalidation
    change upperLoss groups groupsArms z mean estimate score theta ell K fallback ≤ 160 * ell * s
    unfold upperLoss
    dsimp only
    rw [if_neg htrivial, hselect]
    exact hgap

-- The whole upper-risk implication for arbitrary first and second data laws.
-- The two failure bounds are supplied by screening and validation confidence;
-- the remaining implementation obligations are measurability and the joint
-- logging projections which realize each single-candidate experiment.
theorem composedUpperRisk (mu : Measure O) [IsProbabilityMeasure mu]
    (nu : Measure Y) [IsProbabilityMeasure nu]
    (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (mean : I → ℝ) (estimate : O → I → ℝ) (score : O × Y → G → ℝ)
    (A n theta ell K : ℝ) (fallback : I)
    (hA : 1 ≤ A) (hn : 1 ≤ n) (hK : 1 ≤ K) (hell : 1 ≤ ell)
    (htheta : theta ≤ 1) (hm0 : ∀ i, 0 ≤ mean i)
    (harms : ∀ g ∈ groups, (groupsArms g).Nonempty)
    (hM : ∀ g ∈ groups, ((groupsArms g).card : ℝ) ≤ A)
    (hz : ∀ g ∈ groups, 0 ≤ z g ∧ z g ≤ n)
    (hmass : ∀ g ∈ groups, z g * ((groupsArms g).card : ℝ) ≤ n)
    (hmean : ∀ g ∈ groups, ∀ i ∈ groupsArms g, mean i ≤ theta)
    (hbudget : ∑ g ∈ groups, ((Upper.bad (groupsArms g) mean theta).card : ℝ) = K)
    (first : Set O) (second : Set (O × Y))
    (hfirstM : MeasurableSet first) (hsecondM : MeasurableSet second)
    (hfirst : mu.real first ≤ 1 / (2 * (100 * A * (n + 1)) ^ 3))
    (hconditional : ∀ x, nu.real (Prod.mk x ⁻¹' second) ≤
      1 / (2 * (100 * A * (n + 1)) ^ 3))
    (hconf : ∀ x ∉ first, ∀ g ∈ groups, ∀ i ∈ groupsArms g,
      |estimate x i - mean i| ≤ Upper.radius ell (z g))
    (hvalid : ∀ pair ∉ second, ∀ g ∈ Upper.validationGroups groups groupsArms z
        (estimate pair.1) ell (2 * Upper.rate groups groupsArms z K),
      |score pair g - Upper.value (Upper.survivors groupsArms z
        (estimate pair.1) ell g) mean| ≤ 16 * ell * (2 * Upper.rate groups groupsArms z K))
    (hint : Integrable (fun pair => upperLoss groups groupsArms z mean
      (estimate pair.1) (score pair) theta ell K fallback) (mu.prod nu)) :
    (∫ pair, upperLoss groups groupsArms z mean (estimate pair.1) (score pair)
      theta ell K fallback ∂mu.prod nu) ≤ 161 * ell * Upper.rate groups groupsArms z K := by
  let s := Upper.rate groups groupsArms z K
  let Q := 100 * A * (n + 1)
  let failure := (first ×ˢ (Set.univ : Set Y)) ∪ second
  let loss : O × Y → ℝ := fun pair => upperLoss groups groupsArms z mean
      (estimate pair.1) (score pair) theta ell K fallback
  have hQ : 0 < Q := by
    dsimp [Q]
    have hapos : 0 < A := by linarith
    have hnpos : 0 < n + 1 := by linarith
    positivity
  have hw := Upper.feasible_small groups groupsArms z A n K hA hn hK hM hz hmass
  have hsl : 1 / (4 * A * (1 + Real.sqrt n)) ≤ s :=
    le_csSup (Upper.rate_bddAbove groups groupsArms z K) hw
  have hs := (Upper.rate_range groups groupsArms z K _ hw).1
  have hdelta : 1 / Q ^ 3 ≤ s :=
    (Upper.confidenceBudget_le_witness A n hA hn).trans hsl
  have hfailure : (mu.prod nu).real failure ≤ 1 / Q ^ 3 :=
    splitConfidence mu nu first second hsecondM Q hQ hfirst hconditional
  have hmeas : MeasurableSet failure := (hfirstM.prod MeasurableSet.univ).union hsecondM
  have hmax : ∀ pair, loss pair ≤ 1 := fun pair =>
    lossCap groups groupsArms z mean (estimate pair.1) (score pair) theta ell K fallback htheta hm0
  have hgood : ∀ pair ∉ failure, loss pair ≤ 160 * ell * s := by
    intro pair hp
    have h1 : pair.1 ∉ first := fun h => hp (Or.inl ⟨h, Set.mem_univ _⟩)
    have h2 : pair ∉ second := fun h => hp (Or.inr h)
    exact conditionalUpperLoss groups groupsArms z mean (estimate pair.1) (score pair)
      A n theta ell K fallback hA hn hK hell htheta hm0 harms hM hz hmass hmean
      (hconf pair.1 h1) hbudget (hvalid pair h2)
  exact integralRisk (mu.prod nu) loss failure hmeas s ell (1 / Q ^ 3) hs.le hell
    hdelta hfailure hint hmax hgood

end
end FrontierRL.Offline.Accept

namespace FrontierRL.Offline.Selection
open MeasureTheory Set
noncomputable section

variable {G I Ω : Type} [MeasurableSpace Ω]

-- A fixed representative of each finite set. The score values do not enter this choice.
def pick (s : Finset G) : Option G := by
  classical
  exact if h : s.Nonempty then some (Classical.choose h) else none

def maximizers (s : Finset G) (score : G → ℝ) : Finset G := by
  classical
  exact s.filter (fun g => ∀ j ∈ s, score j ≤ score g)

theorem mem_maximizers (s : Finset G) (score : G → ℝ) (g : G) :
    g ∈ maximizers s score ↔ g ∈ s ∧ ∀ j ∈ s, score j ≤ score g := by
  classical
  simp [maximizers]

theorem choose_congr {p q : G → Prop} (hp : ∃ g, p g) (hq : ∃ g, q g)
    (h : ∀ g, p g ↔ q g) : Classical.choose hp = Classical.choose hq := by
  have he : p = q := funext fun g => propext (h g)
  subst q
  rfl

-- The original choice in Upper is exactly a fixed representative of the finite
-- subset of maximizers. In particular ties do not depend on irrelevant score magnitudes.
theorem select_eq_pick (direct validation : Finset G) (score : G → ℝ) :
    Upper.selectGroup direct validation score =
      if direct.Nonempty then pick direct else pick (maximizers validation score) := by
  classical
  by_cases hd : direct.Nonempty
  · simp [Upper.selectGroup, pick, hd]
  · by_cases hv : validation.Nonempty
    · let hm := Finset.exists_max_image validation score hv
      have hm' : (maximizers validation score).Nonempty :=
        ⟨Classical.choose hm, (mem_maximizers validation score _).mpr (Classical.choose_spec hm)⟩
      have he : Classical.choose hm = Classical.choose hm' :=
        choose_congr hm hm' (fun g => (mem_maximizers validation score g).symm)
      simp [Upper.selectGroup, hd, hv, pick, hm', ← he]
    · have hm : ¬ (maximizers validation score).Nonempty := by
        intro h
        obtain ⟨g, hg⟩ := h
        exact hv ⟨g, (mem_maximizers validation score g).mp hg |>.1⟩
      simp [Upper.selectGroup, hd, hv, pick, hm]

-- Finite labels need no measurable-space convention of their own. Recording
-- the measurability of their fibers suffices for arbitrary finite-set decisions.
def Fibers {α : Type} (label : Ω → α) : Prop :=
  ∀ a : α, MeasurableSet {x | label x = a}

theorem fibers_preimage {α : Type} [Countable α] (label : Ω → α)
    (h : Fibers label) (s : Set α) : MeasurableSet (label ⁻¹' s) := by
  classical
  have he : label ⁻¹' s = ⋃ a : s, {x | label x = a.val} := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_setOf_eq, Subtype.exists]
    constructor
    · intro hx
      exact ⟨label x, hx, rfl⟩
    · rintro ⟨y, hy, he⟩
      rw [he]
      exact hy
  rw [he]
  exact MeasurableSet.iUnion fun a => h a.val

theorem fibers_map {α β : Type} [Countable α] (label : Ω → α)
    (h : Fibers label) (f : α → β) : Fibers (fun x => f (label x)) := by
  intro b
  exact fibers_preimage label h {a | f a = b}

theorem measurable_from_fibers {α : Type} [Countable α] (label : Ω → α)
    (h : Fibers label) (f : α → ℝ) : Measurable (fun x => f (label x)) := by
  intro s _
  exact fibers_preimage label h (f ⁻¹' s)

theorem measurable_switch {α : Type} [Countable α] (label : Ω → α)
    (h : Fibers label) (f : α → Ω → ℝ) (hf : ∀ a, Measurable (f a)) :
    Measurable (fun x => f (label x) x) := by
  intro s hs
  have he : (fun x => f (label x) x) ⁻¹' s =
      ⋃ a : α, {x | label x = a} ∩ (f a ⁻¹' s) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro hx
      exact ⟨label x, rfl, hx⟩
    · rintro ⟨a, ha, hm⟩
      rw [ha]
      exact hm
  rw [he]
  exact MeasurableSet.iUnion fun a => (h a).inter (hs.preimage (hf a))

theorem finset_fibers {α : Type} [Countable α] (f : Ω → Finset α)
    (h : ∀ i : α, MeasurableSet {x | i ∈ f x}) : Fibers f := by
  classical
  intro s
  have he : {x | f x = s} = ⋂ i : α, {x | i ∈ f x ↔ i ∈ s} := by
    ext x
    simp only [mem_setOf_eq, mem_iInter]
    exact Finset.ext_iff
  rw [he]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ s
  · simpa [hi] using h i
  · have hcompl : {x | i ∈ f x ↔ i ∈ s} = {x | i ∈ f x}ᶜ := by
      ext x
      simp [hi]
    rw [hcompl]
    exact (h i).compl

theorem survivors_fibers [Countable I] (groupsArms : G → Finset I)
    (z : G → ℝ) (estimate : Ω → I → ℝ) (ell : ℝ) (g : G)
    (hest : ∀ i, Measurable fun x => estimate x i) :
    Fibers (fun x => Upper.survivors groupsArms z (estimate x) ell g) := by
  classical
  apply finset_fibers
  intro i
  by_cases hi : i ∈ groupsArms g
  · have he : {x | i ∈ Upper.survivors groupsArms z (estimate x) ell g} =
        ⋂ j : I, {x | j ∈ groupsArms g →
          estimate x j ≤ estimate x i + 2 * Upper.radius ell (z g)} := by
      ext x
      simp [Upper.survivors, Upper.mem_screen, hi]
    rw [he]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j ∈ groupsArms g
    · simp only [hj, true_implies]
      exact measurableSet_le (hest j) ((hest i).add measurable_const)
    · simp [hj]
  · have he : {x | i ∈ Upper.survivors groupsArms z (estimate x) ell g} = ∅ := by
      ext x
      simp [Upper.survivors, Upper.mem_screen, hi]
    rw [he]
    exact MeasurableSet.empty

theorem validation_fibers [Countable I] [Countable G]
    (groups : Finset G) (groupsArms : G → Finset I) (z : G → ℝ)
    (estimate : Ω → I → ℝ) (ell t : ℝ)
    (hest : ∀ i, Measurable fun x => estimate x i) :
    Fibers (fun x => Upper.validationGroups groups groupsArms z (estimate x) ell t) := by
  classical
  apply finset_fibers
  intro g
  by_cases hg : g ∈ Upper.active groups groupsArms z t
  · have h := fibers_preimage
      (fun x => Upper.survivors groupsArms z (estimate x) ell g)
      (survivors_fibers groupsArms z estimate ell g hest)
      {s | (1 / 4 : ℝ) ≤ z g * (s.card : ℝ) * t ^ 2}
    simpa [Upper.validationGroups, hg] using h
  · have he : {x | g ∈ Upper.validationGroups groups groupsArms z (estimate x) ell t} = ∅ := by
      ext x
      simp [Upper.validationGroups, hg]
    rw [he]
    exact MeasurableSet.empty

theorem maximizers_fibers [Countable G] (candidates : Ω → Finset G)
    (score : Ω → G → ℝ) (hc : Fibers candidates)
    (hscore : ∀ g, Measurable fun x => score x g) :
    Fibers (fun x => maximizers (candidates x) (score x)) := by
  classical
  have hmem : ∀ g : G, MeasurableSet {x | g ∈ candidates x} := by
    intro g
    exact fibers_preimage candidates hc {s | g ∈ s}
  apply finset_fibers
  intro g
  have he : {x | g ∈ maximizers (candidates x) (score x)} =
      {x | g ∈ candidates x} ∩
        ⋂ j : G, ({x | j ∈ candidates x}ᶜ ∪ {x | score x j ≤ score x g}) := by
    ext x
    simp only [mem_setOf_eq, mem_maximizers, mem_inter_iff, mem_iInter, mem_union,
      mem_compl_iff]
    constructor
    · rintro ⟨hg, hall⟩
      refine ⟨hg, fun j => ?_⟩
      by_cases hj : j ∈ candidates x
      · exact Or.inr (hall j hj)
      · exact Or.inl hj
    · rintro ⟨hg, hall⟩
      exact ⟨hg, fun j hj => (hall j).resolve_left (fun hn => hn hj)⟩
  rw [he]
  exact (hmem g).inter (MeasurableSet.iInter fun j =>
    (hmem j).compl.union (measurableSet_le (hscore j) (hscore g)))

theorem selected_fibers [Countable G] (direct : Finset G) (validation : Ω → Finset G)
    (score : Ω → G → ℝ) (hvalidation : Fibers validation)
    (hscore : ∀ g, Measurable fun x => score x g) :
    Fibers (fun x => Upper.selectGroup direct (validation x) (score x)) := by
  classical
  by_cases hd : direct.Nonempty
  · intro a
    simp only [select_eq_pick, if_pos hd]
    by_cases ha : pick direct = a <;> simp [ha]
  · have h := fibers_map (fun x => maximizers (validation x) (score x))
      (maximizers_fibers validation score hvalidation hscore) pick
    intro a
    simpa only [select_eq_pick, if_neg hd] using h a

theorem upperLoss_measurable [Countable G] [Countable I]
    (groups : Finset G) (groupsArms : G → Finset I) (z : G → ℝ) (mean : I → ℝ)
    (estimate : Ω → I → ℝ) (score : Ω → G → ℝ) (theta ell K : ℝ) (fallback : I)
    (hest : ∀ i, Measurable fun x => estimate x i)
    (hscore : ∀ g, Measurable fun x => score x g) :
    Measurable (fun x => Accept.upperLoss groups groupsArms z mean (estimate x) (score x)
      theta ell K fallback) := by
  classical
  let s := Upper.rate groups groupsArms z K
  let t := 2 * s
  let direct := Upper.directGroups groups groupsArms z K t
  let validation := fun x => Upper.validationGroups groups groupsArms z (estimate x) ell t
  let selected := fun x => Upper.selectGroup direct (validation x) (score x)
  by_cases htriv : 1 / 4 ≤ s ∨ 1 / 16 ≤ t * ell
  · simpa only [Accept.upperLoss, if_pos htriv, s, t] using
      (measurable_const : Measurable fun _ : Ω => theta - mean fallback)
  · let v : Option G → Ω → ℝ := fun g x => match g with
      | none => theta - mean fallback
      | some j => theta - Upper.value (Upper.survivors groupsArms z (estimate x) ell j) mean
    have hv : ∀ g : Option G, Measurable (v g) := by
      intro g
      cases g with
      | none => exact measurable_const
      | some j =>
        exact measurable_from_fibers (α := Finset I)
          (fun x => Upper.survivors groupsArms z (estimate x) ell j)
          (survivors_fibers groupsArms z estimate ell j hest)
          (fun r => theta - Upper.value r mean)
    have hselected : Fibers selected := selected_fibers direct validation score
      (validation_fibers groups groupsArms z estimate ell t hest) hscore
    have hm : Measurable (fun x => v (selected x) x) :=
      measurable_switch (α := Option G) selected hselected v hv
    simpa only [Accept.upperLoss, if_neg htriv, selected, direct, validation, v, s, t] using hm

theorem value_le_one (arms : Finset I) (mean : I → ℝ) (hm : ∀ i, mean i ≤ 1) :
    Upper.value arms mean ≤ 1 := by
  classical
  by_cases h : arms.Nonempty
  · have hcard : 0 < (arms.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr h
    unfold Upper.value
    apply (div_le_iff₀ hcard).mpr
    have hs : ∑ i ∈ arms, mean i ≤ ∑ _i ∈ arms, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => hm i
    simpa using hs
  · simp [Upper.value, Finset.not_nonempty_iff_eq_empty.mp h]

theorem upperLoss_lower (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (mean estimate : I → ℝ) (score : G → ℝ) (theta ell K : ℝ)
    (fallback : I) (ht : 0 ≤ theta) (hm : ∀ i, mean i ≤ 1) :
    -1 ≤ Accept.upperLoss groups groupsArms z mean estimate score theta ell K fallback := by
  classical
  unfold Accept.upperLoss
  dsimp only
  split
  · linarith [hm fallback]
  · split
    · linarith [hm fallback]
    · rename_i g _
      linarith [value_le_one (Upper.survivors groupsArms z estimate ell g) mean hm]

theorem upperLoss_integrable [Countable G] [Countable I] (mu : Measure Ω) [IsFiniteMeasure mu]
    (groups : Finset G) (groupsArms : G → Finset I) (z : G → ℝ) (mean : I → ℝ)
    (estimate : Ω → I → ℝ) (score : Ω → G → ℝ) (theta ell K : ℝ) (fallback : I)
    (ht : 0 ≤ theta) (ht1 : theta ≤ 1) (hm0 : ∀ i, 0 ≤ mean i) (hm1 : ∀ i, mean i ≤ 1)
    (hest : ∀ i, Measurable fun x => estimate x i)
    (hscore : ∀ g, Measurable fun x => score x g) :
    Integrable (fun x => Accept.upperLoss groups groupsArms z mean (estimate x) (score x)
      theta ell K fallback) mu := by
  have hmeas := upperLoss_measurable groups groupsArms z mean estimate score theta ell K fallback
    hest hscore
  apply Integrable.of_mem_Icc (-1) 1 hmeas.aemeasurable
  exact Filter.Eventually.of_forall fun x => ⟨upperLoss_lower groups groupsArms z mean
    (estimate x) (score x) theta ell K fallback ht hm1,
    Accept.lossCap groups groupsArms z mean (estimate x) (score x) theta ell K fallback ht1 hm0⟩

end
end FrontierRL.Offline.Selection

namespace FrontierRL.Offline.Selection
open MeasureTheory Set
noncomputable section

variable {G I O Y : Type} [MeasurableSpace O] [MeasurableSpace Y]

-- The event definitions express exactly the complement of the pointwise
-- success assumptions in the checked risk composition.
def screeningFailure (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (mean : I → ℝ) (estimate : O → I → ℝ) (ell : ℝ) : Set O :=
  {x | ∃ g ∈ groups, ∃ i ∈ groupsArms g,
    Upper.radius ell (z g) < |estimate x i - mean i|}

theorem screeningFailure_measurable [Countable G] [Countable I]
    (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (mean : I → ℝ) (estimate : O → I → ℝ) (ell : ℝ)
    (hest : ∀ i, Measurable fun x => estimate x i) :
    MeasurableSet (screeningFailure groups groupsArms z mean estimate ell) := by
  classical
  have he : screeningFailure groups groupsArms z mean estimate ell =
      ⋃ g : G, ⋃ i : I, {x | g ∈ groups ∧ i ∈ groupsArms g ∧
        Upper.radius ell (z g) < |estimate x i - mean i|} := by
    ext x
    simp only [screeningFailure, mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨g, hg, i, hi, h⟩
      exact ⟨g, i, hg, hi, h⟩
    · rintro ⟨g, i, hg, hi, h⟩
      exact ⟨g, hg, i, hi, h⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro g
  apply MeasurableSet.iUnion
  intro i
  by_cases hg : g ∈ groups
  · by_cases hi : i ∈ groupsArms g
    · simp only [hg, hi, true_and]
      exact measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hest i).sub measurable_const))
    · simp [hi]
  · simp [hg]

def validationFailure (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (mean : I → ℝ) (estimate : O → I → ℝ)
    (score : O × Y → G → ℝ) (ell t : ℝ) : Set (O × Y) :=
  {pair | ∃ g ∈ Upper.validationGroups groups groupsArms z (estimate pair.1) ell t,
    16 * ell * t < |score pair g -
      Upper.value (Upper.survivors groupsArms z (estimate pair.1) ell g) mean|}

theorem validationFailure_measurable [Countable G] [Countable I]
    (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (mean : I → ℝ) (estimate : O → I → ℝ)
    (score : O × Y → G → ℝ) (ell t : ℝ)
    (hest : ∀ i, Measurable fun x => estimate x i)
    (hscore : ∀ g, Measurable fun pair => score pair g) :
    MeasurableSet (validationFailure groups groupsArms z mean estimate score ell t) := by
  let e : O × Y → I → ℝ := fun pair => estimate pair.1
  have he : ∀ i, Measurable fun pair => e pair i := fun i => (hest i).comp measurable_fst
  have hvalid := validation_fibers groups groupsArms z e ell t he
  have hset : validationFailure groups groupsArms z mean estimate score ell t =
      ⋃ g : G, ({pair | g ∈ Upper.validationGroups groups groupsArms z (e pair) ell t} ∩
        {pair | 16 * ell * t < |score pair g -
          Upper.value (Upper.survivors groupsArms z (e pair) ell g) mean|}) := by
    ext pair
    simp [validationFailure, e]
  rw [hset]
  apply MeasurableSet.iUnion
  intro g
  apply MeasurableSet.inter
  · exact fibers_preimage (fun pair => Upper.validationGroups groups groupsArms z (e pair) ell t)
      hvalid {s | g ∈ s}
  · have hval := measurable_from_fibers
      (fun pair => Upper.survivors groupsArms z (e pair) ell g)
      (survivors_fibers groupsArms z e ell g he) (fun s => Upper.value s mean)
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hscore g).sub hval))

-- Risk theorem with the actual failure sets and automatic loss integrability.
theorem measurableComposedUpperRisk [Countable G] [Countable I]
    (mu : Measure O) [IsProbabilityMeasure mu]
    (nu : Measure Y) [IsProbabilityMeasure nu]
    (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (mean : I → ℝ) (estimate : O → I → ℝ) (score : O × Y → G → ℝ)
    (A n theta ell K : ℝ) (fallback : I)
    (hA : 1 ≤ A) (hn : 1 ≤ n) (hK : 1 ≤ K) (hell : 1 ≤ ell)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1)
    (hm0 : ∀ i, 0 ≤ mean i) (hm1 : ∀ i, mean i ≤ 1)
    (harms : ∀ g ∈ groups, (groupsArms g).Nonempty)
    (hM : ∀ g ∈ groups, ((groupsArms g).card : ℝ) ≤ A)
    (hz : ∀ g ∈ groups, 0 ≤ z g ∧ z g ≤ n)
    (hmass : ∀ g ∈ groups, z g * ((groupsArms g).card : ℝ) ≤ n)
    (hmean : ∀ g ∈ groups, ∀ i ∈ groupsArms g, mean i ≤ theta)
    (hbudget : ∑ g ∈ groups, ((Upper.bad (groupsArms g) mean theta).card : ℝ) = K)
    (hest : ∀ i, Measurable fun x => estimate x i)
    (hscore : ∀ g, Measurable fun pair => score pair g)
    (hfirst : mu.real (screeningFailure groups groupsArms z mean estimate ell) ≤
      1 / (2 * (100 * A * (n + 1)) ^ 3))
    (hconditional : ∀ x, nu.real (Prod.mk x ⁻¹' validationFailure groups groupsArms z mean
        estimate score ell (2 * Upper.rate groups groupsArms z K)) ≤
      1 / (2 * (100 * A * (n + 1)) ^ 3)) :
    (∫ pair, Accept.upperLoss groups groupsArms z mean (estimate pair.1) (score pair)
      theta ell K fallback ∂mu.prod nu) ≤ 161 * ell * Upper.rate groups groupsArms z K := by
  let t := 2 * Upper.rate groups groupsArms z K
  let first := screeningFailure groups groupsArms z mean estimate ell
  let second := validationFailure groups groupsArms z mean estimate score ell t
  apply Accept.composedUpperRisk mu nu groups groupsArms z mean estimate score A n theta ell K
    fallback hA hn hK hell ht1 hm0 harms hM hz hmass hmean hbudget first second
    (screeningFailure_measurable groups groupsArms z mean estimate ell hest)
    (validationFailure_measurable groups groupsArms z mean estimate score ell t hest hscore)
    hfirst hconditional
  · intro x hx g hg i hi
    exact le_of_not_gt fun h => hx ⟨g, hg, i, hi, h⟩
  · intro pair hp g hg
    exact le_of_not_gt fun h => hp ⟨g, hg, h⟩
  · exact upperLoss_integrable (mu.prod nu) groups groupsArms z mean
      (fun pair => estimate pair.1) score theta ell K fallback ht0 ht1 hm0 hm1
      (fun i => (hest i).comp measurable_fst) hscore

end
end FrontierRL.Offline.Selection

namespace FrontierRL.Offline.Selection
open MeasureTheory Set
noncomputable section

variable {G I Ω : Type} [MeasurableSpace Ω]

-- Fixed fallback is a point mass; the surviving arms receive a uniform mass.
def fallbackMass (fallback i : I) : ℝ := by
  classical
  exact if i = fallback then 1 else 0

def uniformMass (surviving : Finset I) (i : I) : ℝ := by
  classical
  exact if i ∈ surviving then 1 / (surviving.card : ℝ) else 0

def recommendationMass (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (estimate : I → ℝ) (score : G → ℝ) (ell K : ℝ)
    (fallback i : I) : ℝ :=
  let s := Upper.rate groups groupsArms z K
  let t := 2 * s
  if 1 / 4 ≤ s ∨ 1 / 16 ≤ t * ell then fallbackMass fallback i else
    match Upper.selectGroup (Upper.directGroups groups groupsArms z K t)
        (Upper.validationGroups groups groupsArms z estimate ell t) score with
    | none => fallbackMass fallback i
    | some g => uniformMass (Upper.survivors groupsArms z estimate ell g) i

theorem recommendationMass_measurable [Countable G] [Countable I]
    (groups : Finset G) (groupsArms : G → Finset I) (z : G → ℝ)
    (estimate : Ω → I → ℝ) (score : Ω → G → ℝ) (ell K : ℝ) (fallback i : I)
    (hest : ∀ j, Measurable fun x => estimate x j)
    (hscore : ∀ g, Measurable fun x => score x g) :
    Measurable (fun x => recommendationMass groups groupsArms z (estimate x) (score x)
      ell K fallback i) := by
  classical
  let s := Upper.rate groups groupsArms z K
  let t := 2 * s
  let direct := Upper.directGroups groups groupsArms z K t
  let validation := fun x => Upper.validationGroups groups groupsArms z (estimate x) ell t
  let selected := fun x => Upper.selectGroup direct (validation x) (score x)
  by_cases htriv : 1 / 4 ≤ s ∨ 1 / 16 ≤ t * ell
  · simpa only [recommendationMass, if_pos htriv, s, t] using
      (measurable_const : Measurable fun _ : Ω => fallbackMass fallback i)
  · let v : Option G → Ω → ℝ := fun g x => match g with
      | none => fallbackMass fallback i
      | some j => uniformMass (Upper.survivors groupsArms z (estimate x) ell j) i
    have hv : ∀ g : Option G, Measurable (v g) := by
      intro g
      cases g with
      | none => exact measurable_const
      | some j =>
        exact measurable_from_fibers (α := Finset I)
          (fun x => Upper.survivors groupsArms z (estimate x) ell j)
          (survivors_fibers groupsArms z estimate ell j hest) (fun r => uniformMass r i)
    have hselected : Fibers selected := selected_fibers direct validation score
      (validation_fibers groups groupsArms z estimate ell t hest) hscore
    have hm : Measurable (fun x => v (selected x) x) :=
      measurable_switch (α := Option G) selected hselected v hv
    simpa only [recommendationMass, if_neg htriv, selected, direct, validation, v, s, t] using hm

theorem chosen_mem (direct validation : Finset G) (score : G → ℝ) (g : G)
    (h : Upper.selectGroup direct validation score = some g) : g ∈ direct ∨ g ∈ validation := by
  classical
  by_cases hd : direct.Nonempty
  · obtain ⟨j, hj, hsel⟩ := Upper.select_direct direct validation score hd
    have he := Option.some.inj (hsel.symm.trans h)
    exact Or.inl (he ▸ hj)
  · by_cases hv : validation.Nonempty
    · obtain ⟨j, hj, hsel, _⟩ := Upper.select_validation direct validation score hd hv
      have he := Option.some.inj (hsel.symm.trans h)
      exact Or.inr (he ▸ hj)
    · simp [Upper.selectGroup, hd, hv] at h

theorem chosen_survivors_nonempty (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (estimate : I → ℝ) (score : G → ℝ) (ell K t : ℝ) (g : G)
    (hell : 0 ≤ ell) (harms : ∀ j ∈ groups, (groupsArms j).Nonempty)
    (h : Upper.selectGroup (Upper.directGroups groups groupsArms z K t)
        (Upper.validationGroups groups groupsArms z estimate ell t) score = some g) :
    (Upper.survivors groupsArms z estimate ell g).Nonempty := by
  have hg : g ∈ groups := by
    rcases chosen_mem _ _ _ _ h with hd | hv
    · exact (show g ∈ groups ∧ K < Upper.demand groupsArms z t g by
        simpa [Upper.directGroups] using hd).1
    · obtain ⟨ha, _⟩ : g ∈ Upper.active groups groupsArms z t ∧
          1 / 4 ≤ z g * ((Upper.survivors groupsArms z estimate ell g).card : ℝ) * t ^ 2 := by
        simpa [Upper.validationGroups] using hv
      exact (show g ∈ groups ∧ 1 ≤ z g * ((groupsArms g).card : ℝ) * t ^ 2 by
        simpa [Upper.active] using ha).1
  exact Upper.screen_nonempty (groupsArms g) estimate _ (harms g hg)
    (Upper.radius_nonneg ell (z g) hell)

theorem uniformMass_sum [Fintype I] (retained : Finset I) (h : retained.Nonempty) :
    ∑ i : I, uniformMass retained i = 1 := by
  classical
  unfold uniformMass
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun i : I => i ∈ retained) = retained := by ext i; simp
  rw [he]
  have hcard : 0 < (retained.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr h
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem recommendationMass_sum [Fintype I] (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (estimate : I → ℝ) (score : G → ℝ) (ell K : ℝ) (fallback : I)
    (hell : 0 ≤ ell) (harms : ∀ g ∈ groups, (groupsArms g).Nonempty) :
    ∑ i : I, recommendationMass groups groupsArms z estimate score ell K fallback i = 1 := by
  classical
  let s := Upper.rate groups groupsArms z K
  let t := 2 * s
  let selected := Upper.selectGroup (Upper.directGroups groups groupsArms z K t)
      (Upper.validationGroups groups groupsArms z estimate ell t) score
  change (∑ i : I, if 1 / 4 ≤ s ∨ 1 / 16 ≤ t * ell then fallbackMass fallback i else
    match selected with
    | none => fallbackMass fallback i
    | some g => uniformMass (Upper.survivors groupsArms z estimate ell g) i) = 1
  have hfall : ∑ i : I, fallbackMass fallback i = 1 := by simp [fallbackMass]
  by_cases ht : 1 / 4 ≤ s ∨ 1 / 16 ≤ t * ell
  · simp only [if_pos ht]; exact hfall
  · simp only [if_neg ht]
    cases hsel : selected with
    | none => exact hfall
    | some g =>
      exact uniformMass_sum (I := I) _
        (chosen_survivors_nonempty groups groupsArms z estimate score ell K t g hell harms hsel)

theorem uniformMass_nonneg (retained : Finset I) (i : I) : 0 ≤ uniformMass retained i := by
  classical
  unfold uniformMass
  split <;> positivity

theorem fallbackMass_nonneg (fallback i : I) : 0 ≤ fallbackMass fallback i := by
  classical
  unfold fallbackMass
  split <;> norm_num

theorem recommendationMass_nonneg (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (estimate : I → ℝ) (score : G → ℝ) (ell K : ℝ) (fallback i : I) :
    0 ≤ recommendationMass groups groupsArms z estimate score ell K fallback i := by
  classical
  unfold recommendationMass
  dsimp only
  split
  · exact fallbackMass_nonneg _ _
  · split
    · exact fallbackMass_nonneg _ _
    · exact uniformMass_nonneg _ _

theorem uniformMass_value [Fintype I] (retained : Finset I) (mean : I → ℝ) :
    ∑ i : I, uniformMass retained i * mean i = Upper.value retained mean := by
  classical
  unfold uniformMass Upper.value
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun i : I => i ∈ retained) = retained := by ext i; simp
  rw [he, ← Finset.mul_sum]
  ring

theorem recommendationMass_value [Fintype I] (groups : Finset G) (groupsArms : G → Finset I)
    (z : G → ℝ) (mean estimate : I → ℝ) (score : G → ℝ) (theta ell K : ℝ)
    (fallback : I) :
    theta - (∑ i : I, recommendationMass groups groupsArms z estimate score ell K fallback i *
      mean i) = Accept.upperLoss groups groupsArms z mean estimate score theta ell K fallback := by
  classical
  let s := Upper.rate groups groupsArms z K
  let t := 2 * s
  let selected := Upper.selectGroup (Upper.directGroups groups groupsArms z K t)
      (Upper.validationGroups groups groupsArms z estimate ell t) score
  change theta - (∑ i : I, (if 1 / 4 ≤ s ∨ 1 / 16 ≤ t * ell then fallbackMass fallback i else
    match selected with
    | none => fallbackMass fallback i
    | some g => uniformMass (Upper.survivors groupsArms z estimate ell g) i) * mean i) =
    if 1 / 4 ≤ s ∨ 1 / 16 ≤ t * ell then theta - mean fallback else
      match selected with
      | none => theta - mean fallback
      | some g => theta - Upper.value (Upper.survivors groupsArms z estimate ell g) mean
  have hfall : ∑ i : I, fallbackMass fallback i * mean i = mean fallback := by
    simp [fallbackMass]
  by_cases ht : 1 / 4 ≤ s ∨ 1 / 16 ≤ t * ell
  · simp only [if_pos ht, hfall]
  · simp only [if_neg ht]
    cases hsel : selected with
    | none => simp only [hfall]
    | some g => rw [uniformMass_value]

end
end FrontierRL.Offline.Selection

namespace FrontierRL.Offline.Joint
open MeasureTheory
open Confidence Accept
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
variable [MeasurableSpace I] [MeasurableSingletonClass I]
variable [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)]

def actionLaw (p : I → ℝ) : Measure I :=
  ∑ i : I, ENNReal.ofReal (p i) • Measure.dirac i

omit [DecidableEq I] [MeasurableSingletonClass I] [MeasurableSpace (Option I)]
    [MeasurableSingletonClass (Option I)] in
theorem actionProbability (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i : I, p i = 1) :
    IsProbabilityMeasure (actionLaw p) := by
  constructor
  rw [actionLaw, Measure.finset_sum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hp _), hmass]
  norm_num

omit [DecidableEq I] [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)] in
theorem actionSingleton (p : I → ℝ) (i : I) : actionLaw p {i} = ENNReal.ofReal (p i) := by
  classical
  rw [actionLaw, Measure.finset_sum_apply, Finset.sum_eq_single i]
  · simp [Measure.smul_apply]
  · intro j _ hj
    simp [Measure.smul_apply, Set.indicator, hj]
  · intro h
    exact (h (Finset.mem_univ i)).elim

-- The coin has the uniform [0,1] law. The open lower endpoint is null and
-- is convenient for exact rejection of zero-probability arms.
def coinLaw : Measure ℝ := volume.restrict (Set.Ioc 0 1)

theorem coinLaw_closed : coinLaw = volume.restrict (Set.Icc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioc_ae_eq_Icc

instance coinProbability : IsProbabilityMeasure coinLaw := by
  constructor
  rw [coinLaw, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

theorem coinAccept (a : ℝ) (ha : a ≤ 1) :
    coinLaw (Set.Ioc 0 a) = ENNReal.ofReal a := by
  rw [coinLaw, Measure.restrict_apply measurableSet_Ioc]
  have hset : Set.Ioc 0 a ∩ Set.Ioc 0 1 = Set.Ioc 0 a := by
    ext x
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, ⟨h.1, h.2.trans ha⟩⟩
  rw [hset, Real.volume_Ioc, sub_zero]

theorem coinSupport : ∀ᵐ u ∂coinLaw, u ∈ Set.Ioc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioc

abbrev RawTrial (I : Type) : Type := (I × ℝ) × ℝ

def rawLaw (p : I → ℝ) (noise : Measure ℝ) : Measure (RawTrial I) :=
  (actionLaw p).prod coinLaw |>.prod noise

omit [DecidableEq I] [MeasurableSingletonClass I] [MeasurableSpace (Option I)]
    [MeasurableSingletonClass (Option I)] in
theorem rawProbability (p : I → ℝ) (noise : Measure ℝ) [IsProbabilityMeasure noise]
    (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i : I, p i = 1) :
    IsProbabilityMeasure (rawLaw p noise) := by
  letI := actionProbability p hp hmass
  unfold rawLaw
  infer_instance

def thin (S : Finset I) (p : I → ℝ) (z n : ℝ) (x : I × ℝ) : Option I :=
  if x.2 ∈ Set.Ioc 0 (acceptProbability S p z n x.1) then some x.1 else none

omit [MeasurableSingletonClass (Option I)] in
theorem thinMeasurable (S : Finset I) (p : I → ℝ) (z n : ℝ) :
    Measurable (thin S p z n) := by
  have ha : Measurable (acceptProbability S p z n) := measurable_of_finite _
  have hs : MeasurableSet {x : I × ℝ | x.2 ∈ Set.Ioc 0 (acceptProbability S p z n x.1)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (ha.comp measurable_fst))
  exact ((measurable_of_finite (some : I → Option I)).comp measurable_fst).piecewise
    hs measurable_const

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)] in
theorem thinSomePreimage (S : Finset I) (p : I → ℝ) (z n : ℝ) (i : I) :
    thin S p z n ⁻¹' {some i} = {i} ×ˢ Set.Ioc 0 (acceptProbability S p z n i) := by
  ext x
  change thin S p z n x = some i ↔
    x.1 = i ∧ x.2 ∈ Set.Ioc 0 (acceptProbability S p z n i)
  unfold thin
  by_cases h : x.2 ∈ Set.Ioc 0 (acceptProbability S p z n x.1)
  · rw [if_pos h]
    constructor
    · intro he
      have hi : x.1 = i := Option.some.inj he
      exact ⟨hi, hi ▸ h⟩
    · intro hx
      exact congrArg some hx.1
  · rw [if_neg h]
    constructor
    · simp
    · intro hx
      exact False.elim (h (hx.1.symm ▸ hx.2))

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem collapsedSomeMass (S : Finset I) (p : I → ℝ) (z n : ℝ) (i : I) :
    collapsedLaw S p z n {some i} = ENNReal.ofReal (p i * acceptProbability S p z n i) := by
  classical
  have hreject : (ENNReal.ofReal (∑ j : I, p j * (1 - acceptProbability S p z n j)) •
      Measure.dirac (none : Option I)) {some i} = 0 := by simp [Measure.smul_apply]
  rw [collapsedLaw, Measure.add_apply, hreject, zero_add, Measure.finset_sum_apply,
    Finset.sum_eq_single i]
  · simp [Measure.smul_apply]
  · intro j _ hj
    have hne : (some j : Option I) ≠ some i := by simpa using hj
    simp [Measure.smul_apply, Set.indicator, hne]
  · intro h
    exact (h (Finset.mem_univ i)).elim

-- It suffices to identify every some-atom and the probability mass one.
-- The none-atom is the complement of their finite union.
omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem optionLawFromSome (mu nu : Measure (Option I))
    [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (h : ∀ i : I, mu {some i} = nu {some i}) : mu = nu := by
  classical
  apply Measure.ext_of_singleton
  intro x
  cases x with
  | some i => exact h i
  | none =>
    let S : Finset (Option I) := Finset.univ.image some
    have hS : (S : Set (Option I)) = {none}ᶜ := by
      ext j
      cases j <;> simp [S]
    have hs : ∑ i ∈ S, mu.real {i} = ∑ i ∈ S, nu.real {i} := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      simp [measureReal_def, h j]
    rw [sum_measureReal_singleton, sum_measureReal_singleton, hS,
      measureReal_compl (measurableSet_singleton none),
      measureReal_compl (measurableSet_singleton none),
      measureReal_univ_eq_one, measureReal_univ_eq_one] at hs
    have hnone : mu.real {none} = nu.real {none} := by linarith
    exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top mu _) (measure_ne_top nu _) |>.mp hnone

theorem thinLaw (S : Finset I) (p : I → ℝ) (z n : ℝ)
    (hS : S.Nonempty) (hn : 0 < n) (hz : 0 ≤ z) (hp : ∀ i, 0 < p i)
    (hcap : ∀ i ∈ S, z ≤ n * p i) (hmass : ∑ i : I, p i = 1) :
    Measure.map (thin S p z n) ((actionLaw p).prod coinLaw) = collapsedLaw S p z n := by
  letI := actionProbability p (fun i => (hp i).le) hmass
  letI := collapsedProbability S p z n hS hn hz hp hcap hmass
  letI := Measure.isProbabilityMeasure_map (μ := (actionLaw p).prod coinLaw)
    (thinMeasurable S p z n).aemeasurable
  apply optionLawFromSome
  intro i
  rw [Measure.map_apply (thinMeasurable S p z n) (measurableSet_singleton (some i)),
    thinSomePreimage, Measure.prod_prod, actionSingleton, coinAccept _
      (acceptProbability_bounds S p z n hn hz hp hcap i).2,
    ← ENNReal.ofReal_mul (hp i).le, collapsedSomeMass]

def projectTrial (S : Finset I) (p : I → ℝ) (z n : ℝ) : RawTrial I → Option I × ℝ :=
  Prod.map (thin S p z n) id

omit [MeasurableSingletonClass (Option I)] in
theorem projectTrialMeasurable (S : Finset I) (p : I → ℝ) (z n : ℝ) :
    Measurable (projectTrial S p z n) :=
  (thinMeasurable S p z n).prodMap measurable_id

theorem projectTrialLaw (S : Finset I) (p : I → ℝ) (z n : ℝ)
    (noise : Measure ℝ) [IsProbabilityMeasure noise]
    (hS : S.Nonempty) (hn : 0 < n) (hz : 0 ≤ z) (hp : ∀ i, 0 < p i)
    (hcap : ∀ i ∈ S, z ≤ n * p i) (hmass : ∑ i : I, p i = 1) :
    Measure.map (projectTrial S p z n) (rawLaw p noise) = (collapsedLaw S p z n).prod noise := by
  letI := actionProbability p (fun i => (hp i).le) hmass
  unfold projectTrial rawLaw
  rw [← Measure.map_prod_map _ _ (thinMeasurable S p z n) measurable_id,
    thinLaw S p z n hS hn hz hp hcap hmass, Measure.map_id]

end
end FrontierRL.Offline.Joint

namespace FrontierRL.Offline.Joint
open MeasureTheory
open Confidence Accept
noncomputable section

variable {O Y : Type} [MeasurableSpace O] [MeasurableSpace Y]

def iidProject (f : O → Y) : (n : ℕ) → SampleSpace O n → SampleSpace Y n
  | 0, _ => PUnit.unit
  | n + 1, x => (f x.1, iidProject f n x.2)

theorem iidProjectMeasurable (f : O → Y) (hf : Measurable f) (n : ℕ) :
    Measurable (iidProject f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun x : O × SampleSpace O n => (f x.1, iidProject f n x.2))
    exact (hf.comp measurable_fst).prodMk (ih.comp measurable_snd)

theorem iidProjectLaw (f : O → Y) (hf : Measurable f) (mu : Measure O)
    [IsProbabilityMeasure mu] (n : ℕ) :
    Measure.map (iidProject f n) (iidLaw mu n) = iidLaw (Measure.map f mu) n := by
  induction n with
  | zero =>
    change Measure.map (fun _ : PUnit => PUnit.unit) (Measure.dirac PUnit.unit) =
      Measure.dirac PUnit.unit
    rw [Measure.map_dirac measurable_const]
  | succ n ih =>
    letI := iidProbability mu n
    change Measure.map (Prod.map f (iidProject f n)) (mu.prod (iidLaw mu n)) =
      (Measure.map f mu).prod (iidLaw (Measure.map f mu) n)
    rw [← Measure.map_prod_map mu (iidLaw mu n) hf (iidProjectMeasurable f hf n), ih]

omit [MeasurableSpace O] [MeasurableSpace Y] in
theorem iidProjectSum (f : O → Y) (X : Y → ℝ) (n : ℕ) (x : SampleSpace O n) :
    iidSum X n (iidProject f n x) = iidSum (X ∘ f) n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change X (f x.1) + iidSum X n (iidProject f n x.2) =
      X (f x.1) + iidSum (X ∘ f) n x.2
    rw [ih]

omit [MeasurableSpace O] [MeasurableSpace Y] in
theorem iidProjectCount (f : O → Y) (E : Set Y) [DecidablePred (· ∈ E)]
    [DecidablePred (· ∈ f ⁻¹' E)] (n : ℕ) (x : SampleSpace O n) :
    iidCount E n (iidProject f n x) = iidCount (f ⁻¹' E) n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (if f x.1 ∈ E then 1 else 0) + iidCount E n (iidProject f n x.2) =
      (if x.1 ∈ f ⁻¹' E then 1 else 0) + iidCount (f ⁻¹' E) n x.2
    rw [ih]
    by_cases hx : f x.1 ∈ E <;> simp [hx, Set.mem_preimage]

theorem projectionEvent (mu : Measure O) [IsProbabilityMeasure mu] (f : O → Y)
    (hf : Measurable f) (nu : Measure Y) (hlaw : Measure.map f mu = nu)
    (E : Set Y) (hE : MeasurableSet E) :
    mu.real (f ⁻¹' E) = nu.real E := by
  rw [← hlaw, measureReal_def, measureReal_def, Measure.map_apply hf hE]

variable {I : Type} [Fintype I] [DecidableEq I]
variable [MeasurableSpace I] [MeasurableSingletonClass I]
variable [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)]

def screenTrial (i : I) (x : RawTrial I) : Option I × ℝ :=
  (if x.1.1 = i then some i else none, x.2)

omit [Fintype I] [MeasurableSingletonClass (Option I)] in
theorem screenTrialMeasurable (i : I) : Measurable (screenTrial i) := by
  have h : MeasurableSet {x : RawTrial I | x.1.1 = i} :=
    (measurable_fst.comp measurable_fst) (measurableSet_singleton i)
  exact (measurable_const.piecewise h measurable_const).prodMk measurable_snd

omit [DecidableEq I] [MeasurableSingletonClass I] [MeasurableSpace (Option I)]
    [MeasurableSingletonClass (Option I)] in
theorem rawCoinSupport (p : I → ℝ) (noise : Measure ℝ) [IsProbabilityMeasure noise] :
    ∀ᵐ x ∂rawLaw p noise, x.1.2 ∈ Set.Ioc (0 : ℝ) 1 := by
  unfold rawLaw
  apply (Measure.ae_prod_iff_ae_ae (p := fun x : RawTrial I => x.1.2 ∈ Set.Ioc (0 : ℝ) 1)
    ((measurable_snd.comp measurable_fst) measurableSet_Ioc)).2
  have h : ∀ᵐ x ∂(actionLaw p).prod coinLaw, x.2 ∈ Set.Ioc (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (p := fun x : I × ℝ => x.2 ∈ Set.Ioc (0 : ℝ) 1)
      (measurable_snd measurableSet_Ioc)).2
      (Filter.Eventually.of_forall fun _ => coinSupport)
  filter_upwards [h] with x hx
  exact Filter.Eventually.of_forall fun _ => hx

theorem screenTrialLaw (i : I) (p : I → ℝ) (n : ℝ)
    (noise : Measure ℝ) [IsProbabilityMeasure noise]
    (hn : 0 < n) (hp : ∀ j, 0 < p j) (hmass : ∑ j : I, p j = 1) :
    Measure.map (screenTrial i) (rawLaw p noise) =
      (collapsedLaw {i} p (n * p i) n).prod noise := by
  have hS : ({i} : Finset I).Nonempty := by simp
  have hcap : ∀ j ∈ ({i} : Finset I), n * p i ≤ n * p j := by
    intro j hj
    simp [Finset.mem_singleton.mp hj]
  have ha : screenTrial i =ᵐ[rawLaw p noise] projectTrial {i} p (n * p i) n := by
    filter_upwards [rawCoinSupport p noise] with x hx
    have hpos : 0 < n * p i := mul_pos hn (hp i)
    have hone : n * p i / (n * p i) = 1 := div_self hpos.ne'
    change x.1.2 ∈ Set.Ioc (0 : ℝ) 1 at hx
    unfold screenTrial projectTrial Prod.map thin acceptProbability
    by_cases h : x.1.1 = i
    · simp [h, hone, hx]
    · simp [h]
  exact (Measure.map_congr ha).trans
    (projectTrialLaw {i} p (n * p i) n noise hS hn (mul_nonneg hn.le (hp i).le)
      hp hcap hmass)

end
end FrontierRL.Offline.Joint

namespace FrontierRL.Offline.Joint
open MeasureTheory
open Confidence Accept
noncomputable section

variable {I O : Type} [MeasurableSpace O]

-- The latent generator stores noise. Observations replace it with the
-- observed reward while keeping the logged arm and independent coin.
def observe (mean : I → ℝ) (x : RawTrial I) : RawTrial I :=
  (x.1, mean x.1.1 + x.2)

variable [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)]

def observedContribution (x : Option I × ℝ) : ℝ := by
  classical
  exact if x ∈ acceptedEvent then x.2 else 0

def clip (x : ℝ) : ℝ := max 0 (min 1 x)

def estimateProjected [DecidablePred (· ∈ (acceptedEvent (I := I)))]
    (n : ℕ) (x : SampleSpace (Option I × ℝ) n) : ℝ :=
  clip (iidSum observedContribution n x / (iidCount acceptedEvent n x : ℝ))

theorem observedContribution_measurable : Measurable (observedContribution (I := I)) := by
  classical
  exact measurable_snd.piecewise acceptedEvent_measurable measurable_const

theorem estimateProjected_measurable [DecidablePred (· ∈ (acceptedEvent (I := I)))]
    (n : ℕ) : Measurable (estimateProjected (I := I) n) := by
  have hc : Measurable (fun x => (iidCount (acceptedEvent (I := I)) n x : ℝ)) :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (iidCountMeasurable acceptedEvent acceptedEvent_measurable n)
  have hs := iidSumMeasurable (observedContribution (I := I)) observedContribution_measurable n
  unfold estimateProjected clip
  exact measurable_const.max (measurable_const.min (hs.div hc))

-- Two views of a fixed log have equal accepted counts and centered reward
-- sums whenever the corresponding identities hold per record.
omit [MeasurableSpace O] [MeasurableSpace (Option I)]
    [MeasurableSingletonClass (Option I)] in
theorem estimateIdentities [DecidablePred (· ∈ (acceptedEvent (I := I)))]
    (project observed : O → Option I × ℝ) (centered : Option I × ℝ → ℝ)
    (v : ℝ) (n : ℕ) (x : SampleSpace O n)
    (hcount : ∀ y, project y ∈ acceptedEvent ↔ observed y ∈ acceptedEvent)
    (hvalue : ∀ y, observedContribution (observed y) =
      centered (project y) + v * (if project y ∈ acceptedEvent then 1 else 0)) :
    iidCount acceptedEvent n (iidProject observed n x) =
      iidCount acceptedEvent n (iidProject project n x) ∧
    iidSum observedContribution n (iidProject observed n x) =
      iidSum centered n (iidProject project n x) +
        v * (iidCount acceptedEvent n (iidProject project n x) : ℝ) := by
  induction n with
  | zero => simp [iidCount, iidSum]
  | succ n ih =>
    have h := ih x.2
    have hval := hvalue x.1
    by_cases hx : project x.1 ∈ acceptedEvent
    · have hy := (hcount x.1).mp hx
      simp only [hx, if_true, mul_one] at hval
      simp only [iidCount, iidSum, iidProject, hx, hy, if_true, Nat.cast_add, Nat.cast_one]
      rw [h.1, h.2, hval]
      constructor
      · rfl
      · ring
    · have hy : observed x.1 ∉ acceptedEvent := fun h' => hx ((hcount x.1).mpr h')
      simp only [hx, if_false, mul_zero, add_zero] at hval
      simp only [iidCount, iidSum, iidProject, hx, hy, if_false, zero_add]
      rw [h.1, h.2, hval]
      constructor
      · rfl
      · ring

omit [MeasurableSpace O] [MeasurableSpace (Option I)]
    [MeasurableSingletonClass (Option I)] in
theorem estimateError [DecidablePred (· ∈ (acceptedEvent (I := I)))]
    (project observed : O → Option I × ℝ) (centered : Option I × ℝ → ℝ)
    (v : ℝ) (n : ℕ) (x : SampleSpace O n)
    (hcount : ∀ y, project y ∈ acceptedEvent ↔ observed y ∈ acceptedEvent)
    (hvalue : ∀ y, observedContribution (observed y) =
      centered (project y) + v * (if project y ∈ acceptedEvent then 1 else 0))
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hpos : 0 < (iidCount acceptedEvent n (iidProject project n x) : ℝ)) :
    |estimateProjected n (iidProject observed n x) - v| ≤
      |iidSum centered n (iidProject project n x)| /
        (iidCount acceptedEvent n (iidProject project n x) : ℝ) := by
  have h := estimateIdentities project observed centered v n x hcount hvalue
  let N : ℝ := iidCount acceptedEvent n (iidProject project n x)
  let total := iidSum centered n (iidProject project n x)
  have hN : N ≠ 0 := ne_of_gt hpos
  have heq : (total + v * N) / N - v = total / N := by
    field_simp [hN]
    ring
  unfold estimateProjected clip
  rw [h.1, h.2]
  change |max 0 (min 1 ((total + v * N) / N)) - v| ≤ |total| / N
  calc
    _ ≤ |(total + v * N) / N - v| := clampError _ v hv0 hv1
    _ = |total| / N := by rw [heq, abs_div, abs_of_nonneg hpos.le]

variable [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]

omit [DecidableEq I] [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)] in
theorem observe_measurable (mean : I → ℝ) : Measurable (observe mean) := by
  have hm : Measurable mean := measurable_of_finite _
  exact measurable_fst.prodMk ((hm.comp (measurable_fst.comp measurable_fst)).add measurable_snd)

def screenEstimate [DecidablePred (· ∈ (acceptedEvent (I := I)))]
    (i : I) (mean : I → ℝ) (n : ℕ) (x : SampleSpace (RawTrial I) n) : ℝ :=
  estimateProjected n (iidProject (screenTrial i ∘ observe mean) n x)

def validationEstimate [DecidablePred (· ∈ (acceptedEvent (I := I)))]
    (S : Finset I) (p mean : I → ℝ) (z n : ℝ) (m : ℕ) (x : SampleSpace (RawTrial I) m) : ℝ :=
  estimateProjected m (iidProject (projectTrial S p z n ∘ observe mean) m x)

theorem screenEstimate_measurable [DecidablePred (· ∈ (acceptedEvent (I := I)))]
    (i : I) (mean : I → ℝ) (n : ℕ) :
    Measurable (screenEstimate i mean n) :=
  (estimateProjected_measurable n).comp (iidProjectMeasurable _
    ((screenTrialMeasurable i).comp (observe_measurable mean)) n)

theorem validationEstimate_measurable [DecidablePred (· ∈ (acceptedEvent (I := I)))]
    (S : Finset I) (p mean : I → ℝ) (z n : ℝ) (m : ℕ) :
    Measurable (validationEstimate S p mean z n m) :=
  (estimateProjected_measurable m).comp (iidProjectMeasurable _
    ((projectTrialMeasurable S p z n).comp (observe_measurable mean)) m)

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)] in
theorem screenRecordCount (i : I) (mean : I → ℝ) (x : RawTrial I) :
    screenTrial i x ∈ acceptedEvent ↔ screenTrial i (observe mean x) ∈ acceptedEvent := by
  rfl

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)] in
theorem screenRecordValue [DecidablePred (· ∈ (acceptedEvent (I := I)))]
    (i : I) (mean : I → ℝ) (x : RawTrial I) :
    observedContribution (screenTrial i (observe mean x)) =
      maskedNoise (screenTrial i x) + mean i * (if screenTrial i x ∈ acceptedEvent then 1 else 0) := by
  classical
  by_cases h : x.1.1 = i <;>
    simp [screenTrial, observe, observedContribution, maskedNoise, acceptedEvent, acceptedArmSet, h,
      add_comm]

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)] in
theorem validationRecordCount (S : Finset I) (p mean : I → ℝ) (z n : ℝ) (x : RawTrial I) :
    projectTrial S p z n x ∈ acceptedEvent ↔
      projectTrial S p z n (observe mean x) ∈ acceptedEvent := by
  rfl

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)] in
theorem validationRecordValue [DecidablePred (· ∈ (acceptedEvent (I := I)))]
    (S : Finset I) (p mean : I → ℝ) (z n v : ℝ) (x : RawTrial I) :
    observedContribution (projectTrial S p z n (observe mean x)) =
      maskedReward mean v (projectTrial S p z n x) +
        v * (if projectTrial S p z n x ∈ acceptedEvent then 1 else 0) := by
  classical
  by_cases h : x.1.2 ∈ Set.Ioc 0 (acceptProbability S p z n x.1.1)
  · simp [projectTrial, Prod.map, thin, observe, observedContribution, maskedReward,
      acceptedEvent, acceptedArmSet, h, centeredArm]
    ring
  · simp [projectTrial, Prod.map, thin, observe, observedContribution, maskedReward,
      acceptedEvent, acceptedArmSet, h]

end
end FrontierRL.Offline.Joint

namespace FrontierRL.Offline.Joint
open MeasureTheory
open Confidence Accept
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
variable [MeasurableSpace I] [MeasurableSingletonClass I]
variable [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)]

theorem clipRange (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem screeningRadiusCases (ell z : ℝ) (hell : 1 ≤ ell) (hz0 : 0 ≤ z) :
    (z ≤ 144 * ell ^ 2 → Upper.radius ell z = 1) ∧
    (144 * ell ^ 2 < z →
      Upper.radius ell z = 12 * ell / Real.sqrt z) := by
  have hell0 : 0 ≤ ell := by linarith
  constructor
  · intro hz
    have hs : Real.sqrt z ≤ 12 * ell :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hw : Upper.weight z ≤ 12 * ell := max_le (by linarith) hs
    unfold Upper.radius
    exact min_eq_left ((le_div_iff₀ (Upper.weight_pos z)).2 (by linarith))
  · intro hz
    have hs : 12 * ell < Real.sqrt z := by
      apply (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg z)).1
      rw [Real.sq_sqrt hz0]
      nlinarith
    have hw : Upper.weight z = Real.sqrt z := max_eq_right (by linarith)
    unfold Upper.radius
    rw [hw]
    exact min_eq_right ((div_le_one (Real.sqrt_pos.mpr (by nlinarith))).2 hs.le)

-- Measurability of the precise event used by the random-count tail.
omit [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem projectedTail_measurable [DecidablePred (· ∈ (acceptedEvent (I := I)))]
    (centered : Option I × ℝ → ℝ) (hX : Measurable centered)
    (n : ℕ) (lower a : ℝ) :
    MeasurableSet {x | (iidCount acceptedEvent n x : ℝ) < lower ∨
      a ≤ |iidSum centered n x| / (iidCount acceptedEvent n x : ℝ)} := by
  have hc : Measurable (fun x => (iidCount (acceptedEvent (I := I)) n x : ℝ)) :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (iidCountMeasurable acceptedEvent acceptedEvent_measurable n)
  have hsum := iidSumMeasurable centered hX n
  exact (measurableSet_lt hc measurable_const).union
    (measurableSet_le measurable_const ((continuous_abs.measurable.comp hsum).div hc))

theorem screeningFailure [DecidablePred (· ∈ (acceptedEvent (I := I)))]
    (i : I) (p mean : I → ℝ) (n z ell : ℝ) (m : ℕ)
    (noise : Measure ℝ) [IsProbabilityMeasure noise]
    (hNoise : ScaledMGF noise id 1 1) (hn : 0 < n) (hp : ∀ j, 0 < p j)
    (hmass : ∑ j : I, p j = 1) (hell : 1 ≤ ell) (hz0 : 0 ≤ z)
    (hμ : ∀ j, 0 ≤ mean j ∧ mean j ≤ 1)
    (hm : 144 * ell ^ 2 < z → z / 3 ≤ (m : ℝ) * p i) :
    (iidLaw (rawLaw p noise) m).real {x | Upper.radius ell z <
        |screenEstimate i mean m x - mean i|} ≤ 3 * Real.exp (-(6 * ell ^ 2)) := by
  letI := rawProbability p noise (fun j => (hp j).le) hmass
  letI := iidProbability (rawLaw p noise) m
  have hcases := screeningRadiusCases ell z hell hz0
  by_cases hz : 144 * ell ^ 2 < z
  · let E : Set (SampleSpace (Option I × ℝ) m) :=
      {x | (iidCount acceptedEvent m x : ℝ) < z / 6 ∨
        12 * ell / Real.sqrt z ≤ |iidSum maskedNoise m x| / (iidCount acceptedEvent m x : ℝ)}
    let f := iidProject (screenTrial i) m
    have hrad : Upper.radius ell z = 12 * ell / Real.sqrt z := hcases.2 hz
    have hsub : {x | Upper.radius ell z < |screenEstimate i mean m x - mean i|}
        ⊆ f ⁻¹' E := by
      intro x hx
      change Upper.radius ell z < |screenEstimate i mean m x - mean i| at hx
      change (iidCount acceptedEvent m (f x) : ℝ) < z / 6 ∨
        12 * ell / Real.sqrt z ≤ |iidSum maskedNoise m (f x)| /
          (iidCount acceptedEvent m (f x) : ℝ)
      by_cases hlow : (iidCount acceptedEvent m (f x) : ℝ) < z / 6
      · exact Or.inl hlow
      · right
        have hpos : 0 < (iidCount acceptedEvent m (f x) : ℝ) := by
          have hzpos : 0 < z := by nlinarith [sq_nonneg ell]
          linarith
        have h := estimateError (screenTrial i) (screenTrial i ∘ observe mean)
          maskedNoise (mean i) m x (screenRecordCount i mean) (screenRecordValue i mean)
          (hμ i).1 (hμ i).2 hpos
        rw [hrad] at hx
        exact (hx.le.trans h)
    have hlaw : Measure.map f (iidLaw (rawLaw p noise) m) =
        iidLaw ((collapsedLaw {i} p (n * p i) n).prod noise) m := by
      rw [show f = iidProject (screenTrial i) m by rfl,
        iidProjectLaw (screenTrial i) (screenTrialMeasurable i),
        screenTrialLaw i p n noise hn hp hmass]
    have hE : MeasurableSet E := projectedTail_measurable maskedNoise
      maskedNoise_measurable m (z / 6) (12 * ell / Real.sqrt z)
    calc
      _ ≤ (iidLaw (rawLaw p noise) m).real (f ⁻¹' E) :=
        measureReal_mono hsub (measure_ne_top _ _)
      _ = (iidLaw ((collapsedLaw {i} p (n * p i) n).prod noise) m).real E :=
        projectionEvent _ f (iidProjectMeasurable _ (screenTrialMeasurable i) m) _ hlaw E hE
      _ ≤ _ := acceptedScreeningTail i p n z ell m noise hNoise hn hp hmass
        (by linarith) hz (hm hz)
  · have hrad := hcases.1 (le_of_not_gt hz)
    have hempty : {x | Upper.radius ell z < |screenEstimate i mean m x - mean i|} = ∅ := by
      ext x
      change (Upper.radius ell z < |screenEstimate i mean m x - mean i|) ↔ False
      rw [hrad]
      have h : 0 ≤ screenEstimate i mean m x ∧ screenEstimate i mean m x ≤ 1 := clipRange _
      have hbound : |screenEstimate i mean m x - mean i| ≤ 1 := by
        apply abs_le.mpr
        constructor <;> linarith [h.1, h.2, (hμ i).1, (hμ i).2]
      simp [not_lt_of_ge hbound]
    rw [hempty, measureReal_empty]
    positivity

theorem validationFailure [DecidablePred (· ∈ (acceptedEvent (I := I)))]
    (S : Finset I) (p mean : I → ℝ) (n z ell t : ℝ) (m : ℕ)
    (noise : Measure ℝ) [IsProbabilityMeasure noise]
    (hNoise : ScaledMGF noise id 1 1) (hn : 0 < n) (hp : ∀ j, 0 < p j)
    (hmass : ∑ j : I, p j = 1) (hS : S.Nonempty) (hz0 : 0 ≤ z)
    (hcap : ∀ i ∈ S, z ≤ n * p i) (hell : 0 < ell) (ht : 0 < t)
    (hsmall : t * ell < 1 / 16) (hcount : n / 2 ≤ (m : ℝ))
    (hsize : 1 / 4 ≤ z * (S.card : ℝ) * t ^ 2)
    (hμ : ∀ j, 0 ≤ mean j ∧ mean j ≤ 1) :
    (iidLaw (rawLaw p noise) m).real {x | 16 * ell * t <
      |validationEstimate S p mean z n m x - Upper.value S mean|} ≤
      3 * Real.exp (-(4 * ell ^ 2)) := by
  letI := rawProbability p noise (fun j => (hp j).le) hmass
  letI := iidProbability (rawLaw p noise) m
  let v := Upper.value S mean
  let lower : ℝ := 1 / (16 * t ^ 2)
  let a := 16 * ell * t
  let E : Set (SampleSpace (Option I × ℝ) m) :=
    {x | (iidCount acceptedEvent m x : ℝ) < lower ∨
      a ≤ |iidSum (maskedReward mean v) m x| / (iidCount acceptedEvent m x : ℝ)}
  let f := iidProject (projectTrial S p z n) m
  have hsub : {x | a < |validationEstimate S p mean z n m x - v|} ⊆ f ⁻¹' E := by
    intro x hx
    change a < |validationEstimate S p mean z n m x - v| at hx
    change (iidCount acceptedEvent m (f x) : ℝ) < lower ∨
      a ≤ |iidSum (maskedReward mean v) m (f x)| / (iidCount acceptedEvent m (f x) : ℝ)
    by_cases hlow : (iidCount acceptedEvent m (f x) : ℝ) < lower
    · exact Or.inl hlow
    · right
      have hlower : 0 < lower := by dsimp [lower]; positivity
      have hpos : 0 < (iidCount acceptedEvent m (f x) : ℝ) := hlower.trans_le (le_of_not_gt hlow)
      have hv := averageRange S mean hS hμ
      have h := estimateError (projectTrial S p z n) (projectTrial S p z n ∘ observe mean)
        (maskedReward mean v) v m x (validationRecordCount S p mean z n)
        (validationRecordValue S p mean z n v) hv.1 hv.2 hpos
      exact hx.le.trans h
  have hlaw : Measure.map f (iidLaw (rawLaw p noise) m) =
      iidLaw ((collapsedLaw S p z n).prod noise) m := by
    rw [show f = iidProject (projectTrial S p z n) m by rfl,
      iidProjectLaw _ (projectTrialMeasurable S p z n),
      projectTrialLaw S p z n noise hS hn hz0 hp hcap hmass]
  have hE : MeasurableSet E := projectedTail_measurable (maskedReward mean v)
    (maskedReward_measurable mean v) m lower a
  change (iidLaw (rawLaw p noise) m).real
    {x | a < |validationEstimate S p mean z n m x - v|} ≤ _
  calc
    _ ≤ (iidLaw (rawLaw p noise) m).real (f ⁻¹' E) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ = (iidLaw ((collapsedLaw S p z n).prod noise) m).real E :=
      projectionEvent _ f (iidProjectMeasurable _ (projectTrialMeasurable S p z n) m) _ hlaw E hE
    _ ≤ _ := acceptedValidationTail S p z n ell t m noise mean hμ hNoise hS hn hz0 hp hcap
      hmass hcount hell ht hsmall hsize

end
end FrontierRL.Offline.Joint

namespace FrontierRL.Offline.Joint
open MeasureTheory
open Confidence Accept
noncomputable section

variable {I G : Type} [Fintype I] [DecidableEq I]
variable [MeasurableSpace I] [MeasurableSingletonClass I]
variable [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)]
variable [DecidablePred (· ∈ (acceptedEvent (I := I)))]

def firstFailure (groups : Finset G) (arms : G → Finset I) (z : G → ℝ)
    (mean : I → ℝ) (ell : ℝ) (m : ℕ) : Set (SampleSpace (RawTrial I) m) :=
  ⋃ g ∈ groups, ⋃ i ∈ arms g,
    {x | Upper.radius ell (z g) < |screenEstimate i mean m x - mean i|}

theorem firstFailure_measurable (groups : Finset G) (arms : G → Finset I) (z : G → ℝ)
    (mean : I → ℝ) (ell : ℝ) (m : ℕ) :
    MeasurableSet (firstFailure groups arms z mean ell m) := by
  unfold firstFailure
  apply MeasurableSet.biUnion groups.finite_toSet.countable
  intro g _
  apply MeasurableSet.biUnion (arms g).finite_toSet.countable
  intro i _
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((screenEstimate_measurable i mean m).sub measurable_const))

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)] in
theorem firstGood (groups : Finset G) (arms : G → Finset I) (z : G → ℝ)
    (mean : I → ℝ) (ell : ℝ) (m : ℕ) (x : SampleSpace (RawTrial I) m)
    (hx : x ∉ firstFailure groups arms z mean ell m) :
    ∀ g ∈ groups, ∀ i ∈ arms g,
      |screenEstimate i mean m x - mean i| ≤ Upper.radius ell (z g) := by
  intro g hg i hi
  by_contra h
  exact hx (Set.mem_iUnion₂.mpr ⟨g, hg,
    Set.mem_iUnion₂.mpr ⟨i, hi, lt_of_not_ge h⟩⟩)

theorem firstFailure_bound (groups : Finset G) (arms : G → Finset I) (z : G → ℝ)
    (p mean : I → ℝ) (A Q n ell : ℝ) (m : ℕ) (noise : Measure ℝ)
    [IsProbabilityMeasure noise] (hNoise : ScaledMGF noise id 1 1)
    (hn : 0 < n) (hp : ∀ i, 0 < p i) (hmass : ∑ i : I, p i = 1)
    (hell : 1 ≤ ell) (hz0 : ∀ g ∈ groups, 0 ≤ z g)
    (hμ : ∀ i, 0 ≤ mean i ∧ mean i ≤ 1)
    (hm : ∀ g ∈ groups, ∀ i ∈ arms g,
      144 * ell ^ 2 < z g → z g / 3 ≤ (m : ℝ) * p i)
    (hA : 1 ≤ A) (hQ : 6 * A ≤ Q) (hlog : ell ^ 2 = Real.log Q)
    (hsize : ∑ g ∈ groups, ((arms g).card : ℝ) ≤ A) :
    (iidLaw (rawLaw p noise) m).real (firstFailure groups arms z mean ell m) ≤
      1 / (2 * Q ^ 3) := by
  letI := rawProbability p noise (fun i => (hp i).le) hmass
  letI := iidProbability (rawLaw p noise) m
  let law := iidLaw (rawLaw p noise) m
  let event := fun g i => {x : SampleSpace (RawTrial I) m |
    Upper.radius ell (z g) < |screenEstimate i mean m x - mean i|}
  let bound := 3 * Real.exp (-(4 * ell ^ 2))
  have hbound : ∀ g ∈ groups, ∀ i ∈ arms g, law.real (event g i) ≤ bound := by
    intro g hg i hi
    have ht := screeningFailure i p mean n (z g) ell m noise hNoise hn hp hmass
      hell (hz0 g hg) hμ (hm g hg i hi)
    exact ht.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ell])) (by norm_num))
  unfold firstFailure
  calc
    law.real (⋃ g ∈ groups, ⋃ i ∈ arms g, event g i)
        ≤ ∑ g ∈ groups, law.real (⋃ i ∈ arms g, event g i) :=
      measureReal_biUnion_finset_le groups _
    _ ≤ ∑ g ∈ groups, ∑ i ∈ arms g, law.real (event g i) := by
      apply Finset.sum_le_sum
      intro g _
      exact measureReal_biUnion_finset_le (arms g) _
    _ ≤ ∑ g ∈ groups, ∑ _i ∈ arms g, bound := by
      apply Finset.sum_le_sum
      intro g hg
      exact Finset.sum_le_sum (hbound g hg)
    _ = (∑ g ∈ groups, ((arms g).card : ℝ)) * bound := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
    _ ≤ A * bound := mul_le_mul_of_nonneg_right hsize (by dsimp [bound]; positivity)
    _ = 3 * A * Real.exp (-(4 * ell ^ 2)) := by dsimp [bound]; ring
    _ ≤ _ := exponentialBudget A Q ell hA hQ hlog

def retained (arms : G → Finset I) (z : G → ℝ) (mean : I → ℝ) (ell : ℝ)
    (m : ℕ) (g : G) (x : SampleSpace (RawTrial I) m) : Finset I :=
  Upper.survivors arms z (fun i => screenEstimate i mean m x) ell g

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)] in
theorem retainedSubset (arms : G → Finset I) (z : G → ℝ) (mean : I → ℝ) (ell : ℝ)
    (m : ℕ) (g : G) (x : SampleSpace (RawTrial I) m) :
    retained arms z mean ell m g x ⊆ arms g := Upper.screen_subset _ _ _

theorem retainedMember_measurable (arms : G → Finset I) (z : G → ℝ)
    (mean : I → ℝ) (ell : ℝ) (m : ℕ) (g : G) (i : I) :
    MeasurableSet {x | i ∈ retained arms z mean ell m g x} := by
  classical
  by_cases hi : i ∈ arms g
  · have heq : {x | i ∈ retained arms z mean ell m g x} =
      ⋂ j : I, {x | j ∈ arms g → screenEstimate j mean m x ≤
        screenEstimate i mean m x + 2 * Upper.radius ell (z g)} := by
      ext x
      simp [retained, Upper.survivors, Upper.mem_screen, hi]
    rw [heq]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j ∈ arms g
    · simp only [hj, true_implies]
      exact measurableSet_le (screenEstimate_measurable j mean m)
        ((screenEstimate_measurable i mean m).add measurable_const)
    · simp [hj]
  · have heq : {x | i ∈ retained arms z mean ell m g x} = ∅ := by
      ext x
      simp [retained, Upper.survivors, Upper.mem_screen, hi]
    rw [heq]
    exact MeasurableSet.empty

theorem retainedFiber_measurable (arms : G → Finset I) (z : G → ℝ)
    (mean : I → ℝ) (ell : ℝ) (m : ℕ) (g : G) (S : Finset I) :
    MeasurableSet {x | retained arms z mean ell m g x = S} := by
  classical
  have heq : {x | retained arms z mean ell m g x = S} =
      ⋂ i : I, {x | (i ∈ retained arms z mean ell m g x ↔ i ∈ S)} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact Finset.ext_iff
  rw [heq]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ S
  · simpa [hi] using retainedMember_measurable arms z mean ell m g i
  · have he : {x | i ∈ retained arms z mean ell m g x ↔ i ∈ S} =
        {x | i ∈ retained arms z mean ell m g x}ᶜ := by
      ext x
      simp [hi]
    rw [he]
    exact (retainedMember_measurable arms z mean ell m g i).compl

def jointScore (arms : G → Finset I) (z : G → ℝ) (p mean : I → ℝ)
    (n ell : ℝ) (m₁ m₂ : ℕ) (pair : SampleSpace (RawTrial I) m₁ × SampleSpace (RawTrial I) m₂)
    (g : G) : ℝ :=
  validationEstimate (retained arms z mean ell m₁ g pair.1) p mean (z g) n m₂ pair.2

theorem jointScore_measurable (arms : G → Finset I) (z : G → ℝ) (p mean : I → ℝ)
    (n ell : ℝ) (m₁ m₂ : ℕ) (g : G) :
    Measurable (fun pair => jointScore arms z p mean n ell m₁ m₂ pair g) := by
  classical
  intro T hT
  have heq : (fun pair => jointScore arms z p mean n ell m₁ m₂ pair g) ⁻¹' T =
      ⋃ S ∈ (arms g).powerset,
        ({x | retained arms z mean ell m₁ g x = S} ×ˢ
          (validationEstimate S p mean (z g) n m₂ ⁻¹' T)) := by
    ext pair
    constructor
    · intro hp
      exact Set.mem_iUnion₂.mpr ⟨retained arms z mean ell m₁ g pair.1,
        Finset.mem_powerset.mpr (retainedSubset arms z mean ell m₁ g pair.1), rfl, hp⟩
    · intro hp
      obtain ⟨S, _, hS, hval⟩ := Set.mem_iUnion₂.mp hp
      change jointScore arms z p mean n ell m₁ m₂ pair g ∈ T
      unfold jointScore
      change retained arms z mean ell m₁ g pair.1 = S at hS
      rw [hS]
      exact hval
  rw [heq]
  apply MeasurableSet.biUnion (arms g).powerset.finite_toSet.countable
  intro S _
  exact (retainedFiber_measurable arms z mean ell m₁ g S).prod
    (validationEstimate_measurable S p mean (z g) n m₂ hT)

def candidates (groups : Finset G) (arms : G → Finset I) (z : G → ℝ)
    (mean : I → ℝ) (ell t : ℝ) (m₁ : ℕ) (x : SampleSpace (RawTrial I) m₁) : Finset G :=
  Upper.validationGroups groups arms z (fun i => screenEstimate i mean m₁ x) ell t

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)] in
theorem candidate_mem (groups : Finset G) (arms : G → Finset I) (z : G → ℝ)
    (mean : I → ℝ) (ell t : ℝ) (m₁ : ℕ) (x : SampleSpace (RawTrial I) m₁) (g : G) :
    g ∈ candidates groups arms z mean ell t m₁ x ↔
      g ∈ groups ∧ 1 ≤ z g * ((arms g).card : ℝ) * t ^ 2 ∧
        1 / 4 ≤ z g * ((retained arms z mean ell m₁ g x).card : ℝ) * t ^ 2 := by
  classical
  simp [candidates, Upper.validationGroups, Upper.active, retained, and_assoc]

def secondFailure (groups : Finset G) (arms : G → Finset I) (z : G → ℝ)
    (p mean : I → ℝ) (n ell t : ℝ) (m₁ m₂ : ℕ) :
    Set (SampleSpace (RawTrial I) m₁ × SampleSpace (RawTrial I) m₂) := by
  classical
  exact ⋃ g ∈ groups, ⋃ S ∈ ((arms g).powerset.filter (fun S =>
    1 ≤ z g * ((arms g).card : ℝ) * t ^ 2 ∧ 1 / 4 ≤ z g * (S.card : ℝ) * t ^ 2)),
    ({x | retained arms z mean ell m₁ g x = S} ×ˢ
      {y | 16 * ell * t < |validationEstimate S p mean (z g) n m₂ y - Upper.value S mean|})

theorem secondFailure_measurable (groups : Finset G) (arms : G → Finset I) (z : G → ℝ)
    (p mean : I → ℝ) (n ell t : ℝ) (m₁ m₂ : ℕ) :
    MeasurableSet (secondFailure groups arms z p mean n ell t m₁ m₂) := by
  classical
  unfold secondFailure
  apply MeasurableSet.biUnion groups.finite_toSet.countable
  intro g _
  apply MeasurableSet.biUnion (Finset.finite_toSet _).countable
  intro S _
  exact (retainedFiber_measurable arms z mean ell m₁ g S).prod
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((validationEstimate_measurable S p mean (z g) n m₂).sub measurable_const)))

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)] in
theorem secondFailure_iff (groups : Finset G) (arms : G → Finset I) (z : G → ℝ)
    (p mean : I → ℝ) (n ell t : ℝ) (m₁ m₂ : ℕ)
    (pair : SampleSpace (RawTrial I) m₁ × SampleSpace (RawTrial I) m₂) :
    pair ∈ secondFailure groups arms z p mean n ell t m₁ m₂ ↔
      ∃ g ∈ candidates groups arms z mean ell t m₁ pair.1,
        16 * ell * t < |jointScore arms z p mean n ell m₁ m₂ pair g -
          Upper.value (retained arms z mean ell m₁ g pair.1) mean| := by
  classical
  unfold secondFailure
  constructor
  · intro h
    obtain ⟨g, hg, hS⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨S, hs, heq, hbad⟩ := Set.mem_iUnion₂.mp hS
    have hfilter := Finset.mem_filter.mp hs
    change retained arms z mean ell m₁ g pair.1 = S at heq
    refine ⟨g, (candidate_mem groups arms z mean ell t m₁ pair.1 g).mpr
      ⟨hg, hfilter.2.1, ?_⟩, ?_⟩
    · rw [heq]
      exact hfilter.2.2
    · unfold jointScore
      rw [heq]
      exact hbad
  · rintro ⟨g, hg, hbad⟩
    have hc := (candidate_mem groups arms z mean ell t m₁ pair.1 g).mp hg
    let S := retained arms z mean ell m₁ g pair.1
    refine Set.mem_iUnion₂.mpr ⟨g, hc.1, Set.mem_iUnion₂.mpr ⟨S, ?_, rfl, hbad⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (retainedSubset arms z mean ell m₁ g pair.1), hc.2⟩

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)] in
theorem secondGood (groups : Finset G) (arms : G → Finset I) (z : G → ℝ)
    (p mean : I → ℝ) (n ell t : ℝ) (m₁ m₂ : ℕ)
    (pair : SampleSpace (RawTrial I) m₁ × SampleSpace (RawTrial I) m₂)
    (hx : pair ∉ secondFailure groups arms z p mean n ell t m₁ m₂) :
    ∀ g ∈ candidates groups arms z mean ell t m₁ pair.1,
      |jointScore arms z p mean n ell m₁ m₂ pair g -
        Upper.value (retained arms z mean ell m₁ g pair.1) mean| ≤ 16 * ell * t := by
  intro g hg
  by_contra h
  exact hx ((secondFailure_iff groups arms z p mean n ell t m₁ m₂ pair).mpr
    ⟨g, hg, lt_of_not_ge h⟩)

theorem secondFailure_bound (groups : Finset G) (arms : G → Finset I) (z : G → ℝ)
    (p mean : I → ℝ) (A Q n ell t : ℝ) (m₁ m₂ : ℕ) (noise : Measure ℝ)
    [IsProbabilityMeasure noise] (hNoise : ScaledMGF noise id 1 1)
    (hn : 0 < n) (hp : ∀ i, 0 < p i) (hmass : ∑ i : I, p i = 1)
    (hell : 1 ≤ ell) (ht : 0 < t) (hsmall : t * ell < 1 / 16)
    (hcount : n / 2 ≤ (m₂ : ℝ)) (hz0 : ∀ g ∈ groups, 0 ≤ z g)
    (hcap : ∀ g ∈ groups, ∀ i ∈ arms g, z g ≤ n * p i)
    (hμ : ∀ i, 0 ≤ mean i ∧ mean i ≤ 1)
    (harms : ∀ g ∈ groups, (arms g).Nonempty)
    (hA : 1 ≤ A) (hQ : 6 * A ≤ Q) (hlog : ell ^ 2 = Real.log Q)
    (hsize : (groups.card : ℝ) ≤ A) (x : SampleSpace (RawTrial I) m₁) :
    (iidLaw (rawLaw p noise) m₂).real
      (Prod.mk x ⁻¹' secondFailure groups arms z p mean n ell t m₁ m₂) ≤ 1 / (2 * Q ^ 3) := by
  letI := rawProbability p noise (fun i => (hp i).le) hmass
  letI := iidProbability (rawLaw p noise) m₂
  let active := candidates groups arms z mean ell t m₁ x
  let event := fun g => {y : SampleSpace (RawTrial I) m₂ | 16 * ell * t <
    |jointScore arms z p mean n ell m₁ m₂ (x, y) g -
      Upper.value (retained arms z mean ell m₁ g x) mean|}
  have heq : Prod.mk x ⁻¹' secondFailure groups arms z p mean n ell t m₁ m₂ =
      ⋃ g ∈ active, event g := by
    ext y
    rw [Set.mem_preimage, secondFailure_iff, Set.mem_iUnion₂]
    simp [active, event]
  rw [heq]
  have hsub : active ⊆ groups := fun g hg =>
    ((candidate_mem groups arms z mean ell t m₁ x g).mp hg).1
  have hc : (active.card : ℝ) ≤ A :=
    (by exact_mod_cast Finset.card_le_card hsub : (active.card : ℝ) ≤ (groups.card : ℝ)).trans hsize
  apply confidenceUnion _ active event A Q ell hA hQ hlog hc
  intro g hg
  have hh := (candidate_mem groups arms z mean ell t m₁ x g).mp hg
  let S := retained arms z mean ell m₁ g x
  have hS : S.Nonempty := Upper.screen_nonempty (arms g) (fun i => screenEstimate i mean m₁ x)
    (Upper.radius ell (z g)) (harms g hh.1) (Upper.radius_nonneg ell (z g) (by linarith))
  exact validationFailure S p mean n (z g) ell t m₂ noise hNoise hn hp hmass hS
    (hz0 g hh.1) (fun i hi => hcap g hh.1 i (retainedSubset arms z mean ell m₁ g x hi))
    (by linarith) ht hsmall hcount hh.2.2 hμ

end
end FrontierRL.Offline.Joint

namespace FrontierRL.Offline.Joint
open MeasureTheory
open Confidence Accept
noncomputable section

variable {I G : Type} [Fintype I] [DecidableEq I]
variable [MeasurableSpace I] [MeasurableSingletonClass I]
variable [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)]
variable [DecidablePred (· ∈ (acceptedEvent (I := I)))]

theorem logScale (A n : ℝ) (hA : 1 ≤ A) (hn : 1 ≤ n) :
    1 ≤ Real.sqrt (Real.log (100 * A * (n + 1))) ∧
      Real.sqrt (Real.log (100 * A * (n + 1))) ^ 2 = Real.log (100 * A * (n + 1)) := by
  let Q := 100 * A * (n + 1)
  have hQ : 4 ≤ Q := by
    dsimp [Q]
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hn)]
  have hQpos : 0 < Q := by linarith
  have hx : Real.exp (1 / 2) ≤ 2 := by
    have h := Real.exp_bound_div_one_sub_of_interval (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have he : Real.exp 1 ≤ 4 := by
    calc
      Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]
        norm_num
      _ ≤ (2 : ℝ) * 2 := mul_le_mul hx hx (Real.exp_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have hlog : 1 ≤ Real.log Q := (Real.le_log_iff_exp_le hQpos).2 (he.trans hQ)
  have hlog0 : 0 ≤ Real.log Q := by linarith
  exact ⟨by simpa using Real.sqrt_le_sqrt hlog, Real.sq_sqrt hlog0⟩

-- The common data law has independent blocks of floor(N/2) and ceil(N/2)
-- iid action/coin/noise records. Selection measurability and integrability
-- follow from the independently checked finite-fiber selection theorem.
theorem rawUpperRisk [Countable G] (groups : Finset G) (arms : G → Finset I) (z : G → ℝ)
    (p mean : I → ℝ) (A theta ell K : ℝ) (N : ℕ) (fallback : I)
    (noise : Measure ℝ) [IsProbabilityMeasure noise] (hNoise : ScaledMGF noise id 1 1)
    (hA : 1 ≤ A) (hN : 1 ≤ N) (hK : 1 ≤ K) (hell : 1 ≤ ell)
    (hlog : ell ^ 2 = Real.log (100 * A * ((N : ℝ) + 1)))
    (hp : ∀ i, 0 < p i) (hpMass : ∑ i : I, p i = 1)
    (hμ : ∀ i, 0 ≤ mean i ∧ mean i ≤ 1)
    (htheta0 : 0 ≤ theta) (htheta : theta ≤ 1)
    (harms : ∀ g ∈ groups, (arms g).Nonempty)
    (hM : ∀ g ∈ groups, ((arms g).card : ℝ) ≤ A)
    (hz : ∀ g ∈ groups, 0 ≤ z g ∧ z g ≤ (N : ℝ))
    (hcap : ∀ g ∈ groups, ∀ i ∈ arms g, z g ≤ (N : ℝ) * p i)
    (hMass : ∀ g ∈ groups, z g * ((arms g).card : ℝ) ≤ (N : ℝ))
    (hmean : ∀ g ∈ groups, ∀ i ∈ arms g, mean i ≤ theta)
    (hbudget : ∑ g ∈ groups, ((Upper.bad (arms g) mean theta).card : ℝ) = K)
    (hsize : ∑ g ∈ groups, ((arms g).card : ℝ) ≤ A)
    (hGroupCount : (groups.card : ℝ) ≤ A) :
    (∫ pair, upperLoss groups arms z mean
      (fun i => screenEstimate i mean (N / 2) pair.1)
      (jointScore arms z p mean (N : ℝ) ell (N / 2) (N - N / 2) pair)
      theta ell K fallback
      ∂(iidLaw (rawLaw p noise) (N / 2)).prod (iidLaw (rawLaw p noise) (N - N / 2))) ≤
      161 * ell * Upper.rate groups arms z K := by
  let n : ℝ := N
  let m₁ := N / 2
  let m₂ := N - N / 2
  let Q := 100 * A * (n + 1)
  let s := Upper.rate groups arms z K
  let t := 2 * s
  let mu := iidLaw (rawLaw p noise) m₁
  let nu := iidLaw (rawLaw p noise) m₂
  let estimate := fun x i => screenEstimate i mean m₁ x
  let score := jointScore arms z p mean n ell m₁ m₂
  let loss := fun pair => upperLoss groups arms z mean (estimate pair.1) (score pair) theta ell K fallback
  letI := rawProbability p noise (fun i => (hp i).le) hpMass
  letI := iidProbability (rawLaw p noise) m₁
  letI := iidProbability (rawLaw p noise) m₂
  have hint : Integrable loss (mu.prod nu) :=
    Selection.upperLoss_integrable (mu.prod nu) groups arms z mean
      (fun pair => estimate pair.1) score theta ell K fallback htheta0 htheta
      (fun i => (hμ i).1) (fun i => (hμ i).2)
      (fun i => (screenEstimate_measurable i mean m₁).comp measurable_fst)
      (jointScore_measurable arms z p mean n ell m₁ m₂)
  have hn : 1 ≤ n := by
    dsimp [n]
    exact_mod_cast hN
  have hQ : 6 * A ≤ Q := by
    dsimp [Q]
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hn)]
  have hw := Upper.feasible_small groups arms z A n K hA hn hK hM hz hMass
  have hs : 0 < s := (Upper.rate_range groups arms z K _ hw).1
  have ht : 0 < t := by dsimp [t]; linarith
  have hm₂ : n / 2 ≤ (m₂ : ℝ) := by
    have h : N ≤ 2 * (N - N / 2) := by omega
    have hc : (N : ℝ) ≤ 2 * ((N - N / 2 : ℕ) : ℝ) := by exact_mod_cast h
    dsimp [n, m₂]
    linarith
  have hm₁ : ∀ g ∈ groups, ∀ i ∈ arms g, 144 * ell ^ 2 < z g →
      z g / 3 ≤ (m₁ : ℝ) * p i := by
    intro g hg i hi hhigh
    by_cases hsmall : N = 1
    · have hzle := (hz g hg).2
      rw [hsmall] at hzle
      norm_num at hzle
      nlinarith [sq_nonneg (ell - 1)]
    · have hN2 : 2 ≤ N := by omega
      have hcount : N ≤ 3 * (N / 2) := by omega
      have hcountR : (N : ℝ) ≤ 3 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast hcount
      have hm : n / 3 ≤ (m₁ : ℝ) := by dsimp [n, m₁]; linarith
      calc
        z g / 3 ≤ ((N : ℝ) * p i) / 3 :=
          div_le_div_of_nonneg_right (hcap g hg i hi) (by norm_num)
        _ = (n / 3) * p i := by dsimp [n]; ring
        _ ≤ (m₁ : ℝ) * p i := mul_le_mul_of_nonneg_right hm (hp i).le
  change (∫ pair, loss pair ∂mu.prod nu) ≤ 161 * ell * s
  by_cases hsmall : t * ell < 1 / 16
  · have h1 := firstFailure_bound groups arms z p mean A Q n ell m₁ noise hNoise
      (by linarith) hp hpMass hell (fun g hg => (hz g hg).1) hμ hm₁ hA hQ hlog hsize
    have h2 := secondFailure_bound groups arms z p mean A Q n ell t m₁ m₂ noise hNoise
      (by linarith) hp hpMass hell ht hsmall hm₂ (fun g hg => (hz g hg).1)
      hcap hμ harms hA hQ hlog hGroupCount
    exact composedUpperRisk mu nu groups arms z mean estimate score A n theta ell K fallback
      hA hn hK hell htheta (fun i => (hμ i).1) harms hM hz hMass hmean hbudget
      (firstFailure groups arms z mean ell m₁)
      (secondFailure groups arms z p mean n ell t m₁ m₂)
      (firstFailure_measurable groups arms z mean ell m₁)
      (secondFailure_measurable groups arms z p mean n ell t m₁ m₂)
      h1 h2 (firstGood groups arms z mean ell m₁)
      (secondGood groups arms z p mean n ell t m₁ m₂) hint
  · have hbound : 1 ≤ 161 * ell * s := by
      have hh := le_of_not_gt hsmall
      dsimp [t] at hh
      linarith
    have hcapLoss : ∀ pair, loss pair ≤ 1 := fun pair =>
      lossCap groups arms z mean (estimate pair.1) (score pair) theta ell K fallback
        htheta (fun i => (hμ i).1)
    calc
      (∫ pair, loss pair ∂mu.prod nu) ≤ ∫ _pair, (1 : ℝ) ∂mu.prod nu :=
        integral_mono hint (integrable_const _) hcapLoss
      _ = 1 := by simp
      _ ≤ _ := hbound

-- Expected loss of the actual randomized one-arm recommendation kernel.
theorem rawRecommendationRisk [Countable G] (groups : Finset G) (arms : G → Finset I)
    (z : G → ℝ) (p mean : I → ℝ) (A theta ell K : ℝ) (N : ℕ) (fallback : I)
    (noise : Measure ℝ) [IsProbabilityMeasure noise] (hNoise : ScaledMGF noise id 1 1)
    (hA : 1 ≤ A) (hN : 1 ≤ N) (hK : 1 ≤ K) (hell : 1 ≤ ell)
    (hlog : ell ^ 2 = Real.log (100 * A * ((N : ℝ) + 1)))
    (hp : ∀ i, 0 < p i) (hpMass : ∑ i : I, p i = 1)
    (hμ : ∀ i, 0 ≤ mean i ∧ mean i ≤ 1)
    (htheta0 : 0 ≤ theta) (htheta : theta ≤ 1)
    (harms : ∀ g ∈ groups, (arms g).Nonempty)
    (hM : ∀ g ∈ groups, ((arms g).card : ℝ) ≤ A)
    (hz : ∀ g ∈ groups, 0 ≤ z g ∧ z g ≤ (N : ℝ))
    (hcap : ∀ g ∈ groups, ∀ i ∈ arms g, z g ≤ (N : ℝ) * p i)
    (hMass : ∀ g ∈ groups, z g * ((arms g).card : ℝ) ≤ (N : ℝ))
    (hmean : ∀ g ∈ groups, ∀ i ∈ arms g, mean i ≤ theta)
    (hbudget : ∑ g ∈ groups, ((Upper.bad (arms g) mean theta).card : ℝ) = K)
    (hsize : ∑ g ∈ groups, ((arms g).card : ℝ) ≤ A)
    (hGroupCount : (groups.card : ℝ) ≤ A) :
    (∫ pair, theta - (∑ i : I, Selection.recommendationMass groups arms z
      (fun j => screenEstimate j mean (N / 2) pair.1)
      (jointScore arms z p mean (N : ℝ) ell (N / 2) (N - N / 2) pair)
      ell K fallback i * mean i)
      ∂(iidLaw (rawLaw p noise) (N / 2)).prod (iidLaw (rawLaw p noise) (N - N / 2))) ≤
      161 * ell * Upper.rate groups arms z K := by
  simp only [Selection.recommendationMass_value]
  exact rawUpperRisk groups arms z p mean A theta ell K N fallback noise hNoise
    hA hN hK hell hlog hp hpMass hμ htheta0 htheta harms hM hz hcap hMass hmean hbudget
    hsize hGroupCount

end
end FrontierRL.Offline.Joint

namespace FrontierRL.Offline.Dyadic
open Finset
noncomputable section

variable {I : Type} [Fintype I]

-- A rare bin is none. Every some j is exactly the half-open dyadic
-- interval [2^j, 2^(j+1)) above the rare cutoff.
def index (x : ℝ) : ℤ := ⌊Real.log x / Real.log 2⌋

def cutoff (I : Type) [Fintype I] : ℝ := 1 / (Fintype.card I : ℝ)

def effective (n : ℕ) (p : I → ℝ) (i : I) : ℝ := (n : ℝ) * p i

def label (n : ℕ) (p : I → ℝ) (i : I) : Option ℤ :=
  if effective n p i < cutoff I then none else some (index (effective n p i))

def groups (n : ℕ) (p : I → ℝ) : Finset (Option ℤ) := univ.image (label n p)

def arms (n : ℕ) (p : I → ℝ) (g : Option ℤ) : Finset I :=
  univ.filter (fun i => label n p i = g)

def scale : Option ℤ → ℝ
  | none => 0
  | some j => (2 : ℝ) ^ j

def weight (g : Option ℤ) : ℝ := Upper.weight (scale g)

def armWeight (n : ℕ) (p : I → ℝ) (i : I) : ℝ := weight (label n p i)

def actual (n : ℕ) (p : I → ℝ) (g : Option ℤ) : ℝ := ∑ i ∈ arms n p g, effective n p i

theorem dyadicIndexBounds (x : ℝ) (hx : 0 < x) :
    (2 : ℝ) ^ index x ≤ x ∧ x < (2 : ℝ) ^ (index x + 1) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : ((index x : ℤ) : ℝ) ≤ Real.log x / Real.log 2 := Int.floor_le _
  have hu : Real.log x / Real.log 2 < ((index x : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · apply (Real.log_le_log_iff (zpow_pos (by norm_num) _) hx).1
    rw [Real.log_zpow]
    exact (le_div_iff₀ hlog).1 hl
  · apply (Real.log_lt_log_iff hx (zpow_pos (by norm_num) _)).1
    rw [Real.log_zpow, Int.cast_add, Int.cast_one]
    exact (div_lt_iff₀ hlog).1 hu

theorem dyadicIndexUnique (x : ℝ) (hx : 0 < x) (j : ℤ)
    (hl : (2 : ℝ) ^ j ≤ x) (hu : x < (2 : ℝ) ^ (j + 1)) :
    index x = j := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := (Real.log_le_log_iff (zpow_pos (by norm_num) _) hx).2 hl
  have h2 := (Real.log_lt_log_iff hx (zpow_pos (by norm_num) _)).2 hu
  rw [Real.log_zpow] at h1
  rw [Real.log_zpow, Int.cast_add, Int.cast_one] at h2
  exact Int.floor_eq_iff.2 ⟨(le_div_iff₀ hlog).2 h1, (div_lt_iff₀ hlog).2 h2⟩

theorem indexPower (j : ℤ) : index ((2 : ℝ) ^ j) = j := by
  have hp : 0 < (2 : ℝ) ^ j := zpow_pos (by norm_num) _
  apply dyadicIndexUnique _ hp j le_rfl
  rw [zpow_add₀ (by norm_num), zpow_one]
  linarith

theorem memArms (n : ℕ) (p : I → ℝ) (g : Option ℤ) (i : I) :
    i ∈ arms n p g ↔ label n p i = g := by simp [arms]

theorem memGroups (n : ℕ) (p : I → ℝ) (g : Option ℤ) :
    g ∈ groups n p ↔ ∃ i, label n p i = g := by simp [groups]

theorem groupNonempty (n : ℕ) (p : I → ℝ) (g : Option ℤ) :
    g ∈ groups n p ↔ (arms n p g).Nonempty := by
  rw [memGroups]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (memArms n p g i).2 hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (memArms n p g i).1 hi⟩

theorem labelMem (n : ℕ) (p : I → ℝ) (i : I) : label n p i ∈ groups n p :=
  (memGroups n p _).2 ⟨i, rfl⟩

theorem armInOwnBin (n : ℕ) (p : I → ℝ) (i : I) : i ∈ arms n p (label n p i) :=
  (memArms n p _ i).2 rfl

theorem scaleNonneg (g : Option ℤ) : 0 ≤ scale g := by
  cases g with
  | none => exact le_rfl
  | some j => exact (zpow_pos (by norm_num) j).le

theorem rareMembership (n : ℕ) (p : I → ℝ) (i : I) :
    i ∈ arms n p none ↔ effective n p i < cutoff I := by
  simp [memArms, label]

theorem regularMembership (n : ℕ) (p : I → ℝ) (i : I) (j : ℤ)
    (hx : 0 < effective n p i) :
    i ∈ arms n p (some j) ↔ cutoff I ≤ effective n p i ∧
      (2 : ℝ) ^ j ≤ effective n p i ∧ effective n p i < (2 : ℝ) ^ (j + 1) := by
  rw [memArms]
  unfold label
  by_cases h : effective n p i < cutoff I
  · simp [h, not_le_of_gt h]
  · simp only [h, if_false, Option.some.injEq, le_of_not_gt h, true_and]
    constructor
    · intro heq
      rw [← heq]
      exact dyadicIndexBounds _ hx
    · rintro ⟨hl, hu⟩
      exact dyadicIndexUnique _ hx j hl hu

theorem partitionSum (n : ℕ) (p : I → ℝ) (f : I → ℝ) :
    ∑ g ∈ groups n p, ∑ i ∈ arms n p g, f i = ∑ i : I, f i := by
  unfold groups arms
  exact sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem (label n p) hi) f

theorem partitionCard (n : ℕ) (p : I → ℝ) :
    ∑ g ∈ groups n p, (arms n p g).card = Fintype.card I := by
  unfold groups arms
  exact (card_eq_sum_card_image (label n p) univ).symm.trans (by simp)

theorem groupSize (n : ℕ) (p : I → ℝ) (g : Option ℤ) :
    (arms n p g).card ≤ Fintype.card I := card_le_univ _

theorem groupCountByArms (n : ℕ) (p : I → ℝ) :
    (groups n p).card ≤ Fintype.card I := by
  unfold groups
  exact card_image_le.trans_eq (by simp)

omit [Fintype I] in
theorem effectivePos (n : ℕ) (p : I → ℝ) (hn : 1 ≤ n) (hp : ∀ i, 0 < p i) (i : I) :
    0 < effective n p i := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  exact mul_pos hn0 (hp i)

theorem p_le_one (p : I → ℝ) (hp : ∀ i, 0 < p i) (hmass : ∑ i : I, p i = 1) (i : I) :
    p i ≤ 1 := by
  rw [← hmass]
  exact single_le_sum (fun j _ => (hp j).le) (mem_univ i)

theorem effectiveLe (n : ℕ) (p : I → ℝ) (hp : ∀ i, 0 < p i)
    (hmass : ∑ i : I, p i = 1) (i : I) : effective n p i ≤ (n : ℝ) := by
  unfold effective
  simpa using mul_le_mul_of_nonneg_left (p_le_one p hp hmass i) (Nat.cast_nonneg n)

theorem effectiveSum (n : ℕ) (p : I → ℝ) (hmass : ∑ i : I, p i = 1) :
    ∑ i : I, effective n p i = (n : ℝ) := by
  unfold effective
  rw [← mul_sum, hmass, mul_one]

theorem armScaleBounds (n : ℕ) (p : I → ℝ) (hn : 1 ≤ n) (hp : ∀ i, 0 < p i)
    (g : Option ℤ) (i : I) (hi : i ∈ arms n p g) :
    scale g ≤ effective n p i ∧
      (g = none → effective n p i < cutoff I) ∧
      (g ≠ none → effective n p i < 2 * scale g) := by
  have hx := effectivePos n p hn hp i
  cases g with
  | none =>
    exact ⟨hx.le, fun _ => (rareMembership n p i).1 hi, fun h => False.elim (h rfl)⟩
  | some j =>
    have hb := (regularMembership n p i j hx).1 hi
    refine ⟨hb.2.1, ?_, ?_⟩
    · intro h
      cases h
    · intro _
      change effective n p i < 2 * (2 : ℝ) ^ j
      have hu := hb.2.2
      rw [zpow_add₀ (by norm_num), zpow_one, mul_comm] at hu
      exact hu

theorem groupScaleLe (n : ℕ) (p : I → ℝ) (hn : 1 ≤ n) (hp : ∀ i, 0 < p i)
    (hmass : ∑ i : I, p i = 1) (g : Option ℤ) (hg : g ∈ groups n p) :
    scale g ≤ (n : ℝ) := by
  obtain ⟨i, hi⟩ := (groupNonempty n p g).1 hg
  exact ((armScaleBounds n p hn hp g i hi).1).trans (effectiveLe n p hp hmass i)

theorem actualUpper (n : ℕ) (p : I → ℝ) (hn : 1 ≤ n) (hp : ∀ i, 0 < p i)
    (hmass : ∑ i : I, p i = 1) (g : Option ℤ) :
    actual n p g ≤ (n : ℝ) := by
  unfold actual
  rw [← effectiveSum n p hmass]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
    (effectivePos n p hn hp i).le

theorem actualLower (n : ℕ) (p : I → ℝ) (hn : 1 ≤ n) (hp : ∀ i, 0 < p i)
    (g : Option ℤ) : scale g * ((arms n p g).card : ℝ) ≤ actual n p g := by
  unfold actual
  calc
    scale g * ((arms n p g).card : ℝ) = ∑ _i ∈ arms n p g, scale g := by
      simp [nsmul_eq_mul, mul_comm]
    _ ≤ _ := sum_le_sum fun i hi => (armScaleBounds n p hn hp g i hi).1

theorem actualRare (n : ℕ) (p : I → ℝ) (hA : 0 < Fintype.card I) :
    actual n p none ≤ 1 := by
  have hA0 : 0 < (Fintype.card I : ℝ) := by exact_mod_cast hA
  have hM : ((arms n p none).card : ℝ) ≤ (Fintype.card I : ℝ) :=
    by exact_mod_cast groupSize n p none
  unfold actual
  calc
    ∑ i ∈ arms n p none, effective n p i ≤ ∑ _i ∈ arms n p none, cutoff I :=
      sum_le_sum fun i hi => ((rareMembership n p i).1 hi).le
    _ = ((arms n p none).card : ℝ) * cutoff I := by simp [nsmul_eq_mul]
    _ ≤ (Fintype.card I : ℝ) * cutoff I :=
      mul_le_mul_of_nonneg_right hM (by unfold cutoff; positivity)
    _ = 1 := by unfold cutoff; field_simp

theorem actualRegular (n : ℕ) (p : I → ℝ) (hn : 1 ≤ n) (hp : ∀ i, 0 < p i)
    (g : Option ℤ) (hg : g ≠ none) : actual n p g ≤ 2 * ((arms n p g).card : ℝ) * scale g := by
  unfold actual
  calc
    ∑ i ∈ arms n p g, effective n p i ≤ ∑ _i ∈ arms n p g, 2 * scale g :=
      sum_le_sum fun i hi => ((armScaleBounds n p hn hp g i hi).2.2 hg).le
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem armWeightBounds (n : ℕ) (p : I → ℝ) (hn : 1 ≤ n)
    (hA : 1 ≤ Fintype.card I) (hp : ∀ i, 0 < p i) (i : I) :
    1 ≤ armWeight n p i ∧ effective n p i ≤ 2 * armWeight n p i ^ 2 := by
  let g := label n p i
  have hg := armInOwnBin n p i
  have hweight : 1 ≤ weight g := Upper.weight_ge_one _
  have hscale := scaleNonneg g
  have hs : Real.sqrt (scale g) ≤ weight g := le_max_right _ _
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).2 hs
  rw [Real.sq_sqrt hscale] at hsq
  refine ⟨hweight, ?_⟩
  change effective n p i ≤ 2 * weight g ^ 2
  by_cases hrare : g = none
  · have h := ((armScaleBounds n p hn hp g i hg).2.1 hrare).le
    have ha : 1 ≤ (Fintype.card I : ℝ) := by exact_mod_cast hA
    have hc : cutoff I ≤ 1 := (div_le_one (by linarith)).2 ha
    have hw2 : 1 ≤ weight g ^ 2 := by nlinarith
    linarith
  · have h := ((armScaleBounds n p hn hp g i hg).2.2 hrare).le
    linarith

end
end FrontierRL.Offline.Dyadic

namespace FrontierRL.Offline.Dyadic
open Finset
noncomputable section

variable {I : Type} [Fintype I]

theorem indexMono (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : index x ≤ index y := by
  unfold index
  exact Int.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log hx hxy)
    (Real.log_pos (by norm_num)).le)

theorem groupRange (n : ℕ) (p : I → ℝ) (hA : 1 ≤ Fintype.card I)
    (hn : 1 ≤ n) (hp : ∀ i, 0 < p i) (hmass : ∑ i : I, p i = 1) :
    groups n p ⊆ insert none ((Icc (index (cutoff I)) (index (n : ℝ))).image some) := by
  intro g hg
  cases g with
  | none => exact mem_insert_self _ _
  | some j =>
    obtain ⟨i, hi⟩ := (groupNonempty n p (some j)).1 hg
    have hx := effectivePos n p hn hp i
    have hr := (regularMembership n p i j hx).1 hi
    have hj := dyadicIndexUnique _ hx j hr.2.1 hr.2.2
    have hc : 0 < cutoff I := by unfold cutoff; positivity
    have hlo : index (cutoff I) ≤ j := by
      rw [← hj]
      exact indexMono _ _ hc hr.1
    have hhi : j ≤ index (n : ℝ) := by
      rw [← hj]
      exact indexMono _ _ hx (effectiveLe n p hp hmass i)
    exact mem_insert_of_mem (mem_image.mpr ⟨j, mem_Icc.mpr ⟨hlo, hhi⟩, rfl⟩)

theorem groupCountExact (n : ℕ) (p : I → ℝ) (hA : 1 ≤ Fintype.card I)
    (hn : 1 ≤ n) (hp : ∀ i, 0 < p i) (hmass : ∑ i : I, p i = 1) :
    ((groups n p).card : ℤ) ≤ 2 + ⌈Real.log ((Fintype.card I : ℝ) * (n : ℝ)) / Real.log 2⌉ := by
  let l := index (cutoff I)
  let u := index (n : ℝ)
  let a := Real.log (cutoff I) / Real.log 2
  let b := Real.log (n : ℝ) / Real.log 2
  have hA0 : 0 < (Fintype.card I : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hA)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hA1 : 1 ≤ (Fintype.card I : ℝ) := by exact_mod_cast hA
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hcut : 0 < cutoff I := by unfold cutoff; positivity
  have hcut1 : cutoff I ≤ 1 := (div_le_one hA0).2 hA1
  have hlu : l ≤ u := indexMono _ _ hcut (hcut1.trans hn1)
  have hrange : (groups n p).card ≤ (Icc l u).card + 1 := by
    calc
      _ ≤ (insert none ((Icc l u).image some)).card := card_le_card
        (groupRange n p hA hn hp hmass)
      _ ≤ ((Icc l u).image some).card + 1 := card_insert_le _ _
      _ ≤ (Icc l u).card + 1 := Nat.add_le_add_right card_image_le 1
  have hrangeZ : ((groups n p).card : ℤ) ≤ ((Icc l u).card : ℤ) + 1 := by
    exact_mod_cast hrange
  have hcard : ((Icc l u).card : ℤ) = u + 1 - l := Int.card_Icc_of_le (a := l) (b := u) (by omega)
  rw [hcard] at hrangeZ
  have hidx : (u - l : ℝ) < b - a + 1 := by
    have hl : a < (l : ℝ) + 1 := Int.lt_floor_add_one a
    have hu : (u : ℝ) ≤ b := Int.floor_le b
    linarith
  have hceil : b - a ≤ (⌈b - a⌉ : ℝ) := Int.le_ceil _
  have hint : u - l < ⌈b - a⌉ + 1 := by
    exact_mod_cast hidx.trans_le (add_le_add_right hceil 1)
  have heq : b - a = Real.log ((Fintype.card I : ℝ) * (n : ℝ)) / Real.log 2 := by
    dsimp [a, b, cutoff]
    rw [one_div, Real.log_inv, Real.log_mul hA0.ne' hn0.ne']
    ring
  rw [← heq]
  omega

theorem logTwoLower : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (x := (2 : ℝ)⁻¹) (by norm_num)
  rw [Real.log_inv] at h
  norm_num at h
  linarith

theorem logLowerFive (A n : ℝ) (hA : 2 ≤ A) (hn : 1 ≤ n) :
    5 ≤ Real.log (100 * A * (n + 1)) := by
  let Q := 100 * A * (n + 1)
  have hQ : 400 ≤ Q := by
    dsimp [Q]
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hn)]
  have hQpos : 0 < Q := by linarith
  have hsmall : Real.exp (1 / 2) ≤ 7 / 4 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := (1 / 2 : ℝ)) (by norm_num)
    have hu := (abs_le.mp h).2
    norm_num at hu ⊢
    linarith
  have he : Real.exp 5 ≤ 400 := by
    calc
      Real.exp 5 = (Real.exp (1 / 2)) ^ 10 := by
        have heq := Real.exp_nat_mul (1 / 2 : ℝ) 10
        norm_num at heq
        simpa using heq
      _ ≤ (7 / 4 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_nonneg _) hsmall 10
      _ ≤ 400 := by norm_num
  exact (Real.le_log_iff_exp_le hQpos).2 (he.trans hQ)

theorem groupCountLog (n : ℕ) (p : I → ℝ) (hA : 2 ≤ Fintype.card I)
    (hn : 1 ≤ n) (hp : ∀ i, 0 < p i) (hmass : ∑ i : I, p i = 1) :
    ((groups n p).card : ℝ) ≤ 4 * Real.log (100 * (Fintype.card I : ℝ) * ((n : ℝ) + 1)) := by
  let A : ℝ := Fintype.card I
  let N : ℝ := n
  let L := Real.log (100 * A * (N + 1))
  have hA2 : 2 ≤ A := by dsimp [A]; exact_mod_cast hA
  have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hA0 : 0 < A := by linarith
  have hN0 : 0 < N := by linarith
  have hL := logLowerFive A N hA2 hN1
  have hJ := groupCountExact n p (le_trans (by norm_num : 1 ≤ 2) hA) hn hp hmass
  let v := Real.log (A * N) / Real.log 2
  have hJreal : ((groups n p).card : ℝ) ≤ 2 + (⌈v⌉ : ℝ) := by
    dsimp [v, A, N]
    exact_mod_cast hJ
  have hv : 0 ≤ Real.log (A * N) := Real.log_nonneg (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hA2) (sub_nonneg.mpr hN1)])
  have hdiv : v ≤ 2 * Real.log (A * N) := by
    dsimp [v]
    apply (div_le_iff₀ (Real.log_pos (by norm_num))).2
    nlinarith [mul_le_mul_of_nonneg_right logTwoLower hv]
  have hlog : Real.log (A * N) ≤ L := by
    dsimp [L]
    apply Real.log_le_log (mul_pos hA0 hN0)
    nlinarith [mul_nonneg hA0.le hN0.le]
  have hceil := Int.ceil_lt_add_one v
  change ((groups n p).card : ℝ) ≤ 4 * L
  linarith

end
end FrontierRL.Offline.Dyadic

namespace FrontierRL.Offline.Dyadic
open Finset
noncomputable section

variable {I : Type} [Fintype I]

def observable (n : ℕ) (p : I → ℝ) (t : ℝ) (g : Option ℤ) : Prop :=
  1 ≤ ((arms n p g).card : ℝ) * scale g * t ^ 2

def saturated (n : ℕ) (p : I → ℝ) (t : ℝ) (g : Option ℤ) : Prop :=
  observable n p t g ∧ 1 ≤ t * weight g

def moderate (n : ℕ) (p : I → ℝ) (t : ℝ) (g : Option ℤ) : Prop :=
  observable n p t g ∧ t * weight g < 1

def weak (n : ℕ) (p : I → ℝ) (t : ℝ) (g : Option ℤ) : Prop :=
  ((arms n p g).card : ℝ) * scale g * t ^ 2 < 1

instance weakDecidable (n : ℕ) (p : I → ℝ) (t : ℝ) : DecidablePred (weak n p t) :=
  fun _ => inferInstanceAs (Decidable (_ < (1 : ℝ)))

def gatedArms (n : ℕ) (p : I → ℝ) (gate : Option ℤ → Prop) : Finset I := by
  classical
  exact univ.filter (fun i => gate (label n p i))

def saturatedArms (n : ℕ) (p : I → ℝ) (t : ℝ) : Finset I :=
  gatedArms n p (saturated n p t)

def moderateArms (n : ℕ) (p : I → ℝ) (t : ℝ) : Finset I :=
  gatedArms n p (moderate n p t)

def weakArms (n : ℕ) (p : I → ℝ) (t : ℝ) : Finset I :=
  gatedArms n p (weak n p t)

theorem gatedArms_mem (n : ℕ) (p : I → ℝ) (gate : Option ℤ → Prop) (i : I) :
    i ∈ gatedArms n p gate ↔ gate (label n p i) := by
  classical
  simp [gatedArms]

theorem gatedArmsSum (n : ℕ) (p : I → ℝ) (gate : Option ℤ → Prop)
    [DecidablePred gate] (f : I → ℝ) :
    ∑ i ∈ gatedArms n p gate, f i =
      ∑ g ∈ groups n p, if gate g then ∑ i ∈ arms n p g, f i else 0 := by
  classical
  have hleft : ∑ i ∈ gatedArms n p gate, f i =
      ∑ i : I, if gate (label n p i) then f i else 0 := by
    have hset : gatedArms n p gate = univ.filter (fun i => gate (label n p i)) := by
      ext i
      simp [gatedArms_mem]
    rw [hset, sum_filter]
  rw [hleft, ← partitionSum n p]
  apply sum_congr rfl
  intro g _
  by_cases h : gate g
  · rw [if_pos h]
    apply sum_congr rfl
    intro i hi
    rw [(memArms n p g i).1 hi, if_pos h]
  · rw [if_neg h]
    apply sum_eq_zero
    intro i hi
    rw [(memArms n p g i).1 hi, if_neg h]

theorem groupWeightSum (n : ℕ) (p : I → ℝ) (g : Option ℤ) :
    ∑ i ∈ arms n p g, armWeight n p i = ((arms n p g).card : ℝ) * weight g := by
  calc
    ∑ i ∈ arms n p g, armWeight n p i = ∑ _i ∈ arms n p g, weight g := by
      apply sum_congr rfl
      intro i hi
      rw [armWeight, (memArms n p g i).1 hi]
    _ = _ := by simp [nsmul_eq_mul]

theorem observableCost_eq (n : ℕ) (p : I → ℝ) (t : ℝ) :
    Hard.observableCost (groups n p) (fun g => (arms n p g).card) scale weight t =
      Upper.totalDemand (groups n p) (arms n p) scale t := by
  classical
  unfold Hard.observableCost Upper.totalDemand Upper.active
  rw [sum_filter]
  apply sum_congr rfl
  intro g _
  simp [Upper.demand, weight, mul_comm (scale g)]

theorem saturatedCard_eq (n : ℕ) (p : I → ℝ) (t : ℝ) :
    ((saturatedArms n p t).card : ℝ) =
      Hard.saturatedCount (groups n p) (fun g => (arms n p g).card) scale weight t := by
  classical
  have h := gatedArmsSum n p (saturated n p t) (fun _ => (1 : ℝ))
  simpa [saturatedArms, Hard.saturatedCount, saturated, observable] using h

theorem moderateWeight_eq (n : ℕ) (p : I → ℝ) (t : ℝ) :
    ∑ i ∈ moderateArms n p t, armWeight n p i =
      Hard.moderateWeight (groups n p) (fun g => (arms n p g).card) scale weight t := by
  classical
  have h := gatedArmsSum n p (moderate n p t) (armWeight n p)
  simpa [moderateArms, Hard.moderateWeight, moderate, observable, groupWeightSum] using h

theorem weakWeight_eq (n : ℕ) (p : I → ℝ) (t : ℝ) :
    ∑ i ∈ weakArms n p t, armWeight n p i =
      Hard.weakWeight (groups n p) (fun g => (arms n p g).card) scale weight t := by
  classical
  have h := gatedArmsSum n p (weak n p t) (armWeight n p)
  simpa [weakArms, Hard.weakWeight, weak, groupWeightSum] using h

theorem weakActual_eq (n : ℕ) (p : I → ℝ) (t : ℝ) :
    ∑ i ∈ weakArms n p t, effective n p i =
      ∑ g ∈ groups n p, if weak n p t g then actual n p g else 0 := by
  classical
  exact gatedArmsSum n p (weak n p t) (effective n p)

theorem classCover (n : ℕ) (p : I → ℝ) (t : ℝ) (i : I) :
    i ∈ saturatedArms n p t ∨ i ∈ moderateArms n p t ∨ i ∈ weakArms n p t := by
  classical
  by_cases ho : observable n p t (label n p i)
  · by_cases hw : 1 ≤ t * weight (label n p i)
    · exact Or.inl ((gatedArms_mem n p _ i).2 ⟨ho, hw⟩)
    · exact Or.inr (Or.inl ((gatedArms_mem n p _ i).2 ⟨ho, lt_of_not_ge hw⟩))
  · exact Or.inr (Or.inr ((gatedArms_mem n p _ i).2 (lt_of_not_ge ho)))

theorem classDisjoint (n : ℕ) (p : I → ℝ) (t : ℝ) :
    Disjoint (saturatedArms n p t) (moderateArms n p t) ∧
    Disjoint (saturatedArms n p t) (weakArms n p t) ∧
    Disjoint (moderateArms n p t) (weakArms n p t) := by
  classical
  refine ⟨Finset.disjoint_left.2 ?_, Finset.disjoint_left.2 ?_, Finset.disjoint_left.2 ?_⟩
  · intro i hi hj
    exact (not_lt_of_ge ((gatedArms_mem n p (saturated n p t) i).1 hi).2)
      ((gatedArms_mem n p (moderate n p t) i).1 hj).2
  · intro i hi hj
    exact (not_lt_of_ge ((gatedArms_mem n p (saturated n p t) i).1 hi).1)
      ((gatedArms_mem n p (weak n p t) i).1 hj)
  · intro i hi hj
    exact (not_lt_of_ge ((gatedArms_mem n p (moderate n p t) i).1 hi).1)
      ((gatedArms_mem n p (weak n p t) i).1 hj)

theorem lowerUnsaturated (n : ℕ) (p : I → ℝ) (t : ℝ) (ht : t ≤ 1) (i : I)
    (hi : i ∈ moderateArms n p t ∨ i ∈ weakArms n p t) :
    t * armWeight n p i ≤ 1 := by
  rcases hi with hm | hw
  · exact ((gatedArms_mem n p (moderate n p t) i).1 hm).2.le
  · have hsize : 0 < (arms n p (label n p i)).card := by
      exact card_pos.mpr ⟨i, armInOwnBin n p i⟩
    exact Hard.weakUnsaturated _ _ t hsize (scaleNonneg _) ht
      ((gatedArms_mem n p (weak n p t) i).1 hw)

def extra (g : Option ℤ) : ℝ := if g = none then 1 else 0

theorem extraSum (s : Finset (Option ℤ)) : ∑ g ∈ s, extra g ≤ 1 := by
  classical
  by_cases h : none ∈ s
  · rw [sum_eq_single_of_mem none h (fun g _ hg => by simp [extra, hg])]
    simp [extra]
  · have hzero : ∑ g ∈ s, extra g = 0 := sum_eq_zero fun g hg => by
      have hne : g ≠ none := fun he => h (he ▸ hg)
      simp [extra, hne]
    rw [hzero]
    norm_num

theorem extraWeakSum (n : ℕ) (p : I → ℝ) (t : ℝ) :
    (∑ g ∈ groups n p, if weak n p t g then extra g else 0) ≤ 1 := by
  classical
  calc
    _ ≤ ∑ g ∈ groups n p, extra g := by
      apply sum_le_sum
      intro g _
      split
      · exact le_rfl
      · simp [extra]
        split <;> norm_num
    _ ≤ 1 := extraSum _

theorem actualExposureGate (n : ℕ) (p : I → ℝ) (hA : 2 ≤ Fintype.card I)
    (hn : 1 ≤ n) (hp : ∀ i, 0 < p i) (g : Option ℤ) :
    actual n p g ≤ 2 * ((arms n p g).card : ℝ) * scale g + extra g := by
  cases g with
  | none =>
    simpa [scale, extra] using actualRare n p (by omega)
  | some j =>
    simpa [extra] using actualRegular n p hn hp (some j) (by simp)

-- All lower-prior grouping hypotheses are supplied by the very same bins
-- and two-test feasible scales used in the upper theorem.
theorem lowerGroupingBudgets (n : ℕ) (p : I → ℝ) (K t : ℝ)
    (hA : 2 ≤ Fintype.card I) (hn : 1 ≤ n) (hp : ∀ i, 0 < p i)
    (hmass : ∑ i : I, p i = 1) (hK : 0 ≤ K)
    (hfeasible : Upper.feasible (groups n p) (arms n p) scale K t) :
    let L := Real.log (100 * (Fintype.card I : ℝ) * ((n : ℝ) + 1))
    5 ≤ L ∧ ((groups n p).card : ℝ) ≤ 4 * L ∧
      ((saturatedArms n p t).card : ℝ) + t * (∑ i ∈ moderateArms n p t, armWeight n p i) ≤ K ∧
      t * (∑ i ∈ weakArms n p t, armWeight n p i) ≤
        ((groups n p).card : ℝ) * K ∧
      (∑ i ∈ weakArms n p t, effective n p i) ≤
        2 * ((groups n p).card : ℝ) / t ^ 2 + 1 := by
  classical
  let L := Real.log (100 * (Fintype.card I : ℝ) * ((n : ℝ) + 1))
  have hA0 : 2 ≤ (Fintype.card I : ℝ) := by exact_mod_cast hA
  have hn0 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hL : 5 ≤ L := logLowerFive _ _ hA0 hn0
  have hJ : ((groups n p).card : ℝ) ≤ 4 * L := groupCountLog n p hA hn hp hmass
  have hP : Hard.observableCost (groups n p) (fun g => (arms n p g).card) scale weight t ≤ K :=
    (observableCost_eq n p t).trans_le hfeasible.2.2.1
  have hb := Hard.groupBudgets (groups n p) (fun g => (arms n p g).card) scale weight t K
    (fun g hg => card_pos.mpr ((groupNonempty n p g).1 hg))
    (fun g _ => scaleNonneg g) (fun _ _ => rfl) hfeasible.1 hfeasible.2.1 hK
    hP hfeasible.2.2.2
  have he := Hard.weakActualExposure (groups n p) (fun g => (arms n p g).card)
    scale (actual n p) extra t hb.2.2 (fun g _ => actualExposureGate n p hA hn hp g)
    (extraWeakSum n p t)
  refine ⟨hL, hJ, ?_, ?_, ?_⟩
  · rw [saturatedCard_eq, moderateWeight_eq]
    exact hb.1
  · rw [weakWeight_eq]
    exact hb.2.1
  · rw [weakActual_eq]
    simpa [weak] using he

end
end FrontierRL.Offline.Dyadic

namespace FrontierRL.Offline.Dyadic
open Finset
noncomputable section

variable {G I : Type}

def scaledDemand (z : G → ℝ) (t : ℝ) (g : G) : ℝ := min 1 (t * Upper.weight (z g))

def residualExcluded (groups : Finset G) (arms : G → Finset I) (x : G → ℕ) : ℝ :=
  ∑ g ∈ groups, (((arms g).card : ℝ) - (x g : ℝ))

def residualCost (groups : Finset G) (x : G → ℕ) (z : G → ℝ) (t : ℝ) : ℝ :=
  ∑ g ∈ groups, if 1 ≤ z g * (x g : ℝ) * t ^ 2
    then (x g : ℝ) * scaledDemand z t g else 0

-- The max over poorly sampled occupied bins is equivalent to individual
-- inequalities because the threshold budget is nonnegative.
def residualFeasible (groups : Finset G) (arms : G → Finset I) (z : G → ℝ)
    (K : ℝ) (t : ℝ) : Prop :=
  0 < t ∧ t ≤ 1 ∧ ∃ x : G → ℕ,
    (∀ g ∈ groups, x g ≤ (arms g).card) ∧ residualExcluded groups arms x ≤ K ∧
    residualCost groups x z t ≤ K - residualExcluded groups arms x ∧
    (∀ g ∈ groups, z g * (x g : ℝ) * t ^ 2 < 1 →
      t * (x g : ℝ) * Upper.weight (z g) ≤ K - residualExcluded groups arms x)

def residualRate (groups : Finset G) (arms : G → Finset I) (z : G → ℝ) (K : ℝ) : ℝ :=
  sSup {t | residualFeasible groups arms z K t}

theorem demandNonneg (z : G → ℝ) (t : ℝ) (g : G) (ht : 0 ≤ t) :
    0 ≤ scaledDemand z t g :=
  le_min zero_le_one (mul_nonneg ht (Upper.weight_pos _).le)

theorem demandAtMostOne (z : G → ℝ) (t : ℝ) (g : G) : scaledDemand z t g ≤ 1 :=
  min_le_left _ _

theorem demandHalf (z : G → ℝ) (t : ℝ) (g : G) (ht : 0 ≤ t) :
    scaledDemand z (t / 2) g ≤ scaledDemand z t g :=
  min_le_min_left _ (mul_le_mul_of_nonneg_right (by linarith) (Upper.weight_pos _).le)

theorem costNonneg (x : G → ℕ) (z : G → ℝ) (t : ℝ)
    (ht : 0 ≤ t) (g : G) :
    0 ≤ if 1 ≤ z g * (x g : ℝ) * t ^ 2
      then (x g : ℝ) * scaledDemand z t g else 0 := by
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (demandNonneg z t g ht)
  · exact le_rfl

theorem retainedDemand (groups : Finset G) (x : G → ℕ) (z : G → ℝ)
    (t k : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (hk : 0 ≤ k)
    (hz : ∀ g ∈ groups, 0 ≤ z g)
    (hP : residualCost groups x z t ≤ k)
    (hB : ∀ g ∈ groups, z g * (x g : ℝ) * t ^ 2 < 1 →
      t * (x g : ℝ) * Upper.weight (z g) ≤ k) :
    ∀ g ∈ groups, (x g : ℝ) * scaledDemand z t g ≤ k := by
  intro g hg
  by_cases ho : 1 ≤ z g * (x g : ℝ) * t ^ 2
  · have h := single_le_sum (s := groups) (f := fun g =>
        if 1 ≤ z g * (x g : ℝ) * t ^ 2 then (x g : ℝ) * scaledDemand z t g else 0)
      (fun j _ => costNonneg x z t ht.le j) hg
    change (if 1 ≤ z g * (x g : ℝ) * t ^ 2 then (x g : ℝ) * scaledDemand z t g else 0) ≤
      residualCost groups x z t at h
    rw [if_pos ho] at h
    exact h.trans hP
  · by_cases hx : x g = 0
    · simpa [hx] using hk
    · have hw : t * Upper.weight (z g) ≤ 1 :=
        Hard.weakUnsaturated (x g) (z g) t (Nat.pos_of_ne_zero hx) (hz g hg) ht1
          (by simpa [mul_comm (z g)] using lt_of_not_ge ho)
      unfold scaledDemand
      rw [min_eq_right hw]
      linarith [hB g hg (lt_of_not_ge ho)]

theorem demandWithDeletion (arms : G → Finset I)
    (x : G → ℕ) (z : G → ℝ) (t : ℝ) (g : G)
    (ht : 0 ≤ t) (hx : x g ≤ (arms g).card) :
    ((arms g).card : ℝ) * scaledDemand z (t / 2) g ≤
      (x g : ℝ) * scaledDemand z t g + ((arms g).card : ℝ) - (x g : ℝ) := by
  have hx' : (x g : ℝ) ≤ ((arms g).card : ℝ) := by exact_mod_cast hx
  have h1 := mul_le_mul_of_nonneg_left (demandHalf z t g ht) (Nat.cast_nonneg (x g))
  have h2 := mul_le_mul_of_nonneg_left (demandAtMostOne z (t / 2) g) (sub_nonneg.mpr hx')
  linarith

theorem newObservableCost (arms : G → Finset I)
    (x : G → ℕ) (z : G → ℝ) (t : ℝ) (g : G)
    (ht : 0 < t) (ht1 : t ≤ 1) (hz : 0 ≤ z g)
    (hnew : 1 ≤ z g * ((arms g).card : ℝ) * (t / 2) ^ 2)
    (hold : z g * (x g : ℝ) * t ^ 2 < 1) :
    ((arms g).card : ℝ) * scaledDemand z (t / 2) g ≤ ((arms g).card : ℝ) - (x g : ℝ) := by
  have hM : 0 ≤ ((arms g).card : ℝ) := Nat.cast_nonneg _
  by_cases hx0 : x g = 0
  · have h := mul_le_mul_of_nonneg_left (demandAtMostOne z (t / 2) g) hM
    simpa [hx0] using h
  · have hzpos : 0 < z g := by
      by_contra hzbad
      have hz0 : z g = 0 := le_antisymm (le_of_not_gt hzbad) hz
      norm_num [hz0] at hnew
    have hprod : 0 < z g * t ^ 2 := mul_pos hzpos (sq_pos_of_pos ht)
    have hcomp : (4 * (x g : ℝ)) * (z g * t ^ 2) <
        ((arms g).card : ℝ) * (z g * t ^ 2) := by
      nlinarith
    have hlt : 4 * (x g : ℝ) < ((arms g).card : ℝ) :=
      (mul_lt_mul_iff_of_pos_right hprod).1 hcomp
    have hw : t * Upper.weight (z g) ≤ 1 :=
      Hard.weakUnsaturated _ _ _ (Nat.pos_of_ne_zero hx0) hz ht1
        (by simpa [mul_comm (z g)] using hold)
    have hhalf : scaledDemand z (t / 2) g ≤ 1 / 2 := by
      unfold scaledDemand
      exact (min_le_right _ _).trans (by linarith)
    have hm := mul_le_mul_of_nonneg_left hhalf hM
    linarith [Nat.cast_nonneg (α := ℝ) (x g)]

theorem fullCost_eq (groups : Finset G) (arms : G → Finset I) (z : G → ℝ) (t : ℝ) :
    residualCost groups (fun g => (arms g).card) z t = Upper.totalDemand groups arms z t := by
  classical
  unfold residualCost Upper.totalDemand Upper.active
  rw [sum_filter]
  rfl

theorem fullFeasible_residual (groups : Finset G) (arms : G → Finset I)
    (z : G → ℝ) (K t : ℝ) (hz : ∀ g ∈ groups, 0 ≤ z g)
    (h : Upper.feasible groups arms z K t) :
    residualFeasible groups arms z K t := by
  let x := fun g => (arms g).card
  have he : residualExcluded groups arms x = 0 := by simp [residualExcluded, x]
  have hk : 0 ≤ K := by
    have hnon : 0 ≤ Upper.totalDemand groups arms z t := by
      unfold Upper.totalDemand Upper.demand
      exact sum_nonneg fun g _ => mul_nonneg (Nat.cast_nonneg _) (demandNonneg z t g h.1.le)
    exact hnon.trans h.2.2.1
  refine ⟨h.1, h.2.1, x, (fun _ _ => le_rfl), ?_, ?_, ?_⟩
  · simpa [he] using hk
  · simp only [x, fullCost_eq, he, sub_zero]
    exact h.2.2.1
  · intro g hg hw
    rw [he, sub_zero]
    by_cases hx : x g = 0
    · simpa [hx] using hk
    · have ht1 : t * Upper.weight (z g) ≤ 1 :=
        Hard.weakUnsaturated (x g) (z g) t (Nat.pos_of_ne_zero hx) (hz g hg) h.2.1
          (by simpa [mul_comm (z g)] using hw)
      have hd := h.2.2.2 g hg
      unfold Upper.demand at hd
      rw [min_eq_right ht1] at hd
      calc
        t * (x g : ℝ) * Upper.weight (z g) = ((arms g).card : ℝ) *
            (t * Upper.weight (z g)) := by dsimp [x]; ring
        _ ≤ K := hd

theorem residualFeasible_half (groups : Finset G) (arms : G → Finset I)
    (z : G → ℝ) (K t : ℝ) (hz : ∀ g ∈ groups, 0 ≤ z g)
    (h : residualFeasible groups arms z K t) :
    Upper.feasible groups arms z K (t / 2) := by
  classical
  obtain ⟨ht, ht1, x, hx, he, hP, hB⟩ := h
  let e := residualExcluded groups arms x
  let k := K - e
  have hk : 0 ≤ k := sub_nonneg.mpr he
  have hd := retainedDemand groups x z t k ht ht1 hk hz hP hB
  have hdel : ∀ g ∈ groups, ((arms g).card : ℝ) - (x g : ℝ) ≤ e := by
    intro g hg
    exact single_le_sum (s := groups) (f := fun j =>
      ((arms j).card : ℝ) - (x j : ℝ))
      (fun j hj => sub_nonneg.mpr (by exact_mod_cast hx j hj)) hg
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have heq := fullCost_eq groups arms z (t / 2)
    rw [← heq]
    unfold residualCost
    calc
      _ ≤ ∑ g ∈ groups, ((if 1 ≤ z g * (x g : ℝ) * t ^ 2
           then (x g : ℝ) * scaledDemand z t g else 0) +
           (((arms g).card : ℝ) - (x g : ℝ))) := by
        apply sum_le_sum
        intro g hg
        by_cases hnew : 1 ≤ z g * ((arms g).card : ℝ) * (t / 2) ^ 2
        · rw [if_pos hnew]
          by_cases hold : 1 ≤ z g * (x g : ℝ) * t ^ 2
          · rw [if_pos hold]
            linarith [demandWithDeletion arms x z t g ht.le (hx g hg)]
          · rw [if_neg hold, zero_add]
            exact newObservableCost arms x z t g ht ht1 (hz g hg)
              hnew (lt_of_not_ge hold)
        · rw [if_neg hnew]
          exact add_nonneg (costNonneg x z t ht.le g)
            (sub_nonneg.mpr (by exact_mod_cast hx g hg))
      _ = residualCost groups x z t + e := by
        rw [sum_add_distrib]
        rfl
      _ ≤ K := by linarith
  · intro g hg
    have h := demandWithDeletion arms x z t g ht.le (hx g hg)
    have hupper := hd g hg
    have he' := hdel g hg
    change ((arms g).card : ℝ) * scaledDemand z (t / 2) g ≤ K
    linarith

theorem rateComparison (groups : Finset G) (arms : G → Finset I)
    (z : G → ℝ) (K t₀ : ℝ) (hz : ∀ g ∈ groups, 0 ≤ z g)
    (h : Upper.feasible groups arms z K t₀) :
    Upper.rate groups arms z K ≤ residualRate groups arms z K ∧
    residualRate groups arms z K ≤ 2 * Upper.rate groups arms z K := by
  have hb : BddAbove {t | residualFeasible groups arms z K t} :=
    ⟨1, fun _ ht => ht.2.1⟩
  have hn : {t | Upper.feasible groups arms z K t}.Nonempty := ⟨t₀, h⟩
  have hsub : {t | Upper.feasible groups arms z K t} ⊆
      {t | residualFeasible groups arms z K t} :=
    fun _ ht => fullFeasible_residual groups arms z K _ hz ht
  refine ⟨csSup_le_csSup hb hn hsub, ?_⟩
  apply csSup_le ⟨t₀, hsub h⟩
  intro t ht
  have hh := residualFeasible_half groups arms z K t hz ht
  have hle : t / 2 ≤ Upper.rate groups arms z K :=
    le_csSup (Upper.rate_bddAbove groups arms z K) hh
  linarith

end
end FrontierRL.Offline.Dyadic

namespace FrontierRL.Offline.Dyadic
open Finset
noncomputable section

variable {I : Type} [Fintype I]

theorem actualFeasibleWitness (n : ℕ) (p : I → ℝ) (K : ℝ) (hA : 2 ≤ Fintype.card I)
    (hn : 1 ≤ n) (hK : 1 ≤ K) (hp : ∀ i, 0 < p i) (hmass : ∑ i : I, p i = 1) :
    Upper.feasible (groups n p) (arms n p) scale K
      (1 / (4 * (Fintype.card I : ℝ) * (1 + Real.sqrt (n : ℝ)))) := by
  have hA1 : 1 ≤ (Fintype.card I : ℝ) := by
    exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hA)
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  exact Upper.feasible_small (groups n p) (arms n p) scale (Fintype.card I : ℝ)
    (n : ℝ) K hA1 hn1 hK (fun g _ => by exact_mod_cast groupSize n p g)
    (fun g hg => ⟨scaleNonneg g, groupScaleLe n p hn hp hmass g hg⟩)
    (fun g _ => (actualLower n p hn hp g).trans (actualUpper n p hn hp hmass g))

theorem actualRateIsLUB (n : ℕ) (p : I → ℝ) (K : ℝ) (hA : 2 ≤ Fintype.card I)
    (hn : 1 ≤ n) (hK : 1 ≤ K) (hp : ∀ i, 0 < p i) (hmass : ∑ i : I, p i = 1) :
    IsLUB {t | Upper.feasible (groups n p) (arms n p) scale K t}
      (Upper.rate (groups n p) (arms n p) scale K) :=
  isLUB_csSup ⟨_, actualFeasibleWitness n p K hA hn hK hp hmass⟩
    (Upper.rate_bddAbove (groups n p) (arms n p) scale K)

theorem actualRateBounds (n : ℕ) (p : I → ℝ) (K : ℝ) (hA : 2 ≤ Fintype.card I)
    (hn : 1 ≤ n) (hK : 1 ≤ K) (hp : ∀ i, 0 < p i) (hmass : ∑ i : I, p i = 1) :
    0 < Upper.rate (groups n p) (arms n p) scale K ∧
      Upper.rate (groups n p) (arms n p) scale K ≤ 1 ∧
      1 / (100 * (Fintype.card I : ℝ) * ((n : ℝ) + 1)) ^ 3 ≤
        Upper.rate (groups n p) (arms n p) scale K := by
  have h := actualFeasibleWitness n p K hA hn hK hp hmass
  have hr := Upper.rate_range (groups n p) (arms n p) scale K _ h
  have hA1 : 1 ≤ (Fintype.card I : ℝ) := by
    exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hA)
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hw : 1 / (4 * (Fintype.card I : ℝ) * (1 + Real.sqrt (n : ℝ))) ≤
      Upper.rate (groups n p) (arms n p) scale K :=
    le_csSup (Upper.rate_bddAbove (groups n p) (arms n p) scale K) h
  exact ⟨hr.1, hr.2, (Upper.confidenceBudget_le_witness _ _ hA1 hn1).trans hw⟩

theorem actualRateComparison (n : ℕ) (p : I → ℝ) (K : ℝ) (hA : 2 ≤ Fintype.card I)
    (hn : 1 ≤ n) (hK : 1 ≤ K) (hp : ∀ i, 0 < p i) (hmass : ∑ i : I, p i = 1) :
    Upper.rate (groups n p) (arms n p) scale K ≤
      residualRate (groups n p) (arms n p) scale K ∧
    residualRate (groups n p) (arms n p) scale K ≤
      2 * Upper.rate (groups n p) (arms n p) scale K :=
  rateComparison (groups n p) (arms n p) scale K _ (fun g _ => scaleNonneg g)
    (actualFeasibleWitness n p K hA hn hK hp hmass)

end
end FrontierRL.Offline.Dyadic

namespace FrontierRL.Offline.Dyadic
open MeasureTheory
open Confidence Accept Joint
open Finset
noncomputable section

variable {I : Type} [Fintype I]

theorem existsOptimum (mean : I → ℝ) (hA : 2 ≤ Fintype.card I) :
    ∃ theta : ℝ, (∀ i, mean i ≤ theta) ∧ ∃ i, mean i = theta := by
  have hpos : 0 < Fintype.card I := by omega
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image univ mean (card_pos.mp (by simpa using hpos))
  exact ⟨mean i, fun j => hi j (mem_univ j), i, rfl⟩

theorem groupBadCount (n : ℕ) (p mean : I → ℝ) (theta : ℝ) (K : ℕ)
    (hK : (Upper.bad univ mean theta).card = K) :
    ∑ g ∈ groups n p, ((Upper.bad (arms n p g) mean theta).card : ℝ) = (K : ℝ) := by
  classical
  have hc : ∀ S : Finset I, ((Upper.bad S mean theta).card : ℝ) =
      ∑ i ∈ S, if mean i < theta then (1 : ℝ) else 0 := by
    intro S
    unfold Upper.bad
    rw [← sum_filter]
    simp
  calc
    ∑ g ∈ groups n p, ((Upper.bad (arms n p g) mean theta).card : ℝ) =
        ∑ g ∈ groups n p, ∑ i ∈ arms n p g, if mean i < theta then (1 : ℝ) else 0 := by
      exact sum_congr rfl (fun g _ => hc (arms n p g))
    _ = ∑ i : I, if mean i < theta then (1 : ℝ) else 0 :=
      partitionSum n p _
    _ = ((Upper.bad univ mean theta).card : ℝ) := (hc univ).symm
    _ = (K : ℝ) := by rw [hK]

theorem partitionCard_real (n : ℕ) (p : I → ℝ) :
    ∑ g ∈ groups n p, ((arms n p g).card : ℝ) = (Fintype.card I : ℝ) := by
  exact_mod_cast partitionCard n p

variable [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
variable [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)]
variable [DecidablePred (· ∈ (acceptedEvent (I := I)))]

-- The preceding checked upper algorithm now uses precisely the prescribed
-- bins, the exact bad-arm budget, and the square-root logarithmic scale.
theorem actualDyadicUpper (N K : ℕ) (p mean : I → ℝ) (theta : ℝ) (fallback : I)
    (noise : Measure ℝ) [IsProbabilityMeasure noise] (hNoise : ScaledMGF noise id 1 1)
    (hA : 2 ≤ Fintype.card I) (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hp : ∀ i, 0 < p i) (hpMass : ∑ i : I, p i = 1)
    (hμ : ∀ i, 0 ≤ mean i ∧ mean i ≤ 1)
    (hmax : ∀ i, mean i ≤ theta) (hopt : ∃ i, mean i = theta)
    (hKexact : (Upper.bad univ mean theta).card = K) :
    let A : ℝ := Fintype.card I
    let ell := Real.sqrt (Real.log (100 * A * ((N : ℝ) + 1)))
    (∫ pair, theta - (∑ i : I, Selection.recommendationMass (groups N p) (arms N p) scale
      (fun j => screenEstimate j mean (N / 2) pair.1)
      (jointScore (arms N p) scale p mean (N : ℝ) ell (N / 2) (N - N / 2) pair)
      ell (K : ℝ) fallback i * mean i)
      ∂(iidLaw (rawLaw p noise) (N / 2)).prod (iidLaw (rawLaw p noise) (N - N / 2))) ≤
      161 * ell * Upper.rate (groups N p) (arms N p) scale (K : ℝ) := by
  let A : ℝ := Fintype.card I
  let ell := Real.sqrt (Real.log (100 * A * ((N : ℝ) + 1)))
  have hA2 : 2 ≤ A := by dsimp [A]; exact_mod_cast hA
  have hn1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hk1 : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have hEll := Joint.logScale A (N : ℝ) (by linarith) hn1
  have htheta : 0 ≤ theta ∧ theta ≤ 1 := by
    obtain ⟨i, hi⟩ := hopt
    rw [← hi]
    exact hμ i
  have hgroupSize : ∀ g ∈ groups N p, ((arms N p g).card : ℝ) ≤ A := by
    intro g _
    dsimp [A]
    exact_mod_cast groupSize N p g
  have hscale : ∀ g ∈ groups N p, 0 ≤ scale g ∧ scale g ≤ (N : ℝ) :=
    fun g hg => ⟨scaleNonneg g, groupScaleLe N p hN hp hpMass g hg⟩
  have hcap : ∀ g ∈ groups N p, ∀ i ∈ arms N p g, scale g ≤ (N : ℝ) * p i :=
    fun g _ i hi => (armScaleBounds N p hN hp g i hi).1
  have hmass : ∀ g ∈ groups N p, scale g * ((arms N p g).card : ℝ) ≤ (N : ℝ) :=
    fun g _ => (actualLower N p hN hp g).trans (actualUpper N p hN hp hpMass g)
  have hgroups : ((groups N p).card : ℝ) ≤ A := by
    dsimp [A]
    exact_mod_cast groupCountByArms N p
  exact Joint.rawRecommendationRisk (groups N p) (arms N p) scale p mean A theta ell (K : ℝ)
    N fallback noise hNoise (by linarith) hN hk1 hEll.1 hEll.2 hp hpMass hμ htheta.1 htheta.2
    (fun g hg => (groupNonempty N p g).1 hg) hgroupSize hscale hcap hmass
    (fun _ _ i _ => hmax i) (groupBadCount N p mean theta K hKexact)
    (partitionCard_real N p).le hgroups

end
end FrontierRL.Offline.Dyadic

namespace FrontierRL.Offline.Dyadic
open MeasureTheory Finset
open Confidence Accept Joint Selection
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
variable [MeasurableSpace I] [MeasurableSingletonClass I]
variable [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)]
variable [DecidablePred (· ∈ (acceptedEvent (I := I)))]

-- These functions read observed action, coin and reward triples. Neither
-- the mean vector nor the noise law is an input to the recommendation.
def observedScreen (i : I) (m : ℕ) (x : SampleSpace (RawTrial I) m) : ℝ :=
  estimateProjected m (iidProject (screenTrial i) m x)

def observedValidation (S : Finset I) (p : I → ℝ) (z n : ℝ) (m : ℕ)
    (x : SampleSpace (RawTrial I) m) : ℝ :=
  estimateProjected m (iidProject (projectTrial S p z n) m x)

def observableScore (N : ℕ) (p : I → ℝ) (ell : ℝ)
    (pair : SampleSpace (RawTrial I) (N / 2) × SampleSpace (RawTrial I) (N - N / 2))
    (g : Option ℤ) : ℝ :=
  let S := Upper.survivors (arms N p) scale (fun j => observedScreen j (N / 2) pair.1) ell g
  observedValidation S p (scale g) (N : ℝ) (N - N / 2) pair.2

def observablePolicy (N K : ℕ) (p : I → ℝ) (fallback : I)
    (pair : SampleSpace (RawTrial I) (N / 2) × SampleSpace (RawTrial I) (N - N / 2))
    (i : I) : ℝ :=
  let ell := Real.sqrt (Real.log (100 * (Fintype.card I : ℝ) * ((N : ℝ) + 1)))
  recommendationMass (groups N p) (arms N p) scale
    (fun j => observedScreen j (N / 2) pair.1)
    (observableScore N p ell pair) ell (K : ℝ) fallback i

omit [Fintype I] in
theorem observedScreen_measurable (i : I) (m : ℕ) :
    Measurable (observedScreen i m) :=
  (estimateProjected_measurable m).comp
    (iidProjectMeasurable (screenTrial i) (screenTrialMeasurable i) m)

theorem observedValidation_measurable (S : Finset I) (p : I → ℝ) (z n : ℝ) (m : ℕ) :
    Measurable (observedValidation S p z n m) :=
  (estimateProjected_measurable m).comp
    (iidProjectMeasurable (projectTrial S p z n) (projectTrialMeasurable S p z n) m)

theorem observableScore_measurable (N : ℕ) (p : I → ℝ) (ell : ℝ) (g : Option ℤ) :
    Measurable (fun pair => observableScore N p ell pair g) := by
  let estimate : SampleSpace (RawTrial I) (N / 2) ×
      SampleSpace (RawTrial I) (N - N / 2) → I → ℝ :=
    fun pair j => observedScreen j (N / 2) pair.1
  let selected := fun pair => Upper.survivors (arms N p) scale (estimate pair) ell g
  have hest : ∀ j, Measurable (fun pair => estimate pair j) := fun j =>
    (observedScreen_measurable j (N / 2)).comp measurable_fst
  have hf := Selection.survivors_fibers (arms N p) scale estimate ell g hest
  exact Selection.measurable_switch selected hf
    (fun S pair => observedValidation S p (scale g) (N : ℝ) (N - N / 2) pair.2)
    (fun S => (observedValidation_measurable S p (scale g) (N : ℝ)
      (N - N / 2)).comp measurable_snd)

theorem observablePolicy_measurable (N K : ℕ) (p : I → ℝ) (fallback i : I) :
    Measurable (fun pair => observablePolicy N K p fallback pair i) := by
  let ell := Real.sqrt (Real.log (100 * (Fintype.card I : ℝ) * ((N : ℝ) + 1)))
  let estimate : SampleSpace (RawTrial I) (N / 2) ×
      SampleSpace (RawTrial I) (N - N / 2) → I → ℝ :=
    fun pair j => observedScreen j (N / 2) pair.1
  have hest : ∀ j, Measurable (fun pair => estimate pair j) :=
    fun j => (observedScreen_measurable j (N / 2)).comp measurable_fst
  have hscore : ∀ g, Measurable (fun pair => observableScore N p ell pair g) :=
    observableScore_measurable N p ell
  change Measurable (fun pair => recommendationMass (groups N p) (arms N p) scale
    (estimate pair) (observableScore N p ell pair) ell (K : ℝ) fallback i)
  exact Selection.recommendationMass_measurable (G := Option ℤ) (I := I)
    (Ω := SampleSpace (RawTrial I) (N / 2) × SampleSpace (RawTrial I) (N - N / 2))
    (groups N p) (arms N p) scale estimate (observableScore N p ell)
    ell (K : ℝ) fallback i hest hscore

omit [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)] in
theorem observablePolicy_normalized (N K : ℕ) (p : I → ℝ) (fallback : I)
    (pair : SampleSpace (RawTrial I) (N / 2) × SampleSpace (RawTrial I) (N - N / 2)) :
    (∀ i, 0 ≤ observablePolicy N K p fallback pair i) ∧
      ∑ i : I, observablePolicy N K p fallback pair i = 1 := by
  let ell := Real.sqrt (Real.log (100 * (Fintype.card I : ℝ) * ((N : ℝ) + 1)))
  refine ⟨fun i => recommendationMass_nonneg _ _ _ _ _ _ _ _ _, ?_⟩
  exact recommendationMass_sum (groups N p) (arms N p) scale
    (fun j => observedScreen j (N / 2) pair.1) (observableScore N p ell pair)
    ell (K : ℝ) fallback (Real.sqrt_nonneg _) (fun g hg => (groupNonempty N p g).1 hg)

theorem iidProject_comp {X Y Z : Type} (f : X → Y) (g : Y → Z) (m : ℕ)
    (x : SampleSpace X m) :
    iidProject (g ∘ f) m x = iidProject g m (iidProject f m x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (g (f x.1), iidProject (g ∘ f) m x.2) =
      (g (f x.1), iidProject g m (iidProject f m x.2))
    rw [ih]

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)] in
theorem observedScreen_identity (i : I) (mean : I → ℝ) (m : ℕ)
    (x : SampleSpace (RawTrial I) m) :
    observedScreen i m (iidProject (observe mean) m x) = screenEstimate i mean m x := by
  unfold observedScreen screenEstimate
  rw [← iidProject_comp]

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)] in
theorem observedValidation_identity (S : Finset I) (p mean : I → ℝ) (z n : ℝ) (m : ℕ)
    (x : SampleSpace (RawTrial I) m) :
    observedValidation S p z n m (iidProject (observe mean) m x) =
      validationEstimate S p mean z n m x := by
  unfold observedValidation validationEstimate
  rw [← iidProject_comp]

omit [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)] in
theorem observablePolicy_identity (N K : ℕ) (p mean : I → ℝ) (fallback i : I)
    (pair : SampleSpace (RawTrial I) (N / 2) × SampleSpace (RawTrial I) (N - N / 2)) :
    observablePolicy N K p fallback
        (iidProject (observe mean) (N / 2) pair.1,
          iidProject (observe mean) (N - N / 2) pair.2) i =
      let ell := Real.sqrt (Real.log (100 * (Fintype.card I : ℝ) * ((N : ℝ) + 1)))
      recommendationMass (groups N p) (arms N p) scale
        (fun j => screenEstimate j mean (N / 2) pair.1)
        (jointScore (arms N p) scale p mean (N : ℝ) ell (N / 2) (N - N / 2) pair)
        ell (K : ℝ) fallback i := by
  let ell := Real.sqrt (Real.log (100 * (Fintype.card I : ℝ) * ((N : ℝ) + 1)))
  have he : (fun j => observedScreen j (N / 2) (iidProject (observe mean) (N / 2) pair.1)) =
      (fun j => screenEstimate j mean (N / 2) pair.1) := funext fun j =>
    observedScreen_identity j mean (N / 2) pair.1
  have hs : observableScore N p ell
      (iidProject (observe mean) (N / 2) pair.1,
        iidProject (observe mean) (N - N / 2) pair.2) =
      jointScore (arms N p) scale p mean (N : ℝ) ell (N / 2) (N - N / 2) pair := by
    funext g
    unfold observableScore jointScore retained
    dsimp only
    rw [he]
    exact observedValidation_identity _ p mean (scale g) (N : ℝ) (N - N / 2) pair.2
  unfold observablePolicy
  dsimp only
  rw [he, hs]

theorem observableDyadicUpper (N K : ℕ) (p mean : I → ℝ) (theta : ℝ) (fallback : I)
    (noise : Measure ℝ) [IsProbabilityMeasure noise] (hNoise : ScaledMGF noise id 1 1)
    (hA : 2 ≤ Fintype.card I) (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hp : ∀ i, 0 < p i) (hpMass : ∑ i : I, p i = 1)
    (hμ : ∀ i, 0 ≤ mean i ∧ mean i ≤ 1)
    (hmax : ∀ i, mean i ≤ theta) (hopt : ∃ i, mean i = theta)
    (hKexact : (Upper.bad univ mean theta).card = K) :
    (∫ pair, theta - (∑ i : I, observablePolicy N K p fallback
        (iidProject (observe mean) (N / 2) pair.1,
          iidProject (observe mean) (N - N / 2) pair.2) i * mean i)
      ∂(iidLaw (rawLaw p noise) (N / 2)).prod (iidLaw (rawLaw p noise) (N - N / 2))) ≤
      161 * Real.sqrt (Real.log (100 * (Fintype.card I : ℝ) * ((N : ℝ) + 1))) *
        Upper.rate (groups N p) (arms N p) scale (K : ℝ) := by
  simp only [observablePolicy_identity]
  exact actualDyadicUpper N K p mean theta fallback noise hNoise hA hN hK hp hpMass
    hμ hmax hopt hKexact

end
end FrontierRL.Offline.Dyadic

namespace FrontierRL.Offline.HardInstance

open scoped BigOperators
open Finset Hard ModerateBridge PosteriorBridge Telescope FullLaw

noncomputable section

variable {A n K : ℕ} {p : Fin A → ℝ} {t : ℝ}

def logScale (A n : ℕ) : ℝ := Real.log (100 * (A : ℝ) * ((n : ℝ) + 1))
def degree (A n : ℕ) : ℕ := ⌈4 * logScale A n⌉₊

def radius (n : ℕ) (p : Fin A → ℝ) (i : Fin A) : ℝ :=
  moderateRadius (Dyadic.armWeight n p i) (logScale A n)

def amplitude (n : ℕ) (p : Fin A → ℝ) (t : ℝ) (i : Fin A) : ℝ := by
  classical
  exact if i ∈ Dyadic.weakArms n p t then radius n p i else 0

def chance (n : ℕ) (p : Fin A → ℝ) (t : ℝ) (i : Fin A) : ℝ := by
  classical
  exact if i ∈ Dyadic.weakArms n p t then nominalShift t (logScale A n) / radius n p i else 0

def commonPair : Pair where
  first j := if j = 0 then 1 else 0
  second j := if j = 0 then 1 else 0
  location _ := 0

theorem commonNormalized (d : ℕ) : Normalized d commonPair := by
  constructor
  · intro j _; simp [commonPair]; split <;> norm_num
  · simp [commonPair, priorPoints]

structure Geometry (n K : ℕ) (p : Fin A → ℝ) (t : ℝ) : Prop where
  size : 2 ≤ A
  samples : 1 ≤ n
  budget : 0 < K ∧ K < A
  positiveP : ∀ i, 0 < p i
  normalizedP : ∑ i, p i = 1
  feasible : Upper.feasible (Dyadic.groups n p) (Dyadic.arms n p) Dyadic.scale (K : ℝ) t

namespace Geometry

variable (g : Geometry n K p t)

include g in theorem logLower : 5 ≤ logScale A n := by
  have h := Dyadic.lowerGroupingBudgets n p (K : ℝ) t (by simpa using g.size) g.samples g.positiveP g.normalizedP (by positivity) g.feasible
  simpa [logScale] using h.1

include g in theorem countBounds : 4 * logScale A n ≤ (degree A n : ℝ) ∧
    (degree A n : ℝ) ≤ 5 * logScale A n ∧ 0 < degree A n := by
  have hL := g.logLower
  have hnonneg : 0 ≤ 4 * logScale A n := by linarith
  have hl := Nat.le_ceil (4 * logScale A n)
  have hu := Nat.ceil_lt_add_one hnonneg
  change 4 * logScale A n ≤ (degree A n : ℝ) at hl
  change (degree A n : ℝ) < 4 * logScale A n + 1 at hu
  refine ⟨hl, by linarith, ?_⟩
  exact_mod_cast (show (0 : ℝ) < (degree A n : ℝ) by linarith)

include g in theorem armCountBound : (A : ℝ) ≤ Real.exp (logScale A n) / 200 := by
  have hA : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by have := g.size; omega)
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast g.samples
  unfold logScale
  rw [Real.exp_log (by positivity)]
  nlinarith only [mul_nonneg hA.le (show 0 ≤ (n : ℝ) - 1 by linarith)]

include g in theorem weighted : ∀ i, 1 ≤ Dyadic.armWeight n p i ∧
    Dyadic.effective n p i ≤ 2 * (Dyadic.armWeight n p i)^2 :=
  Dyadic.armWeightBounds n p g.samples (by simpa using (show 1 ≤ A by have := g.size; omega)) g.positiveP

include g in theorem budgets :
    ((Dyadic.saturatedArms n p t).card : ℝ) + t * (∑ i ∈ Dyadic.moderateArms n p t, Dyadic.armWeight n p i) ≤ K ∧
    (50/100000000 : ℝ) * t * (∑ i ∈ Dyadic.moderateArms n p t, Dyadic.armWeight n p i) ≤ ((K : ℝ) - (Dyadic.saturatedArms n p t).card)/1000 ∧
    t * (∑ i ∈ Dyadic.weakArms n p t, Dyadic.armWeight n p i)/(100000000*(logScale A n)^2) ≤ (K : ℝ)/1000 ∧
    (∑ i ∈ Dyadic.weakArms n p t, Dyadic.effective n p i) ≤ (8*logScale A n+1)/t^2 := by
  have H := Dyadic.lowerGroupingBudgets n p (K : ℝ) t (by simpa using g.size) g.samples g.positiveP g.normalizedP (by positivity) g.feasible
  let L := logScale A n
  have hJ : ((Dyadic.groups n p).card : ℝ) ≤ 4*L := by simpa [L,logScale] using H.2.1
  have hP := H.2.2.1
  have hD := H.2.2.2.1
  have hE := H.2.2.2.2
  have hnonneg : 0 ≤ ∑ i ∈ Dyadic.moderateArms n p t, Dyadic.armWeight n p i :=
    Finset.sum_nonneg fun i _ => by linarith [(g.weighted i).1]
  obtain ⟨hm,hq⟩ := Hard.strongerBudgetArithmetic L ((Dyadic.groups n p).card : ℝ) K
    ((Dyadic.saturatedArms n p t).card : ℝ) t _ _ g.logLower hJ (by positivity) g.feasible.1.le hnonneg hP hD
  refine ⟨hP,hm,hq,hE.trans ?_⟩
  have ht2 : 0 < t^2 := sq_pos_of_pos g.feasible.1
  have htOne : t^2 ≤ 1 := by nlinarith [g.feasible.1, g.feasible.2.1, mul_nonneg g.feasible.1.le (sub_nonneg.mpr g.feasible.2.1)]
  calc
    _ ≤ (8*L)/t^2 + 1 := add_le_add_right (div_le_div_of_nonneg_right (by linarith only [hJ]) ht2.le) _
    _ ≤ (8*L+1)/t^2 := by rw [add_div]; gcongr; exact (le_div_iff₀ ht2).2 (by simpa using htOne)

include g in theorem hLeK : (Dyadic.saturatedArms n p t).card ≤ K := by
  have hnonneg : 0 ≤ t * (∑ i ∈ Dyadic.moderateArms n p t, Dyadic.armWeight n p i) :=
    mul_nonneg g.feasible.1.le (Finset.sum_nonneg fun i _ => by linarith [(g.weighted i).1])
  exact_mod_cast (show ((Dyadic.saturatedArms n p t).card : ℝ) ≤ (K : ℝ) by linarith [g.budgets.1])

include g in theorem moderateEmpty (h : K - (Dyadic.saturatedArms n p t).card = 0) :
    Dyadic.moderateArms n p t = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hsum := Finset.single_le_sum (f := Dyadic.armWeight n p) (fun j _ => by linarith [(g.weighted j).1]) hi
  have hpos : 0 < t * (∑ i ∈ Dyadic.moderateArms n p t, Dyadic.armWeight n p i) :=
    mul_pos g.feasible.1 (lt_of_lt_of_le (by linarith [(g.weighted i).1]) hsum)
  have he : K = (Dyadic.saturatedArms n p t).card := by have := g.hLeK; omega
  have hb := g.budgets.1
  rw [he] at hb
  linarith

include g in theorem radiusBounds (i : Fin A) : 0 < radius n p i ∧ radius n p i ≤ 1/4 ∧
    Dyadic.effective n p i * radius n p i ^ 2 ≤ 1/4 := by
  have hw := g.weighted i
  have hL := g.logLower
  let w := Dyadic.armWeight n p i
  let L := logScale A n
  have hwpos : 0 < w := by linarith [hw.1]
  have hLpos : 0 < L := by linarith
  have heq : radius n p i = 1 / (100*w*L) := ModerateBridge.radius_eq w L hwpos hLpos
  have hden : 0 < 100*w*L := by positivity
  have hwl : 5 ≤ w*L := by
    calc
      _ ≤ 1*L := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hw.1 hLpos.le
  refine ⟨by rw [heq]; positivity, ?_, ?_⟩
  · rw [heq,div_le_iff₀ hden]
    nlinarith
  · rw [heq]
    calc
      _ ≤ (2*w^2)*(1/(100*w*L))^2 := mul_le_mul_of_nonneg_right hw.2 (sq_nonneg _)
      _ = 1/(5000*L^2) := by field_simp; norm_num
      _ ≤ _ := by
        apply (div_le_iff₀ (by positivity : 0 < 5000 * L^2)).2
        nlinarith [sq_nonneg (L-5)]

include g in theorem nominalBounds : 0 < nominalShift t (logScale A n) ∧
    nominalShift t (logScale A n) ≤ 1/4 := by
  have ht := g.feasible.1
  have hL := g.logLower
  have hLpos : 0 < logScale A n := by linarith
  unfold nominalShift
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity : 0 < 10000000000 * (logScale A n)^3)]
    have hc : (5 : ℝ)^3 ≤ (logScale A n)^3 := pow_le_pow_left₀ (by norm_num) hL 3
    linarith [g.feasible.2.1]

include g in theorem unsaturatedRadius (i : Fin A) (hi : i ∈ Dyadic.moderateArms n p t ∨ i ∈ Dyadic.weakArms n p t) :
    nominalShift t (logScale A n) ≤ radius n p i := by
  have h := shift_parameters (degree A n) t (Dyadic.armWeight n p i) (logScale A n) g.feasible.1
    (g.weighted i).1 g.logLower (Dyadic.lowerUnsaturated n p t g.feasible.2.1 i hi) g.countBounds.2.2 g.countBounds.2.1
  exact h.2.2.2.1

include g in theorem weakParameters (i : Fin A) :
    (0 ≤ chance n p t i ∧ chance n p t i ≤ 1) ∧
    (0 ≤ amplitude n p t i ∧ amplitude n p t i ≤ 1/4) ∧
    (Dyadic.effective n p i)*(amplitude n p t i)^2 ≤ 1/4 ∧
    chance n p t i * amplitude n p t i = if i ∈ Dyadic.weakArms n p t then nominalShift t (logScale A n) else 0 := by
  classical
  by_cases hi : i ∈ Dyadic.weakArms n p t
  · have hr := g.radiusBounds i
    have hnom := g.nominalBounds
    simp only [chance, amplitude, if_pos hi]
    exact ⟨⟨div_nonneg hnom.1.le hr.1.le, (div_le_one hr.1).2 (g.unsaturatedRadius i (Or.inr hi))⟩,
      ⟨hr.1.le,hr.2.1⟩,hr.2.2,div_mul_cancel₀ _ hr.1.ne'⟩
  · simp [chance, amplitude, hi]

include g in theorem weakCost : (∑ i ∈ Dyadic.weakArms n p t, chance n p t i) ≤ (K : ℝ)/1000 := by
  classical
  have hl := g.logLower
  calc
    _ = ∑ i ∈ Dyadic.weakArms n p t, t * Dyadic.armWeight n p i / (100000000 * (logScale A n)^2) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [chance, if_pos hi]
      have hw : 0 < Dyadic.armWeight n p i := by linarith [(g.weighted i).1]
      rw [radius, ModerateBridge.radius_eq _ _ hw (by linarith)]
      exact (Hard.strongerScaleRatios (logScale A n) t (Dyadic.armWeight n p i) (degree A n : ℝ)
        (by linarith) g.feasible.1.le hw (by positivity) g.countBounds.2.1).1
    _ = _ := by rw [← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ (K : ℝ)/1000 := g.budgets.2.2.1

end Geometry

structure Instance (n K : ℕ) (p : Fin A → ℝ) (t : ℝ) where
  geometry : Geometry n K p t
  family : Fin A → Pair
  normalized : ∀ i, Normalized (degree A n) (family i)
  active : ∀ i ∈ Dyadic.moderateArms n p t, ArmWitness (degree A n) t (Dyadic.armWeight n p i) (logScale A n) (family i)
  common : ∀ i ∉ Dyadic.moderateArms n p t, family i = commonPair

theorem instance_exists (g : Geometry n K p t) : Nonempty (Instance n K p t) := by
  obtain ⟨family,hnorm,hactive,hsame,_⟩ := ModerateBridge.family_exists (degree A n) t (logScale A n)
    (Dyadic.armWeight n p) (Dyadic.moderateArms n p t) (fun _ => commonPair)
    g.feasible.1 g.logLower g.countBounds.2.2 g.countBounds.2.1
    (fun i hi => ⟨(g.weighted i).1, Dyadic.lowerUnsaturated n p t g.feasible.2.1 i (Or.inl hi)⟩)
    (fun _ _ => ⟨commonNormalized _,rfl⟩)
  exact ⟨⟨g,family,hnorm,hactive,hsame⟩⟩

namespace Instance

variable (x : Instance n K p t)

abbrev Atom := Fin (degree A n+2)
def first (i : Fin A) (j : Atom (A := A) (n := n)) : ℝ := (x.family i).first j.val
def second (i : Fin A) (j : Atom (A := A) (n := n)) : ℝ := (x.family i).second j.val
def location (i : Fin A) (j : Atom (A := A) (n := n)) : ℝ := (x.family i).location j.val

theorem normalizedPriors : (∀ i v, 0 ≤ x.first i v ∧ 0 ≤ x.second i v) ∧
    (∀ i, (∑ v,x.first i v)=1 ∧ (∑ v,x.second i v)=1) := by
  have h := moderatePriorNormalized (degree A n) x.family x.normalized
  exact ⟨fun i v => ⟨h.1 i v,h.2.2.1 i v⟩,fun i => ⟨h.2.1 i,h.2.2.2 i⟩⟩

theorem locationCommon (i : Fin A) (hi : i ∉ Dyadic.moderateArms n p t) (j : Atom (A := A) (n := n)) : x.location i j = 0 := by
  simp [location,x.common i hi, commonPair]

theorem momentsMatch (i : Fin A) (hi : i ∈ Dyadic.moderateArms n p t) (q : ℕ) (hq : q≤degree A n) :
    Likelihood.moment Finset.univ (x.first i) (x.location i) q = Likelihood.moment Finset.univ (x.second i) (x.location i) q := by
  unfold Likelihood.moment
  change (∑ j : Fin (degree A n+2), (x.family i).first j.val * (x.family i).location j.val ^ q) =
    ∑ j : Fin (degree A n+2), (x.family i).second j.val * (x.family i).location j.val ^ q
  rw [sum_atoms _ (fun j => (x.family i).first j * (x.family i).location j ^ q),
    sum_atoms _ (fun j => (x.family i).second j * (x.family i).location j ^ q)]
  exact (x.active i hi).matching q hq

end Instance
end
end FrontierRL.Offline.HardInstance
namespace FrontierRL.Offline.HardInstance

open scoped BigOperators
open Finset Hard ModerateBridge PosteriorBridge Telescope FullLaw

noncomputable section

variable {A n K : ℕ} {p : Fin A → ℝ} {t : ℝ}

namespace Instance

variable (x : Instance n K p t)

local notation "H" => Dyadic.saturatedArms n p t
local notation "M" => Dyadic.moderateArms n p t
local notation "U" => Dyadic.weakArms n p t
local notation "ρ" => nominalShift t (logScale A n)
local notation "V" => Atom (A := A) (n := n)

def zeroPrior := pairedPrior x.first (chance n p t)
def zeroLocalLocation := pairedLocation x.location (amplitude n p t)
def zeroGap (i : Fin A) (v : V × Bool) : ℝ := clippedGap 0 (x.zeroLocalLocation i v)
def oneLocalLocation (i : Fin A) (v : V) : ℝ := by
  classical
  exact x.location i v + if i ∈ U then ρ else 0

def oneGap (i : Fin A) (v : V) : ℝ := clippedGap ρ (x.oneLocalLocation i v)
def randomOneGap (i : Fin A) (v : V) : ℝ := by
  classical
  exact if i ∈ M then x.oneGap i v else 0

theorem zeroPriorNormalized : (∀ i v, 0 ≤ x.zeroPrior i v) ∧ (∀ i, ∑ v,x.zeroPrior i v = 1) :=
  pairedPriorNormalized x.first (chance n p t) (fun i v => (x.normalizedPriors.1 i v).1)
    (fun i => (x.normalizedPriors.2 i).1) (fun i => (x.geometry.weakParameters i).1)

theorem locationSupport (i : Fin A) (v : V) : |x.location i v| ≤ radius n p i := by
  classical
  by_cases hi : i ∈ M
  · exact (x.active i hi).support v.val (Finset.mem_range.2 v.isLt)
  · rw [x.locationCommon i hi, abs_zero]
    exact (x.geometry.radiusBounds i).1.le

theorem zeroSupport (i : Fin A) (v : V × Bool) : |x.zeroLocalLocation i v| ≤ radius n p i := by
  classical
  by_cases hi : i ∈ U
  · have hnot : i ∉ M := fun hm => Finset.disjoint_left.mp (Dyadic.classDisjoint n p t).2.2 hm hi
    rw [zeroLocalLocation, pairedLocation, x.locationCommon i hnot, zero_add]
    cases v.2 <;> simp [Weak.negativeShift, amplitude, hi, abs_of_nonneg (x.geometry.radiusBounds i).1.le, (x.geometry.radiusBounds i).1.le]
  · rw [zeroLocalLocation, pairedLocation]
    simpa [Weak.negativeShift, amplitude, hi] using x.locationSupport i v.1

theorem oneSupport (i : Fin A) (v : V) : |x.oneLocalLocation i v| ≤ radius n p i := by
  classical
  by_cases hi : i ∈ U
  · have hnot : i ∉ M := fun hm => Finset.disjoint_left.mp (Dyadic.classDisjoint n p t).2.2 hm hi
    rw [oneLocalLocation, x.locationCommon i hnot, if_pos hi, zero_add, abs_of_nonneg x.geometry.nominalBounds.1.le]
    exact x.geometry.unsaturatedRadius i (Or.inr hi)
  · simpa [oneLocalLocation,hi] using x.locationSupport i v

theorem zeroSupportedNominal (i : Fin A) (v : V × Bool) (hv : 0 < x.zeroPrior i v) : x.zeroLocalLocation i v ≤ 0 := by
  classical
  have hfirst : 0 < x.first i v.1 := by
    refine lt_of_le_of_ne (x.normalizedPriors.1 i v.1).1 (Ne.symm ?_)
    intro hzero
    simp [zeroPrior,pairedPrior,hzero] at hv
  have hloc : x.location i v.1 ≤ 0 := by
    by_cases hi : i ∈ M
    · exact (x.active i hi).firstNominal _ (Finset.mem_range.2 v.1.isLt) hfirst
    · rw [x.locationCommon i hi]
  have hnegative : Weak.negativeShift (amplitude n p t i) v.2 ≤ 0 := by
    cases v.2 <;> simp [Weak.negativeShift,(x.geometry.weakParameters i).2.1.1]
  exact add_nonpos hloc hnegative

theorem oneNominal (i : Fin A) (v : V) : x.oneLocalLocation i v ≤ ρ := by
  classical
  by_cases hi : i ∈ U
  · have hnot : i ∉ M := fun hm => Finset.disjoint_left.mp (Dyadic.classDisjoint n p t).2.2 hm hi
    simp [oneLocalLocation,x.locationCommon i hnot,hi]
  · rw [oneLocalLocation, if_neg hi, add_zero]
    by_cases hm : i ∈ M
    · exact (x.active i hm).secondNominal _ (Finset.mem_range.2 v.isLt)
    · rw [x.locationCommon i hm]
      exact x.geometry.nominalBounds.1.le

theorem zeroGapBound (i : Fin A) (v : V × Bool) : 0 ≤ x.zeroGap i v ∧ x.zeroGap i v ≤ 1 := by
  have hb := (abs_le.mp (x.zeroSupport i v)).1
  have hr := (x.geometry.radiusBounds i).2.1
  refine ⟨clippedGap_nonneg _ _, ?_⟩
  exact max_le (by norm_num) (by linarith)

theorem oneGapBound (i : Fin A) (v : V) : 0 ≤ x.oneGap i v ∧ x.oneGap i v ≤ 1 := by
  have hb := (abs_le.mp (x.oneSupport i v)).1
  have hr := (x.geometry.radiusBounds i).2.1
  have hρ := x.geometry.nominalBounds.2
  refine ⟨clippedGap_nonneg _ _, ?_⟩
  exact max_le (by norm_num) (by linarith)

theorem zeroGapSaturated (i : Fin A) (hi : i ∈ H) (v : V × Bool) : x.zeroGap i v = 0 := by
  classical
  obtain ⟨hm,hu,_⟩ := Dyadic.classDisjoint n p t
  have hnotM : i ∉ M := fun hj => Finset.disjoint_left.mp hm hi hj
  have hnotU : i ∉ U := fun hj => Finset.disjoint_left.mp hu hi hj
  simp [zeroGap,zeroLocalLocation,pairedLocation,x.locationCommon i hnotM,Weak.negativeShift,amplitude,hnotU,clippedGap]

theorem oneGapSaturated (i : Fin A) (hi : i ∈ H) (v : V) : x.oneGap i v = ρ := by
  classical
  obtain ⟨hm,hu,_⟩ := Dyadic.classDisjoint n p t
  have hnotM : i ∉ M := fun hj => Finset.disjoint_left.mp hm hi hj
  have hnotU : i ∉ U := fun hj => Finset.disjoint_left.mp hu hi hj
  simp [oneGap,oneLocalLocation,x.locationCommon i hnotM,hnotU,clippedGap,x.geometry.nominalBounds.1.le]

theorem oneGapWeak (i : Fin A) (hi : i ∈ U) (v : V) : x.oneGap i v = 0 := by
  classical
  have hnotM : i ∉ M := fun hj => Finset.disjoint_left.mp (Dyadic.classDisjoint n p t).2.2 hj hi
  simp [oneGap,oneLocalLocation,x.locationCommon i hnotM,hi,clippedGap]

theorem zeroWeakLabel (i : Fin A) (hi : i ∈ U) : expectation (x.zeroPrior i) (fun v => positiveLabel (x.zeroGap i v)) = chance n p t i := by
  classical
  have hnotM : i ∉ M := fun hj => Finset.disjoint_left.mp (Dyadic.classDisjoint n p t).2.2 hj hi
  have hr := (x.geometry.radiusBounds i).1
  have hm : ∀ v : V × Bool, x.zeroGap i v = (if v.2 then radius n p i else 0) := by
    rintro ⟨v,b⟩
    cases b <;> simp [zeroGap,zeroLocalLocation,pairedLocation,x.locationCommon i hnotM,Weak.negativeShift,amplitude,hi,clippedGap,hr.le]
  unfold expectation
  rw [Fintype.sum_prod_type]
  simp_rw [hm]
  simp [zeroPrior, pairedPrior, Weak.bernoulliMass, Fintype.univ_bool, positiveLabel, hr, ← Finset.sum_mul, (x.normalizedPriors.2 i).1]

theorem zeroWeakGap (i : Fin A) (hi : i ∈ U) : expectation (x.zeroPrior i) (x.zeroGap i) = ρ := by
  classical
  have hnotM : i ∉ M := fun hj => Finset.disjoint_left.mp (Dyadic.classDisjoint n p t).2.2 hj hi
  have hr := (x.geometry.radiusBounds i).1
  have hm : ∀ v : V × Bool, x.zeroGap i v = (if v.2 then radius n p i else 0) := by
    rintro ⟨v,b⟩
    cases b <;> simp [zeroGap,zeroLocalLocation,pairedLocation,x.locationCommon i hnotM,Weak.negativeShift,amplitude,hi,clippedGap,hr.le]
  calc
    _ = chance n p t i * radius n p i := by
      unfold expectation
      rw [Fintype.sum_prod_type]
      simp_rw [hm]
      simp [zeroPrior,pairedPrior,Weak.bernoulliMass,Fintype.univ_bool,mul_assoc,← Finset.sum_mul,(x.normalizedPriors.2 i).1]
    _ = ρ := by simpa [amplitude,hi] using (x.geometry.weakParameters i).2.2.2

theorem zeroModerateLabel (i : Fin A) (hi : i ∈ M) : expectation (x.zeroPrior i) (fun v => positiveLabel (x.zeroGap i v)) ≤
    (50/100000000)*t*Dyadic.armWeight n p i := by
  classical
  have hnotU : i ∉ U := fun hj => Finset.disjoint_left.mp (Dyadic.classDisjoint n p t).2.2 hi hj
  have hm : ∀ v : V × Bool, x.zeroGap i v = clippedGap 0 (x.location i v.1) := by
    intro v
    simp [zeroGap,zeroLocalLocation,pairedLocation,Weak.negativeShift,amplitude,hnotU]
  calc
    _ = expectation (x.first i) (fun v => positiveLabel (clippedGap 0 (x.location i v))) := by
      unfold expectation
      rw [Fintype.sum_prod_type]
      simp_rw [hm]
      simp [zeroPrior,pairedPrior,Weak.bernoulliMass,chance,hnotU,Fintype.univ_bool]
    _ ≤ _ := moderateFirstLabelMass _ _ _ _ _ (x.active i hi)

theorem oneModerateLabel (i : Fin A) (hi : i ∈ M) : expectation (x.second i) (fun v => positiveLabel (x.oneGap i v)) ≤
    (50/100000000)*t*Dyadic.armWeight n p i := by
  classical
  have hnotU : i ∉ U := fun hj => Finset.disjoint_left.mp (Dyadic.classDisjoint n p t).2.2 hi hj
  simpa [oneGap,oneLocalLocation,hnotU,second,location] using moderateSecondLabelMass _ _ _ _ _ (x.active i hi)

theorem oneModerateGap (i : Fin A) (hi : i ∈ M) : ρ ≤ expectation (x.second i) (x.oneGap i) := by
  classical
  have hnotU : i ∉ U := fun hj => Finset.disjoint_left.mp (Dyadic.classDisjoint n p t).2.2 hi hj
  change ρ ≤ expectation (x.second i) (fun v => x.oneGap i v)
  simpa [oneGap,oneLocalLocation,hnotU,second,location] using moderateSecondGap _ _ _ _ _ (x.active i hi)

theorem zeroLabelBudget : (∑ i, expectation (x.zeroPrior i) (fun v => positiveLabel (x.zeroGap i v))) ≤ (K : ℝ)/500 := by
  classical
  let f (i : Fin A) := expectation (x.zeroPrior i) (fun v => positiveLabel (x.zeroGap i v))
  calc
    _ = ∑ i, ((if i ∈ M then f i else 0) + (if i ∈ U then f i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases Dyadic.classCover n p t i with hi|hi|hi
      · obtain ⟨hm,hu,_⟩ := Dyadic.classDisjoint n p t
        have hnotM : i ∉ M := fun hj => Finset.disjoint_left.mp hm hi hj
        have hnotU : i ∉ U := fun hj => Finset.disjoint_left.mp hu hi hj
        simp [f,x.zeroGapSaturated i hi,hnotM,hnotU,positiveLabel,expectation]
      · have hnotU : i ∉ U := fun hj => Finset.disjoint_left.mp (Dyadic.classDisjoint n p t).2.2 hi hj
        simp [f, hi, hnotU]
      · have hnotM : i ∉ M := fun hj => Finset.disjoint_left.mp (Dyadic.classDisjoint n p t).2.2 hj hi
        simp [f,hi,hnotM]
    _ = (∑ i ∈ M,f i)+(∑ i ∈ U,f i) := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter]
      simp
    _ ≤ (50/100000000)*t*(∑ i ∈ M,Dyadic.armWeight n p i)+(K : ℝ)/1000 := by
      apply add_le_add
      · rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun i hi => x.zeroModerateLabel i hi)
      · calc
          _ = ∑ i ∈ U,chance n p t i := Finset.sum_congr rfl (fun i hi => x.zeroWeakLabel i hi)
          _ ≤ _ := x.geometry.weakCost
    _ ≤ _ := by linarith [x.geometry.budgets.2.1,show (0 : ℝ) ≤ (H).card by positivity]

theorem oneLabelBudget : (∑ i, expectation (x.second i) (fun v => positiveLabel (x.randomOneGap i v))) ≤ ((K : ℝ)-(H).card)/1000 := by
  classical
  let f (i : Fin A) := expectation (x.second i) (fun v => positiveLabel (x.oneGap i v))
  calc
    _ = ∑ i, if i ∈ M then f i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ M <;> simp [randomOneGap,f,hi,positiveLabel,expectation]
    _ = ∑ i ∈ M,f i := by rw [← Finset.sum_filter]; simp
    _ ≤ (50/100000000)*t*(∑ i ∈ M,Dyadic.armWeight n p i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i hi => x.oneModerateLabel i hi)
    _ ≤ _ := x.geometry.budgets.2.1

end Instance
end
end FrontierRL.Offline.HardInstance
namespace FrontierRL.Offline.HardInstance

open scoped BigOperators
open Finset Hard ModerateBridge PosteriorBridge Telescope FullLaw

noncomputable section

theorem finiteCountReject {Z : Type} [Fintype Z] (mass : Z → ℝ) (bad : Z → ℕ) (b : ℕ) (q : ℝ)
    (hpos : ∀ z, 0 ≤ mass z) (hnorm : ∑ z,mass z=1) (hq : 0 ≤ q)
    (hbudget : expectation mass (fun z => (bad z : ℝ)) ≤ q*(b : ℝ)) :
    1 - restrictionMass mass (fun z => bad z ≤ b) ≤ q := by
  let f (z : Z) : ℝ := if bad z ≤ b then 0 else 1
  have hcompl : expectation mass f = 1-restrictionMass mass (fun z => bad z ≤ b) := by
    have hsum := expectationAdd mass f (fun z => if bad z ≤ b then 1 else 0)
    have hconst : (fun z => f z + if bad z ≤ b then (1:ℝ) else 0) = fun _ => 1 := by
      funext z
      by_cases hz : bad z ≤ b <;> simp [f,hz]
    rw [hconst] at hsum
    unfold restrictionMass
    have hone : expectation mass (fun _ => 1) = 1 := by simpa [expectation] using hnorm
    linarith
  have hcompare := expectationMono mass (fun z => ((b : ℝ)+1)*f z) (fun z => (bad z : ℝ)) hpos (by
    intro z
    by_cases hz : bad z ≤ b
    · simp [f,hz]
    · have hb : b+1 ≤ bad z := by omega
      have hc : (b : ℝ)+1 ≤ (bad z : ℝ) := by exact_mod_cast hb
      simpa [f,hz] using hc)
  rw [expectationMul, hcompl] at hcompare
  have hh : ((b : ℝ)+1)*(1-restrictionMass mass (fun z => bad z ≤ b)) ≤ ((b : ℝ)+1)*q := by
    calc
      _ ≤ q*(b : ℝ) := hcompare.trans hbudget
      _ ≤ _ := by nlinarith
  exact le_of_mul_le_mul_left hh (by positivity)

theorem productCountExpectation {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] (mass gap : I → V → ℝ)
    (hnorm : ∀ i, ∑ v,mass i v=1) :
    expectation (productWeight mass) (fun z => (badCount (coordinateGap gap) z : ℝ)) =
      ∑ i, expectation (mass i) (fun v => positiveLabel (gap i v)) := by
  simp_rw [castBadCount]
  rw [expectationSum]
  apply Finset.sum_congr rfl
  intro i _
  exact productMarginal mass hnorm i (fun v => positiveLabel (gap i v))

theorem productCountReject {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] (mass gap : I → V → ℝ)
    (b : ℕ) (q : ℝ) (hpos : ∀ i v,0 ≤ mass i v) (hnorm : ∀ i, ∑ v,mass i v=1) (hq : 0 ≤ q)
    (hbudget : (∑ i, expectation (mass i) (fun v => positiveLabel (gap i v))) ≤ q*(b : ℝ)) :
    1 - restrictionMass (productWeight mass) (budgetEvent gap b) ≤ q := by
  exact finiteCountReject (productWeight mass) (badCount (coordinateGap gap)) b q
    (productWeight_nonneg mass hpos) (productWeight_total mass hnorm) hq (by rwa [productCountExpectation mass gap hnorm])

namespace Instance

variable {A n K : ℕ} {p : Fin A → ℝ} {t : ℝ} (x : Instance n K p t)

local notation "H" => Dyadic.saturatedArms n p t
local notation "M" => Dyadic.moderateArms n p t
local notation "U" => Dyadic.weakArms n p t
local notation "ρ" => nominalShift t (logScale A n)
local notation "V" => Atom (A := A) (n := n)

theorem zeroRestriction : restrictionMass (zeroMass x.first (chance n p t)) (zeroKeep x.location (amplitude n p t) K) =
    restrictionMass (productWeight x.zeroPrior) (budgetEvent x.zeroGap K) := by
  classical
  unfold restrictionMass expectation
  apply Fintype.sum_equiv pairedLatentEquiv
  intro z
  rw [zeroMassProduct]
  have hx : zeroKeep x.location (amplitude n p t) K z ↔ budgetEvent x.zeroGap K (pairedLatentEquiv z) := by
    have hf : x.zeroGap = (fun i v => max 0 (-pairedLocation x.location (amplitude n p t) i v)) := by
      funext i v
      simp [zeroGap,zeroLocalLocation,clippedGap]
    rw [hf]
    exact zeroKeepBudget x.location (amplitude n p t) K z
  change productWeight x.zeroPrior (pairedLatentEquiv z) * (if zeroKeep x.location (amplitude n p t) K z then 1 else 0) =
    productWeight x.zeroPrior (pairedLatentEquiv z) * (if budgetEvent x.zeroGap K (pairedLatentEquiv z) then 1 else 0)
  rw [if_congr hx rfl rfl]

theorem zeroReject : 1-restrictionMass (zeroMass x.first (chance n p t)) (zeroKeep x.location (amplitude n p t) K) ≤ 2/1000 := by
  rw [x.zeroRestriction]
  exact productCountReject x.zeroPrior x.zeroGap K (2/1000) x.zeroPriorNormalized.1 x.zeroPriorNormalized.2
    (by norm_num) (by linarith only [x.zeroLabelBudget])

theorem oneBadCount (z : Fin A → V) : nominalBadCount ρ (oneLocation x.location U ρ z) =
    (H).card + badCount (coordinateGap x.randomOneGap) z := by
  classical
  rw [nominalBadCountGap]
  unfold badCount
  have hterm : ∀ i : Fin A, (if 0 < max 0 (ρ-oneLocation x.location U ρ z i) then (1:ℕ) else 0) =
      (if i ∈ H then 1 else 0) + (if 0 < coordinateGap x.randomOneGap i z then 1 else 0) := by
    intro i
    change (if 0 < x.oneGap i (z i) then _ else _) = _
    rcases Dyadic.classCover n p t i with hi|hi|hi
    · have hnotM : i ∉ M := fun hj => Finset.disjoint_left.mp (Dyadic.classDisjoint n p t).1 hi hj
      simp [x.oneGapSaturated i hi,hi,coordinateGap,randomOneGap,hnotM,x.geometry.nominalBounds.1]
    · have hnotH : i ∉ H := fun hj => Finset.disjoint_left.mp (Dyadic.classDisjoint n p t).1 hj hi
      simp [hi,hnotH,coordinateGap,randomOneGap]
    · obtain ⟨_,hHU,hMU⟩ := Dyadic.classDisjoint n p t
      have hnotM : i ∉ M := fun hj => Finset.disjoint_left.mp hMU hj hi
      have hnotH : i ∉ H := fun hj => Finset.disjoint_left.mp hHU hj hi
      simp [x.oneGapWeak i hi,hnotM,hnotH,coordinateGap,randomOneGap]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter]
  simp

theorem oneKeepIff (z : Fin A → V) : oneKeep x.location U ρ K z ↔ budgetEvent x.randomOneGap (K-(H).card) z := by
  unfold oneKeep budgetEvent
  rw [x.oneBadCount]
  have h := x.geometry.hLeK
  omega

theorem oneRestriction : restrictionMass (productWeight x.second) (oneKeep x.location U ρ K) =
    restrictionMass (productWeight x.second) (budgetEvent x.randomOneGap (K-(H).card)) := by
  unfold restrictionMass expectation
  apply Finset.sum_congr rfl
  intro z _
  change productWeight x.second z * (if oneKeep x.location U ρ K z then 1 else 0) =
    productWeight x.second z * (if budgetEvent x.randomOneGap (K-(H).card) z then 1 else 0)
  rw [if_congr (x.oneKeepIff z) rfl rfl]

theorem oneReject : 1-restrictionMass (productWeight x.second) (oneKeep x.location U ρ K) ≤ 1/1000 := by
  rw [x.oneRestriction]
  have hc : ((K-(H).card : ℕ) : ℝ) = (K : ℝ)-((H).card : ℝ) := Nat.cast_sub x.geometry.hLeK
  apply productCountReject x.second x.randomOneGap (K-(H).card) (1/1000)
    (fun i v => (x.normalizedPriors.1 i v).2) (fun i => (x.normalizedPriors.2 i).2) (by norm_num)
  rw [hc]
  linarith only [x.oneLabelBudget]

theorem conditionedTV (G : Transfer.GaussianLogger (Fin A)) (hp : G.p = p) :
    Weak.eventDistance (conditionedZeroLaw G x.first x.location (chance n p t) (amplitude n p t) K n)
      (conditionedOneLaw G x.second x.location U ρ K n) (1/10) := by
  have hρ := x.geometry.nominalBounds
  apply checkedActualConditionedTV G x.first x.second x.location (chance n p t) (amplitude n p t)
    (Dyadic.armWeight n p) U M t (logScale A n) ρ K (degree A n)
    x.geometry.logLower x.geometry.feasible.1 rfl (by nlinarith [sq_nonneg ρ]) x.geometry.countBounds.1
    x.geometry.armCountBound
  · intro i _
    rw [hp]; exact x.geometry.weighted i
  · exact x.normalizedPriors.1
  · exact x.normalizedPriors.2
  · intro i _ v
    exact x.locationSupport i v
  · exact fun i hi j hj => x.momentsMatch i hi j hj
  · intro i hi; funext v; simp [first,second,x.common i hi,commonPair]
  · exact fun i => (x.geometry.weakParameters i).1
  · intro i
    have h := (x.geometry.weakParameters i).2.1
    nlinarith
  · intro i
    rw [hp]; exact (x.geometry.weakParameters i).2.2.1
  · exact fun i => (x.geometry.weakParameters i).2.2.2
  · rw [hp]; exact x.geometry.budgets.2.2.2
  · exact x.zeroReject
  · exact x.oneReject

-- Every latent mean lies in the reward range, even if its prior mass is zero.
theorem zeroMeanRange (z : (Fin A → V) × (Fin A → Bool)) (i : Fin A) :
    0 ≤ 1/2 + zeroLocation x.location (amplitude n p t) z i ∧
    1/2 + zeroLocation x.location (amplitude n p t) z i ≤ 1 := by
  have h := abs_le.mp (x.zeroSupport i (z.1 i,z.2 i))
  have hr := (x.geometry.radiusBounds i).2.1
  change _ ≤ 1/2 + x.zeroLocalLocation i (z.1 i,z.2 i) ∧ 1/2 + x.zeroLocalLocation i (z.1 i,z.2 i) ≤ _
  constructor <;> linarith

theorem oneMeanRange (z : Fin A → V) (i : Fin A) :
    0 ≤ 1/2 + oneLocation x.location U ρ z i ∧ 1/2 + oneLocation x.location U ρ z i ≤ 1 := by
  have h := abs_le.mp (x.oneSupport i (z i))
  have hr := (x.geometry.radiusBounds i).2.1
  change _ ≤ 1/2 + x.oneLocalLocation i (z i) ∧ 1/2 + x.oneLocalLocation i (z i) ≤ _
  constructor <;> linarith

theorem existsNominal (loc : Fin A → ℝ) (r : ℝ) (hupper : ∀ i,loc i ≤ r) (hK : K<A)
    (hcount : nominalBadCount r loc ≤ K) : ∃ i,loc i = r := by
  classical
  by_contra hn
  have hall : ∀ i, loc i < r := fun i => lt_of_le_of_ne (hupper i) (fun h => hn ⟨i,h⟩)
  have hx : nominalBadCount r loc = A := by simp [nominalBadCount,hall]
  omega

theorem zeroNominalMax (z : (Fin A → V) × (Fin A → Bool))
    (hpos : 0 < zeroMass x.first (chance n p t) z) (hkeep : zeroKeep x.location (amplitude n p t) K z) :
    (∀ i, zeroLocation x.location (amplitude n p t) z i ≤ 0) ∧ ∃ i,zeroLocation x.location (amplitude n p t) z i = 0 := by
  have hprod : 0 < productWeight x.zeroPrior (pairedLatentEquiv z) := by rwa [zeroMassProduct] at hpos
  have hpriorPos (i : Fin A) : 0 < x.zeroPrior i (z.1 i,z.2 i) := by
    by_contra hn
    have hh : x.zeroPrior i (z.1 i,z.2 i) = 0 := le_antisymm (le_of_not_gt hn) (x.zeroPriorNormalized.1 i _)
    have hp : productWeight x.zeroPrior (pairedLatentEquiv z) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact hh
    linarith
  have hupper : ∀ i, zeroLocation x.location (amplitude n p t) z i ≤ 0 := fun i =>
    x.zeroSupportedNominal i _ (hpriorPos i)
  exact ⟨hupper,existsNominal _ _ hupper x.geometry.budget.2 hkeep⟩

theorem oneNominalMax (z : Fin A → V) (hkeep : oneKeep x.location U ρ K z) :
    (∀ i, oneLocation x.location U ρ z i ≤ ρ) ∧ ∃ i, oneLocation x.location U ρ z i = ρ := by
  have hupper : ∀ i,oneLocation x.location U ρ z i ≤ ρ := fun i => x.oneNominal i (z i)
  exact ⟨hupper,existsNominal _ _ hupper x.geometry.budget.2 hkeep⟩

end Instance
end
end FrontierRL.Offline.HardInstance
namespace FrontierRL.Offline.WorstCase

open MeasureTheory Finset
open scoped BigOperators
open Hard Transfer

noncomputable section

variable {I Seed B : Type} [Fintype I] [DecidableEq I] [MeasurableSpace I]
  [MeasurableSingletonClass I] [MeasurableSpace Seed] [Fintype B]

-- Mean and maximum are separated so that attainment is an explicit field.
def ExactMean (K : ℕ) (mean : I → ℝ) (theta : ℝ) : Prop :=
  (∀ i, 0 ≤ mean i ∧ mean i ≤ 1) ∧
  (∀ i, mean i ≤ theta) ∧ (∃ i, mean i = theta) ∧
  (Hard.badArms (fun i => theta - mean i)).card = K

omit [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem exactMeanFromGap (K : ℕ) (gap : I → ℝ) (theta : ℝ)
    (hgap : ∀ i, 0 ≤ gap i ∧ gap i ≤ theta) (htheta : theta ≤ 1)
    (hzero : ∃ i, gap i = 0) (hcount : (Hard.badArms gap).card = K) :
    ExactMean K (fun i => theta - gap i) theta := by
  refine ⟨fun i => ⟨sub_nonneg.mpr (hgap i).2, le_trans (sub_le_self _ (hgap i).1) htheta⟩,
    fun i => sub_le_self _ (hgap i).1, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hzero
    exact ⟨i, by simp [hi]⟩
  · have heq : (fun i => theta - (theta - gap i)) = gap := by
      funext i
      ring
    rw [heq]
    exact hcount

omit [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem exactGapBounds (K : ℕ) (mean : I → ℝ) (theta : ℝ)
    (h : ExactMean K mean theta) : ∀ i, 0 ≤ theta - mean i ∧ theta - mean i ≤ 1 := by
  obtain ⟨j, hj⟩ := h.2.2.1
  have htheta : theta ≤ 1 := hj ▸ (h.1 j).2
  intro i
  exact ⟨sub_nonneg.mpr (h.2.1 i), (sub_le_self _ (h.1 i).1).trans htheta⟩

def gaussianRiskSet (G : GaussianLogger I) (K n : ℕ) (R : Measure Seed)
    (choose : Seed × Weak.SampleLog (I × ℝ) n → I) : Set ℝ :=
  {x | ∃ mean theta, ExactMean K mean theta ∧
    x = modelDecisionRisk G mean (fun i => theta - mean i) n R choose}

def gaussianWorst (G : GaussianLogger I) (K n : ℕ) (R : Measure Seed)
    (choose : Seed × Weak.SampleLog (I × ℝ) n → I) : ℝ :=
  sSup (gaussianRiskSet G K n R choose)

omit [DecidableEq I] in
theorem gaussianRiskBounds (G : GaussianLogger I) (n : ℕ) (R : Measure Seed)
    [IsProbabilityMeasure R] (choose : Seed × Weak.SampleLog (I × ℝ) n → I)
    (hchoose : Measurable choose) (mean gap : I → ℝ)
    (hgap : ∀ i, 0 ≤ gap i ∧ gap i ≤ 1) :
    0 ≤ modelDecisionRisk G mean gap n R choose ∧
      modelDecisionRisk G mean gap n R choose ≤ 1 := by
  let law := Measure.map choose (R.prod (modelLog G mean n))
  letI : IsProbabilityMeasure law := Measure.isProbabilityMeasure_map hchoose.aemeasurable
  have hint := Transfer.boundedIntegrable law gap (measurable_of_finite gap)
    (fun i => (hgap i).1) (fun i => (hgap i).2)
  change 0 ≤ (∫ i, gap i ∂law) ∧ (∫ i, gap i ∂law) ≤ 1
  refine ⟨integral_nonneg (fun i => (hgap i).1), ?_⟩
  calc
    _ ≤ ∫ _ : I, (1 : ℝ) ∂law :=
      integral_mono hint (integrable_const _) (fun i => (hgap i).2)
    _ = 1 := by simp

omit [DecidableEq I] in
theorem gaussianRiskSetBounded (G : GaussianLogger I) (K n : ℕ) (R : Measure Seed)
    [IsProbabilityMeasure R] (choose : Seed × Weak.SampleLog (I × ℝ) n → I)
    (hchoose : Measurable choose) : BddAbove (gaussianRiskSet G K n R choose) := by
  refine ⟨1, ?_⟩
  rintro x ⟨mean, theta, hmean, rfl⟩
  exact (gaussianRiskBounds G n R choose hchoose mean _ (exactGapBounds K mean theta hmean)).2

omit [DecidableEq I] in
theorem gaussianRiskLeWorst (G : GaussianLogger I) (K n : ℕ) (R : Measure Seed)
    [IsProbabilityMeasure R] (choose : Seed × Weak.SampleLog (I × ℝ) n → I)
    (hchoose : Measurable choose) (mean : I → ℝ) (theta : ℝ)
    (hmean : ExactMean K mean theta) :
    modelDecisionRisk G mean (fun i => theta - mean i) n R choose ≤ gaussianWorst G K n R choose := by
  exact le_csSup (gaussianRiskSetBounded G K n R choose hchoose) ⟨mean, theta, hmean, rfl⟩

-- Only positive conditioned masses need satisfy the cardinality restriction.
-- Outside the conditioned support we replace the unused gaps by the zero vector.
def supportedGap (mass : B → ℝ) (gap : B → I → ℝ) (b : B) : I → ℝ :=
  if 0 < mass b then gap b else fun _ => 0

theorem priorPaddingLeWorst (G : GaussianLogger I) (mass : B → ℝ) (gap : B → I → ℝ)
    (K n : ℕ) (theta rho : ℝ) (R : Measure Seed) [IsProbabilityMeasure R]
    (choose : Seed × Weak.SampleLog (I × ℝ) n → I) (hchoose : Measurable choose)
    (hmass : ∀ b, 0 ≤ mass b) (hnorm : ∑ b, mass b = 1)
    (hgap : ∀ b, 0 < mass b → ∀ i, 0 ≤ gap b i ∧ gap b i ≤ theta)
    (htheta : 0 < theta) (hthetaOne : theta ≤ 1)
    (hrho : 0 < rho) (hrhoOne : rho ≤ 1) (hn : 0 < n)
    (hbad : ∀ b, 0 < mass b → (Hard.badArms (gap b)).card ≤ K)
    (hK : K < Fintype.card I) :
    (∑ b, mass b * modelDecisionRisk G (fun i => theta - gap b i) (gap b) n R choose) ≤
      gaussianWorst G K n R choose + rho / 200 := by
  classical
  have hgood : ∀ b i, 0 ≤ supportedGap mass gap b i ∧ supportedGap mass gap b i ≤ theta := by
    intro b i
    by_cases hb : 0 < mass b
    · simpa [supportedGap, hb] using hgap b hb i
    · simp [supportedGap, hb, htheta.le]
  have hcard : ∀ b, (Hard.badArms (supportedGap mass gap b)).card ≤ K := by
    intro b
    by_cases hb : 0 < mass b
    · simpa [supportedGap, hb] using hbad b hb
    · simp [supportedGap, hb, Hard.badArms]
  obtain ⟨newGap, hnew, hpad⟩ := gaussianFinitePriorPadding G mass (supportedGap mass gap)
    K n theta rho R choose hchoose hmass hnorm hgood htheta hthetaOne hrho hrhoOne hn hcard hK
  have hsame :
      (∑ b, mass b * modelDecisionRisk G (fun i => theta - gap b i) (gap b) n R choose) =
      (∑ b, mass b * modelDecisionRisk G (fun i => theta - supportedGap mass gap b i)
        (supportedGap mass gap b) n R choose) := by
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : 0 < mass b
    · simp [supportedGap, hb]
    · have hz : mass b = 0 := le_antisymm (le_of_not_gt hb) (hmass b)
      simp [hz]
  have hpoint : ∀ b, modelDecisionRisk G (fun i => theta - newGap b i) (newGap b) n R choose ≤
      gaussianWorst G K n R choose := by
    intro b
    obtain ⟨hcount,hzero,hnewGap⟩ := hnew b
    have hexact := exactMeanFromGap K (newGap b) theta
      (fun i => ⟨(hgood b i).1.trans (hnewGap i).1, (hnewGap i).2⟩) hthetaOne hzero hcount
    have hw := gaussianRiskLeWorst G K n R choose hchoose _ _ hexact
    have heq : (fun i => theta - (theta - newGap b i)) = newGap b := by
      funext i
      ring
    rwa [heq] at hw
  have haverage : (∑ b, mass b * modelDecisionRisk G (fun i => theta - newGap b i)
      (newGap b) n R choose) ≤ gaussianWorst G K n R choose := by
    exact finitePriorWorstRisk mass _ _ hmass hnorm (fun b _ => hpoint b)
  rw [hsame]
  exact hpad.trans (add_le_add_right haverage _)

end
end FrontierRL.Offline.WorstCase
namespace FrontierRL.Offline.WorstCase

open MeasureTheory Finset
open scoped BigOperators
open Hard Transfer BayesRisk

noncomputable section

variable {I I₀ V₀ I₁ V₁ Seed : Type} [Fintype I] [DecidableEq I]
  [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace Seed]
  [Fintype I₀] [Fintype V₀] [DecidableEq I₀]
  [Fintype I₁] [Fintype V₁] [DecidableEq I₁]

-- The Bayes-side density is identified with the actual logger on its supported
-- state vectors. The maximum and at-most-K property are required only there.
structure NominalSide (G : GaussianLogger I) (K n : ℕ) (theta : ℝ)
    (R : Measure Seed) (s : Side I₀ V₀ (Seed × Weak.SampleLog (I × ℝ) n) I) : Prop where
  thetaPositive : 0 < theta
  thetaUnit : theta ≤ 1
  boundedGap : ∀ z, 0 < s.conditionedPrior z → ∀ i, 0 ≤ s.gap i z ∧ s.gap i z ≤ theta
  badBudget : ∀ z, 0 < s.conditionedPrior z → (Hard.badArms (fun i => s.gap i z)).card ≤ K
  actualLaw : ∀ z, 0 < s.conditionedPrior z →
    densityLaw s.reference (s.likelihood z) =
      R.prod (modelLog G (fun i => theta - s.gap i z) n)

omit [DecidableEq I] in
theorem sideWeightedRiskEq (G : GaussianLogger I) (K n : ℕ) (theta : ℝ)
    (R : Measure Seed) (s : Side I₀ V₀ (Seed × Weak.SampleLog (I × ℝ) n) I)
    (hs : s.Valid) (hNominal : NominalSide G K n theta R s)
    (choose : Seed × Weak.SampleLog (I × ℝ) n → I) (hchoose : Measurable choose) :
    s.weightedRisk choose =
      ∑ z, s.conditionedPrior z * modelDecisionRisk G (fun i => theta - s.gap i z)
        (fun i => s.gap i z) n R choose := by
  unfold Side.weightedRisk priorRisk Hard.expectation
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : 0 < s.conditionedPrior z
  · unfold individualRisk modelDecisionRisk
    rw [hNominal.actualLaw z hz]
    rw [integral_map hchoose.aemeasurable (measurable_of_finite (fun i => s.gap i z)).aestronglyMeasurable]
    rfl
  · have hm := (s.conditionedPriorNormalized hs).1 z
    have hzero : s.conditionedPrior z = 0 := le_antisymm (le_of_not_gt hz) hm
    simp [hzero]

theorem sideRiskLeWorst (G : GaussianLogger I) (K n : ℕ) (theta rho : ℝ)
    (R : Measure Seed) [IsProbabilityMeasure R]
    (s : Side I₀ V₀ (Seed × Weak.SampleLog (I × ℝ) n) I)
    (hs : s.Valid) (hNominal : NominalSide G K n theta R s)
    (choose : Seed × Weak.SampleLog (I × ℝ) n → I) (hchoose : Measurable choose)
    (hrho : 0 < rho) (hrhoOne : rho ≤ 1) (hn : 0 < n) (hK : K < Fintype.card I) :
    s.weightedRisk choose ≤ gaussianWorst G K n R choose + rho / 200 := by
  rw [sideWeightedRiskEq G K n theta R s hs hNominal choose hchoose]
  have hm := s.conditionedPriorNormalized hs
  exact priorPaddingLeWorst G s.conditionedPrior (fun z i => s.gap i z)
    K n theta rho R choose hchoose hm.1 hm.2 hNominal.boundedGap hNominal.thetaPositive
    hNominal.thetaUnit hrho hrhoOne hn hNominal.badBudget hK

theorem bayesToGaussianWorst (G : GaussianLogger I) (K n : ℕ)
    (theta₀ theta₁ rho : ℝ) (R : Measure Seed) [IsProbabilityMeasure R]
    (first : Side I₀ V₀ (Seed × Weak.SampleLog (I × ℝ) n) I)
    (second : Side I₁ V₁ (Seed × Weak.SampleLog (I × ℝ) n) I)
    (choose : Seed × Weak.SampleLog (I × ℝ) n → I)
    (weak : Set I) (goodFirst goodSecond : Set (Seed × Weak.SampleLog (I × ℝ) n))
    (hfirst : first.Valid) (hsecond : second.Valid)
    (hNominalFirst : NominalSide G K n theta₀ R first)
    (hNominalSecond : NominalSide G K n theta₁ R second)
    (hrho : 0 < rho) (hrhoOne : rho ≤ 1) (hn : 0 < n) (hK : K < Fintype.card I)
    (hchoose : Measurable choose) (hweak : MeasurableSet weak)
    (hgoodFirst : MeasurableSet goodFirst) (hgoodSecond : MeasurableSet goodSecond)
    (hTargetFirst : ∀ arm ∈ weak, first.targetGap rho arm)
    (hTargetSecond : ∀ arm ∈ weakᶜ, second.targetGap rho arm)
    (hLikeFirst : ∀ x ∈ goodFirst, first.goodLikelihood x)
    (hLikeSecond : ∀ x ∈ goodSecond, second.goodLikelihood x)
    (hFailFirst : first.dataLaw.real goodFirstᶜ ≤ 1 / 100)
    (hFailSecond : second.dataLaw.real goodSecondᶜ ≤ 1 / 100)
    (hTV : ∀ event : Set (Seed × Weak.SampleLog (I × ℝ) n), MeasurableSet event →
      |first.dataLaw.real event - second.dataLaw.real event| ≤ 1 / 10) :
    rho / 40 ≤ gaussianWorst G K n R choose := by
  let worst := gaussianWorst G K n R choose
  have hpadFirst := sideRiskLeWorst G K n theta₀ rho R first hfirst hNominalFirst
    choose hchoose hrho hrhoOne hn hK
  have hpadSecond := sideRiskLeWorst G K n theta₁ rho R second hsecond hNominalSecond
    choose hchoose hrho hrhoOne hn hK
  have h := checkedBayesDecisionLower first second choose weak goodFirst goodSecond rho
    worst worst hfirst hsecond hrho.le hchoose hweak hgoodFirst hgoodSecond
    hTargetFirst hTargetSecond hLikeFirst hLikeSecond hFailFirst hFailSecond hTV hpadFirst hpadSecond
  simpa [worst] using h.2

end
end FrontierRL.Offline.WorstCase
namespace FrontierRL.Offline.WorstCase

open MeasureTheory Finset
open scoped BigOperators
open Transfer Confidence Likelihood

noncomputable section

variable {I Seed : Type} [Fintype I] [DecidableEq I] [MeasurableSpace I]
  [MeasurableSingletonClass I] [MeasurableSpace Seed]

-- One common noise law, independent of actions and independent between draws.
structure NoiseLaw where
  law : Measure ℝ
  probability : IsProbabilityMeasure law
  subGaussian : ScaledMGF law id 1 1
  integrableMean : Integrable id law
  center : (∫ x, id x ∂law) = 0

omit [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem gaussianNoiseAdmissible (G : GaussianLogger I) :
    ∃ noise : NoiseLaw, noise.law = centeredGaussianReference 1 G.c := by
  let law := centeredGaussianReference 1 G.c
  have hm := checkedNormalizedGaussianDensityMGF 1 G.c (by norm_num) G.cNonneg
    G.cIntegrable G.cNorm
  have hmgf : ScaledMGF law id 1 1 := by
    intro t
    refine ⟨(hm.2 t).1, ?_⟩
    simpa only [one_mul] using le_of_eq (hm.2 t).2
  have hIntPos : Integrable (fun x : ℝ => Real.exp x) law := by
    simpa using (hmgf 1).1
  have hIntNeg : Integrable (fun x : ℝ => Real.exp (-x)) law := by
    simpa using (hmgf (-1)).1
  have hInt : Integrable id law := by
    apply (hIntPos.add hIntNeg).mono' measurable_id.aestronglyMeasurable
    apply ae_of_all
    intro x
    change |x| ≤ Real.exp x + Real.exp (-x)
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
      linarith [Real.add_one_le_exp x, Real.exp_pos (-x)]
    · rw [abs_of_neg (lt_of_not_ge hx)]
      linarith [Real.add_one_le_exp (-x), Real.exp_pos x]
  letI : IsProbabilityMeasure law := hm.1
  let m := ∫ x, id x ∂law
  have hsmall (t : ℝ) (ht : |t| ≤ 1) : t * m ≤ t ^ 2 := by
    have htSq : t ^ 2 / 2 ≤ 1 / 2 := by
      have hsq := (sq_le_sq₀ (abs_nonneg t) (by norm_num : (0 : ℝ) ≤ 1)).mpr ht
      rw [sq_abs] at hsq
      linarith
    have hbound := Weak.expIncrementLeTwo (t ^ 2 / 2) (by positivity) htSq
    have hmg := (hmgf t).2
    simp only [one_mul] at hmg
    have hLinear := integral_mono ((hInt.const_mul t).add (integrable_const (1 : ℝ)))
      (hmgf t).1 (fun x => Real.add_one_le_exp (t * id x))
    change (∫ x, t * id x + 1 ∂law) ≤ _ at hLinear
    rw [integral_add (hInt.const_mul t) (integrable_const (1 : ℝ)), integral_const_mul,
      integral_const, measureReal_univ_eq_one, one_smul] at hLinear
    change t * m + 1 ≤ _ at hLinear
    linarith only [hLinear, hmg, hbound]
  have hcenter : m = 0 := by
    by_contra hne
    let u := min (1 : ℝ) (|m| / 2)
    have hu : 0 < u := lt_min (by norm_num) (by positivity : 0 < |m| / 2)
    have huOne : u ≤ 1 := min_le_left _ _
    have huLt : u < |m| := (min_le_right _ _).trans_lt (by linarith [abs_pos.mpr hne])
    by_cases hmSign : 0 ≤ m
    · have h := hsmall u (by simpa [abs_of_pos hu] using huOne)
      rw [abs_of_nonneg hmSign] at huLt
      have h' : u * m ≤ u * u := by nlinarith only [h]
      exact (not_le_of_gt huLt) ((mul_le_mul_iff_right₀ hu).mp h')
    · have h := hsmall (-u) (by simpa [abs_of_pos hu] using huOne)
      rw [abs_of_neg (lt_of_not_ge hmSign)] at huLt
      have h' : u * (-m) ≤ u * u := by nlinarith only [h]
      exact (not_le_of_gt huLt) ((mul_le_mul_iff_right₀ hu).mp h')
  exact ⟨⟨law,hm.1,hmgf,hInt,hcenter⟩,rfl⟩

def observedLog (p mean : I → ℝ) (noise : NoiseLaw) (n : ℕ) :
    Measure (Weak.SampleLog (I × ℝ) n) :=
  (Weak.sampleLogMeasure ((actionMeasure p).prod noise.law) n).map
    (mapSampleLog (translateDraw mean) n)

omit [DecidableEq I] in
theorem observedLogProbability (p mean : I → ℝ) (noise : NoiseLaw) (n : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hnorm : ∑ i, p i = 1) : IsProbabilityMeasure (observedLog p mean noise n) := by
  letI := noise.probability
  letI := actionMeasureProbability p hp hnorm
  unfold observedLog
  exact Measure.isProbabilityMeasure_map
    (mapSampleLogMeasurable _ (translateDrawMeasurable mean (measurable_of_finite _)) n).aemeasurable

omit [DecidableEq I] in
theorem gaussianObservedLogEq (G : GaussianLogger I) (noise : NoiseLaw)
    (hnoise : noise.law = centeredGaussianReference 1 G.c) (mean : I → ℝ) (n : ℕ) :
    observedLog G.p mean noise n = modelLog G mean n := by
  unfold observedLog
  rw [hnoise]
  exact translatedModelReferenceLog G mean n

def frequentistRisk (p mean : I → ℝ) (theta : ℝ) (noise : NoiseLaw) (n : ℕ)
    (R : Measure Seed) (choose : Seed × Weak.SampleLog (I × ℝ) n → I) : ℝ :=
  ∫ i, (theta - mean i) ∂(Measure.map choose (R.prod (observedLog p mean noise n)))

def frequentistRiskSet (p : I → ℝ) (K n : ℕ) (R : Measure Seed)
    (choose : Seed × Weak.SampleLog (I × ℝ) n → I) : Set ℝ :=
  {x | ∃ mean theta noise, ExactMean K mean theta ∧
    x = frequentistRisk p mean theta noise n R choose}

def frequentistWorst (p : I → ℝ) (K n : ℕ) (R : Measure Seed)
    (choose : Seed × Weak.SampleLog (I × ℝ) n → I) : ℝ :=
  sSup (frequentistRiskSet p K n R choose)

omit [DecidableEq I] in
theorem frequentistRiskBounds (p mean : I → ℝ) (theta : ℝ) (K n : ℕ)
    (noise : NoiseLaw) (R : Measure Seed) [IsProbabilityMeasure R]
    (choose : Seed × Weak.SampleLog (I × ℝ) n → I) (hchoose : Measurable choose)
    (hp : ∀ i, 0 ≤ p i) (hnorm : ∑ i, p i = 1) (hmean : ExactMean K mean theta) :
    0 ≤ frequentistRisk p mean theta noise n R choose ∧
      frequentistRisk p mean theta noise n R choose ≤ 1 := by
  letI := observedLogProbability p mean noise n hp hnorm
  let law := Measure.map choose (R.prod (observedLog p mean noise n))
  letI : IsProbabilityMeasure law := Measure.isProbabilityMeasure_map hchoose.aemeasurable
  have hg := exactGapBounds K mean theta hmean
  have hint := Transfer.boundedIntegrable law (fun i => theta - mean i) (measurable_of_finite _)
    (fun i => (hg i).1) (fun i => (hg i).2)
  change 0 ≤ (∫ i, (theta - mean i) ∂law) ∧ (∫ i, (theta - mean i) ∂law) ≤ 1
  refine ⟨integral_nonneg (fun i => (hg i).1), ?_⟩
  calc
    _ ≤ ∫ _ : I, (1 : ℝ) ∂law :=
      integral_mono hint (integrable_const _) (fun i => (hg i).2)
    _ = 1 := by simp

omit [DecidableEq I] in
theorem frequentistRiskSetBounded (p : I → ℝ) (K n : ℕ) (R : Measure Seed)
    [IsProbabilityMeasure R] (choose : Seed × Weak.SampleLog (I × ℝ) n → I)
    (hchoose : Measurable choose) (hp : ∀ i, 0 ≤ p i) (hnorm : ∑ i, p i = 1) :
    BddAbove (frequentistRiskSet p K n R choose) := by
  refine ⟨1, ?_⟩
  rintro x ⟨mean, theta, noise, hmean, rfl⟩
  exact (frequentistRiskBounds p mean theta K n noise R choose hchoose hp hnorm hmean).2

theorem gaussianWorstLeFrequentist (G : GaussianLogger I) (K n : ℕ) (R : Measure Seed)
    [IsProbabilityMeasure R] (choose : Seed × Weak.SampleLog (I × ℝ) n → I)
    (hchoose : Measurable choose) (hK : K < Fintype.card I) :
    gaussianWorst G K n R choose ≤ frequentistWorst G.p K n R choose := by
  obtain ⟨noise, hnoise⟩ := gaussianNoiseAdmissible G
  have hnonempty : (gaussianRiskSet G K n R choose).Nonempty := by
    obtain ⟨g, hgcount, hgzero, hgap⟩ := Hard.exactCardinalityPadding
      (fun _ : I => 0) K 1 (1/2) (fun i => by norm_num) (by norm_num) (by norm_num)
      (by simp [Hard.badArms]) hK
    have hmean := exactMeanFromGap K g 1 (fun i => ⟨(hgap i).1, (hgap i).2.2⟩)
      (by norm_num) hgzero hgcount
    exact ⟨_, _, _, hmean, rfl⟩
  apply csSup_le hnonempty
  rintro x ⟨mean, theta, hmean, rfl⟩
  apply le_csSup (frequentistRiskSetBounded G.p K n R choose hchoose G.pNonneg G.pNorm)
  refine ⟨mean, theta, noise, hmean, ?_⟩
  unfold frequentistRisk modelDecisionRisk
  rw [gaussianObservedLogEq G noise hnoise mean n]

end
end FrontierRL.Offline.WorstCase
namespace FrontierRL.Offline.WorstCase

open MeasureTheory Finset
open scoped BigOperators
open Transfer

noncomputable section

variable {I Seed : Type} [Fintype I] [DecidableEq I] [MeasurableSpace I]
  [MeasurableSingletonClass I] [MeasurableSpace Seed]

def logSize (I : Type) [Fintype I] (n : ℕ) : ℝ :=
  Real.log (100 * (Fintype.card I : ℝ) * ((n : ℝ) + 1))

def scaleRho (I : Type) [Fintype I] (n : ℕ) (t : ℝ) : ℝ :=
  t / (10000000000 * logSize I n ^ 3)

def dyadicRate (n K : ℕ) (p : I → ℝ) : ℝ :=
  Upper.rate (Dyadic.groups n p) (Dyadic.arms n p) Dyadic.scale (K : ℝ)

def feasibleScale (n K : ℕ) (p : I → ℝ) (t : ℝ) : Prop :=
  Upper.feasible (Dyadic.groups n p) (Dyadic.arms n p) Dyadic.scale (K : ℝ) t

omit [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem logSizePositive (n : ℕ) (hA : 2 ≤ Fintype.card I) (hn : 1 ≤ n) :
    0 < logSize I n := by
  have hA' : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast hA
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply Real.log_pos
  nlinarith only [hA',hn',mul_nonneg (sub_nonneg.mpr hA') (sub_nonneg.mpr hn')]

-- The feasible set can have a jump at its upper endpoint. Only its least
-- upper bound is used, and no maximizer or feasible endpoint is assumed.
omit [DecidableEq I] [MeasurableSingletonClass I] in
theorem scaleSupremumGaussian (G : GaussianLogger I) (K n : ℕ) (R : Measure Seed)
    (choose : Seed × Weak.SampleLog (I × ℝ) n → I)
    (hA : 2 ≤ Fintype.card I) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hp : ∀ i, 0 < G.p i)
    (hfeasible : ∀ t, feasibleScale n K G.p t →
      scaleRho I n t / 40 ≤ gaussianWorst G K n R choose) :
    dyadicRate n K G.p / (400000000000 * logSize I n ^ 3) ≤ gaussianWorst G K n R choose := by
  have hL : 0 < logSize I n := logSizePositive n hA hn
  have hD : 0 < (400000000000 : ℝ) * logSize I n ^ 3 := by positivity
  have hS := Dyadic.actualRateIsLUB n G.p (K : ℝ) hA hn (by exact_mod_cast hK) hp G.pNorm
  let worst := gaussianWorst G K n R choose
  have heach : ∀ t ∈ {t | feasibleScale n K G.p t},
      t ≤ worst * (400000000000 * logSize I n ^ 3) := by
    intro t ht
    have h := hfeasible t ht
    have heq : scaleRho I n t / 40 = t / (400000000000 * logSize I n ^ 3) := by
      unfold scaleRho
      field_simp
      ring
    rw [heq] at h
    exact (div_le_iff₀ hD).mp h
  have hub : worst * (400000000000 * logSize I n ^ 3) ∈
      upperBounds {t | feasibleScale n K G.p t} := heach
  have hr := hS.2 hub
  exact (div_le_iff₀ hD).2 hr

theorem scaleSupremumFrequentist (G : GaussianLogger I) (K n : ℕ) (R : Measure Seed)
    [IsProbabilityMeasure R] (choose : Seed × Weak.SampleLog (I × ℝ) n → I)
    (hchoose : Measurable choose) (hA : 2 ≤ Fintype.card I) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hKlt : K < Fintype.card I) (hp : ∀ i, 0 < G.p i)
    (hfeasible : ∀ t, feasibleScale n K G.p t →
      scaleRho I n t / 40 ≤ gaussianWorst G K n R choose) :
    dyadicRate n K G.p / (400000000000 * logSize I n ^ 3) ≤ frequentistWorst G.p K n R choose :=
  (scaleSupremumGaussian G K n R choose hA hn hK hp hfeasible).trans
    (gaussianWorstLeFrequentist G K n R choose hchoose hKlt)

-- The infimum ranges over measurable recommenders with any independent
-- probability seed in Type. The rule and seed law can depend on public p,K,n.
def policyWorstSet (p : I → ℝ) (K n : ℕ) : Set ℝ :=
  {x | ∃ (S : Type) (m : MeasurableSpace S) (R : @Measure S m),
    letI : MeasurableSpace S := m
    IsProbabilityMeasure R ∧
    ∃ choose : S × Weak.SampleLog (I × ℝ) n → I,
      Measurable choose ∧ x = frequentistWorst p K n R choose}

def minimaxRisk (p : I → ℝ) (K n : ℕ) : ℝ :=
  sInf (policyWorstSet p K n)

omit [DecidableEq I] [MeasurableSingletonClass I] in
theorem policyWorstNonempty (p : I → ℝ) (K n : ℕ) (fallback : I) :
    (policyWorstSet p K n).Nonempty := by
  let R : Measure I := Measure.dirac fallback
  let choose : I × Weak.SampleLog (I × ℝ) n → I := fun _ => fallback
  exact ⟨_, I, ‹MeasurableSpace I›, R, inferInstance, choose, measurable_const, rfl⟩

-- The explicit feasible-scale premise is discharged by the separately
-- constructed and conditioned two Gaussian priors via bayesToGaussianWorst.
theorem minimaxLower (G : GaussianLogger I) (K n : ℕ) (fallback : I)
    (hA : 2 ≤ Fintype.card I) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hKlt : K < Fintype.card I) (hp : ∀ i, 0 < G.p i)
    (hfeasible : ∀ (S : Type) [MeasurableSpace S] (R : Measure S)
      [IsProbabilityMeasure R] (choose : S × Weak.SampleLog (I × ℝ) n → I),
      Measurable choose → ∀ t, feasibleScale n K G.p t →
      scaleRho I n t / 40 ≤ gaussianWorst G K n R choose) :
    dyadicRate n K G.p / (400000000000 * logSize I n ^ 3) ≤ minimaxRisk G.p K n := by
  apply le_csInf (policyWorstNonempty G.p K n fallback)
  rintro x ⟨S, m, R, hR, choose, hchoose, rfl⟩
  letI : MeasurableSpace S := m
  letI : IsProbabilityMeasure R := hR
  exact scaleSupremumFrequentist G K n R choose hchoose hA hn hK hKlt hp
    (hfeasible S R choose hchoose)

end
end FrontierRL.Offline.WorstCase
namespace FrontierRL.Offline.WorstCase

open MeasureTheory Finset
open scoped BigOperators
open Transfer Confidence Joint Accept

noncomputable section

variable {I Seed : Type} [Fintype I] [DecidableEq I] [MeasurableSpace I]
  [MeasurableSingletonClass I] [MeasurableSpace Seed]

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem exactMeanExists (K : ℕ) (hK : K < Fintype.card I) :
    ∃ (mean : I → ℝ) (theta : ℝ), ExactMean K mean theta := by
  obtain ⟨g, hgcount, hgzero, hgap⟩ := Hard.exactCardinalityPadding
    (fun _ : I => 0) K 1 (1/2) (fun _ => by norm_num) (by norm_num) (by norm_num)
    (by simp [Hard.badArms]) hK
  exact ⟨_, _, exactMeanFromGap K g 1 (fun i => ⟨(hgap i).1, (hgap i).2.2⟩)
    (by norm_num) hgzero hgcount⟩

omit [MeasurableSingletonClass I] in
theorem frequentistRiskSetNonempty (G : GaussianLogger I) (K n : ℕ) (R : Measure Seed)
    (choose : Seed × Weak.SampleLog (I × ℝ) n → I) (hK : K < Fintype.card I) :
    (frequentistRiskSet G.p K n R choose).Nonempty := by
  obtain ⟨noise, _⟩ := gaussianNoiseAdmissible G
  obtain ⟨mean,theta,hmean⟩ := exactMeanExists K hK
  exact ⟨_,mean,theta,noise,hmean,rfl⟩

theorem frequentistWorstNonneg (G : GaussianLogger I) (K n : ℕ) (R : Measure Seed)
    [IsProbabilityMeasure R] (choose : Seed × Weak.SampleLog (I × ℝ) n → I)
    (hchoose : Measurable choose) (hK : K < Fintype.card I) :
    0 ≤ frequentistWorst G.p K n R choose := by
  obtain ⟨x, hx⟩ := frequentistRiskSetNonempty G K n R choose hK
  have hx0 : 0 ≤ x := by
    obtain ⟨mean,theta,noise,hmean,rfl⟩ := hx
    exact (frequentistRiskBounds G.p mean theta K n noise R choose hchoose
      G.pNonneg G.pNorm hmean).1
  exact hx0.trans (le_csSup (frequentistRiskSetBounded G.p K n R choose hchoose G.pNonneg G.pNorm) hx)

theorem policyWorstBddBelow (G : GaussianLogger I) (K n : ℕ) (hK : K < Fintype.card I) :
    BddBelow (policyWorstSet G.p K n) := by
  refine ⟨0, ?_⟩
  rintro x ⟨S, m, R, hR, choose, hchoose, rfl⟩
  letI : MeasurableSpace S := m
  letI : IsProbabilityMeasure R := hR
  exact frequentistWorstNonneg G K n R choose hchoose hK

theorem minimaxUpperFromPolicy (G : GaussianLogger I) (K n : ℕ) (hK : K < Fintype.card I)
    (R : Measure Seed) [IsProbabilityMeasure R]
    (choose : Seed × Weak.SampleLog (I × ℝ) n → I) (hchoose : Measurable choose) (bound : ℝ)
    (hRisk : ∀ mean theta noise, ExactMean K mean theta →
      frequentistRisk G.p mean theta noise n R choose ≤ bound) :
    minimaxRisk G.p K n ≤ bound := by
  have hpolicy : frequentistWorst G.p K n R choose ∈ policyWorstSet G.p K n :=
    ⟨Seed, ‹MeasurableSpace Seed›, R, inferInstance, choose, hchoose, rfl⟩
  apply (csInf_le (policyWorstBddBelow G K n hK) hpolicy).trans
  apply csSup_le (frequentistRiskSetNonempty G K n R choose hK)
  rintro x ⟨mean,theta,noise,hmean,rfl⟩
  exact hRisk mean theta noise hmean

variable [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)]
  [DecidablePred (· ∈ (acceptedEvent (I := I)))]

-- This integral is exactly the observable policy's public interface.
-- To use it for the infimum over seeded recommendations, the independent
-- coin/selection implementation has to realize this expected loss.
def observableRisk (p mean : I → ℝ) (theta : ℝ) (noise : NoiseLaw) (N K : ℕ)
    (fallback : I) : ℝ :=
  ∫ pair, theta - (∑ i : I, Dyadic.observablePolicy N K p fallback
      (iidProject (observe mean) (N / 2) pair.1,
        iidProject (observe mean) (N - N / 2) pair.2) i * mean i)
    ∂(iidLaw (rawLaw p noise.law) (N / 2)).prod (iidLaw (rawLaw p noise.law) (N - N / 2))

theorem observableRiskUpper (p mean : I → ℝ) (theta : ℝ) (noise : NoiseLaw) (N K : ℕ)
    (fallback : I) (hA : 2 ≤ Fintype.card I) (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hp : ∀ i, 0 < p i) (hpMass : ∑ i, p i = 1)
    (hmean : ExactMean K mean theta) :
    observableRisk p mean theta noise N K fallback ≤
      161 * Real.sqrt (logSize I N) * dyadicRate N K p := by
  letI := noise.probability
  have hBad : Upper.bad univ mean theta = Hard.badArms (fun i => theta - mean i) := by
    ext i
    simp [Upper.bad, Hard.badArms, sub_pos]
  exact Dyadic.observableDyadicUpper N K p mean theta fallback noise.law noise.subGaussian
    hA hN hK hp hpMass hmean.1 hmean.2.1 hmean.2.2.1 (hBad ▸ hmean.2.2.2)

theorem minimaxUpperFromObservable (G : GaussianLogger I) (N K : ℕ) (fallback : I)
    (hA : 2 ≤ Fintype.card I) (hN : 1 ≤ N) (hK : 1 ≤ K) (hKlt : K < Fintype.card I)
    (hp : ∀ i, 0 < G.p i) (R : Measure Seed) [IsProbabilityMeasure R]
    (choose : Seed × Weak.SampleLog (I × ℝ) N → I) (hchoose : Measurable choose)
    (hrealize : ∀ mean theta noise, ExactMean K mean theta →
      frequentistRisk G.p mean theta noise N R choose = observableRisk G.p mean theta noise N K fallback) :
    minimaxRisk G.p K N ≤ 161 * Real.sqrt (logSize I N) * dyadicRate N K G.p := by
  apply minimaxUpperFromPolicy G K N hKlt R choose hchoose
  intro mean theta noise hmean
  rw [hrealize mean theta noise hmean]
  exact observableRiskUpper G.p mean theta noise N K fallback hA hN hK hp G.pNorm hmean

end
end FrontierRL.Offline.WorstCase
namespace FrontierRL.Offline.ApplyBayes

open MeasureTheory Finset Set
open scoped BigOperators
open Hard Transfer PosteriorBridge FullLaw LogEvent BayesRisk

noncomputable section

variable {A n : ℕ} {V Seed : Type} [Fintype V] [MeasurableSpace Seed]

-- The baseline represents deterministic arms exactly; variable arms have
-- baseline zero in centered reward coordinates. Zero-weight atoms are cleaned
-- before forming likelihoods, which keeps every factor well behaved.
structure Candidate (A : ℕ) (V : Type) where
  prior : Fin A → V → ℝ
  location : Fin A → V → ℝ
  variableArms : Finset (Fin A)
  base : Fin A → ℝ
  nominal : ℝ
  budget : ℕ

namespace Candidate

variable (c : Candidate A V)

def effective (i : Fin A) (v : V) : ℝ :=
  if i ∈ c.variableArms ∧ 0 < c.prior i v then c.location i v else c.base i

def delta (i : Fin A) (v : V) : ℝ := c.effective i v - c.base i

def localGap (i : Fin A) (v : V) : ℝ :=
  if i ∈ c.variableArms ∧ 0 < c.prior i v then c.nominal - c.location i v else 0

def fixedGap (i : Fin A) : ℝ :=
  if i ∈ c.variableArms then 0 else c.nominal - c.base i

def physicalBase (ref : ℝ) (i : Fin A) : ℝ := ref + c.base i

def side (G : GaussianLogger (Fin A)) (n : ℕ) (ref : ℝ) (R : Measure Seed) :
    Side (Fin A) V (Seed × RawLog A n) (Fin A) where
  reference := R.prod (modelLog G (c.physicalBase ref) n)
  prior := c.prior
  localGap := c.localGap
  variableArm i := if i ∈ c.variableArms then some i else none
  fixedGap := c.fixedGap
  commonLikelihood _ := 1
  armLikelihood i v x := actualAtomLikelihood (c.physicalBase ref) c.delta x.2 i v
  budget := c.budget

structure Inputs (ref : ℝ) : Prop where
  nonnegative : ∀ i v, 0 ≤ c.prior i v
  normalized : ∀ i, ∑ v, c.prior i v = 1
  deterministic : ∀ i ∉ c.variableArms, ∀ v, 0 < c.prior i v → c.location i v = c.base i
  support : ∀ i v, 0 < c.prior i v → 0 ≤ ref + c.location i v ∧ c.location i v ≤ c.nominal
  fixedSupport : ∀ i ∉ c.variableArms, 0 ≤ ref + c.base i ∧ c.base i ≤ c.nominal
  nominalBounds : 0 < ref + c.nominal ∧ ref + c.nominal ≤ 1
  budgetPositive : 0 < c.budget
  expectedBad : ∑ i, expectation (c.prior i) (fun v => positiveLabel (c.localGap i v)) ≤ (1/500:ℝ)*c.budget

theorem effectiveSupported (ref : ℝ) (h : c.Inputs ref) (i : Fin A) (v : V)
    (hv : 0 < c.prior i v) : c.effective i v = c.location i v := by
  by_cases hi : i ∈ c.variableArms
  · simp [effective,hi,hv]
  · simp [effective,hi,h.deterministic i hi v hv]

omit [Fintype V] in
theorem deltaZero (i : Fin A) (v : V) (hv : ¬(i ∈ c.variableArms ∧ 0 < c.prior i v)) :
    c.delta i v = 0 := by simp [delta,effective,hv]

omit [Fintype V] in
theorem atomUnitWhenZero (i : Fin A) (v : V) (ref : ℝ) (data : RawLog A n) (hv : c.delta i v = 0) :
    actualAtomLikelihood (c.physicalBase ref) c.delta data i v = 1 := by
  simp [actualAtomLikelihood,FullLaw.atomLikelihood,FullLaw.armLikelihood,Likelihood.likelihood,hv]

theorem likelihoodEq (G : GaussianLogger (Fin A)) (ref : ℝ) (R : Measure Seed) (z : Fin A → V) :
    (c.side G n ref R).likelihood z = fun x => relativeLogRatio (c.physicalBase ref) (fun i => c.delta i (z i)) x.2 := by
  funext x
  change 1 * productWeight (actualAtomLikelihood (c.physicalBase ref) c.delta x.2) z = _
  rw [one_mul, actualLikelihoodFactorization]

theorem sideValid (G : GaussianLogger (Fin A)) (ref : ℝ) (R : Measure Seed) [IsProbabilityMeasure R]
    (h : c.Inputs ref) : (c.side G n ref R).Valid := by
  constructor
  · exact h.nonnegative
  · exact h.normalized
  · intro i v
    change 0 ≤ c.localGap i v ∧ c.localGap i v ≤ 1
    unfold localGap
    split_ifs with hv
    · have hs := h.support i v hv.2
      constructor <;> linarith [h.nominalBounds.2,hs.1,hs.2]
    · norm_num
  · intro i
    change 0 ≤ c.fixedGap i ∧ c.fixedGap i ≤ 1
    unfold fixedGap
    split_ifs with hi
    · norm_num
    · have hs := h.fixedSupport i hi
      constructor <;> linarith [h.nominalBounds.2,hs.1,hs.2]
  · intro x
    norm_num [side]
  · intro i v x
    exact Real.exp_pos _
  · exact Or.inl h.budgetPositive
  · exact h.expectedBad
  · intro z
    rw [likelihoodEq]
    exact (relativeLogRatioMeasurable _ _).comp measurable_snd
  · intro z
    rw [likelihoodEq]
    change Integrable ((relativeLogRatio (c.physicalBase ref) (fun i => c.delta i (z i))) ∘ Prod.snd) _
    have hp := (measurePreserving_snd (μ := R) (ν := modelLog G (c.physicalBase ref) n))
    exact (hp.integrable_comp (relativeLogRatioMeasurable _ _).aestronglyMeasurable).2 (relativeLogRatioInt G _ _)
  · intro z
    rw [likelihoodEq]
    change (∫ x, relativeLogRatio (c.physicalBase ref) (fun i => c.delta i (z i)) x.2
      ∂R.prod (modelLog G (c.physicalBase ref) n)) = 1
    have hp := (measurePreserving_snd (μ := R) (ν := modelLog G (c.physicalBase ref) n))
    rw [← integral_map measurable_snd.aemeasurable (relativeLogRatioMeasurable _ _).aestronglyMeasurable, hp.map_eq]
    exact relativeLogRatioNorm G _ _

theorem relativeDensityLaw (G : GaussianLogger (Fin A)) (base u : Fin A → ℝ) :
    densityLaw (modelLog G base n) (relativeLogRatio base u) = modelLog G (fun i => base i+u i) n := by
  letI : IsProbabilityMeasure (densityLaw (modelLog G base n) (relativeLogRatio base u)) :=
    densityMeasureProbability _ _ (relativeLogRatioInt G base u) (fun x => (relativeLogRatioPositive base u x).le)
      (relativeLogRatioNorm G base u)
  ext1 s hs
  have h := (densityMeasureEvent (modelLog G base n) (relativeLogRatio base u)
    (relativeLogRatioInt G base u) (fun x => (relativeLogRatioPositive base u x).le) s hs).trans
      (relativeLogDensityEvent G base u s hs).symm
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.1 h

theorem sideDensityLaw (G : GaussianLogger (Fin A)) (ref : ℝ) (R : Measure Seed) [IsProbabilityMeasure R]
    (z : Fin A → V) :
    densityLaw (c.side G n ref R).reference ((c.side G n ref R).likelihood z) =
      R.prod (modelLog G (fun i => ref + c.effective i (z i)) n) := by
  rw [likelihoodEq]
  change (R.prod (modelLog G (c.physicalBase ref) n)).withDensity
      (fun x => ENNReal.ofReal (relativeLogRatio (c.physicalBase ref) (fun i => c.delta i (z i)) x.2)) = _
  rw [← prod_withDensity_right (relativeLogRatioMeasurable (c.physicalBase ref) (fun i => c.delta i (z i))).ennreal_ofReal]
  change R.prod (densityLaw (modelLog G (c.physicalBase ref) n) (relativeLogRatio _ _)) = _
  rw [relativeDensityLaw]
  congr 2
  funext i
  simp [physicalBase,delta]

omit [Fintype V] in
theorem priorSupported (h : ∀ i v, 0 ≤ c.prior i v) (z : Fin A → V)
    (hz : 0 < productWeight c.prior z) : ∀ i, 0 < c.prior i (z i) := by
  intro i
  by_contra hi
  have hz0 : c.prior i (z i) = 0 := le_antisymm (le_of_not_gt hi) (h i (z i))
  unfold productWeight at hz
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz0] at hz
  exact (lt_irrefl _ hz)

theorem conditionedSupported (G : GaussianLogger (Fin A)) (ref : ℝ) (R : Measure Seed) [IsProbabilityMeasure R]
    (h : c.Inputs ref) (z : Fin A → V) (hz : 0 < (c.side G n ref R).conditionedPrior z) :
    budgetEvent c.localGap c.budget z ∧ ∀ i, 0 < c.prior i (z i) := by
  have hp := ((c.side G n ref R).budgetPositive (c.sideValid G ref R h))
  change 0 < restrictionMass (productWeight c.prior) (budgetEvent c.localGap c.budget) at hp
  change 0 < conditionMass (productWeight c.prior) (budgetEvent c.localGap c.budget) z at hz
  unfold conditionMass at hz
  split_ifs at hz with hk
  · exact ⟨hk,c.priorSupported h.nonnegative z ((div_pos_iff_of_pos_right hp).mp hz)⟩
  · exact (lt_irrefl _ hz).elim

theorem sideGapEq (G : GaussianLogger (Fin A)) (ref : ℝ) (R : Measure Seed)
    (h : c.Inputs ref) (z : Fin A → V) (hz : ∀ i, 0 < c.prior i (z i)) (i : Fin A) :
    (c.side G n ref R).gap i z = c.nominal - c.location i (z i) := by
  by_cases hi : i ∈ c.variableArms
  · simp [Side.gap,side,hi,localGap,hz i]
  · simp [Side.gap,side,hi,fixedGap,h.deterministic i hi (z i) (hz i)]

theorem sideActualSupported (G : GaussianLogger (Fin A)) (ref : ℝ) (R : Measure Seed) [IsProbabilityMeasure R]
    (h : c.Inputs ref) (z : Fin A → V) (hz : 0 < (c.side G n ref R).conditionedPrior z) :
    densityLaw (c.side G n ref R).reference ((c.side G n ref R).likelihood z) =
      R.prod (modelLog G (fun i => (ref+c.nominal) - (c.side G n ref R).gap i z) n) := by
  rw [sideDensityLaw]
  congr 2
  funext i
  have hp := (c.conditionedSupported G ref R h z hz).2
  rw [effectiveSupported _ _ h i (z i) (hp i), sideGapEq _ _ _ _ h z hp i]
  ring

end Candidate
end
end FrontierRL.Offline.ApplyBayes
namespace FrontierRL.Offline.ApplyBayes

open MeasureTheory Finset Set
open scoped BigOperators
open Hard Transfer PosteriorBridge FullLaw LogEvent BayesRisk Telescope

noncomputable section

variable {A n : ℕ} {V Seed X Y : Type} [Fintype V] [MeasurableSpace Seed]

theorem conditionMassCongrSupported {B : Type*} [Fintype B] (mass : B → ℝ) (g h : B → Prop)
    [DecidablePred g] [DecidablePred h] (hm : ∀ x, 0 ≤ mass x) (hEq : ∀ x, 0 < mass x → (g x ↔ h x)) :
    conditionMass mass g = conditionMass mass h := by
  have hR : restrictionMass mass g = restrictionMass mass h := by
    unfold restrictionMass expectation
    apply Finset.sum_congr rfl
    intro x _
    dsimp only
    by_cases hx : 0 < mass x
    · rw [if_congr (hEq x hx) rfl rfl]
    · simp [le_antisymm (le_of_not_gt hx) (hm x)]
  funext x
  unfold conditionMass
  rw [hR]
  by_cases hx : 0 < mass x
  · rw [if_congr (hEq x hx) rfl rfl]
  · simp [le_antisymm (le_of_not_gt hx) (hm x)]

theorem conditionMassReindex {B C : Type*} [Fintype B] [Fintype C]
    (e : B ≃ C) (mass : C → ℝ) (g : B → Prop) (h : C → Prop)
    [DecidablePred g] [DecidablePred h] (hEq : ∀ x, g x ↔ h (e x)) (x : B) :
    conditionMass (mass ∘ e) g x = conditionMass mass h (e x) := by
  have hR : restrictionMass (mass ∘ e) g = restrictionMass mass h := by
    unfold restrictionMass expectation
    apply Fintype.sum_equiv e
    intro z
    dsimp only [Function.comp_apply]
    rw [if_congr (hEq z) rfl rfl]
  unfold conditionMass
  rw [hR,if_congr (hEq x) rfl rfl]
  rfl

def centeredPriorLaw (c : Candidate A V) (G : GaussianLogger (Fin A)) (n : ℕ) :
    Measure (RawLog A n) :=
  finiteMeasureMixture (conditionMass (productWeight c.prior) (budgetEvent c.localGap c.budget))
    (fun z => modelLog G (fun i => c.location i (z i)) n)

def physicalLaw (ref : ℝ) (law : Measure (RawLog A n)) : Measure (RawLog A n) :=
  law.map (mapSampleLog (translateDraw (fun _ : Fin A => ref)) n)

theorem physicalLawProbability (ref : ℝ) (law : Measure (RawLog A n)) [IsProbabilityMeasure law] :
    IsProbabilityMeasure (physicalLaw ref law) :=
  Measure.isProbabilityMeasure_map (mapSampleLogMeasurable _ (translateDrawMeasurable _ measurable_const) n).aemeasurable

theorem physicalLawModel (G : GaussianLogger (Fin A)) (ref : ℝ) (u : Fin A → ℝ) :
    physicalLaw ref (modelLog G u n) = modelLog G (fun i => ref+u i) n := translatedModelLog G _ u n

theorem seedPhysicalMixture {B : Type*} [Fintype B] (G : GaussianLogger (Fin A)) (ref : ℝ)
    (R : Measure Seed) [IsProbabilityMeasure R] (mass : B → ℝ) (loc : B → Fin A → ℝ) :
    R.prod (physicalLaw ref (finiteMeasureMixture mass (fun b => modelLog G (loc b) n))) =
      ∑ b, ENNReal.ofReal (mass b) • R.prod (modelLog G (fun i => ref+loc b i) n) := by
  unfold physicalLaw finiteMeasureMixture
  rw [← Measure.sum_fintype, Measure.map_sum
    (mapSampleLogMeasurable _ (translateDrawMeasurable _ measurable_const) n).aemeasurable]
  simp_rw [Measure.map_smul]
  have hpoint (b : B) : (modelLog G (loc b) n).map (mapSampleLog (translateDraw (fun _ : Fin A => ref)) n) =
      modelLog G (fun i => ref + loc b i) n := physicalLawModel G ref (loc b)
  simp_rw [hpoint]
  rw [Measure.prod_sum_right, Measure.sum_fintype]
  simp_rw [Measure.prod_smul_right]

namespace Candidate

variable (c : Candidate A V)

theorem sideLawEq (G : GaussianLogger (Fin A)) (ref : ℝ) (R : Measure Seed) [IsProbabilityMeasure R]
    (h : c.Inputs ref) :
    (c.side G n ref R).dataLaw = R.prod (physicalLaw ref (centeredPriorLaw c G n)) := by
  have hValid := c.sideValid (n := n) G ref R h
  rw [Side.dataLawEqMixture _ hValid, centeredPriorLaw, seedPhysicalMixture]
  apply Finset.sum_congr rfl
  intro z _
  rw [c.sideDensityLaw G ref R z]
  change ENNReal.ofReal ((c.side G n ref R).conditionedPrior z) • _ =
      ENNReal.ofReal ((c.side G n ref R).conditionedPrior z) • _
  by_cases hz : 0 < (c.side G n ref R).conditionedPrior z
  · have hp := (c.conditionedSupported G ref R h z hz).2
    congr 3
    funext i
    rw [c.effectiveSupported ref h i (z i) (hp i)]
  · have hz0 := le_antisymm (le_of_not_gt hz) ((Side.conditionedPriorNormalized _ hValid).1 z)
    simp [hz0]

-- This is a supported-state criterion because impossible atoms were cleaned
-- before building the posterior factors.
theorem centeredPriorLawEq {B : Type*} [Fintype B] (G : GaussianLogger (Fin A))
    (e : B ≃ (Fin A → V)) (mass : B → ℝ) (keep : B → Prop) [DecidablePred keep] (loc : B → Fin A → ℝ)
    (hm : ∀ z, mass z = productWeight c.prior (e z)) (hpos : ∀ i v, 0 ≤ c.prior i v)
    (hkeep : ∀ z, 0 < mass z → (keep z ↔ budgetEvent c.localGap c.budget (e z)))
    (hloc : ∀ z, loc z = fun i => c.location i (e z i)) :
    centeredPriorLaw c G n = finiteMeasureMixture (conditionMass mass keep) (fun z => modelLog G (loc z) n) := by
  unfold centeredPriorLaw finiteMeasureMixture
  symm
  apply Fintype.sum_equiv e
  intro z
  have hmass : mass = productWeight c.prior ∘ e := funext hm
  have hCond : conditionMass mass keep = conditionMass mass (fun z => budgetEvent c.localGap c.budget (e z)) :=
    conditionMassCongrSupported mass keep _ (fun z => hm z ▸ productWeight_nonneg c.prior hpos (e z)) hkeep
  have hRe := conditionMassReindex e (productWeight c.prior) (fun z => budgetEvent c.localGap c.budget (e z))
    (budgetEvent c.localGap c.budget) (fun _ => Iff.rfl) z
  rw [hCond,hmass,hRe]
  dsimp only
  rw [hloc]

theorem sideNominal (G : GaussianLogger (Fin A)) (ref : ℝ) (R : Measure Seed) [IsProbabilityMeasure R]
    (K : ℕ) (h : c.Inputs ref)
    (hKeep : ∀ z, (∀ i, 0 < c.prior i (z i)) → budgetEvent c.localGap c.budget z →
      nominalBadCount c.nominal (fun i => c.location i (z i)) ≤ K) :
    WorstCase.NominalSide G K n (ref+c.nominal) R (c.side G n ref R) := by
  constructor
  · exact h.nominalBounds.1
  · exact h.nominalBounds.2
  · intro z hz i
    have hp := (c.conditionedSupported G ref R h z hz).2
    rw [c.sideGapEq G ref R h z hp i]
    have hs := h.support i (z i) (hp i)
    constructor <;> linarith
  · intro z hz
    obtain ⟨hk,hp⟩ := c.conditionedSupported G ref R h z hz
    have hx := hKeep z hp hk
    have hcount : (badArms (fun i => (c.side G n ref R).gap i z)).card =
        nominalBadCount c.nominal (fun i => c.location i (z i)) := by
      unfold badArms nominalBadCount
      simp_rw [c.sideGapEq G ref R h z hp, sub_pos]
      rw [← Finset.sum_filter]
      simp
    rwa [hcount]
  · exact c.sideActualSupported G ref R h

end Candidate

theorem sampleLogTranslateTwice (u v : Fin A → ℝ) (data : RawLog A n) :
    mapSampleLog (translateDraw u) n (mapSampleLog (translateDraw v) n data) =
      mapSampleLog (translateDraw (fun i => v i + u i)) n data := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (translateDraw u (translateDraw v data.1), mapSampleLog (translateDraw u) n
      (mapSampleLog (translateDraw v) n data.2)) = _
    rw [ih]
    rcases data with ⟨⟨i,y⟩,rest⟩
    simp [mapSampleLog,translateDraw,add_assoc]

omit [Fintype V] in
theorem actualAtomTranslated (base : Fin A → ℝ) (delta : Fin A → V → ℝ) (ref : ℝ)
    (data : RawLog A n) (i : Fin A) (v : V) :
    actualAtomLikelihood (fun j => ref + base j) delta data i v =
      actualAtomLikelihood base delta (mapSampleLog (translateDraw (fun _ : Fin A => -ref)) n data) i v := by
  unfold actualAtomLikelihood
  rw [sampleLogTranslateTwice]
  have hEq : (fun j => -(ref + base j)) = (fun j => -ref + -base j) := by
    funext j
    ring
  rw [hEq]

theorem atomLikelihoodCongr {V : Type*} (base : Fin A → ℝ) (loc loc' : Fin A → V → ℝ)
    (data : RawLog A n) (i : Fin A) (v : V) (h : loc i v = loc' i v) :
    actualAtomLikelihood base loc data i v = actualAtomLikelihood base loc' data i v := by
  unfold actualAtomLikelihood atomLikelihood
  rw [h]

namespace Candidate

variable (c : Candidate A V)

theorem goodSideLikelihood (G : GaussianLogger (Fin A)) (ref : ℝ) (R : Measure Seed)
    (active : Finset (Fin A)) (w : Fin A → ℝ) (L : ℝ) (h : c.Inputs ref)
    (hL : 5 ≤ L) (hw : ∀ i ∈ active, 1 ≤ w i) (hz : ∀ i ∈ active, (n : ℝ)*G.p i ≤ 2*w i^2)
    (hSubset : c.variableArms ⊆ active) (hbase : ∀ i ∈ c.variableArms, c.base i = 0)
    (hSupport : ∀ i ∈ active, ∀ v, 0 < c.prior i v → |c.location i v| ≤ moderateRadius (w i) L)
    (x : Seed × RawLog A n)
    (hx : x.2 ∈ translatedGood (fun _ : Fin A => ref) (rawGood G active w L)) :
    (c.side G n ref R).goodLikelihood x := by
  intro i v
  change (1/3:ℝ) ≤ actualAtomLikelihood (c.physicalBase ref) c.delta x.2 i v ∧
    actualAtomLikelihood (c.physicalBase ref) c.delta x.2 i v ≤ 3
  by_cases hv : i ∈ c.variableArms ∧ 0 < c.prior i v
  · have hRaw := rawGoodLikelihoodBounds G active c.variableArms w c.base L c.prior c.delta
      (mapSampleLog (translateDraw (fun _ : Fin A => -ref)) n x.2) hL hw hz hSubset hbase
      (fun j hj b hb => by
        rw [delta, c.effectiveSupported ref h j b hb,hbase j hj,sub_zero]
        exact hSupport j (hSubset hj) b hb) hx i hv.1 v hv.2
    change (1/3:ℝ) ≤ actualAtomLikelihood (fun j => ref + c.base j) c.delta x.2 i v ∧
      actualAtomLikelihood (fun j => ref + c.base j) c.delta x.2 i v ≤ 3
    rw [actualAtomTranslated]
    exact hRaw
  · rw [c.atomUnitWhenZero i v ref x.2 (c.deltaZero i v hv)]
    norm_num

end Candidate

theorem seedPhysicalTV (R : Measure Seed) [IsProbabilityMeasure R] (ref : ℝ)
    (P Q : Measure (RawLog A n)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (d : ℝ) (htv : Weak.eventDistance P Q d) :
    Weak.eventDistance (R.prod (physicalLaw ref P)) (R.prod (physicalLaw ref Q)) d := by
  letI := physicalLawProbability ref P
  letI := physicalLawProbability ref Q
  exact eventDistanceProductSeed R _ _ d (Weak.eventDistanceMap P Q _ d
    (mapSampleLogMeasurable _ (translateDrawMeasurable _ measurable_const) n) htv)

theorem seedPhysicalGoodFailure (R : Measure Seed) [IsProbabilityMeasure R] (ref : ℝ)
    (P : Measure (RawLog A n)) [IsProbabilityMeasure P] (good : Set (RawLog A n)) (hg : MeasurableSet good) :
    (R.prod (physicalLaw ref P)).real (Prod.snd ⁻¹' translatedGood (fun _ : Fin A => ref) good)ᶜ = P.real goodᶜ := by
  letI := physicalLawProbability ref P
  rw [seedGoodFailure]
  exact translatedGoodFailure P _ good hg

end
end FrontierRL.Offline.ApplyBayes
namespace FrontierRL.Offline.HardInstance

open MeasureTheory Finset Set
open scoped BigOperators
open Hard Transfer PosteriorBridge FullLaw LogEvent BayesRisk HardInstance ApplyBayes ModerateBridge Telescope

noncomputable section

variable {A n K : ℕ} {p : Fin A → ℝ} {t : ℝ} {Seed : Type} [MeasurableSpace Seed]

local notation "H" => Dyadic.saturatedArms n p t
local notation "M" => Dyadic.moderateArms n p t
local notation "U" => Dyadic.weakArms n p t
local notation "ρ" => nominalShift t (logScale A n)
local notation "V" => HardInstance.Instance.Atom (A := A) (n := n)

theorem expectationCongrSupported {B : Type*} [Fintype B] (mass f g : B → ℝ)
    (hn : ∀ b, 0 ≤ mass b) (h : ∀ b, 0 < mass b → f b = g b) :
    expectation mass f = expectation mass g := by
  unfold expectation
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : 0 < mass b
  · rw [h b hb]
  · simp [le_antisymm (le_of_not_gt hb) (hn b)]

namespace Instance

variable (x : HardInstance.Instance n K p t)

def zeroCandidate : Candidate A (V × Bool) where
  prior := x.zeroPrior
  location := x.zeroLocalLocation
  variableArms := M ∪ U
  base _ := 0
  nominal := 0
  budget := K

def oneCandidate : Candidate A V where
  prior := x.second
  location := x.oneLocalLocation
  variableArms := M
  base i := if i ∈ U then ρ else 0
  nominal := ρ
  budget := max 1 (K-(H).card)

theorem zeroDeterministic (i : Fin A) (hi : i ∉ M ∪ U) (v : V × Bool) :
    x.zeroLocalLocation i v = 0 := by
  have hM : i ∉ M := fun hm => hi (Finset.mem_union_left _ hm)
  have hU : i ∉ U := fun hu => hi (Finset.mem_union_right _ hu)
  simp [HardInstance.Instance.zeroLocalLocation,pairedLocation,x.locationCommon i hM,Weak.negativeShift,amplitude,hU]

theorem zeroLocalGapEq (i : Fin A) (v : V × Bool) (hv : 0 < x.zeroPrior i v) :
    x.zeroCandidate.localGap i v = x.zeroGap i v := by
  by_cases hi : i ∈ M ∪ U
  · have hloc := x.zeroSupportedNominal i v hv
    simp [zeroCandidate,Candidate.localGap,hi,hv,HardInstance.Instance.zeroGap,clippedGap,max_eq_right (neg_nonneg.mpr hloc)]
  · simp [zeroCandidate,Candidate.localGap,hi,HardInstance.Instance.zeroGap,clippedGap,x.zeroDeterministic i hi v]

theorem oneLocalGapEq (i : Fin A) (v : V) (hv : 0 < x.second i v) :
    x.oneCandidate.localGap i v = x.randomOneGap i v := by
  by_cases hi : i ∈ M
  · have hloc := x.oneNominal i v
    simp [oneCandidate,Candidate.localGap,hi,hv,HardInstance.Instance.randomOneGap,
      HardInstance.Instance.oneGap,clippedGap,max_eq_right (sub_nonneg.mpr hloc)]
  · simp [oneCandidate,Candidate.localGap,hi,HardInstance.Instance.randomOneGap]

theorem zeroInputs : x.zeroCandidate.Inputs (1/2) := by
  constructor
  · exact x.zeroPriorNormalized.1
  · exact x.zeroPriorNormalized.2
  · intro i hi v _
    exact x.zeroDeterministic i hi v
  · intro i v hv
    have hs := abs_le.mp (x.zeroSupport i v)
    have hRadius := (x.geometry.radiusBounds i).2.1
    exact ⟨by change 0 ≤ 1/2 + x.zeroLocalLocation i v; linarith, x.zeroSupportedNominal i v hv⟩
  · intro i _
    norm_num [zeroCandidate]
  · norm_num [zeroCandidate]
  · exact x.geometry.budget.1
  · have hEq (i : Fin A) : expectation (x.zeroPrior i) (fun v => positiveLabel (x.zeroCandidate.localGap i v)) =
        expectation (x.zeroPrior i) (fun v => positiveLabel (x.zeroGap i v)) :=
      expectationCongrSupported _ _ _ (x.zeroPriorNormalized.1 i) (fun v hv => by rw [x.zeroLocalGapEq i v hv])
    change ∑ i, expectation (x.zeroPrior i) (fun v => positiveLabel (x.zeroCandidate.localGap i v)) ≤ (1/500:ℝ)*K
    simp_rw [hEq]
    linarith [x.zeroLabelBudget]

theorem oneInputs : x.oneCandidate.Inputs (1/2) := by
  constructor
  · exact fun i v => (x.normalizedPriors.1 i v).2
  · exact fun i => (x.normalizedPriors.2 i).2
  · intro i hi v _
    simp [oneCandidate,HardInstance.Instance.oneLocalLocation,x.locationCommon i hi]
  · intro i v _
    have hs := abs_le.mp (x.oneSupport i v)
    have hRadius := (x.geometry.radiusBounds i).2.1
    exact ⟨by change 0 ≤ 1/2+x.oneLocalLocation i v; linarith, x.oneNominal i v⟩
  · intro i _
    have hpos := x.geometry.nominalBounds.1
    change 0 ≤ 1/2+(if i ∈ U then ρ else 0) ∧ (if i ∈ U then ρ else 0) ≤ ρ
    split_ifs <;> constructor <;> linarith
  · change 0 < 1/2+ρ ∧ 1/2+ρ ≤ 1
    constructor <;> linarith [x.geometry.nominalBounds.1,x.geometry.nominalBounds.2]
  · change 0 < max 1 (K-(H).card)
    omega
  · have hEq (i : Fin A) : expectation (x.second i) (fun v => positiveLabel (x.oneCandidate.localGap i v)) =
        expectation (x.second i) (fun v => positiveLabel (x.randomOneGap i v)) :=
      expectationCongrSupported _ _ _ (fun v => (x.normalizedPriors.1 i v).2) (fun v hv => by rw [x.oneLocalGapEq i v hv])
    change ∑ i, expectation (x.second i) (fun v => positiveLabel (x.oneCandidate.localGap i v)) ≤ (1/500:ℝ)*(max 1 (K-(H).card):ℕ)
    simp_rw [hEq]
    have h₀ : (0:ℝ) ≤ (K-(H).card:ℕ) := by positivity
    have h₁ : ((K-(H).card:ℕ):ℝ) = (K:ℝ)-((H).card:ℝ) := Nat.cast_sub x.geometry.hLeK
    have h₂ : ((K-(H).card:ℕ):ℝ) ≤ (max 1 (K-(H).card):ℕ) := by exact_mod_cast le_max_right 1 (K-(H).card)
    linarith [x.oneLabelBudget]

theorem zeroBudgetEq (z : Fin A → V × Bool) (hz : ∀ i, 0 < x.zeroPrior i (z i)) :
    budgetEvent x.zeroCandidate.localGap x.zeroCandidate.budget z ↔
      nominalBadCount 0 (fun i => x.zeroLocalLocation i (z i)) ≤ K := by
  unfold budgetEvent badCount coordinateGap
  have hEq : ∀ i, x.zeroCandidate.localGap i (z i) = x.zeroGap i (z i) := fun i => x.zeroLocalGapEq i (z i) (hz i)
  simp_rw [hEq]
  rw [nominalBadCountGap]
  rfl

theorem oneBudgetEq (z : Fin A → V) (hz : ∀ i, 0 < x.second i (z i)) :
    budgetEvent x.oneCandidate.localGap x.oneCandidate.budget z ↔ oneKeep x.location U ρ K z := by
  have hEq : badCount (coordinateGap x.oneCandidate.localGap) z = badCount (coordinateGap x.randomOneGap) z := by
    unfold badCount coordinateGap
    apply Finset.sum_congr rfl
    intro i _
    rw [x.oneLocalGapEq i (z i) (hz i)]
  rw [x.oneKeepIff]
  unfold budgetEvent
  rw [hEq]
  change _ ≤ max 1 (K-(H).card) ↔ _
  by_cases hb : 0 < K-(H).card
  · rw [max_eq_right (by omega : 1 ≤ K-(H).card)]
  · have hEmpty : M = ∅ := x.geometry.moderateEmpty (by omega)
    have hZero : badCount (coordinateGap x.randomOneGap) z = 0 := by
      simp [badCount,coordinateGap,HardInstance.Instance.randomOneGap,hEmpty]
    simp [hZero]

theorem zeroLawEq (G : GaussianLogger (Fin A)) :
    centeredPriorLaw x.zeroCandidate G n = conditionedZeroLaw G x.first x.location (chance n p t) (amplitude n p t) K n := by
  unfold conditionedZeroLaw
  apply x.zeroCandidate.centeredPriorLawEq G pairedLatentEquiv _ _ _
  · exact zeroMassProduct _ _
  · exact x.zeroPriorNormalized.1
  · intro z hz
    have hp := x.zeroCandidate.priorSupported x.zeroPriorNormalized.1 (pairedLatentEquiv z)
      ((zeroMassProduct _ _ z) ▸ hz)
    exact (x.zeroBudgetEq (pairedLatentEquiv z) hp).symm
  · intro z
    rfl

theorem oneLawEq (G : GaussianLogger (Fin A)) :
    centeredPriorLaw x.oneCandidate G n = conditionedOneLaw G x.second x.location U ρ K n := by
  unfold conditionedOneLaw
  refine x.oneCandidate.centeredPriorLawEq G (Equiv.refl _) _ _ _ (fun _ => rfl)
    (fun i v => (x.normalizedPriors.1 i v).2) ?_ (fun _ => rfl)
  intro z hz
  exact (x.oneBudgetEq z (x.oneCandidate.priorSupported (fun i v => (x.normalizedPriors.1 i v).2) z hz)).symm

theorem zeroNominalSide (G : GaussianLogger (Fin A)) (R : Measure Seed) [IsProbabilityMeasure R] :
    WorstCase.NominalSide G K n (1/2) R (x.zeroCandidate.side G n (1/2) R) := by
  have h := x.zeroCandidate.sideNominal (n := n) G (1/2) R K x.zeroInputs
    (fun z hp hk => (x.zeroBudgetEq z hp).mp hk)
  simpa only [zeroCandidate,add_zero] using h

theorem oneNominalSide (G : GaussianLogger (Fin A)) (R : Measure Seed) [IsProbabilityMeasure R] :
    WorstCase.NominalSide G K n (1/2+ρ) R (x.oneCandidate.side G n (1/2) R) :=
  x.oneCandidate.sideNominal G (1/2) R K x.oneInputs
    (fun z hp hk => (x.oneBudgetEq z hp).mp hk)

theorem zeroTarget (G : GaussianLogger (Fin A)) (R : Measure Seed) (i : Fin A) (hi : i ∈ U) :
    (x.zeroCandidate.side G n (1/2) R).targetGap ρ i := by
  have hmem : i ∈ M ∪ U := Finset.mem_union_right _ hi
  have hEq := expectationCongrSupported (x.zeroPrior i) (x.zeroCandidate.localGap i) (x.zeroGap i)
    (x.zeroPriorNormalized.1 i) (fun v hv => x.zeroLocalGapEq i v hv)
  unfold Side.targetGap Candidate.side
  dsimp only
  have hmem' : i ∈ x.zeroCandidate.variableArms := hmem
  rw [if_pos hmem']
  change ρ ≤ expectation (x.zeroPrior i) (x.zeroCandidate.localGap i)
  rw [hEq,x.zeroWeakGap i hi]

theorem oneTarget (G : GaussianLogger (Fin A)) (R : Measure Seed) (i : Fin A) (hi : i ∉ U) :
    (x.oneCandidate.side G n (1/2) R).targetGap ρ i := by
  by_cases hm : i ∈ M
  · have hEq := expectationCongrSupported (x.second i) (x.oneCandidate.localGap i) (x.oneGap i)
      (fun v => (x.normalizedPriors.1 i v).2) (fun v hv => by
        rw [x.oneLocalGapEq i v hv]
        simp [HardInstance.Instance.randomOneGap,hm])
    have htarget := x.oneModerateGap i hm
    unfold Side.targetGap Candidate.side
    dsimp only
    have hm' : i ∈ x.oneCandidate.variableArms := hm
    rw [if_pos hm']
    change ρ ≤ expectation (x.second i) (x.oneCandidate.localGap i)
    rwa [hEq]
  · simp [Side.targetGap,Candidate.side,oneCandidate,Candidate.fixedGap,hm,hi]
    linarith [x.geometry.nominalBounds.1]

end Instance
end
end FrontierRL.Offline.HardInstance
namespace FrontierRL.Offline.HardInstance.Instance

open MeasureTheory Finset Set
open scoped BigOperators
open Hard Transfer PosteriorBridge FullLaw LogEvent BayesRisk HardInstance ApplyBayes ModerateBridge Telescope

noncomputable section

variable {A n K : ℕ} {p : Fin A → ℝ} {t : ℝ} {Seed : Type} [MeasurableSpace Seed]

local notation "H" => Dyadic.saturatedArms n p t
local notation "M" => Dyadic.moderateArms n p t
local notation "U" => Dyadic.weakArms n p t
local notation "ρ" => nominalShift t (logScale A n)
local notation "V" => HardInstance.Instance.Atom (A := A) (n := n)

-- The constructed instance, not arbitrary side hypotheses, supplies the two
-- conditioned priors, actual Gaussian data laws, target gaps and good events.
theorem gaussianLowerOfInstance (x : HardInstance.Instance n K p t) (G : GaussianLogger (Fin A))
    (hp : G.p = p) (R : Measure Seed) [IsProbabilityMeasure R]
    (choose : Seed × RawLog A n → Fin A) (hchoose : Measurable choose) :
    ρ/40 ≤ WorstCase.gaussianWorst G K n R choose := by
  let C₀ := x.zeroCandidate
  let C₁ := x.oneCandidate
  let s₀ := C₀.side G n (1/2) R
  let s₁ := C₁.side G n (1/2) R
  let law₀ := conditionedZeroLaw G x.first x.location (chance n p t) (amplitude n p t) K n
  let law₁ := conditionedOneLaw G x.second x.location U ρ K n
  let L := logScale A n
  let w := Dyadic.armWeight n p
  let active := M ∪ U
  let good := rawGood (n := n) G active w L
  let seedGood : Set (Seed × RawLog A n) := Prod.snd ⁻¹' translatedGood (fun _ : Fin A => 1/2) good
  have hvalid₀ := C₀.sideValid (n := n) G (1/2) R x.zeroInputs
  have hvalid₁ := C₁.sideValid (n := n) G (1/2) R x.oneInputs
  have hLaw₀ : s₀.dataLaw = R.prod (physicalLaw (1/2) law₀) := by
    rw [show s₀.dataLaw = R.prod (physicalLaw (1/2) (centeredPriorLaw C₀ G n)) from C₀.sideLawEq G (1/2) R x.zeroInputs]
    rw [x.zeroLawEq]
  have hLaw₁ : s₁.dataLaw = R.prod (physicalLaw (1/2) law₁) := by
    rw [show s₁.dataLaw = R.prod (physicalLaw (1/2) (centeredPriorLaw C₁ G n)) from C₁.sideLawEq G (1/2) R x.oneInputs]
    rw [x.oneLawEq]
  have hGood : MeasurableSet good ∧ IsProbabilityMeasure law₀ ∧ IsProbabilityMeasure law₁ ∧
      law₀.real goodᶜ ≤ 1/100 ∧ law₁.real goodᶜ ≤ 1/100 ∧ 99/100 ≤ law₀.real good ∧ 99/100 ≤ law₁.real good :=
    checkedConditionedGoodEvent G x.first x.second x.location (chance n p t) (amplitude n p t) w U active ρ L K
      x.geometry.size x.geometry.samples rfl x.normalizedPriors.1 x.normalizedPriors.2
      (fun i => (x.geometry.weakParameters i).1) (by linarith [x.zeroReject]) (by linarith [x.oneReject])
      (fun i _ v _ => x.zeroSupport i v) (fun i _ v _ => x.oneSupport i v)
  letI : IsProbabilityMeasure law₀ := hGood.2.1
  letI : IsProbabilityMeasure law₁ := hGood.2.2.1
  have hSeedMeas : MeasurableSet seedGood := (translatedGoodMeasurable _ good hGood.1).preimage measurable_snd
  have hFail₀ : s₀.dataLaw.real seedGoodᶜ ≤ 1/100 := by
    rw [hLaw₀]
    exact (seedPhysicalGoodFailure R (1/2) law₀ good hGood.1).trans_le hGood.2.2.2.1
  have hFail₁ : s₁.dataLaw.real seedGoodᶜ ≤ 1/100 := by
    rw [hLaw₁]
    exact (seedPhysicalGoodFailure R (1/2) law₁ good hGood.1).trans_le hGood.2.2.2.2.1
  have hTV : Weak.eventDistance s₀.dataLaw s₁.dataLaw (1/10) := by
    rw [hLaw₀,hLaw₁]
    exact seedPhysicalTV R (1/2) law₀ law₁ _ (x.conditionedTV G hp)
  have hw : ∀ i ∈ active, 1 ≤ w i := fun i _ => (x.geometry.weighted i).1
  have hz : ∀ i ∈ active, (n:ℝ)*G.p i ≤ 2*w i^2 := by
    intro i _
    rw [hp]
    exact (x.geometry.weighted i).2
  have hLike₀ : ∀ data ∈ seedGood, s₀.goodLikelihood data := by
    intro data hd
    exact C₀.goodSideLikelihood G (1/2) R active w L x.zeroInputs x.geometry.logLower hw hz
      (fun _ hi => hi) (fun _ _ => rfl) (fun i _ v _ => x.zeroSupport i v) data hd
  have hLike₁ : ∀ data ∈ seedGood, s₁.goodLikelihood data := by
    intro data hd
    refine C₁.goodSideLikelihood G (1/2) R active w L x.oneInputs x.geometry.logLower hw hz
      (fun i hi => Finset.mem_union_left _ hi) ?_ (fun i _ v _ => x.oneSupport i v) data hd
    intro i hi
    have hU : i ∉ U := fun hu => Finset.disjoint_left.mp (Dyadic.classDisjoint n p t).2.2 hi hu
    simp [C₁,oneCandidate,hU]
  exact WorstCase.bayesToGaussianWorst G K n (1/2) (1/2+ρ) ρ R s₀ s₁ choose
    (U : Set (Fin A)) seedGood seedGood hvalid₀ hvalid₁
    (x.zeroNominalSide G R) (x.oneNominalSide G R) x.geometry.nominalBounds.1
    (x.geometry.nominalBounds.2.trans (by norm_num)) x.geometry.samples
    (by simpa using x.geometry.budget.2) hchoose (by exact MeasurableSet.of_discrete) hSeedMeas hSeedMeas
    (fun i hi => x.zeroTarget G R i hi) (fun i hi => x.oneTarget G R i hi)
    hLike₀ hLike₁ hFail₀ hFail₁ hTV

theorem checkedGaussianLowerAtFeasibleScale (G : GaussianLogger (Fin A)) (t : ℝ)
    (g : Geometry n K G.p t) (R : Measure Seed) [IsProbabilityMeasure R]
    (choose : Seed × RawLog A n → Fin A) (hchoose : Measurable choose) :
    nominalShift t (logScale A n)/40 ≤ WorstCase.gaussianWorst G K n R choose := by
  obtain ⟨x⟩ := instance_exists g
  exact gaussianLowerOfInstance x G rfl R choose hchoose

end
end FrontierRL.Offline.HardInstance.Instance
namespace FrontierRL.Offline.WorstCase

open MeasureTheory Transfer

noncomputable section

-- All prior assumptions have been discharged at a feasible scale by
-- HardInstance.Instance.checkedGaussianLowerAtFeasibleScale.
theorem checkedFrequentistMinimaxLower (A n K : ℕ) (p : Fin A → ℝ)
    (hA : 2 ≤ A) (hn : 1 ≤ n) (hK : 1 ≤ K) (hKlt : K < A)
    (hp : ∀ i, 0 < p i) (hnorm : ∑ i, p i = 1) :
    dyadicRate n K p / (400000000000 * logSize (Fin A) n ^ 3) ≤ minimaxRisk p K n := by
  obtain ⟨G,hG⟩ := checkedGaussianLoggerExists p (fun i => (hp i).le) hnorm
  have hpG : ∀ i, 0 < G.p i := by simpa [hG] using hp
  have hA' : 2 ≤ Fintype.card (Fin A) := by simpa using hA
  have hKlt' : K < Fintype.card (Fin A) := by simpa using hKlt
  let fallback : Fin A := ⟨0, by omega⟩
  have h := minimaxLower G K n fallback hA' hn hK hKlt' hpG
  have hScale : ∀ (S : Type) [MeasurableSpace S] (R : Measure S) [IsProbabilityMeasure R]
      (choose : S × Weak.SampleLog (Fin A × ℝ) n → Fin A),
      Measurable choose →
      ∀ t, feasibleScale n K G.p t →
        scaleRho (Fin A) n t / 40 ≤ gaussianWorst G K n R choose := by
    intro S _ R _ choose hchoose t ht
    let geometry : HardInstance.Geometry n K G.p t :=
      ⟨hA, hn, ⟨by omega,hKlt⟩, hpG, G.pNorm, ht⟩
    have hLower := HardInstance.Instance.checkedGaussianLowerAtFeasibleScale G t geometry R choose hchoose
    simpa [scaleRho, logSize, HardInstance.logScale, ModerateBridge.nominalShift] using hLower
  simpa [hG] using h hScale

end
end FrontierRL.Offline.WorstCase

namespace FrontierRL.Offline.Categorical
open MeasureTheory Finset
open scoped BigOperators
noncomputable section

variable {I X : Type} [Fintype I] [DecidableEq I]

-- Exactly the same measure as Joint.coinLaw.
def coin : Measure ℝ := volume.restrict (Set.Ioc 0 1)

instance coinProbability : IsProbabilityMeasure coin := by
  constructor
  rw [coin, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

private def label (i : I) : Fin (Fintype.card I) := Fintype.equivFin I i

private def predecessors (i : I) : Finset I := univ.filter (fun j => label j < label i)

private def before (q : X → I → ℝ) (x : X) (i : I) : ℝ :=
  ∑ j ∈ predecessors i, q x j

private def cell (q : X → I → ℝ) (x : X) (i : I) : Set ℝ :=
  Set.Ioc (before q x i) (before q x i + q x i)

-- Return the unique cell holder, or the fallback when there is no cell.
def choose (q : X → I → ℝ) (fallback : I) (z : ℝ × X) : I := by
  classical
  exact if h : ∃ i : I, z.1 ∈ cell q z.2 i then Classical.choose h else fallback

omit [DecidableEq I] in
private theorem notPredecessor (i : I) : i ∉ predecessors i := by
  simp [predecessors]

private theorem throughEq (q : X → I → ℝ) (x : X) (i : I) :
    before q x i + q x i = ∑ j ∈ insert i (predecessors i), q x j := by
  rw [Finset.sum_insert (notPredecessor i), before, add_comm]

omit [DecidableEq I] in
private theorem beforeNonneg (q : X → I → ℝ) (x : X) (i : I)
    (hq : ∀ j, 0 ≤ q x j) : 0 ≤ before q x i := by
  unfold before
  exact Finset.sum_nonneg (fun j _ => hq j)

private theorem afterLeOne (q : X → I → ℝ) (x : X) (i : I)
    (hq : ∀ j, 0 ≤ q x j) (hm : ∑ j, q x j = 1) : before q x i + q x i ≤ 1 := by
  rw [throughEq, ← hm]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hq j)

private theorem cellsOrdered (q : X → I → ℝ) (x : X) (i j : I)
    (hq : ∀ k, 0 ≤ q x k) (hij : label i < label j) : before q x i + q x i ≤ before q x j := by
  rw [throughEq, before]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    rw [Finset.mem_insert] at hk
    rw [predecessors, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hk with rfl | hk
    · exact hij
    · have hk' := (Finset.mem_filter.mp hk).2
      exact hk'.trans hij
  · intro k _ _
    exact hq k

private theorem cellsDisjoint (q : X → I → ℝ) (x : X)
    (hq : ∀ k, 0 ≤ q x k) {i j : I} (hne : i ≠ j) : Disjoint (cell q x i) (cell q x j) := by
  have hlabel : label i ≠ label j := fun h => hne ((Fintype.equivFin I).injective h)
  rcases lt_or_gt_of_ne hlabel with h | h
  · apply Set.disjoint_left.mpr
    intro u hui huj
    exact (not_lt_of_ge (hui.2.trans (cellsOrdered q x i j hq h))) huj.1
  · apply Set.disjoint_left.mpr
    intro u hui huj
    exact (not_lt_of_ge (huj.2.trans (cellsOrdered q x j i hq h))) hui.1

private theorem chooseOfCell (q : X → I → ℝ) (fallback : I) (z : ℝ × X) (i : I)
    (hq : ∀ j, 0 ≤ q z.2 j) (hi : z.1 ∈ cell q z.2 i) : choose q fallback z = i := by
  classical
  have hex : ∃ j : I, z.1 ∈ cell q z.2 j := ⟨i, hi⟩
  rw [choose, dif_pos hex]
  have hchosen := Classical.choose_spec hex
  by_contra hne
  exact Set.disjoint_left.mp (cellsDisjoint q z.2 hq hne) hchosen hi

private theorem choiceEq (q : X → I → ℝ) (fallback : I) (z : ℝ × X) (i : I)
    (hq : ∀ j, 0 ≤ q z.2 j) : choose q fallback z = i ↔
    z.1 ∈ cell q z.2 i ∨ ((¬ ∃ j : I, z.1 ∈ cell q z.2 j) ∧ fallback = i) := by
  classical
  by_cases hex : ∃ j : I, z.1 ∈ cell q z.2 j
  · rw [choose, dif_pos hex]
    constructor
    · intro he
      exact Or.inl (he ▸ Classical.choose_spec hex)
    · rintro (hi | hi)
      · have he := chooseOfCell q fallback z i hq hi
        rwa [choose, dif_pos hex] at he
      · exact False.elim (hi.1 hex)
  · rw [choose, dif_neg hex]
    constructor
    · intro h
      exact Or.inr ⟨hex, h⟩
    · rintro (hi | hi)
      · exact False.elim (hex ⟨i, hi⟩)
      · exact hi.2

variable [MeasurableSpace X] [MeasurableSpace I] [MeasurableSingletonClass I]

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
private theorem beforeMeasurable (q : X → I → ℝ) (i : I)
    (hq : ∀ j, Measurable (fun x => q x j)) : Measurable (fun x => before q x i) := by
  unfold before
  induction predecessors i using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hq j).add ih

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
private theorem cellMeasurable (q : X → I → ℝ) (i : I)
    (hq : ∀ j, Measurable (fun x => q x j)) :
    MeasurableSet {z : ℝ × X | z.1 ∈ cell q z.2 i} := by
  change MeasurableSet ({z : ℝ × X | before q z.2 i < z.1} ∩
    {z : ℝ × X | z.1 ≤ before q z.2 i + q z.2 i})
  have hbefore : Measurable (fun z : ℝ × X => before q z.2 i) :=
    (beforeMeasurable q i hq).comp measurable_snd
  exact (measurableSet_lt hbefore measurable_fst).inter
    (measurableSet_le measurable_fst (hbefore.add ((hq i).comp measurable_snd)))

omit [MeasurableSingletonClass I] in
theorem chooseMeasurable (q : X → I → ℝ) (fallback : I)
    (hq : ∀ i, Measurable (fun x => q x i)) (hn : ∀ x i, 0 ≤ q x i) :
    Measurable (choose q fallback) := by
  classical
  apply measurable_to_countable'
  intro i
  have hcell := cellMeasurable q i hq
  have hsome : MeasurableSet {z : ℝ × X | ∃ j : I, z.1 ∈ cell q z.2 j} := by
    rw [show {z : ℝ × X | ∃ j : I, z.1 ∈ cell q z.2 j} =
      ⋃ j : I, {z : ℝ × X | z.1 ∈ cell q z.2 j} by ext z; simp]
    exact MeasurableSet.iUnion (fun j => cellMeasurable q j hq)
  by_cases hif : fallback = i
  · have heq : choose q fallback ⁻¹' {i} = {z : ℝ × X | z.1 ∈ cell q z.2 i} ∪
        {z : ℝ × X | ∃ j : I, z.1 ∈ cell q z.2 j}ᶜ := by
      ext z
      change choose q fallback z = i ↔ _
      rw [choiceEq q fallback z i (hn z.2)]
      simp [hif]
    rw [heq]
    exact hcell.union hsome.compl
  · have heq : choose q fallback ⁻¹' {i} = {z : ℝ × X | z.1 ∈ cell q z.2 i} := by
      ext z
      change choose q fallback z = i ↔ _
      rw [choiceEq q fallback z i (hn z.2)]
      simp [hif]
    rw [heq]
    exact hcell

omit [MeasurableSpace X] [MeasurableSpace I] [MeasurableSingletonClass I] in
private theorem cellMass (q : X → I → ℝ) (x : X) (i : I)
    (hn : ∀ j, 0 ≤ q x j) (hm : ∑ j, q x j = 1) : coin (cell q x i) = ENNReal.ofReal (q x i) := by
  have hlo := beforeNonneg q x i hn
  have hhi := afterLeOne q x i hn hm
  have hsub : cell q x i ⊆ Set.Ioc (0 : ℝ) 1 := fun _ h => ⟨hlo.trans_lt h.1, h.2.trans hhi⟩
  rw [coin, Measure.restrict_apply (show MeasurableSet (cell q x i) from measurableSet_Ioc),
    Set.inter_eq_left.mpr hsub]
  unfold cell
  rw [Real.volume_Ioc, add_sub_cancel_left]

omit [MeasurableSpace X] [MeasurableSpace I] [MeasurableSingletonClass I] in
private theorem someCellAE (q : X → I → ℝ) (x : X)
    (hn : ∀ j, 0 ≤ q x j) (hm : ∑ j, q x j = 1) :
    ∀ᵐ u ∂coin, ∃ i : I, u ∈ cell q x i := by
  have hdis : Pairwise (fun i j => Disjoint (cell q x i) (cell q x j)) := fun _ _ hne => cellsDisjoint q x hn hne
  have hmeas : ∀ i, MeasurableSet (cell q x i) := fun _ => measurableSet_Ioc
  have hmass : coin (⋃ i : I, cell q x i) = 1 := by
    rw [measure_iUnion hdis hmeas, tsum_fintype]
    simp_rw [cellMass q x _ hn hm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hn _), hm]
    norm_num
  have hnull : coin (⋃ i : I, cell q x i)ᶜ = 0 := by
    rw [measure_compl (MeasurableSet.iUnion hmeas) (measure_ne_top coin _),
      measure_univ, hmass, tsub_self]
  rw [ae_iff]
  simpa only [← Set.mem_iUnion] using hnull

-- Singleton masses identify the categorical law with the requested q vector.
theorem chooseSingleton (q : X → I → ℝ) (fallback : I)
    (hq : ∀ i, Measurable (fun x => q x i)) (hn : ∀ x i, 0 ≤ q x i)
    (hm : ∀ x, ∑ j, q x j = 1) (x : X) (i : I) :
    Measure.map (fun u => choose q fallback (u,x)) coin {i} = ENNReal.ofReal (q x i) := by
  have hf : Measurable (fun u : ℝ => choose q fallback (u,x)) :=
    (chooseMeasurable q fallback hq hn).comp (measurable_id.prodMk measurable_const)
  rw [Measure.map_apply hf (measurableSet_singleton i)]
  calc
    coin ((fun u => choose q fallback (u,x)) ⁻¹' {i}) = coin (cell q x i) := by
      apply measure_congr
      filter_upwards [someCellAE q x (hn x) (hm x)] with u hex
      apply propext
      change choose q fallback (u,x) = i ↔ u ∈ cell q x i
      rw [choiceEq q fallback (u,x) i (hn x)]
      simp [hex]
    _ = ENNReal.ofReal (q x i) := cellMass q x i (hn x) (hm x)

theorem checkedCategoricalDraw (q : X → I → ℝ) (fallback : I)
    (hq : ∀ i, Measurable (fun x => q x i)) (hn : ∀ x i, 0 ≤ q x i)
    (hm : ∀ x, ∑ j, q x j = 1) (x : X) (mean : I → ℝ) (theta : ℝ) :
    (∫ u, theta - mean (choose q fallback (u,x)) ∂coin) =
      theta - ∑ i : I, q x i * mean i := by
  have hf : Measurable (fun u : ℝ => choose q fallback (u,x)) :=
    (chooseMeasurable q fallback hq hn).comp (measurable_id.prodMk measurable_const)
  let mu := Measure.map (fun u => choose q fallback (u,x)) coin
  haveI : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map hf.aemeasurable
  have hcost : Measurable (fun i : I => theta - mean i) := measurable_of_finite _
  calc
    (∫ u, theta - mean (choose q fallback (u,x)) ∂coin) = (∫ i, theta - mean i ∂mu) :=
      (integral_map hf.aemeasurable hcost.aestronglyMeasurable).symm
    _ = ∑ i : I, mu.real {i} • (theta - mean i) :=
      integral_fintype _ Integrable.of_finite
    _ = ∑ i : I, q x i * (theta - mean i) := by
      apply Finset.sum_congr rfl
      intro i _
      have hmass := chooseSingleton q fallback hq hn hm x i
      simp [mu, measureReal_def, hmass, ENNReal.toReal_ofReal (hn x i), smul_eq_mul]
    _ = theta - ∑ i : I, q x i * mean i := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hm x, one_mul]

end
end FrontierRL.Offline.Categorical
namespace FrontierRL.Offline.Realization

open MeasureTheory Confidence
noncomputable section

variable {A B C D A' B' : Type} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace A'] [MeasurableSpace B']

theorem productPreserving {μ : Measure A} {ν : Measure B} {μ' : Measure A'} {ν' : Measure B'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : A → A'} {g : B → B'}
    (hf : MeasurePreserving f μ μ') (hg : MeasurePreserving g ν ν') :
    MeasurePreserving (Prod.map f g) (μ.prod ν) (μ'.prod ν') := by
  refine ⟨hf.measurable.prodMap hg.measurable, ?_⟩
  rw [← Measure.map_prod_map μ ν hf.measurable hg.measurable, hf.map_eq, hg.map_eq]

theorem preservingId (μ : Measure A) : MeasurePreserving id μ μ :=
  ⟨measurable_id, Measure.map_id⟩

-- Interleave the two independent product coordinates without changing laws.
def shuffle : ((A × B) × (C × D)) → ((A × C) × (B × D)) :=
  fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))

theorem shufflePreserving (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    [IsProbabilityMeasure c] [IsProbabilityMeasure d] :
    MeasurePreserving (shuffle (A := A) (B := B) (C := C) (D := D))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h₁ := measurePreserving_prodAssoc a b (c.prod d)
  have h₂ := productPreserving (preservingId a)
    (measurePreserving_prodAssoc b c d).symm
  have h₃ := productPreserving (preservingId a)
    (productPreserving (Measure.measurePreserving_swap (μ := b) (ν := c)) (preservingId d))
  have h₄ := productPreserving (preservingId a) (measurePreserving_prodAssoc c b d)
  have h₅ := (measurePreserving_prodAssoc a c (b.prod d)).symm
  have h := h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))
  convert h using 1

-- Pair independent recursive logs record by record. The result uses the
-- confidence/upper implementation's SampleSpace type.
def zipLog : (n : ℕ) → Weak.SampleLog A n × Weak.SampleLog B n → SampleSpace (A × B) n
  | 0, _ => PUnit.unit
  | n + 1, x => ((x.1.1, x.2.1), zipLog n (x.1.2, x.2.2))

theorem zipLogMeasurable (n : ℕ) : Measurable (zipLog (A := A) (B := B) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun x : (A × Weak.SampleLog A n) × (B × Weak.SampleLog B n) =>
      ((x.1.1,x.2.1), zipLog n (x.1.2,x.2.2)))
    exact ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      (ih.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))

theorem zipLogLaw (a : Measure A) (b : Measure B)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] (n : ℕ) :
    Measure.map (zipLog n) ((Weak.sampleLogMeasure a n).prod (Weak.sampleLogMeasure b n)) =
      iidLaw (a.prod b) n := by
  induction n with
  | zero =>
    change Measure.map (fun _ : PUnit × PUnit => PUnit.unit)
      ((Measure.dirac PUnit.unit).prod (Measure.dirac PUnit.unit)) = Measure.dirac PUnit.unit
    rw [Measure.dirac_prod_dirac, Measure.map_dirac measurable_const]
  | succ n ih =>
    let am := Weak.sampleLogMeasure a n
    let bm := Weak.sampleLogMeasure b n
    have hs := shufflePreserving a am b bm
    change Measure.map (zipLog (n+1)) ((a.prod am).prod (b.prod bm)) =
      (a.prod b).prod (iidLaw (a.prod b) n)
    have heq : zipLog (A := A) (B := B) (n+1) =
        (Prod.map id (zipLog n)) ∘ shuffle := rfl
    rw [heq, ← Measure.map_map (measurable_id.prodMap (zipLogMeasurable n)) hs.measurable, hs.map_eq,
      ← Measure.map_prod_map _ _ measurable_id (zipLogMeasurable n), Measure.map_id, ih]

-- The recursion is on the front length, while the type index is tail+front.
-- That indexing makes each successor case an exact product.
def splitLog (tail : ℕ) : (front : ℕ) →
    SampleSpace A (tail + front) → SampleSpace A front × SampleSpace A tail
  | 0, x => (PUnit.unit, x)
  | front + 1, x =>
    let pair := splitLog tail front x.2
    ((x.1, pair.1), pair.2)

theorem splitLogMeasurable (tail front : ℕ) :
    Measurable (splitLog (A := A) tail front) := by
  induction front with
  | zero => exact measurable_const.prodMk measurable_id
  | succ front ih =>
    change Measurable (fun x : A × SampleSpace A (tail+front) =>
      ((x.1, (splitLog tail front x.2).1), (splitLog tail front x.2).2))
    exact (measurable_fst.prodMk (measurable_fst.comp (ih.comp measurable_snd))).prodMk
      (measurable_snd.comp (ih.comp measurable_snd))

theorem splitLogLaw (μ : Measure A) [IsProbabilityMeasure μ] (tail front : ℕ) :
    Measure.map (splitLog tail front) (iidLaw μ (tail + front)) =
      (iidLaw μ front).prod (iidLaw μ tail) := by
  induction front with
  | zero =>
    letI := iidProbability μ tail
    change Measure.map (Prod.mk PUnit.unit) (iidLaw μ tail) =
      (Measure.dirac PUnit.unit).prod (iidLaw μ tail)
    exact (Measure.dirac_prod PUnit.unit).symm
  | succ front ih =>
    let tailLaw := iidLaw μ tail
    let frontLaw := iidLaw μ front
    let oldLaw := iidLaw μ (tail+front)
    letI := iidProbability μ tail
    letI := iidProbability μ front
    letI := iidProbability μ (tail+front)
    have hAssoc := (measurePreserving_prodAssoc μ frontLaw tailLaw).symm
    change Measure.map (splitLog tail (front+1)) (μ.prod oldLaw) =
      (μ.prod frontLaw).prod tailLaw
    have heq : splitLog (A := A) tail (front+1) =
       MeasurableEquiv.prodAssoc.symm ∘ Prod.map id (splitLog tail front) := rfl
    rw [heq, ← Measure.map_map hAssoc.measurable (measurable_id.prodMap (splitLogMeasurable tail front)),
      ← Measure.map_prod_map _ _ measurable_id (splitLogMeasurable tail front), Measure.map_id, ih]
    exact hAssoc.map_eq

-- Reindex by the arithmetic identity tail+front=N, preserving the measure.
def sampleCast {m n : ℕ} (h : m = n) : SampleSpace A m → SampleSpace A n :=
  cast (congrArg (SampleSpace A) h)

theorem sampleCastMeasurable {m n : ℕ} (h : m = n) :
    Measurable (sampleCast (A := A) h) := by
  subst n
  exact measurable_id

theorem sampleCastLaw (μ : Measure A) {m n : ℕ} (h : m = n) :
    Measure.map (sampleCast h) (iidLaw μ m) = iidLaw μ n := by
  subst n
  exact Measure.map_id

def studySplit (N : ℕ) : SampleSpace A N →
    (SampleSpace A (N/2) × SampleSpace A (N-N/2)) :=
  splitLog (N-N/2) (N/2) ∘ sampleCast (Nat.sub_add_cancel (Nat.div_le_self N 2)).symm

theorem studySplitMeasurable (N : ℕ) : Measurable (studySplit (A := A) N) :=
  (splitLogMeasurable (N-N/2) (N/2)).comp (sampleCastMeasurable _)

theorem studySplitLaw (μ : Measure A) [IsProbabilityMeasure μ] (N : ℕ) :
    Measure.map (studySplit N) (iidLaw μ N) =
      (iidLaw μ (N/2)).prod (iidLaw μ (N-N/2)) := by
  unfold studySplit
  rw [← Measure.map_map (splitLogMeasurable _ _) (sampleCastMeasurable _), sampleCastLaw,
    splitLogLaw]

end
end FrontierRL.Offline.Realization
namespace FrontierRL.Offline.Realization

open MeasureTheory Confidence Joint Transfer WorstCase
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] [MeasurableSpace I]
  [MeasurableSingletonClass I]

abbrev PlainLog (I : Type) (N : ℕ) := Weak.SampleLog (I × ℝ) N
abbrev Coins (N : ℕ) := Weak.SampleLog ℝ N
abbrev ObservedPair (I : Type) (N : ℕ) :=
  SampleSpace (RawTrial I) (N/2) × SampleSpace (RawTrial I) (N-N/2)
abbrev Seed (N : ℕ) := ℝ × Coins N

def independentSeedLaw (N : ℕ) : Measure (Seed N) :=
  coinLaw.prod (Weak.sampleLogMeasure coinLaw N)

instance seedProbability (N : ℕ) : IsProbabilityMeasure (independentSeedLaw N) := by
  unfold independentSeedLaw
  infer_instance

def attachCoin (x : ℝ × (I × ℝ)) : RawTrial I := ((x.2.1, x.1), x.2.2)

omit [Fintype I] [DecidableEq I] [MeasurableSingletonClass I] in
theorem attachCoinMeasurable : Measurable (attachCoin (I := I)) :=
  ((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
    (measurable_snd.comp measurable_snd)

omit [DecidableEq I] [MeasurableSingletonClass I] in
theorem attachCoinLaw (p : I → ℝ) (noise : Measure ℝ) [IsProbabilityMeasure noise]
    (hp : ∀ i, 0 ≤ p i) (hnorm : ∑ i, p i = 1) :
    Measure.map attachCoin (coinLaw.prod ((actionMeasure p).prod noise)) = rawLaw p noise := by
  let a := actionMeasure p
  letI : IsProbabilityMeasure a := actionMeasureProbability p hp hnorm
  have hassoc := (measurePreserving_prodAssoc coinLaw a noise).symm
  have hswap := productPreserving (Measure.measurePreserving_swap (μ := coinLaw) (ν := a)) (preservingId noise)
  have hlaw := (hswap.comp hassoc).map_eq
  change Measure.map attachCoin (coinLaw.prod (a.prod noise)) = (a.prod coinLaw).prod noise
  exact hlaw

omit [DecidableEq I] in
theorem attachObservedLaw (p mean : I → ℝ) (noise : Measure ℝ) [IsProbabilityMeasure noise]
    (hp : ∀ i, 0 ≤ p i) (hnorm : ∑ i, p i = 1) :
    Measure.map attachCoin (coinLaw.prod (((actionMeasure p).prod noise).map (translateDraw mean))) =
      Measure.map (observe mean) (rawLaw p noise) := by
  let a := (actionMeasure p).prod noise
  letI := actionMeasureProbability p hp hnorm
  letI : IsProbabilityMeasure a := by unfold a; infer_instance
  have ht := translateDrawMeasurable mean (measurable_of_finite mean)
  have ha := attachCoinMeasurable (I := I)
  have ho := observe_measurable mean
  have hcomm : attachCoin ∘ Prod.map id (translateDraw mean) = observe mean ∘ attachCoin := by
    funext x
    rcases x with ⟨u,i,r⟩
    simp [attachCoin, translateDraw, observe, add_comm]
  change Measure.map attachCoin (coinLaw.prod (a.map (translateDraw mean))) =
    Measure.map (observe mean) (rawLaw p noise)
  have hprod := Measure.map_prod_map coinLaw a measurable_id ht
  rw [Measure.map_id] at hprod
  rw [hprod, Measure.map_map ha (measurable_id.prodMap ht), hcomm,
    ← Measure.map_map ho ha, attachCoinLaw p noise hp hnorm]

-- Actual observations are plain action/reward pairs. Coins are attached in
-- their original order, then the augmented data is split at floor(N/2).
def observedPair (N : ℕ) : Coins N × PlainLog I N → ObservedPair I N :=
  studySplit N ∘ iidProject attachCoin N ∘ zipLog N

omit [Fintype I] [DecidableEq I] [MeasurableSingletonClass I] in
theorem observedPairMeasurable (N : ℕ) : Measurable (observedPair (I := I) N) :=
  (studySplitMeasurable N).comp ((iidProjectMeasurable attachCoin attachCoinMeasurable N).comp
    (zipLogMeasurable N))

def rawPairLaw (p : I → ℝ) (noise : Measure ℝ) (N : ℕ) : Measure (ObservedPair I N) :=
  (iidLaw (rawLaw p noise) (N/2)).prod (iidLaw (rawLaw p noise) (N-N/2))

def observePair (mean : I → ℝ) (N : ℕ) : ObservedPair I N → ObservedPair I N :=
  Prod.map (iidProject (observe mean) (N/2)) (iidProject (observe mean) (N-N/2))

omit [DecidableEq I] in
theorem observePairMeasurable (mean : I → ℝ) (N : ℕ) : Measurable (observePair mean N) :=
  (iidProjectMeasurable _ (observe_measurable mean) _).prodMap
    (iidProjectMeasurable _ (observe_measurable mean) _)

omit [DecidableEq I] [MeasurableSingletonClass I] in
theorem rawPairProbability (p : I → ℝ) (noise : Measure ℝ) [IsProbabilityMeasure noise]
    (N : ℕ) (hp : ∀ i, 0 ≤ p i) (hnorm : ∑ i, p i = 1) :
    IsProbabilityMeasure (rawPairLaw p noise N) := by
  letI := rawProbability p noise hp hnorm
  letI := iidProbability (rawLaw p noise) (N/2)
  letI := iidProbability (rawLaw p noise) (N-N/2)
  unfold rawPairLaw
  infer_instance

omit [DecidableEq I] in
theorem observedPairLaw (p mean : I → ℝ) (noise : NoiseLaw) (N : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hnorm : ∑ i, p i = 1) :
    Measure.map (observedPair N) ((Weak.sampleLogMeasure coinLaw N).prod (observedLog p mean noise N)) =
      Measure.map (observePair mean N) (rawPairLaw p noise.law N) := by
  letI := noise.probability
  letI := actionMeasureProbability p hp hnorm
  letI := rawProbability p noise.law hp hnorm
  letI := iidProbability (rawLaw p noise.law) (N/2)
  letI := iidProbability (rawLaw p noise.law) (N-N/2)
  let plain := (actionMeasure p).prod noise.law
  letI : IsProbabilityMeasure plain := by unfold plain; infer_instance
  let observed := plain.map (translateDraw mean)
  have ht := translateDrawMeasurable mean (measurable_of_finite mean)
  letI : IsProbabilityMeasure observed := Measure.isProbabilityMeasure_map ht.aemeasurable
  letI : IsProbabilityMeasure ((rawLaw p noise.law).map (observe mean)) :=
    Measure.isProbabilityMeasure_map (observe_measurable mean).aemeasurable
  have hObs : observedLog p mean noise N = Weak.sampleLogMeasure observed N := by
    exact mapSampleLogMeasure plain _ ht N
  have hOne : Measure.map (attachCoin (I := I)) (coinLaw.prod observed) =
      (rawLaw p noise.law).map (observe mean) :=
    attachObservedLaw p mean noise.law hp hnorm
  have hzip := zipLogMeasurable (A := ℝ) (B := I × ℝ) N
  have hattach := iidProjectMeasurable attachCoin (attachCoinMeasurable (I := I)) N
  have hsplit := studySplitMeasurable (A := RawTrial I) N
  unfold observedPair observePair rawPairLaw
  rw [hObs, ← Measure.map_map hsplit (hattach.comp hzip), ← Measure.map_map hattach hzip,
    zipLogLaw, iidProjectLaw _ attachCoinMeasurable, hOne, studySplitLaw,
    ← Measure.map_prod_map _ _ (iidProjectMeasurable _ (observe_measurable mean) _)
      (iidProjectMeasurable _ (observe_measurable mean) _),
    iidProjectLaw _ (observe_measurable mean), iidProjectLaw _ (observe_measurable mean)]

def policyInput (N : ℕ) : Seed N × PlainLog I N → ℝ × ObservedPair I N :=
  fun x => (x.1.1, observedPair N (x.1.2,x.2))

omit [Fintype I] [DecidableEq I] [MeasurableSingletonClass I] in
theorem policyInputMeasurable (N : ℕ) : Measurable (policyInput (I := I) N) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((observedPairMeasurable N).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

omit [DecidableEq I] in
theorem policyInputLaw (p mean : I → ℝ) (noise : NoiseLaw) (N : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hnorm : ∑ i, p i = 1) :
    Measure.map (policyInput N) ((independentSeedLaw N).prod (observedLog p mean noise N)) =
      coinLaw.prod (Measure.map (observePair mean N) (rawPairLaw p noise.law N)) := by
  letI := observedLogProbability p mean noise N hp hnorm
  have hassoc := measurePreserving_prodAssoc coinLaw (Weak.sampleLogMeasure coinLaw N) (observedLog p mean noise N)
  have heq : policyInput (I := I) N =
      Prod.map id (observedPair N) ∘ MeasurableEquiv.prodAssoc := rfl
  unfold independentSeedLaw
  rw [heq, ← Measure.map_map (measurable_id.prodMap (observedPairMeasurable N)) hassoc.measurable,
    hassoc.map_eq, ← Measure.map_prod_map _ _ measurable_id (observedPairMeasurable N),
    Measure.map_id, observedPairLaw p mean noise N hp hnorm]

end
end FrontierRL.Offline.Realization
namespace FrontierRL.Offline.Realization

open MeasureTheory Finset
open scoped BigOperators
open Confidence Joint Accept Transfer WorstCase

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] [MeasurableSpace I]
  [MeasurableSingletonClass I] [MeasurableSpace (Option I)]
  [MeasurableSingletonClass (Option I)]
  [DecidablePred (· ∈ (acceptedEvent (I := I)))]

def seededChoose (N : ℕ) (select : ℝ × ObservedPair I N → I) :
    Seed N × PlainLog I N → I :=
  select ∘ policyInput N

omit [Fintype I] [DecidableEq I] [MeasurableSingletonClass I]
  [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)]
  [DecidablePred (· ∈ (acceptedEvent (I := I)))] in
theorem seededChooseMeasurable (N : ℕ) (select : ℝ × ObservedPair I N → I)
    (hselect : Measurable select) : Measurable (seededChoose N select) :=
  hselect.comp (policyInputMeasurable N)

theorem massLossMeasurable (N K : ℕ) (p mean : I → ℝ) (theta : ℝ) (fallback : I) :
    Measurable (fun x : ObservedPair I N =>
      theta - ∑ i : I, Dyadic.observablePolicy N K p fallback x i * mean i) := by
  apply measurable_const.sub
  exact Finset.measurable_sum _ (fun i _ => (Dyadic.observablePolicy_measurable N K p fallback i).mul_const _)

-- The only selector premise is its one-dimensional conditional expectation.
-- Integrability follows from the bounded legal gaps.
theorem policyRealizationRisk (N K : ℕ) (p mean : I → ℝ) (theta : ℝ) (noise : NoiseLaw)
    (fallback : I) (select : ℝ × ObservedPair I N → I) (hselect : Measurable select)
    (hp : ∀ i, 0 < p i) (hnorm : ∑ i, p i = 1)
    (hmean : ExactMean K mean theta)
    (hDraw : ∀ x : ObservedPair I N,
      (∫ u, theta - mean (select (u,x)) ∂coinLaw) =
      theta - ∑ i : I, Dyadic.observablePolicy N K p fallback x i * mean i) :
    frequentistRisk p mean theta noise N (independentSeedLaw N) (seededChoose N select) =
      observableRisk p mean theta noise N K fallback := by
  letI := noise.probability
  letI := rawPairProbability p noise.law N (fun i => (hp i).le) hnorm
  let raw := rawPairLaw p noise.law N
  let observed := raw.map (observePair mean N)
  letI : IsProbabilityMeasure observed := Measure.isProbabilityMeasure_map (observePairMeasurable mean N).aemeasurable
  let f : ℝ × ObservedPair I N → ℝ := fun x => theta - mean (select x)
  have hGap := exactGapBounds K mean theta hmean
  have hf : Measurable f := (measurable_of_finite (fun i => theta - mean i)).comp hselect
  have hInt : Integrable f (coinLaw.prod observed) :=
    boundedIntegrable _ _ hf (fun x => (hGap (select x)).1) (fun x => (hGap (select x)).2)
  unfold frequentistRisk seededChoose
  rw [← Measure.map_map hselect (policyInputMeasurable N), policyInputLaw p mean noise N
    (fun i => (hp i).le) hnorm]
  change (∫ i, theta - mean i ∂Measure.map select (coinLaw.prod observed)) = _
  rw [integral_map hselect.aemeasurable (measurable_of_finite (fun i => theta - mean i)).aestronglyMeasurable]
  change (∫ x, f x ∂(coinLaw.prod observed)) = _
  rw [integral_prod_symm _ hInt]
  change (∫ x, (∫ u, theta - mean (select (u,x)) ∂coinLaw) ∂observed) = _
  simp_rw [hDraw]
  unfold observed
  rw [integral_map (observePairMeasurable mean N).aemeasurable
    (massLossMeasurable N K p mean theta fallback).aestronglyMeasurable]
  rfl

end
end FrontierRL.Offline.Realization
namespace FrontierRL.Offline.Realization

open MeasureTheory Finset
open scoped BigOperators
open Confidence Joint Accept Transfer WorstCase

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] [MeasurableSpace I]
  [MeasurableSingletonClass I] [MeasurableSpace (Option I)]
  [MeasurableSingletonClass (Option I)]
  [DecidablePred (· ∈ (acceptedEvent (I := I)))]

def realizedPolicy (N K : ℕ) (p : I → ℝ) (fallback : I) :
    Seed N × PlainLog I N → I :=
  seededChoose N (Categorical.choose (Dyadic.observablePolicy N K p fallback) fallback)

theorem realizedPolicyMeasurable (N K : ℕ) (p : I → ℝ) (fallback : I) :
    Measurable (realizedPolicy N K p fallback) := by
  unfold realizedPolicy
  exact seededChooseMeasurable N _ (Categorical.chooseMeasurable _ _
    (Dyadic.observablePolicy_measurable N K p fallback)
    (fun x i => (Dyadic.observablePolicy_normalized N K p fallback x).1 i))

theorem realizedPolicyRisk (N K : ℕ) (p mean : I → ℝ) (theta : ℝ) (noise : NoiseLaw)
    (fallback : I) (hp : ∀ i, 0 < p i) (hnorm : ∑ i, p i = 1)
    (hmean : ExactMean K mean theta) :
    frequentistRisk p mean theta noise N (independentSeedLaw N) (realizedPolicy N K p fallback) =
      observableRisk p mean theta noise N K fallback := by
  let q := Dyadic.observablePolicy N K p fallback
  have hq : ∀ i, Measurable (fun x => q x i) := Dyadic.observablePolicy_measurable N K p fallback
  have hn : ∀ x i, 0 ≤ q x i := fun x => (Dyadic.observablePolicy_normalized N K p fallback x).1
  have hm : ∀ x, ∑ i, q x i = 1 := fun x => (Dyadic.observablePolicy_normalized N K p fallback x).2
  exact policyRealizationRisk N K p mean theta noise fallback (Categorical.choose q fallback)
    (Categorical.chooseMeasurable q fallback hq hn) hp hnorm hmean
    (fun x => Categorical.checkedCategoricalDraw q fallback hq hn hm x mean theta)

theorem realizedMinimaxUpper (G : GaussianLogger I) (N K : ℕ) (fallback : I)
    (hA : 2 ≤ Fintype.card I) (hN : 1 ≤ N) (hK : 1 ≤ K) (hKlt : K < Fintype.card I)
    (hp : ∀ i, 0 < G.p i) :
    minimaxRisk G.p K N ≤ 161 * Real.sqrt (logSize I N) * dyadicRate N K G.p := by
  exact minimaxUpperFromObservable G N K fallback hA hN hK hKlt hp
    (independentSeedLaw N) (realizedPolicy N K G.p fallback) (realizedPolicyMeasurable N K G.p fallback)
    (fun mean theta noise hmean => realizedPolicyRisk N K G.p mean theta noise fallback hp G.pNorm hmean)

end

-- Fin A is the finite arm label type of the frozen problem.
theorem checkedFrequentistMinimaxUpper (A N K : ℕ) (p : Fin A → ℝ)
    (hA : 2 ≤ A) (hN : 1 ≤ N) (hK : 1 ≤ K) (hKlt : K < A)
    (hp : ∀ i, 0 < p i) (hnorm : ∑ i, p i = 1) :
    minimaxRisk p K N ≤ 161 * Real.sqrt (logSize (Fin A) N) * dyadicRate N K p := by
  classical
  letI : MeasurableSpace (Option (Fin A)) := ⊤
  letI : MeasurableSingletonClass (Option (Fin A)) := ⟨fun _ => by trivial⟩
  obtain ⟨G,hG⟩ := checkedGaussianLoggerExists p (fun i => (hp i).le) hnorm
  have hpG : ∀ i, 0 < G.p i := by simpa [hG] using hp
  let fallback : Fin A := ⟨0, by omega⟩
  have h := realizedMinimaxUpper G N K fallback (by simpa using hA) hN hK
    (by simpa using hKlt) hpG
  simpa [hG] using h

end FrontierRL.Offline.Realization
namespace FrontierRL.Offline.Certificate

open scoped BigOperators

-- Here logSize is log(100 A (n+1)) and dyadicRate is the supremum
-- of the positive scales satisfying the two dyadic feasibility tests.
-- minimaxRisk ranges over the literal iid logger, exact-K means and
-- common centered 1-sub-Gaussian noise model, with arbitrary measurable
-- recommendations and independent probability seeds.

def minimaxLower : Prop :=
  ∀ (A n K : ℕ) (p : Fin A → ℝ),
    2 ≤ A → 1 ≤ n → 1 ≤ K → K < A →
    (∀ i, 0 < p i) → (∑ i, p i = 1) →
    WorstCase.dyadicRate n K p / (400000000000 * WorstCase.logSize (Fin A) n ^ 3) ≤
      WorstCase.minimaxRisk p K n

theorem checkedMinimaxLower : minimaxLower :=
  WorstCase.checkedFrequentistMinimaxLower

def minimaxUpper : Prop :=
  ∀ (A n K : ℕ) (p : Fin A → ℝ),
    2 ≤ A → 1 ≤ n → 1 ≤ K → K < A →
    (∀ i, 0 < p i) → (∑ i, p i = 1) →
    WorstCase.minimaxRisk p K n ≤
      161 * Real.sqrt (WorstCase.logSize (Fin A) n) * WorstCase.dyadicRate n K p

theorem checkedMinimaxUpper : minimaxUpper :=
  Realization.checkedFrequentistMinimaxUpper

def minimaxCharacterization : Prop :=
  ∀ (A n K : ℕ) (p : Fin A → ℝ),
    2 ≤ A → 1 ≤ n → 1 ≤ K → K < A →
    (∀ i, 0 < p i) → (∑ i, p i = 1) →
    WorstCase.dyadicRate n K p / (400000000000 * WorstCase.logSize (Fin A) n ^ 3) ≤
      WorstCase.minimaxRisk p K n ∧
    WorstCase.minimaxRisk p K n ≤
      161 * Real.sqrt (WorstCase.logSize (Fin A) n) * WorstCase.dyadicRate n K p

theorem checkedMinimaxCharacterization : minimaxCharacterization := by
  intro A n K p hA hn hK hKlt hp hmass
  exact ⟨checkedMinimaxLower A n K p hA hn hK hKlt hp hmass,
    checkedMinimaxUpper A n K p hA hn hK hKlt hp hmass⟩

end FrontierRL.Offline.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.Offline.Certificate.minimaxLower := FrontierRL.Offline.Certificate.checkedMinimaxLower
#print axioms FrontierRL.Offline.Certificate.checkedMinimaxLower
example : FrontierRL.Offline.Certificate.minimaxUpper := FrontierRL.Offline.Certificate.checkedMinimaxUpper
#print axioms FrontierRL.Offline.Certificate.checkedMinimaxUpper
example : FrontierRL.Offline.Certificate.minimaxCharacterization := FrontierRL.Offline.Certificate.checkedMinimaxCharacterization
#print axioms FrontierRL.Offline.Certificate.checkedMinimaxCharacterization

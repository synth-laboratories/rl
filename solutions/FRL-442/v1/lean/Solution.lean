import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Notation
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.PSeries

set_option autoImplicit false

-- Formal disproof of FRL-442: sampled every-visit Retrace can fail to converge to Q*
-- without the asymptotic transition-operator commutation hypothesis.

namespace FrontierRL.RetraceCommutation442

section ModelAndLyapunov
open Finset Matrix
noncomputable section

-- Section 1: Finite Episodic MDP, Policies, Operators, and Exact Parameters

abbrev Policy := Fin 2 → Fin 2 → ℝ

def saOf (s a : Fin 2) : Fin 4 :=
  match s.1, a.1 with
  | 0, 0 => 0
  | 0, _ => 1
  | _, 0 => 2
  | _, _ => 3

def stateOf (x : Fin 4) : Fin 2 :=
  match x.1 with
  | 0 | 1 => 0
  | _ => 1

def actionOf (x : Fin 4) : Fin 2 :=
  match x.1 with
  | 0 | 2 => 0
  | _ => 1

lemma stateOf_saOf (s a : Fin 2) : stateOf (saOf s a) = s := by
  fin_cases s <;> fin_cases a <;> rfl

lemma actionOf_saOf (s a : Fin 2) : actionOf (saOf s a) = a := by
  fin_cases s <;> fin_cases a <;> rfl

lemma saOf_stateOf_actionOf (x : Fin 4) : saOf (stateOf x) (actionOf x) = x := by
  fin_cases x <;> rfl

def gamma : ℝ := 18 / 19
def lam : ℝ := 1
def pSurv : ℝ := 19 / 20
def qTerm : ℝ := 1 / 20

def nextState (x : Fin 4) : Fin 2 :=
  match x.1 with
  | 1 => 1
  | _ => 0

def transProb (x : Fin 4) (s' : Fin 2) : ℝ :=
  if s' = nextState x then pSurv else 0

def reward (x : Fin 4) : ℝ :=
  match x.1 with
  | 0 => -2
  | 1 => 1
  | 2 => 5
  | _ => -10

def IsPolicy (π : Policy) : Prop :=
  (∀ s a, 0 ≤ π s a) ∧ (∀ s, ∑ a : Fin 2, π s a = 1)

def V_pi (π : Policy) (Q : Fin 4 → ℝ) (s : Fin 2) : ℝ :=
  ∑ a : Fin 2, π s a * Q (saOf s a)

def V_star (Q : Fin 4 → ℝ) (s : Fin 2) : ℝ :=
  max (Q (saOf s 0)) (Q (saOf s 1))

def P_op (u : Policy) (Q : Fin 4 → ℝ) (x : Fin 4) : ℝ :=
  ∑ s' : Fin 2, transProb x s' * V_pi u Q s'

def P_mat (u : Policy) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun x y => transProb x (stateOf y) * u (stateOf y) (actionOf y)

def minPol (π μ : Policy) : Policy :=
  fun s a => min (π s a) (μ s a)

def T_pi (π : Policy) (Q : Fin 4 → ℝ) (x : Fin 4) : ℝ :=
  reward x + gamma * P_op π Q x

def T_star (Q : Fin 4 → ℝ) (x : Fin 4) : ℝ :=
  reward x + gamma * ∑ s' : Fin 2, transProb x s' * V_star Q s'

def IsGreedy (π : Policy) (Q : Fin 4 → ℝ) : Prop :=
  IsPolicy π ∧ ∀ s : Fin 2, V_pi π Q s = V_star Q s

lemma P_op_eq_mulVec (u : Policy) (Q : Fin 4 → ℝ) :
    P_op u Q = (P_mat u).mulVec Q := by
  ext x
  simp only [P_op, V_pi, P_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four,
    Matrix.of_apply, saOf, stateOf, actionOf]
  ring

lemma P_op_eq_pSurv (u : Policy) (Q : Fin 4 → ℝ) (x : Fin 4) :
    P_op u Q x = pSurv * V_pi u Q (nextState x) := by
  simp only [P_op, transProb, Fin.sum_univ_two]
  fin_cases x <;> simp [nextState]

lemma T_star_eq_pSurv (Q : Fin 4 → ℝ) (x : Fin 4) :
    T_star Q x = reward x + (9 / 10 : ℝ) * V_star Q (nextState x) := by
  simp only [T_star, transProb, gamma, pSurv, Fin.sum_univ_two]
  fin_cases x <;> simp [nextState] <;> ring

-- Sup norm on R^4 and row-sum infinity operator norm on 4x4 matrices.
def supNorm (v : Fin 4 → ℝ) : ℝ :=
  max (max |v 0| |v 1|) (max |v 2| |v 3|)

lemma abs_le_supNorm (v : Fin 4 → ℝ) (x : Fin 4) : |v x| ≤ supNorm v := by
  fin_cases x
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

lemma supNorm_nonneg (v : Fin 4 → ℝ) : 0 ≤ supNorm v :=
  le_trans (abs_nonneg (v 0)) (abs_le_supNorm v 0)

lemma supNorm_le_iff (v : Fin 4 → ℝ) (c : ℝ) :
    supNorm v ≤ c ↔ ∀ x : Fin 4, |v x| ≤ c := by
  constructor
  · intro hc x
    exact le_trans (abs_le_supNorm v x) hc
  · intro h
    simp only [supNorm, max_le_iff]
    exact ⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩⟩

lemma supNorm_add_le (u v : Fin 4 → ℝ) : supNorm (u + v) ≤ supNorm u + supNorm v := by
  rw [supNorm_le_iff]
  intro x
  calc
    |(u + v) x| = |u x + v x| := rfl
    _ ≤ |u x| + |v x| := abs_add_le _ _
    _ ≤ supNorm u + supNorm v := add_le_add (abs_le_supNorm u x) (abs_le_supNorm v x)

lemma supNorm_sub_comm (u v : Fin 4 → ℝ) : supNorm (u - v) = supNorm (v - u) := by
  simp only [supNorm, Pi.sub_apply, abs_sub_comm]

lemma supNorm_eq_zero_iff (v : Fin 4 → ℝ) : supNorm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext x
    have hx : |v x| ≤ 0 := by
      rw [← h]
      exact abs_le_supNorm v x
    exact abs_nonpos_iff.mp hx
  · rintro rfl
    simp [supNorm]

def matRowSum (M : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) : ℝ :=
  ∑ j : Fin 4, |M i j|

def matSupNorm (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  max (max (matRowSum M 0) (matRowSum M 1)) (max (matRowSum M 2) (matRowSum M 3))

lemma matRowSum_le_matSupNorm (M : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) :
    matRowSum M i ≤ matSupNorm M := by
  fin_cases i
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

lemma abs_entry_le_matSupNorm (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    |M i j| ≤ matSupNorm M := by
  have hle : |M i j| ≤ matRowSum M i :=
    Finset.single_le_sum (fun k _ => abs_nonneg (M i k)) (Finset.mem_univ j)
  exact le_trans hle (matRowSum_le_matSupNorm M i)

-- Section 2: Counterexample Policies, Vectors, and Matrices

def modeOf (Q : Fin 4 → ℝ) : Fin 2 :=
  if Q 0 ≥ Q 1 then 0 else 1

def greedyPol (Q : Fin 4 → ℝ) : Policy :=
  fun s a =>
    match s.1, a.1 with
    | 0, 0 => if Q 0 ≥ Q 1 then 1 else 0
    | 0, _ => if Q 0 ≥ Q 1 then 0 else 1
    | _, 0 => if Q 2 ≥ Q 3 then 1 else 0
    | _, _ => if Q 2 ≥ Q 3 then 0 else 1

def muPol (i : Fin 2) : Policy :=
  match i.1 with
  | 0 => fun s a =>
      match s.1, a.1 with
      | 0, 0 => 8 / 9
      | 0, _ => 1 / 9
      | _, 0 => 5 / 9
      | _, _ => 4 / 9
  | _ => fun s a =>
      match s.1, a.1 with
      | 0, 0 => 1 / 9
      | 0, _ => 8 / 9
      | _, 0 => 5 / 9
      | _, _ => 4 / 9

def behavPol (Q : Fin 4 → ℝ) : Policy :=
  muPol (modeOf Q)

def piMode (i : Fin 2) : Policy :=
  match i.1 with
  | 0 => fun s a =>
      match s.1, a.1 with
      | 0, 0 => 1
      | 0, _ => 0
      | _, 0 => 1
      | _, _ => 0
  | _ => fun s a =>
      match s.1, a.1 with
      | 0, 0 => 0
      | 0, _ => 1
      | _, 0 => 1
      | _, _ => 0

def Q_star (x : Fin 4) : ℝ :=
  match x.1 with
  | 0 => 457 / 19
  | 1 => 550 / 19
  | 2 => 590 / 19
  | _ => 305 / 19

def Q_bar (x : Fin 4) : ℝ :=
  match x.1 with
  | 3 => -10
  | _ => 0

def N_vec (i : Fin 2) (x : Fin 4) : ℝ :=
  match i.1, x.1 with
  | 0, 0 => 3120 / 199
  | 0, 1 => 390 / 199
  | 0, 2 => 2350 / 1791
  | 0, _ => 1880 / 1791
  | _, 0 => 195 / 166
  | _, 1 => 780 / 83
  | _, 2 => 7825 / 1494
  | _, _ => 3130 / 747

def D_vec (i : Fin 2) (x : Fin 4) : ℝ :=
  match i.1, x.1 with
  | 0, 0 => 8 / 5
  | 0, 1 => 35 / 3
  | 0, 2 => 145 / 9
  | 0, _ => 7 / 12
  | _, 0 => 6
  | _, 1 => 1
  | _, 2 => 5
  | _, _ => 1

def W_vec (i : Fin 2) (x : Fin 4) : ℝ :=
  match i.1, x.1 with
  | 0, 0 => 199 / 1950
  | 0, 1 => 1393 / 234
  | 0, 2 => 5771 / 470
  | 0, _ => 4179 / 7520
  | _, 0 => 332 / 65
  | _, 1 => 83 / 780
  | _, 2 => 1494 / 1565
  | _, _ => 747 / 3130

def v0 (x : Fin 4) : ℝ :=
  match x.1 with
  | 0 => -16
  | 1 => -35 / 6
  | 2 => -145 / 3
  | _ => -14 / 3

def B_mat (i : Fin 2) : Matrix (Fin 4) (Fin 4) ℝ :=
  1 - (gamma * lam) • P_mat (minPol (piMode i) (muPol i))

def B_inv0 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c =>
    match r.1 with
    | 0 => match c.1 with | 0 => 5 | _ => 0
    | 1 => match c.1 with | 0 => 2 | 1 => 1 | 2 => 1 / 2 | _ => 0
    | 2 => match c.1 with | 0 => 4 | 2 => 1 | _ => 0
    | _ => match c.1 with | 0 => 4 | 3 => 1 | _ => 0

def B_inv1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c =>
    match r.1 with
    | 0 => match c.1 with | 0 => 1 | 1 => 4 / 3 | 2 => 2 / 3 | _ => 0
    | 1 => match c.1 with | 1 => 5 / 3 | 2 => 5 / 6 | _ => 0
    | 2 => match c.1 with | 1 => 4 / 3 | 2 => 5 / 3 | _ => 0
    | _ => match c.1 with | 1 => 4 / 3 | 2 => 2 / 3 | 3 => 1 | _ => 0

def B_inv (i : Fin 2) : Matrix (Fin 4) (Fin 4) ℝ :=
  match i.1 with
  | 0 => B_inv0
  | _ => B_inv1

def J_mat (i : Fin 2) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c =>
    match i.1, r.1, c.1 with
    | 0, 0, 0 => -4 / 5
    | 0, 1, 0 => 35 / 12
    | 0, 1, 1 => -35 / 3
    | 0, 1, 2 => 14 / 3
    | 0, 2, 0 => 145 / 18
    | 0, 2, 2 => -145 / 9
    | 0, 3, 0 => 7 / 24
    | 0, 3, 3 => -7 / 12
    | 0, _, _ => 0
    | _, 0, 0 => -6
    | _, 0, 1 => 1
    | _, 0, 2 => 16 / 5
    | _, 1, 1 => -11 / 12
    | _, 1, 2 => 2 / 3
    | _, 2, 1 => 5 / 6
    | _, 2, 2 => -7 / 3
    | _, 3, 1 => 1 / 6
    | _, 3, 2 => 8 / 15
    | _, 3, 3 => -1
    | _, _, _ => 0

def f_drift (i : Fin 2) (Q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  match i.1 with
  | 0 => v0 + (J_mat 0).mulVec (Q - Q_bar)
  | _ => -v0 + (J_mat 1).mulVec (Q - Q_bar)

-- Section 3: Lemma 1 (Optimal Q* and Uniform Non-Commutation)

lemma T_star_Q_star : T_star Q_star = Q_star := by
  ext x
  rw [T_star_eq_pSurv]
  fin_cases x <;> simp [Q_star, reward, nextState, V_star, saOf] <;> norm_num

lemma T_star_contraction (Q₁ Q₂ : Fin 4 → ℝ) :
    supNorm (T_star Q₁ - T_star Q₂) ≤ (9 / 10 : ℝ) * supNorm (Q₁ - Q₂) := by
  rw [supNorm_le_iff]
  intro x
  simp only [Pi.sub_apply, T_star_eq_pSurv]
  have hsub :
      (reward x + (9 / 10 : ℝ) * V_star Q₁ (nextState x)) -
        (reward x + (9 / 10 : ℝ) * V_star Q₂ (nextState x)) =
      (9 / 10 : ℝ) * (V_star Q₁ (nextState x) - V_star Q₂ (nextState x)) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 9 / 10)
  simp only [V_star]
  have h0 : |Q₁ (saOf (nextState x) 0) - Q₂ (saOf (nextState x) 0)| ≤ supNorm (Q₁ - Q₂) :=
    abs_le_supNorm (Q₁ - Q₂) (saOf (nextState x) 0)
  have h1 : |Q₁ (saOf (nextState x) 1) - Q₂ (saOf (nextState x) 1)| ≤ supNorm (Q₁ - Q₂) :=
    abs_le_supNorm (Q₁ - Q₂) (saOf (nextState x) 1)
  rw [abs_le] at h0 h1 ⊢
  constructor
  · have hle : max (Q₂ (saOf (nextState x) 0)) (Q₂ (saOf (nextState x) 1)) ≤
        max (Q₁ (saOf (nextState x) 0)) (Q₁ (saOf (nextState x) 1)) + supNorm (Q₁ - Q₂) :=
      max_le
        (by linarith [le_max_left (Q₁ (saOf (nextState x) 0)) (Q₁ (saOf (nextState x) 1))])
        (by linarith [le_max_right (Q₁ (saOf (nextState x) 0)) (Q₁ (saOf (nextState x) 1))])
    linarith
  · have hle : max (Q₁ (saOf (nextState x) 0)) (Q₁ (saOf (nextState x) 1)) ≤
        max (Q₂ (saOf (nextState x) 0)) (Q₂ (saOf (nextState x) 1)) + supNorm (Q₁ - Q₂) :=
      max_le
        (by linarith [le_max_left (Q₂ (saOf (nextState x) 0)) (Q₂ (saOf (nextState x) 1))])
        (by linarith [le_max_right (Q₂ (saOf (nextState x) 0)) (Q₂ (saOf (nextState x) 1))])
    linarith

theorem Q_star_unique (Q : Fin 4 → ℝ) (hQ : T_star Q = Q) : Q = Q_star := by
  have h1 : supNorm (Q - Q_star) ≤ (9 / 10 : ℝ) * supNorm (Q - Q_star) := by
    simpa [hQ, T_star_Q_star] using T_star_contraction Q Q_star
  have h2 : supNorm (Q - Q_star) ≤ 0 := by linarith
  have h3 : supNorm (Q - Q_star) = 0 := le_antisymm h2 (supNorm_nonneg _)
  exact sub_eq_zero.mp ((supNorm_eq_zero_iff _).mp h3)

lemma dist_Q_bar_Q_star : supNorm (Q_bar - Q_star) = 590 / 19 := by
  simp only [supNorm, Pi.sub_apply, Q_bar, Q_star]
  norm_num

-- Uniform failure of commutation for every Q : Fin 4 -> R.
theorem noncommutation_global (Q : Fin 4 → ℝ) :
    (361 / 1200 : ℝ) ≤
      matSupNorm
        (P_mat (greedyPol Q) * P_mat (minPol (greedyPol Q) (behavPol Q)) -
          P_mat (minPol (greedyPol Q) (behavPol Q)) * P_mat (greedyPol Q)) := by
  set C := P_mat (greedyPol Q) * P_mat (minPol (greedyPol Q) (behavPol Q)) -
    P_mat (minPol (greedyPol Q) (behavPol Q)) * P_mat (greedyPol Q)
  by_cases h0 : Q 0 ≥ Q 1 <;> by_cases h1 : Q 2 ≥ Q 3
  · have hentry : C 1 0 = 361 / 1200 := by
      simp only [C, Matrix.sub_apply, Matrix.mul_apply, P_mat, Matrix.of_apply, Fin.sum_univ_four,
        transProb, nextState, stateOf, actionOf, minPol, greedyPol, behavPol, modeOf, muPol,
        pSurv, h0, h1, ↓reduceIte]
      norm_num
    calc
      (361 / 1200 : ℝ) = |C 1 0| := by rw [hentry]; norm_num
      _ ≤ matSupNorm C := abs_entry_le_matSupNorm C 1 0
  · have hentry : C 1 0 = 361 / 900 := by
      simp only [C, Matrix.sub_apply, Matrix.mul_apply, P_mat, Matrix.of_apply, Fin.sum_univ_four,
        transProb, nextState, stateOf, actionOf, minPol, greedyPol, behavPol, modeOf, muPol,
        pSurv, h0, h1, ↓reduceIte]
      norm_num
    calc
      (361 / 1200 : ℝ) ≤ |C 1 0| := by rw [hentry]; norm_num
      _ ≤ matSupNorm C := abs_entry_le_matSupNorm C 1 0
  · have hentry : C 1 1 = 361 / 1200 := by
      simp only [C, Matrix.sub_apply, Matrix.mul_apply, P_mat, Matrix.of_apply, Fin.sum_univ_four,
        transProb, nextState, stateOf, actionOf, minPol, greedyPol, behavPol, modeOf, muPol,
        pSurv, h0, h1, ↓reduceIte]
      norm_num
    calc
      (361 / 1200 : ℝ) = |C 1 1| := by rw [hentry]; norm_num
      _ ≤ matSupNorm C := abs_entry_le_matSupNorm C 1 1
  · have hentry : C 1 1 = 361 / 900 := by
      simp only [C, Matrix.sub_apply, Matrix.mul_apply, P_mat, Matrix.of_apply, Fin.sum_univ_four,
        transProb, nextState, stateOf, actionOf, minPol, greedyPol, behavPol, modeOf, muPol,
        pSurv, h0, h1, ↓reduceIte]
      norm_num
    calc
      (361 / 1200 : ℝ) ≤ |C 1 1| := by rw [hentry]; norm_num
      _ ≤ matSupNorm C := abs_entry_le_matSupNorm C 1 1

-- Section 4: Lemma 2(1) and Exact Algebraic Identities for N_i, W_i, B_i, J_i

lemma muPol_isPolicy (i : Fin 2) : IsPolicy (muPol i) := by
  constructor
  · intro s a
    fin_cases i <;> fin_cases s <;> fin_cases a <;> simp [muPol] <;> norm_num
  · intro s
    fin_cases i <;> fin_cases s <;> simp [muPol, Fin.sum_univ_two] <;> norm_num

lemma piMode_isPolicy (i : Fin 2) : IsPolicy (piMode i) := by
  constructor
  · intro s a
    fin_cases i <;> fin_cases s <;> fin_cases a <;> simp [piMode]
  · intro s
    fin_cases i <;> fin_cases s <;> simp [piMode, Fin.sum_univ_two]

lemma greedyPol_isPolicy (Q : Fin 4 → ℝ) : IsPolicy (greedyPol Q) := by
  constructor
  · intro s a
    fin_cases s <;> fin_cases a <;> simp only [greedyPol] <;> split_ifs <;> norm_num
  · intro s
    fin_cases s <;> simp only [greedyPol, Fin.sum_univ_two] <;> split_ifs <;> norm_num

lemma greedyPol_isGreedy (Q : Fin 4 → ℝ) : IsGreedy (greedyPol Q) Q := by
  refine ⟨greedyPol_isPolicy Q, fun s => ?_⟩
  fin_cases s
  · simp only [V_pi, V_star, greedyPol, saOf, Fin.sum_univ_two]
    by_cases h : Q 0 ≥ Q 1
    · simp [h]
    · have hlt : Q 0 ≤ Q 1 := le_of_not_ge h
      simp [h, max_eq_right hlt]
  · simp only [V_pi, V_star, greedyPol, saOf, Fin.sum_univ_two]
    by_cases h : Q 2 ≥ Q 3
    · simp [h]
    · have hlt : Q 2 ≤ Q 3 := le_of_not_ge h
      simp [h, max_eq_right hlt]

lemma greedyPol_eq_piMode (Q : Fin 4 → ℝ) (h23 : Q 2 ≥ Q 3) :
    greedyPol Q = piMode (modeOf Q) := by
  funext s a
  by_cases h01 : Q 0 ≥ Q 1
  · fin_cases s <;> fin_cases a <;> simp [greedyPol, piMode, modeOf, h01, h23]
  · fin_cases s <;> fin_cases a <;> simp [greedyPol, piMode, modeOf, h01, h23]

lemma V_pi_le_V_star {π : Policy} (hπ : IsPolicy π) (Q : Fin 4 → ℝ) (s : Fin 2) :
    V_pi π Q s ≤ V_star Q s := by
  have h0 : 0 ≤ π s 0 := hπ.1 s 0
  have h1 : 0 ≤ π s 1 := hπ.1 s 1
  have hsum : π s 0 + π s 1 = 1 := by simpa [Fin.sum_univ_two] using hπ.2 s
  simp only [V_pi, V_star, Fin.sum_univ_two]
  set m := max (Q (saOf s 0)) (Q (saOf s 1))
  have hmul0 : π s 0 * Q (saOf s 0) ≤ π s 0 * m :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) h0
  have hmul1 : π s 1 * Q (saOf s 1) ≤ π s 1 * m :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) h1
  calc
    π s 0 * Q (saOf s 0) + π s 1 * Q (saOf s 1)
        ≤ π s 0 * m + π s 1 * m := add_le_add hmul0 hmul1
    _ = (π s 0 + π s 1) * m := by ring
    _ = m := by rw [hsum, one_mul]

theorem increasing_greediness (Q₁ Q₂ : Fin 4 → ℝ) (x : Fin 4) :
    T_pi (greedyPol Q₁) Q₂ x ≤ T_pi (greedyPol Q₂) Q₂ x := by
  simp only [T_pi, P_op_eq_pSurv]
  have hle : V_pi (greedyPol Q₁) Q₂ (nextState x) ≤ V_pi (greedyPol Q₂) Q₂ (nextState x) := by
    rw [(greedyPol_isGreedy Q₂).2 (nextState x)]
    exact V_pi_le_V_star (greedyPol_isPolicy Q₁) Q₂ (nextState x)
  have hgp : (0 : ℝ) ≤ gamma * pSurv := by simp only [gamma, pSurv]; norm_num
  nlinarith

lemma N_vec_ge (i : Fin 2) (x : Fin 4) : (1880 / 1791 : ℝ) ≤ N_vec i x := by
  fin_cases i <;> fin_cases x <;> simp [N_vec] <;> norm_num

lemma W_vec_bounds (i : Fin 2) (x : Fin 4) :
    (1 / 10 : ℝ) ≤ W_vec i x ∧ W_vec i x ≤ 13 := by
  fin_cases i <;> fin_cases x <;> simp [W_vec] <;> norm_num

lemma W_mul_N (i : Fin 2) (x : Fin 4) : W_vec i x * N_vec i x = D_vec i x := by
  fin_cases i <;> fin_cases x <;> simp [W_vec, N_vec, D_vec] <;> norm_num

lemma muPol_ge_one_ninth (i : Fin 2) (s a : Fin 2) : (1 / 9 : ℝ) ≤ muPol i s a := by
  fin_cases i <;> fin_cases s <;> fin_cases a <;> simp only [muPol] <;> norm_num

lemma N_vec_fixed_point (i : Fin 2) (x : Fin 4) :
    N_vec i x = (1 / 2 : ℝ) * muPol i (stateOf x) (actionOf x) +
      ∑ y : Fin 4, N_vec i y * P_mat (muPol i) y x := by
  fin_cases i <;> fin_cases x <;>
    simp only [N_vec, muPol, P_mat, Matrix.of_apply, transProb, nextState, stateOf, actionOf,
      pSurv, Fin.sum_univ_four] <;>
    norm_num

def B_mat0 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c =>
    match r.1 with
    | 0 => match c.1 with | 0 => 1 / 5 | _ => 0
    | 1 => match c.1 with | 1 => 1 | 2 => -1 / 2 | _ => 0
    | 2 => match c.1 with | 0 => -4 / 5 | 2 => 1 | _ => 0
    | _ => match c.1 with | 0 => -4 / 5 | 3 => 1 | _ => 0

def B_mat1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c =>
    match r.1 with
    | 0 => match c.1 with | 0 => 1 | 1 => -4 / 5 | _ => 0
    | 1 => match c.1 with | 1 => 1 | 2 => -1 / 2 | _ => 0
    | 2 => match c.1 with | 1 => -4 / 5 | 2 => 1 | _ => 0
    | _ => match c.1 with | 1 => -4 / 5 | 3 => 1 | _ => 0

def B_mat_explicit (i : Fin 2) : Matrix (Fin 4) (Fin 4) ℝ :=
  match i.1 with
  | 0 => B_mat0
  | _ => B_mat1

lemma B_mat_eq_explicit (i : Fin 2) : B_mat i = B_mat_explicit i := by
  ext r c
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    simp only [B_mat, B_mat_explicit, B_mat0, B_mat1, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, P_mat, Matrix.of_apply, minPol, piMode, muPol,
      transProb, nextState, stateOf, actionOf, gamma, lam, pSurv, Fin.ext_iff] <;>
    norm_num

lemma B_mul_B_inv (i : Fin 2) : B_mat i * B_inv i = 1 := by
  rw [B_mat_eq_explicit]
  ext r c
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    simp only [B_mat_explicit, B_mat0, B_mat1, B_inv, B_inv0, B_inv1,
      Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_four, Fin.ext_iff] <;>
    norm_num

lemma B_inv_mul_B (i : Fin 2) : B_inv i * B_mat i = 1 := by
  rw [B_mat_eq_explicit]
  ext r c
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    simp only [B_mat_explicit, B_mat0, B_mat1, B_inv, B_inv0, B_inv1,
      Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_four, Fin.ext_iff] <;>
    norm_num

lemma drift_formula_mode (i : Fin 2) (y : Fin 4 → ℝ) :
    (fun x => D_vec i x * (B_inv i).mulVec (T_pi (piMode i) (Q_bar + y) - (Q_bar + y)) x) =
      f_drift i (Q_bar + y) := by
  fin_cases i <;>
  · ext x
    have hsub : (Q_bar + y) - Q_bar = y := add_sub_cancel_left Q_bar y
    rw [f_drift, hsub]
    fin_cases x <;>
      simp only [D_vec, B_inv, B_inv0, B_inv1, J_mat, v0, T_pi, P_op_eq_pSurv, V_pi, piMode,
        Q_bar, reward, nextState, saOf, gamma, pSurv, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Fin.sum_univ_two,
        Fin.sum_univ_four] <;>
      ring

-- Section 5: Euclidean Norms on R^3 and R^4 and Cauchy-Schwarz Helpers

def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def sqNorm3 (u : Fin 3 → ℝ) : ℝ :=
  dot3 u u

def norm3 (u : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (sqNorm3 u)

def dot4 (u v : Fin 4 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

def sqNorm4 (u : Fin 4 → ℝ) : ℝ :=
  dot4 u u

def norm4 (u : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (sqNorm4 u)

def frobSq33 (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (M i j) ^ 2

def frobSq34 (M : Matrix (Fin 3) (Fin 4) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 4, (M i j) ^ 2

lemma sqNorm3_nonneg (u : Fin 3 → ℝ) : 0 ≤ sqNorm3 u := by
  simp only [sqNorm3, dot3]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

lemma norm3_nonneg (u : Fin 3 → ℝ) : 0 ≤ norm3 u :=
  Real.sqrt_nonneg _

lemma norm3_sq (u : Fin 3 → ℝ) : (norm3 u) ^ 2 = sqNorm3 u :=
  Real.sq_sqrt (sqNorm3_nonneg u)

lemma sqNorm4_nonneg (u : Fin 4 → ℝ) : 0 ≤ sqNorm4 u := by
  simp only [sqNorm4, dot4]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]

lemma norm4_nonneg (u : Fin 4 → ℝ) : 0 ≤ norm4 u :=
  Real.sqrt_nonneg _

lemma norm4_sq (u : Fin 4 → ℝ) : (norm4 u) ^ 2 = sqNorm4 u :=
  Real.sq_sqrt (sqNorm4_nonneg u)

lemma dot3_sq_le (u v : Fin 3 → ℝ) : (dot3 u v) ^ 2 ≤ sqNorm3 u * sqNorm3 v := by
  have h : sqNorm3 u * sqNorm3 v - (dot3 u v) ^ 2 =
      (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 +
        (u 1 * v 2 - u 2 * v 1) ^ 2 := by
    simp only [sqNorm3, dot3]
    ring
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 0 * v 2 - u 2 * v 0),
    sq_nonneg (u 1 * v 2 - u 2 * v 1)]

lemma abs_dot3_le (u v : Fin 3 → ℝ) : |dot3 u v| ≤ norm3 u * norm3 v := by
  have h1 : |dot3 u v| ^ 2 ≤ (norm3 u * norm3 v) ^ 2 := by
    rw [sq_abs, mul_pow, norm3_sq, norm3_sq]
    exact dot3_sq_le u v
  exact le_of_sq_le_sq h1 (mul_nonneg (norm3_nonneg u) (norm3_nonneg v))

lemma dot4_sq_le (u v : Fin 4 → ℝ) : (dot4 u v) ^ 2 ≤ sqNorm4 u * sqNorm4 v := by
  have h : sqNorm4 u * sqNorm4 v - (dot4 u v) ^ 2 =
      (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 +
        (u 0 * v 3 - u 3 * v 0) ^ 2 + (u 1 * v 2 - u 2 * v 1) ^ 2 +
        (u 1 * v 3 - u 3 * v 1) ^ 2 + (u 2 * v 3 - u 3 * v 2) ^ 2 := by
    simp only [sqNorm4, dot4]
    ring
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 0 * v 2 - u 2 * v 0),
    sq_nonneg (u 0 * v 3 - u 3 * v 0), sq_nonneg (u 1 * v 2 - u 2 * v 1),
    sq_nonneg (u 1 * v 3 - u 3 * v 1), sq_nonneg (u 2 * v 3 - u 3 * v 2)]

lemma abs_dot4_le (u v : Fin 4 → ℝ) : |dot4 u v| ≤ norm4 u * norm4 v := by
  have h1 : |dot4 u v| ^ 2 ≤ (norm4 u * norm4 v) ^ 2 := by
    rw [sq_abs, mul_pow, norm4_sq, norm4_sq]
    exact dot4_sq_le u v
  exact le_of_sq_le_sq h1 (mul_nonneg (norm4_nonneg u) (norm4_nonneg v))

lemma norm3_add_le (u v : Fin 3 → ℝ) : norm3 (u + v) ≤ norm3 u + norm3 v := by
  have hsq : sqNorm3 (u + v) = sqNorm3 u + 2 * dot3 u v + sqNorm3 v := by
    simp only [sqNorm3, dot3, Pi.add_apply]
    ring
  have hle : (norm3 (u + v)) ^ 2 ≤ (norm3 u + norm3 v) ^ 2 := by
    rw [norm3_sq, hsq]
    have hd : dot3 u v ≤ norm3 u * norm3 v := le_trans (le_abs_self _) (abs_dot3_le u v)
    nlinarith [norm3_sq u, norm3_sq v]
  exact le_of_sq_le_sq hle (add_nonneg (norm3_nonneg u) (norm3_nonneg v))

lemma norm3_neg (u : Fin 3 → ℝ) : norm3 (-u) = norm3 u := by
  have h : sqNorm3 (-u) = sqNorm3 u := by
    simp only [sqNorm3, dot3, Pi.neg_apply]
    ring
  simp only [norm3, h]

lemma norm3_sub_le (u v : Fin 3 → ℝ) : norm3 (u - v) ≤ norm3 u + norm3 v := by
  rw [sub_eq_add_neg]
  exact le_trans (norm3_add_le u (-v)) (by rw [norm3_neg])

lemma norm3_sub_ge (u v : Fin 3 → ℝ) : norm3 u - norm3 v ≤ norm3 (u - v) := by
  have h : u = (u - v) + v := by abel
  have hle : norm3 u ≤ norm3 (u - v) + norm3 v := by
    conv_lhs => rw [h]
    exact norm3_add_le (u - v) v
  linarith

lemma norm3_smul (a : ℝ) (u : Fin 3 → ℝ) : norm3 (a • u) = |a| * norm3 u := by
  have hsq : sqNorm3 (a • u) = a ^ 2 * sqNorm3 u := by
    simp only [sqNorm3, dot3, Pi.smul_apply, smul_eq_mul]
    ring
  rw [norm3, hsq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, norm3]

lemma norm3_le_of_sqNorm3_le {u : Fin 3 → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : sqNorm3 u ≤ c ^ 2) :
    norm3 u ≤ c := by
  exact le_of_sq_le_sq (by rw [norm3_sq]; exact h) hc

lemma norm4_le_of_sqNorm4_le {u : Fin 4 → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : sqNorm4 u ≤ c ^ 2) :
    norm4 u ≤ c := by
  exact le_of_sq_le_sq (by rw [norm4_sq]; exact h) hc

lemma sqNorm3_mulVec_le (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    sqNorm3 (M.mulVec v) ≤ frobSq33 M * sqNorm3 v := by
  have hrow : ∀ i : Fin 3, (M.mulVec v i) ^ 2 ≤ sqNorm3 (fun j => M i j) * sqNorm3 v := fun i => by
    have heq : M.mulVec v i = dot3 (fun j => M i j) v := by
      simp only [Matrix.mulVec, dotProduct, dot3, Fin.sum_univ_three]
    rw [heq]
    exact dot3_sq_le (fun j => M i j) v
  have hsum : frobSq33 M =
      sqNorm3 (fun j => M 0 j) + sqNorm3 (fun j => M 1 j) + sqNorm3 (fun j => M 2 j) := by
    simp only [frobSq33, sqNorm3, dot3, Fin.sum_univ_three]
    ring
  have hlhs : sqNorm3 (M.mulVec v) =
      (M.mulVec v 0) ^ 2 + (M.mulVec v 1) ^ 2 + (M.mulVec v 2) ^ 2 := by
    simp only [sqNorm3, dot3]
    ring
  rw [hlhs, hsum]
  nlinarith [hrow 0, hrow 1, hrow 2]

lemma norm3_mulVec_le {M : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hM : frobSq33 M ≤ c ^ 2) (v : Fin 3 → ℝ) :
    norm3 (M.mulVec v) ≤ c * norm3 v := by
  have h1 : (norm3 (M.mulVec v)) ^ 2 ≤ (c * norm3 v) ^ 2 := by
    rw [norm3_sq, mul_pow, norm3_sq]
    exact le_trans (sqNorm3_mulVec_le M v)
      (mul_le_mul_of_nonneg_right hM (sqNorm3_nonneg v))
  exact le_of_sq_le_sq h1 (mul_nonneg hc (norm3_nonneg v))

lemma sqNorm3_mulVec34_le (M : Matrix (Fin 3) (Fin 4) ℝ) (v : Fin 4 → ℝ) :
    sqNorm3 (M.mulVec v) ≤ frobSq34 M * sqNorm4 v := by
  have hrow : ∀ i : Fin 3, (M.mulVec v i) ^ 2 ≤ sqNorm4 (fun j => M i j) * sqNorm4 v := fun i => by
    have heq : M.mulVec v i = dot4 (fun j => M i j) v := by
      simp only [Matrix.mulVec, dotProduct, dot4, Fin.sum_univ_four]
    rw [heq]
    exact dot4_sq_le (fun j => M i j) v
  have hsum : frobSq34 M =
      sqNorm4 (fun j => M 0 j) + sqNorm4 (fun j => M 1 j) + sqNorm4 (fun j => M 2 j) := by
    simp only [frobSq34, sqNorm4, dot4, Fin.sum_univ_three, Fin.sum_univ_four]
    ring
  have hlhs : sqNorm3 (M.mulVec v) =
      (M.mulVec v 0) ^ 2 + (M.mulVec v 1) ^ 2 + (M.mulVec v 2) ^ 2 := by
    simp only [sqNorm3, dot3]
    ring
  rw [hlhs, hsum]
  nlinarith [hrow 0, hrow 1, hrow 2]

lemma norm3_mulVec34_le {M : Matrix (Fin 3) (Fin 4) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hM : frobSq34 M ≤ c ^ 2) (v : Fin 4 → ℝ) :
    norm3 (M.mulVec v) ≤ c * norm4 v := by
  have h1 : (norm3 (M.mulVec v)) ^ 2 ≤ (c * norm4 v) ^ 2 := by
    rw [norm3_sq, mul_pow, norm4_sq]
    exact le_trans (sqNorm3_mulVec34_le M v)
      (mul_le_mul_of_nonneg_right hM (sqNorm4_nonneg v))
  exact le_of_sq_le_sq h1 (mul_nonneg hc (norm4_nonneg v))

lemma abs_apply_le_norm3 (u : Fin 3 → ℝ) (i : Fin 3) : |u i| ≤ norm3 u := by
  have h : |u i| ^ 2 ≤ (norm3 u) ^ 2 := by
    rw [sq_abs, norm3_sq]
    fin_cases i
    · change (u 0) ^ 2 ≤ sqNorm3 u
      simp only [sqNorm3, dot3]; nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
    · change (u 1) ^ 2 ≤ sqNorm3 u
      simp only [sqNorm3, dot3]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 2)]
    · change (u 2) ^ 2 ≤ sqNorm3 u
      simp only [sqNorm3, dot3]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  exact le_of_sq_le_sq h (norm3_nonneg u)

lemma abs_apply_le_norm4 (u : Fin 4 → ℝ) (i : Fin 4) : |u i| ≤ norm4 u := by
  have h : |u i| ^ 2 ≤ (norm4 u) ^ 2 := by
    rw [sq_abs, norm4_sq]
    fin_cases i
    · change (u 0) ^ 2 ≤ sqNorm4 u
      simp only [sqNorm4, dot4]; nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
    · change (u 1) ^ 2 ≤ sqNorm4 u
      simp only [sqNorm4, dot4]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 2), sq_nonneg (u 3)]
    · change (u 2) ^ 2 ≤ sqNorm4 u
      simp only [sqNorm4, dot4]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 3)]
    · change (u 3) ^ 2 ≤ sqNorm4 u
      simp only [sqNorm4, dot4]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  exact le_of_sq_le_sq h (norm4_nonneg u)

lemma norm4_add_le (u v : Fin 4 → ℝ) : norm4 (u + v) ≤ norm4 u + norm4 v := by
  have hsq : sqNorm4 (u + v) = sqNorm4 u + 2 * dot4 u v + sqNorm4 v := by
    simp only [sqNorm4, dot4, Pi.add_apply]
    ring
  have hle : (norm4 (u + v)) ^ 2 ≤ (norm4 u + norm4 v) ^ 2 := by
    rw [norm4_sq, hsq]
    have hd : dot4 u v ≤ norm4 u * norm4 v := le_trans (le_abs_self _) (abs_dot4_le u v)
    nlinarith [norm4_sq u, norm4_sq v]
  exact le_of_sq_le_sq hle (add_nonneg (norm4_nonneg u) (norm4_nonneg v))

lemma norm4_smul (a : ℝ) (u : Fin 4 → ℝ) : norm4 (a • u) = |a| * norm4 u := by
  have hsq : sqNorm4 (a • u) = a ^ 2 * sqNorm4 u := by
    simp only [sqNorm4, dot4, Pi.smul_apply, smul_eq_mul]
    ring
  rw [norm4, hsq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, norm4]

lemma norm4_le_l1 (u : Fin 4 → ℝ) : norm4 u ≤ ∑ x : Fin 4, |u x| := by
  have hnonneg : 0 ≤ ∑ x : Fin 4, |u x| :=
    Finset.sum_nonneg fun x _ => abs_nonneg (u x)
  have hsq : sqNorm4 u ≤ (∑ x : Fin 4, |u x|) ^ 2 := by
    simp only [sqNorm4, dot4, Fin.sum_univ_four]
    have ha0 := abs_nonneg (u 0)
    have ha1 := abs_nonneg (u 1)
    have ha2 := abs_nonneg (u 2)
    have ha3 := abs_nonneg (u 3)
    have hs0 : u 0 * u 0 = |u 0| ^ 2 := by rw [← sq, sq_abs]
    have hs1 : u 1 * u 1 = |u 1| ^ 2 := by rw [← sq, sq_abs]
    have hs2 : u 2 * u 2 = |u 2| ^ 2 := by rw [← sq, sq_abs]
    have hs3 : u 3 * u 3 = |u 3| ^ 2 := by rw [← sq, sq_abs]
    rw [hs0, hs1, hs2, hs3]
    nlinarith
  exact norm4_le_of_sqNorm4_le hnonneg hsq

-- Section 6: Adapted Sliding Coordinates, Exact Matrices, and Sum-of-Squares Coercivity

def tRow (j : Fin 4) : ℝ :=
  match j.1 with
  | 0 => -6 / 61
  | 1 => 6 / 61
  | _ => 0

def tCoord (y : Fin 4 → ℝ) : ℝ := dot4 tRow y

def PiMat : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun r c =>
    match r.1 with
    | 0 => match c.1 with | 0 => -35 / 61 | 1 => 96 / 61 | _ => 0
    | 1 => match c.1 with | 0 => -290 / 61 | 1 => 290 / 61 | 2 => 1 | _ => 0
    | _ => match c.1 with | 0 => -28 / 61 | 1 => 28 / 61 | 3 => 1 | _ => 0

def hCoord (y : Fin 4 → ℝ) : Fin 3 → ℝ := PiMat.mulVec y

def embed3 (h : Fin 3 → ℝ) (x : Fin 4) : ℝ :=
  match x.1 with
  | 0 | 1 => h 0
  | 2 => h 1
  | _ => h 2

def signMode (i : Fin 2) : ℝ :=
  match i.1 with
  | 0 => 1
  | _ => -1

def A_mat0 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c =>
    match r.1 with
    | 0 => match c.1 with | 0 => -812 / 61 | 1 => 448 / 61 | _ => 0
    | 1 => match c.1 with | 0 => -16327 / 549 | 1 => 3335 / 549 | _ => 0
    | _ => match c.1 with | 0 => -24577 / 7320 | 1 => 392 / 183 | _ => -7 / 12

def A_mat1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c =>
    match r.1 with
    | 0 => match c.1 with | 0 => 87 / 61 | 1 => -48 / 61 | _ => 0
    | 1 => match c.1 with | 0 => 1235 / 61 | 1 => -877 / 61 | _ => 0
    | _ => match c.1 with | 0 => 249 / 122 | 1 => -192 / 305 | _ => -1

def A_mat (i : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  match i.1 with
  | 0 => A_mat0
  | _ => A_mat1

def A_slide : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c =>
    match r.1 with
    | 0 => match c.1 with | 0 => -725 / 122 | 1 => 200 / 61 | _ => 0
    | 1 => match c.1 with | 0 => -2606 / 549 | 1 => -2279 / 549 | _ => 0
    | _ => match c.1 with | 0 => -9637 / 14640 | 1 => 692 / 915 | _ => -19 / 24

def Delta_A : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c =>
    match r.1 with
    | 0 => match c.1 with | 0 => -899 / 122 | 1 => 248 / 61 | _ => 0
    | 1 => match c.1 with | 0 => -13721 / 549 | 1 => 5614 / 549 | _ => 0
    | _ => match c.1 with | 0 => -39517 / 14640 | 1 => 1268 / 915 | _ => 5 / 24

def b_vec (i : Fin 2) (r : Fin 3) : ℝ :=
  match i.1 with
  | 0 => match r.1 with | 0 => -20048 / 61 | 1 => -628604 / 1647 | _ => -557431 / 5490
  | _ => match r.1 with | 0 => -645 / 122 | 1 => 104965 / 366 | _ => -3523 / 732

def c_vec (i : Fin 2) (r : Fin 3) : ℝ :=
  match i.1 with
  | 0 => match r.1 with | 0 => -477 / 610 | 1 => 28 / 61 | _ => 0
  | _ => match r.1 with | 0 => 49 / 122 | 1 => -76 / 305 | _ => 0

def kappa (i : Fin 2) : ℝ :=
  match i.1 with
  | 0 => -6509 / 305
  | _ => 903 / 244

def K_mat (i : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  kappa i • Delta_A + Delta_A * A_mat i

def DeltaA_b (i : Fin 2) : Fin 3 → ℝ :=
  Delta_A.mulVec (b_vec i)

lemma tCoord_eq (y : Fin 4 → ℝ) : tCoord y = -(6 / 61 : ℝ) * (y 0 - y 1) := by
  simp only [tCoord, dot4, tRow]
  ring

lemma tCoord_add (u v : Fin 4 → ℝ) : tCoord (u + v) = tCoord u + tCoord v := by
  simp only [tCoord_eq, Pi.add_apply]
  ring

lemma hCoord_add (u v : Fin 4 → ℝ) : hCoord (u + v) = hCoord u + hCoord v := by
  simp only [hCoord, Matrix.mulVec_add]

lemma y_decomp (y : Fin 4 → ℝ) : y = embed3 (hCoord y) + tCoord y • v0 := by
  ext x
  fin_cases x
  · change y 0 = (embed3 (hCoord y) + tCoord y • v0) 0
    simp only [embed3, hCoord, tCoord_eq, PiMat, v0, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  · change y 1 = (embed3 (hCoord y) + tCoord y • v0) 1
    simp only [embed3, hCoord, tCoord_eq, PiMat, v0, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  · change y 2 = (embed3 (hCoord y) + tCoord y • v0) 2
    simp only [embed3, hCoord, tCoord_eq, PiMat, v0, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  · change y 3 = (embed3 (hCoord y) + tCoord y • v0) 3
    simp only [embed3, hCoord, tCoord_eq, PiMat, v0, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring

lemma A_sub_Delta_eq_A_slide (i : Fin 2) : A_mat i - signMode i • Delta_A = A_slide := by
  ext r c
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, A_mat, A_mat0, A_mat1,
      Delta_A, A_slide, signMode, Matrix.of_apply] <;>
    norm_num

lemma h_drift_eq (i : Fin 2) (y : Fin 4 → ℝ) :
    hCoord (f_drift i (Q_bar + y)) = (A_mat i).mulVec (hCoord y) + tCoord y • b_vec i := by
  fin_cases i
  · ext r
    have hsub : (Q_bar + y) - Q_bar = y := add_sub_cancel_left Q_bar y
    rw [f_drift, hsub]
    fin_cases r <;>
      simp only [hCoord, tCoord_eq, PiMat, A_mat, A_mat0, b_vec, J_mat, v0, Matrix.mulVec,
        dotProduct, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_three, Fin.sum_univ_four] <;>
      ring
  · ext r
    have hsub : (Q_bar + y) - Q_bar = y := add_sub_cancel_left Q_bar y
    rw [f_drift, hsub]
    fin_cases r <;>
      simp only [hCoord, tCoord_eq, PiMat, A_mat, A_mat1, b_vec, J_mat, v0, Matrix.mulVec,
        dotProduct, Matrix.of_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_three, Fin.sum_univ_four] <;>
      ring

lemma t_drift_eq (i : Fin 2) (y : Fin 4 → ℝ) :
    tCoord (f_drift i (Q_bar + y)) =
      signMode i + dot3 (c_vec i) (hCoord y) + kappa i * tCoord y := by
  have hsub : (Q_bar + y) - Q_bar = y := add_sub_cancel_left Q_bar y
  fin_cases i
  · rw [f_drift, hsub]
    simp only [tCoord_eq, hCoord, PiMat, signMode, c_vec, kappa, dot3, J_mat, v0,
      Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, Fin.sum_univ_four]
    ring
  · rw [f_drift, hsub]
    simp only [tCoord_eq, hCoord, PiMat, signMode, c_vec, kappa, dot3, J_mat, v0,
      Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, Pi.neg_apply, Fin.sum_univ_four]
    ring

-- Exact rational norm bounds (all proved on squared norms).

lemma frobSq_Delta_A_le : frobSq33 Delta_A ≤ (29 : ℝ) ^ 2 := by
  simp only [frobSq33, Delta_A, Matrix.of_apply, Fin.sum_univ_three]
  norm_num

lemma frobSq_A_slide_le : frobSq33 A_slide ≤ (10 : ℝ) ^ 2 := by
  simp only [frobSq33, A_slide, Matrix.of_apply, Fin.sum_univ_three]
  norm_num

lemma norm3_b_vec_le (i : Fin 2) : norm3 (b_vec i) ≤ 514 := by
  apply norm3_le_of_sqNorm3_le (by norm_num)
  fin_cases i <;> simp only [sqNorm3, dot3, b_vec] <;> norm_num

lemma norm3_c_vec_le (i : Fin 2) : norm3 (c_vec i) ≤ 1 := by
  apply norm3_le_of_sqNorm3_le (by norm_num)
  fin_cases i <;> simp only [sqNorm3, dot3, c_vec] <;> norm_num

lemma abs_kappa_le (i : Fin 2) : |kappa i| ≤ 22 := by
  fin_cases i <;> simp only [kappa] <;> norm_num

lemma frobSq_K_mat_le (i : Fin 2) : frobSq33 (K_mat i) ≤ (684 : ℝ) ^ 2 := by
  fin_cases i <;>
    simp only [frobSq33, K_mat, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, kappa, Delta_A, A_mat, A_mat0, A_mat1, Matrix.of_apply, Fin.sum_univ_three] <;>
    norm_num

lemma norm3_DeltaA_b_le (i : Fin 2) : norm3 (DeltaA_b i) ≤ 4411 := by
  apply norm3_le_of_sqNorm3_le (by norm_num)
  fin_cases i <;>
    simp only [sqNorm3, dot3, DeltaA_b, Delta_A, b_vec, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fin.sum_univ_three] <;>
    norm_num

lemma frobSq_PiMat_le : frobSq34 PiMat ≤ (8 : ℝ) ^ 2 := by
  simp only [frobSq34, PiMat, Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_four]
  norm_num

lemma norm4_tRow_le : norm4 tRow ≤ 1 / 7 := by
  apply norm4_le_of_sqNorm4_le (by norm_num)
  simp only [sqNorm4, dot4, tRow]
  norm_num

lemma norm3_hCoord_le (Δ : Fin 4 → ℝ) : norm3 (hCoord Δ) ≤ 8 * norm4 Δ :=
  norm3_mulVec34_le (by norm_num) frobSq_PiMat_le Δ

lemma abs_tCoord_le (Δ : Fin 4 → ℝ) : |tCoord Δ| ≤ (1 / 7 : ℝ) * norm4 Δ := by
  calc
    |tCoord Δ| = |dot4 tRow Δ| := rfl
    _ ≤ norm4 tRow * norm4 Δ := abs_dot4_le tRow Δ
    _ ≤ (1 / 7 : ℝ) * norm4 Δ := mul_le_mul_of_nonneg_right norm4_tRow_le (norm4_nonneg Δ)

-- Exact LDL^T sum-of-squares coercivity for A_slide (Lemma 4 Step 1).
lemma A_slide_coercive (h : Fin 3 → ℝ) :
    2 * dot3 h (A_slide.mulVec h) ≤ -(7 / 5 : ℝ) * sqNorm3 h := by
  have hSOS :
      -(2 * dot3 h (A_slide.mulVec h) + (7 / 5 : ℝ) * sqNorm3 h) =
        (3198 / 305 : ℝ) * (h 0 + (155 / 1107 : ℝ) * h 1 + (9637 / 153504 : ℝ) * h 2) ^ 2 +
        (20349679 / 3038715 : ℝ) * (h 1 - (41251317 / 325594864 : ℝ) * h 2) ^ 2 +
        (70119265483 / 2031711951360 : ℝ) * (h 2) ^ 2 := by
    simp only [dot3, sqNorm3, A_slide, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_three]
    ring
  have hnonneg :
      0 ≤ (3198 / 305 : ℝ) * (h 0 + (155 / 1107 : ℝ) * h 1 + (9637 / 153504 : ℝ) * h 2) ^ 2 +
        (20349679 / 3038715 : ℝ) * (h 1 - (41251317 / 325594864 : ℝ) * h 2) ^ 2 +
        (70119265483 / 2031711951360 : ℝ) * (h 2) ^ 2 := by
    positivity
  linarith

-- Section 7: Degree-4 Polynomial Lyapunov Function L, Exact Increment, and Lemma 4 & Lemma 5(1)

def M_lyap : ℝ := 10000
def r0 : ℝ := 1 / 1000000

def Phi (y : Fin 4 → ℝ) : Fin 3 → ℝ :=
  hCoord y - tCoord y • Delta_A.mulVec (hCoord y)

def L_lyap (y : Fin 4 → ℝ) : ℝ :=
  sqNorm3 (Phi y) + M_lyap * (tCoord y) ^ 2

def Omega : Set (Fin 4 → ℝ) :=
  {y | L_lyap y ≤ r0}

def U1 (y Δ : Fin 4 → ℝ) : Fin 3 → ℝ :=
  hCoord Δ - tCoord y • Delta_A.mulVec (hCoord Δ) - tCoord Δ • Delta_A.mulVec (hCoord y)

def U2 (Δ : Fin 4 → ℝ) : Fin 3 → ℝ :=
  -(tCoord Δ) • Delta_A.mulVec (hCoord Δ)

def gradL (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun j => 2 * dot3 (Phi y) (U1 y (Pi.single j 1)) +
    2 * M_lyap * tCoord y * tCoord (Pi.single j 1)

def R2 (y Δ : Fin 4 → ℝ) : ℝ :=
  2 * dot3 (Phi y) (U2 Δ) + sqNorm3 (U1 y Δ) + M_lyap * (tCoord Δ) ^ 2 +
    2 * dot3 (U1 y Δ) (U2 Δ) + sqNorm3 (U2 Δ)

lemma L_lyap_nonneg (y : Fin 4 → ℝ) : 0 ≤ L_lyap y := by
  simp only [L_lyap, M_lyap]
  nlinarith [sqNorm3_nonneg (Phi y), sq_nonneg (tCoord y)]

lemma L_lyap_zero : L_lyap 0 = 0 := by
  simp only [L_lyap, Phi, hCoord, tCoord_eq, sqNorm3, dot3, PiMat, Matrix.mulVec, dotProduct,
    Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
    Fin.sum_univ_four]
  ring

lemma zero_mem_Omega : (0 : Fin 4 → ℝ) ∈ Omega := by
  simp only [Omega, Set.mem_setOf_eq, L_lyap_zero, r0]
  norm_num

lemma Phi_add (y Δ : Fin 4 → ℝ) : Phi (y + Δ) = Phi y + U1 y Δ + U2 Δ := by
  ext i
  simp only [Phi, U1, U2, hCoord_add, tCoord_add, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

lemma dot4_gradL (y Δ : Fin 4 → ℝ) :
    dot4 (gradL y) Δ = 2 * dot3 (Phi y) (U1 y Δ) + 2 * M_lyap * tCoord y * tCoord Δ := by
  have hU : ∀ i : Fin 3,
      U1 y Δ i = Δ 0 * U1 y (Pi.single 0 1) i + Δ 1 * U1 y (Pi.single 1 1) i +
        Δ 2 * U1 y (Pi.single 2 1) i + Δ 3 * U1 y (Pi.single 3 1) i := by
    intro i
    fin_cases i <;>
      simp only [U1, hCoord, tCoord_eq, PiMat, Delta_A, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Fin.sum_univ_three, Fin.sum_univ_four, Fin.reduceEq, ↓reduceIte] <;>
      ring
  have ht :
      tCoord Δ = Δ 0 * tCoord (Pi.single 0 1) + Δ 1 * tCoord (Pi.single 1 1) +
        Δ 2 * tCoord (Pi.single 2 1) + Δ 3 * tCoord (Pi.single 3 1) := by
    simp only [tCoord_eq, Pi.single_apply, Fin.reduceEq, ↓reduceIte]
    ring
  simp only [dot4, gradL, dot3]
  rw [hU 0, hU 1, hU 2, ht]
  ring

lemma L_lyap_increment (y Δ : Fin 4 → ℝ) :
    L_lyap (y + Δ) - L_lyap y = dot4 (gradL y) Δ + R2 y Δ := by
  rw [dot4_gradL]
  simp only [L_lyap, Phi_add, tCoord_add, R2, sqNorm3, dot3, Pi.add_apply]
  ring

-- Lemma 4(1): Coordinate bounds on Omega.

lemma Omega_t_bound {y : Fin 4 → ℝ} (hy : y ∈ Omega) :
    |tCoord y| ≤ 1 / 100000 := by
  have hsq : (tCoord y) ^ 2 ≤ (1 / 100000 : ℝ) ^ 2 := by
    have hL : sqNorm3 (Phi y) + M_lyap * (tCoord y) ^ 2 ≤ r0 := hy
    have hphi := sqNorm3_nonneg (Phi y)
    simp only [M_lyap, r0] at hL
    nlinarith
  exact le_of_sq_le_sq (by rw [sq_abs]; exact hsq) (by norm_num)

lemma Omega_Phi_norm_bound {y : Fin 4 → ℝ} (hy : y ∈ Omega) :
    norm3 (Phi y) ≤ 1 / 1000 := by
  apply norm3_le_of_sqNorm3_le (by norm_num)
  have hL : sqNorm3 (Phi y) + M_lyap * (tCoord y) ^ 2 ≤ r0 := hy
  simp only [M_lyap, r0] at hL
  nlinarith [sq_nonneg (tCoord y)]

lemma Omega_Phi_equiv_h {y : Fin 4 → ℝ} (hy : y ∈ Omega) :
    (1 / 2 : ℝ) * norm3 (hCoord y) ≤ norm3 (Phi y) ∧
      norm3 (Phi y) ≤ (3 / 2 : ℝ) * norm3 (hCoord y) := by
  have ht : |tCoord y| ≤ 1 / 100000 := Omega_t_bound hy
  have hDA : norm3 (Delta_A.mulVec (hCoord y)) ≤ 29 * norm3 (hCoord y) :=
    norm3_mulVec_le (by norm_num) frobSq_Delta_A_le (hCoord y)
  have hterm : norm3 (tCoord y • Delta_A.mulVec (hCoord y)) ≤ (1 / 2 : ℝ) * norm3 (hCoord y) := by
    rw [norm3_smul]
    calc
      |tCoord y| * norm3 (Delta_A.mulVec (hCoord y))
          ≤ (1 / 100000 : ℝ) * (29 * norm3 (hCoord y)) :=
            mul_le_mul ht hDA (norm3_nonneg _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * norm3 (hCoord y) := by nlinarith [norm3_nonneg (hCoord y)]
  constructor
  · have hsub := norm3_sub_ge (hCoord y) (tCoord y • Delta_A.mulVec (hCoord y))
    change norm3 (hCoord y) - norm3 (tCoord y • Delta_A.mulVec (hCoord y)) ≤ norm3 (Phi y) at hsub
    linarith
  · have hsub := norm3_sub_le (hCoord y) (tCoord y • Delta_A.mulVec (hCoord y))
    change norm3 (Phi y) ≤ norm3 (hCoord y) + norm3 (tCoord y • Delta_A.mulVec (hCoord y)) at hsub
    linarith

lemma Omega_h_bound {y : Fin 4 → ℝ} (hy : y ∈ Omega) :
    norm3 (hCoord y) ≤ 1 / 500 := by
  have h1 := (Omega_Phi_equiv_h hy).1
  have h2 := Omega_Phi_norm_bound hy
  linarith

lemma Omega_L_lower_bound {y : Fin 4 → ℝ} (hy : y ∈ Omega) :
    (1 / 4 : ℝ) * sqNorm3 (hCoord y) + M_lyap * (tCoord y) ^ 2 ≤ L_lyap y := by
  have h1 := (Omega_Phi_equiv_h hy).1
  have hsq : (1 / 4 : ℝ) * sqNorm3 (hCoord y) ≤ sqNorm3 (Phi y) := by
    have h2 : ((1 / 2 : ℝ) * norm3 (hCoord y)) ^ 2 ≤ (norm3 (Phi y)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) (norm3_nonneg _)) h1 2
    rw [mul_pow, norm3_sq, norm3_sq] at h2
    nlinarith
  simp only [L_lyap]
  linarith

lemma Omega_supNorm_bound {y : Fin 4 → ℝ} (hy : y ∈ Omega) :
    supNorm y ≤ 149 / 60000 := by
  have hh := Omega_h_bound hy
  have ht := Omega_t_bound hy
  have h0 : |hCoord y 0| ≤ 1 / 500 := le_trans (abs_apply_le_norm3 (hCoord y) 0) hh
  have h1 : |hCoord y 1| ≤ 1 / 500 := le_trans (abs_apply_le_norm3 (hCoord y) 1) hh
  have h2 : |hCoord y 2| ≤ 1 / 500 := le_trans (abs_apply_le_norm3 (hCoord y) 2) hh
  rw [supNorm_le_iff]
  intro x
  have hdec := congr_fun (y_decomp y) x
  rw [hdec]
  fin_cases x
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, embed3, v0]
    calc
      |hCoord y 0 + tCoord y * -16| ≤ |hCoord y 0| + |tCoord y * -16| := abs_add_le _ _
      _ = |hCoord y 0| + |tCoord y| * 16 := by rw [abs_mul]; norm_num
      _ ≤ 1 / 500 + (1 / 100000) * 16 := by linarith
      _ ≤ 149 / 60000 := by norm_num
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, embed3, v0]
    calc
      |hCoord y 0 + tCoord y * (-35 / 6)| ≤ |hCoord y 0| + |tCoord y * (-35 / 6)| := abs_add_le _ _
      _ = |hCoord y 0| + |tCoord y| * (35 / 6) := by rw [abs_mul]; norm_num
      _ ≤ 1 / 500 + (1 / 100000) * (35 / 6) := by linarith
      _ ≤ 149 / 60000 := by norm_num
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, embed3, v0]
    calc
      |hCoord y 1 + tCoord y * (-145 / 3)| ≤ |hCoord y 1| + |tCoord y * (-145 / 3)| :=
        abs_add_le _ _
      _ = |hCoord y 1| + |tCoord y| * (145 / 3) := by rw [abs_mul]; norm_num
      _ ≤ 1 / 500 + (1 / 100000) * (145 / 3) := by linarith
      _ = 149 / 60000 := by norm_num
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, embed3, v0]
    calc
      |hCoord y 2 + tCoord y * (-14 / 3)| ≤ |hCoord y 2| + |tCoord y * (-14 / 3)| :=
        abs_add_le _ _
      _ = |hCoord y 2| + |tCoord y| * (14 / 3) := by rw [abs_mul]; norm_num
      _ ≤ 1 / 500 + (1 / 100000) * (14 / 3) := by linarith
      _ ≤ 149 / 60000 := by norm_num

lemma Omega_supNorm_lt_one_hundredth {y : Fin 4 → ℝ} (hy : y ∈ Omega) :
    supNorm y < 1 / 100 :=
  lt_of_le_of_lt (Omega_supNorm_bound hy) (by norm_num)

lemma Omega_Q2_ge_Q3 {y : Fin 4 → ℝ} (hy : y ∈ Omega) :
    (Q_bar + y) 2 ≥ (Q_bar + y) 3 := by
  have hsup := Omega_supNorm_lt_one_hundredth hy
  have hy2 : |y 2| ≤ 1 / 100 := le_of_lt (lt_of_le_of_lt (abs_le_supNorm y 2) hsup)
  have hy3 : |y 3| ≤ 1 / 100 := le_of_lt (lt_of_le_of_lt (abs_le_supNorm y 3) hsup)
  rw [abs_le] at hy2 hy3
  simp only [Pi.add_apply, Q_bar]
  linarith

lemma Omega_dist_Q_star_gt_31 {y : Fin 4 → ℝ} (hy : y ∈ Omega) :
    (31 : ℝ) < supNorm ((Q_bar + y) - Q_star) := by
  have hsup := Omega_supNorm_lt_one_hundredth hy
  have hy2 : |y 2| ≤ 1 / 100 := le_of_lt (lt_of_le_of_lt (abs_le_supNorm y 2) hsup)
  rw [abs_le] at hy2
  have hle : |((Q_bar + y) - Q_star) 2| ≤ supNorm ((Q_bar + y) - Q_star) :=
    abs_le_supNorm _ 2
  have hval : ((Q_bar + y) - Q_star) 2 = y 2 - 590 / 19 := by
    simp only [Pi.sub_apply, Pi.add_apply, Q_bar, Q_star]
    ring
  have hneg : 31 < |((Q_bar + y) - Q_star) 2| := by
    rw [hval, abs_of_neg (by linarith)]
    linarith
  linarith

lemma Omega_Q_supNorm_le_11 {y : Fin 4 → ℝ} (hy : y ∈ Omega) :
    supNorm (Q_bar + y) ≤ 11 := by
  have hqb : supNorm Q_bar = 10 := by
    simp only [supNorm, Q_bar]
    norm_num
  have h1 := supNorm_add_le Q_bar y
  have h2 := Omega_supNorm_lt_one_hundredth hy
  linarith

-- Lemma 4(2): Strict negative drift of L along f_i(Q_bar + y) in both modes.

private lemma U1_f_drift_eq (i : Fin 2) (y : Fin 4 → ℝ) :
    U1 y (f_drift i (Q_bar + y)) =
      A_slide.mulVec (hCoord y) +
      (tCoord y • b_vec i -
        dot3 (c_vec i) (hCoord y) • Delta_A.mulVec (hCoord y) -
        tCoord y • (K_mat i).mulVec (hCoord y) -
        (tCoord y) ^ 2 • DeltaA_b i) := by
  have hA : A_mat i = A_slide + signMode i • Delta_A := by
    have h := A_sub_Delta_eq_A_slide i
    ext r c
    have hrc := congr_fun (congr_fun h r) c
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hrc ⊢
    linarith
  have hK : (K_mat i).mulVec (hCoord y) =
      kappa i • Delta_A.mulVec (hCoord y) + Delta_A.mulVec ((A_mat i).mulVec (hCoord y)) := by
    simp only [K_mat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  simp only [U1, h_drift_eq, t_drift_eq, hK, DeltaA_b]
  rw [hA]
  ext r
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma Lyapunov_negative_drift_mode {i : Fin 2} {y : Fin 4 → ℝ} (hy : y ∈ Omega)
    (hsign : tCoord y * signMode i = -|tCoord y|) :
    dot4 (gradL y) (f_drift i (Q_bar + y)) ≤ -sqNorm3 (hCoord y) - M_lyap * |tCoord y| := by
  set h := hCoord y
  set t := tCoord y
  set RPhi : Fin 3 → ℝ :=
    t • b_vec i - dot3 (c_vec i) h • Delta_A.mulVec h -
      t • (K_mat i).mulVec h - t ^ 2 • DeltaA_b i
  have hU1 : U1 y (f_drift i (Q_bar + y)) = A_slide.mulVec h + RPhi :=
    U1_f_drift_eq i y
  have hgrad :
      dot4 (gradL y) (f_drift i (Q_bar + y)) =
        2 * dot3 h (A_slide.mulVec h) -
        2 * t * dot3 (Delta_A.mulVec h) (A_slide.mulVec h) +
        2 * dot3 h (t • b_vec i) -
        2 * dot3 (c_vec i) h * dot3 h (Delta_A.mulVec h) -
        2 * t * dot3 h ((K_mat i).mulVec h) -
        2 * t ^ 2 * dot3 h (DeltaA_b i) -
        2 * t ^ 2 * dot3 (Delta_A.mulVec h) (b_vec i) +
        2 * t * dot3 (c_vec i) h * dot3 (Delta_A.mulVec h) (Delta_A.mulVec h) +
        2 * t ^ 2 * dot3 (Delta_A.mulVec h) ((K_mat i).mulVec h) +
        2 * t ^ 3 * dot3 (Delta_A.mulVec h) (DeltaA_b i) +
        2 * M_lyap * (t * signMode i) +
        2 * M_lyap * t * dot3 (c_vec i) h +
        2 * M_lyap * kappa i * t ^ 2 := by
    rw [dot4_gradL, hU1, t_drift_eq]
    simp only [Phi, RPhi, dot3, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hgrad, hsign]
  -- Basic norms and bounds on Omega.
  have hH_le : norm3 h ≤ 1 / 500 := Omega_h_bound hy
  have hT_le : |t| ≤ 1 / 100000 := Omega_t_bound hy
  have hH_nn : 0 ≤ norm3 h := norm3_nonneg h
  have hT_nn : 0 ≤ |t| := abs_nonneg t
  have hcoerc : 2 * dot3 h (A_slide.mulVec h) ≤ -(7 / 5 : ℝ) * sqNorm3 h :=
    A_slide_coercive h
  have hDAh : norm3 (Delta_A.mulVec h) ≤ 29 * norm3 h :=
    norm3_mulVec_le (by norm_num) frobSq_Delta_A_le h
  have hAsh : norm3 (A_slide.mulVec h) ≤ 10 * norm3 h :=
    norm3_mulVec_le (by norm_num) frobSq_A_slide_le h
  have hKh : norm3 ((K_mat i).mulVec h) ≤ 684 * norm3 h :=
    norm3_mulVec_le (by norm_num) (frobSq_K_mat_le i) h
  have hbi : norm3 (b_vec i) ≤ 514 := norm3_b_vec_le i
  have hci : norm3 (c_vec i) ≤ 1 := norm3_c_vec_le i
  have hki : |kappa i| ≤ 22 := abs_kappa_le i
  have hdabi : norm3 (DeltaA_b i) ≤ 4411 := norm3_DeltaA_b_le i
  have hch : |dot3 (c_vec i) h| ≤ norm3 h := by
    calc |dot3 (c_vec i) h| ≤ norm3 (c_vec i) * norm3 h := abs_dot3_le _ _
      _ ≤ 1 * norm3 h := mul_le_mul_of_nonneg_right hci hH_nn
      _ = norm3 h := one_mul _
  -- Term-by-term bounds (using linear arithmetic to stay fast).
  have h1_bound : ∀ (a c : ℝ), |a| ≤ c → -2 * a ≤ 2 * c := fun a c h => by
    have := neg_le_abs a; linarith
  have h2_bound : ∀ (a c : ℝ), |a| ≤ c → 2 * a ≤ 2 * c := fun a c h => by
    have := le_abs_self a; linarith
  have ht2_le : t ^ 2 ≤ (1 / 100000 : ℝ) * |t| := by
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right hT_le hT_nn
  have hDAh_c : norm3 (Delta_A.mulVec h) ≤ 29 * (1 / 500 : ℝ) := by linarith
  have hAsh_c : norm3 (A_slide.mulVec h) ≤ 10 * (1 / 500 : ℝ) := by linarith
  have hKh_c : norm3 ((K_mat i).mulVec h) ≤ 684 * (1 / 500 : ℝ) := by linarith
  -- 1. The unique t-free remainder term: -2 (c_i . h) (h . Delta_A h) <= (58/500) ||h||^2.
  have ht0 : -2 * dot3 (c_vec i) h * dot3 h (Delta_A.mulVec h) ≤ (58 / 500 : ℝ) * sqNorm3 h := by
    have hhd : |dot3 h (Delta_A.mulVec h)| ≤ 29 * sqNorm3 h := by
      calc |dot3 h (Delta_A.mulVec h)|
          ≤ norm3 h * norm3 (Delta_A.mulVec h) := abs_dot3_le _ _
        _ ≤ norm3 h * (29 * norm3 h) := mul_le_mul_of_nonneg_left hDAh hH_nn
        _ = 29 * (norm3 h) ^ 2 := by ring
        _ = 29 * sqNorm3 h := by rw [norm3_sq]
    have habs : |dot3 (c_vec i) h * dot3 h (Delta_A.mulVec h)| ≤ (29 / 500 : ℝ) * sqNorm3 h := by
      rw [abs_mul]
      calc |dot3 (c_vec i) h| * |dot3 h (Delta_A.mulVec h)|
          ≤ (1 / 500 : ℝ) * (29 * sqNorm3 h) :=
            mul_le_mul (le_trans hch hH_le) hhd (abs_nonneg _) (by norm_num)
        _ = (29 / 500 : ℝ) * sqNorm3 h := by ring
    have h := h1_bound _ _ habs
    linarith
  -- 2. -2 t (Delta_A h . A_slide h) <= 1 * |t|.
  have ht1 : -2 * t * dot3 (Delta_A.mulVec h) (A_slide.mulVec h) ≤ 1 * |t| := by
    have hdot : |dot3 (Delta_A.mulVec h) (A_slide.mulVec h)| ≤ (29 * (1 / 500 : ℝ)) * (10 * (1 / 500 : ℝ)) :=
      le_trans (abs_dot3_le _ _) (mul_le_mul hDAh_c hAsh_c (norm3_nonneg _) (by norm_num))
    have hprod : |t * dot3 (Delta_A.mulVec h) (A_slide.mulVec h)| ≤ |t| * ((29 * (1 / 500 : ℝ)) * (10 * (1 / 500 : ℝ))) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdot hT_nn
    have h := h1_bound _ _ hprod
    linarith
  -- 3. 2 (h . (t b_i)) <= 3 * |t|.
  have ht2 : 2 * dot3 h (t • b_vec i) ≤ 3 * |t| := by
    have heq : dot3 h (t • b_vec i) = t * dot3 h (b_vec i) := by
      simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]
    have hdot : |dot3 h (b_vec i)| ≤ (1 / 500 : ℝ) * 514 :=
      le_trans (abs_dot3_le _ _) (mul_le_mul hH_le hbi (norm3_nonneg _) (by norm_num))
    have hprod : |t * dot3 h (b_vec i)| ≤ |t| * ((1 / 500 : ℝ) * 514) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdot hT_nn
    have h := h2_bound _ _ hprod
    linarith
  -- 4. -2 t (h . K_i h) <= 1 * |t|.
  have ht3 : -2 * t * dot3 h ((K_mat i).mulVec h) ≤ 1 * |t| := by
    have hdot : |dot3 h ((K_mat i).mulVec h)| ≤ (1 / 500 : ℝ) * (684 * (1 / 500 : ℝ)) :=
      le_trans (abs_dot3_le _ _) (mul_le_mul hH_le hKh_c (norm3_nonneg _) (by norm_num))
    have hprod : |t * dot3 h ((K_mat i).mulVec h)| ≤ |t| * ((1 / 500 : ℝ) * (684 * (1 / 500 : ℝ))) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdot hT_nn
    have h := h1_bound _ _ hprod
    linarith
  -- 5. -2 t^2 (h . Delta_A b_i) <= 1 * |t|.
  have ht4 : -2 * t ^ 2 * dot3 h (DeltaA_b i) ≤ 1 * |t| := by
    have hdot : |dot3 h (DeltaA_b i)| ≤ (1 / 500 : ℝ) * 4411 :=
      le_trans (abs_dot3_le _ _) (mul_le_mul hH_le hdabi (norm3_nonneg _) (by norm_num))
    have hprod : |t ^ 2 * dot3 h (DeltaA_b i)| ≤ ((1 / 100000 : ℝ) * |t|) * ((1 / 500 : ℝ) * 4411) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
      exact mul_le_mul ht2_le hdot (abs_nonneg _) (by positivity)
    have h := h1_bound _ _ hprod
    linarith
  -- 6. -2 t^2 (Delta_A h . b_i) <= 1 * |t|.
  have ht5 : -2 * t ^ 2 * dot3 (Delta_A.mulVec h) (b_vec i) ≤ 1 * |t| := by
    have hdot : |dot3 (Delta_A.mulVec h) (b_vec i)| ≤ (29 * (1 / 500 : ℝ)) * 514 :=
      le_trans (abs_dot3_le _ _) (mul_le_mul hDAh_c hbi (norm3_nonneg _) (by norm_num))
    have hprod : |t ^ 2 * dot3 (Delta_A.mulVec h) (b_vec i)| ≤
        ((1 / 100000 : ℝ) * |t|) * ((29 * (1 / 500 : ℝ)) * 514) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
      exact mul_le_mul ht2_le hdot (abs_nonneg _) (by positivity)
    have h := h1_bound _ _ hprod
    linarith
  -- 7. 2 t (c_i . h) ||Delta_A h||^2 <= 1 * |t|.
  have ht6 : 2 * t * dot3 (c_vec i) h * dot3 (Delta_A.mulVec h) (Delta_A.mulVec h) ≤ 1 * |t| := by
    have hsqd : dot3 (Delta_A.mulVec h) (Delta_A.mulVec h) ≤ (29 * (1 / 500 : ℝ)) ^ 2 := by
      have : dot3 (Delta_A.mulVec h) (Delta_A.mulVec h) = (norm3 (Delta_A.mulVec h)) ^ 2 :=
        (norm3_sq _).symm
      rw [this]
      exact pow_le_pow_left₀ (norm3_nonneg _) hDAh_c 2
    have hnn : 0 ≤ dot3 (Delta_A.mulVec h) (Delta_A.mulVec h) := sqNorm3_nonneg _
    have hprod : |t * dot3 (c_vec i) h * dot3 (Delta_A.mulVec h) (Delta_A.mulVec h)| ≤
        (|t| * (1 / 500 : ℝ)) * (29 * (1 / 500 : ℝ)) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hnn]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (le_trans hch hH_le) hT_nn) hsqd hnn (by positivity)
    have h := h2_bound _ _ hprod
    linarith
  -- 8. 2 t^2 (Delta_A h . K_i h) <= 1 * |t|.
  have ht7 : 2 * t ^ 2 * dot3 (Delta_A.mulVec h) ((K_mat i).mulVec h) ≤ 1 * |t| := by
    have hdot : |dot3 (Delta_A.mulVec h) ((K_mat i).mulVec h)| ≤
        (29 * (1 / 500 : ℝ)) * (684 * (1 / 500 : ℝ)) :=
      le_trans (abs_dot3_le _ _) (mul_le_mul hDAh_c hKh_c (norm3_nonneg _) (by norm_num))
    have hprod : |t ^ 2 * dot3 (Delta_A.mulVec h) ((K_mat i).mulVec h)| ≤
        ((1 / 100000 : ℝ) * |t|) * ((29 * (1 / 500 : ℝ)) * (684 * (1 / 500 : ℝ))) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
      exact mul_le_mul ht2_le hdot (abs_nonneg _) (by positivity)
    have h := h2_bound _ _ hprod
    linarith
  -- 9. 2 t^3 (Delta_A h . Delta_A b_i) <= 1 * |t|.
  have ht8 : 2 * t ^ 3 * dot3 (Delta_A.mulVec h) (DeltaA_b i) ≤ 1 * |t| := by
    have hdot : |dot3 (Delta_A.mulVec h) (DeltaA_b i)| ≤ (29 * (1 / 500 : ℝ)) * 4411 :=
      le_trans (abs_dot3_le _ _) (mul_le_mul hDAh_c hdabi (norm3_nonneg _) (by norm_num))
    have ht3_le : |t ^ 3| ≤ (1 / 100000 : ℝ) ^ 2 * |t| := by
      rw [abs_pow]
      have hsq : |t| ^ 2 ≤ (1 / 100000 : ℝ) ^ 2 := pow_le_pow_left₀ hT_nn hT_le 2
      have : |t| ^ 3 = |t| ^ 2 * |t| := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hsq hT_nn
    have hprod : |t ^ 3 * dot3 (Delta_A.mulVec h) (DeltaA_b i)| ≤
        ((1 / 100000 : ℝ) ^ 2 * |t|) * ((29 * (1 / 500 : ℝ)) * 4411) := by
      rw [abs_mul]
      exact mul_le_mul ht3_le hdot (abs_nonneg _) (by positivity)
    have h := h2_bound _ _ hprod
    linarith
  -- 10. 2 M t (c_i . h) <= 40 * |t|.
  have ht9 : 2 * M_lyap * t * dot3 (c_vec i) h ≤ 40 * |t| := by
    have hprod : |t * dot3 (c_vec i) h| ≤ |t| * (1 / 500 : ℝ) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_trans hch hH_le) hT_nn
    have h := le_abs_self (t * dot3 (c_vec i) h)
    simp only [M_lyap]
    linarith
  -- 11. 2 M kappa_i t^2 <= 5 * |t|.
  have ht10 : 2 * M_lyap * kappa i * t ^ 2 ≤ 5 * |t| := by
    have hprod : |kappa i * t ^ 2| ≤ 22 * ((1 / 100000 : ℝ) * |t|) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
      exact mul_le_mul hki ht2_le (sq_nonneg t) (by norm_num)
    have h := le_abs_self (kappa i * t ^ 2)
    simp only [M_lyap]
    linarith
  -- Combine all bounds: -7/5 + 58/500 = -1.284 <= -1 and -20000 + 55 <= -10000.
  have hsq_nn := sqNorm3_nonneg h
  simp only [M_lyap] at ht9 ht10 ⊢
  linarith

lemma Lyapunov_negative_drift_L {y : Fin 4 → ℝ} (hy : y ∈ Omega) :
    dot4 (gradL y) (f_drift (modeOf (Q_bar + y)) (Q_bar + y)) ≤ -(4 / 9 : ℝ) * L_lyap y := by
  have hsign : tCoord y * signMode (modeOf (Q_bar + y)) = -|tCoord y| := by
    by_cases h01 : (Q_bar + y) 0 ≥ (Q_bar + y) 1
    · have hm : modeOf (Q_bar + y) = 0 := if_pos h01
      rw [hm]
      have hy01 : y 0 ≥ y 1 := by
        simpa [Pi.add_apply, Q_bar] using h01
      have htle : tCoord y ≤ 0 := by
        rw [tCoord_eq]
        linarith
      simp only [signMode, mul_one, abs_of_nonpos htle, neg_neg]
    · have hm : modeOf (Q_bar + y) = 1 := if_neg h01
      rw [hm]
      have hy01 : y 0 < y 1 := by
        have hlt : (Q_bar + y) 0 < (Q_bar + y) 1 := lt_of_not_ge h01
        simpa [Pi.add_apply, Q_bar] using hlt
      have htpos : 0 < tCoord y := by
        rw [tCoord_eq]
        linarith
      simp only [signMode, abs_of_pos htpos]
      ring
  have h1 := Lyapunov_negative_drift_mode hy hsign
  have hPhi := (Omega_Phi_equiv_h hy).2
  have hPhiSq : sqNorm3 (Phi y) ≤ (9 / 4 : ℝ) * sqNorm3 (hCoord y) := by
    have h2 : (norm3 (Phi y)) ^ 2 ≤ ((3 / 2 : ℝ) * norm3 (hCoord y)) ^ 2 :=
      pow_le_pow_left₀ (norm3_nonneg _) hPhi 2
    rw [norm3_sq, mul_pow, norm3_sq] at h2
    nlinarith
  have ht := Omega_t_bound hy
  have htSq : M_lyap * (tCoord y) ^ 2 ≤ (9 / 4 : ℝ) * (M_lyap * |tCoord y|) := by
    have ht2 : (tCoord y) ^ 2 ≤ (1 / 100000 : ℝ) * |tCoord y| := by
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    simp only [M_lyap]
    nlinarith [abs_nonneg (tCoord y)]
  have hLle : L_lyap y ≤ (9 / 4 : ℝ) * (sqNorm3 (hCoord y) + M_lyap * |tCoord y|) := by
    simp only [L_lyap]
    linarith
  linarith

-- Lemma 5(1): Exact polynomial remainder bound and gradient bound on Omega.

lemma U1_norm_bound {y : Fin 4 → ℝ} (hy : y ∈ Omega) (Δ : Fin 4 → ℝ) :
    norm3 (U1 y Δ) ≤ 13 * norm4 Δ := by
  have ht := Omega_t_bound hy
  have hh := Omega_h_bound hy
  have hdh := norm3_hCoord_le Δ
  have hdt := abs_tCoord_le Δ
  have hDA_dh : norm3 (Delta_A.mulVec (hCoord Δ)) ≤ 29 * (8 * norm4 Δ) :=
    le_trans (norm3_mulVec_le (by norm_num) frobSq_Delta_A_le (hCoord Δ))
      (mul_le_mul_of_nonneg_left hdh (by norm_num))
  have hDA_h : norm3 (Delta_A.mulVec (hCoord y)) ≤ 29 * (1 / 500 : ℝ) :=
    le_trans (norm3_mulVec_le (by norm_num) frobSq_Delta_A_le (hCoord y))
      (mul_le_mul_of_nonneg_left hh (by norm_num))
  have h1 : norm3 (hCoord Δ - tCoord y • Delta_A.mulVec (hCoord Δ)) ≤
      norm3 (hCoord Δ) + |tCoord y| * norm3 (Delta_A.mulVec (hCoord Δ)) := by
    calc norm3 (hCoord Δ - tCoord y • Delta_A.mulVec (hCoord Δ))
        ≤ norm3 (hCoord Δ) + norm3 (tCoord y • Delta_A.mulVec (hCoord Δ)) := norm3_sub_le _ _
      _ = norm3 (hCoord Δ) + |tCoord y| * norm3 (Delta_A.mulVec (hCoord Δ)) := by rw [norm3_smul]
  have h2 : norm3 (U1 y Δ) ≤
      norm3 (hCoord Δ - tCoord y • Delta_A.mulVec (hCoord Δ)) +
        |tCoord Δ| * norm3 (Delta_A.mulVec (hCoord y)) := by
    calc norm3 (U1 y Δ)
        ≤ norm3 (hCoord Δ - tCoord y • Delta_A.mulVec (hCoord Δ)) +
            norm3 (tCoord Δ • Delta_A.mulVec (hCoord y)) := norm3_sub_le _ _
      _ = norm3 (hCoord Δ - tCoord y • Delta_A.mulVec (hCoord Δ)) +
            |tCoord Δ| * norm3 (Delta_A.mulVec (hCoord y)) := by rw [norm3_smul]
  have h3 : |tCoord y| * norm3 (Delta_A.mulVec (hCoord Δ)) ≤
      (1 / 100000 : ℝ) * (29 * (8 * norm4 Δ)) :=
    mul_le_mul ht hDA_dh (norm3_nonneg _) (by norm_num)
  have h4 : |tCoord Δ| * norm3 (Delta_A.mulVec (hCoord y)) ≤
      ((1 / 7 : ℝ) * norm4 Δ) * (29 * (1 / 500 : ℝ)) :=
    mul_le_mul hdt hDA_h (norm3_nonneg _) (mul_nonneg (by norm_num) (norm4_nonneg Δ))
  nlinarith [norm4_nonneg Δ]

lemma U2_norm_bound (Δ : Fin 4 → ℝ) :
    norm3 (U2 Δ) ≤ 34 * sqNorm4 Δ := by
  have hdh := norm3_hCoord_le Δ
  have hdt := abs_tCoord_le Δ
  have hDA_dh : norm3 (Delta_A.mulVec (hCoord Δ)) ≤ 29 * (8 * norm4 Δ) :=
    le_trans (norm3_mulVec_le (by norm_num) frobSq_Delta_A_le (hCoord Δ))
      (mul_le_mul_of_nonneg_left hdh (by norm_num))
  rw [U2, norm3_smul, abs_neg]
  calc
    |tCoord Δ| * norm3 (Delta_A.mulVec (hCoord Δ))
        ≤ ((1 / 7 : ℝ) * norm4 Δ) * (29 * (8 * norm4 Δ)) :=
          mul_le_mul hdt hDA_dh (norm3_nonneg _) (mul_nonneg (by norm_num) (norm4_nonneg Δ))
    _ = (232 / 7 : ℝ) * (norm4 Δ) ^ 2 := by ring
    _ = (232 / 7 : ℝ) * sqNorm4 Δ := by rw [norm4_sq]
    _ ≤ 34 * sqNorm4 Δ := by nlinarith [sqNorm4_nonneg Δ]

theorem R2_bound {y : Fin 4 → ℝ} (hy : y ∈ Omega) (Δ : Fin 4 → ℝ) :
    |R2 y Δ| ≤ 375 * sqNorm4 Δ + 884 * (norm4 Δ) ^ 3 + 1156 * (sqNorm4 Δ) ^ 2 := by
  have hPhi := Omega_Phi_norm_bound hy
  have hU1 := U1_norm_bound hy Δ
  have hU2 := U2_norm_bound Δ
  have hdt := abs_tCoord_le Δ
  have hn_nn := norm4_nonneg Δ
  have hsq_nn := sqNorm4_nonneg Δ
  have h1 : |2 * dot3 (Phi y) (U2 Δ)| ≤ 2 * (1 / 1000 : ℝ) * (34 * sqNorm4 Δ) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hd : |dot3 (Phi y) (U2 Δ)| ≤ (1 / 1000 : ℝ) * (34 * sqNorm4 Δ) :=
      le_trans (abs_dot3_le _ _) (mul_le_mul hPhi hU2 (norm3_nonneg _) (by norm_num))
    linarith
  have h2 : |sqNorm3 (U1 y Δ)| ≤ 169 * sqNorm4 Δ := by
    rw [abs_of_nonneg (sqNorm3_nonneg _), ← norm3_sq]
    have hsq : (norm3 (U1 y Δ)) ^ 2 ≤ (13 * norm4 Δ) ^ 2 :=
      pow_le_pow_left₀ (norm3_nonneg _) hU1 2
    rw [mul_pow, norm4_sq] at hsq
    nlinarith
  have h3 : |M_lyap * (tCoord Δ) ^ 2| ≤ (10000 / 49 : ℝ) * sqNorm4 Δ := by
    rw [abs_of_nonneg (mul_nonneg (by simp [M_lyap]) (sq_nonneg _))]
    have hsq : (tCoord Δ) ^ 2 ≤ ((1 / 7 : ℝ) * norm4 Δ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdt 2
    rw [mul_pow, norm4_sq] at hsq
    simp only [M_lyap]
    nlinarith
  have h4 : |2 * dot3 (U1 y Δ) (U2 Δ)| ≤ 884 * (norm4 Δ) ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hd : |dot3 (U1 y Δ) (U2 Δ)| ≤ (13 * norm4 Δ) * (34 * sqNorm4 Δ) :=
      le_trans (abs_dot3_le _ _)
        (mul_le_mul hU1 hU2 (norm3_nonneg _) (mul_nonneg (by norm_num) hn_nn))
    have hcube : norm4 Δ * sqNorm4 Δ = (norm4 Δ) ^ 3 := by
      rw [← norm4_sq]; ring
    nlinarith
  have h5 : |sqNorm3 (U2 Δ)| ≤ 1156 * (sqNorm4 Δ) ^ 2 := by
    rw [abs_of_nonneg (sqNorm3_nonneg _), ← norm3_sq]
    have hsq : (norm3 (U2 Δ)) ^ 2 ≤ (34 * sqNorm4 Δ) ^ 2 :=
      pow_le_pow_left₀ (norm3_nonneg _) hU2 2
    nlinarith
  have htri : |R2 y Δ| ≤
      |2 * dot3 (Phi y) (U2 Δ)| + |sqNorm3 (U1 y Δ)| + |M_lyap * (tCoord Δ) ^ 2| +
        |2 * dot3 (U1 y Δ) (U2 Δ)| + |sqNorm3 (U2 Δ)| := by
    simp only [R2]
    have t1 := abs_add_le
      (2 * dot3 (Phi y) (U2 Δ) + sqNorm3 (U1 y Δ) + M_lyap * (tCoord Δ) ^ 2 +
        2 * dot3 (U1 y Δ) (U2 Δ)) (sqNorm3 (U2 Δ))
    have t2 := abs_add_le
      (2 * dot3 (Phi y) (U2 Δ) + sqNorm3 (U1 y Δ) + M_lyap * (tCoord Δ) ^ 2)
      (2 * dot3 (U1 y Δ) (U2 Δ))
    have t3 := abs_add_le (2 * dot3 (Phi y) (U2 Δ) + sqNorm3 (U1 y Δ)) (M_lyap * (tCoord Δ) ^ 2)
    have t4 := abs_add_le (2 * dot3 (Phi y) (U2 Δ)) (sqNorm3 (U1 y Δ))
    linarith
  nlinarith

lemma abs_dot4_gradL_le {y : Fin 4 → ℝ} (hy : y ∈ Omega) (Δ : Fin 4 → ℝ) :
    |dot4 (gradL y) Δ| ≤ norm4 Δ := by
  rw [dot4_gradL]
  have hPhi := Omega_Phi_norm_bound hy
  have hU1 := U1_norm_bound hy Δ
  have ht := Omega_t_bound hy
  have hdt := abs_tCoord_le Δ
  have hn_nn := norm4_nonneg Δ
  have h1 : |2 * dot3 (Phi y) (U1 y Δ)| ≤ 2 * (1 / 1000 : ℝ) * (13 * norm4 Δ) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hd : |dot3 (Phi y) (U1 y Δ)| ≤ (1 / 1000 : ℝ) * (13 * norm4 Δ) :=
      le_trans (abs_dot3_le _ _) (mul_le_mul hPhi hU1 (norm3_nonneg _) (by norm_num))
    linarith
  have h2 : |2 * M_lyap * tCoord y * tCoord Δ| ≤
      2 * M_lyap * (1 / 100000 : ℝ) * ((1 / 7 : ℝ) * norm4 Δ) := by
    have heq : 2 * M_lyap * tCoord y * tCoord Δ = (2 * M_lyap) * (tCoord y * tCoord Δ) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by simp [M_lyap]), abs_mul]
    have hm : |tCoord y| * |tCoord Δ| ≤ (1 / 100000 : ℝ) * ((1 / 7 : ℝ) * norm4 Δ) :=
      mul_le_mul ht hdt (abs_nonneg _) (by norm_num)
    simp only [M_lyap] at hm ⊢
    nlinarith
  have htri := abs_add_le (2 * dot3 (Phi y) (U1 y Δ)) (2 * M_lyap * tCoord y * tCoord Δ)
  simp only [M_lyap] at h2 htri ⊢
  calc
    |2 * dot3 (Phi y) (U1 y Δ) + 2 * 10000 * tCoord y * tCoord Δ|
        ≤ |2 * dot3 (Phi y) (U1 y Δ)| + |2 * 10000 * tCoord y * tCoord Δ| := htri
    _ ≤ 2 * (1 / 1000 : ℝ) * (13 * norm4 Δ) +
        2 * 10000 * (1 / 100000 : ℝ) * ((1 / 7 : ℝ) * norm4 Δ) := add_le_add h1 h2
    _ = (191 / 3500 : ℝ) * norm4 Δ := by ring
    _ ≤ norm4 Δ := by linarith

end
end ModelAndLyapunov

section ProbabilityAndMain
open Finset Matrix MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section

-- Section 8: Single-Episode and Full Product Probability Spaces

abbrev EpNoise := Fin 2 × ℕ × (ℕ → Fin 9)
abbrev SampleSpace := ℕ → EpNoise

def unifFin2 : Measure (Fin 2) :=
  Measure.sum fun s : Fin 2 => ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac s

def unifFin9 : Measure (Fin 9) :=
  Measure.sum fun u : Fin 9 => ENNReal.ofReal (1 / 9 : ℝ) • Measure.dirac u

def geomWeight (n : ℕ) : ℝ :=
  (19 / 20 : ℝ) ^ n * (1 / 20 : ℝ)

def geomMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ => ENNReal.ofReal (geomWeight n) • Measure.dirac n

lemma geomWeight_nonneg (n : ℕ) : 0 ≤ geomWeight n := by
  unfold geomWeight
  positivity

lemma summable_geomWeight : Summable geomWeight := by
  unfold geomWeight
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (1 / 20 : ℝ)

lemma tsum_geomWeight : (∑' n : ℕ, geomWeight n) = 1 := by
  unfold geomWeight
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

instance instIsProbabilityMeasure_unifFin2 : IsProbabilityMeasure unifFin2 := by
  constructor
  simp only [unifFin2, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, tsum_fintype, Fin.sum_univ_two]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

instance instIsProbabilityMeasure_unifFin9 : IsProbabilityMeasure unifFin9 := by
  constructor
  simp only [unifFin9, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show ((9 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 9 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

instance instIsProbabilityMeasure_geomMeasure : IsProbabilityMeasure geomMeasure := by
  constructor
  simp only [geomMeasure, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg geomWeight_nonneg summable_geomWeight, tsum_geomWeight]
  norm_num

def actSeqMeasure : Measure (ℕ → Fin 9) :=
  Measure.infinitePi fun _ : ℕ => unifFin9

instance instIsProbabilityMeasure_actSeqMeasure : IsProbabilityMeasure actSeqMeasure := by
  unfold actSeqMeasure
  infer_instance

def epMeasure : Measure EpNoise :=
  unifFin2.prod (geomMeasure.prod actSeqMeasure)

instance instIsProbabilityMeasure_epMeasure : IsProbabilityMeasure epMeasure := by
  unfold epMeasure
  infer_instance

def P_prob : Measure SampleSpace :=
  Measure.infinitePi fun _ : ℕ => epMeasure

instance instIsProbabilityMeasure_P_prob : IsProbabilityMeasure P_prob := by
  unfold P_prob
  infer_instance

def epFiltration : Filtration ℕ (inferInstance : MeasurableSpace SampleSpace) where
  seq k := Filtration.piFinset (Finset.range k)
  mono' _ _ h := Filtration.piFinset.mono (Finset.range_mono h)
  le' k := Filtration.piFinset.le (Finset.range k)

-- Integrals on unifFin2, unifFin9, and geomMeasure.

lemma integrable_unifFin2 (f : Fin 2 → ℝ) : Integrable f unifFin2 :=
  Integrable.of_finite

lemma integral_unifFin2 (f : Fin 2 → ℝ) :
    ∫ s, f s ∂unifFin2 = (1 / 2 : ℝ) * f 0 + (1 / 2 : ℝ) * f 1 := by
  unfold unifFin2
  rw [integral_sum_measure (integrable_unifFin2 f)]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    smul_eq_mul, integral_dirac, tsum_fintype, Fin.sum_univ_two]

lemma integrable_unifFin9 (f : Fin 9 → ℝ) : Integrable f unifFin9 :=
  Integrable.of_finite

lemma integral_unifFin9 (f : Fin 9 → ℝ) :
    ∫ u, f u ∂unifFin9 = ∑ u : Fin 9, (1 / 9 : ℝ) * f u := by
  unfold unifFin9
  rw [integral_sum_measure (integrable_unifFin9 f)]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 9),
    smul_eq_mul, integral_dirac, tsum_fintype]

lemma integrable_geomMeasure_of_summable {f : ℕ → ℝ}
    (hf : Summable fun n : ℕ => geomWeight n * |f n|) :
    Integrable f geomMeasure := by
  refine ⟨Measurable.aestronglyMeasurable (measurable_of_countable f), ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [geomMeasure, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul, Real.norm_eq_abs]
  have heq :
      (fun n : ℕ => ENNReal.ofReal (geomWeight n) * ENNReal.ofReal |f n|) =
        fun n : ℕ => ENNReal.ofReal (geomWeight n * |f n|) := by
    ext n
    rw [← ENNReal.ofReal_mul (geomWeight_nonneg n)]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (geomWeight_nonneg n) (abs_nonneg _)) hf]
  exact ENNReal.ofReal_lt_top

lemma integral_geomMeasure {f : ℕ → ℝ}
    (hf : Summable fun n : ℕ => geomWeight n * |f n|) :
    ∫ n, f n ∂geomMeasure = ∑' n : ℕ, geomWeight n * f n := by
  have hint := integrable_geomMeasure_of_summable hf
  unfold geomMeasure at hint ⊢
  rw [integral_sum_measure hint]
  congr 1
  ext n
  rw [integral_smul_measure, ENNReal.toReal_ofReal (geomWeight_nonneg n), smul_eq_mul,
    integral_dirac]

-- Section 9: Exact First Four Geometric Moments (Lemma 2(3))

lemma summable_nat_pow_mul_geomWeight (j : ℕ) :
    Summable fun n : ℕ => geomWeight n * ((n + 1 : ℕ) : ℝ) ^ j := by
  have h1 : ∀ k : ℕ, Summable fun n : ℕ => ((n : ℝ) ^ k) * (19 / 20 : ℝ) ^ n := fun k =>
    summable_pow_mul_geometric_of_norm_lt_one k (by norm_num : ‖(19 / 20 : ℝ)‖ < 1)
  have hbound : ∀ n : ℕ,
      geomWeight n * ((n + 1 : ℕ) : ℝ) ^ j ≤
        (2 ^ j : ℝ) * (geomWeight n + (1 / 20 : ℝ) * ((n : ℝ) ^ j * (19 / 20 : ℝ) ^ n)) := by
    intro n
    have hle : ((n + 1 : ℕ) : ℝ) ^ j ≤ (2 : ℝ) ^ j * (1 + (n : ℝ) ^ j) := by
      cases n with
      | zero =>
        simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_pow]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have h0 : 0 ≤ (0 : ℝ) ^ j := by positivity
        nlinarith
      | succ m =>
        have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have h2 : ((m + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        have hp : ((m + 1 + 1 : ℕ) : ℝ) ^ j ≤ (2 * ((m + 1 : ℕ) : ℝ)) ^ j :=
          pow_le_pow_left₀ (by positivity) h2 j
        rw [mul_pow] at hp
        have : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
        nlinarith
    calc geomWeight n * ((n + 1 : ℕ) : ℝ) ^ j
        ≤ geomWeight n * ((2 : ℝ) ^ j * (1 + (n : ℝ) ^ j)) :=
          mul_le_mul_of_nonneg_left hle (geomWeight_nonneg n)
      _ = (2 ^ j : ℝ) * (geomWeight n + (1 / 20 : ℝ) * ((n : ℝ) ^ j * (19 / 20 : ℝ) ^ n)) := by
          unfold geomWeight; ring
  have hsum_rhs : Summable fun n : ℕ =>
      (2 ^ j : ℝ) * (geomWeight n + (1 / 20 : ℝ) * ((n : ℝ) ^ j * (19 / 20 : ℝ) ^ n)) :=
    (summable_geomWeight.add ((h1 j).mul_left (1 / 20 : ℝ))).mul_left (2 ^ j : ℝ)
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (geomWeight_nonneg n) (by positivity))
    hbound hsum_rhs

lemma geom_tsum_0 : (∑' n : ℕ, geomWeight n * ((n + 1 : ℕ) : ℝ) ^ 0) = 1 := by
  simpa only [pow_zero, mul_one] using tsum_geomWeight

lemma geom_tsum_1 : (∑' n : ℕ, geomWeight n * ((n + 1 : ℕ) : ℝ) ^ 1) = 20 := by
  have hs1 := summable_nat_pow_mul_geomWeight 1
  have hs0 := summable_nat_pow_mul_geomWeight 0
  have hshift := hs1.tsum_eq_zero_add
  have hterm :
      (fun n : ℕ => geomWeight (n + 1) * (((n + 1) + 1 : ℕ) : ℝ) ^ 1) =
        fun n : ℕ => (19 / 20 : ℝ) * (geomWeight n * ((n + 1 : ℕ) : ℝ) ^ 1) +
          (19 / 20 : ℝ) * (geomWeight n * ((n + 1 : ℕ) : ℝ) ^ 0) := by
    ext n; unfold geomWeight; push_cast; ring
  rw [hterm, (hs1.mul_left _).tsum_add (hs0.mul_left _), tsum_mul_left, tsum_mul_left,
    geom_tsum_0] at hshift
  have h0 : geomWeight 0 * ((0 + 1 : ℕ) : ℝ) ^ 1 = 1 / 20 := by unfold geomWeight; norm_num
  rw [h0] at hshift
  linarith

lemma geom_tsum_2 : (∑' n : ℕ, geomWeight n * ((n + 1 : ℕ) : ℝ) ^ 2) = 780 := by
  have hs2 := summable_nat_pow_mul_geomWeight 2
  have hs1 := summable_nat_pow_mul_geomWeight 1
  have hs0 := summable_nat_pow_mul_geomWeight 0
  have hshift := hs2.tsum_eq_zero_add
  have hterm :
      (fun n : ℕ => geomWeight (n + 1) * (((n + 1) + 1 : ℕ) : ℝ) ^ 2) =
        fun n : ℕ => (19 / 20 : ℝ) * (geomWeight n * ((n + 1 : ℕ) : ℝ) ^ 2) +
          ((38 / 20 : ℝ) * (geomWeight n * ((n + 1 : ℕ) : ℝ) ^ 1) +
           (19 / 20 : ℝ) * (geomWeight n * ((n + 1 : ℕ) : ℝ) ^ 0)) := by
    ext n; unfold geomWeight; push_cast; ring
  rw [hterm, (hs2.mul_left _).tsum_add ((hs1.mul_left _).add (hs0.mul_left _)),
    (hs1.mul_left _).tsum_add (hs0.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left,
    geom_tsum_1, geom_tsum_0] at hshift
  have h0 : geomWeight 0 * ((0 + 1 : ℕ) : ℝ) ^ 2 = 1 / 20 := by unfold geomWeight; norm_num
  rw [h0] at hshift
  linarith

lemma geom_tsum_3 : (∑' n : ℕ, geomWeight n * ((n + 1 : ℕ) : ℝ) ^ 3) = 45620 := by
  have hs3 := summable_nat_pow_mul_geomWeight 3
  have hs2 := summable_nat_pow_mul_geomWeight 2
  have hs1 := summable_nat_pow_mul_geomWeight 1
  have hs0 := summable_nat_pow_mul_geomWeight 0
  have hshift := hs3.tsum_eq_zero_add
  have hterm :
      (fun n : ℕ => geomWeight (n + 1) * (((n + 1) + 1 : ℕ) : ℝ) ^ 3) =
        fun n : ℕ => (19 / 20 : ℝ) * (geomWeight n * ((n + 1 : ℕ) : ℝ) ^ 3) +
          ((57 / 20 : ℝ) * (geomWeight n * ((n + 1 : ℕ) : ℝ) ^ 2) +
           ((57 / 20 : ℝ) * (geomWeight n * ((n + 1 : ℕ) : ℝ) ^ 1) +
            (19 / 20 : ℝ) * (geomWeight n * ((n + 1 : ℕ) : ℝ) ^ 0))) := by
    ext n; unfold geomWeight; push_cast; ring
  rw [hterm,
    (hs3.mul_left _).tsum_add ((hs2.mul_left _).add ((hs1.mul_left _).add (hs0.mul_left _))),
    (hs2.mul_left _).tsum_add ((hs1.mul_left _).add (hs0.mul_left _)),
    (hs1.mul_left _).tsum_add (hs0.mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    geom_tsum_2, geom_tsum_1, geom_tsum_0] at hshift
  have h0 : geomWeight 0 * ((0 + 1 : ℕ) : ℝ) ^ 3 = 1 / 20 := by unfold geomWeight; norm_num
  rw [h0] at hshift
  linarith

lemma geom_tsum_4 : (∑' n : ℕ, geomWeight n * ((n + 1 : ℕ) : ℝ) ^ 4) = 3557580 := by
  have hs4 := summable_nat_pow_mul_geomWeight 4
  have hs3 := summable_nat_pow_mul_geomWeight 3
  have hs2 := summable_nat_pow_mul_geomWeight 2
  have hs1 := summable_nat_pow_mul_geomWeight 1
  have hs0 := summable_nat_pow_mul_geomWeight 0
  have hshift := hs4.tsum_eq_zero_add
  have hterm :
      (fun n : ℕ => geomWeight (n + 1) * (((n + 1) + 1 : ℕ) : ℝ) ^ 4) =
        fun n : ℕ => (19 / 20 : ℝ) * (geomWeight n * ((n + 1 : ℕ) : ℝ) ^ 4) +
          ((76 / 20 : ℝ) * (geomWeight n * ((n + 1 : ℕ) : ℝ) ^ 3) +
           ((114 / 20 : ℝ) * (geomWeight n * ((n + 1 : ℕ) : ℝ) ^ 2) +
            ((76 / 20 : ℝ) * (geomWeight n * ((n + 1 : ℕ) : ℝ) ^ 1) +
             (19 / 20 : ℝ) * (geomWeight n * ((n + 1 : ℕ) : ℝ) ^ 0)))) := by
    ext n; unfold geomWeight; push_cast; ring
  rw [hterm,
    (hs4.mul_left _).tsum_add ((hs3.mul_left _).add
      ((hs2.mul_left _).add ((hs1.mul_left _).add (hs0.mul_left _)))),
    (hs3.mul_left _).tsum_add ((hs2.mul_left _).add ((hs1.mul_left _).add (hs0.mul_left _))),
    (hs2.mul_left _).tsum_add ((hs1.mul_left _).add (hs0.mul_left _)),
    (hs1.mul_left _).tsum_add (hs0.mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    geom_tsum_3, geom_tsum_2, geom_tsum_1, geom_tsum_0] at hshift
  have h0 : geomWeight 0 * ((0 + 1 : ℕ) : ℝ) ^ 4 = 1 / 20 := by unfold geomWeight; norm_num
  rw [h0] at hshift
  linarith

-- Section 10: General Infinite-Product Split Lemma and Freezing Lemma for condExp

def rangeSuccEquiv {α : Type*} (k : ℕ) :
    (Finset.range (k + 1) → α) ≃ (Finset.range k → α) × α where
  toFun f :=
    (fun i => f ⟨i.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 i.2))⟩,
      f ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩)
  invFun p j :=
    if h : j.1 < k then p.1 ⟨j.1, Finset.mem_range.2 h⟩ else p.2
  left_inv f := by
    funext j
    by_cases h : j.1 < k
    · simp [h]
    · have hlt : j.1 < k + 1 := Finset.mem_range.1 j.2
      have hjk : j.1 = k := by omega
      have hsub : j = ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩ := Subtype.ext hjk
      simp [hsub]
  right_inv p := by
    ext i
    · have hi : i.1 < k := Finset.mem_range.1 i.2
      simp [hi]
    · simp

def rangeSuccMeasurableEquiv {α : Type*} [MeasurableSpace α] (k : ℕ) :
    (Finset.range (k + 1) → α) ≃ᵐ (Finset.range k → α) × α where
  toEquiv := rangeSuccEquiv k
  measurable_toFun := by
    refine Measurable.prodMk ?_ (measurable_pi_apply _)
    refine measurable_pi_lambda _ fun i => measurable_pi_apply _
  measurable_invFun := by
    refine measurable_pi_lambda _ fun j => ?_
    by_cases h : j.1 < k
    · simp only [rangeSuccEquiv, Equiv.coe_fn_symm_mk, dif_pos h]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [rangeSuccEquiv, Equiv.coe_fn_symm_mk, dif_neg h]
      exact measurable_snd

lemma pi_map_rangeSuccEquiv {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (k : ℕ) :
    (Measure.pi (fun _ : Finset.range (k + 1) => ν)).map (rangeSuccMeasurableEquiv k) =
      (Measure.pi (fun _ : Finset.range k => ν)).prod ν := by
  have hsymm :
      ((Measure.pi (fun _ : Finset.range k => ν)).prod ν).map (rangeSuccMeasurableEquiv k).symm =
        Measure.pi (fun _ : Finset.range (k + 1) => ν) := by
    refine (Measure.pi_eq fun B hB => ?_).symm
    rw [Measure.map_apply (rangeSuccMeasurableEquiv k).symm.measurable (MeasurableSet.univ_pi hB)]
    have hpre :
        (rangeSuccMeasurableEquiv k).symm ⁻¹' Set.univ.pi B =
          (Set.univ.pi fun i : Finset.range k =>
            B ⟨i.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 i.2))⟩) ×ˢ
            B ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩ := by
      ext ⟨p, x⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
        rangeSuccMeasurableEquiv, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
        rangeSuccEquiv, Equiv.coe_fn_symm_mk]
      constructor
      · intro h
        refine ⟨fun i => ?_, ?_⟩
        · have hi := h ⟨i.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 i.2))⟩
          have hlt : i.1 < k := Finset.mem_range.1 i.2
          simpa [hlt] using hi
        · have hk := h ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩
          simpa using hk
      · rintro ⟨hp, hx⟩ j
        by_cases hj : j.1 < k
        · simpa [hj] using hp ⟨j.1, Finset.mem_range.2 hj⟩
        · have hlt : j.1 < k + 1 := Finset.mem_range.1 j.2
          have hjk : j.1 = k := by omega
          have hsub : j = ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩ := Subtype.ext hjk
          subst hsub
          simpa using hx
    rw [hpre, Measure.prod_prod, Measure.pi_pi]
    let f : ℕ → ℝ≥0∞ := fun n =>
      if h : n ∈ Finset.range (k + 1) then ν (B ⟨n, h⟩) else 1
    have h1 : (∏ j : Finset.range (k + 1), ν (B j)) = ∏ n ∈ Finset.range (k + 1), f n := by
      rw [← Finset.prod_attach (Finset.range (k + 1)) f, Finset.univ_eq_attach]
      refine Finset.prod_congr rfl fun x _ => ?_
      simp only [f, dif_pos x.2]
    have h2 :
        (∏ i : Finset.range k,
          ν (B ⟨i.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 i.2))⟩)) =
        ∏ n ∈ Finset.range k, f n := by
      rw [← Finset.prod_attach (Finset.range k) f, Finset.univ_eq_attach]
      refine Finset.prod_congr rfl fun x _ => ?_
      have hx : x.1 ∈ Finset.range (k + 1) :=
        Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 x.2))
      simp only [f, dif_pos hx]
    rw [h1, h2, Finset.prod_range_succ]
    simp [f]
  rw [← hsymm, Measure.map_map (rangeSuccMeasurableEquiv k).measurable
    (rangeSuccMeasurableEquiv k).symm.measurable]
  simp

lemma infinitePi_map_restrict_pair {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => ν)).map
      (fun ω => ((Finset.range k).restrict ω, ω k)) =
      (Measure.pi (fun _ : Finset.range k => ν)).prod ν := by
  have hcomp :
      (fun ω : ℕ → α => ((Finset.range k).restrict ω, ω k)) =
        (rangeSuccMeasurableEquiv k) ∘ (Finset.range (k + 1)).restrict := by
    funext ω
    rfl
  rw [hcomp, ← Measure.map_map (rangeSuccMeasurableEquiv k).measurable
    (Finset.measurable_restrict _), Measure.infinitePi_map_restrict, pi_map_rangeSuccEquiv]

-- Freezing Lemma for conditional expectation on P_prob w.r.t. epFiltration.

lemma condExp_freezing {k : ℕ} {F : (Finset.range k → EpNoise) → EpNoise → ℝ}
    (hFmeas : Measurable (Function.uncurry F))
    (hFint : Integrable (fun ω : SampleSpace => F ((Finset.range k).restrict ω) (ω k)) P_prob) :
    P_prob[fun ω : SampleSpace => F ((Finset.range k).restrict ω) (ω k) | epFiltration k] =ᵐ[P_prob]
      fun ω : SampleSpace => ∫ ξ, F ((Finset.range k).restrict ω) ξ ∂epMeasure := by
  set μk : Measure (Finset.range k → EpNoise) := Measure.pi (fun _ : Finset.range k => epMeasure)
  set split : SampleSpace → (Finset.range k → EpNoise) × EpNoise :=
    fun ω => ((Finset.range k).restrict ω, ω k)
  have hsplit_meas : Measurable split :=
    (Finset.measurable_restrict _).prodMk (measurable_pi_apply k)
  have hmap : P_prob.map split = μk.prod epMeasure :=
    infinitePi_map_restrict_pair epMeasure k
  have hFprod_int : Integrable (Function.uncurry F) (μk.prod epMeasure) := by
    rw [← hmap]
    exact (integrable_map_measure hFmeas.aestronglyMeasurable hsplit_meas.aemeasurable).2 hFint
  set G : (Finset.range k → EpNoise) → ℝ := fun p => ∫ ξ, F p ξ ∂epMeasure
  have hGmeas : StronglyMeasurable G :=
    StronglyMeasurable.integral_prod_right (hFmeas.stronglyMeasurable)
  have hGint_μk : Integrable G μk := Integrable.integral_prod_left hFprod_int
  have hmapk : P_prob.map ((Finset.range k).restrict (π := fun _ : ℕ => EpNoise)) = μk :=
    Measure.infinitePi_map_restrict (μ := fun _ : ℕ => epMeasure)
  have hGint_P : Integrable (fun ω : SampleSpace => G ((Finset.range k).restrict ω)) P_prob := by
    rw [← hmapk] at hGint_μk
    exact (integrable_map_measure hGmeas.aestronglyMeasurable
      (Finset.measurable_restrict _).aemeasurable).1 hGint_μk
  have hGm : StronglyMeasurable[epFiltration k]
      (fun ω : SampleSpace => G ((Finset.range k).restrict ω)) :=
    hGmeas.comp_measurable (comap_measurable ((Finset.range k).restrict (π := fun _ : ℕ => EpNoise)))
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (epFiltration.le k) hFint
    (fun s _ _ => hGint_P.integrableOn) (fun s hs _ => ?_) hGm.aestronglyMeasurable
  rcases hs with ⟨B, hB, rfl⟩
  have hset_G :
      ∫ ω in (Finset.range k).restrict ⁻¹' B, G ((Finset.range k).restrict ω) ∂P_prob =
        ∫ p, B.indicator G p ∂μk := by
    rw [← integral_indicator ((Finset.measurable_restrict _) hB)]
    have hind :
        ((Finset.range k).restrict ⁻¹' B).indicator
          (fun ω : SampleSpace => G ((Finset.range k).restrict ω)) =
          fun ω : SampleSpace => B.indicator G ((Finset.range k).restrict ω) := by
      ext ω
      by_cases h : (Finset.range k).restrict ω ∈ B <;> simp [h]
    rw [hind, ← integral_map_of_stronglyMeasurable (Finset.measurable_restrict _)
      (hGmeas.indicator hB), hmapk]
  have hset_F :
      ∫ ω in (Finset.range k).restrict ⁻¹' B, F ((Finset.range k).restrict ω) (ω k) ∂P_prob =
        ∫ p, B.indicator G p ∂μk := by
    rw [← integral_indicator ((Finset.measurable_restrict _) hB)]
    set H : (Finset.range k → EpNoise) × EpNoise → ℝ :=
      fun q => (B ×ˢ Set.univ).indicator (Function.uncurry F) q
    have hHmeas : StronglyMeasurable H :=
      hFmeas.stronglyMeasurable.indicator (hB.prod MeasurableSet.univ)
    have hHint : Integrable H (μk.prod epMeasure) :=
      hFprod_int.indicator (hB.prod MeasurableSet.univ)
    have hind :
        ((Finset.range k).restrict ⁻¹' B).indicator
          (fun ω : SampleSpace => F ((Finset.range k).restrict ω) (ω k)) = fun ω => H (split ω) := by
      ext ω
      by_cases h : (Finset.range k).restrict ω ∈ B <;> simp [H, split, h]
    rw [hind, ← integral_map_of_stronglyMeasurable hsplit_meas hHmeas, hmap, integral_prod H hHint]
    congr 1
    ext p
    by_cases hp : p ∈ B
    · simp [H, G, hp]
    · simp [H, hp]
  rw [hset_G, hset_F]

lemma integral_freezing {k : ℕ} {F : (Finset.range k → EpNoise) → EpNoise → ℝ}
    (hFmeas : Measurable (Function.uncurry F))
    (hFint : Integrable (fun ω : SampleSpace => F ((Finset.range k).restrict ω) (ω k)) P_prob) :
    ∫ ω, F ((Finset.range k).restrict ω) (ω k) ∂P_prob =
      ∫ ω, (∫ ξ, F ((Finset.range k).restrict ω) ξ ∂epMeasure) ∂P_prob := by
  have hce := condExp_freezing hFmeas hFint
  calc
    ∫ ω, F ((Finset.range k).restrict ω) (ω k) ∂P_prob
        = ∫ ω, (P_prob[fun ω => F ((Finset.range k).restrict ω) (ω k) | epFiltration k]) ω ∂P_prob :=
          (integral_condExp (epFiltration.le k)).symm
    _ = ∫ ω, (∫ ξ, F ((Finset.range k).restrict ω) ξ ∂epMeasure) ∂P_prob :=
          integral_congr_ae hce

lemma integrable_mul_indep {k : ℕ} {g : (Finset.range k → EpNoise) → ℝ} {h : EpNoise → ℝ}
    (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg_int : Integrable (fun ω : SampleSpace => g ((Finset.range k).restrict ω)) P_prob)
    (hh_int : Integrable h epMeasure) :
    Integrable (fun ω : SampleSpace => g ((Finset.range k).restrict ω) * h (ω k)) P_prob := by
  set μk : Measure (Finset.range k → EpNoise) := Measure.pi (fun _ : Finset.range k => epMeasure)
  set split : SampleSpace → (Finset.range k → EpNoise) × EpNoise :=
    fun ω => ((Finset.range k).restrict ω, ω k)
  have hsplit_meas : Measurable split :=
    (Finset.measurable_restrict _).prodMk (measurable_pi_apply k)
  have hmap : P_prob.map split = μk.prod epMeasure :=
    infinitePi_map_restrict_pair epMeasure k
  have hmapk : P_prob.map ((Finset.range k).restrict (π := fun _ : ℕ => EpNoise)) = μk :=
    Measure.infinitePi_map_restrict (μ := fun _ : ℕ => epMeasure)
  have hg_μk : Integrable g μk := by
    rw [← hmapk]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable
      (Finset.measurable_restrict _).aemeasurable).2 hg_int
  have hprod : Integrable (fun q : (Finset.range k → EpNoise) × EpNoise => g q.1 * h q.2)
      (μk.prod epMeasure) := hg_μk.mul_prod hh_int
  rw [← hmap] at hprod
  exact (integrable_map_measure ((hg_meas.comp measurable_fst).mul
    (hh_meas.comp measurable_snd)).aestronglyMeasurable hsplit_meas.aemeasurable).1 hprod

-- Section 11: Action Peel-Off Lemma on actSeqMeasure

def extendFin9 (t : ℕ) (p : Finset.range t → Fin 9) (ut : Fin 9) : ℕ → Fin 9 :=
  fun j => if h : j < t then p ⟨j, Finset.mem_range.2 h⟩ else if j = t then ut else 0

lemma integral_actSeq_peel (t : ℕ) (h : (ℕ → Fin 9) → ℝ) (k : (ℕ → Fin 9) → Fin 9 → ℝ)
    (hh_dep : ∀ u u', (∀ j < t, u j = u' j) → h u = h u')
    (hk_dep : ∀ u u' a, (∀ j < t, u j = u' j) → k u a = k u' a) :
    ∫ u, h u * k u (u t) ∂actSeqMeasure =
      ∫ u, h u * (∑ a : Fin 9, (1 / 9 : ℝ) * k u a) ∂actSeqMeasure := by
  set μt : Measure (Finset.range t → Fin 9) := Measure.pi (fun _ : Finset.range t => unifFin9)
  set split : (ℕ → Fin 9) → (Finset.range t → Fin 9) × Fin 9 :=
    fun u => ((Finset.range t).restrict u, u t)
  have hsplit_meas : Measurable split :=
    (Finset.measurable_restrict _).prodMk (measurable_pi_apply t)
  have hmap : actSeqMeasure.map split = μt.prod unifFin9 :=
    infinitePi_map_restrict_pair unifFin9 t
  have hmapt : actSeqMeasure.map ((Finset.range t).restrict (π := fun _ : ℕ => Fin 9)) = μt :=
    Measure.infinitePi_map_restrict (μ := fun _ : ℕ => unifFin9)
  set F : (Finset.range t → Fin 9) × Fin 9 → ℝ :=
    fun q => h (extendFin9 t q.1 0) * k (extendFin9 t q.1 0) q.2
  have hF_eq : ∀ u : ℕ → Fin 9, h u * k u (u t) = F (split u) := by
    intro u
    have hagree : ∀ j < t, u j = extendFin9 t ((Finset.range t).restrict u) 0 j := by
      intro j hj
      simp [extendFin9, hj]
    simp only [F, split, hh_dep u _ hagree, hk_dep u _ (u t) hagree]
  have hF_int : Integrable F (μt.prod unifFin9) := Integrable.of_finite
  have hF_meas : StronglyMeasurable F := Measurable.stronglyMeasurable (measurable_of_finite F)
  set G : (Finset.range t → Fin 9) → ℝ :=
    fun p => h (extendFin9 t p 0) * (∑ a : Fin 9, (1 / 9 : ℝ) * k (extendFin9 t p 0) a)
  have hG_eq : ∀ u : ℕ → Fin 9,
      h u * (∑ a : Fin 9, (1 / 9 : ℝ) * k u a) = G ((Finset.range t).restrict u) := by
    intro u
    have hagree : ∀ j < t, u j = extendFin9 t ((Finset.range t).restrict u) 0 j := by
      intro j hj
      simp [extendFin9, hj]
    simp only [G, hh_dep u _ hagree]
    congr 2
    ext a
    rw [hk_dep u _ a hagree]
  have hG_meas : StronglyMeasurable G := Measurable.stronglyMeasurable (measurable_of_finite G)
  simp_rw [hF_eq, hG_eq]
  rw [← integral_map_of_stronglyMeasurable hsplit_meas hF_meas, hmap, integral_prod F hF_int,
    ← integral_map_of_stronglyMeasurable (Finset.measurable_restrict _) hG_meas, hmapt]
  congr 1
  ext p
  simp only [F, G, integral_unifFin9, Finset.mul_sum]
  congr 1
  ext a
  ring

-- Section 12: Exact Single-Episode MDP Trajectory, Exact Law, and Expected Visits

def chooseAct (m : Fin 2) (s : Fin 2) (u : Fin 9) : Fin 2 :=
  match s.1 with
  | 0 =>
    match m.1 with
    | 0 => if u.1 < 8 then 0 else 1
    | _ => if u.1 < 1 then 0 else 1
  | _ => if u.1 < 5 then 0 else 1

lemma sum_chooseAct (m s a : Fin 2) :
    (∑ u : Fin 9, (1 / 9 : ℝ) * (if chooseAct m s u = a then 1 else 0)) = muPol m s a := by
  fin_cases m <;> fin_cases s <;> fin_cases a <;>
    simp only [chooseAct, muPol, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
      Fin.val_succ, Fin.ext_iff] <;>
    norm_num

def epLen (ξ : EpNoise) : ℕ := ξ.2.1 + 1

lemma epLen_pos (ξ : EpNoise) : 0 < epLen ξ := Nat.succ_pos _

lemma measurable_epLen : Measurable epLen :=
  (measurable_fst.comp measurable_snd).add measurable_const

def trajState (m : Fin 2) (s0 : Fin 2) (u : ℕ → Fin 9) : ℕ → Fin 2
  | 0 => s0
  | t + 1 => nextState (saOf (trajState m s0 u t) (chooseAct m (trajState m s0 u t) (u t)))

def trajAct (m : Fin 2) (s0 : Fin 2) (u : ℕ → Fin 9) (t : ℕ) : Fin 2 :=
  chooseAct m (trajState m s0 u t) (u t)

def trajSA (m : Fin 2) (s0 : Fin 2) (u : ℕ → Fin 9) (t : ℕ) : Fin 4 :=
  saOf (trajState m s0 u t) (trajAct m s0 u t)

def epState (m : Fin 2) (ξ : EpNoise) (t : ℕ) : Option (Fin 2) :=
  if t < epLen ξ then some (trajState m ξ.1 ξ.2.2 t) else none

lemma trajState_depends_lt (m s0 : Fin 2) (t : ℕ) {u u' : ℕ → Fin 9}
    (h : ∀ j < t, u j = u' j) :
    trajState m s0 u t = trajState m s0 u' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [trajState]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h t (Nat.lt_succ_self t)]

lemma trajAct_depends_le (m s0 : Fin 2) (t : ℕ) {u u' : ℕ → Fin 9}
    (h : ∀ j ≤ t, u j = u' j) :
    trajAct m s0 u t = trajAct m s0 u' t := by
  simp only [trajAct]
  rw [trajState_depends_lt m s0 t (fun j hj => h j (le_of_lt hj)), h t le_rfl]

lemma trajSA_depends_le (m s0 : Fin 2) (t : ℕ) {u u' : ℕ → Fin 9}
    (h : ∀ j ≤ t, u j = u' j) :
    trajSA m s0 u t = trajSA m s0 u' t := by
  simp only [trajSA]
  rw [trajState_depends_lt m s0 t (fun j hj => h j (le_of_lt hj)), trajAct_depends_le m s0 t h]

lemma measurable_trajState (m : Fin 2) (t : ℕ) :
    Measurable (fun q : Fin 2 × (ℕ → Fin 9) => trajState m q.1 q.2 t) := by
  induction t with
  | zero => exact measurable_fst
  | succ t ih =>
    have hact : Measurable (fun q : Fin 2 × (ℕ → Fin 9) =>
        chooseAct m (trajState m q.1 q.2 t) (q.2 t)) :=
      (measurable_of_finite (fun p : Fin 2 × Fin 9 => chooseAct m p.1 p.2)).comp
        (ih.prodMk ((measurable_pi_apply t).comp measurable_snd))
    exact (measurable_of_finite (fun p : Fin 2 × Fin 2 => nextState (saOf p.1 p.2))).comp
      (ih.prodMk hact)

lemma measurable_trajAct (m : Fin 2) (t : ℕ) :
    Measurable (fun q : Fin 2 × (ℕ → Fin 9) => trajAct m q.1 q.2 t) :=
  (measurable_of_finite (fun p : Fin 2 × Fin 9 => chooseAct m p.1 p.2)).comp
    ((measurable_trajState m t).prodMk ((measurable_pi_apply t).comp measurable_snd))

lemma measurable_trajSA (m : Fin 2) (t : ℕ) :
    Measurable (fun q : Fin 2 × (ℕ → Fin 9) => trajSA m q.1 q.2 t) :=
  (measurable_of_finite (fun p : Fin 2 × Fin 2 => saOf p.1 p.2)).comp
    ((measurable_trajState m t).prodMk (measurable_trajAct m t))

-- Single-episode geometric moments (Lemma 2(3) on epMeasure).

lemma integrable_epLen_pow (j : ℕ) :
    Integrable (fun ξ : EpNoise => (epLen ξ : ℝ) ^ j) epMeasure := by
  unfold epMeasure epLen
  have hg : Integrable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ j) geomMeasure := by
    apply integrable_geomMeasure_of_summable
    refine (summable_nat_pow_mul_geomWeight j).congr fun n => ?_
    rw [abs_of_nonneg (by positivity)]
  have h1 : Integrable (fun q : ℕ × (ℕ → Fin 9) => ((q.1 + 1 : ℕ) : ℝ) ^ j)
      (geomMeasure.prod actSeqMeasure) := hg.comp_fst actSeqMeasure
  exact h1.comp_snd unifFin2

lemma integral_epLen_pow (j : ℕ) :
    ∫ ξ : EpNoise, (epLen ξ : ℝ) ^ j ∂epMeasure =
      ∑' n : ℕ, geomWeight n * ((n + 1 : ℕ) : ℝ) ^ j := by
  have hint := integrable_epLen_pow j
  unfold epMeasure epLen at hint ⊢
  rw [integral_prod _ hint]
  have h1 : Integrable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ j) geomMeasure := by
    apply integrable_geomMeasure_of_summable
    refine (summable_nat_pow_mul_geomWeight j).congr fun n => ?_
    rw [abs_of_nonneg (by positivity)]
  have h2 : ∫ q : ℕ × (ℕ → Fin 9), ((q.1 + 1 : ℕ) : ℝ) ^ j ∂(geomMeasure.prod actSeqMeasure) =
      ∫ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ j ∂geomMeasure := by
    rw [integral_prod _ (h1.comp_fst actSeqMeasure)]
    simp [measureReal_univ_eq_one]
  simp_rw [h2]
  rw [integral_const, measureReal_univ_eq_one, one_smul, integral_geomMeasure]
  refine (summable_nat_pow_mul_geomWeight j).congr fun n => ?_
  rw [abs_of_nonneg (by positivity)]

lemma epMeasure_moment_1 : ∫ ξ : EpNoise, (epLen ξ : ℝ) ∂epMeasure = 20 := by
  simpa only [pow_one] using (integral_epLen_pow 1).trans geom_tsum_1

lemma epMeasure_moment_2 : ∫ ξ : EpNoise, (epLen ξ : ℝ) ^ 2 ∂epMeasure = 780 :=
  (integral_epLen_pow 2).trans geom_tsum_2

lemma epMeasure_moment_3 : ∫ ξ : EpNoise, (epLen ξ : ℝ) ^ 3 ∂epMeasure = 45620 :=
  (integral_epLen_pow 3).trans geom_tsum_3

lemma epMeasure_moment_4 : ∫ ξ : EpNoise, (epLen ξ : ℝ) ^ 4 ∂epMeasure = 3557580 :=
  (integral_epLen_pow 4).trans geom_tsum_4

-- Exact finite-horizon episodic MDP trajectory law verification.

def mdpStepPrefixProb (m : Fin 2) : (n : ℕ) → (Fin (n + 1) → Fin 4) → ℝ
  | 0, sa => (1 / 2 : ℝ) * muPol m (stateOf (sa 0)) (actionOf (sa 0))
  | n + 1, sa =>
      mdpStepPrefixProb m n (fun i => sa i.castSucc) *
        (if stateOf (sa (Fin.last (n + 1))) = nextState (sa ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)
         then muPol m (stateOf (sa (Fin.last (n + 1)))) (actionOf (sa (Fin.last (n + 1))))
         else 0)

lemma trajPrefix_integral_exact (m : Fin 2) :
    ∀ (n : ℕ) (sa : Fin (n + 1) → Fin 4),
      ∫ s0 : Fin 2, (∫ u : ℕ → Fin 9,
        (if ∀ t : Fin (n + 1), trajSA m s0 u t.1 = sa t then (1 : ℝ) else 0) ∂actSeqMeasure) ∂unifFin2 =
        mdpStepPrefixProb m n sa
  | 0, sa => by
    simp only [mdpStepPrefixProb]
    have hsplit : ∀ s0 : Fin 2, ∀ u : ℕ → Fin 9,
        (if ∀ t : Fin 1, trajSA m s0 u t.1 = sa t then (1 : ℝ) else 0) =
          (if s0 = stateOf (sa 0) then (1 : ℝ) else 0) *
            (if chooseAct m s0 (u 0) = actionOf (sa 0) then (1 : ℝ) else 0) := by
      intro s0 u
      have hiff : (∀ t : Fin 1, trajSA m s0 u t.1 = sa t) ↔
          s0 = stateOf (sa 0) ∧ chooseAct m s0 (u 0) = actionOf (sa 0) := by
        constructor
        · intro h
          have h0 := h 0
          simp only [trajSA, trajState, trajAct, Fin.val_zero] at h0
          exact ⟨by rw [← h0, stateOf_saOf], by rw [← h0, actionOf_saOf]⟩
        · rintro ⟨hs, ha⟩ t
          fin_cases t
          change saOf s0 (chooseAct m s0 (u 0)) = sa 0
          rw [ha, hs, saOf_stateOf_actionOf]
      by_cases h1 : s0 = stateOf (sa 0) <;> by_cases h2 : chooseAct m s0 (u 0) = actionOf (sa 0)
      · rw [if_pos (hiff.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, one_mul]
      · rw [if_neg (fun h => h2 (hiff.1 h).2), if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg (fun h => h1 (hiff.1 h).1), if_neg h1, zero_mul]
      · rw [if_neg (fun h => h1 (hiff.1 h).1), if_neg h1, zero_mul]
    simp_rw [hsplit]
    have hpeel : ∀ s0 : Fin 2,
        ∫ u : ℕ → Fin 9,
          (if s0 = stateOf (sa 0) then (1 : ℝ) else 0) *
            (if chooseAct m s0 (u 0) = actionOf (sa 0) then (1 : ℝ) else 0) ∂actSeqMeasure =
          (if s0 = stateOf (sa 0) then (1 : ℝ) else 0) * muPol m s0 (actionOf (sa 0)) := by
      intro s0
      rw [integral_actSeq_peel 0 (fun _ => if s0 = stateOf (sa 0) then (1 : ℝ) else 0)
        (fun _ a => if chooseAct m s0 a = actionOf (sa 0) then (1 : ℝ) else 0)
        (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)]
      rw [sum_chooseAct, integral_const, measureReal_univ_eq_one, one_smul]
    simp_rw [hpeel]
    rw [integral_unifFin2]
    rcases hs : stateOf (sa 0) with ⟨v, hv⟩
    interval_cases v <;> simp
  | n + 1, sa => by
    simp only [mdpStepPrefixProb]
    have hsplit : ∀ s0 : Fin 2, ∀ u : ℕ → Fin 9,
        (if ∀ t : Fin (n + 2), trajSA m s0 u t.1 = sa t then (1 : ℝ) else 0) =
          (if ∀ t : Fin (n + 1), trajSA m s0 u t.1 = sa t.castSucc then (1 : ℝ) else 0) *
            (if stateOf (sa (Fin.last (n + 1))) = nextState (sa ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩) ∧
                chooseAct m (trajState m s0 u (n + 1)) (u (n + 1)) = actionOf (sa (Fin.last (n + 1)))
             then (1 : ℝ) else 0) := by
      intro s0 u
      by_cases hpre : ∀ t : Fin (n + 1), trajSA m s0 u t.1 = sa t.castSucc
      · have hst : trajState m s0 u (n + 1) =
            nextState (sa ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩) := by
          have hn := hpre ⟨n, Nat.lt_succ_self n⟩
          simp only [trajState, trajSA, trajAct] at hn ⊢
          rw [hn]
          rfl
        have hiff : (∀ t : Fin (n + 2), trajSA m s0 u t.1 = sa t) ↔
            stateOf (sa (Fin.last (n + 1))) =
              nextState (sa ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩) ∧
            chooseAct m (trajState m s0 u (n + 1)) (u (n + 1)) =
              actionOf (sa (Fin.last (n + 1))) := by
          constructor
          · intro hall
            have hlast := hall (Fin.last (n + 1))
            simp only [trajSA, trajAct, Fin.val_last] at hlast
            exact ⟨by rw [← hlast, stateOf_saOf, hst], by rw [← hlast, actionOf_saOf]⟩
          · rintro ⟨hs, ha⟩ t
            refine Fin.lastCases ?_ (fun i => hpre i) t
            simp only [trajSA, trajAct, Fin.val_last]
            rw [ha, hst, ← hs, saOf_stateOf_actionOf]
        by_cases hlast :
            stateOf (sa (Fin.last (n + 1))) =
              nextState (sa ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩) ∧
            chooseAct m (trajState m s0 u (n + 1)) (u (n + 1)) =
              actionOf (sa (Fin.last (n + 1)))
        · rw [if_pos (hiff.2 hlast), if_pos hpre, if_pos hlast, one_mul]
        · rw [if_neg (fun h => hlast (hiff.1 h)), if_pos hpre, if_neg hlast, mul_zero]
      · rw [if_neg (fun h => hpre fun t => h t.castSucc), if_neg hpre, zero_mul]
    simp_rw [hsplit]
    have hpeel : ∀ s0 : Fin 2,
        ∫ u : ℕ → Fin 9,
          (if ∀ t : Fin (n + 1), trajSA m s0 u t.1 = sa t.castSucc then (1 : ℝ) else 0) *
            (if stateOf (sa (Fin.last (n + 1))) =
                nextState (sa ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩) ∧
                chooseAct m (trajState m s0 u (n + 1)) (u (n + 1)) =
                  actionOf (sa (Fin.last (n + 1)))
             then (1 : ℝ) else 0) ∂actSeqMeasure =
          (∫ u : ℕ → Fin 9,
            (if ∀ t : Fin (n + 1), trajSA m s0 u t.1 = sa t.castSucc then (1 : ℝ) else 0) ∂actSeqMeasure) *
            (if stateOf (sa (Fin.last (n + 1))) =
                nextState (sa ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)
             then muPol m (stateOf (sa (Fin.last (n + 1)))) (actionOf (sa (Fin.last (n + 1))))
             else 0) := by
      intro s0
      rw [integral_actSeq_peel (n + 1)
        (fun u => if ∀ t : Fin (n + 1), trajSA m s0 u t.1 = sa t.castSucc then (1 : ℝ) else 0)
        (fun u a =>
          if stateOf (sa (Fin.last (n + 1))) =
              nextState (sa ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩) ∧
              chooseAct m (trajState m s0 u (n + 1)) a = actionOf (sa (Fin.last (n + 1)))
          then (1 : ℝ) else 0)
        (fun u u' hu => by
          dsimp only
          have hiff : (∀ t : Fin (n + 1), trajSA m s0 u t.1 = sa t.castSucc) ↔
              (∀ t : Fin (n + 1), trajSA m s0 u' t.1 = sa t.castSucc) :=
            forall_congr' fun t => by
              rw [trajSA_depends_le m s0 t.1 (fun j hj => hu j (Nat.lt_of_le_of_lt hj t.2))]
          simp only [hiff])
        (fun u u' a hu => by
          dsimp only
          rw [trajState_depends_lt m s0 (n + 1) hu])]
      have hcongr : ∀ u : ℕ → Fin 9,
          (if ∀ t : Fin (n + 1), trajSA m s0 u t.1 = sa t.castSucc then (1 : ℝ) else 0) *
            (∑ a : Fin 9, (1 / 9 : ℝ) *
              (if stateOf (sa (Fin.last (n + 1))) =
                  nextState (sa ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩) ∧
                  chooseAct m (trajState m s0 u (n + 1)) a = actionOf (sa (Fin.last (n + 1)))
               then (1 : ℝ) else 0)) =
          (if ∀ t : Fin (n + 1), trajSA m s0 u t.1 = sa t.castSucc then (1 : ℝ) else 0) *
            (if stateOf (sa (Fin.last (n + 1))) =
                nextState (sa ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)
             then muPol m (stateOf (sa (Fin.last (n + 1)))) (actionOf (sa (Fin.last (n + 1))))
             else 0) := by
        intro u
        by_cases hpre : ∀ t : Fin (n + 1), trajSA m s0 u t.1 = sa t.castSucc
        · rw [if_pos hpre, one_mul, one_mul]
          have hst : trajState m s0 u (n + 1) =
              nextState (sa ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩) := by
            have hn := hpre ⟨n, Nat.lt_succ_self n⟩
            simp only [trajState, trajSA, trajAct] at hn ⊢
            rw [hn]
            rfl
          by_cases hs : stateOf (sa (Fin.last (n + 1))) =
              nextState (sa ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)
          · rw [if_pos hs, hst, ← hs]
            simpa only [hs, true_and] using
              sum_chooseAct m (stateOf (sa (Fin.last (n + 1)))) (actionOf (sa (Fin.last (n + 1))))
          · simp [hs]
        · simp [hpre]
      simp_rw [hcongr]
      rw [integral_mul_const]
    simp_rw [hpeel]
    rw [integral_mul_const, trajPrefix_integral_exact m n (fun i => sa i.castSucc)]

theorem episode_law_exact (m : Fin 2) (n : ℕ) (sa : Fin (n + 1) → Fin 4) :
    (epMeasure {ξ : EpNoise | epLen ξ = n + 1 ∧ ∀ t : Fin (n + 1), trajSA m ξ.1 ξ.2.2 t.1 = sa t}).toReal =
      geomWeight n * mdpStepPrefixProb m n sa := by
  set S : Set EpNoise :=
    {ξ : EpNoise | epLen ξ = n + 1 ∧ ∀ t : Fin (n + 1), trajSA m ξ.1 ξ.2.2 t.1 = sa t}
  have hS_meas : MeasurableSet S := by
    refine (measurable_epLen (measurableSet_singleton (n + 1))).inter ?_
    have heq : {ξ : EpNoise | ∀ t : Fin (n + 1), trajSA m ξ.1 ξ.2.2 t.1 = sa t} =
        ⋂ t : Fin (n + 1), {ξ : EpNoise | trajSA m ξ.1 ξ.2.2 t.1 = sa t} := by
      ext ξ; simp
    change MeasurableSet {ξ : EpNoise | ∀ t : Fin (n + 1), trajSA m ξ.1 ξ.2.2 t.1 = sa t}
    rw [heq]
    refine MeasurableSet.iInter fun t : Fin (n + 1) => ?_
    exact ((measurable_trajSA m t.1).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
      (measurableSet_singleton (sa t))
  have hind_eq : ∫ ξ : EpNoise, S.indicator (1 : EpNoise → ℝ) ξ ∂epMeasure = (epMeasure S).toReal := by
    rw [integral_indicator_one hS_meas, Measure.real]
  rw [← hind_eq]
  have hsplit : ∀ ξ : EpNoise, S.indicator (1 : EpNoise → ℝ) ξ =
      (if ξ.2.1 = n then (1 : ℝ) else 0) *
        (if ∀ t : Fin (n + 1), trajSA m ξ.1 ξ.2.2 t.1 = sa t then (1 : ℝ) else 0) := by
    intro ξ
    by_cases h1 : ξ.2.1 = n <;> by_cases h2 : ∀ t : Fin (n + 1), trajSA m ξ.1 ξ.2.2 t.1 = sa t
    · have hmem : ξ ∈ S := ⟨by simp [epLen, h1], h2⟩
      simp [hmem, h1, h2]
    · have hmem : ξ ∉ S := fun h => h2 h.2
      simp [hmem, h1, h2]
    · have hmem : ξ ∉ S := fun h => h1 (Nat.succ.inj h.1)
      simp [hmem, h1, h2]
    · have hmem : ξ ∉ S := fun h => h1 (Nat.succ.inj h.1)
      simp [hmem, h1, h2]
  simp_rw [hsplit]
  have hint : Integrable (fun ξ : EpNoise =>
      (if ξ.2.1 = n then (1 : ℝ) else 0) *
        (if ∀ t : Fin (n + 1), trajSA m ξ.1 ξ.2.2 t.1 = sa t then (1 : ℝ) else 0)) epMeasure := by
    have hsm : StronglyMeasurable (S.indicator (1 : EpNoise → ℝ)) :=
      stronglyMeasurable_const.indicator hS_meas
    refine Integrable.of_bound (by simpa only [← hsplit] using hsm.aestronglyMeasurable) 1
      (Eventually.of_forall fun ξ => ?_)
    rw [← hsplit]
    by_cases h : ξ ∈ S <;> simp [h]
  unfold epMeasure at hint ⊢
  rw [integral_prod _ hint]
  have hinner : ∀ s0 : Fin 2,
      ∫ q : ℕ × (ℕ → Fin 9),
        (if q.1 = n then (1 : ℝ) else 0) *
          (if ∀ t : Fin (n + 1), trajSA m s0 q.2 t.1 = sa t then (1 : ℝ) else 0)
        ∂(geomMeasure.prod actSeqMeasure) =
      geomWeight n * ∫ u : ℕ → Fin 9,
        (if ∀ t : Fin (n + 1), trajSA m s0 u t.1 = sa t then (1 : ℝ) else 0) ∂actSeqMeasure := by
    intro s0
    rw [integral_prod_mul (f := fun k : ℕ => if k = n then (1 : ℝ) else 0)
      (g := fun u : ℕ → Fin 9 => if ∀ t : Fin (n + 1), trajSA m s0 u t.1 = sa t then (1 : ℝ) else 0)]
    congr 1
    rw [integral_geomMeasure]
    · rw [tsum_eq_single n]
      · simp
      · intro b hb; simp [hb]
    · refine summable_of_ne_finset_zero (s := {n}) fun b hb => ?_
      have hne : b ≠ n := by simpa [Finset.mem_singleton] using hb
      simp [hne]
  simp_rw [hinner]
  rw [integral_const_mul, trajPrefix_integral_exact m n sa]

-- Section 13: Single-Episode Visit Counts and Visit Indicators (Lemma 2(2) & 2(4) core)

def visitCount (m : Fin 2) (ξ : EpNoise) (x : Fin 4) : ℝ :=
  ∑ t ∈ Finset.range (epLen ξ), if trajSA m ξ.1 ξ.2.2 t = x then 1 else 0

def visitInd (m : Fin 2) (ξ : EpNoise) (x : Fin 4) : ℝ :=
  if ∃ t < epLen ξ, trajSA m ξ.1 ξ.2.2 t = x then 1 else 0

def stepProb (m : Fin 2) (t : ℕ) (x : Fin 4) : ℝ :=
  pSurv ^ t * ∫ s0 : Fin 2, (∫ u : ℕ → Fin 9,
    (if trajSA m s0 u t = x then (1 : ℝ) else 0) ∂actSeqMeasure) ∂unifFin2

lemma stepProb_nonneg (m : Fin 2) (t : ℕ) (x : Fin 4) : 0 ≤ stepProb m t x := by
  unfold stepProb
  apply mul_nonneg (by unfold pSurv; positivity)
  apply integral_nonneg; intro s0
  apply integral_nonneg; intro u
  dsimp only
  split_ifs <;> norm_num

lemma integrable_trajSA_ind (m : Fin 2) (s0 : Fin 2) (t : ℕ) (x : Fin 4) :
    Integrable (fun u : ℕ → Fin 9 => if trajSA m s0 u t = x then (1 : ℝ) else 0) actSeqMeasure := by
  have hm : Measurable (fun u : ℕ → Fin 9 => if trajSA m s0 u t = x then (1 : ℝ) else 0) :=
    (measurable_of_finite (fun y : Fin 4 => if y = x then (1 : ℝ) else 0)).comp
      ((measurable_trajSA m t).comp (measurable_const.prodMk measurable_id))
  exact Integrable.of_bound hm.aestronglyMeasurable 1
    (Eventually.of_forall fun u => by split_ifs <;> norm_num)

lemma stepProb_sum_eq (m : Fin 2) (t : ℕ) :
    (∑ x : Fin 4, stepProb m t x) = pSurv ^ t := by
  unfold stepProb
  rw [← Finset.mul_sum]
  have h1 : ∀ s0 : Fin 2,
      (∑ x : Fin 4, ∫ u : ℕ → Fin 9, (if trajSA m s0 u t = x then (1 : ℝ) else 0) ∂actSeqMeasure) = 1 := by
    intro s0
    rw [← integral_finset_sum _ fun x _ => integrable_trajSA_ind m s0 t x]
    have hsum1 : ∀ u : ℕ → Fin 9, (∑ x : Fin 4, if trajSA m s0 u t = x then (1 : ℝ) else 0) = 1 := by
      intro u
      simp
    simp_rw [hsum1]
    simp [measureReal_univ_eq_one]
  rw [← integral_finset_sum _ fun x _ => Integrable.of_finite]
  simp_rw [h1]
  simp [measureReal_univ_eq_one]

lemma stepProb_zero (m : Fin 2) (x : Fin 4) :
    stepProb m 0 x = (1 / 2 : ℝ) * muPol m (stateOf x) (actionOf x) := by
  unfold stepProb
  rw [pow_zero, one_mul]
  have h := trajPrefix_integral_exact m 0 (fun _ => x)
  simp only [mdpStepPrefixProb] at h
  convert h using 1
  congr 1; ext s0; congr 1; ext u
  have hiff : trajSA m s0 u 0 = x ↔ ∀ t : Fin 1, trajSA m s0 u t.1 = x := by
    constructor
    · intro h0 t; fin_cases t; exact h0
    · intro h0; exact h0 0
  by_cases hc : trajSA m s0 u 0 = x
  · rw [if_pos hc, if_pos (hiff.1 hc)]
  · rw [if_neg hc, if_neg (fun h => hc (hiff.2 h))]

lemma stepProb_succ (m : Fin 2) (t : ℕ) (x : Fin 4) :
    stepProb m (t + 1) x = ∑ y : Fin 4, stepProb m t y * P_mat (muPol m) y x := by
  have hinner : ∀ s0 : Fin 2,
      ∫ u : ℕ → Fin 9, (if trajSA m s0 u (t + 1) = x then (1 : ℝ) else 0) ∂actSeqMeasure =
        ∑ y : Fin 4,
          (∫ u : ℕ → Fin 9, (if trajSA m s0 u t = y then (1 : ℝ) else 0) ∂actSeqMeasure) *
            (if stateOf x = nextState y then muPol m (stateOf x) (actionOf x) else 0) := by
    intro s0
    have hdecomp : ∀ u : ℕ → Fin 9,
        (if trajSA m s0 u (t + 1) = x then (1 : ℝ) else 0) =
          ∑ y : Fin 4,
            (if trajSA m s0 u t = y then (1 : ℝ) else 0) *
              (if stateOf x = nextState y ∧ chooseAct m (nextState y) (u (t + 1)) = actionOf x
               then (1 : ℝ) else 0) := by
      intro u
      rw [Finset.sum_eq_single (trajSA m s0 u t)]
      · rw [if_pos rfl, one_mul]
        have hst : trajState m s0 u (t + 1) = nextState (trajSA m s0 u t) := rfl
        have hiff : trajSA m s0 u (t + 1) = x ↔
            stateOf x = nextState (trajSA m s0 u t) ∧
              chooseAct m (nextState (trajSA m s0 u t)) (u (t + 1)) = actionOf x := by
          constructor
          · intro h
            refine ⟨by rw [← h, trajSA, stateOf_saOf, hst], ?_⟩
            have ha := congr_arg actionOf h
            rw [trajSA, actionOf_saOf, trajAct, hst] at ha
            exact ha
          · rintro ⟨hs, ha⟩
            rw [trajSA, trajAct, hst, ha, ← hs, saOf_stateOf_actionOf]
        by_cases hc : trajSA m s0 u (t + 1) = x
        · rw [if_pos hc, if_pos (hiff.1 hc)]
        · rw [if_neg hc, if_neg (fun h => hc (hiff.2 h))]
      · intro y _ hy
        rw [if_neg (Ne.symm hy), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hdecomp]
    rw [integral_finset_sum _ fun y _ => by
      have hm1 : Measurable (fun u : ℕ → Fin 9 => if trajSA m s0 u t = y then (1 : ℝ) else 0) :=
        (measurable_of_finite (fun z : Fin 4 => if z = y then (1 : ℝ) else 0)).comp
          ((measurable_trajSA m t).comp (measurable_const.prodMk measurable_id))
      have hm2 : Measurable (fun u : ℕ → Fin 9 =>
          if stateOf x = nextState y ∧ chooseAct m (nextState y) (u (t + 1)) = actionOf x
          then (1 : ℝ) else 0) :=
        (measurable_of_finite (fun a : Fin 9 =>
          if stateOf x = nextState y ∧ chooseAct m (nextState y) a = actionOf x
          then (1 : ℝ) else 0)).comp (measurable_pi_apply (t + 1))
      refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable 1
        (Eventually.of_forall fun u => by split_ifs <;> norm_num)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_actSeq_peel (t + 1)
      (fun u => if trajSA m s0 u t = y then (1 : ℝ) else 0)
      (fun _ a =>
        if stateOf x = nextState y ∧ chooseAct m (nextState y) a = actionOf x then (1 : ℝ) else 0)
      (fun u u' hu => by
        dsimp only
        rw [trajSA_depends_le m s0 t (fun j hj => hu j (Nat.lt_succ_of_le hj))])
      (fun _ _ _ _ => rfl)]
    rw [integral_mul_const]
    congr 1
    by_cases hs : stateOf x = nextState y
    · rw [if_pos hs, ← hs]
      simpa only [hs, true_and] using sum_chooseAct m (stateOf x) (actionOf x)
    · simp [hs]
  unfold stepProb
  simp_rw [hinner]
  rw [integral_finset_sum _ fun y _ => Integrable.of_finite]
  simp_rw [integral_mul_const]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [P_mat, Matrix.of_apply, transProb]
  split_ifs <;> ring

lemma summable_stepProb (m : Fin 2) (x : Fin 4) : Summable (fun t : ℕ => stepProb m t x) := by
  have hle : ∀ t : ℕ, stepProb m t x ≤ pSurv ^ t := fun t => by
    rw [← stepProb_sum_eq m t]
    exact Finset.single_le_sum (fun y _ => stepProb_nonneg m t y) (Finset.mem_univ x)
  exact Summable.of_nonneg_of_le (stepProb_nonneg m · x) hle
    (summable_geometric_of_lt_one (by unfold pSurv; norm_num) (by unfold pSurv; norm_num))

lemma tsum_stepProb_eq_N_vec (m : Fin 2) (x : Fin 4) :
    (∑' t : ℕ, stepProb m t x) = N_vec m x := by
  set S : Fin 4 → ℝ := fun z => ∑' t : ℕ, stepProb m t z
  have hfp : ∀ z : Fin 4,
      S z = (1 / 2 : ℝ) * muPol m (stateOf z) (actionOf z) +
        ∑ y : Fin 4, S y * P_mat (muPol m) y z := by
    intro z
    rw [show S z = stepProb m 0 z + ∑' t : ℕ, stepProb m (t + 1) z from
      (summable_stepProb m z).tsum_eq_zero_add]
    rw [stepProb_zero]
    congr 1
    simp_rw [stepProb_succ]
    rw [Summable.tsum_finsetSum (fun y _ => (summable_stepProb m y).mul_right (P_mat (muPol m) y z))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [tsum_mul_right]
  have hdiff : ∀ z : Fin 4,
      |S z - N_vec m z| ≤ ∑ y : Fin 4, |S y - N_vec m y| * P_mat (muPol m) y z := by
    intro z
    have hsub : S z - N_vec m z = ∑ y : Fin 4, (S y - N_vec m y) * P_mat (muPol m) y z := by
      rw [hfp z, N_vec_fixed_point m z]
      have h1 : ∀ y : Fin 4,
          (S y - N_vec m y) * P_mat (muPol m) y z =
            S y * P_mat (muPol m) y z - N_vec m y * P_mat (muPol m) y z := fun y => sub_mul _ _ _
      simp_rw [h1, Finset.sum_sub_distrib]
      ring
    rw [hsub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    have hPnn : 0 ≤ P_mat (muPol m) y z := by
      simp only [P_mat, Matrix.of_apply, transProb]
      have hmu := (muPol_isPolicy m).1 (stateOf z) (actionOf z)
      split_ifs
      · exact mul_nonneg (by unfold pSurv; norm_num) hmu
      · simp
    rw [abs_mul, abs_of_nonneg hPnn]
  have hrowSum : ∀ y : Fin 4, (∑ z : Fin 4, P_mat (muPol m) y z) = pSurv := by
    intro y
    fin_cases m <;> fin_cases y <;>
      simp only [P_mat, Matrix.of_apply, transProb, nextState, stateOf, actionOf, muPol, pSurv,
        Fin.sum_univ_four] <;>
      norm_num
  have htot : (∑ z : Fin 4, |S z - N_vec m z|) ≤ pSurv * (∑ y : Fin 4, |S y - N_vec m y|) := by
    calc
      ∑ z : Fin 4, |S z - N_vec m z|
          ≤ ∑ z : Fin 4, ∑ y : Fin 4, |S y - N_vec m y| * P_mat (muPol m) y z :=
            Finset.sum_le_sum fun z _ => hdiff z
      _ = ∑ y : Fin 4, |S y - N_vec m y| * (∑ z : Fin 4, P_mat (muPol m) y z) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      _ = pSurv * (∑ y : Fin 4, |S y - N_vec m y|) := by
            simp_rw [hrowSum]
            rw [← Finset.sum_mul, mul_comm]
  have hsum_nn : 0 ≤ ∑ z : Fin 4, |S z - N_vec m z| :=
    Finset.sum_nonneg fun z _ => abs_nonneg _
  have hsum_zero : (∑ z : Fin 4, |S z - N_vec m z|) = 0 := by
    simp only [pSurv] at htot
    linarith
  have hx_le : |S x - N_vec m x| ≤ 0 := by
    rw [← hsum_zero]
    exact Finset.single_le_sum (f := fun z => |S z - N_vec m z|)
      (fun z _ => abs_nonneg _) (Finset.mem_univ x)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 hx_le)

lemma measurable_visitCount (m : Fin 2) (x : Fin 4) :
    Measurable (fun ξ : EpNoise => visitCount m ξ x) := by
  let g : ℕ → EpNoise → ℝ := fun N ξ =>
    ∑ t ∈ Finset.range N, if t < epLen ξ ∧ trajSA m ξ.1 ξ.2.2 t = x then (1 : ℝ) else 0
  have hg_meas : ∀ N, Measurable (g N) := fun N => by
    refine Finset.measurable_sum _ fun t _ => ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt measurable_const measurable_epLen).inter
      (((measurable_trajSA m t).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) (measurableSet_singleton x))
  refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.2 fun ξ => ?_)
  refine tendsto_atTop_of_eventually_const (i₀ := epLen ξ) fun N hN => ?_
  simp only [g, visitCount]
  rw [← Finset.sum_subset (Finset.range_mono hN)]
  · refine Finset.sum_congr rfl fun t ht => ?_
    simp [Finset.mem_range.1 ht]
  · intro t _ ht
    have hge : ¬ t < epLen ξ := by simpa [Finset.mem_range] using ht
    rw [if_neg (fun h => hge h.1)]

lemma integral_geom_tail (t : ℕ) :
    ∫ n : ℕ, (if t ≤ n then (1 : ℝ) else 0) ∂geomMeasure = pSurv ^ t := by
  have hs : Summable fun n : ℕ => geomWeight n * |if t ≤ n then (1 : ℝ) else 0| := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (geomWeight_nonneg n) (abs_nonneg _))
      (fun n => ?_) summable_geomWeight
    split_ifs <;> simp [geomWeight_nonneg n]
  rw [integral_geomMeasure hs]
  have htsum : (∑' n : ℕ, geomWeight n * if t ≤ n then (1 : ℝ) else 0) =
      ∑' k : ℕ, geomWeight (t + k) := by
    have hfin : (∑ i ∈ Finset.range t, geomWeight i * if t ≤ i then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hlt : ¬ t ≤ i := not_le.2 (Finset.mem_range.1 hi)
      simp [hlt]
    have hgoal : HasSum (fun k : ℕ => geomWeight (k + t) * if t ≤ k + t then (1 : ℝ) else 0)
        (∑' k : ℕ, geomWeight (t + k)) := by
      have heq : (fun k : ℕ => geomWeight (k + t) * if t ≤ k + t then (1 : ℝ) else 0) =
          fun k : ℕ => geomWeight (t + k) := by
        ext k
        simp [add_comm]
      rw [heq]
      exact (summable_geomWeight.comp_injective (add_right_injective t)).hasSum
    refine ((hasSum_nat_add_iff' t).1 ?_).tsum_eq
    rw [hfin, sub_zero]
    exact hgoal
  rw [htsum]
  have hgw : (fun k : ℕ => geomWeight (t + k)) = fun k : ℕ => pSurv ^ t * geomWeight k := by
    ext k
    unfold geomWeight pSurv
    rw [pow_add]
    ring
  rw [hgw, tsum_mul_left, tsum_geomWeight, mul_one]

lemma integrable_visitCount (m : Fin 2) (x : Fin 4) :
    Integrable (fun ξ : EpNoise => visitCount m ξ x) epMeasure := by
  have hle : ∀ ξ : EpNoise, ‖visitCount m ξ x‖ ≤ (epLen ξ : ℝ) := by
    intro ξ
    have hnn : 0 ≤ visitCount m ξ x := Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc visitCount m ξ x
        ≤ ∑ _t ∈ Finset.range (epLen ξ), (1 : ℝ) :=
          Finset.sum_le_sum fun t _ => by split_ifs <;> norm_num
      _ = (epLen ξ : ℝ) := by simp
  exact (integrable_epLen_pow 1).mono' (measurable_visitCount m x).aestronglyMeasurable
    (Eventually.of_forall fun ξ => by simpa only [pow_one] using hle ξ)

lemma integral_visitCount (m : Fin 2) (x : Fin 4) :
    ∫ ξ : EpNoise, visitCount m ξ x ∂epMeasure = N_vec m x := by
  set f : ℕ → EpNoise → ℝ := fun t ξ => if t < epLen ξ ∧ trajSA m ξ.1 ξ.2.2 t = x then 1 else 0
  have hf_meas : ∀ t, Measurable (f t) := fun t => by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt measurable_const measurable_epLen).inter
      (((measurable_trajSA m t).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) (measurableSet_singleton x))
  have hf_int : ∀ t, Integrable (f t) epMeasure := fun t =>
    Integrable.of_bound (hf_meas t).aestronglyMeasurable 1
      (Eventually.of_forall fun ξ => by simp only [f]; split_ifs <;> norm_num)
  have hf_val : ∀ t, ∫ ξ, f t ξ ∂epMeasure = stepProb m t x := by
    intro t
    have hsplit : ∀ ξ : EpNoise, f t ξ =
        (if t ≤ ξ.2.1 then (1 : ℝ) else 0) * (if trajSA m ξ.1 ξ.2.2 t = x then (1 : ℝ) else 0) := by
      intro ξ
      simp only [f]
      have hiff : t < epLen ξ ↔ t ≤ ξ.2.1 := Nat.lt_succ_iff
      by_cases h1 : t ≤ ξ.2.1 <;> by_cases h2 : trajSA m ξ.1 ξ.2.2 t = x <;> simp [hiff, h1, h2]
    simp_rw [hsplit]
    have hint : Integrable (fun ξ : EpNoise =>
        (if t ≤ ξ.2.1 then (1 : ℝ) else 0) * (if trajSA m ξ.1 ξ.2.2 t = x then (1 : ℝ) else 0))
        epMeasure := (hf_int t).congr (Eventually.of_forall hsplit)
    unfold epMeasure at hint ⊢
    rw [integral_prod _ hint]
    have hinner : ∀ s0 : Fin 2,
        ∫ q : ℕ × (ℕ → Fin 9),
          (if t ≤ q.1 then (1 : ℝ) else 0) * (if trajSA m s0 q.2 t = x then (1 : ℝ) else 0)
          ∂(geomMeasure.prod actSeqMeasure) =
        pSurv ^ t * ∫ u : ℕ → Fin 9, (if trajSA m s0 u t = x then (1 : ℝ) else 0) ∂actSeqMeasure := by
      intro s0
      rw [integral_prod_mul (f := fun k : ℕ => if t ≤ k then (1 : ℝ) else 0)
        (g := fun u : ℕ → Fin 9 => if trajSA m s0 u t = x then (1 : ℝ) else 0),
        integral_geom_tail]
    simp_rw [hinner]
    rw [integral_const_mul]
    rfl
  have hsum_eq : ∀ ξ : EpNoise, visitCount m ξ x = ∑' t : ℕ, f t ξ := by
    intro ξ
    rw [tsum_eq_sum (s := Finset.range (epLen ξ))]
    · refine Finset.sum_congr rfl fun t ht => ?_
      simp [f, Finset.mem_range.1 ht]
    · intro t ht
      have hge : ¬ t < epLen ξ := by simpa [Finset.mem_range] using ht
      simp only [f]
      rw [if_neg (fun h => hge h.1)]
  simp_rw [hsum_eq]
  rw [integral_tsum (fun t => (hf_meas t).aestronglyMeasurable)]
  · simp_rw [hf_val]
    exact tsum_stepProb_eq_N_vec m x
  · have h1 : ∀ t, ∫⁻ ξ, ‖f t ξ‖ₑ ∂epMeasure = ENNReal.ofReal (stepProb m t x) := by
      intro t
      rw [← ofReal_integral_norm_eq_lintegral_enorm (hf_int t)]
      congr 1
      have hnorm : ∀ ξ, ‖f t ξ‖ = f t ξ := fun ξ => by
        simp only [f, Real.norm_eq_abs]; split_ifs <;> norm_num
      simp_rw [hnorm]
      exact hf_val t
    simp_rw [h1]
    rw [← ENNReal.ofReal_tsum_of_nonneg (stepProb_nonneg m · x) (summable_stepProb m x)]
    exact ENNReal.ofReal_ne_top

lemma measurable_visitInd (m : Fin 2) (x : Fin 4) :
    Measurable (fun ξ : EpNoise => visitInd m ξ x) := by
  have hset : MeasurableSet {ξ : EpNoise | ∃ t < epLen ξ, trajSA m ξ.1 ξ.2.2 t = x} := by
    have heq : {ξ : EpNoise | ∃ t < epLen ξ, trajSA m ξ.1 ξ.2.2 t = x} =
        ⋃ t : ℕ, {ξ : EpNoise | t < epLen ξ ∧ trajSA m ξ.1 ξ.2.2 t = x} := by
      ext ξ; simp
    rw [heq]
    refine MeasurableSet.iUnion fun t => ?_
    exact (measurableSet_lt measurable_const measurable_epLen).inter
      (((measurable_trajSA m t).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) (measurableSet_singleton x))
  exact Measurable.ite hset measurable_const measurable_const

lemma integrable_visitInd (m : Fin 2) (x : Fin 4) :
    Integrable (fun ξ : EpNoise => visitInd m ξ x) epMeasure :=
  Integrable.of_bound (measurable_visitInd m x).aestronglyMeasurable 1
    (Eventually.of_forall fun ξ => by unfold visitInd; split_ifs <;> norm_num)

lemma integral_visitInd_ge (m : Fin 2) (x : Fin 4) :
    (1 / 18 : ℝ) ≤ ∫ ξ : EpNoise, visitInd m ξ x ∂epMeasure := by
  have hle : ∀ ξ : EpNoise,
      (if trajSA m ξ.1 ξ.2.2 0 = x then (1 : ℝ) else 0) ≤ visitInd m ξ x := by
    intro ξ
    unfold visitInd
    by_cases h0 : trajSA m ξ.1 ξ.2.2 0 = x
    · rw [if_pos h0, if_pos ⟨0, epLen_pos ξ, h0⟩]
    · rw [if_neg h0]; split_ifs <;> norm_num
  have h0int : Integrable (fun ξ : EpNoise => if trajSA m ξ.1 ξ.2.2 0 = x then (1 : ℝ) else 0) epMeasure := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ξ => by split_ifs <;> norm_num)
    exact ((measurable_of_finite (fun y : Fin 4 => if y = x then (1 : ℝ) else 0)).comp
      ((measurable_trajSA m 0).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).aestronglyMeasurable
  have h0val : ∫ ξ : EpNoise, (if trajSA m ξ.1 ξ.2.2 0 = x then (1 : ℝ) else 0) ∂epMeasure =
      (1 / 2 : ℝ) * muPol m (stateOf x) (actionOf x) := by
    have hstep0 := stepProb_zero m x
    unfold stepProb at hstep0
    rw [pow_zero, one_mul] at hstep0
    rw [← hstep0]
    unfold epMeasure at h0int ⊢
    rw [integral_prod _ h0int]
    refine integral_congr_ae (Eventually.of_forall fun s0 => ?_)
    have hinner : Integrable (fun q : ℕ × (ℕ → Fin 9) =>
        if trajSA m s0 q.2 0 = x then (1 : ℝ) else 0) (geomMeasure.prod actSeqMeasure) := by
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun q => by split_ifs <;> norm_num)
      exact ((measurable_of_finite (fun y : Fin 4 => if y = x then (1 : ℝ) else 0)).comp
        ((measurable_trajSA m 0).comp
          (measurable_const.prodMk measurable_snd))).aestronglyMeasurable
    dsimp only
    rw [integral_prod _ hinner]
    dsimp only
    rw [integral_const, measureReal_univ_eq_one, one_smul]
  calc
    (1 / 18 : ℝ) ≤ (1 / 2 : ℝ) * muPol m (stateOf x) (actionOf x) := by
      have := muPol_ge_one_ninth m (stateOf x) (actionOf x)
      linarith
    _ = ∫ ξ : EpNoise, (if trajSA m ξ.1 ξ.2.2 0 = x then (1 : ℝ) else 0) ∂epMeasure := h0val.symm
    _ ≤ ∫ ξ : EpNoise, visitInd m ξ x ∂epMeasure :=
      integral_mono h0int (integrable_visitInd m x) hle

-- Section 14: Exact Every-Visit Sampled Retrace Recursion and Pathwise Bounds

def c_trace (Q : Fin 4 → ℝ) (s0 : Fin 2) (u : ℕ → Fin 9) (t : ℕ) : ℝ :=
  lam * min 1
    (greedyPol Q (trajState (modeOf Q) s0 u t) (trajAct (modeOf Q) s0 u t) /
      muPol (modeOf Q) (trajState (modeOf Q) s0 u t) (trajAct (modeOf Q) s0 u t))

def e_trace (Q : Fin 4 → ℝ) (s0 : Fin 2) (u : ℕ → Fin 9) (x : Fin 4) : ℕ → ℝ
  | 0 => if trajSA (modeOf Q) s0 u 0 = x then 1 else 0
  | t + 1 =>
      gamma * c_trace Q s0 u (t + 1) * e_trace Q s0 u x t +
        if trajSA (modeOf Q) s0 u (t + 1) = x then 1 else 0

def td_err (Q : Fin 4 → ℝ) (ξ : EpNoise) (t : ℕ) : ℝ :=
  reward (trajSA (modeOf Q) ξ.1 ξ.2.2 t) +
    gamma * (if t + 1 < epLen ξ then V_pi (greedyPol Q) Q (trajState (modeOf Q) ξ.1 ξ.2.2 (t + 1)) else 0) -
    Q (trajSA (modeOf Q) ξ.1 ξ.2.2 t)

def Delta_ep (Q : Fin 4 → ℝ) (ξ : EpNoise) (x : Fin 4) : ℝ :=
  ∑ t ∈ Finset.range (epLen ξ), e_trace Q ξ.1 ξ.2.2 x t * td_err Q ξ t

def Z_ep (Q : Fin 4 → ℝ) (ξ : EpNoise) (x : Fin 4) : ℝ :=
  W_vec (modeOf Q) x * Delta_ep Q ξ x

def traceProd (Q : Fin 4 → ℝ) (s0 : Fin 2) (u : ℕ → Fin 9) (s d : ℕ) : ℝ :=
  ∏ j ∈ Finset.range d, (gamma * c_trace Q s0 u (s + j + 1))

lemma c_trace_bounds (Q : Fin 4 → ℝ) (s0 : Fin 2) (u : ℕ → Fin 9) (t : ℕ) :
    0 ≤ c_trace Q s0 u t ∧ c_trace Q s0 u t ≤ 1 := by
  unfold c_trace lam
  rw [one_mul]
  have hpi := (greedyPol_isPolicy Q).1 (trajState (modeOf Q) s0 u t) (trajAct (modeOf Q) s0 u t)
  have hmu : (0 : ℝ) < muPol (modeOf Q) (trajState (modeOf Q) s0 u t) (trajAct (modeOf Q) s0 u t) := by
    have := muPol_ge_one_ninth (modeOf Q) (trajState (modeOf Q) s0 u t) (trajAct (modeOf Q) s0 u t)
    linarith
  exact ⟨le_min (by norm_num) (div_nonneg hpi (le_of_lt hmu)), min_le_left _ _⟩

lemma e_trace_nonneg (Q : Fin 4 → ℝ) (s0 : Fin 2) (u : ℕ → Fin 9) (x : Fin 4) (t : ℕ) :
    0 ≤ e_trace Q s0 u x t := by
  induction t with
  | zero =>
    simp only [e_trace]
    split_ifs <;> norm_num
  | succ t ih =>
    simp only [e_trace]
    have hc := (c_trace_bounds Q s0 u (t + 1)).1
    have hgp : (0 : ℝ) ≤ gamma := by unfold gamma; norm_num
    have hind : (0 : ℝ) ≤ if trajSA (modeOf Q) s0 u (t + 1) = x then 1 else 0 := by
      split_ifs <;> norm_num
    exact add_nonneg (mul_nonneg (mul_nonneg hgp hc) ih) hind

lemma sum_e_trace_le_19 (Q : Fin 4 → ℝ) (s0 : Fin 2) (u : ℕ → Fin 9) (t : ℕ) :
    (∑ x : Fin 4, e_trace Q s0 u x t) ≤ 19 := by
  induction t with
  | zero =>
    simp only [e_trace, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    norm_num
  | succ t ih =>
    simp only [e_trace, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    have hsum_nn : 0 ≤ ∑ x : Fin 4, e_trace Q s0 u x t :=
      Finset.sum_nonneg fun x _ => e_trace_nonneg Q s0 u x t
    have hc := c_trace_bounds Q s0 u (t + 1)
    have hgc : gamma * c_trace Q s0 u (t + 1) ≤ 18 / 19 := by
      unfold gamma; nlinarith
    have hmul : gamma * c_trace Q s0 u (t + 1) * (∑ x : Fin 4, e_trace Q s0 u x t) ≤
        (18 / 19 : ℝ) * 19 := by
      calc gamma * c_trace Q s0 u (t + 1) * (∑ x : Fin 4, e_trace Q s0 u x t)
          ≤ (18 / 19 : ℝ) * (∑ x : Fin 4, e_trace Q s0 u x t) :=
            mul_le_mul_of_nonneg_right hgc hsum_nn
        _ ≤ (18 / 19 : ℝ) * 19 := mul_le_mul_of_nonneg_left ih (by norm_num)
    linarith

lemma abs_reward_le_10 (x : Fin 4) : |reward x| ≤ 10 := by
  fin_cases x <;> simp [reward] <;> norm_num

lemma abs_V_pi_le_supNorm {π : Policy} (hπ : IsPolicy π) (Q : Fin 4 → ℝ) (s : Fin 2) :
    |V_pi π Q s| ≤ supNorm Q := by
  have h0 := hπ.1 s 0
  have h1 := hπ.1 s 1
  have hsum : π s 0 + π s 1 = 1 := by simpa [Fin.sum_univ_two] using hπ.2 s
  simp only [V_pi, Fin.sum_univ_two]
  calc
    |π s 0 * Q (saOf s 0) + π s 1 * Q (saOf s 1)|
        ≤ |π s 0 * Q (saOf s 0)| + |π s 1 * Q (saOf s 1)| := abs_add_le _ _
    _ = π s 0 * |Q (saOf s 0)| + π s 1 * |Q (saOf s 1)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1]
    _ ≤ π s 0 * supNorm Q + π s 1 * supNorm Q :=
          add_le_add (mul_le_mul_of_nonneg_left (abs_le_supNorm Q _) h0)
            (mul_le_mul_of_nonneg_left (abs_le_supNorm Q _) h1)
    _ = (π s 0 + π s 1) * supNorm Q := by ring
    _ = supNorm Q := by rw [hsum, one_mul]

lemma abs_td_err_le (Q : Fin 4 → ℝ) (ξ : EpNoise) (t : ℕ) :
    |td_err Q ξ t| ≤ 10 + 2 * supNorm Q := by
  unfold td_err
  have hr := abs_reward_le_10 (trajSA (modeOf Q) ξ.1 ξ.2.2 t)
  have hq := abs_le_supNorm Q (trajSA (modeOf Q) ξ.1 ξ.2.2 t)
  have hv : |if t + 1 < epLen ξ then V_pi (greedyPol Q) Q (trajState (modeOf Q) ξ.1 ξ.2.2 (t + 1)) else 0| ≤
      supNorm Q := by
    split_ifs
    · exact abs_V_pi_le_supNorm (greedyPol_isPolicy Q) Q _
    · simpa using supNorm_nonneg Q
  have hgam : |gamma| = 18 / 19 := by unfold gamma; norm_num
  have h1 := abs_sub (reward (trajSA (modeOf Q) ξ.1 ξ.2.2 t) +
    gamma * (if t + 1 < epLen ξ then V_pi (greedyPol Q) Q (trajState (modeOf Q) ξ.1 ξ.2.2 (t + 1)) else 0))
    (Q (trajSA (modeOf Q) ξ.1 ξ.2.2 t))
  have h2 := abs_add_le (reward (trajSA (modeOf Q) ξ.1 ξ.2.2 t))
    (gamma * (if t + 1 < epLen ξ then V_pi (greedyPol Q) Q (trajState (modeOf Q) ξ.1 ξ.2.2 (t + 1)) else 0))
  rw [abs_mul, hgam] at h2
  have hsn := supNorm_nonneg Q
  linarith

lemma norm4_Delta_ep_le (Q : Fin 4 → ℝ) (ξ : EpNoise) :
    norm4 (Delta_ep Q ξ) ≤ 19 * (10 + 2 * supNorm Q) * (epLen ξ : ℝ) := by
  calc
    norm4 (Delta_ep Q ξ) ≤ ∑ x : Fin 4, |Delta_ep Q ξ x| := norm4_le_l1 _
    _ ≤ ∑ x : Fin 4, ∑ t ∈ Finset.range (epLen ξ), e_trace Q ξ.1 ξ.2.2 x t * |td_err Q ξ t| := by
        refine Finset.sum_le_sum fun x _ => ?_
        unfold Delta_ep
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
        rw [abs_mul, abs_of_nonneg (e_trace_nonneg Q ξ.1 ξ.2.2 x t)]
    _ = ∑ t ∈ Finset.range (epLen ξ), (∑ x : Fin 4, e_trace Q ξ.1 ξ.2.2 x t) * |td_err Q ξ t| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ _t ∈ Finset.range (epLen ξ), (19 * (10 + 2 * supNorm Q)) := by
        refine Finset.sum_le_sum fun t _ => ?_
        have hsum_nn : 0 ≤ ∑ x : Fin 4, e_trace Q ξ.1 ξ.2.2 x t :=
          Finset.sum_nonneg fun x _ => e_trace_nonneg Q ξ.1 ξ.2.2 x t
        exact mul_le_mul (sum_e_trace_le_19 Q ξ.1 ξ.2.2 t) (abs_td_err_le Q ξ t)
          (abs_nonneg _) (by norm_num)
    _ = 19 * (10 + 2 * supNorm Q) * (epLen ξ : ℝ) := by
        simp [mul_comm]

lemma abs_Delta_ep_le (Q : Fin 4 → ℝ) (ξ : EpNoise) (x : Fin 4) :
    |Delta_ep Q ξ x| ≤ 19 * (10 + 2 * supNorm Q) * (epLen ξ : ℝ) :=
  le_trans (abs_apply_le_norm4 (Delta_ep Q ξ) x) (norm4_Delta_ep_le Q ξ)

lemma norm4_Z_ep_le (Q : Fin 4 → ℝ) (ξ : EpNoise) :
    norm4 (Z_ep Q ξ) ≤ 13 * norm4 (Delta_ep Q ξ) := by
  have hsq : sqNorm4 (Z_ep Q ξ) ≤ (13 * norm4 (Delta_ep Q ξ)) ^ 2 := by
    rw [mul_pow, norm4_sq]
    have hcoord : ∀ x : Fin 4, (Z_ep Q ξ x) ^ 2 ≤ 169 * (Delta_ep Q ξ x) ^ 2 := fun x => by
      unfold Z_ep
      rw [mul_pow]
      have hw := W_vec_bounds (modeOf Q) x
      have hw2 : (W_vec (modeOf Q) x) ^ 2 ≤ 169 := by nlinarith
      exact mul_le_mul_of_nonneg_right hw2 (sq_nonneg _)
    simp only [sqNorm4, dot4]
    have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2; have h3 := hcoord 3
    nlinarith
  exact norm4_le_of_sqNorm4_le (mul_nonneg (by norm_num) (norm4_nonneg _)) hsq

lemma norm4_Z_ep_le_8000 {Q : Fin 4 → ℝ} (hQ : supNorm Q ≤ 11) (ξ : EpNoise) :
    norm4 (Z_ep Q ξ) ≤ 8000 * (epLen ξ : ℝ) := by
  have h1 := norm4_Z_ep_le Q ξ
  have h2 := norm4_Delta_ep_le Q ξ
  have hlen : (0 : ℝ) ≤ (epLen ξ : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma supNorm_Z_ep_le (Q : Fin 4 → ℝ) (ξ : EpNoise) :
    supNorm (Z_ep Q ξ) ≤ 247 * (10 + 2 * supNorm Q) * (epLen ξ : ℝ) := by
  rw [supNorm_le_iff]
  intro x
  calc
    |Z_ep Q ξ x| ≤ norm4 (Z_ep Q ξ) := abs_apply_le_norm4 _ x
    _ ≤ 13 * norm4 (Delta_ep Q ξ) := norm4_Z_ep_le Q ξ
    _ ≤ 13 * (19 * (10 + 2 * supNorm Q) * (epLen ξ : ℝ)) :=
        mul_le_mul_of_nonneg_left (norm4_Delta_ep_le Q ξ) (by norm_num)
    _ = 247 * (10 + 2 * supNorm Q) * (epLen ξ : ℝ) := by ring

-- Section 15: Exact Single-Episode Retrace Expectation (Lemma 3 Core)

lemma traceProd_nonneg (Q : Fin 4 → ℝ) (s0 : Fin 2) (u : ℕ → Fin 9) (s d : ℕ) :
    0 ≤ traceProd Q s0 u s d := by
  unfold traceProd
  refine Finset.prod_nonneg fun j _ => ?_
  exact mul_nonneg (by unfold gamma; norm_num) (c_trace_bounds Q s0 u (s + j + 1)).1

lemma traceProd_le_gamma_pow (Q : Fin 4 → ℝ) (s0 : Fin 2) (u : ℕ → Fin 9) (s d : ℕ) :
    traceProd Q s0 u s d ≤ gamma ^ d := by
  unfold traceProd
  calc
    ∏ j ∈ Finset.range d, (gamma * c_trace Q s0 u (s + j + 1))
        ≤ ∏ _j ∈ Finset.range d, gamma := by
          refine Finset.prod_le_prod (fun j _ => mul_nonneg (by unfold gamma; norm_num)
            (c_trace_bounds Q s0 u (s + j + 1)).1) (fun j _ => ?_)
          have hc := (c_trace_bounds Q s0 u (s + j + 1)).2
          have hg : (0 : ℝ) ≤ gamma := by unfold gamma; norm_num
          nlinarith
    _ = gamma ^ d := by simp

lemma e_trace_unroll (Q : Fin 4 → ℝ) (s0 : Fin 2) (u : ℕ → Fin 9) (x : Fin 4) (t : ℕ) :
    e_trace Q s0 u x t =
      ∑ s ∈ Finset.range (t + 1),
        (if trajSA (modeOf Q) s0 u s = x then (1 : ℝ) else 0) * traceProd Q s0 u s (t - s) := by
  induction t with
  | zero =>
    rw [e_trace, show (0 + 1 : ℕ) = 1 by rfl, Finset.range_one, Finset.sum_singleton,
      Nat.sub_self, traceProd, Finset.prod_range_zero, mul_one]
  | succ t ih =>
    rw [e_trace, ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, traceProd, Finset.prod_range_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    have hst : s ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    have hsub : t + 1 - s = (t - s) + 1 := by omega
    have hidx : s + (t - s) + 1 = t + 1 := by omega
    rw [hsub]
    unfold traceProd
    rw [Finset.prod_range_succ, hidx]
    ring

lemma c_trace_depends_le (Q : Fin 4 → ℝ) (s0 : Fin 2) (t : ℕ) {u u' : ℕ → Fin 9}
    (h : ∀ j ≤ t, u j = u' j) :
    c_trace Q s0 u t = c_trace Q s0 u' t := by
  unfold c_trace
  rw [trajState_depends_lt (modeOf Q) s0 t (fun j hj => h j (le_of_lt hj)),
    trajAct_depends_le (modeOf Q) s0 t h]

lemma traceProd_depends_le (Q : Fin 4 → ℝ) (s0 : Fin 2) (s d : ℕ) {u u' : ℕ → Fin 9}
    (h : ∀ j ≤ s + d, u j = u' j) :
    traceProd Q s0 u s d = traceProd Q s0 u' s d := by
  unfold traceProd
  refine Finset.prod_congr rfl fun j hj => ?_
  have hle : s + j + 1 ≤ s + d := by
    have := Finset.mem_range.1 hj
    omega
  rw [c_trace_depends_le Q s0 (s + j + 1) (fun i hi => h i (le_trans hi hle))]

lemma single_step_retrace_peel (Q : Fin 4 → ℝ) (g : Fin 4 → ℝ) (s' : Fin 2) :
    (∑ a : Fin 9, (1 / 9 : ℝ) *
      (gamma * (lam * min 1 (greedyPol Q s' (chooseAct (modeOf Q) s' a) /
        muPol (modeOf Q) s' (chooseAct (modeOf Q) s' a))) * pSurv *
        g (saOf s' (chooseAct (modeOf Q) s' a)))) =
      ∑ act : Fin 2, gamma * lam * pSurv *
        minPol (greedyPol Q) (behavPol Q) s' act * g (saOf s' act) := by
  have hsplit : ∀ a : Fin 9,
      gamma * (lam * min 1 (greedyPol Q s' (chooseAct (modeOf Q) s' a) /
        muPol (modeOf Q) s' (chooseAct (modeOf Q) s' a))) * pSurv *
        g (saOf s' (chooseAct (modeOf Q) s' a)) =
      ∑ act : Fin 2, (if chooseAct (modeOf Q) s' a = act then (1 : ℝ) else 0) *
        (gamma * (lam * min 1 (greedyPol Q s' act / muPol (modeOf Q) s' act)) * pSurv *
          g (saOf s' act)) := by
    intro a
    rw [Finset.sum_eq_single (chooseAct (modeOf Q) s' a)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hsplit, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun act _ => ?_
  have hfact :
      (∑ a : Fin 9, (1 / 9 : ℝ) *
        ((if chooseAct (modeOf Q) s' a = act then (1 : ℝ) else 0) *
          (gamma * (lam * min 1 (greedyPol Q s' act / muPol (modeOf Q) s' act)) * pSurv *
            g (saOf s' act)))) =
      (∑ a : Fin 9, (1 / 9 : ℝ) * (if chooseAct (modeOf Q) s' a = act then (1 : ℝ) else 0)) *
        (gamma * (lam * min 1 (greedyPol Q s' act / muPol (modeOf Q) s' act)) * pSurv *
          g (saOf s' act)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hfact, sum_chooseAct]
  have hmu_pos : (0 : ℝ) < muPol (modeOf Q) s' act := by
    have := muPol_ge_one_ninth (modeOf Q) s' act; linarith
  have hmin : muPol (modeOf Q) s' act * min 1 (greedyPol Q s' act / muPol (modeOf Q) s' act) =
      minPol (greedyPol Q) (behavPol Q) s' act := by
    unfold minPol behavPol
    rw [mul_min_of_nonneg _ _ (le_of_lt hmu_pos), mul_one, mul_div_cancel₀ _ (ne_of_gt hmu_pos),
      min_comm]
  calc
    muPol (modeOf Q) s' act *
        (gamma * (lam * min 1 (greedyPol Q s' act / muPol (modeOf Q) s' act)) * pSurv *
          g (saOf s' act))
        = gamma * lam * pSurv *
            (muPol (modeOf Q) s' act * min 1 (greedyPol Q s' act / muPol (modeOf Q) s' act)) *
            g (saOf s' act) := by ring
    _ = gamma * lam * pSurv * minPol (greedyPol Q) (behavPol Q) s' act * g (saOf s' act) := by
          rw [hmin]

lemma retrace_step_mulVec (Q : Fin 4 → ℝ) (g : Fin 4 → ℝ) (y : Fin 4) :
    (∑ act : Fin 2, gamma * lam * pSurv *
      minPol (greedyPol Q) (behavPol Q) (nextState y) act * g (saOf (nextState y) act)) =
      (((gamma * lam) • P_mat (minPol (greedyPol Q) (behavPol Q))).mulVec g) y := by
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← P_op_eq_mulVec, P_op_eq_pSurv,
    V_pi, Fin.sum_univ_two]
  ring

lemma retrace_backward_induction (Q : Fin 4 → ℝ) (x : Fin 4) (s : ℕ) :
    ∀ (d : ℕ) (g : Fin 4 → ℝ),
      pSurv ^ (s + d) *
        ∫ s0 : Fin 2, (∫ u : ℕ → Fin 9,
          (if trajSA (modeOf Q) s0 u s = x then (1 : ℝ) else 0) *
            traceProd Q s0 u s d * g (trajSA (modeOf Q) s0 u (s + d)) ∂actSeqMeasure) ∂unifFin2 =
        stepProb (modeOf Q) s x *
          ((((gamma * lam) • P_mat (minPol (greedyPol Q) (behavPol Q))) ^ d).mulVec g) x
  | 0, g => by
    simp only [add_zero, traceProd, Finset.prod_range_zero, mul_one, pow_zero, Matrix.one_mulVec]
    have hcongr : ∀ s0 : Fin 2, ∀ u : ℕ → Fin 9,
        (if trajSA (modeOf Q) s0 u s = x then (1 : ℝ) else 0) * g (trajSA (modeOf Q) s0 u s) =
          (if trajSA (modeOf Q) s0 u s = x then (1 : ℝ) else 0) * g x := by
      intro s0 u
      split_ifs with h
      · rw [h]
      · simp
    simp_rw [hcongr, integral_mul_const]
    unfold stepProb
    ring
  | d + 1, g => by
    set M := (gamma * lam) • P_mat (minPol (greedyPol Q) (behavPol Q))
    have hpeel : ∀ s0 : Fin 2,
        pSurv * ∫ u : ℕ → Fin 9,
          (if trajSA (modeOf Q) s0 u s = x then (1 : ℝ) else 0) *
            traceProd Q s0 u s (d + 1) * g (trajSA (modeOf Q) s0 u (s + (d + 1))) ∂actSeqMeasure =
          ∫ u : ℕ → Fin 9,
            (if trajSA (modeOf Q) s0 u s = x then (1 : ℝ) else 0) *
              traceProd Q s0 u s d * (M.mulVec g) (trajSA (modeOf Q) s0 u (s + d)) ∂actSeqMeasure := by
      intro s0
      rw [← integral_const_mul]
      have hrewrite : ∀ u : ℕ → Fin 9,
          pSurv * ((if trajSA (modeOf Q) s0 u s = x then (1 : ℝ) else 0) *
            traceProd Q s0 u s (d + 1) * g (trajSA (modeOf Q) s0 u (s + (d + 1)))) =
          ((if trajSA (modeOf Q) s0 u s = x then (1 : ℝ) else 0) * traceProd Q s0 u s d) *
            (gamma * (lam * min 1 (greedyPol Q (trajState (modeOf Q) s0 u (s + d + 1))
                (chooseAct (modeOf Q) (trajState (modeOf Q) s0 u (s + d + 1)) (u (s + d + 1))) /
              muPol (modeOf Q) (trajState (modeOf Q) s0 u (s + d + 1))
                (chooseAct (modeOf Q) (trajState (modeOf Q) s0 u (s + d + 1)) (u (s + d + 1))))) *
              pSurv * g (saOf (trajState (modeOf Q) s0 u (s + d + 1))
                (chooseAct (modeOf Q) (trajState (modeOf Q) s0 u (s + d + 1)) (u (s + d + 1))))) := by
        intro u
        have ht : traceProd Q s0 u s (d + 1) =
            traceProd Q s0 u s d * (gamma * c_trace Q s0 u (s + d + 1)) := by
          unfold traceProd; rw [Finset.prod_range_succ]
        rw [ht]
        have hidx : s + (d + 1) = s + d + 1 := by omega
        rw [hidx]
        unfold c_trace trajSA trajAct
        ring
      simp_rw [hrewrite]
      rw [integral_actSeq_peel (s + d + 1)
        (fun u => (if trajSA (modeOf Q) s0 u s = x then (1 : ℝ) else 0) * traceProd Q s0 u s d)
        (fun u a =>
          gamma * (lam * min 1 (greedyPol Q (trajState (modeOf Q) s0 u (s + d + 1))
              (chooseAct (modeOf Q) (trajState (modeOf Q) s0 u (s + d + 1)) a) /
            muPol (modeOf Q) (trajState (modeOf Q) s0 u (s + d + 1))
              (chooseAct (modeOf Q) (trajState (modeOf Q) s0 u (s + d + 1)) a))) *
            pSurv * g (saOf (trajState (modeOf Q) s0 u (s + d + 1))
              (chooseAct (modeOf Q) (trajState (modeOf Q) s0 u (s + d + 1)) a)))
        (fun u u' hu => by
          dsimp only
          rw [trajSA_depends_le (modeOf Q) s0 s (fun j hj => hu j (by omega)),
            traceProd_depends_le Q s0 s d (fun j hj => hu j (by omega))])
        (fun u u' a hu => by
          dsimp only
          rw [trajState_depends_lt (modeOf Q) s0 (s + d + 1) hu])]
      congr 1; ext u
      rw [single_step_retrace_peel]
      have hst : trajState (modeOf Q) s0 u (s + d + 1) = nextState (trajSA (modeOf Q) s0 u (s + d)) := rfl
      rw [hst, retrace_step_mulVec]
    have hpow : pSurv ^ (s + (d + 1)) = pSurv ^ (s + d) * pSurv := by
      rw [show s + (d + 1) = (s + d) + 1 by omega, pow_succ]
    rw [hpow, mul_assoc, ← integral_const_mul]
    simp_rw [hpeel]
    rw [retrace_backward_induction Q x s d (M.mulVec g)]
    rw [Matrix.mulVec_mulVec, ← pow_succ]

lemma matSupNorm_retrace_contraction (Q : Fin 4 → ℝ) :
    ∀ (d : ℕ) (g : Fin 4 → ℝ),
      supNorm ((((gamma * lam) • P_mat (minPol (greedyPol Q) (behavPol Q))) ^ d).mulVec g) ≤
        (9 / 10 : ℝ) ^ d * supNorm g := by
  set M := (gamma * lam) • P_mat (minPol (greedyPol Q) (behavPol Q))
  have h1 : ∀ v : Fin 4 → ℝ, supNorm (M.mulVec v) ≤ (9 / 10 : ℝ) * supNorm v := by
    intro v
    rw [supNorm_le_iff]
    intro y
    rw [← retrace_step_mulVec]
    have hsum :
        |∑ act : Fin 2, gamma * lam * pSurv *
          minPol (greedyPol Q) (behavPol Q) (nextState y) act * v (saOf (nextState y) act)| ≤
        ∑ act : Fin 2, (9 / 10 : ℝ) * greedyPol Q (nextState y) act * supNorm v := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun act _ => ?_)
      have hmin_nn : 0 ≤ minPol (greedyPol Q) (behavPol Q) (nextState y) act :=
        le_min ((greedyPol_isPolicy Q).1 _ _) ((muPol_isPolicy (modeOf Q)).1 _ _)
      have hmin_le : minPol (greedyPol Q) (behavPol Q) (nextState y) act ≤
          greedyPol Q (nextState y) act := min_le_left _ _
      have hgp : gamma * lam * pSurv = 9 / 10 := by unfold gamma lam pSurv; norm_num
      rw [hgp, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10),
        abs_of_nonneg hmin_nn]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hmin_le (by norm_num))
        (abs_le_supNorm v _) (abs_nonneg _) (mul_nonneg (by norm_num) ((greedyPol_isPolicy Q).1 _ _))
    calc
      |∑ act : Fin 2, gamma * lam * pSurv *
          minPol (greedyPol Q) (behavPol Q) (nextState y) act * v (saOf (nextState y) act)|
          ≤ ∑ act : Fin 2, (9 / 10 : ℝ) * greedyPol Q (nextState y) act * supNorm v := hsum
      _ = (9 / 10 : ℝ) * (∑ act : Fin 2, greedyPol Q (nextState y) act) * supNorm v := by
          simp only [Fin.sum_univ_two]; ring
      _ = (9 / 10 : ℝ) * supNorm v := by
          rw [(greedyPol_isPolicy Q).2 (nextState y), mul_one]
  intro d
  induction d with
  | zero =>
    intro g
    simp
  | succ d ih =>
    intro g
    rw [pow_succ, ← Matrix.mulVec_mulVec, pow_succ]
    calc supNorm ((M ^ d).mulVec (M.mulVec g))
        ≤ (9 / 10 : ℝ) ^ d * supNorm (M.mulVec g) := ih (M.mulVec g)
      _ ≤ (9 / 10 : ℝ) ^ d * ((9 / 10 : ℝ) * supNorm g) :=
          mul_le_mul_of_nonneg_left (h1 g) (by positivity)
      _ = (9 / 10 : ℝ) ^ d * (9 / 10 : ℝ) * supNorm g := by ring

lemma summable_retrace_neumann (Q : Fin 4 → ℝ) (g : Fin 4 → ℝ) (x : Fin 4) :
    Summable fun d : ℕ =>
      ((((gamma * lam) • P_mat (minPol (greedyPol Q) (behavPol Q))) ^ d).mulVec g) x := by
  refine Summable.of_norm_bounded (g := fun d : ℕ => (9 / 10 : ℝ) ^ d * supNorm g)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _) fun d => ?_
  rw [Real.norm_eq_abs]
  exact le_trans (abs_le_supNorm _ x) (matSupNorm_retrace_contraction Q d g)

lemma integral_geom_td_err (Q : Fin 4 → ℝ) (s0 : Fin 2) (u : ℕ → Fin 9) (t : ℕ) :
    ∫ n : ℕ, (if t < n + 1 then td_err Q (s0, n, u) t else 0) ∂geomMeasure =
      pSurv ^ t * (T_pi (greedyPol Q) Q - Q) (trajSA (modeOf Q) s0 u t) := by
  set y := trajSA (modeOf Q) s0 u t
  set r_q := reward y - Q y
  set v_next := gamma * V_pi (greedyPol Q) Q (trajState (modeOf Q) s0 u (t + 1))
  have hsplit : ∀ n : ℕ,
      (if t < n + 1 then td_err Q (s0, n, u) t else 0) =
        r_q * (if t ≤ n then (1 : ℝ) else 0) + v_next * (if t + 1 ≤ n then (1 : ℝ) else 0) := by
    intro n
    unfold td_err epLen
    by_cases h1 : t ≤ n
    · have ht1 : t < n + 1 := Nat.lt_succ_of_le h1
      by_cases h2 : t + 1 ≤ n
      · have ht2 : t + 1 < n + 1 := Nat.lt_succ_of_le h2
        simp only [ht1, ht2, h1, h2, ↓reduceIte, r_q, v_next, y]
        ring
      · have ht2 : ¬ t + 1 < n + 1 := by omega
        simp only [ht1, ht2, h1, h2, ↓reduceIte, r_q, v_next, y]
        ring
    · have ht1 : ¬ t < n + 1 := by omega
      have h2 : ¬ t + 1 ≤ n := by omega
      simp only [ht1, h1, h2, ↓reduceIte]
      ring
  simp_rw [hsplit]
  have hint1 : Integrable (fun n : ℕ => r_q * if t ≤ n then (1 : ℝ) else 0) geomMeasure := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable |r_q|
      (Eventually.of_forall fun n => by
        rw [Real.norm_eq_abs, abs_mul]; split_ifs <;> simp [abs_nonneg])
  have hint2 : Integrable (fun n : ℕ => v_next * if t + 1 ≤ n then (1 : ℝ) else 0) geomMeasure := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable |v_next|
      (Eventually.of_forall fun n => by
        rw [Real.norm_eq_abs, abs_mul]; split_ifs <;> simp [abs_nonneg])
  rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    integral_geom_tail t, integral_geom_tail (t + 1)]
  have hst : trajState (modeOf Q) s0 u (t + 1) = nextState y := rfl
  simp only [Pi.sub_apply, T_pi, P_op_eq_pSurv, r_q, v_next, hst, pow_succ]
  ring

def epProjPair (q : (Fin 4 → ℝ) × EpNoise) : Fin 2 × (ℕ → Fin 9) :=
  (q.2.1, q.2.2.2)

lemma measurable_epProjPair : Measurable epProjPair :=
  (measurable_fst.comp measurable_snd).prodMk
    (measurable_snd.comp (measurable_snd.comp measurable_snd))

lemma measurable_Delta_ep_uncurry (x : Fin 4) :
    Measurable (fun q : (Fin 4 → ℝ) × EpNoise => Delta_ep q.1 q.2 x) := by
  have hmode : Measurable modeOf := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0)
  have hgreedy : ∀ s a : Fin 2, Measurable (fun Q : Fin 4 → ℝ => greedyPol Q s a) := fun s a => by
    fin_cases s <;> fin_cases a <;> simp only [greedyPol]
    · exact Measurable.ite (measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0))
        measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0))
        measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le (measurable_pi_apply 3) (measurable_pi_apply 2))
        measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le (measurable_pi_apply 3) (measurable_pi_apply 2))
        measurable_const measurable_const
  have hsplit_mode : ∀ (f0 f1 : (Fin 4 → ℝ) × EpNoise → ℝ),
      Measurable f0 → Measurable f1 →
      Measurable (fun q : (Fin 4 → ℝ) × EpNoise => if modeOf q.1 = 0 then f0 q else f1 q) :=
    fun f0 f1 hf0 hf1 =>
      Measurable.ite ((hmode.comp measurable_fst) (measurableSet_singleton 0)) hf0 hf1
  have hctrace : ∀ t : ℕ, Measurable (fun q : (Fin 4 → ℝ) × EpNoise => c_trace q.1 q.2.1 q.2.2.2 t) := by
    intro t
    have hcase : ∀ m : Fin 2, Measurable (fun q : (Fin 4 → ℝ) × EpNoise =>
        lam * min 1 (greedyPol q.1 (trajState m q.2.1 q.2.2.2 t) (trajAct m q.2.1 q.2.2.2 t) /
          muPol m (trajState m q.2.1 q.2.2.2 t) (trajAct m q.2.1 q.2.2.2 t))) := fun m => by
      have hst : Measurable (fun q : (Fin 4 → ℝ) × EpNoise => trajState m q.2.1 q.2.2.2 t) :=
        (measurable_trajState m t).comp measurable_epProjPair
      have hact : Measurable (fun q : (Fin 4 → ℝ) × EpNoise => trajAct m q.2.1 q.2.2.2 t) :=
        (measurable_trajAct m t).comp measurable_epProjPair
      have hnum : Measurable (fun q : (Fin 4 → ℝ) × EpNoise =>
          greedyPol q.1 (trajState m q.2.1 q.2.2.2 t) (trajAct m q.2.1 q.2.2.2 t)) := by
        have heq : (fun q : (Fin 4 → ℝ) × EpNoise =>
            greedyPol q.1 (trajState m q.2.1 q.2.2.2 t) (trajAct m q.2.1 q.2.2.2 t)) =
            fun q => ∑ s : Fin 2, ∑ a : Fin 2,
              (if trajState m q.2.1 q.2.2.2 t = s ∧ trajAct m q.2.1 q.2.2.2 t = a then (1 : ℝ) else 0) *
                greedyPol q.1 s a := by
          ext q
          rw [Finset.sum_eq_single (trajState m q.2.1 q.2.2.2 t)]
          · rw [Finset.sum_eq_single (trajAct m q.2.1 q.2.2.2 t)]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b _ hb
            exact Finset.sum_eq_zero fun a _ => by simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [heq]
        refine Finset.measurable_sum _ fun s _ => Finset.measurable_sum _ fun a _ => ?_
        exact (Measurable.ite ((hst (measurableSet_singleton s)).inter (hact (measurableSet_singleton a)))
          measurable_const measurable_const).mul ((hgreedy s a).comp measurable_fst)
      have hden : Measurable (fun q : (Fin 4 → ℝ) × EpNoise =>
          muPol m (trajState m q.2.1 q.2.2.2 t) (trajAct m q.2.1 q.2.2.2 t)) :=
        (measurable_of_finite (fun p : Fin 2 × Fin 2 => muPol m p.1 p.2)).comp (hst.prodMk hact)
      exact measurable_const.mul (measurable_const.min (hnum.div hden))
    have heq : (fun q : (Fin 4 → ℝ) × EpNoise => c_trace q.1 q.2.1 q.2.2.2 t) =
        fun q => if modeOf q.1 = 0 then
          lam * min 1 (greedyPol q.1 (trajState 0 q.2.1 q.2.2.2 t) (trajAct 0 q.2.1 q.2.2.2 t) /
            muPol 0 (trajState 0 q.2.1 q.2.2.2 t) (trajAct 0 q.2.1 q.2.2.2 t))
        else
          lam * min 1 (greedyPol q.1 (trajState 1 q.2.1 q.2.2.2 t) (trajAct 1 q.2.1 q.2.2.2 t) /
            muPol 1 (trajState 1 q.2.1 q.2.2.2 t) (trajAct 1 q.2.1 q.2.2.2 t)) := by
      ext q; unfold c_trace
      rcases hm : modeOf q.1 with ⟨v, hv⟩
      interval_cases v <;> rfl
    rw [heq]
    exact hsplit_mode _ _ (hcase 0) (hcase 1)
  have hetrace : ∀ t : ℕ, Measurable (fun q : (Fin 4 → ℝ) × EpNoise => e_trace q.1 q.2.1 q.2.2.2 x t) := by
    intro t
    have hind : ∀ t' : ℕ, Measurable (fun q : (Fin 4 → ℝ) × EpNoise =>
        if trajSA (modeOf q.1) q.2.1 q.2.2.2 t' = x then (1 : ℝ) else 0) := fun t' => by
      have heq : (fun q : (Fin 4 → ℝ) × EpNoise =>
          if trajSA (modeOf q.1) q.2.1 q.2.2.2 t' = x then (1 : ℝ) else 0) =
          fun q => if modeOf q.1 = 0 then
            (if trajSA 0 q.2.1 q.2.2.2 t' = x then (1 : ℝ) else 0)
          else (if trajSA 1 q.2.1 q.2.2.2 t' = x then (1 : ℝ) else 0) := by
        ext q; rcases hm : modeOf q.1 with ⟨v, hv⟩; interval_cases v <;> rfl
      rw [heq]
      refine hsplit_mode _ _ ?_ ?_
      · exact (measurable_of_finite (fun y : Fin 4 => if y = x then (1 : ℝ) else 0)).comp
          ((measurable_trajSA 0 t').comp measurable_epProjPair)
      · exact (measurable_of_finite (fun y : Fin 4 => if y = x then (1 : ℝ) else 0)).comp
          ((measurable_trajSA 1 t').comp measurable_epProjPair)
    induction t with
    | zero => exact hind 0
    | succ t ih =>
      simp only [e_trace]
      exact ((measurable_const.mul (hctrace (t + 1))).mul ih).add (hind (t + 1))
  have htd : ∀ t : ℕ, Measurable (fun q : (Fin 4 → ℝ) × EpNoise => td_err q.1 q.2 t) := fun t => by
    have hcase : ∀ m : Fin 2, Measurable (fun q : (Fin 4 → ℝ) × EpNoise =>
        reward (trajSA m q.2.1 q.2.2.2 t) +
          gamma * (if t + 1 < epLen q.2 then V_pi (greedyPol q.1) q.1 (trajState m q.2.1 q.2.2.2 (t + 1)) else 0) -
          q.1 (trajSA m q.2.1 q.2.2.2 t)) := fun m => by
      have hst_t : Measurable (fun q : (Fin 4 → ℝ) × EpNoise => trajSA m q.2.1 q.2.2.2 t) :=
        (measurable_trajSA m t).comp measurable_epProjPair
      have hst_n : Measurable (fun q : (Fin 4 → ℝ) × EpNoise => trajState m q.2.1 q.2.2.2 (t + 1)) :=
        (measurable_trajState m (t + 1)).comp measurable_epProjPair
      have hr : Measurable (fun q : (Fin 4 → ℝ) × EpNoise => reward (trajSA m q.2.1 q.2.2.2 t)) :=
        (measurable_of_finite reward).comp hst_t
      have hQeval : Measurable (fun q : (Fin 4 → ℝ) × EpNoise => q.1 (trajSA m q.2.1 q.2.2.2 t)) := by
        have heq : (fun q : (Fin 4 → ℝ) × EpNoise => q.1 (trajSA m q.2.1 q.2.2.2 t)) =
            fun q => ∑ y : Fin 4, (if trajSA m q.2.1 q.2.2.2 t = y then (1 : ℝ) else 0) * q.1 y := by
          ext q
          rw [Finset.sum_eq_single (trajSA m q.2.1 q.2.2.2 t)]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [heq]
        refine Finset.measurable_sum _ fun y _ => ?_
        exact ((measurable_of_finite (fun z : Fin 4 => if z = y then (1 : ℝ) else 0)).comp hst_t).mul
          ((measurable_pi_apply y).comp measurable_fst)
      have hV : Measurable (fun q : (Fin 4 → ℝ) × EpNoise =>
          V_pi (greedyPol q.1) q.1 (trajState m q.2.1 q.2.2.2 (t + 1))) := by
        have heq : (fun q : (Fin 4 → ℝ) × EpNoise =>
            V_pi (greedyPol q.1) q.1 (trajState m q.2.1 q.2.2.2 (t + 1))) =
            fun q => ∑ s : Fin 2, (if trajState m q.2.1 q.2.2.2 (t + 1) = s then (1 : ℝ) else 0) *
              (∑ a : Fin 2, greedyPol q.1 s a * q.1 (saOf s a)) := by
          ext q
          rw [Finset.sum_eq_single (trajState m q.2.1 q.2.2.2 (t + 1))]
          · simp [V_pi]
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [heq]
        refine Finset.measurable_sum _ fun s _ => ?_
        refine ((measurable_of_finite (fun s' : Fin 2 => if s' = s then (1 : ℝ) else 0)).comp hst_n).mul ?_
        refine Finset.measurable_sum _ fun a _ => ?_
        exact ((hgreedy s a).comp measurable_fst).mul ((measurable_pi_apply (saOf s a)).comp measurable_fst)
      have hlt : MeasurableSet {q : (Fin 4 → ℝ) × EpNoise | t + 1 < epLen q.2} :=
        measurableSet_lt measurable_const (measurable_epLen.comp measurable_snd)
      exact (hr.add (measurable_const.mul (Measurable.ite hlt hV measurable_const))).sub hQeval
    have heq : (fun q : (Fin 4 → ℝ) × EpNoise => td_err q.1 q.2 t) =
        fun q => if modeOf q.1 = 0 then
          reward (trajSA 0 q.2.1 q.2.2.2 t) +
            gamma * (if t + 1 < epLen q.2 then V_pi (greedyPol q.1) q.1 (trajState 0 q.2.1 q.2.2.2 (t + 1)) else 0) -
            q.1 (trajSA 0 q.2.1 q.2.2.2 t)
        else
          reward (trajSA 1 q.2.1 q.2.2.2 t) +
            gamma * (if t + 1 < epLen q.2 then V_pi (greedyPol q.1) q.1 (trajState 1 q.2.1 q.2.2.2 (t + 1)) else 0) -
            q.1 (trajSA 1 q.2.1 q.2.2.2 t) := by
      ext q; unfold td_err; rcases hm : modeOf q.1 with ⟨v, hv⟩; interval_cases v <;> rfl
    rw [heq]
    exact hsplit_mode _ _ (hcase 0) (hcase 1)
  let g : ℕ → (Fin 4 → ℝ) × EpNoise → ℝ := fun N q =>
    ∑ t ∈ Finset.range N, if t < epLen q.2 then e_trace q.1 q.2.1 q.2.2.2 x t * td_err q.1 q.2 t else 0
  have hg_meas : ∀ N, Measurable (g N) := fun N => by
    refine Finset.measurable_sum _ fun t _ => ?_
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_epLen.comp measurable_snd))
      ((hetrace t).mul (htd t)) measurable_const
  refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.2 fun q => ?_)
  refine tendsto_atTop_of_eventually_const (i₀ := epLen q.2) fun N hN => ?_
  simp only [g, Delta_ep]
  rw [← Finset.sum_subset (Finset.range_mono hN)]
  · refine Finset.sum_congr rfl fun t ht => ?_
    simp [Finset.mem_range.1 ht]
  · intro t _ ht
    have hge : ¬ t < epLen q.2 := by simpa [Finset.mem_range] using ht
    simp [hge]

lemma measurable_Z_ep_uncurry (x : Fin 4) :
    Measurable (fun q : (Fin 4 → ℝ) × EpNoise => Z_ep q.1 q.2 x) := by
  have hmode : Measurable (fun q : (Fin 4 → ℝ) × EpNoise => modeOf q.1) :=
    Measurable.ite (measurableSet_le ((measurable_pi_apply 1).comp measurable_fst)
      ((measurable_pi_apply 0).comp measurable_fst)) measurable_const measurable_const
  exact ((measurable_of_finite (fun m : Fin 2 => W_vec m x)).comp hmode).mul
    (measurable_Delta_ep_uncurry x)

private def retraceTerm (Q : Fin 4 → ℝ) (x : Fin 4) (p : ℕ × ℕ) (ξ : EpNoise) : ℝ :=
  if p.1 + p.2 < epLen ξ then
    (if trajSA (modeOf Q) ξ.1 ξ.2.2 p.1 = x then (1 : ℝ) else 0) *
      traceProd Q ξ.1 ξ.2.2 p.1 p.2 * td_err Q ξ (p.1 + p.2)
  else 0

private lemma Delta_ep_eq_tsum_terms (Q : Fin 4 → ℝ) (x : Fin 4) (ξ : EpNoise) :
    Delta_ep Q ξ x = ∑' p : ℕ × ℕ, retraceTerm Q x p ξ := by
  set S := (Finset.range (epLen ξ)) ×ˢ (Finset.range (epLen ξ))
  rw [tsum_eq_sum (s := S)]
  · unfold Delta_ep
    simp_rw [e_trace_unroll, Finset.sum_mul]
    rw [Finset.sum_product]
    have hinner : ∀ s ∈ Finset.range (epLen ξ),
        (∑ d ∈ Finset.range (epLen ξ), retraceTerm Q x (s, d) ξ) =
          ∑ t ∈ Finset.Ico s (epLen ξ),
            (if trajSA (modeOf Q) ξ.1 ξ.2.2 s = x then (1 : ℝ) else 0) *
              traceProd Q ξ.1 ξ.2.2 s (t - s) * td_err Q ξ t := by
      intro s hs
      have hs_lt : s < epLen ξ := Finset.mem_range.1 hs
      rw [← Finset.sum_subset (Finset.range_mono (Nat.sub_le (epLen ξ) s))]
      · refine Finset.sum_nbij (fun d => s + d) ?_ ?_ ?_ ?_
        · intro d hd
          simp only [Finset.mem_range, Finset.mem_Ico] at hd ⊢
          omega
        · intro d1 _ d2 _ h
          dsimp only at h
          omega
        · intro t ht
          simp only [Finset.mem_coe, Finset.mem_Ico] at ht
          refine ⟨t - s, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_range]
          omega
        · intro d hd
          have hd_lt : d < epLen ξ - s := Finset.mem_range.1 hd
          have hlt : s + d < epLen ξ := by omega
          simp only [retraceTerm, if_pos hlt, Nat.add_sub_cancel_left]
      · intro d _ hd
        have hge : ¬ s + d < epLen ξ := by
          have := Finset.mem_range.not.1 hd
          omega
        simp only [retraceTerm, if_neg hge]
    rw [Finset.sum_congr rfl hinner]
    have hswap :
        (∑ t ∈ Finset.range (epLen ξ), ∑ s ∈ Finset.range (t + 1),
          (if trajSA (modeOf Q) ξ.1 ξ.2.2 s = x then (1 : ℝ) else 0) *
            traceProd Q ξ.1 ξ.2.2 s (t - s) * td_err Q ξ t) =
        ∑ t ∈ Finset.range (epLen ξ), ∑ s ∈ Finset.range (epLen ξ),
          if s ≤ t then
            (if trajSA (modeOf Q) ξ.1 ξ.2.2 s = x then (1 : ℝ) else 0) *
              traceProd Q ξ.1 ξ.2.2 s (t - s) * td_err Q ξ t
          else 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht_lt : t < epLen ξ := Finset.mem_range.1 ht
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt ht_lt))]
      · refine Finset.sum_congr rfl fun s hs => ?_
        rw [if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))]
      · intro s _ hs
        rw [if_neg (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hs)]
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun t _ => rfl
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    tauto
  · intro p hp
    have hge : ¬ p.1 + p.2 < epLen ξ := by
      intro hlt
      exact hp (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩)
    simp only [retraceTerm, if_neg hge]

private lemma integral_epMeasure_tail (n : ℕ) :
    ∫ ξ : EpNoise, (if n ≤ ξ.2.1 then (1 : ℝ) else 0) ∂epMeasure = pSurv ^ n := by
  have hint_ind : Integrable (fun ξ : EpNoise => if n ≤ ξ.2.1 then (1 : ℝ) else 0) epMeasure :=
    Integrable.of_bound (Measurable.ite (measurableSet_le measurable_const
      (measurable_fst.comp measurable_snd)) measurable_const measurable_const).aestronglyMeasurable
      1 (Eventually.of_forall fun ξ => by split_ifs <;> norm_num)
  unfold epMeasure at hint_ind ⊢
  rw [integral_prod _ hint_ind]
  have h1 : ∀ s0 : Fin 2,
      ∫ q : ℕ × (ℕ → Fin 9), (if n ≤ (s0, q).2.1 then (1 : ℝ) else 0)
        ∂(geomMeasure.prod actSeqMeasure) = pSurv ^ n := fun _ => by
    have hi : Integrable (fun q : ℕ × (ℕ → Fin 9) => if n ≤ q.1 then (1 : ℝ) else 0)
        (geomMeasure.prod actSeqMeasure) :=
      Integrable.of_bound (Measurable.ite (measurableSet_le measurable_const measurable_fst)
        measurable_const measurable_const).aestronglyMeasurable 1
        (Eventually.of_forall fun q => by split_ifs <;> norm_num)
    dsimp only
    rw [integral_prod _ hi]
    dsimp only
    simp only [integral_const, measureReal_univ_eq_one, one_smul]
    exact integral_geom_tail n
  simp_rw [h1]
  rw [integral_const, measureReal_univ_eq_one, one_smul]

private lemma measurable_retraceTerm (Q : Fin 4 → ℝ) (x : Fin 4) (p : ℕ × ℕ) :
    Measurable (retraceTerm Q x p) := by
  have hproj : Measurable (fun ξ : EpNoise => (ξ.1, ξ.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hlt : MeasurableSet {ξ : EpNoise | p.1 + p.2 < epLen ξ} :=
    measurableSet_lt measurable_const measurable_epLen
  have hind : Measurable (fun ξ : EpNoise => if trajSA (modeOf Q) ξ.1 ξ.2.2 p.1 = x then (1 : ℝ) else 0) :=
    (measurable_of_finite (fun y : Fin 4 => if y = x then (1 : ℝ) else 0)).comp
      ((measurable_trajSA (modeOf Q) p.1).comp hproj)
  have htp : Measurable (fun ξ : EpNoise => traceProd Q ξ.1 ξ.2.2 p.1 p.2) := by
    have hc : ∀ j : ℕ, Measurable (fun ξ : EpNoise => gamma * c_trace Q ξ.1 ξ.2.2 (p.1 + j + 1)) := fun j => by
      let gpair : Fin 2 × Fin 2 → ℝ := fun a =>
        gamma * (lam * min 1 (greedyPol Q a.1 a.2 / muPol (modeOf Q) a.1 a.2))
      have hst : Measurable (fun ξ : EpNoise => trajState (modeOf Q) ξ.1 ξ.2.2 (p.1 + j + 1)) :=
        (measurable_trajState (modeOf Q) (p.1 + j + 1)).comp hproj
      have hact : Measurable (fun ξ : EpNoise => trajAct (modeOf Q) ξ.1 ξ.2.2 (p.1 + j + 1)) :=
        (measurable_trajAct (modeOf Q) (p.1 + j + 1)).comp hproj
      have heq : (fun ξ : EpNoise => gamma * c_trace Q ξ.1 ξ.2.2 (p.1 + j + 1)) =
          gpair ∘ fun ξ => (trajState (modeOf Q) ξ.1 ξ.2.2 (p.1 + j + 1),
            trajAct (modeOf Q) ξ.1 ξ.2.2 (p.1 + j + 1)) := by
        ext ξ; rfl
      rw [heq]
      exact (measurable_of_countable gpair).comp (hst.prodMk hact)
    exact Finset.measurable_prod (Finset.range p.2) fun j _ => hc j
  have htd : Measurable (fun ξ : EpNoise => td_err Q ξ (p.1 + p.2)) := by
    unfold td_err
    have hst_t : Measurable (fun ξ : EpNoise => trajSA (modeOf Q) ξ.1 ξ.2.2 (p.1 + p.2)) :=
      (measurable_trajSA (modeOf Q) (p.1 + p.2)).comp hproj
    have hst_n : Measurable (fun ξ : EpNoise => trajState (modeOf Q) ξ.1 ξ.2.2 (p.1 + p.2 + 1)) :=
      (measurable_trajState (modeOf Q) (p.1 + p.2 + 1)).comp hproj
    exact (((measurable_of_finite reward).comp hst_t).add
      (measurable_const.mul (Measurable.ite (measurableSet_lt measurable_const measurable_epLen)
        ((measurable_of_finite (V_pi (greedyPol Q) Q)).comp hst_n) measurable_const))).sub
      ((measurable_of_finite Q).comp hst_t)
  exact Measurable.ite hlt ((hind.mul htp).mul htd) measurable_const

private lemma norm_retraceTerm_le (Q : Fin 4 → ℝ) (x : Fin 4) (p : ℕ × ℕ) (ξ : EpNoise) :
    ‖retraceTerm Q x p ξ‖ ≤
      (10 + 2 * supNorm Q) * gamma ^ p.2 * (if p.1 + p.2 ≤ ξ.2.1 then (1 : ℝ) else 0) := by
  simp only [retraceTerm, Real.norm_eq_abs]
  by_cases hlt : p.1 + p.2 < epLen ξ
  · have hle : p.1 + p.2 ≤ ξ.2.1 := Nat.lt_succ_iff.1 hlt
    rw [if_pos hlt, if_pos hle, mul_one, abs_mul, abs_mul]
    have hi : |if trajSA (modeOf Q) ξ.1 ξ.2.2 p.1 = x then (1 : ℝ) else 0| ≤ 1 := by
      split_ifs <;> norm_num
    have htp : |traceProd Q ξ.1 ξ.2.2 p.1 p.2| ≤ gamma ^ p.2 := by
      rw [abs_of_nonneg (traceProd_nonneg Q ξ.1 ξ.2.2 p.1 p.2)]
      exact traceProd_le_gamma_pow Q ξ.1 ξ.2.2 p.1 p.2
    have htd := abs_td_err_le Q ξ (p.1 + p.2)
    have hgam : (0 : ℝ) ≤ gamma ^ p.2 := by unfold gamma; positivity
    calc
      |if trajSA (modeOf Q) ξ.1 ξ.2.2 p.1 = x then (1 : ℝ) else 0| *
          |traceProd Q ξ.1 ξ.2.2 p.1 p.2| * |td_err Q ξ (p.1 + p.2)|
          ≤ 1 * gamma ^ p.2 * (10 + 2 * supNorm Q) :=
            mul_le_mul (mul_le_mul hi htp (abs_nonneg _) (by norm_num)) htd
              (abs_nonneg _) (by positivity)
      _ = (10 + 2 * supNorm Q) * gamma ^ p.2 := by ring
  · have hle : ¬ p.1 + p.2 ≤ ξ.2.1 := by unfold epLen at hlt; omega
    rw [if_neg hlt, if_neg hle, abs_zero, mul_zero]

private lemma integrable_retraceTerm (Q : Fin 4 → ℝ) (x : Fin 4) (p : ℕ × ℕ) :
    Integrable (retraceTerm Q x p) epMeasure :=
  Integrable.of_bound (measurable_retraceTerm Q x p).aestronglyMeasurable
    ((10 + 2 * supNorm Q) * gamma ^ p.2)
    (Eventually.of_forall fun ξ => by
      refine (norm_retraceTerm_le Q x p ξ).trans ?_
      have hsn := supNorm_nonneg Q
      have hgam : (0 : ℝ) ≤ gamma ^ p.2 := by unfold gamma; positivity
      split_ifs <;> nlinarith)

private lemma integral_retraceTerm (Q : Fin 4 → ℝ) (x : Fin 4) (p : ℕ × ℕ) :
    ∫ ξ, retraceTerm Q x p ξ ∂epMeasure =
      stepProb (modeOf Q) p.1 x *
        ((((gamma * lam) • P_mat (minPol (greedyPol Q) (behavPol Q))) ^ p.2).mulVec
          (T_pi (greedyPol Q) Q - Q)) x := by
  have hint := integrable_retraceTerm Q x p
  unfold epMeasure at hint ⊢
  rw [integral_prod _ hint]
  have hinner : ∀ s0 : Fin 2,
      ∫ q : ℕ × (ℕ → Fin 9), retraceTerm Q x p (s0, q) ∂(geomMeasure.prod actSeqMeasure) =
        pSurv ^ (p.1 + p.2) * ∫ u : ℕ → Fin 9,
          (if trajSA (modeOf Q) s0 u p.1 = x then (1 : ℝ) else 0) *
            traceProd Q s0 u p.1 p.2 * (T_pi (greedyPol Q) Q - Q) (trajSA (modeOf Q) s0 u (p.1 + p.2))
          ∂actSeqMeasure := by
    intro s0
    have hint_s0 : Integrable (fun q : ℕ × (ℕ → Fin 9) => retraceTerm Q x p (s0, q))
        (geomMeasure.prod actSeqMeasure) := by
      refine Integrable.of_bound
        ((measurable_retraceTerm Q x p).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        ((10 + 2 * supNorm Q) * gamma ^ p.2) (Eventually.of_forall fun q => by
          refine (norm_retraceTerm_le Q x p (s0, q)).trans ?_
          have hsn := supNorm_nonneg Q
          have hgam : (0 : ℝ) ≤ gamma ^ p.2 := by unfold gamma; positivity
          split_ifs <;> nlinarith)
    rw [integral_prod_symm _ hint_s0, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hfactor : ∀ n : ℕ, retraceTerm Q x p (s0, n, u) =
        ((if trajSA (modeOf Q) s0 u p.1 = x then (1 : ℝ) else 0) * traceProd Q s0 u p.1 p.2) *
          (if p.1 + p.2 < n + 1 then td_err Q (s0, n, u) (p.1 + p.2) else 0) := by
      intro n
      simp only [retraceTerm, epLen]
      split_ifs <;> ring
    simp_rw [hfactor]
    rw [integral_const_mul, integral_geom_td_err Q s0 u (p.1 + p.2)]
    ring
  simp_rw [hinner]
  rw [integral_const_mul]
  exact retrace_backward_induction Q x p.1 p.2 (T_pi (greedyPol Q) Q - Q)

private lemma lintegral_retraceTerm_le (Q : Fin 4 → ℝ) (x : Fin 4) (p : ℕ × ℕ) :
    ∫⁻ ξ, ‖retraceTerm Q x p ξ‖ₑ ∂epMeasure ≤
      ENNReal.ofReal ((10 + 2 * supNorm Q) * pSurv ^ p.1 * (9 / 10 : ℝ) ^ p.2) := by
  rw [← ofReal_integral_norm_eq_lintegral_enorm (integrable_retraceTerm Q x p)]
  apply ENNReal.ofReal_le_ofReal
  have hint_rhs : Integrable (fun ξ : EpNoise =>
      (10 + 2 * supNorm Q) * gamma ^ p.2 * (if p.1 + p.2 ≤ ξ.2.1 then (1 : ℝ) else 0))
      epMeasure := by
    refine Integrable.of_bound ?_ ((10 + 2 * supNorm Q) * gamma ^ p.2)
      (Eventually.of_forall fun ξ => by
        have hsn := supNorm_nonneg Q; have hg : (0 : ℝ) ≤ gamma ^ p.2 := by unfold gamma; positivity
        rw [Real.norm_eq_abs]
        split_ifs
        · rw [mul_one, abs_of_nonneg (mul_nonneg (by linarith) hg)]
        · rw [mul_zero, abs_zero]; exact mul_nonneg (by linarith) hg)
    exact (measurable_const.mul (Measurable.ite (measurableSet_le measurable_const
      (measurable_fst.comp measurable_snd)) measurable_const measurable_const)).aestronglyMeasurable
  have hrhs_val :
      ∫ ξ : EpNoise, (10 + 2 * supNorm Q) * gamma ^ p.2 *
        (if p.1 + p.2 ≤ ξ.2.1 then (1 : ℝ) else 0) ∂epMeasure =
        (10 + 2 * supNorm Q) * pSurv ^ p.1 * (9 / 10 : ℝ) ^ p.2 := by
    rw [integral_const_mul, integral_epMeasure_tail (p.1 + p.2), pow_add]
    have hgp : gamma * pSurv = 9 / 10 := by unfold gamma pSurv; norm_num
    rw [← hgp, mul_pow]
    ring
  rw [← hrhs_val]
  exact integral_mono (integrable_retraceTerm Q x p).norm hint_rhs (norm_retraceTerm_le Q x p)

private lemma retraceTerm_lintegral_tsum_ne_top (Q : Fin 4 → ℝ) (x : Fin 4) :
    (∑' p : ℕ × ℕ, ∫⁻ ξ, ‖retraceTerm Q x p ξ‖ₑ ∂epMeasure) ≠ ⊤ := by
  have hsum_real : Summable fun p : ℕ × ℕ =>
      (10 + 2 * supNorm Q) * pSurv ^ p.1 * (9 / 10 : ℝ) ^ p.2 := by
    have h1 : Summable fun s : ℕ => pSurv ^ s :=
      summable_geometric_of_lt_one (by unfold pSurv; norm_num) (by unfold pSurv; norm_num)
    have h2 : Summable fun d : ℕ => (9 / 10 : ℝ) ^ d :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (h1.mul_left (10 + 2 * supNorm Q)).mul_of_nonneg h2
      (fun s => mul_nonneg (by linarith [supNorm_nonneg Q]) (by unfold pSurv; positivity))
      (fun d => by positivity)
  have hlt_top : (∑' p : ℕ × ℕ, ∫⁻ ξ, ‖retraceTerm Q x p ξ‖ₑ ∂epMeasure) < ⊤ := by
    calc (∑' p : ℕ × ℕ, ∫⁻ ξ, ‖retraceTerm Q x p ξ‖ₑ ∂epMeasure)
        ≤ ∑' p : ℕ × ℕ, ENNReal.ofReal ((10 + 2 * supNorm Q) * pSurv ^ p.1 * (9 / 10 : ℝ) ^ p.2) :=
          ENNReal.tsum_le_tsum (lintegral_retraceTerm_le Q x)
      _ = ENNReal.ofReal (∑' p : ℕ × ℕ, (10 + 2 * supNorm Q) * pSurv ^ p.1 * (9 / 10 : ℝ) ^ p.2) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun p => by have hsn := supNorm_nonneg Q; unfold pSurv; positivity) hsum_real).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact ne_of_lt hlt_top

private lemma tsum_prod_mul_nonneg {f g : ℕ → ℝ} (hf_nn : ∀ s, 0 ≤ f s)
    (hf : Summable f) (hg : Summable g) :
    (∑' p : ℕ × ℕ, f p.1 * g p.2) = (∑' s : ℕ, f s) * (∑' d : ℕ, g d) := by
  have hsumm : Summable fun p : ℕ × ℕ => f p.1 * g p.2 := by
    refine Summable.of_norm ?_
    have hmul := hf.mul_of_nonneg hg.abs hf_nn (fun d => abs_nonneg _)
    refine hmul.congr fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn p.1)]
  rw [hsumm.tsum_prod' (fun s => hg.mul_left (f s))]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right]

theorem integral_Delta_ep (Q : Fin 4 → ℝ) (x : Fin 4) :
    ∫ ξ : EpNoise, Delta_ep Q ξ x ∂epMeasure =
      N_vec (modeOf Q) x *
        ∑' d : ℕ, ((((gamma * lam) • P_mat (minPol (greedyPol Q) (behavPol Q))) ^ d).mulVec
          (T_pi (greedyPol Q) Q - Q)) x := by
  have hDelta : (fun ξ : EpNoise => Delta_ep Q ξ x) = fun ξ => ∑' p : ℕ × ℕ, retraceTerm Q x p ξ :=
    funext (Delta_ep_eq_tsum_terms Q x)
  rw [hDelta, integral_tsum (fun p => (measurable_retraceTerm Q x p).aestronglyMeasurable)
    (retraceTerm_lintegral_tsum_ne_top Q x)]
  have htsum_eq : (∑' p : ℕ × ℕ, ∫ ξ, retraceTerm Q x p ξ ∂epMeasure) =
      ∑' p : ℕ × ℕ, stepProb (modeOf Q) p.1 x *
        ((((gamma * lam) • P_mat (minPol (greedyPol Q) (behavPol Q))) ^ p.2).mulVec
          (T_pi (greedyPol Q) Q - Q)) x := by
    congr 1; ext p; exact integral_retraceTerm Q x p
  rw [htsum_eq, tsum_prod_mul_nonneg (stepProb_nonneg (modeOf Q) · x)
    (summable_stepProb (modeOf Q) x) (summable_retrace_neumann Q (T_pi (greedyPol Q) Q - Q) x),
    tsum_stepProb_eq_N_vec]

theorem integral_Z_ep_of_Q2_ge_Q3 {Q : Fin 4 → ℝ} (h23 : Q 2 ≥ Q 3) (x : Fin 4) :
    ∫ ξ : EpNoise, Z_ep Q ξ x ∂epMeasure = f_drift (modeOf Q) Q x := by
  unfold Z_ep
  rw [integral_const_mul, integral_Delta_ep]
  set i := modeOf Q
  have hpi : greedyPol Q = piMode i := greedyPol_eq_piMode Q h23
  set M := (gamma * lam) • P_mat (minPol (piMode i) (muPol i))
  set g := T_pi (piMode i) Q - Q
  set w : Fin 4 → ℝ := fun z => ∑' d : ℕ, ((M ^ d).mulVec g) z
  have hw_eq : (B_mat i).mulVec w = g := by
    ext z
    have hB : B_mat i = 1 - M := rfl
    rw [hB, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    have hshift : w z = g z + ∑' d : ℕ, ((M ^ (d + 1)).mulVec g) z := by
      have hs := summable_retrace_neumann Q g z
      simp only [hpi, behavPol] at hs
      simpa [w] using hs.tsum_eq_zero_add
    have hMw : (M.mulVec w) z = ∑' d : ℕ, ((M ^ (d + 1)).mulVec g) z := by
      simp only [Matrix.mulVec, dotProduct]
      have hs : ∀ j : Fin 4, Summable fun d : ℕ => M z j * ((M ^ d).mulVec g) j := fun j => by
        have h := summable_retrace_neumann Q g j
        simp only [hpi, behavPol] at h
        exact h.mul_left (M z j)
      have h1 : (∑ j : Fin 4, M z j * w j) = ∑ j : Fin 4, ∑' d : ℕ, M z j * ((M ^ d).mulVec g) j := by
        refine Finset.sum_congr rfl fun j _ => (tsum_mul_left).symm
      rw [h1, ← Summable.tsum_finsetSum (fun j _ => hs j)]
      congr 1; ext d
      rw [pow_succ']
      change (M.mulVec ((M ^ d).mulVec g)) z = ((M * M ^ d).mulVec g) z
      rw [Matrix.mulVec_mulVec]
    rw [hshift, hMw]
    ring
  have hw_inv : w = (B_inv i).mulVec g := by
    calc w = (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec w := (Matrix.one_mulVec w).symm
      _ = (B_inv i * B_mat i).mulVec w := by rw [B_inv_mul_B i]
      _ = (B_inv i).mulVec ((B_mat i).mulVec w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (B_inv i).mulVec g := by rw [hw_eq]
  have hgoal : W_vec i x * (N_vec i x * w x) = f_drift i Q x := by
    rw [← mul_assoc, W_mul_N i x, hw_inv]
    have hQeq : Q = Q_bar + (Q - Q_bar) := by ext y; simp
    have hd := congr_fun (drift_formula_mode i (Q - Q_bar)) x
    simpa only [← hQeq] using hd
  simpa only [hpi, behavPol] using hgoal

-- Section 16: Sampled Retrace Process, Prefix Factorization, Unconditional L^1, and Lemmas 2 & 3

def eta (k0 k : ℕ) : ℝ := 1 / ((k + k0 : ℕ) : ℝ)

def Q_proc (k0 : ℕ) : ℕ → SampleSpace → (Fin 4 → ℝ)
  | 0, _ => Q_bar
  | k + 1, ω => Q_proc k0 k ω + eta k0 k • Z_ep (Q_proc k0 k ω) (ω k)

def y_proc (k0 k : ℕ) (ω : SampleSpace) : Fin 4 → ℝ :=
  Q_proc k0 k ω - Q_bar

def alpha_proc (k0 k : ℕ) (ω : SampleSpace) (x : Fin 4) : ℝ :=
  eta k0 k * W_vec (modeOf (Q_proc k0 k ω)) x

def Q_prefix (k0 : ℕ) : (k : ℕ) → (Finset.range k → EpNoise) → (Fin 4 → ℝ)
  | 0, _ => Q_bar
  | k + 1, p =>
      let prev := Q_prefix k0 k (fun i => p ⟨i.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 i.2))⟩)
      prev + eta k0 k • Z_ep prev (p ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩)

lemma Q_proc_eq_prefix (k0 : ℕ) : ∀ (k : ℕ) (ω : SampleSpace),
    Q_proc k0 k ω = Q_prefix k0 k ((Finset.range k).restrict ω)
  | 0, _ => rfl
  | k + 1, ω => by
    simp only [Q_proc, Q_prefix]
    rw [Q_proc_eq_prefix k0 k ω]
    rfl

lemma measurable_Q_prefix (k0 : ℕ) : ∀ k : ℕ, Measurable (Q_prefix k0 k)
  | 0 => measurable_const
  | k + 1 => by
    have hprev : Measurable (fun p : Finset.range (k + 1) → EpNoise =>
        Q_prefix k0 k (fun i => p ⟨i.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 i.2))⟩)) :=
      (measurable_Q_prefix k0 k).comp (measurable_pi_lambda _ fun i => measurable_pi_apply _)
    have hlast : Measurable (fun p : Finset.range (k + 1) → EpNoise =>
        p ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩) := measurable_pi_apply _
    have hZ : Measurable (fun p : Finset.range (k + 1) → EpNoise =>
        Z_ep (Q_prefix k0 k (fun i => p ⟨i.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 i.2))⟩))
          (p ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩)) :=
      measurable_pi_lambda _ fun x => (measurable_Z_ep_uncurry x).comp (hprev.prodMk hlast)
    exact hprev.add (measurable_const.smul hZ)

lemma Q_proc_update_coord (k0 k : ℕ) (ω : SampleSpace) (x : Fin 4) :
    Q_proc k0 (k + 1) ω x =
      Q_proc k0 k ω x + alpha_proc k0 k ω x * Delta_ep (Q_proc k0 k ω) (ω k) x := by
  simp only [Q_proc, alpha_proc, Z_ep, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma stronglyMeasurable_Q_proc (k0 k : ℕ) (x : Fin 4) :
    StronglyMeasurable[epFiltration k] (fun ω : SampleSpace => Q_proc k0 k ω x) := by
  have heq : (fun ω : SampleSpace => Q_proc k0 k ω x) =
      (fun p : Finset.range k → EpNoise => Q_prefix k0 k p x) ∘
        ((Finset.range k).restrict (π := fun _ : ℕ => EpNoise)) := by
    ext ω; exact congr_fun (Q_proc_eq_prefix k0 k ω) x
  rw [heq]
  exact (((measurable_pi_apply x).comp (measurable_Q_prefix k0 k)).stronglyMeasurable).comp_measurable
    (comap_measurable ((Finset.range k).restrict (π := fun _ : ℕ => EpNoise)))

lemma stronglyMeasurable_alpha_proc (k0 k : ℕ) (x : Fin 4) :
    StronglyMeasurable[epFiltration k] (fun ω : SampleSpace => alpha_proc k0 k ω x) := by
  have hmode_prefix : Measurable (fun p : Finset.range k → EpNoise => modeOf (Q_prefix k0 k p)) :=
    Measurable.ite (measurableSet_le ((measurable_pi_apply 1).comp (measurable_Q_prefix k0 k))
      ((measurable_pi_apply 0).comp (measurable_Q_prefix k0 k))) measurable_const measurable_const
  have hα_prefix : Measurable (fun p : Finset.range k → EpNoise => eta k0 k * W_vec (modeOf (Q_prefix k0 k p)) x) :=
    measurable_const.mul ((measurable_of_finite (fun m : Fin 2 => W_vec m x)).comp hmode_prefix)
  have heq : (fun ω : SampleSpace => alpha_proc k0 k ω x) =
      (fun p : Finset.range k → EpNoise => eta k0 k * W_vec (modeOf (Q_prefix k0 k p)) x) ∘
        ((Finset.range k).restrict (π := fun _ : ℕ => EpNoise)) := by
    ext ω; simp only [alpha_proc, Function.comp_apply, Q_proc_eq_prefix]
  rw [heq]
  exact hα_prefix.stronglyMeasurable.comp_measurable
    (comap_measurable ((Finset.range k).restrict (π := fun _ : ℕ => EpNoise)))

lemma measurable_supNorm : Measurable supNorm := by
  unfold supNorm
  have ha : ∀ i : Fin 4, Measurable (fun v : Fin 4 → ℝ => |v i|) := fun i =>
    continuous_abs.measurable.comp (measurable_pi_apply i)
  exact ((ha 0).max (ha 1)).max ((ha 2).max (ha 3))

lemma eta_nonneg (k0 k : ℕ) : 0 ≤ eta k0 k := by
  unfold eta; positivity

lemma eta_pos {k0 : ℕ} (hk0 : 1 ≤ k0) (k : ℕ) : 0 < eta k0 k := by
  unfold eta
  have hpos : (0 : ℝ) < ((k + k0 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + k0)
  positivity

-- Unconditional L^1 integrability of ||Q_k||_inf, Delta_k, Z_k (Lemma 3).

lemma measurable_epLen_real : Measurable (fun ξ : EpNoise => (epLen ξ : ℝ)) :=
  (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp measurable_epLen

lemma integrable_supNorm_Q_proc (k0 : ℕ) :
    ∀ k : ℕ, Integrable (fun ω : SampleSpace => supNorm (Q_proc k0 k ω)) P_prob
  | 0 => by
    show Integrable (fun _ : SampleSpace => supNorm Q_bar) P_prob
    exact integrable_const _
  | k + 1 => by
    have ih := integrable_supNorm_Q_proc k0 k
    have hmeas_next : Measurable (fun ω : SampleSpace => supNorm (Q_proc k0 (k + 1) ω)) := by
      have heq : (fun ω : SampleSpace => supNorm (Q_proc k0 (k + 1) ω)) =
          (supNorm ∘ Q_prefix k0 (k + 1)) ∘ (Finset.range (k + 1)).restrict := by
        ext ω; simp only [Function.comp_apply, Q_proc_eq_prefix]
      rw [heq]
      exact (measurable_supNorm.comp (measurable_Q_prefix k0 (k + 1))).comp
        (Finset.measurable_restrict (Finset.range (k + 1)))
    have hbound : ∀ ω : SampleSpace,
        ‖supNorm (Q_proc k0 (k + 1) ω)‖ ≤
          supNorm (Q_proc k0 k ω) +
            (247 * eta k0 k * (10 + 2 * supNorm (Q_proc k0 k ω))) * (epLen (ω k) : ℝ) := by
      intro ω
      rw [Real.norm_eq_abs, abs_of_nonneg (supNorm_nonneg _)]
      have h1 : supNorm (Q_proc k0 (k + 1) ω) ≤
          supNorm (Q_proc k0 k ω) + eta k0 k * supNorm (Z_ep (Q_proc k0 k ω) (ω k)) := by
        calc supNorm (Q_proc k0 k ω + eta k0 k • Z_ep (Q_proc k0 k ω) (ω k))
            ≤ supNorm (Q_proc k0 k ω) + supNorm (eta k0 k • Z_ep (Q_proc k0 k ω) (ω k)) :=
              supNorm_add_le _ _
          _ ≤ supNorm (Q_proc k0 k ω) + eta k0 k * supNorm (Z_ep (Q_proc k0 k ω) (ω k)) := by
              gcongr
              rw [supNorm_le_iff]; intro x
              simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (eta_nonneg k0 k)]
              exact mul_le_mul_of_nonneg_left (abs_le_supNorm _ x) (eta_nonneg k0 k)
      have h2 := supNorm_Z_ep_le (Q_proc k0 k ω) (ω k)
      have h3 := eta_nonneg k0 k
      nlinarith
    have hprod_int : Integrable (fun ω : SampleSpace =>
        (247 * eta k0 k * (10 + 2 * supNorm (Q_proc k0 k ω))) * (epLen (ω k) : ℝ)) P_prob := by
      simp_rw [Q_proc_eq_prefix k0 k]
      refine integrable_mul_indep (k := k)
        (g := fun p : Finset.range k → EpNoise => 247 * eta k0 k * (10 + 2 * supNorm (Q_prefix k0 k p)))
        (h := fun ξ : EpNoise => (epLen ξ : ℝ))
        (measurable_const.mul (measurable_const.add
          (measurable_const.mul (measurable_supNorm.comp (measurable_Q_prefix k0 k)))))
        measurable_epLen_real ?_
        (by simpa only [pow_one] using integrable_epLen_pow 1)
      have hback : (fun ω : SampleSpace =>
          247 * eta k0 k * (10 + 2 * supNorm (Q_prefix k0 k ((Finset.range k).restrict ω)))) =
          fun ω => 247 * eta k0 k * (10 + 2 * supNorm (Q_proc k0 k ω)) := by
        ext ω; rw [Q_proc_eq_prefix]
      rw [hback]
      exact ((integrable_const (10 : ℝ)).add (ih.const_mul 2)).const_mul (247 * eta k0 k)
    exact (ih.add hprod_int).mono' hmeas_next.aestronglyMeasurable (Eventually.of_forall hbound)

lemma integrable_Delta_proc (k0 k : ℕ) (x : Fin 4) :
    Integrable (fun ω : SampleSpace => Delta_ep (Q_proc k0 k ω) (ω k) x) P_prob := by
  have hmeas : Measurable (fun ω : SampleSpace => Delta_ep (Q_proc k0 k ω) (ω k) x) := by
    have heq : (fun ω : SampleSpace => Delta_ep (Q_proc k0 k ω) (ω k) x) =
        (fun q : (Fin 4 → ℝ) × EpNoise => Delta_ep q.1 q.2 x) ∘
          (fun ω => (Q_prefix k0 k ((Finset.range k).restrict ω), ω k)) := by
      ext ω; simp only [Function.comp_apply, Q_proc_eq_prefix]
    rw [heq]
    exact (measurable_Delta_ep_uncurry x).comp
      (((measurable_Q_prefix k0 k).comp (Finset.measurable_restrict (Finset.range k))).prodMk (measurable_pi_apply k))
  have hdom : Integrable (fun ω : SampleSpace =>
      (19 * (10 + 2 * supNorm (Q_proc k0 k ω))) * (epLen (ω k) : ℝ)) P_prob := by
    simp_rw [Q_proc_eq_prefix k0 k]
    refine integrable_mul_indep (k := k)
      (g := fun p : Finset.range k → EpNoise => 19 * (10 + 2 * supNorm (Q_prefix k0 k p)))
      (h := fun ξ : EpNoise => (epLen ξ : ℝ))
      (measurable_const.mul (measurable_const.add
        (measurable_const.mul (measurable_supNorm.comp (measurable_Q_prefix k0 k)))))
      measurable_epLen_real ?_
      (by simpa only [pow_one] using integrable_epLen_pow 1)
    have hback : (fun ω : SampleSpace =>
        19 * (10 + 2 * supNorm (Q_prefix k0 k ((Finset.range k).restrict ω)))) =
        fun ω => 19 * (10 + 2 * supNorm (Q_proc k0 k ω)) := by
      ext ω; rw [Q_proc_eq_prefix]
    rw [hback]
    exact ((integrable_const (10 : ℝ)).add ((integrable_supNorm_Q_proc k0 k).const_mul 2)).const_mul 19
  exact hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact abs_Delta_ep_le (Q_proc k0 k ω) (ω k) x)

lemma integrable_Z_proc (k0 k : ℕ) (x : Fin 4) :
    Integrable (fun ω : SampleSpace => Z_ep (Q_proc k0 k ω) (ω k) x) P_prob := by
  have hmeas : Measurable (fun ω : SampleSpace => Z_ep (Q_proc k0 k ω) (ω k) x) := by
    have heq : (fun ω : SampleSpace => Z_ep (Q_proc k0 k ω) (ω k) x) =
        (fun q : (Fin 4 → ℝ) × EpNoise => Z_ep q.1 q.2 x) ∘
          (fun ω => (Q_prefix k0 k ((Finset.range k).restrict ω), ω k)) := by
      ext ω; simp only [Function.comp_apply, Q_proc_eq_prefix]
    rw [heq]
    exact (measurable_Z_ep_uncurry x).comp
      (((measurable_Q_prefix k0 k).comp (Finset.measurable_restrict _)).prodMk (measurable_pi_apply k))
  exact ((integrable_Delta_proc k0 k x).norm.const_mul 13).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      unfold Z_ep
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hw := W_vec_bounds (modeOf (Q_proc k0 k ω)) x
      rw [abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_right hw.2 (abs_nonneg _))

-- Conditional expectations: Lemma 2(2), Lemma 2(3), Lemma 3.

theorem condExp_visitCount (k0 k : ℕ) (x : Fin 4) :
    P_prob[fun ω : SampleSpace => visitCount (modeOf (Q_proc k0 k ω)) (ω k) x | epFiltration k] =ᵐ[P_prob]
      fun ω : SampleSpace => N_vec (modeOf (Q_proc k0 k ω)) x := by
  let F : (Finset.range k → EpNoise) → EpNoise → ℝ :=
    fun p ξ => visitCount (modeOf (Q_prefix k0 k p)) ξ x
  have hmode : Measurable (fun q : (Finset.range k → EpNoise) × EpNoise => modeOf (Q_prefix k0 k q.1)) :=
    Measurable.ite (measurableSet_le ((measurable_pi_apply 1).comp ((measurable_Q_prefix k0 k).comp measurable_fst))
      ((measurable_pi_apply 0).comp ((measurable_Q_prefix k0 k).comp measurable_fst)))
      measurable_const measurable_const
  have hFmeas : Measurable (Function.uncurry F) := by
    have heq : Function.uncurry F = fun q : (Finset.range k → EpNoise) × EpNoise =>
        if modeOf (Q_prefix k0 k q.1) = 0 then visitCount 0 q.2 x else visitCount 1 q.2 x := by
      ext q; simp only [Function.uncurry, F]
      rcases hm : modeOf (Q_prefix k0 k q.1) with ⟨v, hv⟩; interval_cases v <;> rfl
    rw [heq]
    exact Measurable.ite (hmode (measurableSet_singleton 0))
      ((measurable_visitCount 0 x).comp measurable_snd)
      ((measurable_visitCount 1 x).comp measurable_snd)
  have hFint : Integrable (fun ω : SampleSpace => F ((Finset.range k).restrict ω) (ω k)) P_prob := by
    have hdom : Integrable (fun ω : SampleSpace => (1 : ℝ) * (epLen (ω k) : ℝ)) P_prob :=
      integrable_mul_indep (k := k) (g := fun _ => (1 : ℝ)) (h := fun ξ => (epLen ξ : ℝ))
        measurable_const measurable_epLen_real
        (integrable_const 1) (by simpa only [pow_one] using integrable_epLen_pow 1)
    have hFm_comp : Measurable (fun ω : SampleSpace => F ((Finset.range k).restrict ω) (ω k)) := by
      have heq : (fun ω : SampleSpace => F ((Finset.range k).restrict ω) (ω k)) =
          Function.uncurry F ∘ fun ω => ((Finset.range k).restrict ω, ω k) := rfl
      rw [heq]
      exact hFmeas.comp ((Finset.measurable_restrict (Finset.range k)).prodMk (measurable_pi_apply k))
    refine hdom.mono' hFm_comp.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    simp only [F, one_mul, Real.norm_eq_abs]
    set m := modeOf (Q_prefix k0 k ((Finset.range k).restrict ω))
    have hnn : 0 ≤ visitCount m (ω k) x :=
      Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num
    rw [abs_of_nonneg hnn]
    calc visitCount m (ω k) x ≤ ∑ _t ∈ Finset.range (epLen (ω k)), (1 : ℝ) :=
          Finset.sum_le_sum fun t _ => by split_ifs <;> norm_num
      _ = (epLen (ω k) : ℝ) := by simp
  have hce := condExp_freezing hFmeas hFint
  have hcongr : (fun ω : SampleSpace => visitCount (modeOf (Q_proc k0 k ω)) (ω k) x) =
      fun ω => F ((Finset.range k).restrict ω) (ω k) := by
    ext ω; simp only [F, Q_proc_eq_prefix]
  rw [hcongr]
  filter_upwards [hce] with ω hω
  rw [hω]
  simp only [F, ← Q_proc_eq_prefix, integral_visitCount]

theorem condExp_visitCount_ge (k0 k : ℕ) (x : Fin 4) :
    ∀ᵐ ω ∂P_prob, (1880 / 1791 : ℝ) ≤
      P_prob[fun ω : SampleSpace => visitCount (modeOf (Q_proc k0 k ω)) (ω k) x | epFiltration k] ω := by
  filter_upwards [condExp_visitCount k0 k x] with ω hω
  rw [hω]
  exact N_vec_ge (modeOf (Q_proc k0 k ω)) x

theorem condExp_epLen_pow (k j : ℕ) :
    P_prob[fun ω : SampleSpace => (epLen (ω k) : ℝ) ^ j | epFiltration k] =ᵐ[P_prob]
      fun _ => ∑' n : ℕ, geomWeight n * ((n + 1 : ℕ) : ℝ) ^ j := by
  let F : (Finset.range k → EpNoise) → EpNoise → ℝ := fun _ ξ => (epLen ξ : ℝ) ^ j
  have hmeas_pow : Measurable (fun ξ : EpNoise => (epLen ξ : ℝ) ^ j) :=
    measurable_epLen_real.pow_const j
  have hFmeas : Measurable (Function.uncurry F) := hmeas_pow.comp measurable_snd
  have hFint : Integrable (fun ω : SampleSpace => F ((Finset.range k).restrict ω) (ω k)) P_prob := by
    simpa only [F, one_mul] using
      integrable_mul_indep (k := k) (g := fun _ => (1 : ℝ)) (h := fun ξ => (epLen ξ : ℝ) ^ j)
        measurable_const hmeas_pow (integrable_const 1) (integrable_epLen_pow j)
  have hce := condExp_freezing hFmeas hFint
  filter_upwards [hce] with ω hω
  rw [hω]
  exact integral_epLen_pow j

theorem condExp_epLen_sq (k : ℕ) :
    P_prob[fun ω : SampleSpace => (epLen (ω k) : ℝ) ^ 2 | epFiltration k] =ᵐ[P_prob] fun _ => (780 : ℝ) := by
  filter_upwards [condExp_epLen_pow k 2] with ω hω
  rw [hω, geom_tsum_2]

theorem condExp_Z_proc (k0 k : ℕ) (x : Fin 4) :
    P_prob[fun ω : SampleSpace => Z_ep (Q_proc k0 k ω) (ω k) x | epFiltration k] =ᵐ[P_prob]
      fun ω : SampleSpace => ∫ ξ, Z_ep (Q_proc k0 k ω) ξ x ∂epMeasure := by
  let F : (Finset.range k → EpNoise) → EpNoise → ℝ :=
    fun p ξ => Z_ep (Q_prefix k0 k p) ξ x
  have hFmeas : Measurable (Function.uncurry F) :=
    (measurable_Z_ep_uncurry x).comp (((measurable_Q_prefix k0 k).comp measurable_fst).prodMk measurable_snd)
  have hcongr : (fun ω : SampleSpace => Z_ep (Q_proc k0 k ω) (ω k) x) =
      fun ω => F ((Finset.range k).restrict ω) (ω k) := by
    ext ω; simp only [F, Q_proc_eq_prefix]
  have hFint : Integrable (fun ω : SampleSpace => F ((Finset.range k).restrict ω) (ω k)) P_prob := by
    rw [← hcongr]; exact integrable_Z_proc k0 k x
  rw [hcongr]
  filter_upwards [condExp_freezing hFmeas hFint] with ω hω
  rw [hω]
  simp only [F, ← Q_proc_eq_prefix]

-- Section 17: Telescoping Eta Bounds and Robbins-Monro Gains (Lemma 2(4))

lemma eta_sq_telescope_step {k0 : ℕ} (hk0 : 2 ≤ k0) (k : ℕ) :
    (eta k0 k) ^ 2 ≤ 1 / ((k + k0 - 1 : ℕ) : ℝ) - 1 / ((k + k0 : ℕ) : ℝ) := by
  unfold eta
  have h1 : (0 : ℝ) < ((k + k0 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + k0 - 1)
  have h2 : (0 : ℝ) < ((k + k0 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + k0)
  have hcast : ((k + k0 : ℕ) : ℝ) = ((k + k0 - 1 : ℕ) : ℝ) + 1 := by
    have : k + k0 = (k + k0 - 1) + 1 := by omega
    exact_mod_cast this
  rw [div_sub_div _ _ (ne_of_gt h1) (ne_of_gt h2), one_div_pow,
    div_le_div_iff₀ (pow_pos h2 2) (mul_pos h1 h2)]
  nlinarith

lemma sum_range_eta_sq_le {k0 : ℕ} (hk0 : 2 ≤ k0) (n : ℕ) :
    (∑ k ∈ Finset.range n, (eta k0 k) ^ 2) ≤ 1 / ((k0 - 1 : ℕ) : ℝ) := by
  have htele :
      (∑ k ∈ Finset.range n, (1 / ((k + k0 - 1 : ℕ) : ℝ) - 1 / ((k + k0 : ℕ) : ℝ))) =
        1 / ((k0 - 1 : ℕ) : ℝ) - 1 / ((n + k0 - 1 : ℕ) : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have heq : (n + k0 : ℕ) = (n + 1 + k0 - 1 : ℕ) := by omega
      rw [heq]
      ring
  calc
    ∑ k ∈ Finset.range n, (eta k0 k) ^ 2
        ≤ ∑ k ∈ Finset.range n, (1 / ((k + k0 - 1 : ℕ) : ℝ) - 1 / ((k + k0 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k _ => eta_sq_telescope_step hk0 k
    _ = 1 / ((k0 - 1 : ℕ) : ℝ) - 1 / ((n + k0 - 1 : ℕ) : ℝ) := htele
    _ ≤ 1 / ((k0 - 1 : ℕ) : ℝ) := by
          have : (0 : ℝ) ≤ 1 / ((n + k0 - 1 : ℕ) : ℝ) := by positivity
          linarith

lemma summable_eta_sq {k0 : ℕ} (hk0 : 2 ≤ k0) : Summable (fun k : ℕ => (eta k0 k) ^ 2) :=
  summable_of_sum_range_le (fun _ => sq_nonneg _) (sum_range_eta_sq_le hk0)

lemma tsum_eta_sq_le {k0 : ℕ} (hk0 : 2 ≤ k0) :
    (∑' k : ℕ, (eta k0 k) ^ 2) ≤ 1 / ((k0 - 1 : ℕ) : ℝ) :=
  (summable_eta_sq hk0).tsum_le_of_sum_range_le (sum_range_eta_sq_le hk0)

lemma eta_le_inv_k0_sub_one {k0 : ℕ} (hk0 : 2 ≤ k0) (k : ℕ) :
    eta k0 k ≤ 1 / ((k0 - 1 : ℕ) : ℝ) := by
  unfold eta
  have h1 : (0 : ℝ) < ((k0 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k0 - 1)
  have hle : ((k0 - 1 : ℕ) : ℝ) ≤ ((k + k0 : ℕ) : ℝ) := by exact_mod_cast (by omega : k0 - 1 ≤ k + k0)
  exact one_div_le_one_div_of_le h1 hle

lemma summable_eta_cube {k0 : ℕ} (hk0 : 2 ≤ k0) : Summable (fun k : ℕ => (eta k0 k) ^ 3) := by
  refine Summable.of_nonneg_of_le (fun k => pow_nonneg (eta_nonneg k0 k) 3) (fun k => ?_)
    ((summable_eta_sq hk0).mul_left (1 / ((k0 - 1 : ℕ) : ℝ)))
  have : (eta k0 k) ^ 3 = eta k0 k * (eta k0 k) ^ 2 := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (eta_le_inv_k0_sub_one hk0 k) (sq_nonneg _)

lemma tsum_eta_cube_le {k0 : ℕ} (hk0 : 2 ≤ k0) :
    (∑' k : ℕ, (eta k0 k) ^ 3) ≤ 1 / ((k0 - 1 : ℕ) : ℝ) ^ 2 := by
  calc
    ∑' k : ℕ, (eta k0 k) ^ 3
        ≤ ∑' k : ℕ, (1 / ((k0 - 1 : ℕ) : ℝ)) * (eta k0 k) ^ 2 :=
          (summable_eta_cube hk0).tsum_le_tsum (fun k => by
            have : (eta k0 k) ^ 3 = eta k0 k * (eta k0 k) ^ 2 := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (eta_le_inv_k0_sub_one hk0 k) (sq_nonneg _))
            ((summable_eta_sq hk0).mul_left _)
    _ = (1 / ((k0 - 1 : ℕ) : ℝ)) * ∑' k : ℕ, (eta k0 k) ^ 2 := tsum_mul_left
    _ ≤ (1 / ((k0 - 1 : ℕ) : ℝ)) * (1 / ((k0 - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_eta_sq_le hk0) (by positivity)
    _ = 1 / ((k0 - 1 : ℕ) : ℝ) ^ 2 := by ring

lemma summable_eta_fourth {k0 : ℕ} (hk0 : 2 ≤ k0) : Summable (fun k : ℕ => (eta k0 k) ^ 4) := by
  refine Summable.of_nonneg_of_le (fun k => pow_nonneg (eta_nonneg k0 k) 4) (fun k => ?_)
    ((summable_eta_cube hk0).mul_left (1 / ((k0 - 1 : ℕ) : ℝ)))
  have : (eta k0 k) ^ 4 = eta k0 k * (eta k0 k) ^ 3 := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (eta_le_inv_k0_sub_one hk0 k) (pow_nonneg (eta_nonneg k0 k) 3)

lemma tsum_eta_fourth_le {k0 : ℕ} (hk0 : 2 ≤ k0) :
    (∑' k : ℕ, (eta k0 k) ^ 4) ≤ 1 / ((k0 - 1 : ℕ) : ℝ) ^ 3 := by
  calc
    ∑' k : ℕ, (eta k0 k) ^ 4
        ≤ ∑' k : ℕ, (1 / ((k0 - 1 : ℕ) : ℝ)) * (eta k0 k) ^ 3 :=
          (summable_eta_fourth hk0).tsum_le_tsum (fun k => by
            have : (eta k0 k) ^ 4 = eta k0 k * (eta k0 k) ^ 3 := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (eta_le_inv_k0_sub_one hk0 k) (pow_nonneg (eta_nonneg k0 k) 3))
            ((summable_eta_cube hk0).mul_left _)
    _ = (1 / ((k0 - 1 : ℕ) : ℝ)) * ∑' k : ℕ, (eta k0 k) ^ 3 := tsum_mul_left
    _ ≤ (1 / ((k0 - 1 : ℕ) : ℝ)) * (1 / ((k0 - 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (tsum_eta_cube_le hk0) (by positivity)
    _ = 1 / ((k0 - 1 : ℕ) : ℝ) ^ 3 := by ring

lemma tendsto_sum_eta_atTop (k0 : ℕ) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, eta k0 k) atTop atTop := by
  have hnot : ¬ Summable (fun k : ℕ => eta k0 k) := by
    intro hs
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
      refine (summable_nat_add_iff k0).1 ?_
      exact hs.congr fun k => by unfold eta; push_cast; ring
    exact Real.not_summable_one_div_natCast h1
  exact not_summable_iff_tendsto_nat_atTop_of_nonneg (eta_nonneg k0) |>.1 hnot

lemma alpha_proc_bounds (k0 k : ℕ) (ω : SampleSpace) (x : Fin 4) :
    (1 / 10 : ℝ) * eta k0 k ≤ alpha_proc k0 k ω x ∧ alpha_proc k0 k ω x ≤ 13 * eta k0 k := by
  unfold alpha_proc
  have hw := W_vec_bounds (modeOf (Q_proc k0 k ω)) x
  have hη := eta_nonneg k0 k
  exact ⟨by nlinarith, by nlinarith⟩

theorem robbins_monro_sq_summable {k0 : ℕ} (hk0 : 2 ≤ k0) (x : Fin 4) (ω : SampleSpace) :
    Summable fun k : ℕ =>
      (alpha_proc k0 k ω x) ^ 2 * visitInd (modeOf (Q_proc k0 k ω)) (ω k) x := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (by unfold visitInd; split_ifs <;> norm_num))
    (fun k => ?_) ((summable_eta_sq hk0).mul_left 169)
  have hα := alpha_proc_bounds k0 k ω x
  have hI : visitInd (modeOf (Q_proc k0 k ω)) (ω k) x ≤ 1 := by
    unfold visitInd; split_ifs <;> norm_num
  have hα2 : (alpha_proc k0 k ω x) ^ 2 ≤ 169 * (eta k0 k) ^ 2 := by
    have hnn : 0 ≤ alpha_proc k0 k ω x := le_trans (mul_nonneg (by norm_num) (eta_nonneg k0 k)) hα.1
    nlinarith
  nlinarith [sq_nonneg (alpha_proc k0 k ω x)]

theorem robbins_monro_diverges {k0 : ℕ} (hk0 : 2 ≤ k0) (x : Fin 4) :
    ∀ᵐ ω ∂P_prob,
      Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
        alpha_proc k0 k ω x * visitInd (modeOf (Q_proc k0 k ω)) (ω k) x) atTop atTop := by
  let p_visit : Fin 2 → ℝ := fun m => ∫ ξ, visitInd m ξ x ∂epMeasure
  let inc : ℕ → SampleSpace → ℝ := fun k ω =>
    alpha_proc k0 k ω x * (visitInd (modeOf (Q_proc k0 k ω)) (ω k) x - p_visit (modeOf (Q_proc k0 k ω)))
  let M : ℕ → SampleSpace → ℝ := fun n ω => ∑ k ∈ Finset.range n, inc k ω
  have hp_ge : ∀ m : Fin 2, (1 / 18 : ℝ) ≤ p_visit m := fun m => integral_visitInd_ge m x
  have hp_le : ∀ m : Fin 2, p_visit m ≤ 1 := fun m => by
    calc p_visit m ≤ ∫ _ξ : EpNoise, (1 : ℝ) ∂epMeasure :=
          integral_mono (integrable_visitInd m x) (integrable_const 1)
            (fun ξ => by unfold visitInd; split_ifs <;> norm_num)
      _ = 1 := by simp [measureReal_univ_eq_one]
  have hp_nn : ∀ m : Fin 2, 0 ≤ p_visit m := fun m => le_trans (by norm_num) (hp_ge m)
  have hinc_bound : ∀ k ω, |inc k ω| ≤ 13 * eta k0 k := fun k ω => by
    simp only [inc, abs_mul]
    have hα := alpha_proc_bounds k0 k ω x
    have hα_nn : 0 ≤ alpha_proc k0 k ω x := le_trans (mul_nonneg (by norm_num) (eta_nonneg k0 k)) hα.1
    have hdiff : |visitInd (modeOf (Q_proc k0 k ω)) (ω k) x - p_visit (modeOf (Q_proc k0 k ω))| ≤ 1 := by
      have hI0 : 0 ≤ visitInd (modeOf (Q_proc k0 k ω)) (ω k) x := by unfold visitInd; split_ifs <;> norm_num
      have hI1 : visitInd (modeOf (Q_proc k0 k ω)) (ω k) x ≤ 1 := by unfold visitInd; split_ifs <;> norm_num
      have hp0 := hp_nn (modeOf (Q_proc k0 k ω))
      have hp1 := hp_le (modeOf (Q_proc k0 k ω))
      rw [abs_le]; constructor <;> linarith
    rw [abs_of_nonneg hα_nn]
    calc alpha_proc k0 k ω x * |visitInd _ (ω k) x - p_visit _|
        ≤ alpha_proc k0 k ω x * 1 := mul_le_mul_of_nonneg_left hdiff hα_nn
      _ ≤ 13 * eta k0 k := by linarith
  have hinc_meas_prefix : ∀ k, ∃ F : (Finset.range k → EpNoise) → EpNoise → ℝ,
      Measurable (Function.uncurry F) ∧
      (∀ ω, inc k ω = F ((Finset.range k).restrict ω) (ω k)) ∧
      (∀ p, ∫ ξ, F p ξ ∂epMeasure = 0) := by
    intro k
    let F : (Finset.range k → EpNoise) → EpNoise → ℝ := fun p ξ =>
      eta k0 k * W_vec (modeOf (Q_prefix k0 k p)) x *
        (visitInd (modeOf (Q_prefix k0 k p)) ξ x - p_visit (modeOf (Q_prefix k0 k p)))
    refine ⟨F, ?_, fun ω => by simp only [F, inc, alpha_proc, Q_proc_eq_prefix], fun p => ?_⟩
    · have hmode : Measurable (fun q : (Finset.range k → EpNoise) × EpNoise => modeOf (Q_prefix k0 k q.1)) :=
        Measurable.ite (measurableSet_le ((measurable_pi_apply 1).comp ((measurable_Q_prefix k0 k).comp measurable_fst))
          ((measurable_pi_apply 0).comp ((measurable_Q_prefix k0 k).comp measurable_fst)))
          measurable_const measurable_const
      have hvi : Measurable (fun q : (Finset.range k → EpNoise) × EpNoise =>
          visitInd (modeOf (Q_prefix k0 k q.1)) q.2 x) := by
        have heq : (fun q : (Finset.range k → EpNoise) × EpNoise =>
            visitInd (modeOf (Q_prefix k0 k q.1)) q.2 x) =
            fun q => if modeOf (Q_prefix k0 k q.1) = 0 then visitInd 0 q.2 x else visitInd 1 q.2 x := by
          ext q; rcases hm : modeOf (Q_prefix k0 k q.1) with ⟨v, hv⟩; interval_cases v <;> rfl
        rw [heq]
        exact Measurable.ite (hmode (measurableSet_singleton 0))
          ((measurable_visitInd 0 x).comp measurable_snd)
          ((measurable_visitInd 1 x).comp measurable_snd)
      exact (measurable_const.mul ((measurable_of_finite (fun m : Fin 2 => W_vec m x)).comp hmode)).mul
        (hvi.sub ((measurable_of_finite p_visit).comp hmode))
    · simp only [F, integral_const_mul]
      rw [integral_sub (integrable_visitInd _ x) (integrable_const _), integral_const,
        measureReal_univ_eq_one, one_smul]
      simp [p_visit]
  have hinc_sm : ∀ k, StronglyMeasurable[epFiltration (k + 1)] (inc k) := fun k => by
    obtain ⟨F, hFm, hFeq, _⟩ := hinc_meas_prefix k
    have heq : inc k = (Function.uncurry F ∘ rangeSuccMeasurableEquiv k) ∘
        ((Finset.range (k + 1)).restrict (π := fun _ : ℕ => EpNoise)) := by
      ext ω; exact hFeq ω
    rw [heq]
    exact ((hFm.comp (rangeSuccMeasurableEquiv k).measurable).stronglyMeasurable).comp_measurable
      (comap_measurable ((Finset.range (k + 1)).restrict (π := fun _ : ℕ => EpNoise)))
  have hinc_int : ∀ k, Integrable (inc k) P_prob := fun k =>
    Integrable.of_bound ((hinc_sm k).mono (epFiltration.le (k + 1))).aestronglyMeasurable
      (13 * eta k0 k) (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hinc_bound k ω)
  have hinc_ce : ∀ k, P_prob[inc k | epFiltration k] =ᵐ[P_prob] 0 := fun k => by
    obtain ⟨F, hFm, hFeq, hFzero⟩ := hinc_meas_prefix k
    have heq : inc k = fun ω => F ((Finset.range k).restrict ω) (ω k) := funext hFeq
    rw [heq]
    filter_upwards [condExp_freezing hFm (heq ▸ hinc_int k)] with ω hω
    rw [hω, hFzero]
    rfl
  have hM_adp : Adapted epFiltration M := fun n => by
    have hsm : StronglyMeasurable[epFiltration n] (∑ k ∈ Finset.range n, inc k) :=
      Finset.stronglyMeasurable_sum (Finset.range n) fun k hk =>
        (hinc_sm k).mono (epFiltration.mono (Nat.succ_le_of_lt (Finset.mem_range.1 hk)))
    have hMeq : M n = ∑ k ∈ Finset.range n, inc k := by
      ext ω; simp [M]
    rw [hMeq]
    exact hsm
  have hM_int : ∀ n, Integrable (M n) P_prob := fun n =>
    integrable_finset_sum _ fun k _ => hinc_int k
  have hM_mart : Martingale M epFiltration P_prob := by
    refine martingale_of_condExp_sub_eq_zero_nat hM_adp hM_int fun k => ?_
    have hsub : M (k + 1) - M k = inc k := by
      ext ω; simp [M, Finset.sum_range_succ]
    rw [hsub]
    exact hinc_ce k
  -- L^2 orthogonality bound: E[(M n)^2] <= 169 / (k0 - 1).
  have hM_sq_int : ∀ n, Integrable (fun ω => (M n ω) ^ 2) P_prob := fun n => by
    have hbdd : ∀ ω, |(M n ω) ^ 2| ≤ (∑ k ∈ Finset.range n, 13 * eta k0 k) ^ 2 := fun ω => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have habs : |M n ω| ≤ ∑ k ∈ Finset.range n, 13 * eta k0 k :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hinc_bound k ω)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact Integrable.of_bound
      (((hM_adp n).mono (epFiltration.le n)).pow 2).aestronglyMeasurable _
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hbdd ω)
  have hM_sq_le : ∀ n, ∫ ω, (M n ω) ^ 2 ∂P_prob ≤ 169 * ∑ k ∈ Finset.range n, (eta k0 k) ^ 2 := by
    intro n
    induction n with
    | zero => simp [M]
    | succ n ih =>
      have hstep : ∀ ω, (M (n + 1) ω) ^ 2 = (M n ω) ^ 2 + 2 * (M n ω * inc n ω) + (inc n ω) ^ 2 := by
        intro ω; simp only [M, Finset.sum_range_succ]; ring
      simp_rw [hstep]
      have hcross_int : Integrable (fun ω => M n ω * inc n ω) P_prob := by
        have hMn_bdd : ∀ ω, |M n ω| ≤ ∑ k ∈ Finset.range n, 13 * eta k0 k := fun ω =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hinc_bound k ω)
        refine Integrable.of_bound
          ((((hM_adp n).mono (epFiltration.le n)).mul ((hinc_sm n).mono (epFiltration.le (n + 1)))).aestronglyMeasurable)
          ((∑ k ∈ Finset.range n, 13 * eta k0 k) * (13 * eta k0 n))
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hMn_bdd ω) (hinc_bound n ω) (abs_nonneg _)
              (Finset.sum_nonneg fun k _ => by linarith [eta_nonneg k0 k]))
      have hinc_sq_int : Integrable (fun ω => (inc n ω) ^ 2) P_prob :=
        Integrable.of_bound (((hinc_sm n).mono (epFiltration.le (n + 1))).pow 2).aestronglyMeasurable
          ((13 * eta k0 n) ^ 2) (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hinc_bound n ω) 2)
      have hcross_zero : ∫ ω, M n ω * inc n ω ∂P_prob = 0 := by
        rw [← integral_condExp (epFiltration.le n)]
        have hce_mul : P_prob[fun ω => M n ω * inc n ω | epFiltration n] =ᵐ[P_prob]
            fun ω => M n ω * P_prob[inc n | epFiltration n] ω :=
          condExp_mul_of_stronglyMeasurable_left (hM_adp n) hcross_int (hinc_int n)
        have hzero : P_prob[fun ω => M n ω * inc n ω | epFiltration n] =ᵐ[P_prob] fun _ => (0 : ℝ) := by
          filter_upwards [hce_mul, hinc_ce n] with ω h1 h2
          simp [h1, h2]
        rw [integral_congr_ae hzero, integral_zero]
      have hinc_sq_le : ∫ ω, (inc n ω) ^ 2 ∂P_prob ≤ 169 * (eta k0 n) ^ 2 := by
        calc ∫ ω, (inc n ω) ^ 2 ∂P_prob
            ≤ ∫ _ω : SampleSpace, (169 * (eta k0 n) ^ 2) ∂P_prob :=
              integral_mono hinc_sq_int (integrable_const _) fun ω => by
                have h := pow_le_pow_left₀ (abs_nonneg _) (hinc_bound n ω) 2
                rw [sq_abs] at h; nlinarith
          _ = 169 * (eta k0 n) ^ 2 := by simp [measureReal_univ_eq_one]
      have hadd1 : ∫ ω, ((M n ω) ^ 2 + 2 * (M n ω * inc n ω) + (inc n ω) ^ 2) ∂P_prob =
          (∫ ω, ((M n ω) ^ 2 + 2 * (M n ω * inc n ω)) ∂P_prob) + ∫ ω, (inc n ω) ^ 2 ∂P_prob :=
        integral_add ((hM_sq_int n).add (hcross_int.const_mul 2)) hinc_sq_int
      have hadd2 : ∫ ω, ((M n ω) ^ 2 + 2 * (M n ω * inc n ω)) ∂P_prob =
          (∫ ω, (M n ω) ^ 2 ∂P_prob) + ∫ ω, 2 * (M n ω * inc n ω) ∂P_prob :=
        integral_add (hM_sq_int n) (hcross_int.const_mul 2)
      rw [hadd1, hadd2, integral_const_mul, hcross_zero, mul_zero, add_zero, Finset.sum_range_succ, mul_add]
      linarith
  -- Bound eLpNorm (M n) 1 P_prob <= ENNReal.ofReal (1 + 169 / (k0 - 1)) via |x| <= 1 + x^2.
  set R : ℝ≥0 := Real.toNNReal (1 + 169 * (1 / ((k0 - 1 : ℕ) : ℝ)))
  have hbdd : ∀ n, eLpNorm (M n) 1 P_prob ≤ R := by
    intro n
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hM_int n)]
    have hle_real : ∫ ω, ‖M n ω‖ ∂P_prob ≤ 1 + 169 * (1 / ((k0 - 1 : ℕ) : ℝ)) := by
      have hpt : ∀ ω, ‖M n ω‖ ≤ 1 + (M n ω) ^ 2 := fun ω => by
        rw [Real.norm_eq_abs]
        nlinarith [sq_nonneg (|M n ω| - 1), sq_abs (M n ω)]
      calc ∫ ω, ‖M n ω‖ ∂P_prob
          ≤ ∫ ω, (1 + (M n ω) ^ 2) ∂P_prob :=
            integral_mono (hM_int n).norm ((integrable_const 1).add (hM_sq_int n)) hpt
        _ = 1 + ∫ ω, (M n ω) ^ 2 ∂P_prob := by
            rw [integral_add (integrable_const 1) (hM_sq_int n), integral_const,
              measureReal_univ_eq_one, one_smul]
        _ ≤ 1 + 169 * ∑ k ∈ Finset.range n, (eta k0 k) ^ 2 := by linarith [hM_sq_le n]
        _ ≤ 1 + 169 * (1 / ((k0 - 1 : ℕ) : ℝ)) := by
            linarith [sum_range_eta_sq_le hk0 n]
    calc ENNReal.ofReal (∫ ω, ‖M n ω‖ ∂P_prob)
        ≤ ENNReal.ofReal (1 + 169 * (1 / ((k0 - 1 : ℕ) : ℝ))) := ENNReal.ofReal_le_ofReal hle_real
      _ = (R : ℝ≥0∞) := by simp [R, ENNReal.ofReal]
  have hconv := hM_mart.submartingale.ae_tendsto_limitProcess hbdd
  filter_upwards [hconv] with ω hω
  have hdiv : Tendsto (fun n : ℕ => (1 / 180 : ℝ) * ∑ k ∈ Finset.range n, eta k0 k) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 180) (tendsto_sum_eta_atTop k0)
  have hsum_tend : Tendsto (fun n : ℕ => M n ω + (1 / 180 : ℝ) * ∑ k ∈ Finset.range n, eta k0 k) atTop atTop :=
    Filter.Tendsto.add_atTop hω hdiv
  refine Filter.tendsto_atTop_mono (fun n => ?_) hsum_tend
  have hdecomp :
      (∑ k ∈ Finset.range n, alpha_proc k0 k ω x * visitInd (modeOf (Q_proc k0 k ω)) (ω k) x) =
        M n ω + ∑ k ∈ Finset.range n, alpha_proc k0 k ω x * p_visit (modeOf (Q_proc k0 k ω)) := by
    simp only [M, inc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hdecomp, Finset.mul_sum]
  refine add_le_add_left (Finset.sum_le_sum fun k _ => ?_) (M n ω)
  have hα := (alpha_proc_bounds k0 k ω x).1
  have hp := hp_ge (modeOf (Q_proc k0 k ω))
  have hη := eta_nonneg k0 k
  nlinarith

-- Section 18: Stopped Process y_{n ∧ T} and Noise Constants

lemma measurable_L_lyap : Measurable L_lyap := by
  have hm : ∀ i : Fin 4, Measurable (fun y : Fin 4 → ℝ => y i) := fun i => measurable_pi_apply i
  have ht : Measurable tCoord := by
    have heq : tCoord = fun y : Fin 4 → ℝ => -(6 / 61 : ℝ) * (y 0 - y 1) := funext tCoord_eq
    rw [heq]
    exact measurable_const.mul ((hm 0).sub (hm 1))
  have hh : ∀ r : Fin 3, Measurable (fun y : Fin 4 → ℝ => hCoord y r) := fun r => by
    simp only [hCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    exact (((measurable_const.mul (hm 0)).add (measurable_const.mul (hm 1))).add
      (measurable_const.mul (hm 2))).add (measurable_const.mul (hm 3))
  have hDAh : ∀ r : Fin 3, Measurable (fun y : Fin 4 → ℝ => Delta_A.mulVec (hCoord y) r) := fun r => by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact ((measurable_const.mul (hh 0)).add (measurable_const.mul (hh 1))).add
      (measurable_const.mul (hh 2))
  have hPhi : ∀ r : Fin 3, Measurable (fun y : Fin 4 → ℝ => Phi y r) := fun r => by
    simp only [Phi, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact (hh r).sub (ht.mul (hDAh r))
  show Measurable fun y : Fin 4 → ℝ => sqNorm3 (Phi y) + M_lyap * (tCoord y) ^ 2
  simp only [sqNorm3, dot3]
  exact ((((hPhi 0).mul (hPhi 0)).add ((hPhi 1).mul (hPhi 1))).add ((hPhi 2).mul (hPhi 2))).add
    (measurable_const.mul (ht.pow_const 2))

def y_stopped (k0 : ℕ) : ℕ → SampleSpace → (Fin 4 → ℝ)
  | 0, _ => 0
  | n + 1, ω =>
      if L_lyap (y_stopped k0 n ω) < r0 then y_proc k0 (n + 1) ω else y_stopped k0 n ω

def y_stopped_prefix (k0 : ℕ) : (n : ℕ) → (Finset.range n → EpNoise) → (Fin 4 → ℝ)
  | 0, _ => 0
  | n + 1, p =>
      let prev := y_stopped_prefix k0 n
        (fun i => p ⟨i.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 i.2))⟩)
      if L_lyap prev < r0 then Q_prefix k0 (n + 1) p - Q_bar else prev

lemma y_stopped_eq_prefix (k0 : ℕ) : ∀ (n : ℕ) (ω : SampleSpace),
    y_stopped k0 n ω = y_stopped_prefix k0 n ((Finset.range n).restrict ω)
  | 0, _ => rfl
  | n + 1, ω => by
    simp only [y_stopped, y_stopped_prefix]
    rw [y_stopped_eq_prefix k0 n ω]
    have hq : y_proc k0 (n + 1) ω = Q_prefix k0 (n + 1) ((Finset.range (n + 1)).restrict ω) - Q_bar := by
      simp only [y_proc, Q_proc_eq_prefix]
    rw [hq]
    rfl

lemma measurable_y_stopped_prefix (k0 : ℕ) : ∀ n : ℕ, Measurable (y_stopped_prefix k0 n)
  | 0 => measurable_const
  | n + 1 => by
    have hprev : Measurable (fun p : Finset.range (n + 1) → EpNoise =>
        y_stopped_prefix k0 n
          (fun i => p ⟨i.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 i.2))⟩)) :=
      (measurable_y_stopped_prefix k0 n).comp (measurable_pi_lambda _ fun i => measurable_pi_apply _)
    have hlt : MeasurableSet {p : Finset.range (n + 1) → EpNoise |
        L_lyap (y_stopped_prefix k0 n
          (fun i => p ⟨i.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 i.2))⟩)) < r0} :=
      measurableSet_lt (measurable_L_lyap.comp hprev) measurable_const
    have hnext : Measurable (fun p : Finset.range (n + 1) → EpNoise => Q_prefix k0 (n + 1) p - Q_bar) :=
      (measurable_Q_prefix k0 (n + 1)).sub measurable_const
    exact Measurable.ite hlt hnext hprev

lemma stronglyMeasurable_L_lyap_stopped (k0 n : ℕ) :
    StronglyMeasurable[epFiltration n] (fun ω : SampleSpace => L_lyap (y_stopped k0 n ω)) := by
  have heq : (fun ω : SampleSpace => L_lyap (y_stopped k0 n ω)) =
      (fun p : Finset.range n → EpNoise => L_lyap (y_stopped_prefix k0 n p)) ∘
        ((Finset.range n).restrict (π := fun _ : ℕ => EpNoise)) := by
    ext ω; simp only [Function.comp_apply, y_stopped_eq_prefix]
  rw [heq]
  exact ((measurable_L_lyap.comp (measurable_y_stopped_prefix k0 n)).stronglyMeasurable).comp_measurable
    (comap_measurable ((Finset.range n).restrict (π := fun _ : ℕ => EpNoise)))

lemma y_stopped_lt_imp (k0 : ℕ) : ∀ (n : ℕ) (ω : SampleSpace),
    L_lyap (y_stopped k0 n ω) < r0 →
      y_stopped k0 n ω = y_proc k0 n ω ∧ ∀ j ≤ n, L_lyap (y_proc k0 j ω) < r0
  | 0, ω, _ => by
    have hy0 : y_proc k0 0 ω = 0 := by simp [y_proc, Q_proc]
    refine ⟨hy0.symm, fun j hj => ?_⟩
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    rw [hy0, L_lyap_zero]
    unfold r0; norm_num
  | n + 1, ω, hlt => by
    by_cases hprev : L_lyap (y_stopped k0 n ω) < r0
    · have hy_next : y_stopped k0 (n + 1) ω = y_proc k0 (n + 1) ω := if_pos hprev
      have ih := y_stopped_lt_imp k0 n ω hprev
      refine ⟨hy_next, fun j hj => ?_⟩
      rcases Nat.of_le_succ hj with hle | rfl
      · exact ih.2 j hle
      · rw [← hy_next]; exact hlt
    · have hy_next : y_stopped k0 (n + 1) ω = y_stopped k0 n ω := if_neg hprev
      rw [hy_next] at hlt
      exact absurd hlt hprev

lemma y_stopped_lt_iff (k0 n : ℕ) (ω : SampleSpace) :
    L_lyap (y_stopped k0 n ω) < r0 ↔ ∀ j ≤ n, L_lyap (y_proc k0 j ω) < r0 := by
  constructor
  · exact fun h => (y_stopped_lt_imp k0 n ω h).2
  · intro hall
    induction n with
    | zero =>
      simp only [y_stopped, L_lyap_zero, r0]; norm_num
    | succ n ih =>
      have hprev : L_lyap (y_stopped k0 n ω) < r0 := ih fun j hj => hall j (Nat.le_succ_of_le hj)
      rw [y_stopped, if_pos hprev]
      exact hall (n + 1) le_rfl

lemma y_stopped_eq_of_ge (k0 : ℕ) {n m : ℕ} (hnm : n ≤ m) (ω : SampleSpace)
    (hge : r0 ≤ L_lyap (y_stopped k0 n ω)) :
    y_stopped k0 m ω = y_stopped k0 n ω := by
  induction hnm with
  | refl => rfl
  | @step k hnk ih =>
    rw [y_stopped, ih, if_neg (not_lt.2 hge)]

lemma y_stopped_prefix_eq_of_lt (k0 n : ℕ) (p : Finset.range n → EpNoise)
    (hlt : L_lyap (y_stopped_prefix k0 n p) < r0) :
    y_stopped_prefix k0 n p = Q_prefix k0 n p - Q_bar := by
  let ω : SampleSpace := fun j =>
    if h : j < n then p ⟨j, Finset.mem_range.2 h⟩ else (0, 0, fun _ => 0)
  have hres : (Finset.range n).restrict ω = p := by
    funext ⟨j, hj⟩
    simp [ω, Finset.mem_range.1 hj]
  have h1 : y_stopped k0 n ω = y_stopped_prefix k0 n p := by
    rw [y_stopped_eq_prefix, hres]
  have h2 : y_proc k0 n ω = Q_prefix k0 n p - Q_bar := by
    simp only [y_proc, Q_proc_eq_prefix, hres]
  rw [← h1, ← h2]
  exact (y_stopped_lt_imp k0 n ω (h1.symm ▸ hlt)).1

-- Exact deterministic moment constants B2, B3, B4 and noise envelope beta.

def B2 : ℝ := 8000 ^ 2 * 780
def B3 : ℝ := 8000 ^ 3 * 45620
def B4 : ℝ := 8000 ^ 4 * 3557580

def beta (k0 k : ℕ) : ℝ :=
  375 * B2 * (eta k0 k) ^ 2 + 884 * B3 * (eta k0 k) ^ 3 + 1156 * B4 * (eta k0 k) ^ 4

lemma beta_nonneg (k0 k : ℕ) : 0 ≤ beta k0 k := by
  unfold beta B2 B3 B4
  have h := eta_nonneg k0 k
  positivity

lemma summable_beta {k0 : ℕ} (hk0 : 2 ≤ k0) : Summable (beta k0) :=
  (((summable_eta_sq hk0).mul_left (375 * B2)).add
    ((summable_eta_cube hk0).mul_left (884 * B3))).add
    ((summable_eta_fourth hk0).mul_left (1156 * B4))

lemma tsum_beta_le {k0 : ℕ} (hk0 : 2 ≤ k0) :
    (∑' k : ℕ, beta k0 k) ≤
      375 * B2 / ((k0 - 1 : ℕ) : ℝ) +
      884 * B3 / ((k0 - 1 : ℕ) : ℝ) ^ 2 +
      1156 * B4 / ((k0 - 1 : ℕ) : ℝ) ^ 3 := by
  have hs2 := (summable_eta_sq hk0).mul_left (375 * B2)
  have hs3 := (summable_eta_cube hk0).mul_left (884 * B3)
  have hs4 := (summable_eta_fourth hk0).mul_left (1156 * B4)
  unfold beta
  rw [(hs2.add hs3).tsum_add hs4, hs2.tsum_add hs3, tsum_mul_left, tsum_mul_left, tsum_mul_left]
  have h2 := tsum_eta_sq_le hk0
  have h3 := tsum_eta_cube_le hk0
  have h4 := tsum_eta_fourth_le hk0
  have hB2 : 0 ≤ 375 * B2 := by unfold B2; norm_num
  have hB3 : 0 ≤ 884 * B3 := by unfold B3; norm_num
  have hB4 : 0 ≤ 1156 * B4 := by unfold B4; norm_num
  have m2 : 375 * B2 * ∑' k, (eta k0 k) ^ 2 ≤ 375 * B2 / ((k0 - 1 : ℕ) : ℝ) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h2 hB2
  have m3 : 884 * B3 * ∑' k, (eta k0 k) ^ 3 ≤ 884 * B3 / ((k0 - 1 : ℕ) : ℝ) ^ 2 := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h3 hB3
  have m4 : 1156 * B4 * ∑' k, (eta k0 k) ^ 4 ≤ 1156 * B4 / ((k0 - 1 : ℕ) : ℝ) ^ 3 := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h4 hB4
  linarith

lemma beta_ratio_base_lt_one_fifth :
    (1 / r0) * (375 * B2 / ((10 ^ 20 - 1 : ℕ) : ℝ) +
      884 * B3 / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 2 +
      1156 * B4 / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 3) < 1 / 5 := by
  unfold r0 B2 B3 B4
  norm_num

lemma beta_ratio_lt_one_fifth {k0 : ℕ} (hk0 : 10 ^ 20 ≤ k0) :
    (1 / r0) * (∑' k : ℕ, beta k0 k) < 1 / 5 := by
  have hk2 : 2 ≤ k0 := by omega
  have hle : ((10 ^ 20 - 1 : ℕ) : ℝ) ≤ ((k0 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 10 ^ 20 - 1 ≤ k0 - 1)
  have hpos : (0 : ℝ) < ((10 ^ 20 - 1 : ℕ) : ℝ) := by norm_num
  have h1 : 375 * B2 / ((k0 - 1 : ℕ) : ℝ) ≤ 375 * B2 / ((10 ^ 20 - 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (by unfold B2; norm_num) hpos hle
  have h2 : 884 * B3 / ((k0 - 1 : ℕ) : ℝ) ^ 2 ≤ 884 * B3 / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by unfold B3; norm_num) (pow_pos hpos 2)
      (pow_le_pow_left₀ (le_of_lt hpos) hle 2)
  have h3 : 1156 * B4 / ((k0 - 1 : ℕ) : ℝ) ^ 3 ≤ 1156 * B4 / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 3 :=
    div_le_div_of_nonneg_left (by unfold B4; norm_num) (pow_pos hpos 3)
      (pow_le_pow_left₀ (le_of_lt hpos) hle 3)
  have hr0 : (0 : ℝ) < 1 / r0 := by unfold r0; norm_num
  calc
    (1 / r0) * (∑' k : ℕ, beta k0 k)
        ≤ (1 / r0) * (375 * B2 / ((k0 - 1 : ℕ) : ℝ) +
            884 * B3 / ((k0 - 1 : ℕ) : ℝ) ^ 2 +
            1156 * B4 / ((k0 - 1 : ℕ) : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (tsum_beta_le hk2) (le_of_lt hr0)
    _ ≤ (1 / r0) * (375 * B2 / ((10 ^ 20 - 1 : ℕ) : ℝ) +
            884 * B3 / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 2 +
            1156 * B4 / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hr0)
    _ < 1 / 5 := beta_ratio_base_lt_one_fifth

lemma beta_ratio_lt_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {k0 : ℕ}
    (hk0 : (10 ^ 20 : ℝ) / ε ≤ (k0 : ℝ)) :
    (1 / r0) * (∑' k : ℕ, beta k0 k) < ε := by
  have hk_gt : (10 ^ 20 : ℝ) < (k0 : ℝ) := by
    have h1 : (10 ^ 20 : ℝ) < (10 ^ 20 : ℝ) / ε := by
      rw [lt_div_iff₀ hε0]; nlinarith
    linarith
  have hk2 : 2 ≤ k0 := by
    have : (2 : ℝ) < (k0 : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  have hcast : ((k0 - 1 : ℕ) : ℝ) = (k0 : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k0), Nat.cast_one]
  have hbase_pos : (0 : ℝ) < ((10 ^ 20 - 1 : ℕ) : ℝ) := by norm_num
  have hbase_cast : ((10 ^ 20 - 1 : ℕ) : ℝ) = (10 ^ 20 : ℝ) - 1 := by norm_num
  have hscale : ((10 ^ 20 - 1 : ℕ) : ℝ) / ε < ((k0 - 1 : ℕ) : ℝ) := by
    rw [hcast, hbase_cast, div_lt_iff₀ hε0]
    have hk_mul : (10 ^ 20 : ℝ) ≤ (k0 : ℝ) * ε := (div_le_iff₀ hε0).1 hk0
    nlinarith
  have hinv : 1 / ((k0 - 1 : ℕ) : ℝ) ≤ ε / ((10 ^ 20 - 1 : ℕ) : ℝ) := by
    have h1 : 0 < ((10 ^ 20 - 1 : ℕ) : ℝ) / ε := div_pos hbase_pos hε0
    have h2 := one_div_le_one_div_of_le h1 (le_of_lt hscale)
    rwa [one_div_div] at h2
  have hinv_nn : 0 ≤ 1 / ((k0 - 1 : ℕ) : ℝ) := by positivity
  have hinv2 : 1 / ((k0 - 1 : ℕ) : ℝ) ^ 2 ≤ ε / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 2 := by
    calc 1 / ((k0 - 1 : ℕ) : ℝ) ^ 2 = (1 / ((k0 - 1 : ℕ) : ℝ)) ^ 2 := by ring
      _ ≤ (ε / ((10 ^ 20 - 1 : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ hinv_nn hinv 2
      _ = ε ^ 2 / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ ε / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            nlinarith
  have hinv3 : 1 / ((k0 - 1 : ℕ) : ℝ) ^ 3 ≤ ε / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 3 := by
    calc 1 / ((k0 - 1 : ℕ) : ℝ) ^ 3 = (1 / ((k0 - 1 : ℕ) : ℝ)) ^ 3 := by ring
      _ ≤ (ε / ((10 ^ 20 - 1 : ℕ) : ℝ)) ^ 3 := pow_le_pow_left₀ hinv_nn hinv 3
      _ = ε ^ 3 / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 3 := by ring
      _ ≤ ε / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 3 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            have : ε ^ 2 ≤ ε := by nlinarith
            nlinarith
  have hB2 : 0 ≤ 375 * B2 := by unfold B2; norm_num
  have hB3 : 0 ≤ 884 * B3 := by unfold B3; norm_num
  have hB4 : 0 ≤ 1156 * B4 := by unfold B4; norm_num
  have hr0 : (0 : ℝ) < 1 / r0 := by unfold r0; norm_num
  have hsum_le :
      (∑' k : ℕ, beta k0 k) ≤
        ε * (375 * B2 / ((10 ^ 20 - 1 : ℕ) : ℝ) +
          884 * B3 / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 2 +
          1156 * B4 / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 3) := by
    have t1 : 375 * B2 / ((k0 - 1 : ℕ) : ℝ) ≤ ε * (375 * B2 / ((10 ^ 20 - 1 : ℕ) : ℝ)) := by
      rw [div_eq_mul_one_div]; calc
        375 * B2 * (1 / ((k0 - 1 : ℕ) : ℝ)) ≤ 375 * B2 * (ε / ((10 ^ 20 - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv hB2
        _ = ε * (375 * B2 / ((10 ^ 20 - 1 : ℕ) : ℝ)) := by ring
    have t2 : 884 * B3 / ((k0 - 1 : ℕ) : ℝ) ^ 2 ≤ ε * (884 * B3 / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 2) := by
      rw [div_eq_mul_one_div]; calc
        884 * B3 * (1 / ((k0 - 1 : ℕ) : ℝ) ^ 2) ≤ 884 * B3 * (ε / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hinv2 hB3
        _ = ε * (884 * B3 / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 2) := by ring
    have t3 : 1156 * B4 / ((k0 - 1 : ℕ) : ℝ) ^ 3 ≤ ε * (1156 * B4 / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 3) := by
      rw [div_eq_mul_one_div]; calc
        1156 * B4 * (1 / ((k0 - 1 : ℕ) : ℝ) ^ 3) ≤ 1156 * B4 * (ε / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hinv3 hB4
        _ = ε * (1156 * B4 / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 3) := by ring
    have hts := tsum_beta_le hk2
    linarith
  have hbase := beta_ratio_base_lt_one_fifth
  calc
    (1 / r0) * (∑' k : ℕ, beta k0 k)
        ≤ (1 / r0) * (ε * (375 * B2 / ((10 ^ 20 - 1 : ℕ) : ℝ) +
            884 * B3 / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 2 +
            1156 * B4 / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left hsum_le (le_of_lt hr0)
    _ = ε * ((1 / r0) * (375 * B2 / ((10 ^ 20 - 1 : ℕ) : ℝ) +
            884 * B3 / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 2 +
            1156 * B4 / ((10 ^ 20 - 1 : ℕ) : ℝ) ^ 3)) := by ring
    _ < ε * (1 / 5 : ℝ) := mul_lt_mul_of_pos_left hbase hε0
    _ < ε := by linarith

-- Section 19: One-Step Stopped Supermartingale Inequality (*) and Integrability

def stepIncPrefix (k0 k : ℕ) (p : Finset.range k → EpNoise) (ξ : EpNoise) : ℝ :=
  if L_lyap (y_stopped_prefix k0 k p) < r0 then
    L_lyap (y_stopped_prefix k0 k p + eta k0 k • Z_ep (Q_prefix k0 k p) ξ) -
      L_lyap (y_stopped_prefix k0 k p)
  else 0

lemma stepIncPrefix_eq_diff (k0 k : ℕ) (ω : SampleSpace) :
    L_lyap (y_stopped k0 (k + 1) ω) - L_lyap (y_stopped k0 k ω) =
      stepIncPrefix k0 k ((Finset.range k).restrict ω) (ω k) := by
  unfold stepIncPrefix
  rw [← y_stopped_eq_prefix k0 k ω, ← Q_proc_eq_prefix k0 k ω]
  by_cases hlt : L_lyap (y_stopped k0 k ω) < r0
  · rw [if_pos hlt]
    have hnext : y_stopped k0 (k + 1) ω = y_proc k0 (k + 1) ω := by
      rw [y_stopped, if_pos hlt]
    have hyk : y_stopped k0 k ω = y_proc k0 k ω := (y_stopped_lt_imp k0 k ω hlt).1
    have hstep : y_proc k0 (k + 1) ω = y_proc k0 k ω + eta k0 k • Z_ep (Q_proc k0 k ω) (ω k) := by
      ext x
      simp only [y_proc, Q_proc, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hnext, hstep, hyk]
  · rw [if_neg hlt, y_stopped, if_neg hlt, sub_self]

lemma measurable_stepIncPrefix (k0 k : ℕ) :
    Measurable (Function.uncurry (stepIncPrefix k0 k)) := by
  have hy : Measurable (fun q : (Finset.range k → EpNoise) × EpNoise => y_stopped_prefix k0 k q.1) :=
    (measurable_y_stopped_prefix k0 k).comp measurable_fst
  have hQ : Measurable (fun q : (Finset.range k → EpNoise) × EpNoise => Q_prefix k0 k q.1) :=
    (measurable_Q_prefix k0 k).comp measurable_fst
  have hZ : Measurable (fun q : (Finset.range k → EpNoise) × EpNoise => Z_ep (Q_prefix k0 k q.1) q.2) :=
    measurable_pi_lambda _ fun x => (measurable_Z_ep_uncurry x).comp (hQ.prodMk measurable_snd)
  have hlt : MeasurableSet {q : (Finset.range k → EpNoise) × EpNoise |
      L_lyap (y_stopped_prefix k0 k q.1) < r0} :=
    measurableSet_lt (measurable_L_lyap.comp hy) measurable_const
  exact Measurable.ite hlt
    ((measurable_L_lyap.comp (hy.add (measurable_const.smul hZ))).sub (measurable_L_lyap.comp hy))
    measurable_const

lemma abs_stepIncPrefix_le (k0 k : ℕ) (p : Finset.range k → EpNoise) (ξ : EpNoise) :
    |stepIncPrefix k0 k p ξ| ≤
      eta k0 k * (8000 * (epLen ξ : ℝ)) +
      375 * (eta k0 k) ^ 2 * (8000 * (epLen ξ : ℝ)) ^ 2 +
      884 * (eta k0 k) ^ 3 * (8000 * (epLen ξ : ℝ)) ^ 3 +
      1156 * (eta k0 k) ^ 4 * (8000 * (epLen ξ : ℝ)) ^ 4 := by
  unfold stepIncPrefix
  have hη := eta_nonneg k0 k
  have hlen : (0 : ℝ) ≤ (epLen ξ : ℝ) := Nat.cast_nonneg _
  by_cases hlt : L_lyap (y_stopped_prefix k0 k p) < r0
  · rw [if_pos hlt]
    set y := y_stopped_prefix k0 k p
    set Q := Q_prefix k0 k p
    set Δ := eta k0 k • Z_ep Q ξ
    have hyΩ : y ∈ Omega := le_of_lt hlt
    have hQeq : Q = Q_bar + y := by
      have hy := y_stopped_prefix_eq_of_lt k0 k p hlt
      ext x
      have hx := congr_fun hy x
      simp only [Pi.sub_apply, Pi.add_apply] at hx ⊢
      linarith
    have hQ11 : supNorm Q ≤ 11 := by rw [hQeq]; exact Omega_Q_supNorm_le_11 hyΩ
    have hZ : norm4 (Z_ep Q ξ) ≤ 8000 * (epLen ξ : ℝ) := norm4_Z_ep_le_8000 hQ11 ξ
    have hΔ : norm4 Δ ≤ eta k0 k * (8000 * (epLen ξ : ℝ)) := by
      rw [show Δ = eta k0 k • Z_ep Q ξ from rfl, norm4_smul, abs_of_nonneg hη]
      exact mul_le_mul_of_nonneg_left hZ hη
    have hΔsq : sqNorm4 Δ ≤ (eta k0 k) ^ 2 * (8000 * (epLen ξ : ℝ)) ^ 2 := by
      rw [← norm4_sq]
      calc (norm4 Δ) ^ 2 ≤ (eta k0 k * (8000 * (epLen ξ : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (norm4_nonneg Δ) hΔ 2
        _ = (eta k0 k) ^ 2 * (8000 * (epLen ξ : ℝ)) ^ 2 := by ring
    have hΔ3 : (norm4 Δ) ^ 3 ≤ (eta k0 k) ^ 3 * (8000 * (epLen ξ : ℝ)) ^ 3 := by
      calc (norm4 Δ) ^ 3 ≤ (eta k0 k * (8000 * (epLen ξ : ℝ))) ^ 3 :=
            pow_le_pow_left₀ (norm4_nonneg Δ) hΔ 3
        _ = (eta k0 k) ^ 3 * (8000 * (epLen ξ : ℝ)) ^ 3 := by ring
    have hΔ4 : (sqNorm4 Δ) ^ 2 ≤ (eta k0 k) ^ 4 * (8000 * (epLen ξ : ℝ)) ^ 4 := by
      calc (sqNorm4 Δ) ^ 2 ≤ ((eta k0 k) ^ 2 * (8000 * (epLen ξ : ℝ)) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (sqNorm4_nonneg Δ) hΔsq 2
        _ = (eta k0 k) ^ 4 * (8000 * (epLen ξ : ℝ)) ^ 4 := by ring
    rw [L_lyap_increment]
    have htri := abs_add_le (dot4 (gradL y) Δ) (R2 y Δ)
    have hg := abs_dot4_gradL_le hyΩ Δ
    have hR := R2_bound hyΩ Δ
    linarith
  · rw [if_neg hlt, abs_zero]
    positivity

lemma integrable_epLen_pow_proc (k j : ℕ) :
    Integrable (fun ω : SampleSpace => (epLen (ω k) : ℝ) ^ j) P_prob := by
  simpa only [one_mul] using
    integrable_mul_indep (k := k) (g := fun _ => (1 : ℝ)) (h := fun ξ => (epLen ξ : ℝ) ^ j)
      measurable_const (measurable_epLen_real.pow_const j)
      (integrable_const 1) (integrable_epLen_pow j)

lemma integrable_stepInc (k0 k : ℕ) :
    Integrable (fun ω : SampleSpace => stepIncPrefix k0 k ((Finset.range k).restrict ω) (ω k)) P_prob := by
  have hdom : Integrable (fun ω : SampleSpace =>
      (eta k0 k * 8000) * (epLen (ω k) : ℝ) ^ 1 +
      (375 * (eta k0 k) ^ 2 * 8000 ^ 2) * (epLen (ω k) : ℝ) ^ 2 +
      (884 * (eta k0 k) ^ 3 * 8000 ^ 3) * (epLen (ω k) : ℝ) ^ 3 +
      (1156 * (eta k0 k) ^ 4 * 8000 ^ 4) * (epLen (ω k) : ℝ) ^ 4) P_prob :=
    ((((integrable_epLen_pow_proc k 1).const_mul _).add
      ((integrable_epLen_pow_proc k 2).const_mul _)).add
      ((integrable_epLen_pow_proc k 3).const_mul _)).add
      ((integrable_epLen_pow_proc k 4).const_mul _)
  have hmeas : Measurable (fun ω : SampleSpace => stepIncPrefix k0 k ((Finset.range k).restrict ω) (ω k)) := by
    have heq : (fun ω : SampleSpace => stepIncPrefix k0 k ((Finset.range k).restrict ω) (ω k)) =
        Function.uncurry (stepIncPrefix k0 k) ∘ fun ω => ((Finset.range k).restrict ω, ω k) := rfl
    rw [heq]
    exact (measurable_stepIncPrefix k0 k).comp
      ((Finset.measurable_restrict (Finset.range k)).prodMk (measurable_pi_apply k))
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  have h := abs_stepIncPrefix_le k0 k ((Finset.range k).restrict ω) (ω k)
  calc |stepIncPrefix k0 k ((Finset.range k).restrict ω) (ω k)|
      ≤ eta k0 k * (8000 * (epLen (ω k) : ℝ)) +
        375 * (eta k0 k) ^ 2 * (8000 * (epLen (ω k) : ℝ)) ^ 2 +
        884 * (eta k0 k) ^ 3 * (8000 * (epLen (ω k) : ℝ)) ^ 3 +
        1156 * (eta k0 k) ^ 4 * (8000 * (epLen (ω k) : ℝ)) ^ 4 := h
    _ = (eta k0 k * 8000) * (epLen (ω k) : ℝ) ^ 1 +
        (375 * (eta k0 k) ^ 2 * 8000 ^ 2) * (epLen (ω k) : ℝ) ^ 2 +
        (884 * (eta k0 k) ^ 3 * 8000 ^ 3) * (epLen (ω k) : ℝ) ^ 3 +
        (1156 * (eta k0 k) ^ 4 * 8000 ^ 4) * (epLen (ω k) : ℝ) ^ 4 := by ring

lemma integrable_L_lyap_stopped (k0 : ℕ) :
    ∀ n : ℕ, Integrable (fun ω : SampleSpace => L_lyap (y_stopped k0 n ω)) P_prob
  | 0 => by
    show Integrable (fun _ : SampleSpace => L_lyap 0) P_prob
    exact integrable_const _
  | n + 1 => by
    have ih := integrable_L_lyap_stopped k0 n
    have hstep := integrable_stepInc k0 n
    have heq : (fun ω : SampleSpace => L_lyap (y_stopped k0 (n + 1) ω)) =
        fun ω => L_lyap (y_stopped k0 n ω) + stepIncPrefix k0 n ((Finset.range n).restrict ω) (ω n) := by
      ext ω
      linarith [stepIncPrefix_eq_diff k0 n ω]
    rw [heq]
    exact ih.add hstep

lemma integral_stepIncPrefix_le (k0 k : ℕ) (p : Finset.range k → EpNoise) :
    (∫ ξ : EpNoise, stepIncPrefix k0 k p ξ ∂epMeasure) ≤
      -(4 / 9 : ℝ) * eta k0 k * (if L_lyap (y_stopped_prefix k0 k p) < r0
        then L_lyap (y_stopped_prefix k0 k p) else 0) + beta k0 k := by
  by_cases hlt : L_lyap (y_stopped_prefix k0 k p) < r0
  · rw [if_pos hlt]
    set y := y_stopped_prefix k0 k p
    set Q := Q_prefix k0 k p
    have hyΩ : y ∈ Omega := le_of_lt hlt
    have hQeq : Q = Q_bar + y := by
      have hy := y_stopped_prefix_eq_of_lt k0 k p hlt
      ext x
      have hx := congr_fun hy x
      simp only [Pi.sub_apply, Pi.add_apply] at hx ⊢
      linarith
    have hQ11 : supNorm Q ≤ 11 := by rw [hQeq]; exact Omega_Q_supNorm_le_11 hyΩ
    have hQ23 : Q 2 ≥ Q 3 := by rw [hQeq]; exact Omega_Q2_ge_Q3 hyΩ
    have hη := eta_nonneg k0 k
    have hdecomp : ∀ ξ : EpNoise,
        stepIncPrefix k0 k p ξ =
          eta k0 k * dot4 (gradL y) (Z_ep Q ξ) + R2 y (eta k0 k • Z_ep Q ξ) := by
      intro ξ
      unfold stepIncPrefix
      rw [if_pos hlt, L_lyap_increment]
      congr 1
      simp only [dot4, Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [hdecomp]
    have hZ_m : ∀ x : Fin 4, Measurable (fun ξ : EpNoise => Z_ep Q ξ x) := fun x => by
      have heq : (fun ξ : EpNoise => Z_ep Q ξ x) =
          (fun q : (Fin 4 → ℝ) × EpNoise => Z_ep q.1 q.2 x) ∘ fun ξ => (Q, ξ) := rfl
      rw [heq]
      exact (measurable_Z_ep_uncurry x).comp (measurable_const.prodMk measurable_id)
    have hZ_int : ∀ x : Fin 4, Integrable (fun ξ : EpNoise => Z_ep Q ξ x) epMeasure := fun x =>
      ((integrable_epLen_pow 1).const_mul 8000).mono' (hZ_m x).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [Real.norm_eq_abs, pow_one]
          exact le_trans (abs_apply_le_norm4 _ x) (norm4_Z_ep_le_8000 hQ11 ξ))
    have hlin_int : Integrable (fun ξ : EpNoise => eta k0 k * dot4 (gradL y) (Z_ep Q ξ)) epMeasure := by
      simp only [dot4]
      exact (((((hZ_int 0).const_mul _).add ((hZ_int 1).const_mul _)).add
        ((hZ_int 2).const_mul _)).add ((hZ_int 3).const_mul _)).const_mul _
    have hR2_dom : Integrable (fun ξ : EpNoise =>
        (375 * (eta k0 k) ^ 2 * 8000 ^ 2) * (epLen ξ : ℝ) ^ 2 +
        (884 * (eta k0 k) ^ 3 * 8000 ^ 3) * (epLen ξ : ℝ) ^ 3 +
        (1156 * (eta k0 k) ^ 4 * 8000 ^ 4) * (epLen ξ : ℝ) ^ 4) epMeasure :=
      (((integrable_epLen_pow 2).const_mul _).add ((integrable_epLen_pow 3).const_mul _)).add
        ((integrable_epLen_pow 4).const_mul _)
    have hR2_le : ∀ ξ : EpNoise,
        |R2 y (eta k0 k • Z_ep Q ξ)| ≤
          (375 * (eta k0 k) ^ 2 * 8000 ^ 2) * (epLen ξ : ℝ) ^ 2 +
          (884 * (eta k0 k) ^ 3 * 8000 ^ 3) * (epLen ξ : ℝ) ^ 3 +
          (1156 * (eta k0 k) ^ 4 * 8000 ^ 4) * (epLen ξ : ℝ) ^ 4 := by
      intro ξ
      set Δ := eta k0 k • Z_ep Q ξ
      have hZ := norm4_Z_ep_le_8000 hQ11 ξ
      have hΔ : norm4 Δ ≤ eta k0 k * (8000 * (epLen ξ : ℝ)) := by
        rw [show Δ = eta k0 k • Z_ep Q ξ from rfl, norm4_smul, abs_of_nonneg hη]
        exact mul_le_mul_of_nonneg_left hZ hη
      have hΔsq : sqNorm4 Δ ≤ (eta k0 k) ^ 2 * 8000 ^ 2 * (epLen ξ : ℝ) ^ 2 := by
        rw [← norm4_sq]
        calc (norm4 Δ) ^ 2 ≤ (eta k0 k * (8000 * (epLen ξ : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (norm4_nonneg Δ) hΔ 2
          _ = (eta k0 k) ^ 2 * 8000 ^ 2 * (epLen ξ : ℝ) ^ 2 := by ring
      have hΔ3 : (norm4 Δ) ^ 3 ≤ (eta k0 k) ^ 3 * 8000 ^ 3 * (epLen ξ : ℝ) ^ 3 := by
        calc (norm4 Δ) ^ 3 ≤ (eta k0 k * (8000 * (epLen ξ : ℝ))) ^ 3 :=
              pow_le_pow_left₀ (norm4_nonneg Δ) hΔ 3
          _ = (eta k0 k) ^ 3 * 8000 ^ 3 * (epLen ξ : ℝ) ^ 3 := by ring
      have hΔ4 : (sqNorm4 Δ) ^ 2 ≤ (eta k0 k) ^ 4 * 8000 ^ 4 * (epLen ξ : ℝ) ^ 4 := by
        calc (sqNorm4 Δ) ^ 2 ≤ ((eta k0 k) ^ 2 * 8000 ^ 2 * (epLen ξ : ℝ) ^ 2) ^ 2 :=
              pow_le_pow_left₀ (sqNorm4_nonneg Δ) hΔsq 2
          _ = (eta k0 k) ^ 4 * 8000 ^ 4 * (epLen ξ : ℝ) ^ 4 := by ring
      have hR := R2_bound hyΩ Δ
      linarith
    have hR2_meas : Measurable (fun ξ : EpNoise => R2 y (eta k0 k • Z_ep Q ξ)) := by
      have heq : (fun ξ : EpNoise => R2 y (eta k0 k • Z_ep Q ξ)) =
          fun ξ => stepIncPrefix k0 k p ξ - eta k0 k * dot4 (gradL y) (Z_ep Q ξ) := by
        ext ξ; linarith [hdecomp ξ]
      rw [heq]
      have hstep_m : Measurable (fun ξ : EpNoise => stepIncPrefix k0 k p ξ) := by
        have hs : (fun ξ : EpNoise => stepIncPrefix k0 k p ξ) =
            Function.uncurry (stepIncPrefix k0 k) ∘ fun ξ => (p, ξ) := rfl
        rw [hs]
        exact (measurable_stepIncPrefix k0 k).comp (measurable_const.prodMk measurable_id)
      exact hstep_m.sub (measurable_const.mul ((((measurable_const.mul (hZ_m 0)).add
        (measurable_const.mul (hZ_m 1))).add (measurable_const.mul (hZ_m 2))).add
        (measurable_const.mul (hZ_m 3))))
    have hR2_int : Integrable (fun ξ : EpNoise => R2 y (eta k0 k • Z_ep Q ξ)) epMeasure :=
      hR2_dom.mono' hR2_meas.aestronglyMeasurable (Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs]; exact hR2_le ξ)
    have hlin_val :
        ∫ ξ : EpNoise, eta k0 k * dot4 (gradL y) (Z_ep Q ξ) ∂epMeasure =
          eta k0 k * dot4 (gradL y) (f_drift (modeOf Q) Q) := by
      rw [integral_const_mul]
      congr 1
      simp only [dot4]
      have ha1 : ∫ ξ, (gradL y 0 * Z_ep Q ξ 0 + gradL y 1 * Z_ep Q ξ 1 + gradL y 2 * Z_ep Q ξ 2 +
          gradL y 3 * Z_ep Q ξ 3) ∂epMeasure =
          (∫ ξ, (gradL y 0 * Z_ep Q ξ 0 + gradL y 1 * Z_ep Q ξ 1 + gradL y 2 * Z_ep Q ξ 2) ∂epMeasure) +
          ∫ ξ, gradL y 3 * Z_ep Q ξ 3 ∂epMeasure :=
        integral_add ((((hZ_int 0).const_mul _).add ((hZ_int 1).const_mul _)).add ((hZ_int 2).const_mul _))
          ((hZ_int 3).const_mul _)
      have ha2 : ∫ ξ, (gradL y 0 * Z_ep Q ξ 0 + gradL y 1 * Z_ep Q ξ 1 + gradL y 2 * Z_ep Q ξ 2) ∂epMeasure =
          (∫ ξ, (gradL y 0 * Z_ep Q ξ 0 + gradL y 1 * Z_ep Q ξ 1) ∂epMeasure) +
          ∫ ξ, gradL y 2 * Z_ep Q ξ 2 ∂epMeasure :=
        integral_add (((hZ_int 0).const_mul _).add ((hZ_int 1).const_mul _)) ((hZ_int 2).const_mul _)
      have ha3 : ∫ ξ, (gradL y 0 * Z_ep Q ξ 0 + gradL y 1 * Z_ep Q ξ 1) ∂epMeasure =
          (∫ ξ, gradL y 0 * Z_ep Q ξ 0 ∂epMeasure) + ∫ ξ, gradL y 1 * Z_ep Q ξ 1 ∂epMeasure :=
        integral_add ((hZ_int 0).const_mul _) ((hZ_int 1).const_mul _)
      rw [ha1, ha2, ha3, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_Z_ep_of_Q2_ge_Q3 hQ23 0, integral_Z_ep_of_Q2_ge_Q3 hQ23 1,
        integral_Z_ep_of_Q2_ge_Q3 hQ23 2, integral_Z_ep_of_Q2_ge_Q3 hQ23 3]
    have hlin_le :
        ∫ ξ : EpNoise, eta k0 k * dot4 (gradL y) (Z_ep Q ξ) ∂epMeasure ≤
          -(4 / 9 : ℝ) * eta k0 k * L_lyap y := by
      rw [hlin_val, hQeq]
      have hdrift := Lyapunov_negative_drift_L hyΩ
      nlinarith
    have hR2_int_le :
        ∫ ξ : EpNoise, R2 y (eta k0 k • Z_ep Q ξ) ∂epMeasure ≤ beta k0 k := by
      have hb1 : ∫ ξ,
          ((375 * (eta k0 k) ^ 2 * 8000 ^ 2) * (epLen ξ : ℝ) ^ 2 +
           (884 * (eta k0 k) ^ 3 * 8000 ^ 3) * (epLen ξ : ℝ) ^ 3 +
           (1156 * (eta k0 k) ^ 4 * 8000 ^ 4) * (epLen ξ : ℝ) ^ 4) ∂epMeasure =
          (∫ ξ, ((375 * (eta k0 k) ^ 2 * 8000 ^ 2) * (epLen ξ : ℝ) ^ 2 +
           (884 * (eta k0 k) ^ 3 * 8000 ^ 3) * (epLen ξ : ℝ) ^ 3) ∂epMeasure) +
          ∫ ξ, (1156 * (eta k0 k) ^ 4 * 8000 ^ 4) * (epLen ξ : ℝ) ^ 4 ∂epMeasure :=
        integral_add (((integrable_epLen_pow 2).const_mul _).add ((integrable_epLen_pow 3).const_mul _))
          ((integrable_epLen_pow 4).const_mul _)
      have hb2 : ∫ ξ,
          ((375 * (eta k0 k) ^ 2 * 8000 ^ 2) * (epLen ξ : ℝ) ^ 2 +
           (884 * (eta k0 k) ^ 3 * 8000 ^ 3) * (epLen ξ : ℝ) ^ 3) ∂epMeasure =
          (∫ ξ, (375 * (eta k0 k) ^ 2 * 8000 ^ 2) * (epLen ξ : ℝ) ^ 2 ∂epMeasure) +
          ∫ ξ, (884 * (eta k0 k) ^ 3 * 8000 ^ 3) * (epLen ξ : ℝ) ^ 3 ∂epMeasure :=
        integral_add ((integrable_epLen_pow 2).const_mul _) ((integrable_epLen_pow 3).const_mul _)
      calc ∫ ξ : EpNoise, R2 y (eta k0 k • Z_ep Q ξ) ∂epMeasure
          ≤ ∫ ξ : EpNoise,
              ((375 * (eta k0 k) ^ 2 * 8000 ^ 2) * (epLen ξ : ℝ) ^ 2 +
               (884 * (eta k0 k) ^ 3 * 8000 ^ 3) * (epLen ξ : ℝ) ^ 3 +
               (1156 * (eta k0 k) ^ 4 * 8000 ^ 4) * (epLen ξ : ℝ) ^ 4) ∂epMeasure :=
            integral_mono hR2_int hR2_dom fun ξ => le_trans (le_abs_self _) (hR2_le ξ)
        _ = (375 * (eta k0 k) ^ 2 * 8000 ^ 2) * 780 +
            (884 * (eta k0 k) ^ 3 * 8000 ^ 3) * 45620 +
            (1156 * (eta k0 k) ^ 4 * 8000 ^ 4) * 3557580 := by
            rw [hb1, hb2, integral_const_mul, integral_const_mul, integral_const_mul,
              epMeasure_moment_2, epMeasure_moment_3, epMeasure_moment_4]
        _ = beta k0 k := by unfold beta B2 B3 B4; ring
    rw [integral_add hlin_int hR2_int]
    linarith
  · rw [if_neg hlt, mul_zero, zero_add]
    have hzero : ∀ ξ : EpNoise, stepIncPrefix k0 k p ξ = 0 := fun ξ => by
      unfold stepIncPrefix; rw [if_neg hlt]
    simp_rw [hzero]
    rw [integral_zero]
    exact beta_nonneg k0 k

theorem condExp_L_lyap_stopped_step (k0 k : ℕ) :
    P_prob[fun ω : SampleSpace => L_lyap (y_stopped k0 (k + 1) ω) | epFiltration k] ≤ᵐ[P_prob]
      fun ω : SampleSpace => L_lyap (y_stopped k0 k ω) -
        (4 / 9 : ℝ) * eta k0 k * (if L_lyap (y_stopped k0 k ω) < r0
          then L_lyap (y_stopped k0 k ω) else 0) + beta k0 k := by
  have heq : (fun ω : SampleSpace => L_lyap (y_stopped k0 (k + 1) ω)) =
      fun ω => L_lyap (y_stopped k0 k ω) + stepIncPrefix k0 k ((Finset.range k).restrict ω) (ω k) := by
    ext ω; linarith [stepIncPrefix_eq_diff k0 k ω]
  rw [heq]
  have hadd := condExp_add (integrable_L_lyap_stopped k0 k) (integrable_stepInc k0 k) (epFiltration k)
  have hself : P_prob[fun ω : SampleSpace => L_lyap (y_stopped k0 k ω) | epFiltration k] =
      fun ω => L_lyap (y_stopped k0 k ω) :=
    condExp_of_stronglyMeasurable (epFiltration.le k)
      (stronglyMeasurable_L_lyap_stopped k0 k) (integrable_L_lyap_stopped k0 k)
  have hfrz := condExp_freezing (measurable_stepIncPrefix k0 k) (integrable_stepInc k0 k)
  filter_upwards [hadd, hfrz] with ω h1 h2
  have h1' : (P_prob[fun ω => L_lyap (y_stopped k0 k ω) +
      stepIncPrefix k0 k ((Finset.range k).restrict ω) (ω k) | epFiltration k]) ω =
      L_lyap (y_stopped k0 k ω) +
        (P_prob[fun ω => stepIncPrefix k0 k ((Finset.range k).restrict ω) (ω k) | epFiltration k]) ω := by
    simpa only [Pi.add_apply, hself] using h1
  rw [h1', h2]
  have hle := integral_stepIncPrefix_le k0 k ((Finset.range k).restrict ω)
  rw [← y_stopped_eq_prefix k0 k ω] at hle
  linarith

-- Section 20: Telescoping Bound, Markov Trapping, and Doob Convergence (Theorem 1(3))

lemma integrable_active_drift (k0 k : ℕ) :
    Integrable (fun ω : SampleSpace =>
      if L_lyap (y_stopped k0 k ω) < r0 then L_lyap (y_stopped k0 k ω) else 0) P_prob := by
  have hsm := stronglyMeasurable_L_lyap_stopped k0 k
  have hm : Measurable (fun ω : SampleSpace => L_lyap (y_stopped k0 k ω)) :=
    (hsm.mono (epFiltration.le k)).measurable
  have hmeas : Measurable (fun ω : SampleSpace =>
      if L_lyap (y_stopped k0 k ω) < r0 then L_lyap (y_stopped k0 k ω) else 0) :=
    Measurable.ite (measurableSet_lt hm measurable_const) hm measurable_const
  exact Integrable.of_bound hmeas.aestronglyMeasurable r0 (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]
    split_ifs with h
    · rw [abs_of_nonneg (L_lyap_nonneg _)]; exact le_of_lt h
    · rw [abs_zero]; unfold r0; norm_num)

lemma integral_L_lyap_stopped_telescope (k0 n : ℕ) :
    (∫ ω, L_lyap (y_stopped k0 n ω) ∂P_prob) +
      (4 / 9 : ℝ) * ∑ k ∈ Finset.range n,
        eta k0 k * ∫ ω, (if L_lyap (y_stopped k0 k ω) < r0 then L_lyap (y_stopped k0 k ω) else 0) ∂P_prob ≤
      ∑ k ∈ Finset.range n, beta k0 k := by
  induction n with
  | zero =>
    simp [y_stopped, L_lyap_zero]
  | succ n ih =>
    have hstep :
        ∫ ω, L_lyap (y_stopped k0 (n + 1) ω) ∂P_prob ≤
          (∫ ω, L_lyap (y_stopped k0 n ω) ∂P_prob) -
            (4 / 9 : ℝ) * eta k0 n *
              (∫ ω, (if L_lyap (y_stopped k0 n ω) < r0 then L_lyap (y_stopped k0 n ω) else 0) ∂P_prob) +
            beta k0 n := by
      rw [← integral_condExp (epFiltration.le n)]
      have hint_rhs : Integrable (fun ω : SampleSpace =>
          L_lyap (y_stopped k0 n ω) -
            (4 / 9 : ℝ) * eta k0 n * (if L_lyap (y_stopped k0 n ω) < r0 then L_lyap (y_stopped k0 n ω) else 0) +
            beta k0 n) P_prob :=
        ((integrable_L_lyap_stopped k0 n).sub
          ((integrable_active_drift k0 n).const_mul ((4 / 9 : ℝ) * eta k0 n))).add
          (integrable_const (beta k0 n))
      calc ∫ ω, (P_prob[fun ω => L_lyap (y_stopped k0 (n + 1) ω) | epFiltration n]) ω ∂P_prob
          ≤ ∫ ω, (L_lyap (y_stopped k0 n ω) -
              (4 / 9 : ℝ) * eta k0 n * (if L_lyap (y_stopped k0 n ω) < r0 then L_lyap (y_stopped k0 n ω) else 0) +
              beta k0 n) ∂P_prob :=
            integral_mono_ae integrable_condExp hint_rhs (condExp_L_lyap_stopped_step k0 n)
        _ = (∫ ω, L_lyap (y_stopped k0 n ω) ∂P_prob) -
              (4 / 9 : ℝ) * eta k0 n *
                (∫ ω, (if L_lyap (y_stopped k0 n ω) < r0 then L_lyap (y_stopped k0 n ω) else 0) ∂P_prob) +
              beta k0 n := by
            have hadd1 :
                ∫ ω, ((L_lyap (y_stopped k0 n ω) -
                    (4 / 9 : ℝ) * eta k0 n * (if L_lyap (y_stopped k0 n ω) < r0 then L_lyap (y_stopped k0 n ω) else 0)) +
                    beta k0 n) ∂P_prob =
                  (∫ ω, (L_lyap (y_stopped k0 n ω) -
                    (4 / 9 : ℝ) * eta k0 n * (if L_lyap (y_stopped k0 n ω) < r0 then L_lyap (y_stopped k0 n ω) else 0)) ∂P_prob) +
                  ∫ _ω : SampleSpace, beta k0 n ∂P_prob :=
              integral_add ((integrable_L_lyap_stopped k0 n).sub
                ((integrable_active_drift k0 n).const_mul ((4 / 9 : ℝ) * eta k0 n)))
                (integrable_const (beta k0 n))
            have hsub1 :
                ∫ ω, (L_lyap (y_stopped k0 n ω) -
                    (4 / 9 : ℝ) * eta k0 n * (if L_lyap (y_stopped k0 n ω) < r0 then L_lyap (y_stopped k0 n ω) else 0)) ∂P_prob =
                  (∫ ω, L_lyap (y_stopped k0 n ω) ∂P_prob) -
                  ∫ ω, (4 / 9 : ℝ) * eta k0 n *
                    (if L_lyap (y_stopped k0 n ω) < r0 then L_lyap (y_stopped k0 n ω) else 0) ∂P_prob :=
              integral_sub (integrable_L_lyap_stopped k0 n)
                ((integrable_active_drift k0 n).const_mul ((4 / 9 : ℝ) * eta k0 n))
            rw [hadd1, hsub1, integral_const_mul, integral_const, measureReal_univ_eq_one, one_smul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
    linarith

lemma integral_L_lyap_stopped_le_tsum_beta {k0 : ℕ} (hk0 : 2 ≤ k0) (n : ℕ) :
    ∫ ω, L_lyap (y_stopped k0 n ω) ∂P_prob ≤ ∑' k : ℕ, beta k0 k := by
  have ht := integral_L_lyap_stopped_telescope k0 n
  have hdrift_nn : 0 ≤ (4 / 9 : ℝ) * ∑ k ∈ Finset.range n,
      eta k0 k * ∫ ω, (if L_lyap (y_stopped k0 k ω) < r0 then L_lyap (y_stopped k0 k ω) else 0) ∂P_prob := by
    apply mul_nonneg (by norm_num)
    refine Finset.sum_nonneg fun k _ => mul_nonneg (eta_nonneg k0 k) ?_
    exact integral_nonneg fun ω => by split_ifs <;> [exact L_lyap_nonneg _; exact le_rfl]
  have hsum_le : (∑ k ∈ Finset.range n, beta k0 k) ≤ ∑' k : ℕ, beta k0 k :=
    (summable_beta hk0).sum_le_tsum (Finset.range n) (fun k _ => beta_nonneg k0 k)
  linarith

-- Trapping event E = {ω | ∀ k, L(y_k(ω)) < r0}.

def exitSet (k0 n : ℕ) : Set SampleSpace :=
  {ω | r0 ≤ L_lyap (y_stopped k0 n ω)}

def trapEvent (k0 : ℕ) : Set SampleSpace :=
  {ω | ∀ k : ℕ, L_lyap (y_proc k0 k ω) < r0}

lemma exitSet_mono (k0 : ℕ) : Monotone (exitSet k0) := by
  intro n m hnm ω hω
  simp only [exitSet, Set.mem_setOf_eq] at hω ⊢
  rw [y_stopped_eq_of_ge k0 hnm ω hω]
  exact hω

lemma measurableSet_exitSet (k0 n : ℕ) : MeasurableSet (exitSet k0 n) :=
  measurableSet_le measurable_const
    ((stronglyMeasurable_L_lyap_stopped k0 n).mono (epFiltration.le n)).measurable

lemma trapEvent_eq_compl_iUnion (k0 : ℕ) :
    trapEvent k0 = (⋃ n : ℕ, exitSet k0 n)ᶜ := by
  ext ω
  simp only [trapEvent, exitSet, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists,
    not_le, y_stopped_lt_iff]
  constructor
  · intro h n j _; exact h j
  · intro h k; exact h k k le_rfl

lemma measurableSet_trapEvent (k0 : ℕ) : MeasurableSet (trapEvent k0) := by
  rw [trapEvent_eq_compl_iUnion]
  exact (MeasurableSet.iUnion fun n => measurableSet_exitSet k0 n).compl

lemma P_prob_exitUnion_le {k0 : ℕ} (hk0 : 2 ≤ k0) :
    P_prob (⋃ n : ℕ, exitSet k0 n) ≤ ENNReal.ofReal ((1 / r0) * ∑' k : ℕ, beta k0 k) := by
  have hmarkov : ∀ n : ℕ, P_prob (exitSet k0 n) ≤ ENNReal.ofReal ((1 / r0) * ∑' k : ℕ, beta k0 k) := by
    intro n
    have hm := mul_meas_ge_le_integral_of_nonneg (μ := P_prob)
      (Eventually.of_forall fun ω => L_lyap_nonneg (y_stopped k0 n ω))
      (integrable_L_lyap_stopped k0 n) r0
    have hle : r0 * P_prob.real (exitSet k0 n) ≤ ∑' k : ℕ, beta k0 k :=
      le_trans hm (integral_L_lyap_stopped_le_tsum_beta hk0 n)
    have hr0 : (0 : ℝ) < r0 := by unfold r0; norm_num
    have hreal : P_prob.real (exitSet k0 n) ≤ (1 / r0) * ∑' k : ℕ, beta k0 k := by
      have hdiv : P_prob.real (exitSet k0 n) ≤ (∑' k : ℕ, beta k0 k) / r0 :=
        (le_div_iff₀' hr0).2 hle
      have heq : (∑' k : ℕ, beta k0 k) / r0 = (1 / r0) * ∑' k : ℕ, beta k0 k := by ring
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top P_prob (exitSet k0 n))]
    exact ENNReal.ofReal_le_ofReal hreal
  have htend := tendsto_measure_iUnion_atTop (μ := P_prob) (exitSet_mono k0)
  exact le_of_tendsto htend (Eventually.of_forall hmarkov)

lemma P_prob_trapEvent_real_ge {k0 : ℕ} (hk0 : 2 ≤ k0) :
    1 - (1 / r0) * (∑' k : ℕ, beta k0 k) ≤ (P_prob (trapEvent k0)).toReal := by
  have hmeas : MeasurableSet (⋃ n : ℕ, exitSet k0 n) :=
    MeasurableSet.iUnion fun n => measurableSet_exitSet k0 n
  rw [trapEvent_eq_compl_iUnion, prob_compl_eq_one_sub hmeas]
  have hle := P_prob_exitUnion_le hk0
  have htop : P_prob (⋃ n : ℕ, exitSet k0 n) ≠ ⊤ := measure_ne_top _ _
  have hle1 : P_prob (⋃ n : ℕ, exitSet k0 n) ≤ 1 := prob_le_one
  rw [ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one]
  have htoReal : (P_prob (⋃ n : ℕ, exitSet k0 n)).toReal ≤ (1 / r0) * ∑' k : ℕ, beta k0 k := by
    have hnn : 0 ≤ (1 / r0) * ∑' k : ℕ, beta k0 k :=
      mul_nonneg (by unfold r0; norm_num) (tsum_nonneg (beta_nonneg k0))
    calc (P_prob (⋃ n : ℕ, exitSet k0 n)).toReal
        ≤ (ENNReal.ofReal ((1 / r0) * ∑' k : ℕ, beta k0 k)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = (1 / r0) * ∑' k : ℕ, beta k0 k := ENNReal.toReal_ofReal hnn
  linarith

-- Step 3: Nonnegative supermartingale S_k, Doob convergence, and Q_k -> Q_bar a.s. on trapEvent.

def betaTail (k0 k : ℕ) : ℝ := ∑' j : ℕ, beta k0 (k + j)

def S_proc (k0 k : ℕ) (ω : SampleSpace) : ℝ :=
  L_lyap (y_stopped k0 k ω) + betaTail k0 k

lemma betaTail_nonneg (k0 k : ℕ) : 0 ≤ betaTail k0 k :=
  tsum_nonneg fun j => beta_nonneg k0 (k + j)

lemma betaTail_eq_add_succ {k0 : ℕ} (hk0 : 2 ≤ k0) (k : ℕ) :
    betaTail k0 k = beta k0 k + betaTail k0 (k + 1) := by
  have hs : Summable fun j : ℕ => beta k0 (k + j) :=
    (summable_beta hk0).comp_injective (add_right_injective k)
  have h := hs.tsum_eq_zero_add
  simpa only [betaTail, add_zero, add_assoc, add_comm 1] using h

lemma tendsto_betaTail_zero {k0 : ℕ} (hk0 : 2 ≤ k0) :
    Tendsto (betaTail k0) atTop (𝓝 0) := by
  have hs := summable_beta hk0
  have hsum : Tendsto (fun k : ℕ => ∑ j ∈ Finset.range k, beta k0 j) atTop (𝓝 (∑' j : ℕ, beta k0 j)) :=
    hs.hasSum.tendsto_sum_nat
  have hrel : ∀ k : ℕ, betaTail k0 k = (∑' j : ℕ, beta k0 j) - ∑ j ∈ Finset.range k, beta k0 j := by
    intro k
    have hsplit := hs.sum_add_tsum_nat_add k
    have heq : (∑' j : ℕ, beta k0 (j + k)) = betaTail k0 k := by
      unfold betaTail; congr 1; ext j; rw [add_comm]
    rw [heq] at hsplit
    linarith
  rw [show betaTail k0 = fun k => (∑' j : ℕ, beta k0 j) - ∑ j ∈ Finset.range k, beta k0 j from funext hrel]
  simpa only [sub_self] using (tendsto_const_nhds (x := ∑' j : ℕ, beta k0 j)).sub hsum

lemma supermartingale_S_proc {k0 : ℕ} (hk0 : 2 ≤ k0) :
    Supermartingale (S_proc k0) epFiltration P_prob := by
  refine supermartingale_nat (fun k => (stronglyMeasurable_L_lyap_stopped k0 k).add stronglyMeasurable_const)
    (fun k => (integrable_L_lyap_stopped k0 k).add (integrable_const _)) fun k => ?_
  have hadd := condExp_add (integrable_L_lyap_stopped k0 (k + 1)) (integrable_const (betaTail k0 (k + 1)))
    (epFiltration k)
  have hconst : P_prob[fun _ : SampleSpace => betaTail k0 (k + 1) | epFiltration k] =
      fun _ => betaTail k0 (k + 1) := condExp_const (epFiltration.le k) _
  filter_upwards [hadd, condExp_L_lyap_stopped_step k0 k] with ω h1 h2
  have h1' : (P_prob[S_proc k0 (k + 1) | epFiltration k]) ω =
      (P_prob[fun ω => L_lyap (y_stopped k0 (k + 1) ω) | epFiltration k]) ω + betaTail k0 (k + 1) := by
    have hEq : S_proc k0 (k + 1) =
        (fun ω => L_lyap (y_stopped k0 (k + 1) ω)) + fun _ => betaTail k0 (k + 1) := rfl
    rw [hEq]
    have h1ω : (P_prob[(fun ω => L_lyap (y_stopped k0 (k + 1) ω)) +
        fun _ => betaTail k0 (k + 1) | epFiltration k]) ω =
        (P_prob[fun ω => L_lyap (y_stopped k0 (k + 1) ω) | epFiltration k]) ω +
        (P_prob[fun _ : SampleSpace => betaTail k0 (k + 1) | epFiltration k]) ω := h1
    rw [h1ω, hconst]
  rw [h1']
  have hdrift_nn : 0 ≤ (4 / 9 : ℝ) * eta k0 k *
      (if L_lyap (y_stopped k0 k ω) < r0 then L_lyap (y_stopped k0 k ω) else 0) := by
    apply mul_nonneg (mul_nonneg (by norm_num) (eta_nonneg k0 k))
    split_ifs <;> [exact L_lyap_nonneg _; exact le_rfl]
  have htail := betaTail_eq_add_succ hk0 k
  simp only [S_proc]
  linarith

lemma ae_tendsto_L_lyap_stopped {k0 : ℕ} (hk0 : 2 ≤ k0) :
    ∀ᵐ ω ∂P_prob, ∃ c : ℝ, Tendsto (fun k : ℕ => L_lyap (y_stopped k0 k ω)) atTop (𝓝 c) := by
  have hsub : Submartingale (-S_proc k0) epFiltration P_prob := (supermartingale_S_proc hk0).neg
  set R : ℝ≥0 := Real.toNNReal (2 * ∑' j : ℕ, beta k0 j)
  have hbdd : ∀ n : ℕ, eLpNorm ((-S_proc k0) n) 1 P_prob ≤ R := by
    intro n
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hsub.integrable n)]
    have hnorm : ∀ ω : SampleSpace, ‖(-S_proc k0) n ω‖ = S_proc k0 n ω := fun ω => by
      simp only [Pi.neg_apply, Real.norm_eq_abs, abs_neg]
      exact abs_of_nonneg (add_nonneg (L_lyap_nonneg _) (betaTail_nonneg k0 n))
    simp_rw [hnorm]
    have hint : ∫ ω, S_proc k0 n ω ∂P_prob ≤ 2 * ∑' j : ℕ, beta k0 j := by
      unfold S_proc
      rw [integral_add (integrable_L_lyap_stopped k0 n) (integrable_const _), integral_const,
        measureReal_univ_eq_one, one_smul]
      have h1 := integral_L_lyap_stopped_le_tsum_beta hk0 n
      have h2 : betaTail k0 n ≤ ∑' j : ℕ, beta k0 j := by
        have hs := summable_beta hk0
        have hsplit := hs.sum_add_tsum_nat_add n
        have heq : (∑' j : ℕ, beta k0 (j + n)) = betaTail k0 n := by
          unfold betaTail; congr 1; ext j; rw [add_comm]
        rw [heq] at hsplit
        have hfin_nn : 0 ≤ ∑ j ∈ Finset.range n, beta k0 j :=
          Finset.sum_nonneg fun j _ => beta_nonneg k0 j
        linarith
      linarith
    calc ENNReal.ofReal (∫ ω, S_proc k0 n ω ∂P_prob)
        ≤ ENNReal.ofReal (2 * ∑' j : ℕ, beta k0 j) := ENNReal.ofReal_le_ofReal hint
      _ = (R : ℝ≥0∞) := by simp [R, ENNReal.ofReal]
  have hconv := hsub.ae_tendsto_limitProcess hbdd
  filter_upwards [hconv] with ω hω
  refine ⟨-(epFiltration.limitProcess (-S_proc k0) P_prob ω), ?_⟩
  have hS : Tendsto (fun k : ℕ => S_proc k0 k ω) atTop
      (𝓝 (-(epFiltration.limitProcess (-S_proc k0) P_prob ω))) := by
    simpa only [Pi.neg_apply, neg_neg] using hω.neg
  have hL : Tendsto (fun k : ℕ => S_proc k0 k ω - betaTail k0 k) atTop
      (𝓝 (-(epFiltration.limitProcess (-S_proc k0) P_prob ω) - 0)) :=
    hS.sub (tendsto_betaTail_zero hk0)
  simpa only [S_proc, add_sub_cancel_right, sub_zero] using hL

lemma ae_summable_drift_on_trapEvent {k0 : ℕ} (hk0 : 2 ≤ k0) :
    ∀ᵐ ω ∂P_prob, ω ∈ trapEvent k0 →
      (∑' k : ℕ, ENNReal.ofReal (eta k0 k * L_lyap (y_proc k0 k ω))) < ⊤ := by
  let g : ℕ → SampleSpace → ℝ≥0∞ := fun k ω =>
    ENNReal.ofReal (eta k0 k * if L_lyap (y_stopped k0 k ω) < r0 then L_lyap (y_stopped k0 k ω) else 0)
  have hg_meas : ∀ k, Measurable (g k) := fun k => by
    have hm := ((stronglyMeasurable_L_lyap_stopped k0 k).mono (epFiltration.le k)).measurable
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Measurable.ite (measurableSet_lt hm measurable_const) hm measurable_const))
  have hsum_lint : (∑' k : ℕ, ∫⁻ ω, g k ω ∂P_prob) ≤ ENNReal.ofReal ((9 / 4 : ℝ) * ∑' k : ℕ, beta k0 k) := by
    have hfin : ∀ n : ℕ,
        (∑ k ∈ Finset.range n, ∫⁻ ω, g k ω ∂P_prob) ≤
          ENNReal.ofReal ((9 / 4 : ℝ) * ∑' k : ℕ, beta k0 k) := by
      intro n
      have hterm : ∀ k : ℕ,
          ∫⁻ ω, g k ω ∂P_prob = ENNReal.ofReal (eta k0 k *
            ∫ ω, (if L_lyap (y_stopped k0 k ω) < r0 then L_lyap (y_stopped k0 k ω) else 0) ∂P_prob) := by
        intro k
        have hint : Integrable (fun ω : SampleSpace =>
            eta k0 k * if L_lyap (y_stopped k0 k ω) < r0 then L_lyap (y_stopped k0 k ω) else 0) P_prob :=
          (integrable_active_drift k0 k).const_mul (eta k0 k)
        have hnn : ∀ ω, 0 ≤ eta k0 k * if L_lyap (y_stopped k0 k ω) < r0 then L_lyap (y_stopped k0 k ω) else 0 :=
          fun ω => mul_nonneg (eta_nonneg k0 k) (by split_ifs <;> [exact L_lyap_nonneg _; exact le_rfl])
        rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn), integral_const_mul]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (eta_nonneg k0 k)
        (integral_nonneg fun ω => by split_ifs <;> [exact L_lyap_nonneg _; exact le_rfl]))]
      apply ENNReal.ofReal_le_ofReal
      have ht := integral_L_lyap_stopped_telescope k0 n
      have hL_nn : 0 ≤ ∫ ω, L_lyap (y_stopped k0 n ω) ∂P_prob :=
        integral_nonneg fun ω => L_lyap_nonneg _
      have hbeta_le : (∑ k ∈ Finset.range n, beta k0 k) ≤ ∑' k : ℕ, beta k0 k :=
        (summable_beta hk0).sum_le_tsum (Finset.range n) (fun k _ => beta_nonneg k0 k)
      linarith
    exact ENNReal.tsum_le_of_sum_range_le hfin
  have hlint_lt : (∫⁻ ω, (∑' k : ℕ, g k ω) ∂P_prob) < ⊤ := by
    rw [lintegral_tsum (fun k => (hg_meas k).aemeasurable)]
    exact lt_of_le_of_lt hsum_lint ENNReal.ofReal_lt_top
  have hae : ∀ᵐ ω ∂P_prob, (∑' k : ℕ, g k ω) < ⊤ :=
    ae_lt_top (Measurable.ennreal_tsum hg_meas) (ne_of_lt hlint_lt)
  filter_upwards [hae] with ω hω htrap
  have hcongr : ∀ k : ℕ, g k ω = ENNReal.ofReal (eta k0 k * L_lyap (y_proc k0 k ω)) := by
    intro k
    have hlt : L_lyap (y_stopped k0 k ω) < r0 :=
      (y_stopped_lt_iff k0 k ω).2 (fun j _ => htrap j)
    have heq : y_stopped k0 k ω = y_proc k0 k ω := (y_stopped_lt_imp k0 k ω hlt).1
    simp only [g, heq, if_pos (htrap k)]
  simpa only [hcongr] using hω

lemma tendsto_zero_of_L_lyap_tendsto_zero {u : ℕ → (Fin 4 → ℝ)}
    (hΩ : ∀ k, u k ∈ Omega) (hL : Tendsto (fun k => L_lyap (u k)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  have hh_sq : Tendsto (fun k => sqNorm3 (hCoord (u k))) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => sqNorm3_nonneg _) (fun k => ?_)
      (by simpa only [mul_zero] using hL.const_mul (4 : ℝ))
    have hlo := Omega_L_lower_bound (hΩ k)
    have ht_nn : 0 ≤ M_lyap * (tCoord (u k)) ^ 2 := by unfold M_lyap; positivity
    linarith
  have ht_sq : Tendsto (fun k => (tCoord (u k)) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => sq_nonneg _) (fun k => ?_)
      (by simpa only [mul_zero] using hL.const_mul (1 / M_lyap))
    have hlo := Omega_L_lower_bound (hΩ k)
    have hh_nn : 0 ≤ (1 / 4 : ℝ) * sqNorm3 (hCoord (u k)) := by
      exact mul_nonneg (by norm_num) (sqNorm3_nonneg _)
    unfold M_lyap at hlo ⊢
    linarith
  have ht : Tendsto (fun k => tCoord (u k)) atTop (𝓝 0) := by
    have habs : Tendsto (fun k => |tCoord (u k)|) atTop (𝓝 0) := by
      have hsq : Tendsto (fun k => Real.sqrt ((tCoord (u k)) ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp ht_sq
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsq
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  have hh_coord : ∀ i : Fin 3, Tendsto (fun k => hCoord (u k) i) atTop (𝓝 0) := fun i => by
    have habs : Tendsto (fun k => |hCoord (u k) i|) atTop (𝓝 0) := by
      have hnorm : Tendsto (fun k => norm3 (hCoord (u k))) atTop (𝓝 0) := by
        have hsq : Tendsto (fun k => Real.sqrt (sqNorm3 (hCoord (u k)))) atTop (𝓝 (Real.sqrt 0)) :=
          (Real.continuous_sqrt.tendsto 0).comp hh_sq
        simpa only [norm3, Real.sqrt_zero] using hsq
      exact squeeze_zero (fun k => abs_nonneg _) (fun k => abs_apply_le_norm3 _ i) hnorm
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  rw [tendsto_pi_nhds]
  intro x
  have hdec : ∀ k, u k x = embed3 (hCoord (u k)) x + tCoord (u k) * v0 x := fun k => by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congr_fun (y_decomp (u k)) x
  simp_rw [hdec]
  have hembed : Tendsto (fun k => embed3 (hCoord (u k)) x) atTop (𝓝 0) := by
    fin_cases x
    · exact hh_coord 0
    · exact hh_coord 0
    · exact hh_coord 1
    · exact hh_coord 2
  have hv : Tendsto (fun k => tCoord (u k) * v0 x) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht.mul_const (v0 x)
  simpa only [Pi.zero_apply, add_zero] using hembed.add hv

theorem ae_tendsto_Q_bar_on_trapEvent {k0 : ℕ} (hk0 : 2 ≤ k0) :
    ∀ᵐ ω ∂P_prob, ω ∈ trapEvent k0 →
      Tendsto (fun k : ℕ => Q_proc k0 k ω) atTop (𝓝 Q_bar) := by
  filter_upwards [ae_tendsto_L_lyap_stopped hk0, ae_summable_drift_on_trapEvent hk0] with ω hLconv hsum htrap
  obtain ⟨c, hc⟩ := hLconv
  have hLy_eq : ∀ k : ℕ, L_lyap (y_stopped k0 k ω) = L_lyap (y_proc k0 k ω) := fun k => by
    have hlt : L_lyap (y_stopped k0 k ω) < r0 := (y_stopped_lt_iff k0 k ω).2 (fun j _ => htrap j)
    rw [(y_stopped_lt_imp k0 k ω hlt).1]
  simp_rw [hLy_eq] at hc
  have hc_nn : 0 ≤ c := ge_of_tendsto' hc (fun k => L_lyap_nonneg _)
  have hc_zero : c = 0 := by
    by_contra hne
    have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hne)
    have hev : ∀ᶠ k in atTop, c / 2 < L_lyap (y_proc k0 k ω) :=
      hc.eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    have hfin : (∑' k : ℕ, ENNReal.ofReal (eta k0 k * L_lyap (y_proc k0 k ω))) < ⊤ := hsum htrap
    set B : ℝ := (∑' k : ℕ, ENNReal.ofReal (eta k0 k * L_lyap (y_proc k0 k ω))).toReal
    have hsum_le : ∀ n : ℕ, (∑ k ∈ Finset.range n, eta k0 (N + k)) ≤ (2 / c) * B := by
      intro n
      have h1 : (∑ k ∈ Finset.range n, ENNReal.ofReal (eta k0 (N + k) * (c / 2))) ≤
          ∑' k : ℕ, ENNReal.ofReal (eta k0 k * L_lyap (y_proc k0 k ω)) := by
        calc ∑ k ∈ Finset.range n, ENNReal.ofReal (eta k0 (N + k) * (c / 2))
            ≤ ∑ k ∈ Finset.range n, ENNReal.ofReal (eta k0 (N + k) * L_lyap (y_proc k0 (N + k) ω)) := by
              refine Finset.sum_le_sum fun k _ => ENNReal.ofReal_le_ofReal ?_
              exact mul_le_mul_of_nonneg_left (le_of_lt (hN (N + k) (Nat.le_add_right N k))) (eta_nonneg k0 _)
          _ = ∑ k ∈ (Finset.range n).image (fun k => N + k),
                ENNReal.ofReal (eta k0 k * L_lyap (y_proc k0 k ω)) := by
              rw [Finset.sum_image]
              intro a _ b _ h; dsimp only at h; omega
          _ ≤ ∑' k : ℕ, ENNReal.ofReal (eta k0 k * L_lyap (y_proc k0 k ω)) :=
              ENNReal.sum_le_tsum _
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (eta_nonneg k0 _) (by linarith)),
        ← Finset.sum_mul] at h1
      have h2 := ENNReal.toReal_mono (ne_of_lt hfin) h1
      rw [ENNReal.toReal_ofReal (mul_nonneg (Finset.sum_nonneg fun k _ => eta_nonneg k0 _) (by linarith))] at h2
      have : (∑ k ∈ Finset.range n, eta k0 (N + k)) * (c / 2) ≤ B := h2
      have hinv : 0 < 2 / c := by positivity
      have hmul := mul_le_mul_of_nonneg_left this (le_of_lt hinv)
      have hcancel : (2 / c) * ((∑ k ∈ Finset.range n, eta k0 (N + k)) * (c / 2)) =
          ∑ k ∈ Finset.range n, eta k0 (N + k) := by field_simp
      linarith
    have hdiv := tendsto_sum_eta_atTop (N + k0)
    have hshift_eq : ∀ n : ℕ, (∑ k ∈ Finset.range n, eta k0 (N + k)) =
        ∑ k ∈ Finset.range n, eta (N + k0) k := fun n =>
      Finset.sum_congr rfl fun k _ => by unfold eta; congr 2; omega
    obtain ⟨n, hn⟩ := Filter.tendsto_atTop_atTop.1 hdiv ((2 / c) * B + 1)
    have hgt := hn n le_rfl
    rw [← hshift_eq n] at hgt
    linarith [hsum_le n]
  rw [hc_zero] at hc
  have hy_zero : Tendsto (fun k : ℕ => y_proc k0 k ω) atTop (𝓝 0) :=
    tendsto_zero_of_L_lyap_tendsto_zero (fun k => le_of_lt (htrap k)) hc
  have hQ_eq : (fun k : ℕ => Q_proc k0 k ω) = fun k => Q_bar + y_proc k0 k ω := by
    ext k x; simp [y_proc]
  rw [hQ_eq]
  simpa only [add_zero] using tendsto_const_nhds.add hy_zero

-- Section 21: Final Disproof Theorems (Theorem 1(3) for k0 = 10^20 and general eps in (0, 1))

def convQbarEvent (k0 : ℕ) : Set SampleSpace :=
  {ω | (∀ k : ℕ, supNorm (Q_proc k0 k ω - Q_bar) ≤ 1 / 100) ∧
    Tendsto (fun k : ℕ => Q_proc k0 k ω) atTop (𝓝 Q_bar)}

def convQstarEvent (k0 : ℕ) : Set SampleSpace :=
  {ω | Tendsto (fun k : ℕ => Q_proc k0 k ω) atTop (𝓝 Q_star)}

lemma trapEvent_dist_Q_star_gt_31 {k0 : ℕ} {ω : SampleSpace} (hω : ω ∈ trapEvent k0) (k : ℕ) :
    (31 : ℝ) < supNorm (Q_proc k0 k ω - Q_star) := by
  have hyΩ : y_proc k0 k ω ∈ Omega := le_of_lt (hω k)
  have hQeq : Q_proc k0 k ω = Q_bar + y_proc k0 k ω := by ext x; simp [y_proc]
  rw [hQeq]
  exact Omega_dist_Q_star_gt_31 hyΩ

lemma trapEvent_not_conv_Q_star {k0 : ℕ} {ω : SampleSpace} (hω : ω ∈ trapEvent k0) :
    ω ∉ convQstarEvent k0 := by
  intro hconv
  have h2 : Tendsto (fun k : ℕ => Q_proc k0 k ω 2) atTop (𝓝 (Q_star 2)) :=
    (tendsto_pi_nhds.1 hconv) 2
  have hball : ∀ᶠ k in atTop, |Q_proc k0 k ω 2 - Q_star 2| < 1 := by
    have hsub : Tendsto (fun k : ℕ => Q_proc k0 k ω 2 - Q_star 2) atTop (𝓝 0) := by
      simpa only [sub_self] using h2.sub (tendsto_const_nhds (x := Q_star 2))
    exact ((tendsto_zero_iff_abs_tendsto_zero _).1 hsub).eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨k, hk⟩ := hball.exists
  have hsup := Omega_supNorm_lt_one_hundredth (le_of_lt (hω k))
  have hy2 : |y_proc k0 k ω 2| < 1 / 100 := lt_of_le_of_lt (abs_le_supNorm _ 2) hsup
  have hval : Q_proc k0 k ω 2 - Q_star 2 = y_proc k0 k ω 2 - 590 / 19 := by
    simp only [y_proc, Pi.sub_apply, Q_bar, Q_star]; ring
  rw [hval] at hk
  rw [abs_lt] at hy2 hk
  linarith

lemma P_prob_convQbar_ge_trapEvent {k0 : ℕ} (hk0 : 2 ≤ k0) :
    P_prob (trapEvent k0) ≤ P_prob (convQbarEvent k0) := by
  have hae : ∀ᵐ ω ∂P_prob, ω ∈ trapEvent k0 → ω ∈ convQbarEvent k0 := by
    filter_upwards [ae_tendsto_Q_bar_on_trapEvent hk0] with ω hconv htrap
    refine ⟨fun k => le_of_lt (Omega_supNorm_lt_one_hundredth (le_of_lt (htrap k))), hconv htrap⟩
  exact measure_mono_ae hae

lemma P_prob_convQstar_le_compl_trapEvent (k0 : ℕ) :
    P_prob (convQstarEvent k0) ≤ P_prob (trapEvent k0)ᶜ :=
  measure_mono fun _ hconv htrap => trapEvent_not_conv_Q_star htrap hconv

theorem main_disproof_concrete :
    (4 / 5 : ℝ) < (P_prob (convQbarEvent (10 ^ 20))).toReal ∧
    (P_prob (convQstarEvent (10 ^ 20))).toReal < 1 / 5 ∧
    ¬ ∀ᵐ ω ∂P_prob, Tendsto (fun k : ℕ => Q_proc (10 ^ 20) k ω) atTop (𝓝 Q_star) := by
  have hk2 : 2 ≤ 10 ^ 20 := by norm_num
  have hratio : (1 / r0) * (∑' k : ℕ, beta (10 ^ 20) k) < 1 / 5 :=
    beta_ratio_lt_one_fifth le_rfl
  have htrap_ge := P_prob_trapEvent_real_ge hk2
  have hbar_ge : (P_prob (trapEvent (10 ^ 20))).toReal ≤ (P_prob (convQbarEvent (10 ^ 20))).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (P_prob_convQbar_ge_trapEvent hk2)
  have hbar_gt : (4 / 5 : ℝ) < (P_prob (convQbarEvent (10 ^ 20))).toReal := by
    have h1 : (4 / 5 : ℝ) < 1 - (1 / r0) * (∑' k : ℕ, beta (10 ^ 20) k) := by linarith
    exact lt_of_lt_of_le h1 (le_trans htrap_ge hbar_ge)
  have hstar_le : (P_prob (convQstarEvent (10 ^ 20))).toReal < 1 / 5 := by
    have h1 : P_prob (convQstarEvent (10 ^ 20)) ≤ ENNReal.ofReal ((1 / r0) * ∑' k : ℕ, beta (10 ^ 20) k) := by
      calc P_prob (convQstarEvent (10 ^ 20))
          ≤ P_prob (trapEvent (10 ^ 20))ᶜ := P_prob_convQstar_le_compl_trapEvent (10 ^ 20)
        _ = P_prob (⋃ n : ℕ, exitSet (10 ^ 20) n) := by rw [trapEvent_eq_compl_iUnion, compl_compl]
        _ ≤ ENNReal.ofReal ((1 / r0) * ∑' k : ℕ, beta (10 ^ 20) k) := P_prob_exitUnion_le hk2
    have hnn : 0 ≤ (1 / r0) * ∑' k : ℕ, beta (10 ^ 20) k :=
      mul_nonneg (by unfold r0; norm_num) (tsum_nonneg (beta_nonneg (10 ^ 20)))
    calc (P_prob (convQstarEvent (10 ^ 20))).toReal
        ≤ (ENNReal.ofReal ((1 / r0) * ∑' k : ℕ, beta (10 ^ 20) k)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      _ = (1 / r0) * ∑' k : ℕ, beta (10 ^ 20) k := ENNReal.toReal_ofReal hnn
      _ < 1 / 5 := hratio
  refine ⟨hbar_gt, hstar_le, ?_⟩
  intro hae
  have hzero : P_prob (convQstarEvent (10 ^ 20))ᶜ = 0 := hae
  have hmeas_star : P_prob (convQstarEvent (10 ^ 20)) = 1 := by
    have hle : P_prob Set.univ ≤ P_prob (convQstarEvent (10 ^ 20)) + P_prob (convQstarEvent (10 ^ 20))ᶜ := by
      have : (Set.univ : Set SampleSpace) ⊆ convQstarEvent (10 ^ 20) ∪ (convQstarEvent (10 ^ 20))ᶜ := by
        intro ω _; exact em _
      exact le_trans (measure_mono this) (measure_union_le _ _)
    rw [measure_univ, hzero, add_zero] at hle
    exact le_antisymm prob_le_one hle
  rw [hmeas_star, ENNReal.toReal_one] at hstar_le
  linarith

theorem main_disproof_general_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {k0 : ℕ}
    (hk0 : (10 ^ 20 : ℝ) / ε ≤ (k0 : ℝ)) :
    1 - ε ≤ (P_prob (convQbarEvent k0)).toReal ∧
    (P_prob (convQstarEvent k0)).toReal ≤ ε ∧
    ¬ ∀ᵐ ω ∂P_prob, Tendsto (fun k : ℕ => Q_proc k0 k ω) atTop (𝓝 Q_star) := by
  have hk2 : 2 ≤ k0 := by
    have h1 : (10 ^ 20 : ℝ) < (10 ^ 20 : ℝ) / ε := by rw [lt_div_iff₀ hε0]; nlinarith
    have h2 : (2 : ℝ) < (k0 : ℝ) := by linarith
    exact_mod_cast le_of_lt h2
  have hratio : (1 / r0) * (∑' k : ℕ, beta k0 k) < ε := beta_ratio_lt_eps hε0 hε1 hk0
  have htrap_ge := P_prob_trapEvent_real_ge hk2
  have hbar_ge : (P_prob (trapEvent k0)).toReal ≤ (P_prob (convQbarEvent k0)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (P_prob_convQbar_ge_trapEvent hk2)
  have hstar_lt : (P_prob (convQstarEvent k0)).toReal < ε := by
    have h1 : P_prob (convQstarEvent k0) ≤ ENNReal.ofReal ((1 / r0) * ∑' k : ℕ, beta k0 k) := by
      calc P_prob (convQstarEvent k0)
          ≤ P_prob (trapEvent k0)ᶜ := P_prob_convQstar_le_compl_trapEvent k0
        _ = P_prob (⋃ n : ℕ, exitSet k0 n) := by rw [trapEvent_eq_compl_iUnion, compl_compl]
        _ ≤ ENNReal.ofReal ((1 / r0) * ∑' k : ℕ, beta k0 k) := P_prob_exitUnion_le hk2
    have hnn : 0 ≤ (1 / r0) * ∑' k : ℕ, beta k0 k :=
      mul_nonneg (by unfold r0; norm_num) (tsum_nonneg (beta_nonneg k0))
    calc (P_prob (convQstarEvent k0)).toReal
        ≤ (ENNReal.ofReal ((1 / r0) * ∑' k : ℕ, beta k0 k)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      _ = (1 / r0) * ∑' k : ℕ, beta k0 k := ENNReal.toReal_ofReal hnn
      _ < ε := hratio
  refine ⟨by linarith, le_of_lt hstar_lt, ?_⟩
  intro hae
  have hzero : P_prob (convQstarEvent k0)ᶜ = 0 := hae
  have hmeas_star : P_prob (convQstarEvent k0) = 1 := by
    have hle : P_prob Set.univ ≤ P_prob (convQstarEvent k0) + P_prob (convQstarEvent k0)ᶜ := by
      have : (Set.univ : Set SampleSpace) ⊆ convQstarEvent k0 ∪ (convQstarEvent k0)ᶜ := by
        intro ω _; exact em _
      exact le_trans (measure_mono this) (measure_union_le _ _)
    rw [measure_univ, hzero, add_zero] at hle
    exact le_antisymm prob_le_one hle
  rw [hmeas_star, ENNReal.toReal_one] at hstar_lt
  linarith

end
end ProbabilityAndMain

end FrontierRL.RetraceCommutation442

section CertificateSection
open scoped BigOperators Topology ProbabilityTheory
open MeasureTheory Filter

namespace FrontierRL.RetraceCommutation442.Certificate

-- Target 1: Optimal Q*, separation from Q_bar, policy validity, and global non-commutation (Lemma 1).
def optimalAndNoncommutation : Prop :=
  T_star Q_star = Q_star ∧
  (∀ Q : Fin 4 → ℝ, T_star Q = Q → Q = Q_star) ∧
  supNorm (Q_bar - Q_star) = 590 / 19 ∧
  (∀ Q : Fin 4 → ℝ,
    (361 / 1200 : ℝ) ≤
      matSupNorm
        (P_mat (greedyPol Q) * P_mat (minPol (greedyPol Q) (behavPol Q)) -
          P_mat (minPol (greedyPol Q) (behavPol Q)) * P_mat (greedyPol Q))) ∧
  (∀ Q : Fin 4 → ℝ,
    IsPolicy (behavPol Q) ∧ IsPolicy (greedyPol Q) ∧ IsGreedy (greedyPol Q) Q) ∧
  (∀ (i : Fin 2) (x : Fin 4), (1880 / 1791 : ℝ) ≤ N_vec i x) ∧
  (∀ (i : Fin 2) (s a : Fin 2), (1 / 9 : ℝ) ≤ muPol i s a)

theorem checkedOptimalAndNoncommutation : optimalAndNoncommutation :=
  ⟨T_star_Q_star,
   Q_star_unique,
   dist_Q_bar_Q_star,
   noncommutation_global,
   fun Q => ⟨muPol_isPolicy (modeOf Q), greedyPol_isPolicy Q, greedyPol_isGreedy Q⟩,
   N_vec_ge,
   muPol_ge_one_ninth⟩

-- Target 2: Exact finite episodic MDP law, sampled every-visit Retrace update, and all five hypotheses (Lemma 2).
def episodeModelAndHypotheses : Prop :=
  (∀ (m : Fin 2) (n : ℕ) (sa : Fin (n + 1) → Fin 4),
    (epMeasure {ξ : EpNoise | epLen ξ = n + 1 ∧ ∀ t : Fin (n + 1), trajSA m ξ.1 ξ.2.2 t.1 = sa t}).toReal =
      geomWeight n * mdpStepPrefixProb m n sa) ∧
  (∀ (k0 k : ℕ) (ω : SampleSpace) (x : Fin 4),
    Q_proc k0 (k + 1) ω x =
      Q_proc k0 k ω x + alpha_proc k0 k ω x * Delta_ep (Q_proc k0 k ω) (ω k) x) ∧
  (∀ (Q₁ Q₂ : Fin 4 → ℝ) (x : Fin 4),
    T_pi (greedyPol Q₁) Q₂ x ≤ T_pi (greedyPol Q₂) Q₂ x) ∧
  (∀ Q : Fin 4 → ℝ, IsGreedy (greedyPol Q) Q) ∧
  (∀ (k0 k : ℕ) (x : Fin 4),
    ∀ᵐ ω ∂P_prob, (1880 / 1791 : ℝ) ≤
      P_prob[fun ω : SampleSpace => visitCount (modeOf (Q_proc k0 k ω)) (ω k) x | epFiltration k] ω) ∧
  (∀ k : ℕ,
    P_prob[fun ω : SampleSpace => (epLen (ω k) : ℝ) ^ 2 | epFiltration k] =ᵐ[P_prob] fun _ => (780 : ℝ)) ∧
  ((∫ ξ : EpNoise, (epLen ξ : ℝ) ∂epMeasure = 20) ∧
    (∫ ξ : EpNoise, (epLen ξ : ℝ) ^ 2 ∂epMeasure = 780) ∧
    (∫ ξ : EpNoise, (epLen ξ : ℝ) ^ 3 ∂epMeasure = 45620) ∧
    (∫ ξ : EpNoise, (epLen ξ : ℝ) ^ 4 ∂epMeasure = 3557580)) ∧
  (∀ k0 : ℕ, 2 ≤ k0 →
    (∀ (k : ℕ) (x : Fin 4),
      StronglyMeasurable[epFiltration k] (fun ω : SampleSpace => alpha_proc k0 k ω x) ∧
      ∀ ω : SampleSpace, (1 / 10 : ℝ) * eta k0 k ≤ alpha_proc k0 k ω x ∧ alpha_proc k0 k ω x ≤ 13 * eta k0 k) ∧
    (∀ (x : Fin 4) (ω : SampleSpace),
      Summable fun k : ℕ => (alpha_proc k0 k ω x) ^ 2 * visitInd (modeOf (Q_proc k0 k ω)) (ω k) x) ∧
    (∀ x : Fin 4, ∀ᵐ ω ∂P_prob,
      Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
        alpha_proc k0 k ω x * visitInd (modeOf (Q_proc k0 k ω)) (ω k) x) atTop atTop))

theorem checkedEpisodeModelAndHypotheses : episodeModelAndHypotheses :=
  ⟨episode_law_exact,
   Q_proc_update_coord,
   increasing_greediness,
   greedyPol_isGreedy,
   condExp_visitCount_ge,
   condExp_epLen_sq,
   ⟨epMeasure_moment_1, epMeasure_moment_2, epMeasure_moment_3, epMeasure_moment_4⟩,
   fun _ hk0 =>
     ⟨fun k x => ⟨stronglyMeasurable_alpha_proc _ k x, fun ω => alpha_proc_bounds _ k ω x⟩,
      robbins_monro_sq_summable hk0,
      robbins_monro_diverges hk0⟩⟩

-- Target 3: Unconditional L1 integrability, conditional drift, LDL^T coercivity, Lyapunov drift, and remainder/pathwise bounds (Lemmas 3-5).
def conditionalDriftAndLyapunov : Prop :=
  (∀ (k0 k : ℕ) (x : Fin 4),
    Integrable (fun ω : SampleSpace => Z_ep (Q_proc k0 k ω) (ω k) x) P_prob) ∧
  (∀ (k0 k : ℕ) (x : Fin 4),
    P_prob[fun ω : SampleSpace => Z_ep (Q_proc k0 k ω) (ω k) x | epFiltration k] =ᵐ[P_prob]
      fun ω : SampleSpace => ∫ ξ, Z_ep (Q_proc k0 k ω) ξ x ∂epMeasure) ∧
  (∀ (Q : Fin 4 → ℝ), Q 2 ≥ Q 3 → ∀ x : Fin 4,
    ∫ ξ : EpNoise, Z_ep Q ξ x ∂epMeasure = f_drift (modeOf Q) Q x) ∧
  (∀ h : Fin 3 → ℝ, 2 * dot3 h (A_slide.mulVec h) ≤ -(7 / 5 : ℝ) * sqNorm3 h) ∧
  (∀ y : Fin 4 → ℝ, y ∈ Omega →
    supNorm y < 1 / 100 ∧
    (31 : ℝ) < supNorm ((Q_bar + y) - Q_star) ∧
    (Q_bar + y) 2 ≥ (Q_bar + y) 3 ∧
    dot4 (gradL y) (f_drift (modeOf (Q_bar + y)) (Q_bar + y)) ≤ -(4 / 9 : ℝ) * L_lyap y) ∧
  (∀ y Δ : Fin 4 → ℝ, L_lyap (y + Δ) - L_lyap y = dot4 (gradL y) Δ + R2 y Δ) ∧
  (∀ y : Fin 4 → ℝ, y ∈ Omega → ∀ Δ : Fin 4 → ℝ,
    |R2 y Δ| ≤ 375 * sqNorm4 Δ + 884 * (norm4 Δ) ^ 3 + 1156 * (sqNorm4 Δ) ^ 2) ∧
  (∀ Q : Fin 4 → ℝ, supNorm Q ≤ 11 → ∀ ξ : EpNoise,
    norm4 (Z_ep Q ξ) ≤ 8000 * (epLen ξ : ℝ))

theorem checkedConditionalDriftAndLyapunov : conditionalDriftAndLyapunov :=
  ⟨integrable_Z_proc,
   condExp_Z_proc,
   fun _ h23 => integral_Z_ep_of_Q2_ge_Q3 h23,
   A_slide_coercive,
   fun _ hy =>
     ⟨Omega_supNorm_lt_one_hundredth hy,
      Omega_dist_Q_star_gt_31 hy,
      Omega_Q2_ge_Q3 hy,
      Lyapunov_negative_drift_L hy⟩,
   L_lyap_increment,
   fun _ hy => R2_bound hy,
   fun _ hQ => norm4_Z_ep_le_8000 hQ⟩

-- Target 4: Stopped supermartingale, Markov trapping lower bound, and Doob a.s. convergence on the trapped event.
def stoppedSupermartingaleTrapping : Prop :=
  ∀ k0 : ℕ, 2 ≤ k0 →
    Supermartingale (S_proc k0) epFiltration P_prob ∧
    1 - (1 / r0) * (∑' k : ℕ, beta k0 k) ≤ (P_prob (trapEvent k0)).toReal ∧
    (∀ᵐ ω ∂P_prob, ω ∈ trapEvent k0 →
      Tendsto (fun k : ℕ => Q_proc k0 k ω) atTop (𝓝 Q_bar)) ∧
    (∀ ω ∈ trapEvent k0, ∀ k : ℕ, (31 : ℝ) < supNorm (Q_proc k0 k ω - Q_star))

theorem checkedStoppedSupermartingaleTrapping : stoppedSupermartingaleTrapping :=
  fun _ hk0 =>
    ⟨supermartingale_S_proc hk0,
     P_prob_trapEvent_real_ge hk0,
     ae_tendsto_Q_bar_on_trapEvent hk0,
     fun _ hω => trapEvent_dist_Q_star_gt_31 hω⟩

-- Target 5: Concrete disproof at k0 = 10^20 (Theorem 1(3) with probability > 4/5).
def mainDisproofConcrete : Prop :=
  (4 / 5 : ℝ) < (P_prob (convQbarEvent (10 ^ 20))).toReal ∧
  (P_prob (convQstarEvent (10 ^ 20))).toReal < 1 / 5 ∧
  ¬ ∀ᵐ ω ∂P_prob, Tendsto (fun k : ℕ => Q_proc (10 ^ 20) k ω) atTop (𝓝 Q_star)

theorem checkedMainDisproofConcrete : mainDisproofConcrete :=
  main_disproof_concrete

-- Target 6: Full disproof for arbitrary error tolerance eps in (0, 1) (Theorem 1).
def mainDisproofArbitraryProbability : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ k0 : ℕ,
      2 ≤ k0 ∧
      (∀ ω : SampleSpace, Q_proc k0 0 ω = Q_bar) ∧
      (∀ (k : ℕ) (x : Fin 4),
        StronglyMeasurable[epFiltration k] (fun ω : SampleSpace => alpha_proc k0 k ω x) ∧
        ∀ ω : SampleSpace, 0 ≤ alpha_proc k0 k ω x) ∧
      (∀ (x : Fin 4) (ω : SampleSpace),
        Summable fun k : ℕ => (alpha_proc k0 k ω x) ^ 2 * visitInd (modeOf (Q_proc k0 k ω)) (ω k) x) ∧
      (∀ x : Fin 4, ∀ᵐ ω ∂P_prob,
        Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
          alpha_proc k0 k ω x * visitInd (modeOf (Q_proc k0 k ω)) (ω k) x) atTop atTop) ∧
      1 - ε ≤ (P_prob (convQbarEvent k0)).toReal ∧
      (P_prob (convQstarEvent k0)).toReal ≤ ε ∧
      ¬ ∀ᵐ ω ∂P_prob, Tendsto (fun k : ℕ => Q_proc k0 k ω) atTop (𝓝 Q_star)

theorem checkedMainDisproofArbitraryProbability : mainDisproofArbitraryProbability := by
  intro ε hε0 hε1
  let k0 : ℕ := Nat.ceil ((10 ^ 20 : ℝ) / ε)
  have hceil : (10 ^ 20 : ℝ) / ε ≤ (k0 : ℝ) := Nat.le_ceil _
  have hk2 : 2 ≤ k0 := by
    have h1 : (10 ^ 20 : ℝ) < (10 ^ 20 : ℝ) / ε := by rw [lt_div_iff₀ hε0]; nlinarith
    have h2 : (2 : ℝ) < (k0 : ℝ) := by linarith
    exact_mod_cast le_of_lt h2
  obtain ⟨hbar, hstar, hnot⟩ := main_disproof_general_eps hε0 hε1 hceil
  refine ⟨k0, hk2, fun _ => rfl, ?_, robbins_monro_sq_summable hk2, robbins_monro_diverges hk2,
    hbar, hstar, hnot⟩
  intro k x
  refine ⟨stronglyMeasurable_alpha_proc k0 k x, fun ω => ?_⟩
  exact le_trans (mul_nonneg (by norm_num) (eta_nonneg k0 k)) (alpha_proc_bounds k0 k ω x).1

end FrontierRL.RetraceCommutation442.Certificate
end CertificateSection

-- Public target comparisons and axiom reports.
example : FrontierRL.RetraceCommutation442.Certificate.optimalAndNoncommutation := FrontierRL.RetraceCommutation442.Certificate.checkedOptimalAndNoncommutation
#print axioms FrontierRL.RetraceCommutation442.Certificate.checkedOptimalAndNoncommutation
example : FrontierRL.RetraceCommutation442.Certificate.episodeModelAndHypotheses := FrontierRL.RetraceCommutation442.Certificate.checkedEpisodeModelAndHypotheses
#print axioms FrontierRL.RetraceCommutation442.Certificate.checkedEpisodeModelAndHypotheses
example : FrontierRL.RetraceCommutation442.Certificate.conditionalDriftAndLyapunov := FrontierRL.RetraceCommutation442.Certificate.checkedConditionalDriftAndLyapunov
#print axioms FrontierRL.RetraceCommutation442.Certificate.checkedConditionalDriftAndLyapunov
example : FrontierRL.RetraceCommutation442.Certificate.stoppedSupermartingaleTrapping := FrontierRL.RetraceCommutation442.Certificate.checkedStoppedSupermartingaleTrapping
#print axioms FrontierRL.RetraceCommutation442.Certificate.checkedStoppedSupermartingaleTrapping
example : FrontierRL.RetraceCommutation442.Certificate.mainDisproofConcrete := FrontierRL.RetraceCommutation442.Certificate.checkedMainDisproofConcrete
#print axioms FrontierRL.RetraceCommutation442.Certificate.checkedMainDisproofConcrete
example : FrontierRL.RetraceCommutation442.Certificate.mainDisproofArbitraryProbability := FrontierRL.RetraceCommutation442.Certificate.checkedMainDisproofArbitraryProbability
#print axioms FrontierRL.RetraceCommutation442.Certificate.checkedMainDisproofArbitraryProbability

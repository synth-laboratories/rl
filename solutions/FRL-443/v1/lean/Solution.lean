import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

set_option autoImplicit false

namespace FrontierRL.RegularizedPI443

noncomputable section

-- Section 1: General finite discounted MDP and KL-regularized policy iteration.

structure FiniteMDP (S A : Type*) [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] where
  P : S → A → S → ℝ
  r : S → A → ℝ
  R : ℝ
  γ : ℝ
  P_nonneg : ∀ s a s', 0 ≤ P s a s'
  P_sum_one : ∀ s a, ∑ s', P s a s' = 1
  r_bound : ∀ s a, |r s a| ≤ R
  γ_pos : 0 < γ
  γ_lt_one : γ < 1

structure PosPolicy (S A : Type*) [Fintype A] [Nonempty A] where
  prob : S → A → ℝ
  prob_pos : ∀ s a, 0 < prob s a
  sum_one : ∀ s, ∑ a, prob s a = 1

def infNorm {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (q : S → A → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : S × A => |q p.1 p.2|)

lemma infNorm_nonneg {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (q : S → A → ℝ) : 0 ≤ infNorm q := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨a⟩ := ‹Nonempty A›
  exact le_trans (abs_nonneg (q s a))
    (Finset.le_sup' (f := fun p : S × A => |q p.1 p.2|) (Finset.mem_univ (s, a)))

lemma abs_le_infNorm {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (q : S → A → ℝ) (s : S) (a : A) : |q s a| ≤ infNorm q :=
  Finset.le_sup' (f := fun p : S × A => |q p.1 p.2|) (Finset.mem_univ (s, a))

lemma infNorm_le_iff {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (q : S → A → ℝ) (c : ℝ) : infNorm q ≤ c ↔ ∀ s a, |q s a| ≤ c := by
  unfold infNorm
  rw [Finset.sup'_le_iff]
  constructor
  · intro h s a
    exact h (s, a) (Finset.mem_univ (s, a))
  · intro h p _
    exact h p.1 p.2

lemma infNorm_lt_iff {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (q : S → A → ℝ) (c : ℝ) : infNorm q < c ↔ ∀ s a, |q s a| < c := by
  unfold infNorm
  rw [Finset.sup'_lt_iff]
  constructor
  · intro h s a
    exact h (s, a) (Finset.mem_univ (s, a))
  · intro h p _
    exact h p.1 p.2

lemma infNorm_zero {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] :
    infNorm (fun (_ : S) (_ : A) => (0 : ℝ)) = 0 := by
  apply le_antisymm
  · rw [infNorm_le_iff]
    intro _ _
    simp
  · exact infNorm_nonneg _

def uniformPolicy (S A : Type*) [Fintype A] [Nonempty A] : PosPolicy S A where
  prob := fun _ _ => 1 / (Fintype.card A : ℝ)
  prob_pos := fun _ _ => by
    have hpos : (0 : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
    positivity
  sum_one := fun _ => by
    have hne : (Fintype.card A : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt Fintype.card_pos)
    simp [Finset.sum_const, nsmul_eq_mul, hne]

def softmaxDen {S A : Type*} [Fintype A] [Nonempty A]
    (lam : ℝ) (π : PosPolicy S A) (q : S → A → ℝ) (s : S) : ℝ :=
  ∑ a : A, π.prob s a * Real.exp (q s a / lam)

lemma softmaxDen_pos {S A : Type*} [Fintype A] [Nonempty A]
    (lam : ℝ) (π : PosPolicy S A) (q : S → A → ℝ) (s : S) :
    0 < softmaxDen lam π q s := by
  unfold softmaxDen
  apply Finset.sum_pos
  · intro a _
    exact mul_pos (π.prob_pos s a) (Real.exp_pos _)
  · exact Finset.univ_nonempty

def softmaxUpdate {S A : Type*} [Fintype A] [Nonempty A]
    (lam : ℝ) (π : PosPolicy S A) (q : S → A → ℝ) : PosPolicy S A where
  prob := fun s a => (π.prob s a * Real.exp (q s a / lam)) / softmaxDen lam π q s
  prob_pos := fun s a =>
    div_pos (mul_pos (π.prob_pos s a) (Real.exp_pos _)) (softmaxDen_pos lam π q s)
  sum_one := fun s => by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
    exact div_self (softmaxDen_pos lam π q s).ne'

def expectedQ {S A : Type*} [Fintype A] [Nonempty A]
    (π : PosPolicy S A) (q : S → A → ℝ) (s : S) : ℝ :=
  ∑ a : A, π.prob s a * q s a

def klDiv {S A : Type*} [Fintype A] [Nonempty A]
    (π μ : PosPolicy S A) (s : S) : ℝ :=
  ∑ a : A, π.prob s a * Real.log (π.prob s a / μ.prob s a)

def bellmanKL {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) (lam : ℝ) (π μ : PosPolicy S A) (q : S → A → ℝ) : S → A → ℝ :=
  fun s a =>
    M.r s a + M.γ * ∑ s' : S, M.P s a s' * (expectedQ π q s' - lam * klDiv π μ s')

def regPI {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) (lam : ℝ) (m : ℕ) (q₀ : S → A → ℝ)
    (ε : ℕ → S → A → ℝ) : ℕ → PosPolicy S A × (S → A → ℝ)
  | 0 => (uniformPolicy S A, q₀)
  | j + 1 =>
    let prev := regPI M lam m q₀ ε j
    let π_next := softmaxUpdate lam prev.1 prev.2
    let q_next := fun s a => (bellmanKL M lam π_next prev.1)^[m] prev.2 s a + ε (j + 1) s a
    (π_next, q_next)

def B_lam {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) (lam : ℝ) : ℝ :=
  (M.R + lam * Real.log (Fintype.card A : ℝ)) / (1 - M.γ)

-- Section 2: Unregularized Bellman operators and Banach fixed points q^π, q*.

def bellmanEval {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) (π : PosPolicy S A) (q : S → A → ℝ) : S → A → ℝ :=
  fun s a => M.r s a + M.γ * ∑ s' : S, M.P s a s' * expectedQ π q s'

def bellmanOpt {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) (q : S → A → ℝ) : S → A → ℝ :=
  fun s a =>
    M.r s a + M.γ * ∑ s' : S,
      M.P s a s' * Finset.univ.sup' Finset.univ_nonempty (fun a' : A => q s' a')

lemma abs_sub_le_dist_pi {S A : Type*} [Fintype S] [Fintype A]
    (q₁ q₂ : S → A → ℝ) (s : S) (a : A) :
    |q₁ s a - q₂ s a| ≤ dist q₁ q₂ := by
  calc |q₁ s a - q₂ s a| = dist (q₁ s a) (q₂ s a) := (Real.dist_eq _ _).symm
    _ ≤ dist (q₁ s) (q₂ s) := dist_le_pi_dist (q₁ s) (q₂ s) a
    _ ≤ dist q₁ q₂ := dist_le_pi_dist q₁ q₂ s

lemma bellmanEval_contracting {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) (π : PosPolicy S A) :
    ContractingWith ⟨M.γ, M.γ_pos.le⟩ (bellmanEval M π) := by
  refine ⟨by exact_mod_cast M.γ_lt_one, LipschitzWith.of_dist_le_mul fun q₁ q₂ => ?_⟩
  have hnonneg : 0 ≤ M.γ * dist q₁ q₂ := mul_nonneg M.γ_pos.le dist_nonneg
  refine (dist_pi_le_iff hnonneg).2 fun s => (dist_pi_le_iff hnonneg).2 fun a => ?_
  rw [Real.dist_eq]
  have hdiff :
      bellmanEval M π q₁ s a - bellmanEval M π q₂ s a =
        M.γ * ∑ s' : S, M.P s a s' * ∑ a' : A, π.prob s' a' * (q₁ s' a' - q₂ s' a') := by
    unfold bellmanEval expectedQ
    have hsum :
        (∑ s' : S, M.P s a s' * ∑ a' : A, π.prob s' a' * q₁ s' a') -
          (∑ s' : S, M.P s a s' * ∑ a' : A, π.prob s' a' * q₂ s' a') =
        ∑ s' : S, M.P s a s' * ∑ a' : A, π.prob s' a' * (q₁ s' a' - q₂ s' a') := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s' _
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro a' _
      ring
    calc M.r s a + M.γ * (∑ s' : S, M.P s a s' * ∑ a' : A, π.prob s' a' * q₁ s' a') -
          (M.r s a + M.γ * (∑ s' : S, M.P s a s' * ∑ a' : A, π.prob s' a' * q₂ s' a'))
        = M.γ * ((∑ s' : S, M.P s a s' * ∑ a' : A, π.prob s' a' * q₁ s' a') -
            (∑ s' : S, M.P s a s' * ∑ a' : A, π.prob s' a' * q₂ s' a')) := by ring
      _ = M.γ * ∑ s' : S, M.P s a s' * ∑ a' : A, π.prob s' a' * (q₁ s' a' - q₂ s' a') := by
          rw [hsum]
  rw [hdiff, abs_mul, abs_of_pos M.γ_pos]
  apply mul_le_mul_of_nonneg_left _ M.γ_pos.le
  calc |∑ s' : S, M.P s a s' * ∑ a' : A, π.prob s' a' * (q₁ s' a' - q₂ s' a')|
      ≤ ∑ s' : S, |M.P s a s' * ∑ a' : A, π.prob s' a' * (q₁ s' a' - q₂ s' a')| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s' : S, M.P s a s' * dist q₁ q₂ := by
        apply Finset.sum_le_sum
        intro s' _
        rw [abs_mul, abs_of_nonneg (M.P_nonneg s a s')]
        apply mul_le_mul_of_nonneg_left _ (M.P_nonneg s a s')
        calc |∑ a' : A, π.prob s' a' * (q₁ s' a' - q₂ s' a')|
            ≤ ∑ a' : A, |π.prob s' a' * (q₁ s' a' - q₂ s' a')| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a' : A, π.prob s' a' * dist q₁ q₂ := by
              apply Finset.sum_le_sum
              intro a' _
              rw [abs_mul, abs_of_pos (π.prob_pos s' a')]
              exact mul_le_mul_of_nonneg_left (abs_sub_le_dist_pi q₁ q₂ s' a') (π.prob_pos s' a').le
          _ = (∑ a' : A, π.prob s' a') * dist q₁ q₂ := (Finset.sum_mul _ _ _).symm
          _ = dist q₁ q₂ := by rw [π.sum_one s', one_mul]
    _ = (∑ s' : S, M.P s a s') * dist q₁ q₂ := (Finset.sum_mul _ _ _).symm
    _ = dist q₁ q₂ := by rw [M.P_sum_one s a, one_mul]

lemma bellmanOpt_contracting {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) :
    ContractingWith ⟨M.γ, M.γ_pos.le⟩ (bellmanOpt M) := by
  refine ⟨by exact_mod_cast M.γ_lt_one, LipschitzWith.of_dist_le_mul fun q₁ q₂ => ?_⟩
  have hnonneg : 0 ≤ M.γ * dist q₁ q₂ := mul_nonneg M.γ_pos.le dist_nonneg
  refine (dist_pi_le_iff hnonneg).2 fun s => (dist_pi_le_iff hnonneg).2 fun a => ?_
  rw [Real.dist_eq]
  have hdiff :
      bellmanOpt M q₁ s a - bellmanOpt M q₂ s a =
        M.γ * ∑ s' : S, M.P s a s' *
          (Finset.univ.sup' Finset.univ_nonempty (fun a' : A => q₁ s' a') -
            Finset.univ.sup' Finset.univ_nonempty (fun a' : A => q₂ s' a')) := by
    unfold bellmanOpt
    have hsum :
        (∑ s' : S, M.P s a s' * Finset.univ.sup' Finset.univ_nonempty (fun a' : A => q₁ s' a')) -
          (∑ s' : S, M.P s a s' * Finset.univ.sup' Finset.univ_nonempty (fun a' : A => q₂ s' a')) =
        ∑ s' : S, M.P s a s' *
          (Finset.univ.sup' Finset.univ_nonempty (fun a' : A => q₁ s' a') -
            Finset.univ.sup' Finset.univ_nonempty (fun a' : A => q₂ s' a')) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s' _
      ring
    calc M.r s a + M.γ * (∑ s' : S, M.P s a s' * Finset.univ.sup' Finset.univ_nonempty (fun a' : A => q₁ s' a')) -
          (M.r s a + M.γ * (∑ s' : S, M.P s a s' * Finset.univ.sup' Finset.univ_nonempty (fun a' : A => q₂ s' a')))
        = M.γ * ((∑ s' : S, M.P s a s' * Finset.univ.sup' Finset.univ_nonempty (fun a' : A => q₁ s' a')) -
            (∑ s' : S, M.P s a s' * Finset.univ.sup' Finset.univ_nonempty (fun a' : A => q₂ s' a'))) := by ring
      _ = M.γ * ∑ s' : S, M.P s a s' *
            (Finset.univ.sup' Finset.univ_nonempty (fun a' : A => q₁ s' a') -
              Finset.univ.sup' Finset.univ_nonempty (fun a' : A => q₂ s' a')) := by
          rw [hsum]
  rw [hdiff, abs_mul, abs_of_pos M.γ_pos]
  apply mul_le_mul_of_nonneg_left _ M.γ_pos.le
  calc |∑ s' : S, M.P s a s' *
          (Finset.univ.sup' Finset.univ_nonempty (fun a' : A => q₁ s' a') -
            Finset.univ.sup' Finset.univ_nonempty (fun a' : A => q₂ s' a'))|
      ≤ ∑ s' : S, |M.P s a s' *
          (Finset.univ.sup' Finset.univ_nonempty (fun a' : A => q₁ s' a') -
            Finset.univ.sup' Finset.univ_nonempty (fun a' : A => q₂ s' a'))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s' : S, M.P s a s' * dist q₁ q₂ := by
        apply Finset.sum_le_sum
        intro s' _
        rw [abs_mul, abs_of_nonneg (M.P_nonneg s a s')]
        apply mul_le_mul_of_nonneg_left _ (M.P_nonneg s a s')
        have h12 :
            Finset.univ.sup' Finset.univ_nonempty (fun a' : A => q₁ s' a') -
              Finset.univ.sup' Finset.univ_nonempty (fun a' : A => q₂ s' a') ≤ dist q₁ q₂ := by
          rw [sub_le_iff_le_add]
          rw [Finset.sup'_le_iff]
          intro a' _
          have hle : q₁ s' a' - q₂ s' a' ≤ dist q₁ q₂ :=
            le_trans (le_abs_self _) (abs_sub_le_dist_pi q₁ q₂ s' a')
          have hsup : q₂ s' a' ≤
              Finset.univ.sup' Finset.univ_nonempty (fun b : A => q₂ s' b) :=
            Finset.le_sup' (f := fun b : A => q₂ s' b) (Finset.mem_univ a')
          linarith
        have h21 :
            Finset.univ.sup' Finset.univ_nonempty (fun a' : A => q₂ s' a') -
              Finset.univ.sup' Finset.univ_nonempty (fun a' : A => q₁ s' a') ≤ dist q₁ q₂ := by
          rw [sub_le_iff_le_add]
          rw [Finset.sup'_le_iff]
          intro a' _
          have hle : q₂ s' a' - q₁ s' a' ≤ dist q₁ q₂ := by
            have h := abs_sub_le_dist_pi q₁ q₂ s' a'
            rw [abs_sub_comm] at h
            exact le_trans (le_abs_self _) h
          have hsup : q₁ s' a' ≤
              Finset.univ.sup' Finset.univ_nonempty (fun b : A => q₁ s' b) :=
            Finset.le_sup' (f := fun b : A => q₁ s' b) (Finset.mem_univ a')
          linarith
        exact abs_le.mpr ⟨by linarith, h12⟩
    _ = (∑ s' : S, M.P s a s') * dist q₁ q₂ := (Finset.sum_mul _ _ _).symm
    _ = dist q₁ q₂ := by rw [M.P_sum_one s a, one_mul]

def qPi {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) (π : PosPolicy S A) : S → A → ℝ :=
  (bellmanEval_contracting M π).fixedPoint (bellmanEval M π)

def qStar {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) : S → A → ℝ :=
  (bellmanOpt_contracting M).fixedPoint (bellmanOpt M)

theorem qPi_isFixedPt {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) (π : PosPolicy S A) :
    bellmanEval M π (qPi M π) = qPi M π :=
  (bellmanEval_contracting M π).fixedPoint_isFixedPt

theorem qPi_unique {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) (π : PosPolicy S A) (q : S → A → ℝ)
    (hq : bellmanEval M π q = q) : q = qPi M π :=
  (bellmanEval_contracting M π).fixedPoint_unique hq

theorem qStar_isFixedPt {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) :
    bellmanOpt M (qStar M) = qStar M :=
  (bellmanOpt_contracting M).fixedPoint_isFixedPt

theorem qStar_unique {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) (q : S → A → ℝ) (hq : bellmanOpt M q = q) :
    q = qStar M :=
  (bellmanOpt_contracting M).fixedPoint_unique hq

-- Admissibility and the proposed signed-error bound.

def AdmissibleTrajectory {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) (lam : ℝ) (m : ℕ) (q₀ : S → A → ℝ)
    (ε : ℕ → S → A → ℝ) (k : ℕ) : Prop :=
  ∀ j ≤ k, infNorm (regPI M lam m q₀ ε j).2 ≤ M.R / (1 - M.γ)

def SignedErrorBound {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) (lam C_m : ℝ) (m : ℕ) (q₀ : S → A → ℝ)
    (ε : ℕ → S → A → ℝ) (k : ℕ) : Prop :=
  infNorm (fun s a => qStar M s a - qPi M (regPI M lam m q₀ ε k).1 s a) ≤
    (C_m / (1 - M.γ)) *
      (infNorm (fun s a => (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, ε j s a) +
        B_lam M lam / (k : ℝ))

-- Section 3: Explicit 4-state, 2-action deterministic counterexample MDP.

abbrev sPre : Fin 4 := 0
abbrev s0 : Fin 4 := 1
abbrev s1 : Fin 4 := 2
abbrev s2 : Fin 4 := 3

abbrev a0 : Fin 2 := 0
abbrev a1 : Fin 2 := 1

def γ0 : ℝ := 9 / 10

def nextState (s : Fin 4) (a : Fin 2) : Fin 4 :=
  match s with
  | 0 => s0
  | 1 => if a = a0 then s1 else s2
  | 2 => s1
  | 3 => s2

def counterP (s : Fin 4) (a : Fin 2) (s' : Fin 4) : ℝ :=
  if s' = nextState s a then 1 else 0

def counterR (s : Fin 4) (a : Fin 2) : ℝ :=
  if s = s0 ∧ a = a0 then 1 else 0

def counterMDP : FiniteMDP (Fin 4) (Fin 2) where
  P := counterP
  r := counterR
  R := 1
  γ := γ0
  P_nonneg := fun s a s' => by
    unfold counterP
    split_ifs <;> norm_num
  P_sum_one := fun s a => by
    simp [counterP]
  r_bound := fun s a => by
    unfold counterR
    split_ifs <;> norm_num
  γ_pos := by norm_num [γ0]
  γ_lt_one := by norm_num [γ0]

lemma counterP_sum (s : Fin 4) (a : Fin 2) (f : Fin 4 → ℝ) :
    ∑ s' : Fin 4, counterP s a s' * f s' = f (nextState s a) := by
  simp [counterP]

lemma counterMDP_R : counterMDP.R = 1 := rfl
lemma counterMDP_γ : counterMDP.γ = γ0 := rfl

lemma counterR_sPre (a : Fin 2) : counterR sPre a = 0 := by simp [counterR]
lemma counterR_s0_a0 : counterR s0 a0 = 1 := by simp [counterR]
lemma counterR_s0_a1 : counterR s0 a1 = 0 := by simp [counterR]
lemma counterR_s1 (a : Fin 2) : counterR s1 a = 0 := by simp [counterR, show s1 ≠ s0 by decide]
lemma counterR_s2 (a : Fin 2) : counterR s2 a = 0 := by simp [counterR, show s2 ≠ s0 by decide]

lemma bellmanKL_counter (π μ : PosPolicy (Fin 4) (Fin 2)) (q : Fin 4 → Fin 2 → ℝ)
    (s : Fin 4) (a : Fin 2) :
    bellmanKL counterMDP 1 π μ q s a =
      counterR s a + γ0 * (expectedQ π q (nextState s a) - klDiv π μ (nextState s a)) := by
  simp [bellmanKL, counterMDP, counterP_sum]

lemma counterR_infNorm : infNorm counterMDP.r = 1 := by
  apply le_antisymm
  · rw [infNorm_le_iff]
    exact counterMDP.r_bound
  · have h := abs_le_infNorm counterMDP.r s0 a0
    simpa [counterMDP, counterR] using h

def counterEps : ℕ → Fin 4 → Fin 2 → ℝ
  | 0, _, _ => 0
  | j + 1, s, a =>
    if s = s1 then
      if a = a0 then (-1 : ℝ) ^ j else -((-1 : ℝ) ^ j)
    else 0

lemma counterEps_sPre (j : ℕ) (a : Fin 2) : counterEps j sPre a = 0 := by
  cases j <;> simp [counterEps, show sPre ≠ s1 by decide]

lemma counterEps_s0 (j : ℕ) (a : Fin 2) : counterEps j s0 a = 0 := by
  cases j <;> simp [counterEps, show s0 ≠ s1 by decide]

lemma counterEps_s2 (j : ℕ) (a : Fin 2) : counterEps j s2 a = 0 := by
  cases j <;> simp [counterEps, show s2 ≠ s1 by decide]

lemma counterEps_s1_a0 (k : ℕ) : counterEps (k + 1) s1 a0 = (-1 : ℝ) ^ k := by
  simp [counterEps]

lemma counterEps_s1_a1 (k : ℕ) : counterEps (k + 1) s1 a1 = -((-1 : ℝ) ^ k) := by
  simp [counterEps]

def counterTraj (m : ℕ) : ℕ → PosPolicy (Fin 4) (Fin 2) × (Fin 4 → Fin 2 → ℝ) :=
  regPI counterMDP 1 m (fun _ _ => 0) counterEps

-- Section 4: Exact unregularized values q^π and q* on counterMDP (Lemma 1).

def counterQPi (π : PosPolicy (Fin 4) (Fin 2)) (s : Fin 4) (a : Fin 2) : ℝ :=
  match s with
  | 0 => γ0 * π.prob s0 a0
  | 1 => if a = a0 then 1 else 0
  | 2 => 0
  | 3 => 0

def counterQStar (s : Fin 4) (a : Fin 2) : ℝ :=
  match s with
  | 0 => γ0
  | 1 => if a = a0 then 1 else 0
  | 2 => 0
  | 3 => 0

lemma qPi_counterMDP (π : PosPolicy (Fin 4) (Fin 2)) :
    qPi counterMDP π = counterQPi π := by
  symm
  apply qPi_unique
  funext s a
  fin_cases s <;> fin_cases a <;>
    simp [bellmanEval, counterMDP, counterP_sum, nextState, counterR, counterQPi,
      expectedQ, Fin.sum_univ_two] <;> decide

lemma sup_fin2 (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro a _
    fin_cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le
      (Finset.le_sup' (f := f) (Finset.mem_univ (0 : Fin 2)))
      (Finset.le_sup' (f := f) (Finset.mem_univ (1 : Fin 2)))

lemma qStar_counterMDP : qStar counterMDP = counterQStar := by
  symm
  apply qStar_unique
  funext s a
  fin_cases s <;> fin_cases a <;>
    simp [bellmanOpt, counterMDP, counterP_sum, nextState, counterR, counterQStar, sup_fin2] <;>
    decide

lemma qStar_sub_qPi_infNorm (π : PosPolicy (Fin 4) (Fin 2)) :
    infNorm (fun s a => qStar counterMDP s a - qPi counterMDP π s a) =
      γ0 * (1 - π.prob s0 a0) := by
  rw [qStar_counterMDP, qPi_counterMDP]
  have hsum : π.prob s0 a0 + π.prob s0 a1 = 1 := by
    simpa [Fin.sum_univ_two] using π.sum_one s0
  have hlt1 : π.prob s0 a0 < 1 := by linarith [π.prob_pos s0 a1]
  have hnonneg : 0 ≤ γ0 * (1 - π.prob s0 a0) := by
    unfold γ0
    linarith
  apply le_antisymm
  · rw [infNorm_le_iff]
    intro s a
    fin_cases s <;> fin_cases a
    · simp only [counterQStar, counterQPi]
      have heq : γ0 - γ0 * π.prob s0 a0 = γ0 * (1 - π.prob s0 a0) := by ring
      rw [heq, abs_of_nonneg hnonneg]
    · simp only [counterQStar, counterQPi]
      have heq : γ0 - γ0 * π.prob s0 a0 = γ0 * (1 - π.prob s0 a0) := by ring
      rw [heq, abs_of_nonneg hnonneg]
    · simp [counterQStar, counterQPi, hnonneg]
    · simp [counterQStar, counterQPi, hnonneg]
    · simp [counterQStar, counterQPi, hnonneg]
    · simp [counterQStar, counterQPi, hnonneg]
    · simp [counterQStar, counterQPi, hnonneg]
    · simp [counterQStar, counterQPi, hnonneg]
  · have h := abs_le_infNorm (fun s a => counterQStar s a - counterQPi π s a) sPre a0
    have heq : counterQStar sPre a0 - counterQPi π sPre a0 = γ0 * (1 - π.prob s0 a0) := by
      simp only [counterQStar, counterQPi]
      ring
    rw [heq, abs_of_nonneg hnonneg] at h
    exact h

-- Section 5: Elementary constants and rational bounds (Lemma 2).

def cosh1 : ℝ := (Real.exp 1 + Real.exp (-1)) / 2
def tanh1 : ℝ := (Real.exp 1 - Real.exp (-1)) / (Real.exp 1 + Real.exp (-1))
def Lconst : ℝ := Real.log cosh1
def p0 : ℝ := Real.exp 1 / (Real.exp 1 + Real.exp (-1))
def p1 : ℝ := Real.exp (-1) / (Real.exp 1 + Real.exp (-1))
def dOdd : ℝ := p0 * Real.log (p0 / (1 / 2)) + p1 * Real.log (p1 / (1 / 2))
def dEven : ℝ := (1 / 2) * Real.log ((1 / 2) / p0) + (1 / 2) * Real.log ((1 / 2) / p1)

lemma exp_one_bounds : (27 / 10 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 11 / 4 := by
  have hlo : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (i.factorial : ℝ)) ≤ Real.exp 1 :=
    Real.sum_le_exp_of_nonneg (by norm_num) 5
  have hhi : Real.exp 1 ≤ (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (i.factorial : ℝ)) +
      (1 : ℝ) ^ 5 * ((5 : ℕ) + 1) / ((Nat.factorial 5 : ℝ) * (5 : ℕ)) :=
    Real.exp_bound' (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hlo hhi
  exact ⟨by linarith, by linarith⟩

lemma cosh1_pos : 0 < cosh1 := by
  unfold cosh1
  have h1 := Real.exp_pos (1 : ℝ)
  have h2 := Real.exp_pos (-1 : ℝ)
  linarith

lemma p0_pos : 0 < p0 := by
  unfold p0
  exact div_pos (Real.exp_pos 1) (add_pos (Real.exp_pos 1) (Real.exp_pos (-1)))

lemma p1_pos : 0 < p1 := by
  unfold p1
  exact div_pos (Real.exp_pos (-1)) (add_pos (Real.exp_pos 1) (Real.exp_pos (-1)))

lemma p0_add_p1 : p0 + p1 = 1 := by
  unfold p0 p1
  have hden : Real.exp 1 + Real.exp (-1) ≠ 0 :=
    (add_pos (Real.exp_pos 1) (Real.exp_pos (-1))).ne'
  rw [← add_div, div_self hden]

lemma p0_sub_p1 : p0 - p1 = tanh1 := by
  unfold p0 p1 tanh1
  rw [sub_div]

lemma dOdd_eq : dOdd = tanh1 - Lconst := by
  have he1 : Real.exp 1 > 0 := Real.exp_pos 1
  have hem1 : Real.exp (-1) > 0 := Real.exp_pos (-1)
  have hc : cosh1 > 0 := cosh1_pos
  have hp0 : p0 / (1 / 2) = Real.exp 1 / cosh1 := by
    unfold p0 cosh1
    field_simp [(add_pos he1 hem1).ne']
  have hp1 : p1 / (1 / 2) = Real.exp (-1) / cosh1 := by
    unfold p1 cosh1
    field_simp [(add_pos he1 hem1).ne']
  have hlog0 : Real.log (p0 / (1 / 2)) = 1 - Lconst := by
    rw [hp0, Real.log_div he1.ne' hc.ne', Real.log_exp]
    rfl
  have hlog1 : Real.log (p1 / (1 / 2)) = -1 - Lconst := by
    rw [hp1, Real.log_div hem1.ne' hc.ne', Real.log_exp]
    rfl
  unfold dOdd
  rw [hlog0, hlog1]
  have h1 := p0_add_p1
  have h2 := p0_sub_p1
  calc p0 * (1 - Lconst) + p1 * (-1 - Lconst)
      = (p0 - p1) - (p0 + p1) * Lconst := by ring
    _ = tanh1 - Lconst := by rw [h1, h2]; ring

lemma dEven_eq : dEven = Lconst := by
  have he1 : Real.exp 1 > 0 := Real.exp_pos 1
  have hem1 : Real.exp (-1) > 0 := Real.exp_pos (-1)
  have hc : cosh1 > 0 := cosh1_pos
  have hp0 : (1 / 2) / p0 = cosh1 / Real.exp 1 := by
    unfold p0 cosh1
    field_simp [he1.ne', (add_pos he1 hem1).ne']
  have hp1 : (1 / 2) / p1 = cosh1 / Real.exp (-1) := by
    unfold p1 cosh1
    field_simp [hem1.ne', (add_pos he1 hem1).ne']
  have hlog0 : Real.log ((1 / 2) / p0) = Lconst - 1 := by
    rw [hp0, Real.log_div hc.ne' he1.ne', Real.log_exp]
    rfl
  have hlog1 : Real.log ((1 / 2) / p1) = Lconst + 1 := by
    rw [hp1, Real.log_div hc.ne' hem1.ne', Real.log_exp]
    unfold Lconst
    ring
  unfold dEven
  rw [hlog0, hlog1]
  ring

lemma dOdd_add_dEven : dOdd + dEven = tanh1 := by
  rw [dOdd_eq, dEven_eq]
  ring

lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [exp_one_bounds.1]

lemma tanh1_bounds : (3 / 4 : ℝ) < tanh1 ∧ tanh1 < 4 / 5 := by
  obtain ⟨he_lo, he_hi⟩ := exp_one_bounds
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have htanh : tanh1 = ((Real.exp 1) ^ 2 - 1) / ((Real.exp 1) ^ 2 + 1) := by
    unfold tanh1
    rw [hinv]
    field_simp [he_pos.ne']
  have hden : 0 < (Real.exp 1) ^ 2 + 1 := by positivity
  rw [htanh]
  constructor
  · rw [lt_div_iff₀ hden]
    nlinarith
  · rw [div_lt_iff₀ hden]
    nlinarith

lemma Lconst_gt : (2 / 5 : ℝ) < Lconst := by
  obtain ⟨he_lo, he_hi⟩ := exp_one_bounds
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hcosh_eq : cosh1 = ((Real.exp 1) ^ 2 + 1) / (2 * Real.exp 1) := by
    unfold cosh1
    rw [hinv]
    field_simp [he_pos.ne']
  have hcosh_gt : (3 / 2 : ℝ) < cosh1 := by
    rw [hcosh_eq, lt_div_iff₀ (by positivity)]
    nlinarith
  have hexp_lt : Real.exp (2 / 5 : ℝ) < 3 / 2 := by
    have hpow : (Real.exp (2 / 5 : ℝ)) ^ 5 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      norm_num
    have hpow_lt : (Real.exp (2 / 5 : ℝ)) ^ 5 < (3 / 2 : ℝ) ^ 5 := by
      rw [hpow]
      nlinarith
    by_contra hge
    push_neg at hge
    have hle : (3 / 2 : ℝ) ^ 5 ≤ (Real.exp (2 / 5 : ℝ)) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) hge 5
    linarith
  unfold Lconst
  rw [Real.lt_log_iff_exp_lt cosh1_pos]
  linarith

lemma Lconst_lt : Lconst < 1 / 2 := by
  obtain ⟨he_lo, he_hi⟩ := exp_one_bounds
  set u₀ : ℝ := Real.exp (1 / 2 : ℝ)
  have hu_pos : 0 < u₀ := Real.exp_pos _
  have hu_sq : u₀ ^ 2 = Real.exp 1 := by
    change (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have hu_gt1 : 1 < u₀ := by nlinarith
  have hu_lt : u₀ < 7 / 4 := by nlinarith
  have hinv : Real.exp (-1) = (u₀ ^ 2)⁻¹ := by
    rw [Real.exp_neg, hu_sq]
  have hcosh_eq : cosh1 = (u₀ ^ 4 + 1) / (2 * u₀ ^ 2) := by
    unfold cosh1
    rw [hinv, ← hu_sq]
    field_simp [hu_pos.ne']
  have hpoly : u₀ ^ 4 + 1 < 2 * u₀ ^ 3 := by
    have hcubic : u₀ ^ 3 - u₀ ^ 2 - u₀ - 1 < 0 := by
      have hid :
          u₀ ^ 3 - u₀ ^ 2 - u₀ - 1 =
            (u₀ - 7 / 4) * (u₀ ^ 2 + 3 / 4 * u₀ + 5 / 16) - 29 / 64 := by ring
      have hpos : 0 < u₀ ^ 2 + 3 / 4 * u₀ + 5 / 16 := by nlinarith
      nlinarith
    have hid4 : u₀ ^ 4 - 2 * u₀ ^ 3 + 1 = (u₀ - 1) * (u₀ ^ 3 - u₀ ^ 2 - u₀ - 1) := by ring
    nlinarith
  have hcosh_lt : cosh1 < u₀ := by
    rw [hcosh_eq, div_lt_iff₀ (by positivity)]
    nlinarith
  unfold Lconst
  rw [Real.log_lt_iff_lt_exp cosh1_pos]
  exact hcosh_lt

lemma dOdd_dEven_bounds :
    (1 / 4 : ℝ) < dOdd ∧ dOdd < 2 / 5 ∧ (2 / 5 : ℝ) < dEven ∧ dEven < 1 / 2 := by
  have ht := tanh1_bounds
  have hl1 := Lconst_gt
  have hl2 := Lconst_lt
  rw [dOdd_eq, dEven_eq]
  exact ⟨by linarith, by linarith, hl1, hl2⟩

-- Section 6: Auxiliary bounds (Lemma 3) and scalar trajectory sequences.

def alpha : ℕ → ℝ
  | 0 => 0
  | t + 1 => γ0 * (1 - γ0 ^ t) / (1 - γ0)

lemma alpha_one : alpha 1 = 0 := by
  simp [alpha]

lemma alpha_nonneg (t : ℕ) : 0 ≤ alpha t := by
  cases t with
  | zero => simp [alpha]
  | succ t =>
    simp only [alpha]
    have hle : γ0 ^ t ≤ 1 := pow_le_one₀ (by norm_num [γ0]) (by norm_num [γ0])
    have hden : 0 < 1 - γ0 := by norm_num [γ0]
    have hnum : 0 ≤ γ0 * (1 - γ0 ^ t) := mul_nonneg (by norm_num [γ0]) (sub_nonneg.mpr hle)
    exact div_nonneg hnum hden.le

lemma alpha_step (r : ℕ) : γ0 * alpha (r + 1) + γ0 = alpha (r + 2) := by
  simp only [alpha, pow_succ]
  have hden : (1 - γ0 : ℝ) ≠ 0 := by norm_num [γ0]
  field_simp [hden]
  ring

lemma alpha_add_pow (r : ℕ) :
    alpha (r + 1) + γ0 ^ (r + 1) = γ0 * (1 - γ0 ^ (r + 1)) / (1 - γ0) := by
  simp only [alpha, pow_succ]
  have hden : (1 - γ0 : ℝ) ≠ 0 := by norm_num [γ0]
  field_simp [hden]
  ring

def dSeq (j : ℕ) : ℝ := if j % 2 = 1 then dOdd else dEven

def vSeq (m : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | k + 2 =>
    γ0 ^ m * vSeq m (k + 1) - alpha m * dSeq (k + 1) + (-1 : ℝ) ^ k * γ0 ^ m * Lconst

lemma aux_term_bound (r k : ℕ) :
    |-alpha (r + 1) * dSeq (k + 1) + (-1 : ℝ) ^ k * γ0 ^ (r + 1) * Lconst| ≤
      γ0 * (1 - γ0 ^ (r + 1)) / (1 - γ0) * Lconst := by
  have hα : 0 ≤ alpha (r + 1) := alpha_nonneg (r + 1)
  have hγpow : 0 < γ0 ^ (r + 1) := pow_pos (by norm_num [γ0]) (r + 1)
  have hL : 0 < Lconst := by linarith [Lconst_gt]
  have hd_pos : 0 < dOdd := by linarith [dOdd_dEven_bounds.1]
  have hd_lt : dOdd < Lconst := by linarith [dOdd_dEven_bounds.2.1, Lconst_gt]
  have hsum : alpha (r + 1) + γ0 ^ (r + 1) = γ0 * (1 - γ0 ^ (r + 1)) / (1 - γ0) :=
    alpha_add_pow r
  rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
  · subst hq
    have hmod : (q + q + 1) % 2 = 1 := by omega
    have hpow : (-1 : ℝ) ^ (q + q) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    simp only [dSeq, hmod, ↓reduceIte, hpow, one_mul]
    rw [← hsum]
    apply abs_le.mpr
    constructor <;> nlinarith
  · subst hq
    have hmod : (2 * q + 1 + 1) % 2 = 0 := by omega
    have hpow : (-1 : ℝ) ^ (2 * q + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    simp only [dSeq, hmod, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, hpow, dEven_eq]
    rw [← hsum]
    have heq :
        -alpha (r + 1) * Lconst + -1 * γ0 ^ (r + 1) * Lconst =
          -((alpha (r + 1) + γ0 ^ (r + 1)) * Lconst) := by ring
    rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) hL.le)]

lemma klDiv_nonneg {S A : Type*} [Fintype A] [Nonempty A]
    (π μ : PosPolicy S A) (s : S) : 0 ≤ klDiv π μ s := by
  have h : ∑ a : A, π.prob s a * Real.log (μ.prob s a / π.prob s a) ≤ 0 := by
    calc ∑ a : A, π.prob s a * Real.log (μ.prob s a / π.prob s a)
        ≤ ∑ a : A, π.prob s a * (μ.prob s a / π.prob s a - 1) := by
          apply Finset.sum_le_sum
          intro a _
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos (μ.prob_pos s a) (π.prob_pos s a)))
            (π.prob_pos s a).le
      _ = ∑ a : A, (μ.prob s a - π.prob s a) := by
          apply Finset.sum_congr rfl
          intro a _
          field_simp [(π.prob_pos s a).ne']
      _ = (∑ a : A, μ.prob s a) - (∑ a : A, π.prob s a) := by rw [Finset.sum_sub_distrib]
      _ = 0 := by rw [μ.sum_one s, π.sum_one s, sub_self]
  have hneg :
      klDiv π μ s = -(∑ a : A, π.prob s a * Real.log (μ.prob s a / π.prob s a)) := by
    unfold klDiv
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have hinv : π.prob s a / μ.prob s a = (μ.prob s a / π.prob s a)⁻¹ := by
      field_simp [(π.prob_pos s a).ne', (μ.prob_pos s a).ne']
    rw [hinv, Real.log_inv]
    ring
  linarith

lemma klDiv_softmax_le_osc {S : Type*}
    (π : PosPolicy S (Fin 2)) (q : S → Fin 2 → ℝ) (s : S) :
    klDiv (softmaxUpdate 1 π q) π s ≤ |q s 0 - q s 1| := by
  set π' := softmaxUpdate 1 π q
  set Z := softmaxDen 1 π q s
  have hZpos : 0 < Z := softmaxDen_pos 1 π q s
  have hkl_eq : klDiv π' π s = (∑ a : Fin 2, π'.prob s a * q s a) - Real.log Z := by
    have hterm : ∀ a : Fin 2,
        π'.prob s a * Real.log (π'.prob s a / π.prob s a) =
          π'.prob s a * q s a - π'.prob s a * Real.log Z := by
      intro a
      have hratio : π'.prob s a / π.prob s a = Real.exp (q s a) / Z := by
        change ((π.prob s a * Real.exp (q s a / 1)) / Z) / π.prob s a = Real.exp (q s a) / Z
        rw [div_one]
        field_simp [(π.prob_pos s a).ne', hZpos.ne']
      rw [hratio, Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
      ring
    unfold klDiv
    calc ∑ a : Fin 2, π'.prob s a * Real.log (π'.prob s a / π.prob s a)
        = ∑ a : Fin 2, (π'.prob s a * q s a - π'.prob s a * Real.log Z) :=
          Finset.sum_congr rfl (fun a _ => hterm a)
      _ = (∑ a : Fin 2, π'.prob s a * q s a) - (∑ a : Fin 2, π'.prob s a * Real.log Z) := by
          rw [Finset.sum_sub_distrib]
      _ = (∑ a : Fin 2, π'.prob s a * q s a) - (∑ a : Fin 2, π'.prob s a) * Real.log Z := by
          rw [Finset.sum_mul]
      _ = (∑ a : Fin 2, π'.prob s a * q s a) - Real.log Z := by rw [π'.sum_one s, one_mul]
  set hi := max (q s 0) (q s 1)
  set lo := min (q s 0) (q s 1)
  have hE_le : ∑ a : Fin 2, π'.prob s a * q s a ≤ hi := by
    calc ∑ a : Fin 2, π'.prob s a * q s a
        ≤ ∑ a : Fin 2, π'.prob s a * hi := by
          apply Finset.sum_le_sum
          intro a _
          apply mul_le_mul_of_nonneg_left _ (π'.prob_pos s a).le
          fin_cases a
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = (∑ a : Fin 2, π'.prob s a) * hi := (Finset.sum_mul _ _ _).symm
      _ = hi := by rw [π'.sum_one s, one_mul]
  have hZ_ge : Real.exp lo ≤ Z := by
    calc Real.exp lo = (∑ a : Fin 2, π.prob s a) * Real.exp lo := by rw [π.sum_one s, one_mul]
      _ = ∑ a : Fin 2, π.prob s a * Real.exp lo := Finset.sum_mul _ _ _
      _ ≤ ∑ a : Fin 2, π.prob s a * Real.exp (q s a / 1) := by
          apply Finset.sum_le_sum
          intro a _
          rw [div_one]
          apply mul_le_mul_of_nonneg_left _ (π.prob_pos s a).le
          apply Real.exp_le_exp.mpr
          fin_cases a
          · exact min_le_left _ _
          · exact min_le_right _ _
  have hlogZ_ge : lo ≤ Real.log Z := by
    rw [← Real.log_exp lo]
    exact Real.log_le_log (Real.exp_pos _) hZ_ge
  have hosc : hi - lo = |q s 0 - q s 1| := by
    change max (q s 0) (q s 1) - min (q s 0) (q s 1) = |q s 0 - q s 1|
    rcases le_total (q s 0) (q s 1) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith

-- Section 7: Exact trajectory invariant (Lemma 4) and admissibility (Corollary 5).

lemma uniform_counter_probs (s : Fin 4) (a : Fin 2) :
    (uniformPolicy (Fin 4) (Fin 2)).prob s a = 1 / 2 := by
  simp [uniformPolicy]

lemma softmaxUpdate_uniform_zero :
    ∀ s a, (softmaxUpdate 1 (uniformPolicy (Fin 4) (Fin 2)) (fun _ _ => 0)).prob s a = 1 / 2 := by
  intro s a
  simp [softmaxUpdate, softmaxDen, uniformPolicy]

lemma klDiv_same_fin2 (π μ : PosPolicy (Fin 4) (Fin 2)) (s : Fin 4)
    (h0 : π.prob s 0 = μ.prob s 0) (h1 : π.prob s 1 = μ.prob s 1) :
    klDiv π μ s = 0 := by
  unfold klDiv
  rw [Fin.sum_univ_two, h0, h1, div_self (μ.prob_pos s 0).ne', div_self (μ.prob_pos s 1).ne']
  simp

lemma base_bellman_iter (π₁ π₀ : PosPolicy (Fin 4) (Fin 2))
    (h1 : ∀ s a, π₁.prob s a = 1 / 2) (h0 : ∀ s a, π₀.prob s a = 1 / 2) :
    ∀ r : ℕ,
      (bellmanKL counterMDP 1 π₁ π₀)^[r + 2] (fun _ _ => 0) s2 a0 = 0 ∧
      (bellmanKL counterMDP 1 π₁ π₀)^[r + 2] (fun _ _ => 0) s2 a1 = 0 ∧
      (bellmanKL counterMDP 1 π₁ π₀)^[r + 2] (fun _ _ => 0) s1 a0 = 0 ∧
      (bellmanKL counterMDP 1 π₁ π₀)^[r + 2] (fun _ _ => 0) s1 a1 = 0 ∧
      (bellmanKL counterMDP 1 π₁ π₀)^[r + 2] (fun _ _ => 0) s0 a0 = 1 ∧
      (bellmanKL counterMDP 1 π₁ π₀)^[r + 2] (fun _ _ => 0) s0 a1 = 0 ∧
      (bellmanKL counterMDP 1 π₁ π₀)^[r + 2] (fun _ _ => 0) sPre a0 = 9 / 20 ∧
      (bellmanKL counterMDP 1 π₁ π₀)^[r + 2] (fun _ _ => 0) sPre a1 = 9 / 20 := by
  have hkl : ∀ s, klDiv π₁ π₀ s = 0 := fun s =>
    klDiv_same_fin2 π₁ π₀ s (by rw [h1, h0]) (by rw [h1, h0])
  have hstep1 :
      bellmanKL counterMDP 1 π₁ π₀ (fun _ _ => 0) s2 a0 = 0 ∧
      bellmanKL counterMDP 1 π₁ π₀ (fun _ _ => 0) s2 a1 = 0 ∧
      bellmanKL counterMDP 1 π₁ π₀ (fun _ _ => 0) s1 a0 = 0 ∧
      bellmanKL counterMDP 1 π₁ π₀ (fun _ _ => 0) s1 a1 = 0 ∧
      bellmanKL counterMDP 1 π₁ π₀ (fun _ _ => 0) s0 a0 = 1 ∧
      bellmanKL counterMDP 1 π₁ π₀ (fun _ _ => 0) s0 a1 = 0 ∧
      bellmanKL counterMDP 1 π₁ π₀ (fun _ _ => 0) sPre a0 = 0 ∧
      bellmanKL counterMDP 1 π₁ π₀ (fun _ _ => 0) sPre a1 = 0 := by
    simp only [bellmanKL_counter, counterR_s2, counterR_s1, counterR_s0_a0, counterR_s0_a1,
      counterR_sPre, expectedQ, hkl, mul_zero, Finset.sum_const_zero, sub_self, add_zero]
    norm_num
  have hstep : ∀ Q : Fin 4 → Fin 2 → ℝ,
      Q s2 0 = 0 → Q s2 1 = 0 → Q s1 0 = 0 → Q s1 1 = 0 → Q s0 0 = 1 → Q s0 1 = 0 →
      bellmanKL counterMDP 1 π₁ π₀ Q s2 a0 = 0 ∧
      bellmanKL counterMDP 1 π₁ π₀ Q s2 a1 = 0 ∧
      bellmanKL counterMDP 1 π₁ π₀ Q s1 a0 = 0 ∧
      bellmanKL counterMDP 1 π₁ π₀ Q s1 a1 = 0 ∧
      bellmanKL counterMDP 1 π₁ π₀ Q s0 a0 = 1 ∧
      bellmanKL counterMDP 1 π₁ π₀ Q s0 a1 = 0 ∧
      bellmanKL counterMDP 1 π₁ π₀ Q sPre a0 = 9 / 20 ∧
      bellmanKL counterMDP 1 π₁ π₀ Q sPre a1 = 9 / 20 := by
    intro Q hs20 hs21 hs10 hs11 hs00 hs01
    simp only [bellmanKL_counter, nextState, counterR_s2, counterR_s1, counterR_s0_a0,
      counterR_s0_a1, counterR_sPre, expectedQ, hkl, Fin.sum_univ_two, h1, hs20, hs21,
      hs10, hs11, hs00, hs01, γ0, ↓reduceIte, show a1 ≠ a0 by decide]
    norm_num
  intro r
  induction r with
  | zero =>
    rw [Nat.zero_add, Function.iterate_succ_apply', Function.iterate_one]
    exact hstep _ hstep1.1 hstep1.2.1 hstep1.2.2.1 hstep1.2.2.2.1 hstep1.2.2.2.2.1 hstep1.2.2.2.2.2.1
  | succ r ih =>
    rw [show r + 1 + 2 = (r + 2) + 1 by omega, Function.iterate_succ_apply']
    exact hstep _ ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2.1 ih.2.2.2.2.2.1

lemma inner_bellman_iter (m k : ℕ) (π_next π_prev : PosPolicy (Fin 4) (Fin 2))
    (q_prev : Fin 4 → Fin 2 → ℝ)
    (hkl2 : klDiv π_next π_prev s2 = 0)
    (hkl1 : klDiv π_next π_prev s1 = dSeq (k + 1))
    (hq20 : q_prev s2 a0 = 0) (hq21 : q_prev s2 a1 = 0)
    (hE1 : expectedQ π_next q_prev s1 - klDiv π_next π_prev s1 =
      vSeq m (k + 1) + (-1 : ℝ) ^ k * Lconst) :
    ∀ r : ℕ,
      (bellmanKL counterMDP 1 π_next π_prev)^[r + 1] q_prev s2 a0 = 0 ∧
      (bellmanKL counterMDP 1 π_next π_prev)^[r + 1] q_prev s2 a1 = 0 ∧
      (bellmanKL counterMDP 1 π_next π_prev)^[r + 1] q_prev s1 a0 =
        γ0 ^ (r + 1) * vSeq m (k + 1) - alpha (r + 1) * dSeq (k + 1) +
        (-1 : ℝ) ^ k * γ0 ^ (r + 1) * Lconst ∧
      (bellmanKL counterMDP 1 π_next π_prev)^[r + 1] q_prev s1 a1 =
        (bellmanKL counterMDP 1 π_next π_prev)^[r + 1] q_prev s1 a0 ∧
      (bellmanKL counterMDP 1 π_next π_prev)^[r + 1] q_prev s0 a1 = 0 ∧
      (bellmanKL counterMDP 1 π_next π_prev)^[r + 1] q_prev s0 a0 =
        1 + (bellmanKL counterMDP 1 π_next π_prev)^[r + 1] q_prev s1 a0 := by
  intro r
  induction r with
  | zero =>
    rw [Nat.zero_add, Function.iterate_one]
    have hE2 : expectedQ π_next q_prev s2 = 0 := by
      simp [expectedQ, Fin.sum_univ_two, hq20, hq21]
    simp only [bellmanKL_counter, nextState, counterR_s2, counterR_s1,
      counterR_s0_a0, counterR_s0_a1, hkl2, hE2, hE1, pow_one, alpha_one, zero_mul, sub_zero,
      ↓reduceIte, show a1 ≠ a0 by decide]
    refine ⟨by norm_num, by norm_num, by ring, trivial, by norm_num, by ring⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨hs20, hs21, hs10, hs11, _, _⟩
    set Q := (bellmanKL counterMDP 1 π_next π_prev)^[r + 1] q_prev
    have hE2 : expectedQ π_next Q s2 = 0 := by
      simp [expectedQ, Fin.sum_univ_two, hs20, hs21]
    have hE1' : expectedQ π_next Q s1 = Q s1 a0 := by
      unfold expectedQ
      rw [Fin.sum_univ_two, hs11, ← add_mul]
      have hsum : π_next.prob s1 0 + π_next.prob s1 1 = 1 := by
        simpa [Fin.sum_univ_two] using π_next.sum_one s1
      rw [hsum, one_mul]
    have hstep := alpha_step r
    simp only [bellmanKL_counter, nextState, counterR_s2, counterR_s1, counterR_s0_a0,
      counterR_s0_a1, hkl2, hkl1, hE2, hE1', ↓reduceIte, show a1 ≠ a0 by decide]
    refine ⟨by norm_num, by norm_num, ?_, trivial, by norm_num, by ring⟩
    rw [hs10]
    have hpow : γ0 ^ (r + 2) = γ0 * γ0 ^ (r + 1) := by rw [pow_succ']
    calc 0 + γ0 * (γ0 ^ (r + 1) * vSeq m (k + 1) - alpha (r + 1) * dSeq (k + 1) +
            (-1 : ℝ) ^ k * γ0 ^ (r + 1) * Lconst - dSeq (k + 1))
        = (γ0 * γ0 ^ (r + 1)) * vSeq m (k + 1) - (γ0 * alpha (r + 1) + γ0) * dSeq (k + 1) +
            (-1 : ℝ) ^ k * (γ0 * γ0 ^ (r + 1)) * Lconst := by ring
      _ = γ0 ^ (r + 2) * vSeq m (k + 1) - alpha (r + 2) * dSeq (k + 1) +
            (-1 : ℝ) ^ k * γ0 ^ (r + 2) * Lconst := by rw [hpow, hstep]

lemma contraction_bound (m k r : ℕ) (hv : |vSeq m (k + 1)| ≤ 9 * Lconst) :
    |γ0 ^ (r + 1) * vSeq m (k + 1) - alpha (r + 1) * dSeq (k + 1) +
      (-1 : ℝ) ^ k * γ0 ^ (r + 1) * Lconst| ≤ 9 * Lconst := by
  have hγp : 0 ≤ γ0 ^ (r + 1) := pow_nonneg (by norm_num [γ0]) (r + 1)
  have hsplit :
      γ0 ^ (r + 1) * vSeq m (k + 1) - alpha (r + 1) * dSeq (k + 1) +
        (-1 : ℝ) ^ k * γ0 ^ (r + 1) * Lconst =
      γ0 ^ (r + 1) * vSeq m (k + 1) +
        (-alpha (r + 1) * dSeq (k + 1) + (-1 : ℝ) ^ k * γ0 ^ (r + 1) * Lconst) := by ring
  rw [hsplit]
  have h1 : |γ0 ^ (r + 1) * vSeq m (k + 1)| ≤ γ0 ^ (r + 1) * (9 * Lconst) := by
    rw [abs_mul, abs_of_nonneg hγp]
    exact mul_le_mul_of_nonneg_left hv hγp
  have h2 := aux_term_bound r k
  have hcomb :
      γ0 ^ (r + 1) * (9 * Lconst) + γ0 * (1 - γ0 ^ (r + 1)) / (1 - γ0) * Lconst =
        9 * Lconst := by
    unfold γ0
    ring
  calc |γ0 ^ (r + 1) * vSeq m (k + 1) +
          (-alpha (r + 1) * dSeq (k + 1) + (-1 : ℝ) ^ k * γ0 ^ (r + 1) * Lconst)|
      ≤ |γ0 ^ (r + 1) * vSeq m (k + 1)| +
          |-alpha (r + 1) * dSeq (k + 1) + (-1 : ℝ) ^ k * γ0 ^ (r + 1) * Lconst| :=
        abs_add_le _ _
    _ ≤ γ0 ^ (r + 1) * (9 * Lconst) + γ0 * (1 - γ0 ^ (r + 1)) / (1 - γ0) * Lconst :=
        add_le_add h1 h2
    _ = 9 * Lconst := hcomb

def TrajInvariant (m k : ℕ) : Prop :=
  let π := (counterTraj m (k + 1)).1
  let q := (counterTraj m (k + 1)).2
  -- (a) state s2
  (q s2 a0 = 0 ∧ q s2 a1 = 0 ∧ π.prob s2 a0 = 1 / 2 ∧ π.prob s2 a1 = 1 / 2) ∧
  -- (b) policy at s1
  ((k % 2 = 0 → π.prob s1 a0 = 1 / 2 ∧ π.prob s1 a1 = 1 / 2) ∧
   (k % 2 = 1 → π.prob s1 a0 = p0 ∧ π.prob s1 a1 = p1)) ∧
  -- (c) value at s1
  (q s1 a0 = vSeq m (k + 1) + (-1 : ℝ) ^ k ∧ q s1 a1 = vSeq m (k + 1) - (-1 : ℝ) ^ k) ∧
  -- (d) uniform bound on v_j
  (|vSeq m (k + 1)| ≤ 9 * Lconst) ∧
  -- (e) value at s0
  (q s0 a0 = 1 + vSeq m (k + 1) ∧ q s0 a1 = 0) ∧
  -- (f) value at sPre
  (q sPre a0 = q sPre a1 ∧ |q sPre a0| ≤ (9 / 5 : ℝ) * (1 + 9 * Lconst)) ∧
  -- (g) log-odds at s0
  (Real.log (π.prob s0 a0 / π.prob s0 a1) = ∑ i ∈ Finset.range k, (1 + vSeq m (i + 1)))

theorem traj_invariant (m : ℕ) (hm : 2 ≤ m) : ∀ k : ℕ, TrajInvariant m k := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  intro k
  induction k with
  | zero =>
    have hπ1 : ∀ s a, (counterTraj (m' + 2) 1).1.prob s a = 1 / 2 := fun s a =>
      softmaxUpdate_uniform_zero s a
    have hπ0 : ∀ s a, (counterTraj (m' + 2) 0).1.prob s a = 1 / 2 := fun s a =>
      uniform_counter_probs s a
    have hQ := base_bellman_iter (counterTraj (m' + 2) 1).1 (counterTraj (m' + 2) 0).1 hπ1 hπ0 m'
    rcases hQ with ⟨hs20, hs21, hs10, hs11, hs00, hs01, hsp0, hsp1⟩
    have hq1 : ∀ s a, (counterTraj (m' + 2) 1).2 s a =
        (bellmanKL counterMDP 1 (counterTraj (m' + 2) 1).1 (counterTraj (m' + 2) 0).1)^[m' + 2]
          (fun _ _ => 0) s a + counterEps 1 s a := fun _ _ => rfl
    have hLpos : 0 < Lconst := by linarith [Lconst_gt]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by simp [hq1, hs20, counterEps_s2], by simp [hq1, hs21, counterEps_s2],
        hπ1 s2 a0, hπ1 s2 a1⟩
    · refine ⟨fun _ => ⟨hπ1 s1 a0, hπ1 s1 a1⟩, fun h => by omega⟩
    · refine ⟨?_, ?_⟩
      · simp [hq1, hs10, counterEps_s1_a0, vSeq]
      · simp [hq1, hs11, counterEps_s1_a1, vSeq]
    · simp only [vSeq, abs_zero]
      linarith
    · refine ⟨by simp [hq1, hs00, counterEps_s0, vSeq], by simp [hq1, hs01, counterEps_s0]⟩
    · refine ⟨?_, ?_⟩
      · simp [hq1, hsp0, hsp1, counterEps_sPre]
      · simp only [hq1, hsp0, counterEps_sPre, add_zero]
        rw [abs_of_nonneg (by norm_num)]
        linarith
    · simp only [Finset.range_zero, Finset.sum_empty, hπ1 s0 a0, hπ1 s0 a1]
      norm_num
  | succ k ih =>
    rcases ih with ⟨⟨hq20, hq21, hπ20, hπ21⟩, ⟨hπ1_even, hπ1_odd⟩, ⟨hq10, hq11⟩, hv_bd,
      ⟨hq00, hq01⟩, _, hlog0⟩
    set π_prev := (counterTraj (m' + 2) (k + 1)).1
    set q_prev := (counterTraj (m' + 2) (k + 1)).2
    set π_next := softmaxUpdate 1 π_prev q_prev
    have hπ_next_eq : (counterTraj (m' + 2) (k + 2)).1 = π_next := rfl
    have hq_next_eq : ∀ s a, (counterTraj (m' + 2) (k + 2)).2 s a =
        (bellmanKL counterMDP 1 π_next π_prev)^[m' + 2] q_prev s a +
          counterEps (k + 2) s a := fun _ _ => rfl
    -- Step 1: policy updates at s2, s1, s0.
    have hπn2 : π_next.prob s2 a0 = 1 / 2 ∧ π_next.prob s2 a1 = 1 / 2 := by
      have hden : softmaxDen 1 π_prev q_prev s2 = 1 := by
        simp [softmaxDen, Fin.sum_univ_two, hπ20, hπ21, hq20, hq21]
        norm_num
      constructor <;> simp [π_next, softmaxUpdate, hden, hπ20, hπ21, hq20, hq21]
    have hπn1 :
        ((k + 1) % 2 = 0 → π_next.prob s1 a0 = 1 / 2 ∧ π_next.prob s1 a1 = 1 / 2) ∧
        ((k + 1) % 2 = 1 → π_next.prob s1 a0 = p0 ∧ π_next.prob s1 a1 = p1) := by
      have hev : Real.exp (vSeq (m' + 2) (k + 1)) > 0 := Real.exp_pos _
      have he1 : Real.exp 1 > 0 := Real.exp_pos 1
      have hem1 : Real.exp (-1) > 0 := Real.exp_pos (-1)
      have hsum_exp : Real.exp 1 + Real.exp (-1) ≠ 0 := (add_pos he1 hem1).ne'
      constructor
      · intro hmod
        have hkodd : k % 2 = 1 := by omega
        obtain ⟨hp0, hp1⟩ := hπ1_odd hkodd
        have hpow : (-1 : ℝ) ^ k = -1 := by
          rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
          · omega
          · subst hq; rw [pow_succ, pow_mul]; norm_num
        have hq10' : q_prev s1 a0 = vSeq (m' + 2) (k + 1) + (-1) := by rw [hq10, hpow]
        have hq11' : q_prev s1 a1 = vSeq (m' + 2) (k + 1) + 1 := by rw [hq11, hpow]; ring
        have heq0 :
            π_prev.prob s1 a0 * Real.exp (q_prev s1 a0 / 1) =
              Real.exp (vSeq (m' + 2) (k + 1)) / (Real.exp 1 + Real.exp (-1)) := by
          rw [hp0, hq10', div_one, Real.exp_add]
          unfold p0
          have hcancel : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
          calc Real.exp 1 / (Real.exp 1 + Real.exp (-1)) *
                (Real.exp (vSeq (m' + 2) (k + 1)) * Real.exp (-1))
              = (Real.exp 1 * Real.exp (-1)) * Real.exp (vSeq (m' + 2) (k + 1)) /
                  (Real.exp 1 + Real.exp (-1)) := by ring
            _ = Real.exp (vSeq (m' + 2) (k + 1)) / (Real.exp 1 + Real.exp (-1)) := by
                rw [hcancel, one_mul]
        have heq1 :
            π_prev.prob s1 a1 * Real.exp (q_prev s1 a1 / 1) =
              Real.exp (vSeq (m' + 2) (k + 1)) / (Real.exp 1 + Real.exp (-1)) := by
          rw [hp1, hq11', div_one, Real.exp_add]
          unfold p1
          have hcancel : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
          calc Real.exp (-1) / (Real.exp 1 + Real.exp (-1)) *
                (Real.exp (vSeq (m' + 2) (k + 1)) * Real.exp 1)
              = (Real.exp (-1) * Real.exp 1) * Real.exp (vSeq (m' + 2) (k + 1)) /
                  (Real.exp 1 + Real.exp (-1)) := by ring
            _ = Real.exp (vSeq (m' + 2) (k + 1)) / (Real.exp 1 + Real.exp (-1)) := by
                rw [hcancel, one_mul]
        have hden :
            softmaxDen 1 π_prev q_prev s1 =
              2 * (Real.exp (vSeq (m' + 2) (k + 1)) / (Real.exp 1 + Real.exp (-1))) := by
          unfold softmaxDen
          rw [Fin.sum_univ_two, heq0, heq1]
          ring
        have htne : Real.exp (vSeq (m' + 2) (k + 1)) / (Real.exp 1 + Real.exp (-1)) ≠ 0 :=
          (div_pos hev (add_pos he1 hem1)).ne'
        constructor
        · change (π_prev.prob s1 a0 * Real.exp (q_prev s1 a0 / 1)) /
              softmaxDen 1 π_prev q_prev s1 = 1 / 2
          rw [heq0, hden]
          field_simp [htne]
        · change (π_prev.prob s1 a1 * Real.exp (q_prev s1 a1 / 1)) /
              softmaxDen 1 π_prev q_prev s1 = 1 / 2
          rw [heq1, hden]
          field_simp [htne]
      · intro hmod
        have hkeven : k % 2 = 0 := by omega
        obtain ⟨hu0, hu1⟩ := hπ1_even hkeven
        have hpow : (-1 : ℝ) ^ k = 1 := by
          rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
          · subst hq; rw [← two_mul, pow_mul]; norm_num
          · omega
        have hq10' : q_prev s1 a0 = vSeq (m' + 2) (k + 1) + 1 := by rw [hq10, hpow]
        have hq11' : q_prev s1 a1 = vSeq (m' + 2) (k + 1) + (-1) := by rw [hq11, hpow]; ring
        have heq0 :
            π_prev.prob s1 a0 * Real.exp (q_prev s1 a0 / 1) =
              (1 / 2) * Real.exp (vSeq (m' + 2) (k + 1)) * Real.exp 1 := by
          rw [hu0, hq10', div_one, Real.exp_add]
          ring
        have heq1 :
            π_prev.prob s1 a1 * Real.exp (q_prev s1 a1 / 1) =
              (1 / 2) * Real.exp (vSeq (m' + 2) (k + 1)) * Real.exp (-1) := by
          rw [hu1, hq11', div_one, Real.exp_add]
          ring
        have hden :
            softmaxDen 1 π_prev q_prev s1 =
              (1 / 2) * Real.exp (vSeq (m' + 2) (k + 1)) * (Real.exp 1 + Real.exp (-1)) := by
          unfold softmaxDen
          rw [Fin.sum_univ_two, heq0, heq1]
          ring
        constructor
        · change (π_prev.prob s1 a0 * Real.exp (q_prev s1 a0 / 1)) /
              softmaxDen 1 π_prev q_prev s1 = p0
          rw [heq0, hden]
          unfold p0
          field_simp [hev.ne', hsum_exp]
        · change (π_prev.prob s1 a1 * Real.exp (q_prev s1 a1 / 1)) /
              softmaxDen 1 π_prev q_prev s1 = p1
          rw [heq1, hden]
          unfold p1
          field_simp [hev.ne', hsum_exp]
    have hlog0_next :
        Real.log (π_next.prob s0 a0 / π_next.prob s0 a1) =
          ∑ i ∈ Finset.range (k + 1), (1 + vSeq (m' + 2) (i + 1)) := by
      have hZ : softmaxDen 1 π_prev q_prev s0 ≠ 0 := (softmaxDen_pos 1 π_prev q_prev s0).ne'
      have hratio :
          π_next.prob s0 a0 / π_next.prob s0 a1 =
            (π_prev.prob s0 a0 / π_prev.prob s0 a1) * Real.exp (1 + vSeq (m' + 2) (k + 1)) := by
        change ((π_prev.prob s0 a0 * Real.exp (q_prev s0 a0 / 1)) / softmaxDen 1 π_prev q_prev s0) /
            ((π_prev.prob s0 a1 * Real.exp (q_prev s0 a1 / 1)) / softmaxDen 1 π_prev q_prev s0) = _
        rw [hq00, hq01, div_one, zero_div, Real.exp_zero, mul_one]
        field_simp [hZ, (π_prev.prob_pos s0 a1).ne']
      rw [hratio, Real.log_mul (div_pos (π_prev.prob_pos s0 a0) (π_prev.prob_pos s0 a1)).ne'
            (Real.exp_pos _).ne',
          Real.log_exp, hlog0, Finset.sum_range_succ]
    -- Step 2: divergences at s2 and s1, and first-step backup at s1.
    have hkl2 : klDiv π_next π_prev s2 = 0 :=
      klDiv_same_fin2 π_next π_prev s2 (by rw [hπn2.1, hπ20]) (by rw [hπn2.2, hπ21])
    have hkl1_and_E1 :
        klDiv π_next π_prev s1 = dSeq (k + 1) ∧
        expectedQ π_next q_prev s1 - klDiv π_next π_prev s1 =
          vSeq (m' + 2) (k + 1) + (-1 : ℝ) ^ k * Lconst := by
      rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hkeven : k % 2 = 0 := by omega
        have hk1odd : (k + 1) % 2 = 1 := by omega
        obtain ⟨hu0, hu1⟩ := hπ1_even hkeven
        obtain ⟨hp0, hp1⟩ := hπn1.2 hk1odd
        have hpow : (-1 : ℝ) ^ k = 1 := by
          subst hq; rw [← two_mul, pow_mul]; norm_num
        have hkl1 : klDiv π_next π_prev s1 = dSeq (k + 1) := by
          simp only [dSeq, hk1odd, ↓reduceIte, klDiv, Fin.sum_univ_two, hp0, hp1, hu0, hu1, dOdd]
        refine ⟨hkl1, ?_⟩
        rw [hkl1]
        simp only [dSeq, hk1odd, ↓reduceIte, expectedQ, Fin.sum_univ_two, hp0, hp1,
          hq10, hq11, hpow, dOdd_eq]
        have h1 := p0_add_p1
        have h2 := p0_sub_p1
        calc p0 * (vSeq (m' + 2) (k + 1) + 1) + p1 * (vSeq (m' + 2) (k + 1) - 1) - (tanh1 - Lconst)
            = (p0 + p1) * vSeq (m' + 2) (k + 1) + (p0 - p1) - (tanh1 - Lconst) := by ring
          _ = vSeq (m' + 2) (k + 1) + 1 * Lconst := by rw [h1, h2]; ring
      · have hkodd : k % 2 = 1 := by omega
        have hk1even : (k + 1) % 2 = 0 := by omega
        obtain ⟨hp0, hp1⟩ := hπ1_odd hkodd
        obtain ⟨hu0, hu1⟩ := hπn1.1 hk1even
        have hpow : (-1 : ℝ) ^ k = -1 := by
          subst hq; rw [pow_succ, pow_mul]; norm_num
        have hkl1 : klDiv π_next π_prev s1 = dSeq (k + 1) := by
          simp only [dSeq, hk1even, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte,
            klDiv, Fin.sum_univ_two, hp0, hp1, hu0, hu1, dEven]
        refine ⟨hkl1, ?_⟩
        rw [hkl1]
        simp only [dSeq, hk1even, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte,
          expectedQ, Fin.sum_univ_two, hu0, hu1, hq10, hq11, hpow, dEven_eq]
        ring
    -- Step 3: inner induction for r = m' + 1 (t = m' + 2) and r = m' (t = m' + 1).
    have hinner := inner_bellman_iter (m' + 2) k π_next π_prev q_prev hkl2
      hkl1_and_E1.1 hq20 hq21 hkl1_and_E1.2
    have hQm := hinner (m' + 1)
    have hQm1 := hinner m'
    rcases hQm with ⟨hQm_s20, hQm_s21, hQm_s10, hQm_s11, hQm_s01, hQm_s00⟩
    rcases hQm1 with ⟨_, _, hQm1_s10, _, hQm1_s01, hQm1_s00⟩
    have hQm_s10_v :
        (bellmanKL counterMDP 1 π_next π_prev)^[m' + 2] q_prev s1 a0 =
          vSeq (m' + 2) (k + 2) := by
      simpa [vSeq] using hQm_s10
    have hv_next_bd : |vSeq (m' + 2) (k + 2)| ≤ 9 * Lconst := by
      rw [← hQm_s10_v, hQm_s10]
      exact contraction_bound (m' + 2) k (m' + 1) hv_bd
    -- Step 4: bound at sPre using m - 1 = m' + 1 >= 1.
    have hsPre_eq_and_bd :
        (counterTraj (m' + 2) (k + 2)).2 sPre a0 = (counterTraj (m' + 2) (k + 2)).2 sPre a1 ∧
        |(counterTraj (m' + 2) (k + 2)).2 sPre a0| ≤ (9 / 5 : ℝ) * (1 + 9 * Lconst) := by
      set Qprev := (bellmanKL counterMDP 1 π_next π_prev)^[m' + 1] q_prev
      have hstep : ∀ a : Fin 2,
          (counterTraj (m' + 2) (k + 2)).2 sPre a =
            γ0 * (π_next.prob s0 a0 * Qprev s0 a0 - klDiv π_next π_prev s0) := by
        intro a
        rw [hq_next_eq, show m' + 2 = (m' + 1) + 1 by rfl, Function.iterate_succ_apply',
          bellmanKL_counter, counterR_sPre, counterEps_sPre]
        simp only [nextState, expectedQ, Fin.sum_univ_two, add_zero, zero_add]
        change γ0 * (π_next.prob s0 a0 * Qprev s0 a0 + π_next.prob s0 a1 * Qprev s0 a1 -
            klDiv π_next π_prev s0) = _
        rw [hQm1_s01, mul_zero, add_zero]
      refine ⟨by rw [hstep a0, hstep a1], ?_⟩
      rw [hstep a0]
      have hQs1_bd : |Qprev s1 a0| ≤ 9 * Lconst := by
        rw [hQm1_s10]
        exact contraction_bound (m' + 2) k m' hv_bd
      have hQs0_bd : |Qprev s0 a0| ≤ 1 + 9 * Lconst := by
        rw [hQm1_s00]
        calc |1 + Qprev s1 a0| ≤ |1| + |Qprev s1 a0| := abs_add_le _ _
          _ ≤ 1 + 9 * Lconst := by norm_num; exact hQs1_bd
      have hπ0_pos : 0 ≤ π_next.prob s0 a0 := (π_next.prob_pos s0 a0).le
      have hπ0_le1 : π_next.prob s0 a0 ≤ 1 := by
        have hs : π_next.prob s0 a0 + π_next.prob s0 a1 = 1 := by
          simpa [Fin.sum_univ_two] using π_next.sum_one s0
        linarith [π_next.prob_pos s0 a1]
      have hterm1 : |π_next.prob s0 a0 * Qprev s0 a0| ≤ 1 + 9 * Lconst := by
        rw [abs_mul, abs_of_nonneg hπ0_pos]
        calc π_next.prob s0 a0 * |Qprev s0 a0|
            ≤ 1 * |Qprev s0 a0| := mul_le_mul_of_nonneg_right hπ0_le1 (abs_nonneg _)
          _ = |Qprev s0 a0| := one_mul _
          _ ≤ 1 + 9 * Lconst := hQs0_bd
      have hkl0_nonneg : 0 ≤ klDiv π_next π_prev s0 := klDiv_nonneg π_next π_prev s0
      have hkl0_le : klDiv π_next π_prev s0 ≤ 1 + 9 * Lconst := by
        calc klDiv π_next π_prev s0
            ≤ |q_prev s0 a0 - q_prev s0 a1| := klDiv_softmax_le_osc π_prev q_prev s0
          _ = |1 + vSeq (m' + 2) (k + 1)| := by rw [hq00, hq01, sub_zero]
          _ ≤ |1| + |vSeq (m' + 2) (k + 1)| := abs_add_le _ _
          _ ≤ 1 + 9 * Lconst := by norm_num; exact hv_bd
      have hterm2 : |klDiv π_next π_prev s0| ≤ 1 + 9 * Lconst := by
        rw [abs_of_nonneg hkl0_nonneg]
        exact hkl0_le
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < γ0 by norm_num [γ0])]
      have hsub : |π_next.prob s0 a0 * Qprev s0 a0 - klDiv π_next π_prev s0| ≤
          2 * (1 + 9 * Lconst) := by
        calc |π_next.prob s0 a0 * Qprev s0 a0 - klDiv π_next π_prev s0|
            ≤ |π_next.prob s0 a0 * Qprev s0 a0| + |klDiv π_next π_prev s0| := abs_sub _ _
          _ ≤ (1 + 9 * Lconst) + (1 + 9 * Lconst) := add_le_add hterm1 hterm2
          _ = 2 * (1 + 9 * Lconst) := by ring
      have hγ_mul : γ0 * (2 * (1 + 9 * Lconst)) = (9 / 5 : ℝ) * (1 + 9 * Lconst) := by
        unfold γ0; ring
      linarith [mul_le_mul_of_nonneg_left hsub (show (0 : ℝ) ≤ γ0 by norm_num [γ0])]
    -- Assemble all parts (a)-(g) for k + 1.
    refine ⟨?_, ?_, ?_, hv_next_bd, ?_, hsPre_eq_and_bd, hlog0_next⟩
    · refine ⟨by simp [hq_next_eq, hQm_s20, counterEps_s2],
        by simp [hq_next_eq, hQm_s21, counterEps_s2], hπn2.1, hπn2.2⟩
    · exact hπn1
    · refine ⟨?_, ?_⟩
      · simp [hq_next_eq, hQm_s10_v, counterEps_s1_a0]
      · simp [hq_next_eq, hQm_s11, hQm_s10_v, counterEps_s1_a1, sub_eq_add_neg]
    · refine ⟨by simp [hq_next_eq, hQm_s00, hQm_s10_v, counterEps_s0],
        by simp [hq_next_eq, hQm_s01, counterEps_s0]⟩

theorem traj_strictly_admissible (m : ℕ) (hm : 2 ≤ m) :
    ∀ j : ℕ, infNorm (counterTraj m j).2 < counterMDP.R / (1 - counterMDP.γ) := by
  have hceil : counterMDP.R / (1 - counterMDP.γ) = 10 := by norm_num [counterMDP, γ0]
  rw [hceil]
  intro j
  cases j with
  | zero =>
    change infNorm (fun (_ : Fin 4) (_ : Fin 2) => (0 : ℝ)) < 10
    rw [infNorm_zero]
    norm_num
  | succ k =>
    have hinv := traj_invariant m hm k
    rcases hinv with ⟨⟨hq20, hq21, _, _⟩, _, ⟨hq10, hq11⟩, hv_bd, ⟨hq00, hq01⟩, ⟨hsp_eq, hsp_bd⟩, _⟩
    have hLlt : Lconst < 1 / 2 := Lconst_lt
    have hv_lt : |vSeq m (k + 1)| < 9 / 2 := by linarith
    have hpow_abs : |(-1 : ℝ) ^ k| = 1 := by simp
    rw [infNorm_lt_iff]
    intro s a
    match s, a with
    | 0, 0 => linarith
    | 0, 1 => rw [← hsp_eq]; linarith
    | 1, 0 =>
      rw [hq00]
      have h : |1 + vSeq m (k + 1)| ≤ |1| + |vSeq m (k + 1)| := abs_add_le _ _
      norm_num at h
      linarith
    | 1, 1 => rw [hq01]; norm_num
    | 2, 0 =>
      rw [hq10]
      have h : |vSeq m (k + 1) + (-1 : ℝ) ^ k| ≤ |vSeq m (k + 1)| + |(-1 : ℝ) ^ k| :=
        abs_add_le _ _
      rw [hpow_abs] at h
      linarith
    | 2, 1 =>
      rw [hq11]
      have h : |vSeq m (k + 1) - (-1 : ℝ) ^ k| ≤ |vSeq m (k + 1)| + |(-1 : ℝ) ^ k| :=
        abs_sub _ _
      rw [hpow_abs] at h
      linarith
    | 3, 0 => rw [hq20]; norm_num
    | 3, 1 => rw [hq21]; norm_num

-- Section 8: Zero signed error average and persistent negative drift (Lemma 6).

lemma sum_range_two_mul (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), f k = ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

lemma sum_Icc_one_eq_range (f : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, f j = ∑ i ∈ Finset.range k, f (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih, Finset.sum_range_succ, add_comm]

theorem eps_sum_even_zero (n : ℕ) (s : Fin 4) (a : Fin 2) :
    ∑ j ∈ Finset.Icc 1 (2 * n), counterEps j s a = 0 := by
  rw [sum_Icc_one_eq_range, sum_range_two_mul]
  apply Finset.sum_eq_zero
  intro i _
  have h1 : (-1 : ℝ) ^ (2 * i) = 1 := by rw [pow_mul]; norm_num
  have h2 : (-1 : ℝ) ^ (2 * i + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  simp only [counterEps]
  split_ifs
  · rw [h1, h2]; ring
  · rw [h1, h2]; ring
  · ring

lemma sum_alt_two_mul (n : ℕ) : ∑ k ∈ Finset.range (2 * n), (-1 : ℝ) ^ k = 0 := by
  rw [sum_range_two_mul]
  apply Finset.sum_eq_zero
  intro i _
  rw [pow_succ, pow_mul]
  norm_num

lemma sum_dSeq_two_mul (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), dSeq (k + 1) = (n : ℝ) * tanh1 := by
  rw [sum_range_two_mul]
  have hpair : ∀ i : ℕ, dSeq (2 * i + 1) + dSeq (2 * i + 1 + 1) = tanh1 := by
    intro i
    have hm1 : (2 * i + 1) % 2 = 1 := by omega
    have hm2 : (2 * i + 1 + 1) % 2 = 0 := by omega
    simp only [dSeq, hm1, hm2, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
    exact dOdd_add_dEven
  simp [hpair]

lemma sum_vSeq_shift (m N : ℕ) :
    ∑ k ∈ Finset.range N, vSeq m (k + 2) =
      (∑ k ∈ Finset.range N, vSeq m (k + 1)) + vSeq m (N + 1) := by
  induction N with
  | zero => simp [vSeq]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]

lemma sum_vSeq_exact (m n : ℕ) :
    (1 - γ0 ^ m) * (∑ k ∈ Finset.range (2 * n), vSeq m (k + 1)) + vSeq m (2 * n + 1) =
      -(n : ℝ) * alpha m * tanh1 := by
  have hrec : ∀ k : ℕ,
      vSeq m (k + 2) - γ0 ^ m * vSeq m (k + 1) =
        -alpha m * dSeq (k + 1) + (-1 : ℝ) ^ k * γ0 ^ m * Lconst := by
    intro k
    simp only [vSeq]
    ring
  have hsum_eq :
      ∑ k ∈ Finset.range (2 * n), (vSeq m (k + 2) - γ0 ^ m * vSeq m (k + 1)) =
      ∑ k ∈ Finset.range (2 * n),
        (-alpha m * dSeq (k + 1) + (-1 : ℝ) ^ k * γ0 ^ m * Lconst) :=
    Finset.sum_congr rfl (fun k _ => hrec k)
  have hlhs :
      ∑ k ∈ Finset.range (2 * n), (vSeq m (k + 2) - γ0 ^ m * vSeq m (k + 1)) =
        (1 - γ0 ^ m) * (∑ k ∈ Finset.range (2 * n), vSeq m (k + 1)) + vSeq m (2 * n + 1) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_vSeq_shift]
    ring
  have hrhs :
      ∑ k ∈ Finset.range (2 * n),
        (-alpha m * dSeq (k + 1) + (-1 : ℝ) ^ k * γ0 ^ m * Lconst) =
      -(n : ℝ) * alpha m * tanh1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_dSeq_two_mul]
    have hzero : ∑ k ∈ Finset.range (2 * n), (-1 : ℝ) ^ k * γ0 ^ m * Lconst = 0 := by
      have hfactor :
          ∑ k ∈ Finset.range (2 * n), (-1 : ℝ) ^ k * γ0 ^ m * Lconst =
            (∑ k ∈ Finset.range (2 * n), (-1 : ℝ) ^ k) * (γ0 ^ m * Lconst) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hfactor, sum_alt_two_mul, zero_mul]
    rw [hzero]
    ring
  linarith

lemma alpha_ratio_lower (m : ℕ) (hm : 2 ≤ m) :
    (90 / 19 : ℝ) ≤ alpha m / (1 - γ0 ^ m) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hγ_pos : (0 : ℝ) < γ0 := by norm_num [γ0]
  have hγ_lt1 : γ0 < 1 := by norm_num [γ0]
  have hpow_lt1 : γ0 ^ (m' + 2) < 1 := pow_lt_one₀ hγ_pos.le hγ_lt1 (by omega)
  have hden_pos : 0 < 1 - γ0 ^ (m' + 2) := sub_pos.mpr hpow_lt1
  have hpow_le1 : γ0 ^ m' ≤ 1 := pow_le_one₀ hγ_pos.le hγ_lt1.le
  have hident :
      (1 - γ0 ^ (m' + 1)) * (1 + γ0) - (1 - γ0 ^ (m' + 2)) = γ0 * (1 - γ0 ^ m') := by
    rw [pow_succ, pow_succ]
    ring
  have hineq : 1 - γ0 ^ (m' + 2) ≤ (1 - γ0 ^ (m' + 1)) * (1 + γ0) := by
    have hnn : 0 ≤ γ0 * (1 - γ0 ^ m') := mul_nonneg hγ_pos.le (sub_nonneg.mpr hpow_le1)
    linarith
  rw [le_div_iff₀ hden_pos]
  simp only [alpha]
  have h1pγ : (1 + γ0 : ℝ) = 19 / 10 := by norm_num [γ0]
  have h9 : γ0 / (1 - γ0) = 9 := by norm_num [γ0]
  have hrewrite : γ0 * (1 - γ0 ^ (m' + 1)) / (1 - γ0) = 9 * (1 - γ0 ^ (m' + 1)) := by
    rw [mul_div_right_comm, h9]
  rw [h1pγ] at hineq
  rw [hrewrite]
  linarith

theorem log_odds_upper (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((counterTraj m (2 * n)).1.prob s0 a0 / (counterTraj m (2 * n)).1.prob s0 a1) <
      -(3 / 2 : ℝ) * (n : ℝ) + 28 := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h2n_eq : 2 * (n' + 1) = (2 * n' + 1) + 1 := by omega
  have hinv_2n := traj_invariant m hm (2 * n' + 1)
  have hlog :
      Real.log ((counterTraj m (2 * (n' + 1))).1.prob s0 a0 /
          (counterTraj m (2 * (n' + 1))).1.prob s0 a1) =
        ∑ i ∈ Finset.range (2 * n' + 1), (1 + vSeq m (i + 1)) := by
    rw [h2n_eq]
    exact hinv_2n.2.2.2.2.2.2
  have hinv_2n_v : |vSeq m (2 * (n' + 1))| ≤ 9 * Lconst := by
    rw [h2n_eq]
    exact hinv_2n.2.2.2.1
  have hinv_2n1_v : |vSeq m (2 * (n' + 1) + 1)| ≤ 9 * Lconst :=
    (traj_invariant m hm (2 * (n' + 1))).2.2.2.1
  have hLlt : Lconst < 1 / 2 := Lconst_lt
  have hv2n_bd : |vSeq m (2 * (n' + 1))| < 9 / 2 := by linarith
  have hv2n1_bd : |vSeq m (2 * (n' + 1) + 1)| < 9 / 2 := by linarith
  have hden_ge : (19 / 100 : ℝ) ≤ 1 - γ0 ^ m := by
    have hle : γ0 ^ m ≤ γ0 ^ 2 := pow_le_pow_of_le_one (by norm_num [γ0]) (by norm_num [γ0]) hm
    have hsq : γ0 ^ 2 = 81 / 100 := by norm_num [γ0]
    linarith
  have hden_pos : 0 < 1 - γ0 ^ m := by linarith
  have hsum_split :
      ∑ i ∈ Finset.range (2 * n' + 1), (1 + vSeq m (i + 1)) =
        (2 * (n' + 1 : ℝ) - 1) +
          (∑ i ∈ Finset.range (2 * (n' + 1)), vSeq m (i + 1)) - vSeq m (2 * (n' + 1)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hsplit_v :
        ∑ i ∈ Finset.range (2 * (n' + 1)), vSeq m (i + 1) =
          (∑ i ∈ Finset.range (2 * n' + 1), vSeq m (i + 1)) + vSeq m (2 * (n' + 1)) := by
      rw [h2n_eq, Finset.sum_range_succ]
    push_cast
    linarith
  have hsum_v :
      ∑ i ∈ Finset.range (2 * (n' + 1)), vSeq m (i + 1) =
        -((n' + 1 : ℝ) * alpha m * tanh1 + vSeq m (2 * (n' + 1) + 1)) / (1 - γ0 ^ m) := by
    have hex := sum_vSeq_exact m (n' + 1)
    push_cast at hex
    rw [eq_div_iff hden_pos.ne']
    linarith
  have hlog_expanded :
      Real.log ((counterTraj m (2 * (n' + 1))).1.prob s0 a0 /
          (counterTraj m (2 * (n' + 1))).1.prob s0 a1) =
        (2 - (alpha m / (1 - γ0 ^ m)) * tanh1) * (n' + 1 : ℝ) -
          vSeq m (2 * (n' + 1) + 1) / (1 - γ0 ^ m) - 1 - vSeq m (2 * (n' + 1)) := by
    rw [hlog, hsum_split, hsum_v]
    field_simp [hden_pos.ne']
    ring
  have hslope : (7 / 2 : ℝ) < (alpha m / (1 - γ0 ^ m)) * tanh1 := by
    have hr := alpha_ratio_lower m hm
    have ht := tanh1_bounds.1
    nlinarith
  have hn_pos : (0 : ℝ) < (n' + 1 : ℝ) := by positivity
  have hdrift : (2 - (alpha m / (1 - γ0 ^ m)) * tanh1) * (n' + 1 : ℝ) <
      -(3 / 2 : ℝ) * (n' + 1 : ℝ) := by
    nlinarith
  have hrem1 : -vSeq m (2 * (n' + 1) + 1) / (1 - γ0 ^ m) < 450 / 19 := by
    have hnum : -vSeq m (2 * (n' + 1) + 1) < 9 / 2 := by
      linarith [(abs_lt.mp hv2n1_bd).1]
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  have hrem2 : -1 - vSeq m (2 * (n' + 1)) < 7 / 2 := by
    linarith [(abs_lt.mp hv2n_bd).1]
  rw [neg_div] at hrem1
  rw [hlog_expanded]
  push_cast
  linarith

theorem suboptimality_lower (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hn : 19 ≤ n) :
    (counterTraj m (2 * n)).1.prob s0 a0 < 1 / 2 ∧
    (9 / 20 : ℝ) <
      infNorm (fun s a => qStar counterMDP s a - qPi counterMDP (counterTraj m (2 * n)).1 s a) := by
  have hn1 : 1 ≤ n := by omega
  have hlog := log_odds_upper m hm n hn1
  have hn_cast : (19 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_neg :
      Real.log ((counterTraj m (2 * n)).1.prob s0 a0 /
        (counterTraj m (2 * n)).1.prob s0 a1) < 0 := by
    linarith
  set pA0 := (counterTraj m (2 * n)).1.prob s0 a0
  set pA1 := (counterTraj m (2 * n)).1.prob s0 a1
  have hp0 : 0 < pA0 := (counterTraj m (2 * n)).1.prob_pos s0 a0
  have hp1 : 0 < pA1 := (counterTraj m (2 * n)).1.prob_pos s0 a1
  have hratio_lt1 : pA0 / pA1 < 1 := by
    have hlt := Real.log_lt_iff_lt_exp (div_pos hp0 hp1) |>.mp hlog_neg
    simpa using hlt
  have hp_lt : pA0 < pA1 := (div_lt_one hp1).mp hratio_lt1
  have hsum : pA0 + pA1 = 1 := by
    simpa [Fin.sum_univ_two] using (counterTraj m (2 * n)).1.sum_one s0
  have hp_half : pA0 < 1 / 2 := by linarith
  refine ⟨hp_half, ?_⟩
  rw [qStar_sub_qPi_infNorm]
  unfold γ0
  linarith

-- Section 9: Main disproof theorems.

theorem frl_443_disproof_witness (m : ℕ) (hm : 2 ≤ m) (C_m : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧
      AdmissibleTrajectory counterMDP 1 m (fun _ _ => 0) counterEps k ∧
      infNorm (fun s a =>
        qStar counterMDP s a - qPi counterMDP (counterTraj m k).1 s a) >
      (C_m / (1 - counterMDP.γ)) *
        (infNorm (fun s a =>
            (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, counterEps j s a) +
          B_lam counterMDP 1 / (k : ℝ)) := by
  have hB_pos : 0 < B_lam counterMDP 1 := by
    unfold B_lam
    rw [counterMDP_R, counterMDP_γ]
    unfold γ0
    have hlog_nn : 0 ≤ Real.log (Fintype.card (Fin 2) : ℝ) := by
      apply Real.log_nonneg
      norm_num
    have hden : (1 - 9 / 10 : ℝ) = 1 / 10 := by norm_num
    rw [hden]
    linarith
  have hB_lt : B_lam counterMDP 1 < 20 := by
    unfold B_lam
    rw [counterMDP_R, counterMDP_γ]
    unfold γ0
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
    have hden : (1 - 9 / 10 : ℝ) = 1 / 10 := by norm_num
    rw [hcard, hden]
    linarith [log_two_lt_one]
  have heps_avg_zero : ∀ n : ℕ,
      infNorm (fun s a => (1 / ((2 * n : ℕ) : ℝ)) *
        ∑ j ∈ Finset.Icc 1 (2 * n), counterEps j s a) = 0 := by
    intro n
    have hfun :
        (fun s a => (1 / ((2 * n : ℕ) : ℝ)) *
          ∑ j ∈ Finset.Icc 1 (2 * n), counterEps j s a) =
        (fun _ _ => (0 : ℝ)) := by
      funext s a
      rw [eps_sum_even_zero n s a, mul_zero]
    rw [hfun, infNorm_zero]
  by_cases hC : C_m ≤ 0
  · refine ⟨38, by omega, ?_, ?_⟩
    · intro j _
      exact (traj_strictly_admissible m hm j).le
    · have h38 : (38 : ℕ) = 2 * 19 := by norm_num
      rw [h38, heps_avg_zero 19, zero_add]
      have hlhs := (suboptimality_lower m hm 19 (by omega)).2
      have hden : 1 - counterMDP.γ = 1 / 10 := by norm_num [counterMDP, γ0]
      rw [hden]
      have hrhs_le : (C_m / (1 / 10 : ℝ)) * (B_lam counterMDP 1 / ((2 * 19 : ℕ) : ℝ)) ≤ 0 := by
        apply mul_nonpos_of_nonpos_of_nonneg
        · linarith
        · exact div_nonneg hB_pos.le (by positivity)
      linarith
  · push_neg at hC
    set n : ℕ := max 19 (Nat.floor (250 * C_m) + 1)
    have hn19 : 19 ≤ n := le_max_left _ _
    have hn_gt : 250 * C_m < (n : ℝ) := by
      have hfl : 250 * C_m < ((Nat.floor (250 * C_m) + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one (250 * C_m)
      have hle : ((Nat.floor (250 * C_m) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_max_right 19 (Nat.floor (250 * C_m) + 1)
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : (19 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn19
      linarith
    refine ⟨2 * n, by omega, ?_, ?_⟩
    · intro j _
      exact (traj_strictly_admissible m hm j).le
    · rw [heps_avg_zero n, zero_add]
      have hlhs := (suboptimality_lower m hm n hn19).2
      have hden : 1 - counterMDP.γ = 1 / 10 := by norm_num [counterMDP, γ0]
      rw [hden]
      have hrhs_eq :
          (C_m / (1 / 10 : ℝ)) * (B_lam counterMDP 1 / ((2 * n : ℕ) : ℝ)) =
            5 * C_m * B_lam counterMDP 1 / (n : ℝ) := by
        push_cast
        field_simp [hn_pos.ne']
        ring
      rw [hrhs_eq]
      have hrhs_lt : 5 * C_m * B_lam counterMDP 1 / (n : ℝ) < 2 / 5 := by
        rw [div_lt_iff₀ hn_pos]
        nlinarith
      linarith

theorem frl_443_disproof_general (m : ℕ) (hm : 2 ≤ m) :
    ¬ ∃ C_m : ℝ,
      ∀ (S A : Type) [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
        (M : FiniteMDP S A) (lam : ℝ), 0 < lam →
        ∀ (k : ℕ), 1 ≤ k →
        ∀ (q₀ : S → A → ℝ) (ε : ℕ → S → A → ℝ),
          AdmissibleTrajectory M lam m q₀ ε k →
          SignedErrorBound M lam C_m m q₀ ε k := by
  rintro ⟨C_m, hbound⟩
  obtain ⟨k, hk1, hadm, hgt⟩ := frl_443_disproof_witness m hm C_m
  have hle := hbound (Fin 4) (Fin 2) counterMDP 1 (by norm_num) k hk1 (fun _ _ => 0) counterEps hadm
  unfold SignedErrorBound at hle
  exact (not_le.mpr hgt) hle

end

end FrontierRL.RegularizedPI443

namespace FrontierRL.RegularizedPI443.Certificate

def bellmanFixedPoints : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A),
    (∀ (π : PosPolicy S A),
      bellmanEval M π (qPi M π) = qPi M π ∧
      ∀ q, bellmanEval M π q = q → q = qPi M π) ∧
    (bellmanOpt M (qStar M) = qStar M ∧
      ∀ q, bellmanOpt M q = q → q = qStar M)

theorem checkedBellmanFixedPoints : bellmanFixedPoints := by
  intro S A _ _ _ _ M
  exact ⟨fun π => ⟨qPi_isFixedPt M π, qPi_unique M π⟩,
    ⟨qStar_isFixedPt M, qStar_unique M⟩⟩

def counterInstance : Prop :=
  counterMDP.R = 1 ∧ infNorm counterMDP.r = 1 ∧
  counterMDP.γ = 9 / 10 ∧ 0 < counterMDP.γ ∧ counterMDP.γ < 1 ∧
  qStar counterMDP = counterQStar ∧
  (∀ π : PosPolicy (Fin 4) (Fin 2),
    qPi counterMDP π = counterQPi π ∧
    infNorm (fun s a => qStar counterMDP s a - qPi counterMDP π s a) =
      (9 / 10 : ℝ) * (1 - π.prob s0 a0))

theorem checkedCounterInstance : counterInstance :=
  ⟨rfl, counterR_infNorm, rfl, counterMDP.γ_pos, counterMDP.γ_lt_one, qStar_counterMDP,
    fun π => ⟨qPi_counterMDP π, qStar_sub_qPi_infNorm π⟩⟩

def elementaryBounds : Prop :=
  dOdd = tanh1 - Lconst ∧ dEven = Lconst ∧ dOdd + dEven = tanh1 ∧
  Real.log 2 < 1 ∧ (3 / 4 : ℝ) < tanh1 ∧ tanh1 < 4 / 5 ∧
  (2 / 5 : ℝ) < Lconst ∧ Lconst < 1 / 2 ∧
  (1 / 4 : ℝ) < dOdd ∧ dOdd < 2 / 5 ∧ (2 / 5 : ℝ) < dEven ∧ dEven < 1 / 2

theorem checkedElementaryBounds : elementaryBounds :=
  ⟨dOdd_eq, dEven_eq, dOdd_add_dEven, log_two_lt_one, tanh1_bounds.1, tanh1_bounds.2,
    Lconst_gt, Lconst_lt, dOdd_dEven_bounds.1, dOdd_dEven_bounds.2.1,
    dOdd_dEven_bounds.2.2.1, dOdd_dEven_bounds.2.2.2⟩

def trajectoryAndAdmissibility : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∀ k : ℕ, TrajInvariant m k) ∧
    (∀ j : ℕ, infNorm (counterTraj m j).2 < counterMDP.R / (1 - counterMDP.γ))

theorem checkedTrajectoryAndAdmissibility : trajectoryAndAdmissibility :=
  fun m hm => ⟨traj_invariant m hm, traj_strictly_admissible m hm⟩

def zeroSignedAverage : Prop :=
  ∀ n : ℕ, ∀ s : Fin 4, ∀ a : Fin 2,
    ∑ j ∈ Finset.Icc 1 (2 * n), counterEps j s a = 0

theorem checkedZeroSignedAverage : zeroSignedAverage := eps_sum_even_zero

def persistentNegativeDrift : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∀ n : ℕ, 1 ≤ n →
      Real.log ((counterTraj m (2 * n)).1.prob s0 a0 /
        (counterTraj m (2 * n)).1.prob s0 a1) < -(3 / 2 : ℝ) * (n : ℝ) + 28) ∧
    (∀ n : ℕ, 19 ≤ n →
      (counterTraj m (2 * n)).1.prob s0 a0 < 1 / 2 ∧
      (9 / 20 : ℝ) <
        infNorm (fun s a => qStar counterMDP s a - qPi counterMDP (counterTraj m (2 * n)).1 s a))

theorem checkedPersistentNegativeDrift : persistentNegativeDrift :=
  fun m hm => ⟨log_odds_upper m hm, suboptimality_lower m hm⟩

def disproofWitness : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ C_m : ℝ,
    ∃ k : ℕ, 1 ≤ k ∧
      AdmissibleTrajectory counterMDP 1 m (fun _ _ => 0) counterEps k ∧
      infNorm (fun s a =>
        qStar counterMDP s a - qPi counterMDP (counterTraj m k).1 s a) >
      (C_m / (1 - counterMDP.γ)) *
        (infNorm (fun s a =>
            (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, counterEps j s a) +
          B_lam counterMDP 1 / (k : ℝ))

theorem checkedDisproofWitness : disproofWitness := frl_443_disproof_witness

def disproofGeneral : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    ¬ ∃ C_m : ℝ,
      ∀ (S A : Type) [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
        (M : FiniteMDP S A) (lam : ℝ), 0 < lam →
        ∀ (k : ℕ), 1 ≤ k →
        ∀ (q₀ : S → A → ℝ) (ε : ℕ → S → A → ℝ),
          AdmissibleTrajectory M lam m q₀ ε k →
          SignedErrorBound M lam C_m m q₀ ε k

theorem checkedDisproofGeneral : disproofGeneral := frl_443_disproof_general

end FrontierRL.RegularizedPI443.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.RegularizedPI443.Certificate.bellmanFixedPoints := FrontierRL.RegularizedPI443.Certificate.checkedBellmanFixedPoints
#print axioms FrontierRL.RegularizedPI443.Certificate.checkedBellmanFixedPoints
example : FrontierRL.RegularizedPI443.Certificate.counterInstance := FrontierRL.RegularizedPI443.Certificate.checkedCounterInstance
#print axioms FrontierRL.RegularizedPI443.Certificate.checkedCounterInstance
example : FrontierRL.RegularizedPI443.Certificate.elementaryBounds := FrontierRL.RegularizedPI443.Certificate.checkedElementaryBounds
#print axioms FrontierRL.RegularizedPI443.Certificate.checkedElementaryBounds
example : FrontierRL.RegularizedPI443.Certificate.trajectoryAndAdmissibility := FrontierRL.RegularizedPI443.Certificate.checkedTrajectoryAndAdmissibility
#print axioms FrontierRL.RegularizedPI443.Certificate.checkedTrajectoryAndAdmissibility
example : FrontierRL.RegularizedPI443.Certificate.zeroSignedAverage := FrontierRL.RegularizedPI443.Certificate.checkedZeroSignedAverage
#print axioms FrontierRL.RegularizedPI443.Certificate.checkedZeroSignedAverage
example : FrontierRL.RegularizedPI443.Certificate.persistentNegativeDrift := FrontierRL.RegularizedPI443.Certificate.checkedPersistentNegativeDrift
#print axioms FrontierRL.RegularizedPI443.Certificate.checkedPersistentNegativeDrift
example : FrontierRL.RegularizedPI443.Certificate.disproofWitness := FrontierRL.RegularizedPI443.Certificate.checkedDisproofWitness
#print axioms FrontierRL.RegularizedPI443.Certificate.checkedDisproofWitness
example : FrontierRL.RegularizedPI443.Certificate.disproofGeneral := FrontierRL.RegularizedPI443.Certificate.checkedDisproofGeneral
#print axioms FrontierRL.RegularizedPI443.Certificate.checkedDisproofGeneral

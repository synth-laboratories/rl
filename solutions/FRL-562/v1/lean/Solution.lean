import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

universe u

namespace FrontierRL.FarthestReward562

open Finset Matrix

noncomputable section

-- Section 1: Finite Tabular Discounted MDP Model (Real and Rational)

structure FiniteMDP (S A : Type u) [Fintype S] [Fintype A] (d : ℕ) where
  P : S → A → S → ℝ
  μ : S → ℝ
  β : ℝ
  φ : S → A → Fin d → ℝ
  hP_nonneg : ∀ s a s', 0 ≤ P s a s'
  hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1
  hμ_nonneg : ∀ s, 0 ≤ μ s
  hμ_sum : ∑ s : S, μ s = 1
  hβ_nonneg : 0 ≤ β
  hβ_lt_one : β < 1

structure RationalMDP (S A : Type u) [Fintype S] [Fintype A] (d : ℕ) where
  P : S → A → S → ℚ
  μ : S → ℚ
  β : ℚ
  φ : S → A → Fin d → ℚ
  hP_nonneg : ∀ s a s', 0 ≤ P s a s'
  hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1
  hμ_nonneg : ∀ s, 0 ≤ μ s
  hμ_sum : ∑ s : S, μ s = 1
  hβ_nonneg : 0 ≤ β
  hβ_lt_one : β < 1

def RationalMDP.toFiniteMDP {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : RationalMDP S A d) : FiniteMDP S A d where
  P s a s' := (M.P s a s' : ℝ)
  μ s := (M.μ s : ℝ)
  β := (M.β : ℝ)
  φ s a j := (M.φ s a j : ℝ)
  hP_nonneg s a s' := by exact_mod_cast M.hP_nonneg s a s'
  hP_sum s a := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (M.hP_sum s a)
    simpa using h
  hμ_nonneg s := by exact_mod_cast M.hμ_nonneg s
  hμ_sum := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) M.hμ_sum
    simpa using h
  hβ_nonneg := by exact_mod_cast M.hβ_nonneg
  hβ_lt_one := by exact_mod_cast M.hβ_lt_one

def FiniteMDP.reward {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (s : S) (a : A) : ℝ :=
  ∑ j : Fin d, M.φ s a j * θ j

lemma FiniteMDP.reward_zero {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : FiniteMDP S A d) (s : S) (a : A) : M.reward 0 s a = 0 := by
  simp [FiniteMDP.reward]

lemma FiniteMDP.reward_add {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : FiniteMDP S A d) (θ₁ θ₂ : Fin d → ℝ) (s : S) (a : A) :
    M.reward (θ₁ + θ₂) s a = M.reward θ₁ s a + M.reward θ₂ s a := by
  simp [FiniteMDP.reward, mul_add, Finset.sum_add_distrib]

lemma FiniteMDP.reward_sub {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : FiniteMDP S A d) (θ₁ θ₂ : Fin d → ℝ) (s : S) (a : A) :
    M.reward (θ₁ - θ₂) s a = M.reward θ₁ s a - M.reward θ₂ s a := by
  simp [FiniteMDP.reward, mul_sub, Finset.sum_sub_distrib]

lemma FiniteMDP.reward_neg {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (s : S) (a : A) :
    M.reward (-θ) s a = -M.reward θ s a := by
  simp [FiniteMDP.reward, Finset.sum_neg_distrib]

lemma FiniteMDP.reward_smul {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : FiniteMDP S A d) (t : ℝ) (θ : Fin d → ℝ) (s : S) (a : A) :
    M.reward (t • θ) s a = t * M.reward θ s a := by
  simp [FiniteMDP.reward, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

-- Section 2: History-Dependent Randomized Policies and Expected Discounted Return

def Hist (S A : Type u) : ℕ → Type u
  | 0 => S
  | t + 1 => Hist S A t × A × S

instance instFintypeHist {S A : Type u} [Fintype S] [Fintype A] :
    ∀ t : ℕ, Fintype (Hist S A t)
  | 0 => inferInstanceAs (Fintype S)
  | t + 1 =>
      letI := instFintypeHist (S := S) (A := A) t
      inferInstanceAs (Fintype (Hist S A t × A × S))

def histLast {S A : Type u} : ∀ {t : ℕ}, Hist S A t → S
  | 0, s => s
  | _ + 1, (_, _, s) => s

structure HRPolicy (S A : Type u) [Fintype A] where
  prob : ∀ t : ℕ, Hist S A t → A → ℝ
  nonneg : ∀ t h a, 0 ≤ prob t h a
  sum_one : ∀ t h, ∑ a : A, prob t h a = 1

def detToHR {S A : Type u} [Fintype A] [DecidableEq A] (σ : S → A) : HRPolicy S A where
  prob _ h a := if a = σ (histLast h) then 1 else 0
  nonneg _ h a := by
    by_cases ha : a = σ (histLast h) <;> simp [ha]
  sum_one _ h := by
    simp

def histDist {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (τ : HRPolicy S A) (s₀ : S) :
    ∀ t : ℕ, Hist S A t → ℝ
  | 0, s => if s = s₀ then 1 else 0
  | t + 1, (h, a, s') => histDist M τ s₀ t h * τ.prob t h a * M.P (histLast h) a s'

lemma histDist_nonneg {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (τ : HRPolicy S A) (s₀ : S) :
    ∀ (t : ℕ) (h : Hist S A t), 0 ≤ histDist M τ s₀ t h
  | 0, s => by
      by_cases hs : s = s₀ <;> simp [histDist, hs]
  | t + 1, (h, a, s') =>
      mul_nonneg (mul_nonneg (histDist_nonneg M τ s₀ t h) (τ.nonneg t h a))
        (M.hP_nonneg (histLast h) a s')

lemma histDist_sum_one {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (τ : HRPolicy S A) (s₀ : S) :
    ∀ t : ℕ, ∑ h : Hist S A t, histDist M τ s₀ t h = 1
  | 0 => by
      simp [histDist]
  | t + 1 => by
      change ∑ x : Hist S A t × A × S,
        histDist M τ s₀ t x.1 * τ.prob t x.1 x.2.1 * M.P (histLast x.1) x.2.1 x.2.2 = 1
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, M.hP_sum, mul_one, ← Finset.mul_sum,
        τ.sum_one, mul_one]
      exact histDist_sum_one M τ s₀ t

def stepReward {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (τ : HRPolicy S A) (s₀ : S) (t : ℕ) : ℝ :=
  ∑ h : Hist S A t, ∑ a : A,
    histDist M τ s₀ t h * τ.prob t h a * M.reward θ (histLast h) a

def rewardBound {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) : ℝ :=
  ∑ s : S, ∑ a : A, |M.reward θ s a|

lemma abs_reward_le_rewardBound {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (s : S) (a : A) :
    |M.reward θ s a| ≤ rewardBound M θ := by
  have h1 : |M.reward θ s a| ≤ ∑ a' : A, |M.reward θ s a'| :=
    Finset.single_le_sum (f := fun a' => |M.reward θ s a'|)
      (fun a' _ => abs_nonneg _) (Finset.mem_univ a)
  have h2 : ∑ a' : A, |M.reward θ s a'| ≤ ∑ s' : S, ∑ a' : A, |M.reward θ s' a'| :=
    Finset.single_le_sum (f := fun s' => ∑ a' : A, |M.reward θ s' a'|)
      (fun s' _ => Finset.sum_nonneg fun a' _ => abs_nonneg _)
      (Finset.mem_univ s)
  exact le_trans h1 h2

lemma rewardBound_nonneg {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) : 0 ≤ rewardBound M θ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_stepReward_le {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (τ : HRPolicy S A) (s₀ : S) (t : ℕ) :
    |stepReward M θ τ s₀ t| ≤ rewardBound M θ := by
  unfold stepReward
  calc
    |∑ h : Hist S A t, ∑ a : A,
        histDist M τ s₀ t h * τ.prob t h a * M.reward θ (histLast h) a|
      ≤ ∑ h : Hist S A t, |∑ a : A,
        histDist M τ s₀ t h * τ.prob t h a * M.reward θ (histLast h) a| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h : Hist S A t, ∑ a : A,
        |histDist M τ s₀ t h * τ.prob t h a * M.reward θ (histLast h) a| :=
          Finset.sum_le_sum fun h _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h : Hist S A t, ∑ a : A,
        histDist M τ s₀ t h * τ.prob t h a * rewardBound M θ := by
          refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_mul,
            abs_of_nonneg (histDist_nonneg M τ s₀ t h),
            abs_of_nonneg (τ.nonneg t h a)]
          exact mul_le_mul_of_nonneg_left
            (abs_reward_le_rewardBound M θ (histLast h) a)
            (mul_nonneg (histDist_nonneg M τ s₀ t h) (τ.nonneg t h a))
    _ = rewardBound M θ := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, τ.sum_one, mul_one,
            histDist_sum_one M τ s₀ t, one_mul]

lemma summable_discounted_stepReward {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S]
    {d : ℕ} (M : FiniteMDP S A d) (θ : Fin d → ℝ) (τ : HRPolicy S A) (s₀ : S) :
    Summable (fun t : ℕ => M.β ^ t * stepReward M θ τ s₀ t) := by
  have hgeom : Summable (fun t : ℕ => rewardBound M θ * M.β ^ t) :=
    (summable_geometric_of_lt_one M.hβ_nonneg M.hβ_lt_one).mul_left (rewardBound M θ)
  refine Summable.of_abs ?_
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun t => ?_) hgeom
  rw [abs_mul, abs_of_nonneg (pow_nonneg M.hβ_nonneg t)]
  calc
    M.β ^ t * |stepReward M θ τ s₀ t| ≤ M.β ^ t * rewardBound M θ :=
      mul_le_mul_of_nonneg_left (abs_stepReward_le M θ τ s₀ t) (pow_nonneg M.hβ_nonneg t)
    _ = rewardBound M θ * M.β ^ t := mul_comm _ _

def V_HR {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (τ : HRPolicy S A) (s₀ : S) : ℝ :=
  ∑' t : ℕ, M.β ^ t * stepReward M θ τ s₀ t

def J_HR {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (τ : HRPolicy S A) : ℝ :=
  ∑ s : S, M.μ s * V_HR M θ τ s

lemma V_HR_add {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (θ₁ θ₂ : Fin d → ℝ) (τ : HRPolicy S A) (s₀ : S) :
    V_HR M (θ₁ + θ₂) τ s₀ = V_HR M θ₁ τ s₀ + V_HR M θ₂ τ s₀ := by
  unfold V_HR
  have hstep : ∀ t, M.β ^ t * stepReward M (θ₁ + θ₂) τ s₀ t =
      M.β ^ t * stepReward M θ₁ τ s₀ t + M.β ^ t * stepReward M θ₂ τ s₀ t := by
    intro t
    simp [stepReward, FiniteMDP.reward_add, mul_add, Finset.sum_add_distrib]
  simp_rw [hstep]
  exact (summable_discounted_stepReward M θ₁ τ s₀).tsum_add
    (summable_discounted_stepReward M θ₂ τ s₀)

lemma V_HR_smul {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (c : ℝ) (θ : Fin d → ℝ) (τ : HRPolicy S A) (s₀ : S) :
    V_HR M (c • θ) τ s₀ = c * V_HR M θ τ s₀ := by
  unfold V_HR
  have hstep : ∀ t, M.β ^ t * stepReward M (c • θ) τ s₀ t =
      c * (M.β ^ t * stepReward M θ τ s₀ t) := by
    intro t
    have hs : stepReward M (c • θ) τ s₀ t = c * stepReward M θ τ s₀ t := by
      unfold stepReward
      simp_rw [FiniteMDP.reward_smul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [hs]; ring
  simp_rw [hstep]
  exact tsum_mul_left

lemma V_HR_neg {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (τ : HRPolicy S A) (s₀ : S) :
    V_HR M (-θ) τ s₀ = -V_HR M θ τ s₀ := by
  have h := V_HR_smul M (-1) θ τ s₀
  simpa using h

lemma V_HR_sub {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (θ₁ θ₂ : Fin d → ℝ) (τ : HRPolicy S A) (s₀ : S) :
    V_HR M (θ₁ - θ₂) τ s₀ = V_HR M θ₁ τ s₀ - V_HR M θ₂ τ s₀ := by
  rw [sub_eq_add_neg, V_HR_add, V_HR_neg, sub_eq_add_neg]

lemma J_HR_add {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (θ₁ θ₂ : Fin d → ℝ) (τ : HRPolicy S A) :
    J_HR M (θ₁ + θ₂) τ = J_HR M θ₁ τ + J_HR M θ₂ τ := by
  simp [J_HR, V_HR_add, mul_add, Finset.sum_add_distrib]

lemma J_HR_smul {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (c : ℝ) (θ : Fin d → ℝ) (τ : HRPolicy S A) :
    J_HR M (c • θ) τ = c * J_HR M θ τ := by
  unfold J_HR
  simp_rw [V_HR_smul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by ring

lemma J_HR_neg {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (τ : HRPolicy S A) :
    J_HR M (-θ) τ = -J_HR M θ τ := by
  have h := J_HR_smul M (-1) θ τ
  simpa using h

lemma J_HR_sub {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (θ₁ θ₂ : Fin d → ℝ) (τ : HRPolicy S A) :
    J_HR M (θ₁ - θ₂) τ = J_HR M θ₁ τ - J_HR M θ₂ τ := by
  rw [sub_eq_add_neg, J_HR_add, J_HR_neg, sub_eq_add_neg]

-- Section 3: Deterministic Stationary Policies, Transition Matrix, and Neumann Inverse

def policyMatrix {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : FiniteMDP S A d) (σ : S → A) : Matrix S S ℝ :=
  fun s s' => M.P s (σ s) s'

def policyRewardVec {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (σ : S → A) : S → ℝ :=
  fun s => M.reward θ s (σ s)

lemma policyMatrix_pow_nonneg {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (σ : S → A) :
    ∀ (t : ℕ) (s s' : S), 0 ≤ (policyMatrix M σ ^ t) s s'
  | 0, s, s' => by
      by_cases h : s = s' <;> simp [h]
  | t + 1, s, s' => by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun u _ =>
        mul_nonneg (policyMatrix_pow_nonneg M σ t s u) (M.hP_nonneg u (σ u) s')

lemma policyMatrix_pow_row_sum {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (σ : S → A) :
    ∀ (t : ℕ) (s : S), ∑ s' : S, (policyMatrix M σ ^ t) s s' = 1
  | 0, s => by
      simp [Matrix.one_apply]
  | t + 1, s => by
      simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      have hinner : ∀ u : S, ∑ s' : S, (policyMatrix M σ ^ t) s u * policyMatrix M σ u s' =
          (policyMatrix M σ ^ t) s u := by
        intro u
        rw [← Finset.mul_sum]
        have hrow : ∑ s' : S, policyMatrix M σ u s' = 1 := M.hP_sum u (σ u)
        rw [hrow, mul_one]
      simp_rw [hinner]
      exact policyMatrix_pow_row_sum M σ t s

lemma policyMatrix_pow_le_one {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (σ : S → A) (t : ℕ) (s s' : S) :
    (policyMatrix M σ ^ t) s s' ≤ 1 := by
  calc
    (policyMatrix M σ ^ t) s s' ≤ ∑ u : S, (policyMatrix M σ ^ t) s u :=
      Finset.single_le_sum (fun u _ => policyMatrix_pow_nonneg M σ t s u) (Finset.mem_univ s')
    _ = 1 := policyMatrix_pow_row_sum M σ t s

lemma summable_neumann_entry {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (σ : S → A) (s s' : S) :
    Summable (fun t : ℕ => M.β ^ t * (policyMatrix M σ ^ t) s s') := by
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg M.hβ_nonneg t)
      (policyMatrix_pow_nonneg M σ t s s')) (fun t => ?_)
    (summable_geometric_of_lt_one M.hβ_nonneg M.hβ_lt_one)
  calc
    M.β ^ t * (policyMatrix M σ ^ t) s s' ≤ M.β ^ t * 1 :=
      mul_le_mul_of_nonneg_left (policyMatrix_pow_le_one M σ t s s') (pow_nonneg M.hβ_nonneg t)
    _ = M.β ^ t := mul_one _

def neumannMatrix {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (σ : S → A) : Matrix S S ℝ :=
  fun s s' => ∑' t : ℕ, M.β ^ t * (policyMatrix M σ ^ t) s s'

lemma neumannMatrix_nonneg {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (σ : S → A) (s s' : S) :
    0 ≤ neumannMatrix M σ s s' :=
  tsum_nonneg fun t => mul_nonneg (pow_nonneg M.hβ_nonneg t)
    (policyMatrix_pow_nonneg M σ t s s')

lemma one_le_neumannMatrix_diag {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (σ : S → A) (s : S) :
    1 ≤ neumannMatrix M σ s s := by
  unfold neumannMatrix
  rw [(summable_neumann_entry M σ s s).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, Matrix.one_apply_eq]
  have hnn : 0 ≤ ∑' t : ℕ, M.β ^ (t + 1) * (policyMatrix M σ ^ (t + 1)) s s :=
    tsum_nonneg fun t => mul_nonneg (pow_nonneg M.hβ_nonneg (t + 1))
      (policyMatrix_pow_nonneg M σ (t + 1) s s)
  linarith

lemma one_sub_smul_mul_neumann {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (σ : S → A) :
    (1 - M.β • policyMatrix M σ) * neumannMatrix M σ = 1 := by
  ext s s'
  rw [sub_mul, one_mul, Matrix.sub_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply]
  have h1 : neumannMatrix M σ s s' =
      (1 : Matrix S S ℝ) s s' +
        ∑' t : ℕ, M.β ^ (t + 1) * (policyMatrix M σ ^ (t + 1)) s s' := by
    unfold neumannMatrix
    rw [(summable_neumann_entry M σ s s').tsum_eq_zero_add]
    simp
  have h2 : M.β * ∑ u : S, policyMatrix M σ s u * neumannMatrix M σ u s' =
      ∑' t : ℕ, M.β ^ (t + 1) * (policyMatrix M σ ^ (t + 1)) s s' := by
    have hterm : ∀ u : S, policyMatrix M σ s u * neumannMatrix M σ u s' =
        ∑' t : ℕ, M.β ^ t * (policyMatrix M σ s u * (policyMatrix M σ ^ t) u s') := by
      intro u
      unfold neumannMatrix
      rw [← tsum_mul_left]
      refine tsum_congr fun t => by ring
    simp_rw [hterm]
    have hsum_u : ∀ u ∈ (Finset.univ : Finset S),
        Summable (fun t : ℕ => M.β ^ t * (policyMatrix M σ s u * (policyMatrix M σ ^ t) u s')) := by
      intro u _
      have hs := (summable_neumann_entry M σ u s').mul_left (policyMatrix M σ s u)
      refine hs.congr fun t => by ring
    rw [← Summable.tsum_finsetSum hsum_u, ← tsum_mul_left]
    refine tsum_congr fun t => ?_
    rw [pow_succ' (policyMatrix M σ), Matrix.mul_apply, ← Finset.mul_sum, pow_succ']
    ring
  rw [h1, h2]
  ring

lemma neumann_mul_one_sub_smul {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (σ : S → A) :
    neumannMatrix M σ * (1 - M.β • policyMatrix M σ) = 1 := by
  ext s s'
  rw [mul_sub, mul_one, Matrix.sub_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply]
  have h1 : neumannMatrix M σ s s' =
      (1 : Matrix S S ℝ) s s' +
        ∑' t : ℕ, M.β ^ (t + 1) * (policyMatrix M σ ^ (t + 1)) s s' := by
    unfold neumannMatrix
    rw [(summable_neumann_entry M σ s s').tsum_eq_zero_add]
    simp
  have h2 : M.β * ∑ u : S, neumannMatrix M σ s u * policyMatrix M σ u s' =
      ∑' t : ℕ, M.β ^ (t + 1) * (policyMatrix M σ ^ (t + 1)) s s' := by
    have hterm : ∀ u : S, neumannMatrix M σ s u * policyMatrix M σ u s' =
        ∑' t : ℕ, M.β ^ t * ((policyMatrix M σ ^ t) s u * policyMatrix M σ u s') := by
      intro u
      unfold neumannMatrix
      rw [← tsum_mul_right]
      refine tsum_congr fun t => by ring
    simp_rw [hterm]
    have hsum_u : ∀ u ∈ (Finset.univ : Finset S),
        Summable (fun t : ℕ => M.β ^ t * ((policyMatrix M σ ^ t) s u * policyMatrix M σ u s')) := by
      intro u _
      have hs := (summable_neumann_entry M σ s u).mul_right (policyMatrix M σ u s')
      refine hs.congr fun t => by ring
    rw [← Summable.tsum_finsetSum hsum_u, ← tsum_mul_left]
    refine tsum_congr fun t => ?_
    rw [pow_succ (policyMatrix M σ), Matrix.mul_apply, ← Finset.mul_sum, pow_succ']
    ring
  rw [h1, h2]
  ring

lemma isUnit_one_sub_beta_policyMatrix {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S]
    {d : ℕ} (M : FiniteMDP S A d) (σ : S → A) :
    IsUnit (1 - M.β • policyMatrix M σ) :=
  ⟨⟨1 - M.β • policyMatrix M σ, neumannMatrix M σ,
    one_sub_smul_mul_neumann M σ, neumann_mul_one_sub_smul M σ⟩, rfl⟩

lemma inv_one_sub_beta_policyMatrix {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S]
    {d : ℕ} (M : FiniteMDP S A d) (σ : S → A) :
    (1 - M.β • policyMatrix M σ)⁻¹ = neumannMatrix M σ :=
  Matrix.inv_eq_right_inv (one_sub_smul_mul_neumann M σ)

def V_det {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (σ : S → A) : S → ℝ :=
  (1 - M.β • policyMatrix M σ)⁻¹.mulVec (policyRewardVec M θ σ)

def J_det {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (σ : S → A) : ℝ :=
  ∑ s : S, M.μ s * V_det M θ σ s

def BellmanEval {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (σ : S → A) (v : S → ℝ) : Prop :=
  ∀ s : S, v s = M.reward θ s (σ s) + M.β * ∑ s' : S, M.P s (σ s) s' * v s'

def BellmanOpt {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (v : S → ℝ) : Prop :=
  ∀ (s : S) (a : A), M.reward θ s a + M.β * ∑ s' : S, M.P s a s' * v s' ≤ v s

lemma bellmanEval_iff_mulVec {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (σ : S → A) (v : S → ℝ) :
    BellmanEval M θ σ v ↔ (1 - M.β • policyMatrix M σ).mulVec v = policyRewardVec M θ σ := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  constructor
  · intro h
    ext s
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      policyMatrix, policyRewardVec]
    linarith [h s]
  · intro h s
    have hs := congrFun h s
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      policyMatrix, policyRewardVec] at hs
    linarith

-- Lemma 1(1): Exact characterization and uniqueness of Bellman evaluation equation (E).
theorem lemma1_part1_bellmanEval_iff_eq_V_det
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (σ : S → A) (v : S → ℝ) :
    BellmanEval M θ σ v ↔ v = V_det M θ σ := by
  rw [bellmanEval_iff_mulVec]
  constructor
  · intro h
    have hmul := congrArg (neumannMatrix M σ).mulVec h
    rw [Matrix.mulVec_mulVec, neumann_mul_one_sub_smul, Matrix.one_mulVec] at hmul
    rw [hmul, V_det, inv_one_sub_beta_policyMatrix]
  · intro hv
    rw [hv, V_det, inv_one_sub_beta_policyMatrix, Matrix.mulVec_mulVec,
      one_sub_smul_mul_neumann, Matrix.one_mulVec]

lemma V_det_bellmanEval {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (σ : S → A) :
    BellmanEval M θ σ (V_det M θ σ) :=
  (lemma1_part1_bellmanEval_iff_eq_V_det M θ σ (V_det M θ σ)).2 rfl

lemma histDist_detToHR_expectation
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] {d : ℕ}
    (M : FiniteMDP S A d) (σ : S → A) (s₀ : S) :
    ∀ (t : ℕ) (f : S → ℝ),
      ∑ h : Hist S A t, histDist M (detToHR σ) s₀ t h * f (histLast h) =
        ((policyMatrix M σ ^ t).mulVec f) s₀
  | 0, f => by
      simp [histDist, histLast, Matrix.one_mulVec]
  | t + 1, f => by
      change ∑ x : Hist S A t × A × S,
        histDist M (detToHR σ) s₀ t x.1 *
          (if x.2.1 = σ (histLast x.1) then 1 else 0) *
          M.P (histLast x.1) x.2.1 x.2.2 * f x.2.2 =
        ((policyMatrix M σ ^ (t + 1)).mulVec f) s₀
      rw [Fintype.sum_prod_type]
      have hinner : ∀ h : Hist S A t,
          ∑ x : A × S, histDist M (detToHR σ) s₀ t h *
            (if x.1 = σ (histLast h) then 1 else 0) *
            M.P (histLast h) x.1 x.2 * f x.2 =
          histDist M (detToHR σ) s₀ t h * ((policyMatrix M σ).mulVec f) (histLast h) := by
        intro h
        rw [Fintype.sum_prod_type]
        have ha : ∀ a : A,
            ∑ s' : S, histDist M (detToHR σ) s₀ t h *
              (if a = σ (histLast h) then 1 else 0) *
              M.P (histLast h) a s' * f s' =
            if a = σ (histLast h) then
              histDist M (detToHR σ) s₀ t h * ∑ s' : S, M.P (histLast h) a s' * f s'
            else 0 := by
          intro a
          by_cases hEq : a = σ (histLast h)
          · simp only [hEq, ↓reduceIte, mul_one]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s' _ => by ring
          · simp [hEq]
        rw [Finset.sum_congr rfl fun a _ => ha a]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rfl
      simp_rw [hinner]
      rw [histDist_detToHR_expectation M σ s₀ t ((policyMatrix M σ).mulVec f),
        Matrix.mulVec_mulVec, ← pow_succ]

lemma stepReward_detToHR
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (σ : S → A) (s₀ : S) (t : ℕ) :
    stepReward M θ (detToHR σ) s₀ t =
      ((policyMatrix M σ ^ t).mulVec (policyRewardVec M θ σ)) s₀ := by
  unfold stepReward
  have hinner : ∀ h : Hist S A t,
      ∑ a : A, histDist M (detToHR σ) s₀ t h * (detToHR σ).prob t h a *
        M.reward θ (histLast h) a =
      histDist M (detToHR σ) s₀ t h * policyRewardVec M θ σ (histLast h) := by
    intro h
    simp [detToHR, policyRewardVec]
  simp_rw [hinner]
  exact histDist_detToHR_expectation M σ s₀ t (policyRewardVec M θ σ)

lemma V_HR_detToHR_eq_V_det
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (σ : S → A) (s₀ : S) :
    V_HR M θ (detToHR σ) s₀ = V_det M θ σ s₀ := by
  rw [V_HR, V_det, inv_one_sub_beta_policyMatrix]
  simp_rw [stepReward_detToHR]
  unfold neumannMatrix Matrix.mulVec dotProduct
  have hterm : ∀ s' ∈ (Finset.univ : Finset S),
      Summable (fun t : ℕ => M.β ^ t * ((policyMatrix M σ ^ t) s₀ s' * policyRewardVec M θ σ s')) := by
    intro s' _
    have hs := (summable_neumann_entry M σ s₀ s').mul_right (policyRewardVec M θ σ s')
    refine hs.congr fun t => by ring
  have hswap : ∑ s' : S, (∑' t : ℕ, M.β ^ t * (policyMatrix M σ ^ t) s₀ s') *
      policyRewardVec M θ σ s' =
      ∑' t : ℕ, ∑ s' : S, M.β ^ t * ((policyMatrix M σ ^ t) s₀ s' * policyRewardVec M θ σ s') := by
    calc
      ∑ s' : S, (∑' t : ℕ, M.β ^ t * (policyMatrix M σ ^ t) s₀ s') * policyRewardVec M θ σ s'
        = ∑ s' : S, ∑' t : ℕ,
            M.β ^ t * ((policyMatrix M σ ^ t) s₀ s' * policyRewardVec M θ σ s') := by
              refine Finset.sum_congr rfl fun s' _ => ?_
              rw [← tsum_mul_right]
              refine tsum_congr fun t => by ring
      _ = ∑' t : ℕ, ∑ s' : S,
            M.β ^ t * ((policyMatrix M σ ^ t) s₀ s' * policyRewardVec M θ σ s') :=
          (Summable.tsum_finsetSum hterm).symm
  rw [hswap]
  refine tsum_congr fun t => ?_
  rw [← Finset.mul_sum]

lemma J_HR_detToHR_eq_J_det
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (σ : S → A) :
    J_HR M θ (detToHR σ) = J_det M θ σ := by
  simp [J_HR, J_det, V_HR_detToHR_eq_V_det]

lemma V_det_neg {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (σ : S → A) (s : S) :
    V_det M (-θ) σ s = -V_det M θ σ s := by
  rw [← V_HR_detToHR_eq_V_det, V_HR_neg, V_HR_detToHR_eq_V_det]

lemma J_det_neg {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (σ : S → A) :
    J_det M (-θ) σ = -J_det M θ σ := by
  rw [← J_HR_detToHR_eq_J_det, J_HR_neg, J_HR_detToHR_eq_J_det]

lemma J_det_sub {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] {d : ℕ}
    (M : FiniteMDP S A d) (θ₁ θ₂ : Fin d → ℝ) (σ : S → A) :
    J_det M (θ₁ - θ₂) σ = J_det M θ₁ σ - J_det M θ₂ σ := by
  rw [← J_HR_detToHR_eq_J_det, J_HR_sub, J_HR_detToHR_eq_J_det, J_HR_detToHR_eq_J_det]

-- Section 4: Compatible Cone and Lemma 1(2) (Three-Way Optimality Equivalence)

def CompatibleCone {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] {d : ℕ}
    (M : FiniteMDP S A d) (π : S → A) : Set (Fin d → ℝ) :=
  {θ : Fin d → ℝ | ∀ (s : S) (τ : HRPolicy S A), V_HR M θ τ s ≤ V_HR M θ (detToHR π) s}

lemma bellman_implies_V_HR_le {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (v : S → ℝ) (hOpt : BellmanOpt M θ v)
    (τ : HRPolicy S A) (s₀ : S) :
    V_HR M θ τ s₀ ≤ v s₀ := by
  let E : ℕ → ℝ := fun t => ∑ h : Hist S A t, histDist M τ s₀ t h * v (histLast h)
  have hE0 : E 0 = v s₀ := by
    simp [E, histDist, histLast]
  have hstep : ∀ t : ℕ, stepReward M θ τ s₀ t + M.β * E (t + 1) ≤ E t := by
    intro t
    have hE_succ : E (t + 1) = ∑ h : Hist S A t, ∑ a : A,
        histDist M τ s₀ t h * τ.prob t h a * (∑ s' : S, M.P (histLast h) a s' * v s') := by
      dsimp only [E]
      change ∑ x : Hist S A t × A × S,
        histDist M τ s₀ t x.1 * τ.prob t x.1 x.2.1 * M.P (histLast x.1) x.2.1 x.2.2 * v x.2.2 = _
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ => by ring
    rw [hE_succ, Finset.mul_sum]
    unfold stepReward
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    calc
      ∑ a : A, (histDist M τ s₀ t h * τ.prob t h a * M.reward θ (histLast h) a +
          M.β * (histDist M τ s₀ t h * τ.prob t h a *
            ∑ s' : S, M.P (histLast h) a s' * v s'))
        = ∑ a : A, histDist M τ s₀ t h * τ.prob t h a *
            (M.reward θ (histLast h) a + M.β * ∑ s' : S, M.P (histLast h) a s' * v s') := by
              refine Finset.sum_congr rfl fun a _ => by ring
      _ ≤ ∑ a : A, histDist M τ s₀ t h * τ.prob t h a * v (histLast h) := by
              refine Finset.sum_le_sum fun a _ => ?_
              exact mul_le_mul_of_nonneg_left (hOpt (histLast h) a)
                (mul_nonneg (histDist_nonneg M τ s₀ t h) (τ.nonneg t h a))
      _ = histDist M τ s₀ t h * v (histLast h) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum, τ.sum_one, mul_one]
  have htel : ∀ T : ℕ, (∑ t ∈ Finset.range T, M.β ^ t * stepReward M θ τ s₀ t) +
      M.β ^ T * E T ≤ v s₀ := by
    intro T
    induction T with
    | zero =>
        simp [hE0]
    | succ T ih =>
        rw [Finset.sum_range_succ]
        have hT := mul_le_mul_of_nonneg_left (hstep T) (pow_nonneg M.hβ_nonneg T)
        have hpow : M.β ^ T * (M.β * E (T + 1)) = M.β ^ (T + 1) * E (T + 1) := by
          rw [pow_succ]; ring
        linarith
  let Vmax : ℝ := ∑ s : S, |v s|
  have hE_bound : ∀ T : ℕ, |E T| ≤ Vmax := by
    intro T
    calc
      |E T| ≤ ∑ h : Hist S A T, |histDist M τ s₀ T h * v (histLast h)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h : Hist S A T, histDist M τ s₀ T h * Vmax := by
        refine Finset.sum_le_sum fun h _ => ?_
        rw [abs_mul, abs_of_nonneg (histDist_nonneg M τ s₀ T h)]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun s _ => abs_nonneg (v s)) (Finset.mem_univ (histLast h)))
          (histDist_nonneg M τ s₀ T h)
      _ = Vmax := by
        rw [← Finset.sum_mul, histDist_sum_one M τ s₀ T, one_mul]
  have hpartial : ∀ T : ℕ,
      (∑ t ∈ Finset.range T, M.β ^ t * stepReward M θ τ s₀ t) ≤ v s₀ + M.β ^ T * Vmax := by
    intro T
    have h1 := htel T
    have h2 : -(M.β ^ T * Vmax) ≤ M.β ^ T * E T := by
      have habs := (abs_le.mp (hE_bound T)).1
      have := mul_le_mul_of_nonneg_left habs (pow_nonneg M.hβ_nonneg T)
      linarith
    linarith
  have htend_lhs : Filter.Tendsto
      (fun T : ℕ => ∑ t ∈ Finset.range T, M.β ^ t * stepReward M θ τ s₀ t)
      Filter.atTop (nhds (V_HR M θ τ s₀)) :=
    (summable_discounted_stepReward M θ τ s₀).hasSum.tendsto_sum_nat
  have htend_pow : Filter.Tendsto (fun T : ℕ => M.β ^ T) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one M.hβ_nonneg M.hβ_lt_one
  have htend_rhs : Filter.Tendsto (fun T : ℕ => v s₀ + M.β ^ T * Vmax)
      Filter.atTop (nhds (v s₀)) := by
    have h := (htend_pow.mul_const Vmax).const_add (v s₀)
    simpa using h
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.Eventually.of_forall hpartial)

-- Lemma 1(2): Three-way equivalence of HR optimality, det-stationary optimality, and Bellman (E)+(O).
theorem lemma1_part2_optimality_tfae
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (σ : S → A) :
    (θ ∈ CompatibleCone M σ ↔
      ∀ (s : S) (σ' : S → A), V_det M θ σ' s ≤ V_det M θ σ s) ∧
    ((∀ (s : S) (σ' : S → A), V_det M θ σ' s ≤ V_det M θ σ s) ↔
      ∃ v : S → ℝ, BellmanEval M θ σ v ∧ BellmanOpt M θ v) := by
  have h12 : θ ∈ CompatibleCone M σ →
      ∀ (s : S) (σ' : S → A), V_det M θ σ' s ≤ V_det M θ σ s := by
    intro h s σ'
    have hs := h s (detToHR σ')
    rwa [V_HR_detToHR_eq_V_det, V_HR_detToHR_eq_V_det] at hs
  have h23 : (∀ (s : S) (σ' : S → A), V_det M θ σ' s ≤ V_det M θ σ s) →
      ∃ v : S → ℝ, BellmanEval M θ σ v ∧ BellmanOpt M θ v := by
    intro hdet
    refine ⟨V_det M θ σ, V_det_bellmanEval M θ σ, ?_⟩
    intro s₀ a₀
    by_contra hlt
    push_neg at hlt
    let v := V_det M θ σ
    let σ' : S → A := Function.update σ s₀ a₀
    let δ : S → ℝ := fun s =>
      (M.reward θ s (σ' s) + M.β * ∑ s' : S, M.P s (σ' s) s' * v s') - v s
    have hδ_eq : (1 - M.β • policyMatrix M σ').mulVec (V_det M θ σ' - v) = δ := by
      ext s
      rw [Matrix.mulVec_sub]
      have hv' := (bellmanEval_iff_mulVec M θ σ' (V_det M θ σ')).1 (V_det_bellmanEval M θ σ')
      rw [hv', Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        policyMatrix, policyRewardVec, δ]
      ring
    have hdiff : V_det M θ σ' - v = (neumannMatrix M σ').mulVec δ := by
      have hm := congrArg (neumannMatrix M σ').mulVec hδ_eq
      rwa [Matrix.mulVec_mulVec, neumann_mul_one_sub_smul, Matrix.one_mulVec] at hm
    have hδ_nonneg : ∀ s : S, 0 ≤ δ s := by
      intro s
      by_cases hs : s = s₀
      · subst hs
        dsimp only [δ, σ']
        rw [Function.update_self]
        linarith
      · dsimp only [δ, σ']
        rw [Function.update_of_ne hs]
        linarith [V_det_bellmanEval M θ σ s]
    have hδ_pos : 0 < δ s₀ := by
      dsimp only [δ, σ']
      rw [Function.update_self]
      linarith
    have hge : δ s₀ ≤ V_det M θ σ' s₀ - v s₀ := by
      have hval := congrFun hdiff s₀
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct] at hval
      rw [hval]
      calc
        δ s₀ = 1 * δ s₀ := (one_mul _).symm
        _ ≤ neumannMatrix M σ' s₀ s₀ * δ s₀ :=
          mul_le_mul_of_nonneg_right (one_le_neumannMatrix_diag M σ' s₀) (le_of_lt hδ_pos)
        _ ≤ ∑ s' : S, neumannMatrix M σ' s₀ s' * δ s' :=
          Finset.single_le_sum
            (fun s' _ => mul_nonneg (neumannMatrix_nonneg M σ' s₀ s') (hδ_nonneg s'))
            (Finset.mem_univ s₀)
    have hcontra := hdet s₀ σ'
    linarith
  have h31 : (∃ v : S → ℝ, BellmanEval M θ σ v ∧ BellmanOpt M θ v) →
      θ ∈ CompatibleCone M σ := by
    rintro ⟨v, hEval, hOpt⟩ s τ
    have hv : v = V_det M θ σ := (lemma1_part1_bellmanEval_iff_eq_V_det M θ σ v).1 hEval
    rw [V_HR_detToHR_eq_V_det, ← hv]
    exact bellman_implies_V_HR_le M θ v hOpt τ s
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

lemma mem_compatibleCone_iff_bellman
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (π : S → A) :
    θ ∈ CompatibleCone M π ↔ ∃ v : S → ℝ, BellmanEval M θ π v ∧ BellmanOpt M θ v :=
  (lemma1_part2_optimality_tfae M θ π).1.trans (lemma1_part2_optimality_tfae M θ π).2

lemma mem_compatibleCone_iff_V_det_bellmanOpt
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (π : S → A) :
    θ ∈ CompatibleCone M π ↔ BellmanOpt M θ (V_det M θ π) := by
  rw [mem_compatibleCone_iff_bellman]
  constructor
  · rintro ⟨v, hEval, hOpt⟩
    rwa [← (lemma1_part1_bellmanEval_iff_eq_V_det M θ π v).1 hEval]
  · intro hOpt
    exact ⟨V_det M θ π, V_det_bellmanEval M θ π, hOpt⟩

-- Section 5: Bellman Optimality Operator Contraction and Lemma 1(3)

def bellmanOp {S A : Type u} [Fintype S] [Fintype A] [Nonempty A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (u : S → ℝ) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun a : A => M.reward θ s a + M.β * ∑ s' : S, M.P s a s' * u s')

lemma abs_sup'_sub_sup'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℝ) :
    |s.sup' hs f - s.sup' hs g| ≤ s.sup' hs (fun i => |f i - g i|) := by
  rw [abs_le]
  constructor
  · have h : s.sup' hs g ≤ s.sup' hs f + s.sup' hs (fun i => |f i - g i|) := by
      refine Finset.sup'_le hs _ fun i hi => ?_
      have h1 : f i ≤ s.sup' hs f := Finset.le_sup' f hi
      have h2 : |f i - g i| ≤ s.sup' hs (fun j => |f j - g j|) :=
        Finset.le_sup' (fun j => |f j - g j|) hi
      have h3 : g i - f i ≤ |f i - g i| := by
        rw [abs_sub_comm]
        exact le_abs_self (g i - f i)
      linarith
    linarith
  · have h : s.sup' hs f ≤ s.sup' hs g + s.sup' hs (fun i => |f i - g i|) := by
      refine Finset.sup'_le hs _ fun i hi => ?_
      have h1 : g i ≤ s.sup' hs g := Finset.le_sup' g hi
      have h2 : |f i - g i| ≤ s.sup' hs (fun j => |f j - g j|) :=
        Finset.le_sup' (fun j => |f j - g j|) hi
      have h3 : f i - g i ≤ |f i - g i| := le_abs_self (f i - g i)
      linarith
    linarith

lemma bellmanOp_contracting {S A : Type u} [Fintype S] [Fintype A] [Nonempty A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) :
    ContractingWith ⟨M.β, M.hβ_nonneg⟩ (bellmanOp M θ) := by
  refine ⟨M.hβ_lt_one, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun u w => ?_
  change dist (bellmanOp M θ u) (bellmanOp M θ w) ≤ M.β * dist u w
  refine (dist_pi_le_iff (mul_nonneg M.hβ_nonneg dist_nonneg)).2 fun s => ?_
  rw [Real.dist_eq]
  have h1 := abs_sup'_sub_sup'_le Finset.univ Finset.univ_nonempty
    (fun a : A => M.reward θ s a + M.β * ∑ s' : S, M.P s a s' * u s')
    (fun a : A => M.reward θ s a + M.β * ∑ s' : S, M.P s a s' * w s')
  refine le_trans h1 (Finset.sup'_le Finset.univ_nonempty _ fun a _ => ?_)
  have hdiff : (M.reward θ s a + M.β * ∑ s' : S, M.P s a s' * u s') -
      (M.reward θ s a + M.β * ∑ s' : S, M.P s a s' * w s') =
      M.β * ∑ s' : S, M.P s a s' * (u s' - w s') := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s' _ => by ring
  rw [hdiff, abs_mul, abs_of_nonneg M.hβ_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ M.hβ_nonneg
  calc
    |∑ s' : S, M.P s a s' * (u s' - w s')|
      ≤ ∑ s' : S, |M.P s a s' * (u s' - w s')| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s' : S, M.P s a s' * dist u w := by
        refine Finset.sum_le_sum fun s' _ => ?_
        rw [abs_mul, abs_of_nonneg (M.hP_nonneg s a s')]
        have hle : |u s' - w s'| ≤ dist u w := by
          rw [← Real.dist_eq]
          exact dist_le_pi_dist u w s'
        exact mul_le_mul_of_nonneg_left hle (M.hP_nonneg s a s')
    _ = dist u w := by
        rw [← Finset.sum_mul, M.hP_sum s a, one_mul]

lemma exists_optimal_detPolicy
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] [Nonempty A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) :
    ∃ σ : S → A, θ ∈ CompatibleCone M σ := by
  let hC := bellmanOp_contracting M θ
  let vstar : S → ℝ := ContractingWith.fixedPoint (bellmanOp M θ) hC
  have hfix : bellmanOp M θ vstar = vstar :=
    ContractingWith.fixedPoint_isFixedPt hC
  have hex : ∀ s : S, ∃ a : A,
      M.reward θ s a + M.β * ∑ s' : S, M.P s a s' * vstar s' = vstar s := by
    intro s
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a : A => M.reward θ s a + M.β * ∑ s' : S, M.P s a s' * vstar s')
    refine ⟨a, ?_⟩
    have hfs := congrFun hfix s
    dsimp only [bellmanOp] at hfs
    linarith
  let σ : S → A := fun s => Classical.choose (hex s)
  refine ⟨σ, (mem_compatibleCone_iff_bellman M θ σ).2 ⟨vstar, ?_, ?_⟩⟩
  · intro s
    exact (Classical.choose_spec (hex s)).symm
  · intro s a
    have hfs := congrFun hfix s
    rw [← hfs]
    exact Finset.le_sup' (f := fun a : A => M.reward θ s a + M.β * ∑ s' : S, M.P s a s' * vstar s')
      (Finset.mem_univ a)

-- Section 6: Span Seminorm, Lemma 1(3), and Basic Seminorm/Cone Properties

def spanSeminorm {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) : ℝ :=
  sSup (Set.range (J_HR M θ)) - sInf (Set.range (J_HR M θ))

-- Lemma 1(3): Existence of globally optimal deterministic policies and policy-class invariance.
theorem lemma1_part3_policy_class_invariance
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] [Nonempty A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) :
    ∃ (σ_max σ_min : S → A),
      θ ∈ CompatibleCone M σ_max ∧
      (-θ) ∈ CompatibleCone M σ_min ∧
      (∀ τ : HRPolicy S A, J_HR M θ τ ≤ J_det M θ σ_max) ∧
      (∀ τ : HRPolicy S A, J_det M θ σ_min ≤ J_HR M θ τ) ∧
      sSup (Set.range (J_HR M θ)) = J_det M θ σ_max ∧
      sInf (Set.range (J_HR M θ)) = J_det M θ σ_min ∧
      sSup (Set.range (J_HR M θ)) =
        Finset.univ.sup' Finset.univ_nonempty (fun σ : S → A => J_det M θ σ) ∧
      sInf (Set.range (J_HR M θ)) =
        Finset.univ.inf' Finset.univ_nonempty (fun σ : S → A => J_det M θ σ) ∧
      spanSeminorm M θ = J_det M θ σ_max - J_det M θ σ_min := by
  obtain ⟨σ_max, hmax⟩ := exists_optimal_detPolicy M θ
  obtain ⟨σ_min, hmin⟩ := exists_optimal_detPolicy M (-θ)
  have hJmax : ∀ τ : HRPolicy S A, J_HR M θ τ ≤ J_det M θ σ_max := by
    intro τ
    rw [← J_HR_detToHR_eq_J_det]
    exact Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (hmax s τ) (M.hμ_nonneg s)
  have hJmin : ∀ τ : HRPolicy S A, J_det M θ σ_min ≤ J_HR M θ τ := by
    intro τ
    have hneg : J_HR M (-θ) τ ≤ J_det M (-θ) σ_min := by
      rw [← J_HR_detToHR_eq_J_det]
      exact Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (hmin s τ) (M.hμ_nonneg s)
    rw [J_HR_neg, J_det_neg] at hneg
    linarith
  have hSup : sSup (Set.range (J_HR M θ)) = J_det M θ σ_max := by
    refine IsGreatest.csSup_eq ⟨⟨detToHR σ_max, J_HR_detToHR_eq_J_det M θ σ_max⟩, ?_⟩
    rintro _ ⟨τ, rfl⟩
    exact hJmax τ
  have hInf : sInf (Set.range (J_HR M θ)) = J_det M θ σ_min := by
    refine IsLeast.csInf_eq ⟨⟨detToHR σ_min, J_HR_detToHR_eq_J_det M θ σ_min⟩, ?_⟩
    rintro _ ⟨τ, rfl⟩
    exact hJmin τ
  have hSupDet : sSup (Set.range (J_HR M θ)) =
      Finset.univ.sup' Finset.univ_nonempty (fun σ : S → A => J_det M θ σ) := by
    rw [hSup]
    refine le_antisymm ?_ ?_
    · exact Finset.le_sup' (f := fun σ : S → A => J_det M θ σ) (Finset.mem_univ σ_max)
    · refine Finset.sup'_le Finset.univ_nonempty _ fun σ _ => ?_
      have h := hJmax (detToHR σ)
      rwa [J_HR_detToHR_eq_J_det] at h
  have hInfDet : sInf (Set.range (J_HR M θ)) =
      Finset.univ.inf' Finset.univ_nonempty (fun σ : S → A => J_det M θ σ) := by
    rw [hInf]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' Finset.univ_nonempty _ fun σ _ => ?_
      have h := hJmin (detToHR σ)
      rwa [J_HR_detToHR_eq_J_det] at h
    · exact Finset.inf'_le (f := fun σ : S → A => J_det M θ σ) (Finset.mem_univ σ_min)
  refine ⟨σ_max, σ_min, hmax, hmin, hJmax, hJmin, hSup, hInf, hSupDet, hInfDet, ?_⟩
  simp [spanSeminorm, hSup, hInf]

lemma spanSeminorm_eq_det_sup_sub_inf
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] [Nonempty A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) :
    spanSeminorm M θ =
      Finset.univ.sup' Finset.univ_nonempty (fun σ : S → A => J_det M θ σ) -
      Finset.univ.inf' Finset.univ_nonempty (fun σ : S → A => J_det M θ σ) := by
  obtain ⟨_, _, _, _, _, _, _, _, hSup, hInf, _⟩ := lemma1_part3_policy_class_invariance M θ
  simp [spanSeminorm, hSup, hInf]

lemma spanSeminorm_nonneg
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] [Nonempty A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) :
    0 ≤ spanSeminorm M θ := by
  obtain ⟨σ_max, σ_min, _, _, hJmax, _, _, _, _, _, hspan⟩ :=
    lemma1_part3_policy_class_invariance M θ
  have h := hJmax (detToHR σ_min)
  rw [J_HR_detToHR_eq_J_det] at h
  linarith

lemma J_det_sub_J_det_le_spanSeminorm
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] [Nonempty A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) (σ₁ σ₂ : S → A) :
    J_det M θ σ₁ - J_det M θ σ₂ ≤ spanSeminorm M θ := by
  obtain ⟨σ_max, σ_min, _, _, hJmax, hJmin, _, _, _, _, hspan⟩ :=
    lemma1_part3_policy_class_invariance M θ
  have h1 := hJmax (detToHR σ₁)
  have h2 := hJmin (detToHR σ₂)
  rw [J_HR_detToHR_eq_J_det] at h1 h2
  linarith

lemma spanSeminorm_eq_zero_iff
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] [Nonempty A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) :
    spanSeminorm M θ = 0 ↔ ∀ τ₁ τ₂ : HRPolicy S A, J_HR M θ τ₁ = J_HR M θ τ₂ := by
  obtain ⟨σ_max, σ_min, _, _, hJmax, hJmin, _, _, _, _, hspan⟩ :=
    lemma1_part3_policy_class_invariance M θ
  constructor
  · intro h0 τ₁ τ₂
    have h1 := hJmax τ₁
    have h2 := hJmin τ₁
    have h3 := hJmax τ₂
    have h4 := hJmin τ₂
    linarith
  · intro heq
    have h := heq (detToHR σ_max) (detToHR σ_min)
    rw [J_HR_detToHR_eq_J_det, J_HR_detToHR_eq_J_det] at h
    linarith

lemma spanSeminorm_neg
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] [Nonempty A] {d : ℕ}
    (M : FiniteMDP S A d) (θ : Fin d → ℝ) :
    spanSeminorm M (-θ) = spanSeminorm M θ := by
  obtain ⟨σ_max, σ_min, _, _, hJmax, hJmin, _, _, _, _, hspan⟩ :=
    lemma1_part3_policy_class_invariance M θ
  obtain ⟨σ'_max, σ'_min, _, _, hJ'max, hJ'min, _, _, _, _, hspan'⟩ :=
    lemma1_part3_policy_class_invariance M (-θ)
  have h1 := hJmax (detToHR σ'_min)
  have h2 := hJmin (detToHR σ'_max)
  have h3 := hJ'max (detToHR σ_min)
  have h4 := hJ'min (detToHR σ_max)
  rw [J_HR_detToHR_eq_J_det] at h1 h2 h3 h4
  rw [J_det_neg, J_det_neg] at h3 h4
  have h5 := J_det_neg M θ σ'_max
  have h6 := J_det_neg M θ σ'_min
  linarith

lemma spanSeminorm_smul_nonneg
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] [Nonempty A] {d : ℕ}
    (M : FiniteMDP S A d) {t : ℝ} (ht : 0 ≤ t) (θ : Fin d → ℝ) :
    spanSeminorm M (t • θ) = t * spanSeminorm M θ := by
  obtain ⟨σ_max, σ_min, _, _, hJmax, hJmin, _, _, _, _, hspan⟩ :=
    lemma1_part3_policy_class_invariance M θ
  obtain ⟨σ'_max, σ'_min, _, _, hJ'max, hJ'min, _, _, _, _, hspan'⟩ :=
    lemma1_part3_policy_class_invariance M (t • θ)
  have hle1 : J_det M (t • θ) σ'_max ≤ t * J_det M θ σ_max := by
    have h := mul_le_mul_of_nonneg_left (hJmax (detToHR σ'_max)) ht
    rwa [← J_HR_smul, J_HR_detToHR_eq_J_det] at h
  have hle2 : t * J_det M θ σ_min ≤ J_det M (t • θ) σ'_min := by
    have h := mul_le_mul_of_nonneg_left (hJmin (detToHR σ'_min)) ht
    rwa [← J_HR_smul, J_HR_detToHR_eq_J_det] at h
  have hge1 : t * J_det M θ σ_max ≤ J_det M (t • θ) σ'_max := by
    have h := hJ'max (detToHR σ_max)
    rwa [J_HR_smul, J_HR_detToHR_eq_J_det] at h
  have hge2 : J_det M (t • θ) σ'_min ≤ t * J_det M θ σ_min := by
    have h := hJ'min (detToHR σ_min)
    rwa [J_HR_smul, J_HR_detToHR_eq_J_det] at h
  rw [hspan, hspan', mul_sub]
  linarith

lemma spanSeminorm_add_le
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] [Nonempty A] {d : ℕ}
    (M : FiniteMDP S A d) (θ₁ θ₂ : Fin d → ℝ) :
    spanSeminorm M (θ₁ + θ₂) ≤ spanSeminorm M θ₁ + spanSeminorm M θ₂ := by
  obtain ⟨σ1_max, σ1_min, _, _, h1max, h1min, _, _, _, _, hspan1⟩ :=
    lemma1_part3_policy_class_invariance M θ₁
  obtain ⟨σ2_max, σ2_min, _, _, h2max, h2min, _, _, _, _, hspan2⟩ :=
    lemma1_part3_policy_class_invariance M θ₂
  obtain ⟨σ_max, σ_min, _, _, _, _, _, _, _, _, hspan⟩ :=
    lemma1_part3_policy_class_invariance M (θ₁ + θ₂)
  have hmax : J_det M (θ₁ + θ₂) σ_max ≤ J_det M θ₁ σ1_max + J_det M θ₂ σ2_max := by
    have h := add_le_add (h1max (detToHR σ_max)) (h2max (detToHR σ_max))
    rwa [← J_HR_add, J_HR_detToHR_eq_J_det] at h
  have hmin : J_det M θ₁ σ1_min + J_det M θ₂ σ2_min ≤ J_det M (θ₁ + θ₂) σ_min := by
    have h := add_le_add (h1min (detToHR σ_min)) (h2min (detToHR σ_min))
    rwa [← J_HR_add, J_HR_detToHR_eq_J_det] at h
  linarith

lemma spanSeminorm_sub_le
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] [Nonempty A] {d : ℕ}
    (M : FiniteMDP S A d) (θ₁ θ₂ : Fin d → ℝ) :
    spanSeminorm M (θ₁ - θ₂) ≤ spanSeminorm M θ₁ + spanSeminorm M θ₂ := by
  rw [sub_eq_add_neg]
  exact le_trans (spanSeminorm_add_le M θ₁ (-θ₂)) (by rw [spanSeminorm_neg])

lemma compatibleCone_smul
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] {d : ℕ}
    (M : FiniteMDP S A d) (π : S → A) {t : ℝ} (ht : 0 ≤ t) {θ : Fin d → ℝ}
    (hθ : θ ∈ CompatibleCone M π) :
    t • θ ∈ CompatibleCone M π := by
  intro s τ
  rw [V_HR_smul, V_HR_smul]
  exact mul_le_mul_of_nonneg_left (hθ s τ) ht

-- Section 7: Normalized Compatible Set, Farthest Score, and Promised FCS Instance

def NormalizedCompatible
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] {d : ℕ}
    (M : FiniteMDP S A d) (π : S → A) : Set (Fin d → ℝ) :=
  {θ : Fin d → ℝ | θ ∈ CompatibleCone M π ∧ spanSeminorm M θ = 1}

def farthestScore
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] {d : ℕ}
    (M : FiniteMDP S A d) (π : S → A) (c : Fin d → ℝ) : ℝ :=
  sSup ((fun θ => spanSeminorm M (θ - c)) '' NormalizedCompatible M π)

structure PromisedFCSInstance (S A : Type u) [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty S] [Nonempty A] (d : ℕ) where
  M : RationalMDP S A d
  π : S → A
  c : Fin d → ℚ
  b : ℚ
  hd : 1 ≤ d
  hb_nonneg : 0 ≤ b
  hb_le_two : b ≤ 2
  hc_span : spanSeminorm M.toFiniteMDP (fun j => (c j : ℝ)) = 1
  hK_pos : ∃ θ₀ : Fin d → ℝ,
    θ₀ ∈ CompatibleCone M.toFiniteMDP π ∧ 0 < spanSeminorm M.toFiniteMDP θ₀

def PromisedFCSInstance.cReal {S A : Type u} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty S] [Nonempty A] {d : ℕ}
    (I : PromisedFCSInstance S A d) : Fin d → ℝ :=
  fun j => (I.c j : ℝ)

def PromisedFCSInstance.score {S A : Type u} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty S] [Nonempty A] {d : ℕ}
    (I : PromisedFCSInstance S A d) : ℝ :=
  farthestScore I.M.toFiniteMDP I.π I.cReal

lemma PromisedFCSInstance.normalizedCompatible_nonempty
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [Nonempty S] [Nonempty A] {d : ℕ}
    (I : PromisedFCSInstance S A d) :
    (NormalizedCompatible I.M.toFiniteMDP I.π).Nonempty := by
  obtain ⟨θ₀, hK, hpos⟩ := I.hK_pos
  let t : ℝ := (spanSeminorm I.M.toFiniteMDP θ₀)⁻¹
  have ht : 0 ≤ t := inv_nonneg.mpr (le_of_lt hpos)
  refine ⟨t • θ₀, compatibleCone_smul I.M.toFiniteMDP I.π ht hK, ?_⟩
  rw [spanSeminorm_smul_nonneg I.M.toFiniteMDP ht θ₀]
  exact inv_mul_cancel₀ (ne_of_gt hpos)

-- Section 8: Rank-1 Sherman-Morrison Matrix Identity and Rank-1 Reset MDP (Lemma 2)

def rankOneMatrix {S : Type u} (μ : S → ℝ) : Matrix S S ℝ :=
  Matrix.of fun _ j => μ j

lemma rankOneMatrix_mul_rankOneMatrix {S : Type u} [Fintype S] (μ : S → ℝ)
    (hμ : ∑ j : S, μ j = 1) :
    rankOneMatrix μ * rankOneMatrix μ = rankOneMatrix μ := by
  ext i j
  simp only [rankOneMatrix, Matrix.mul_apply, Matrix.of_apply]
  rw [← Finset.sum_mul, hμ, one_mul]

lemma sherman_morrison_rank_one_right {S : Type u} [Fintype S] [DecidableEq S]
    (μ : S → ℝ) (hμ : ∑ j : S, μ j = 1) {β : ℝ} (hβ : β ≠ 1) :
    (1 - β • rankOneMatrix μ) * (1 + (β / (1 - β)) • rankOneMatrix μ) = 1 := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  rw [sub_mul, one_mul, mul_add, mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, rankOneMatrix_mul_rankOneMatrix μ hμ]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, rankOneMatrix,
    Matrix.of_apply]
  have hcoeff : β / (1 - β) - β - β * (β / (1 - β)) = 0 := by
    field_simp [h1β]
    ring
  calc
    (1 : Matrix S S ℝ) i j + β / (1 - β) * μ j - (β * μ j + β * (β / (1 - β)) * μ j)
      = (1 : Matrix S S ℝ) i j + (β / (1 - β) - β - β * (β / (1 - β))) * μ j := by ring
    _ = (1 : Matrix S S ℝ) i j := by rw [hcoeff, zero_mul, add_zero]

lemma sherman_morrison_rank_one_left {S : Type u} [Fintype S] [DecidableEq S]
    (μ : S → ℝ) (hμ : ∑ j : S, μ j = 1) {β : ℝ} (hβ : β ≠ 1) :
    (1 + (β / (1 - β)) • rankOneMatrix μ) * (1 - β • rankOneMatrix μ) = 1 := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  rw [add_mul, one_mul, mul_sub, mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, rankOneMatrix_mul_rankOneMatrix μ hμ]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, rankOneMatrix,
    Matrix.of_apply]
  have hcoeff : β / (1 - β) - β - (β / (1 - β)) * β = 0 := by
    field_simp [h1β]
    ring
  calc
    (1 : Matrix S S ℝ) i j - β * μ j + (β / (1 - β) * μ j - β / (1 - β) * β * μ j)
      = (1 : Matrix S S ℝ) i j + (β / (1 - β) - β - (β / (1 - β)) * β) * μ j := by ring
    _ = (1 : Matrix S S ℝ) i j := by rw [hcoeff, zero_mul, add_zero]

lemma inv_one_sub_rankOneMatrix {S : Type u} [Fintype S] [DecidableEq S]
    (μ : S → ℝ) (hμ : ∑ j : S, μ j = 1) {β : ℝ} (hβ : β ≠ 1) :
    (1 - β • rankOneMatrix μ)⁻¹ = 1 + (β / (1 - β)) • rankOneMatrix μ :=
  Matrix.inv_eq_right_inv (sherman_morrison_rank_one_right μ hμ hβ)

def rankOneResetMDP {S : Type} [Fintype S] [Nonempty S] {d : ℕ}
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (m : S → Fin d → ℝ) :
    FiniteMDP S (Fin 2) d where
  P _ _ _ := 1 / (Fintype.card S : ℝ)
  μ _ := 1 / (Fintype.card S : ℝ)
  β := β
  φ s a j := if a = 1 then (1 - β) * m s j else 0
  hP_nonneg _ _ _ := by positivity
  hP_sum _ _ := by
    simp [Finset.sum_const, Finset.card_univ, div_eq_mul_inv]
  hμ_nonneg _ := by positivity
  hμ_sum := by
    simp [Finset.sum_const, Finset.card_univ, div_eq_mul_inv]
  hβ_nonneg := hβ0
  hβ_lt_one := hβ1

def rankOneResetRationalMDP {S : Type} [Fintype S] [Nonempty S] {d : ℕ}
    (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (m : S → Fin d → ℚ) :
    RationalMDP S (Fin 2) d where
  P _ _ _ := 1 / (Fintype.card S : ℚ)
  μ _ := 1 / (Fintype.card S : ℚ)
  β := β
  φ s a j := if a = 1 then (1 - β) * m s j else 0
  hP_nonneg _ _ _ := by positivity
  hP_sum _ _ := by
    simp [Finset.sum_const, Finset.card_univ, div_eq_mul_inv]
  hμ_nonneg _ := by positivity
  hμ_sum := by
    simp [Finset.sum_const, Finset.card_univ, div_eq_mul_inv]
  hβ_nonneg := hβ0
  hβ_lt_one := hβ1

lemma rankOneResetRationalMDP_toFiniteMDP {S : Type} [Fintype S] [Nonempty S] {d : ℕ}
    (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (m : S → Fin d → ℚ) :
    (rankOneResetRationalMDP β hβ0 hβ1 m).toFiniteMDP =
      rankOneResetMDP (β : ℝ) (by exact_mod_cast hβ0) (by exact_mod_cast hβ1)
        (fun s j => (m s j : ℝ)) := by
  unfold RationalMDP.toFiniteMDP rankOneResetRationalMDP rankOneResetMDP
  congr 1
  · funext s a s'; simp
  · funext s; simp
  · funext s a j
    by_cases ha : a = 1 <;> simp [ha]

def expertAllOnes (S : Type) : S → Fin 2 := fun _ => 1

def linDot {d : ℕ} (v θ : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, v j * θ j

lemma rankOneResetMDP_reward {S : Type} [Fintype S] [Nonempty S] {d : ℕ}
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (m : S → Fin d → ℝ)
    (θ : Fin d → ℝ) (s : S) (a : Fin 2) :
    (rankOneResetMDP β hβ0 hβ1 m).reward θ s a =
      if a = 1 then (1 - β) * linDot (m s) θ else 0 := by
  unfold FiniteMDP.reward rankOneResetMDP linDot
  by_cases ha : a = 1
  · simp only [ha, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  · simp [ha]

lemma rankOneResetMDP_policyMatrix {S : Type} [Fintype S] [Nonempty S] {d : ℕ}
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (m : S → Fin d → ℝ) (σ : S → Fin 2) :
    policyMatrix (rankOneResetMDP β hβ0 hβ1 m) σ =
      rankOneMatrix (rankOneResetMDP β hβ0 hβ1 m).μ := by
  ext s s'
  rfl

-- Lemma 2(1): Exact rank-1 inverse, (1 - beta) cancellation, and closed-form V and J.
theorem lemma2_part1_rankOne_V_and_J
    {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] {d : ℕ}
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (m : S → Fin d → ℝ)
    (θ : Fin d → ℝ) (σ : S → Fin 2) :
    let M := rankOneResetMDP β hβ0 hβ1 m
    (1 - M.β • policyMatrix M σ)⁻¹ = 1 + (β / (1 - β)) • rankOneMatrix M.μ ∧
    J_det M θ σ = (1 / (Fintype.card S : ℝ)) *
      ∑ s : S, (if σ s = 1 then linDot (m s) θ else 0) ∧
    ∀ s : S, V_det M θ σ s = M.reward θ s (σ s) + β * J_det M θ σ := by
  intro M
  have hβne : β ≠ 1 := ne_of_lt hβ1
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβne.symm
  have hinv : (1 - M.β • policyMatrix M σ)⁻¹ = 1 + (β / (1 - β)) • rankOneMatrix M.μ := by
    rw [rankOneResetMDP_policyMatrix]
    exact inv_one_sub_rankOneMatrix M.μ M.hμ_sum hβne
  have hV_raw : ∀ s : S, V_det M θ σ s =
      M.reward θ s (σ s) + (β / (1 - β)) * ∑ s' : S, M.μ s' * M.reward θ s' (σ s') := by
    intro s
    rw [V_det, hinv, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      rankOneMatrix, Matrix.of_apply, policyRewardVec]
  have hμr : ∑ s' : S, M.μ s' * M.reward θ s' (σ s') =
      (1 - β) * ((1 / (Fintype.card S : ℝ)) *
        ∑ s' : S, if σ s' = 1 then linDot (m s') θ else 0) := by
    have hterm : ∀ s' : S, M.μ s' * M.reward θ s' (σ s') =
        (1 - β) * (1 / (Fintype.card S : ℝ)) *
          (if σ s' = 1 then linDot (m s') θ else 0) := by
      intro s'
      have hμs : M.μ s' = 1 / (Fintype.card S : ℝ) := rfl
      rw [hμs, rankOneResetMDP_reward]
      by_cases hσ : σ s' = 1
      · simp [hσ]; ring
      · simp [hσ]
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  have hJ : J_det M θ σ = (1 / (Fintype.card S : ℝ)) *
      ∑ s : S, (if σ s = 1 then linDot (m s) θ else 0) := by
    unfold J_det
    simp_rw [hV_raw, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M.hμ_sum, one_mul, hμr]
    field_simp [h1β]
    ring
  refine ⟨hinv, hJ, ?_⟩
  intro s
  rw [hV_raw s, hμr, hJ]
  field_simp [h1β]

lemma max_zero_sub_min_zero (x : ℝ) : max x 0 - min x 0 = |x| := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, min_eq_right hx, abs_of_nonneg hx, sub_zero]
  · rw [max_eq_right hx, min_eq_left hx, abs_of_nonpos hx, zero_sub]

-- Lemma 2(2): Exact L1 span seminorm formula for rank-1 reset MDPs.
theorem lemma2_part2_rankOne_spanSeminorm
    {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] {d : ℕ}
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (m : S → Fin d → ℝ)
    (θ : Fin d → ℝ) :
    spanSeminorm (rankOneResetMDP β hβ0 hβ1 m) θ =
      (1 / (Fintype.card S : ℝ)) * ∑ s : S, |linDot (m s) θ| := by
  let M := rankOneResetMDP β hβ0 hβ1 m
  let σ_hi : S → Fin 2 := fun s => if 0 ≤ linDot (m s) θ then 1 else 0
  let σ_lo : S → Fin 2 := fun s => if linDot (m s) θ ≤ 0 then 1 else 0
  have hcard_nonneg : 0 ≤ (1 / (Fintype.card S : ℝ)) := by positivity
  have hJ_formula : ∀ σ : S → Fin 2, J_det M θ σ =
      (1 / (Fintype.card S : ℝ)) * ∑ s : S, (if σ s = 1 then linDot (m s) θ else 0) :=
    fun σ => (lemma2_part1_rankOne_V_and_J β hβ0 hβ1 m θ σ).2.1
  have hJ_hi : J_det M θ σ_hi =
      (1 / (Fintype.card S : ℝ)) * ∑ s : S, max (linDot (m s) θ) 0 := by
    rw [hJ_formula]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [σ_hi]
    by_cases h : 0 ≤ linDot (m s) θ
    · simp [h]
    · have hlt : linDot (m s) θ ≤ 0 := le_of_not_ge h
      simp [h, max_eq_right hlt]
  have hJ_lo : J_det M θ σ_lo =
      (1 / (Fintype.card S : ℝ)) * ∑ s : S, min (linDot (m s) θ) 0 := by
    rw [hJ_formula]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [σ_lo]
    by_cases h : linDot (m s) θ ≤ 0
    · simp [h]
    · have hgt : 0 ≤ linDot (m s) θ := le_of_not_ge h
      simp [h, min_eq_right hgt]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun σ : S → Fin 2 => J_det M θ σ) =
      J_det M θ σ_hi := by
    refine le_antisymm ?_ (Finset.le_sup' (f := fun σ : S → Fin 2 => J_det M θ σ)
      (Finset.mem_univ σ_hi))
    refine Finset.sup'_le Finset.univ_nonempty _ fun σ _ => ?_
    rw [hJ_hi, hJ_formula]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) hcard_nonneg
    by_cases hσ : σ s = 1
    · simp [hσ]
    · simp [hσ]
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun σ : S → Fin 2 => J_det M θ σ) =
      J_det M θ σ_lo := by
    refine le_antisymm (Finset.inf'_le (f := fun σ : S → Fin 2 => J_det M θ σ)
      (Finset.mem_univ σ_lo)) ?_
    refine Finset.le_inf' Finset.univ_nonempty _ fun σ _ => ?_
    rw [hJ_lo, hJ_formula]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) hcard_nonneg
    by_cases hσ : σ s = 1
    · simp [hσ]
    · simp [hσ]
  rw [spanSeminorm_eq_det_sup_sub_inf, hsup, hinf, hJ_hi, hJ_lo, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => max_zero_sub_min_zero (linDot (m s) θ)

-- Lemma 2(3): Exact per-state Bellman optimality characterization of K(pi).
theorem lemma2_part3_rankOne_compatibleCone
    {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] {d : ℕ}
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (m : S → Fin d → ℝ)
    (θ : Fin d → ℝ) :
    θ ∈ CompatibleCone (rankOneResetMDP β hβ0 hβ1 m) (expertAllOnes S) ↔
      ∀ s : S, 0 ≤ linDot (m s) θ := by
  let M := rankOneResetMDP β hβ0 hβ1 m
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  rw [mem_compatibleCone_iff_V_det_bellmanOpt]
  have hV := (lemma2_part1_rankOne_V_and_J β hβ0 hβ1 m θ (expertAllOnes S)).2.2
  have hPsum : ∀ (s : S) (a : Fin 2),
      ∑ s' : S, M.P s a s' * V_det M θ (expertAllOnes S) s' =
        J_det M θ (expertAllOnes S) := by
    intro s a
    rfl
  have hβM : M.β = β := rfl
  constructor
  · intro hOpt s
    have h0 := hOpt s 0
    rw [hPsum s 0, hV s, hβM] at h0
    have hr0 : M.reward θ s 0 = 0 := by simp [M, rankOneResetMDP_reward]
    have hr1 : M.reward θ s (expertAllOnes S s) = (1 - β) * linDot (m s) θ := by
      simp [M, expertAllOnes, rankOneResetMDP_reward]
    rw [hr0, hr1] at h0
    have hmul : 0 ≤ (1 - β) * linDot (m s) θ := by linarith
    exact nonneg_of_mul_nonneg_right hmul h1β_pos
  · intro hge s a
    rw [hPsum s a, hV s, hβM]
    fin_cases a
    · change M.reward θ s 0 + β * J_det M θ (expertAllOnes S) ≤
        M.reward θ s (expertAllOnes S s) + β * J_det M θ (expertAllOnes S)
      have hr0 : M.reward θ s 0 = 0 := by simp [M, rankOneResetMDP_reward]
      have hr1 : M.reward θ s (expertAllOnes S s) = (1 - β) * linDot (m s) θ := by
        simp [M, expertAllOnes, rankOneResetMDP_reward]
      rw [hr0, hr1]
      have hmul : 0 ≤ (1 - β) * linDot (m s) θ := mul_nonneg (le_of_lt h1β_pos) (hge s)
      linarith
    · exact le_rfl

lemma rankOne_strict_bellmanOpt
    {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] {d : ℕ}
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (m : S → Fin d → ℝ)
    (θ : Fin d → ℝ) (hpos : ∀ s : S, 0 < linDot (m s) θ) :
    let M := rankOneResetMDP β hβ0 hβ1 m
    ∀ (s : S) (a : Fin 2), a ≠ expertAllOnes S s →
      M.reward θ s a + M.β * ∑ s' : S, M.P s a s' * V_det M θ (expertAllOnes S) s' <
        V_det M θ (expertAllOnes S) s := by
  intro M s a hne
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hV := (lemma2_part1_rankOne_V_and_J β hβ0 hβ1 m θ (expertAllOnes S)).2.2 s
  have hPsum : ∑ s' : S, M.P s a s' * V_det M θ (expertAllOnes S) s' =
      J_det M θ (expertAllOnes S) := rfl
  have hβM : M.β = β := rfl
  rw [hPsum, hV, hβM]
  fin_cases a
  · change M.reward θ s 0 + β * J_det M θ (expertAllOnes S) <
      M.reward θ s (expertAllOnes S s) + β * J_det M θ (expertAllOnes S)
    have hr0 : M.reward θ s 0 = 0 := by simp [M, rankOneResetMDP_reward]
    have hr1 : M.reward θ s (expertAllOnes S s) = (1 - β) * linDot (m s) θ := by
      simp [M, expertAllOnes, rankOneResetMDP_reward]
    rw [hr0, hr1]
    have hmul : 0 < (1 - β) * linDot (m s) θ := mul_pos h1β_pos (hpos s)
    linarith
  · exact absurd rfl hne

-- Lemma 2 Remark: At beta = 0, identical formulas hold for ANY transition kernel P
-- (including deterministic self-loops).
theorem lemma2_remark_beta_zero_arbitrary_P
    {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] {d : ℕ}
    (M : FiniteMDP S (Fin 2) d) (m : S → Fin d → ℝ)
    (hβ : M.β = 0)
    (hμ : ∀ s : S, M.μ s = 1 / (Fintype.card S : ℝ))
    (hφ0 : ∀ (s : S) (j : Fin d), M.φ s 0 j = 0)
    (hφ1 : ∀ (s : S) (j : Fin d), M.φ s 1 j = m s j) :
    (∀ (θ : Fin d → ℝ) (σ : S → Fin 2) (s : S),
      V_det M θ σ s = M.reward θ s (σ s)) ∧
    (∀ (θ : Fin d → ℝ) (σ : S → Fin 2),
      J_det M θ σ = (1 / (Fintype.card S : ℝ)) *
        ∑ s : S, if σ s = 1 then linDot (m s) θ else 0) ∧
    (∀ θ : Fin d → ℝ,
      spanSeminorm M θ = (1 / (Fintype.card S : ℝ)) * ∑ s : S, |linDot (m s) θ|) ∧
    (∀ θ : Fin d → ℝ,
      θ ∈ CompatibleCone M (expertAllOnes S) ↔ ∀ s : S, 0 ≤ linDot (m s) θ) := by
  have hrew : ∀ (θ : Fin d → ℝ) (s : S) (a : Fin 2),
      M.reward θ s a = if a = 1 then linDot (m s) θ else 0 := by
    intro θ s a
    fin_cases a
    · simp [FiniteMDP.reward, hφ0]
    · simp [FiniteMDP.reward, linDot, hφ1]
  have hV : ∀ (θ : Fin d → ℝ) (σ : S → Fin 2) (s : S),
      V_det M θ σ s = M.reward θ s (σ s) := by
    intro θ σ s
    have hEval : BellmanEval M θ σ (fun s' => M.reward θ s' (σ s')) := by
      intro s'
      simp [hβ]
    exact ((lemma1_part1_bellmanEval_iff_eq_V_det M θ σ _).1 hEval).symm ▸ rfl
  have hJ : ∀ (θ : Fin d → ℝ) (σ : S → Fin 2),
      J_det M θ σ = (1 / (Fintype.card S : ℝ)) *
        ∑ s : S, if σ s = 1 then linDot (m s) θ else 0 := by
    intro θ σ
    unfold J_det
    simp_rw [hμ, hV, hrew, ← Finset.mul_sum]
  refine ⟨hV, hJ, ?_, ?_⟩
  · intro θ
    let σ_hi : S → Fin 2 := fun s => if 0 ≤ linDot (m s) θ then 1 else 0
    let σ_lo : S → Fin 2 := fun s => if linDot (m s) θ ≤ 0 then 1 else 0
    have hcard_nonneg : 0 ≤ (1 / (Fintype.card S : ℝ)) := by positivity
    have hJ_hi : J_det M θ σ_hi =
        (1 / (Fintype.card S : ℝ)) * ∑ s : S, max (linDot (m s) θ) 0 := by
      rw [hJ]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [σ_hi]
      by_cases h : 0 ≤ linDot (m s) θ
      · simp [h]
      · have hlt : linDot (m s) θ ≤ 0 := le_of_not_ge h
        simp [h, max_eq_right hlt]
    have hJ_lo : J_det M θ σ_lo =
        (1 / (Fintype.card S : ℝ)) * ∑ s : S, min (linDot (m s) θ) 0 := by
      rw [hJ]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [σ_lo]
      by_cases h : linDot (m s) θ ≤ 0
      · simp [h]
      · have hgt : 0 ≤ linDot (m s) θ := le_of_not_ge h
        simp [h, min_eq_right hgt]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun σ : S → Fin 2 => J_det M θ σ) =
        J_det M θ σ_hi := by
      refine le_antisymm ?_ (Finset.le_sup' (f := fun σ : S → Fin 2 => J_det M θ σ)
        (Finset.mem_univ σ_hi))
      refine Finset.sup'_le Finset.univ_nonempty _ fun σ _ => ?_
      rw [hJ_hi, hJ]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) hcard_nonneg
      by_cases hσ : σ s = 1
      · simp [hσ]
      · simp [hσ]
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun σ : S → Fin 2 => J_det M θ σ) =
        J_det M θ σ_lo := by
      refine le_antisymm (Finset.inf'_le (f := fun σ : S → Fin 2 => J_det M θ σ)
        (Finset.mem_univ σ_lo)) ?_
      refine Finset.le_inf' Finset.univ_nonempty _ fun σ _ => ?_
      rw [hJ_lo, hJ]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) hcard_nonneg
      by_cases hσ : σ s = 1
      · simp [hσ]
      · simp [hσ]
    rw [spanSeminorm_eq_det_sup_sub_inf, hsup, hinf, hJ_hi, hJ_lo, ← mul_sub,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ => max_zero_sub_min_zero (linDot (m s) θ)
  · intro θ
    rw [mem_compatibleCone_iff_V_det_bellmanOpt]
    constructor
    · intro hOpt s
      have h0 := hOpt s 0
      rw [hβ, zero_mul, add_zero, hV, hrew, hrew] at h0
      simpa [expertAllOnes] using h0
    · intro hge s a
      rw [hβ, zero_mul, add_zero, hV, hrew, hrew]
      fin_cases a
      · simpa [expertAllOnes] using hge s
      · simp [expertAllOnes]

def selfLoopBetaZeroMDP {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] {d : ℕ}
    (m : S → Fin d → ℝ) : FiniteMDP S (Fin 2) d where
  P s _ s' := if s' = s then 1 else 0
  μ _ := 1 / (Fintype.card S : ℝ)
  β := 0
  φ s a j := if a = 1 then m s j else 0
  hP_nonneg s _ s' := by by_cases h : s' = s <;> simp [h]
  hP_sum s _ := by simp
  hμ_nonneg _ := by positivity
  hμ_sum := by
    simp [Finset.sum_const, Finset.card_univ, div_eq_mul_inv]
  hβ_nonneg := le_rfl
  hβ_lt_one := zero_lt_one

-- Section 9: 3-SAT Formalization and Counting Bounds

abbrev Literal (k : ℕ) := Fin k × Bool
abbrev Clause (k : ℕ) := Fin 3 → Literal k
abbrev Formula3SAT (k m : ℕ) := Fin m → Clause k
abbrev Assignment (k : ℕ) := Fin k → Bool

def litSignInt (b : Bool) : ℤ := if b then 1 else -1

def litSignReal (b : Bool) : ℝ := if b then 1 else -1

lemma litSignInt_cast (b : Bool) : (litSignInt b : ℝ) = litSignReal b := by
  cases b <;> simp [litSignInt, litSignReal]

lemma abs_litSignReal (b : Bool) : |litSignReal b| = 1 := by
  cases b <;> simp [litSignReal]

lemma litSignReal_mul_self (b : Bool) : litSignReal b * litSignReal b = 1 := by
  cases b <;> simp [litSignReal]

def evalLit {k : ℕ} (α : Assignment k) (l : Literal k) : Bool :=
  α l.1 == l.2

def satClause {k : ℕ} (α : Assignment k) (C : Clause k) : Prop :=
  ∃ q : Fin 3, evalLit α (C q) = true

instance instDecidableSatClause {k : ℕ} (α : Assignment k) (C : Clause k) :
    Decidable (satClause α C) := by
  unfold satClause
  infer_instance

def satFormula {k m : ℕ} (α : Assignment k) (Φ : Formula3SAT k m) : Prop :=
  ∀ r : Fin m, satClause α (Φ r)

def Satisfiable {k m : ℕ} (Φ : Formula3SAT k m) : Prop :=
  ∃ α : Assignment k, satFormula α Φ

def DistinctVarsClause {k : ℕ} (C : Clause k) : Prop :=
  Function.Injective (fun q : Fin 3 => (C q).1)

def DistinctVarsFormula {k m : ℕ} (Φ : Formula3SAT k m) : Prop :=
  ∀ r : Fin m, DistinctVarsClause (Φ r)

def EveryVarOccurs {k m : ℕ} (Φ : Formula3SAT k m) : Prop :=
  ∀ j : Fin k, ∃ (r : Fin m) (q : Fin 3), (Φ r q).1 = j

def BoundedOccurrence (B : ℕ) {k m : ℕ} (Φ : Formula3SAT k m) : Prop :=
  ∀ j : Fin k, (Finset.univ.filter (fun r : Fin m => ∃ q : Fin 3, (Φ r q).1 = j)).card ≤ B

lemma everyVarOccurs_le_three_mul {k m : ℕ} (Φ : Formula3SAT k m) (h : EveryVarOccurs Φ) :
    k ≤ 3 * m := by
  let f : Fin k → Fin m × Fin 3 := fun j =>
    (Classical.choose (h j), Classical.choose (Classical.choose_spec (h j)))
  have hf_spec : ∀ j : Fin k, (Φ (f j).1 (f j).2).1 = j := fun j =>
    Classical.choose_spec (Classical.choose_spec (h j))
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    have h1 := hf_spec j₁
    have h2 := hf_spec j₂
    rw [heq] at h1
    exact h1.symm.trans h2
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_fin, Fintype.card_prod] at hcard
  omega

-- Section 10: Coordinate Indexing, Pair Indexing, and Reduction Construction I_beta(Phi)

def dim3SAT (k m : ℕ) : ℕ := 2 + k + m

def numPairs (k m : ℕ) : ℕ := 1 + k + 2 * m

abbrev PairIdx (k m : ℕ) : Type := Unit ⊕ Fin k ⊕ Fin m ⊕ Fin m

abbrev State3SAT (k m : ℕ) : Type := PairIdx k m × Bool

lemma card_pairIdx (k m : ℕ) : Fintype.card (PairIdx k m) = numPairs k m := by
  simp only [PairIdx, numPairs, Fintype.card_sum, Fintype.card_unique, Fintype.card_fin]
  omega

lemma card_state3SAT (k m : ℕ) : Fintype.card (State3SAT k m) = 2 * numPairs k m := by
  rw [Fintype.card_prod, card_pairIdx, Fintype.card_bool]
  ring

lemma numPairs_pos (k m : ℕ) : 0 < numPairs k m := by
  unfold numPairs; omega

lemma numPairs_le_six_mul {k m : ℕ} (hm : 1 ≤ m) (hk : k ≤ 3 * m) :
    numPairs k m ≤ 6 * m := by
  unfold numPairs; omega

lemma dim3SAT_le_four_mul_add_two {k m : ℕ} (hk : k ≤ 3 * m) :
    dim3SAT k m ≤ 4 * m + 2 := by
  unfold dim3SAT; omega

def idxZ {k m : ℕ} : Fin (dim3SAT k m) := ⟨0, by unfold dim3SAT; omega⟩

def idxU0 {k m : ℕ} : Fin (dim3SAT k m) := ⟨1, by unfold dim3SAT; omega⟩

def idxU {k m : ℕ} (j : Fin k) : Fin (dim3SAT k m) := ⟨2 + j.1, by unfold dim3SAT; omega⟩

def idxW {k m : ℕ} (r : Fin m) : Fin (dim3SAT k m) := ⟨2 + k + r.1, by unfold dim3SAT; omega⟩

lemma idxZ_ne_idxU0 {k m : ℕ} : (idxZ : Fin (dim3SAT k m)) ≠ idxU0 := by
  intro h; have := congrArg Fin.val h; simp [idxZ, idxU0] at this

lemma idxZ_ne_idxU {k m : ℕ} (j : Fin k) : (idxZ : Fin (dim3SAT k m)) ≠ idxU j := by
  intro h; have := congrArg Fin.val h; simp [idxZ, idxU] at this; omega

lemma idxZ_ne_idxW {k m : ℕ} (r : Fin m) : (idxZ : Fin (dim3SAT k m)) ≠ idxW r := by
  intro h; have := congrArg Fin.val h; simp [idxZ, idxW] at this; omega

lemma idxU0_ne_idxU {k m : ℕ} (j : Fin k) : (idxU0 : Fin (dim3SAT k m)) ≠ idxU j := by
  intro h; have := congrArg Fin.val h; simp [idxU0, idxU] at this; omega

lemma idxU0_ne_idxW {k m : ℕ} (r : Fin m) : (idxU0 : Fin (dim3SAT k m)) ≠ idxW r := by
  intro h; have := congrArg Fin.val h; simp [idxU0, idxW] at this; omega

lemma idxU_ne_idxW {k m : ℕ} (j : Fin k) (r : Fin m) :
    (idxU j : Fin (dim3SAT k m)) ≠ idxW r := by
  intro h; have := congrArg Fin.val h; simp [idxU, idxW] at this; omega

lemma idxU_injective {k m : ℕ} : Function.Injective (idxU (k := k) (m := m)) := by
  intro j₁ j₂ h
  have hv := congrArg Fin.val h
  simp only [idxU] at hv
  exact Fin.ext (by omega)

lemma idxW_injective {k m : ℕ} : Function.Injective (idxW (k := k) (m := m)) := by
  intro r₁ r₂ h
  have hv := congrArg Fin.val h
  simp only [idxW] at hv
  exact Fin.ext (by omega)

lemma fin_dim3SAT_cases {k m : ℕ} (i : Fin (dim3SAT k m)) :
    i = idxZ ∨ i = idxU0 ∨ (∃ j : Fin k, i = idxU j) ∨ (∃ r : Fin m, i = idxW r) := by
  rcases i with ⟨v, hv⟩
  unfold dim3SAT at hv
  by_cases h0 : v = 0
  · left; exact Fin.ext h0
  · by_cases h1 : v = 1
    · right; left; exact Fin.ext h1
    · by_cases h2 : v < 2 + k
      · right; right; left
        refine ⟨⟨v - 2, by omega⟩, Fin.ext ?_⟩
        simp [idxU]; omega
      · right; right; right
        refine ⟨⟨v - (2 + k), by omega⟩, Fin.ext ?_⟩
        simp [idxW]; omega

def gFunc {k m : ℕ} (Φ : Formula3SAT k m) (p : PairIdx k m)
    (θ : Fin (dim3SAT k m) → ℝ) : ℝ :=
  match p with
  | Sum.inl () => θ idxU0
  | Sum.inr (Sum.inl j) => θ (idxU j)
  | Sum.inr (Sum.inr (Sum.inl r)) => θ (idxW r)
  | Sum.inr (Sum.inr (Sum.inr r)) =>
      -(θ idxU0 + (∑ q : Fin 3, litSignReal (Φ r q).2 * θ (idxU (Φ r q).1)) + θ (idxW r))

def aVecInt {k m : ℕ} (Φ : Formula3SAT k m) (p : PairIdx k m)
    (i : Fin (dim3SAT k m)) : ℤ :=
  match p with
  | Sum.inl () => if i = idxU0 then 1 else 0
  | Sum.inr (Sum.inl j) => if i = idxU j then 1 else 0
  | Sum.inr (Sum.inr (Sum.inl r)) => if i = idxW r then 1 else 0
  | Sum.inr (Sum.inr (Sum.inr r)) =>
      -((if i = idxU0 then (1 : ℤ) else 0) +
        (∑ q : Fin 3, if i = idxU (Φ r q).1 then litSignInt (Φ r q).2 else 0) +
        (if i = idxW r then (1 : ℤ) else 0))

lemma aVecInt_idxZ {k m : ℕ} (Φ : Formula3SAT k m) (p : PairIdx k m) :
    aVecInt Φ p idxZ = 0 := by
  rcases p with ⟨⟩ | j | r | r
  · simp [aVecInt, idxZ_ne_idxU0]
  · simp [aVecInt, idxZ_ne_idxU]
  · simp [aVecInt, idxZ_ne_idxW]
  · simp [aVecInt, idxZ_ne_idxU0, idxZ_ne_idxU, idxZ_ne_idxW]

lemma abs_aVecInt_le_three {k m : ℕ} (Φ : Formula3SAT k m) (p : PairIdx k m)
    (i : Fin (dim3SAT k m)) : |aVecInt Φ p i| ≤ 3 := by
  rcases p with ⟨⟩ | j | r | r
  · dsimp only [aVecInt]; split_ifs <;> norm_num
  · dsimp only [aVecInt]; split_ifs <;> norm_num
  · dsimp only [aVecInt]; split_ifs <;> norm_num
  · dsimp only [aVecInt]
    rw [abs_neg]
    rcases fin_dim3SAT_cases i with rfl | rfl | ⟨j, rfl⟩ | ⟨r', rfl⟩
    · simp [idxZ_ne_idxU0, idxZ_ne_idxU, idxZ_ne_idxW]
    · simp [idxU0_ne_idxU, idxU0_ne_idxW]
    · have h1 : (idxU j : Fin (dim3SAT k m)) ≠ idxU0 := (idxU0_ne_idxU j).symm
      have h2 : (idxU j : Fin (dim3SAT k m)) ≠ idxW r := idxU_ne_idxW j r
      simp only [h1, h2, ↓reduceIte, zero_add, add_zero]
      calc
        |∑ q : Fin 3, if idxU j = idxU (Φ r q).1 then litSignInt (Φ r q).2 else 0|
          ≤ ∑ q : Fin 3, |if idxU j = idxU (Φ r q).1 then litSignInt (Φ r q).2 else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q : Fin 3, (1 : ℤ) := by
            refine Finset.sum_le_sum fun q _ => ?_
            split_ifs
            · cases (Φ r q).2 <;> simp [litSignInt]
            · norm_num
        _ = 3 := by norm_num
    · have h1 : (idxW r' : Fin (dim3SAT k m)) ≠ idxU0 := (idxU0_ne_idxW r').symm
      have h2 : ∀ q : Fin 3, (idxW r' : Fin (dim3SAT k m)) ≠ idxU (Φ r q).1 :=
        fun q => (idxU_ne_idxW (Φ r q).1 r').symm
      simp only [h1, h2, ↓reduceIte, Finset.sum_const_zero, zero_add]
      split_ifs <;> norm_num

lemma abs_aVecInt_le_one_of_distinct {k m : ℕ} (Φ : Formula3SAT k m)
    (hdist : DistinctVarsFormula Φ) (p : PairIdx k m) (i : Fin (dim3SAT k m)) :
    |aVecInt Φ p i| ≤ 1 := by
  rcases p with ⟨⟩ | j | r | r
  · dsimp only [aVecInt]; split_ifs <;> norm_num
  · dsimp only [aVecInt]; split_ifs <;> norm_num
  · dsimp only [aVecInt]; split_ifs <;> norm_num
  · dsimp only [aVecInt]
    rw [abs_neg]
    rcases fin_dim3SAT_cases i with rfl | rfl | ⟨j, rfl⟩ | ⟨r', rfl⟩
    · simp [idxZ_ne_idxU0, idxZ_ne_idxU, idxZ_ne_idxW]
    · simp [idxU0_ne_idxU, idxU0_ne_idxW]
    · have h1 : (idxU j : Fin (dim3SAT k m)) ≠ idxU0 := (idxU0_ne_idxU j).symm
      have h2 : (idxU j : Fin (dim3SAT k m)) ≠ idxW r := idxU_ne_idxW j r
      simp only [h1, h2, ↓reduceIte, zero_add, add_zero]
      by_cases hex : ∃ q₀ : Fin 3, (Φ r q₀).1 = j
      · rcases hex with ⟨q₀, hq₀⟩
        have hsum : (∑ q : Fin 3,
            if (idxU j : Fin (dim3SAT k m)) = idxU (Φ r q).1 then litSignInt (Φ r q).2 else 0) =
            litSignInt (Φ r q₀).2 := by
          rw [Finset.sum_eq_single q₀]
          · simp [hq₀]
          · intro q _ hne
            have hneq : (Φ r q).1 ≠ j := by
              intro heq
              exact hne (hdist r (heq.trans hq₀.symm))
            have hneq' : (idxU j : Fin (dim3SAT k m)) ≠ idxU (Φ r q).1 := fun h =>
              hneq (idxU_injective h).symm
            simp [hneq']
          · intro hnot; exact absurd (Finset.mem_univ q₀) hnot
        rw [hsum]
        cases (Φ r q₀).2 <;> simp [litSignInt]
      · push_neg at hex
        have hzero : ∀ q : Fin 3,
            (if (idxU j : Fin (dim3SAT k m)) = idxU (Φ r q).1 then litSignInt (Φ r q).2 else 0) =
              0 := by
          intro q
          have hneq' : (idxU j : Fin (dim3SAT k m)) ≠ idxU (Φ r q).1 := fun h =>
            hex q (idxU_injective h).symm
          simp [hneq']
        simp [hzero]
    · have h1 : (idxW r' : Fin (dim3SAT k m)) ≠ idxU0 := (idxU0_ne_idxW r').symm
      have h2 : ∀ q : Fin 3, (idxW r' : Fin (dim3SAT k m)) ≠ idxU (Φ r q).1 :=
        fun q => (idxU_ne_idxW (Φ r q).1 r').symm
      simp only [h1, h2, ↓reduceIte, Finset.sum_const_zero, zero_add]
      split_ifs <;> norm_num

lemma linDot_aVecInt {k m : ℕ} (Φ : Formula3SAT k m) (p : PairIdx k m)
    (θ : Fin (dim3SAT k m) → ℝ) :
    linDot (fun i => (aVecInt Φ p i : ℝ)) θ = gFunc Φ p θ := by
  unfold linDot
  rcases p with ⟨⟩ | j | r | r
  · simp [aVecInt, gFunc]
  · simp [aVecInt, gFunc]
  · simp [aVecInt, gFunc]
  · simp only [aVecInt, gFunc, Int.cast_neg, Int.cast_add, Int.cast_sum, neg_mul,
      Finset.sum_neg_distrib, add_mul, Finset.sum_add_distrib]
    congr 1
    have h1 : (∑ i : Fin (dim3SAT k m),
        ((if i = idxU0 then (1 : ℤ) else 0 : ℤ) : ℝ) * θ i) = θ idxU0 := by
      simp [apply_ite]
    have h2 : (∑ i : Fin (dim3SAT k m),
        ((if i = idxW r then (1 : ℤ) else 0 : ℤ) : ℝ) * θ i) = θ (idxW r) := by
      simp [apply_ite]
    have h3 : (∑ i : Fin (dim3SAT k m),
        (∑ q : Fin 3, ((if i = idxU (Φ r q).1 then litSignInt (Φ r q).2 else 0 : ℤ) : ℝ)) * θ i) =
        ∑ q : Fin 3, litSignReal (Φ r q).2 * θ (idxU (Φ r q).1) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hq : ∀ i : Fin (dim3SAT k m),
          ((if i = idxU (Φ r q).1 then litSignInt (Φ r q).2 else 0 : ℤ) : ℝ) * θ i =
            if i = idxU (Φ r q).1 then litSignReal (Φ r q).2 * θ i else 0 := by
        intro i
        by_cases hi : i = idxU (Φ r q).1 <;> simp [hi, litSignInt_cast]
      simp_rw [hq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h1, h2, h3]

def eZInt {k m : ℕ} (i : Fin (dim3SAT k m)) : ℤ :=
  if i = idxZ then 1 else 0

def mVecInt {k m : ℕ} (Φ : Formula3SAT k m) (s : State3SAT k m)
    (i : Fin (dim3SAT k m)) : ℤ :=
  match s with
  | (p, true) => eZInt i + aVecInt Φ p i
  | (p, false) => eZInt i - aVecInt Φ p i

def mVecRat {k m : ℕ} (Φ : Formula3SAT k m) (s : State3SAT k m)
    (i : Fin (dim3SAT k m)) : ℚ :=
  (mVecInt Φ s i : ℚ)

lemma abs_mVecInt_le_three {k m : ℕ} (Φ : Formula3SAT k m) (s : State3SAT k m)
    (i : Fin (dim3SAT k m)) : |mVecInt Φ s i| ≤ 3 := by
  rcases s with ⟨p, b⟩
  by_cases hi : i = idxZ
  · subst hi
    cases b <;> simp [mVecInt, eZInt, aVecInt_idxZ]
  · cases b
    · simp only [mVecInt, eZInt, hi, ↓reduceIte, zero_sub, abs_neg]
      exact abs_aVecInt_le_three Φ p i
    · simp only [mVecInt, eZInt, hi, ↓reduceIte, zero_add]
      exact abs_aVecInt_le_three Φ p i

lemma abs_mVecInt_le_one_of_distinct {k m : ℕ} (Φ : Formula3SAT k m)
    (hdist : DistinctVarsFormula Φ) (s : State3SAT k m) (i : Fin (dim3SAT k m)) :
    |mVecInt Φ s i| ≤ 1 := by
  rcases s with ⟨p, b⟩
  by_cases hi : i = idxZ
  · subst hi
    cases b <;> simp [mVecInt, eZInt, aVecInt_idxZ]
  · cases b
    · simp only [mVecInt, eZInt, hi, ↓reduceIte, zero_sub, abs_neg]
      exact abs_aVecInt_le_one_of_distinct Φ hdist p i
    · simp only [mVecInt, eZInt, hi, ↓reduceIte, zero_add]
      exact abs_aVecInt_le_one_of_distinct Φ hdist p i

lemma linDot_eZInt {k m : ℕ} (θ : Fin (dim3SAT k m) → ℝ) :
    linDot (fun i => (eZInt i : ℝ)) θ = θ idxZ := by
  unfold linDot eZInt
  have h : ∀ i : Fin (dim3SAT k m),
      ((if i = idxZ then (1 : ℤ) else 0 : ℤ) : ℝ) * θ i = if i = idxZ then θ i else 0 := by
    intro i; by_cases hi : i = idxZ <;> simp [hi]
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma linDot_mVec_pos {k m : ℕ} (Φ : Formula3SAT k m) (p : PairIdx k m)
    (θ : Fin (dim3SAT k m) → ℝ) :
    linDot (fun i => (mVecRat Φ (p, true) i : ℝ)) θ = θ idxZ + gFunc Φ p θ := by
  have hcast : ∀ i : Fin (dim3SAT k m),
      (mVecRat Φ (p, true) i : ℝ) * θ i =
        (eZInt i : ℝ) * θ i + (aVecInt Φ p i : ℝ) * θ i := by
    intro i
    unfold mVecRat mVecInt
    push_cast
    ring
  unfold linDot
  simp_rw [hcast, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (linDot_eZInt θ) (linDot_aVecInt Φ p θ)

lemma linDot_mVec_neg {k m : ℕ} (Φ : Formula3SAT k m) (p : PairIdx k m)
    (θ : Fin (dim3SAT k m) → ℝ) :
    linDot (fun i => (mVecRat Φ (p, false) i : ℝ)) θ = θ idxZ - gFunc Φ p θ := by
  have hcast : ∀ i : Fin (dim3SAT k m),
      (mVecRat Φ (p, false) i : ℝ) * θ i =
        (eZInt i : ℝ) * θ i - (aVecInt Φ p i : ℝ) * θ i := by
    intro i
    unfold mVecRat mVecInt
    push_cast
    ring
  unfold linDot
  simp_rw [hcast, Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (linDot_eZInt θ) (linDot_aVecInt Φ p θ)

def redRationalMDP {k m : ℕ} (Φ : Formula3SAT k m) (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    RationalMDP (State3SAT k m) (Fin 2) (dim3SAT k m) :=
  rankOneResetRationalMDP β hβ0 hβ1 (mVecRat Φ)

def redMDP {k m : ℕ} (Φ : Formula3SAT k m) (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    FiniteMDP (State3SAT k m) (Fin 2) (dim3SAT k m) :=
  (redRationalMDP Φ β hβ0 hβ1).toFiniteMDP

def redExpert (k m : ℕ) : State3SAT k m → Fin 2 :=
  expertAllOnes (State3SAT k m)

def redCenterRat (k m : ℕ) : Fin (dim3SAT k m) → ℚ :=
  fun i => (eZInt i : ℚ)

def redCenterReal (k m : ℕ) : Fin (dim3SAT k m) → ℝ :=
  fun i => (redCenterRat k m i : ℝ)

lemma redCenterReal_idxZ (k m : ℕ) : redCenterReal k m idxZ = 1 := by
  simp [redCenterReal, redCenterRat, eZInt]

lemma redCenterReal_of_ne_idxZ {k m : ℕ} {i : Fin (dim3SAT k m)} (hi : i ≠ idxZ) :
    redCenterReal k m i = 0 := by
  simp [redCenterReal, redCenterRat, eZInt, hi]

lemma gFunc_redCenter {k m : ℕ} (Φ : Formula3SAT k m) (p : PairIdx k m) :
    gFunc Φ p (redCenterReal k m) = 0 := by
  rcases p with ⟨⟩ | j | r | r
  · simp [gFunc, redCenterReal_of_ne_idxZ idxZ_ne_idxU0.symm]
  · simp [gFunc, redCenterReal_of_ne_idxZ (idxZ_ne_idxU j).symm]
  · simp [gFunc, redCenterReal_of_ne_idxZ (idxZ_ne_idxW r).symm]
  · have hq : ∀ q : Fin 3, redCenterReal k m (idxU (Φ r q).1) = 0 :=
      fun q => redCenterReal_of_ne_idxZ (idxZ_ne_idxU (Φ r q).1).symm
    simp [gFunc, redCenterReal_of_ne_idxZ idxZ_ne_idxU0.symm,
      redCenterReal_of_ne_idxZ (idxZ_ne_idxW r).symm, hq]

lemma gFunc_sub_redCenter {k m : ℕ} (Φ : Formula3SAT k m) (p : PairIdx k m)
    (θ : Fin (dim3SAT k m) → ℝ) :
    gFunc Φ p (θ - redCenterReal k m) = gFunc Φ p θ := by
  rw [← linDot_aVecInt, ← linDot_aVecInt]
  unfold linDot
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = idxZ
  · subst hi; simp [aVecInt_idxZ]
  · simp [Pi.sub_apply, redCenterReal_of_ne_idxZ hi]

-- Section 11: Exact Formulas (Claims 1-3) and Valid Promised Instance

lemma redMDP_eq_rankOne {k m : ℕ} (Φ : Formula3SAT k m) (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    redMDP Φ β hβ0 hβ1 =
      rankOneResetMDP (β : ℝ) (by exact_mod_cast hβ0) (by exact_mod_cast hβ1)
        (fun s i => (mVecRat Φ s i : ℝ)) :=
  rankOneResetRationalMDP_toFiniteMDP β hβ0 hβ1 (mVecRat Φ)

-- Equation (1): Exact span seminorm on the reduction MDP I_beta(Phi).
theorem redMDP_spanSeminorm_eq {k m : ℕ} (Φ : Formula3SAT k m)
    (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (θ : Fin (dim3SAT k m) → ℝ) :
    spanSeminorm (redMDP Φ β hβ0 hβ1) θ =
      (1 / (2 * (numPairs k m : ℝ))) *
        ∑ p : PairIdx k m, (|θ idxZ + gFunc Φ p θ| + |θ idxZ - gFunc Φ p θ|) := by
  rw [redMDP_eq_rankOne, lemma2_part2_rankOne_spanSeminorm, card_state3SAT]
  push_cast
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_bool, linDot_mVec_pos, linDot_mVec_neg]

-- Claim 1: The span seminorm is a genuine norm on R^d (trivial zero-span subspace {0}).
theorem claim1_genuine_norm {k m : ℕ} (Φ : Formula3SAT k m)
    (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (θ : Fin (dim3SAT k m) → ℝ) :
    spanSeminorm (redMDP Φ β hβ0 hβ1) θ = 0 ↔ θ = 0 := by
  constructor
  · intro h0
    rw [redMDP_spanSeminorm_eq] at h0
    have hpos : (0 : ℝ) < 1 / (2 * (numPairs k m : ℝ)) := by
      have hN : (0 : ℝ) < (numPairs k m : ℝ) := by exact_mod_cast numPairs_pos k m
      positivity
    have hsum : ∑ p : PairIdx k m, (|θ idxZ + gFunc Φ p θ| + |θ idxZ - gFunc Φ p θ|) = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h (ne_of_gt hpos)
      · exact h
    have hterm : ∀ p : PairIdx k m, |θ idxZ + gFunc Φ p θ| + |θ idxZ - gFunc Φ p θ| = 0 := by
      intro p
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun p' _ => add_nonneg (abs_nonneg _)
        (abs_nonneg _))).mp hsum p (Finset.mem_univ p)
    have hpair : ∀ p : PairIdx k m, θ idxZ = 0 ∧ gFunc Φ p θ = 0 := by
      intro p
      have hp := hterm p
      have h1 : |θ idxZ + gFunc Φ p θ| = 0 := by
        have ha := abs_nonneg (θ idxZ + gFunc Φ p θ)
        have hb := abs_nonneg (θ idxZ - gFunc Φ p θ)
        linarith
      have h2 : |θ idxZ - gFunc Φ p θ| = 0 := by
        have ha := abs_nonneg (θ idxZ + gFunc Φ p θ)
        have hb := abs_nonneg (θ idxZ - gFunc Φ p θ)
        linarith
      rw [abs_eq_zero] at h1 h2
      constructor <;> linarith
    ext i
    rcases fin_dim3SAT_cases i with rfl | rfl | ⟨j, rfl⟩ | ⟨r, rfl⟩
    · exact (hpair (Sum.inl ())).1
    · exact (hpair (Sum.inl ())).2
    · exact (hpair (Sum.inr (Sum.inl j))).2
    · exact (hpair (Sum.inr (Sum.inr (Sum.inl r)))).2
  · intro h0
    subst h0
    rw [redMDP_spanSeminorm_eq]
    have hg0 : ∀ p : PairIdx k m, gFunc Φ p 0 = 0 := by
      intro p
      rw [← linDot_aVecInt]
      simp [linDot]
    simp [hg0]

-- Claim 2(a): Exact characterization of K(pi) = { |g_p(theta)| <= z for all p }.
theorem claim2_compatibleCone_iff {k m : ℕ} (Φ : Formula3SAT k m)
    (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (θ : Fin (dim3SAT k m) → ℝ) :
    θ ∈ CompatibleCone (redMDP Φ β hβ0 hβ1) (redExpert k m) ↔
      ∀ p : PairIdx k m, |gFunc Φ p θ| ≤ θ idxZ := by
  rw [redMDP_eq_rankOne, redExpert, lemma2_part3_rankOne_compatibleCone]
  constructor
  · intro h p
    have hp := h (p, true)
    have hm := h (p, false)
    rw [linDot_mVec_pos] at hp
    rw [linDot_mVec_neg] at hm
    rw [abs_le]
    constructor <;> linarith
  · intro h s
    rcases s with ⟨p, b⟩
    have hp := abs_le.mp (h p)
    cases b
    · rw [linDot_mVec_neg]; linarith
    · rw [linDot_mVec_pos]; linarith

-- Claim 2(b): Center c = e_1 has ||c||_D = 1, lies strictly in int(K(pi)), and makes pi strictly optimal.
theorem claim2_center_properties {k m : ℕ} (Φ : Formula3SAT k m)
    (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let M := redMDP Φ β hβ0 hβ1
    let c := redCenterReal k m
    spanSeminorm M c = 1 ∧
    c ∈ CompatibleCone M (redExpert k m) ∧
    c ∈ interior (CompatibleCone M (redExpert k m)) ∧
    (∀ (s : State3SAT k m) (a : Fin 2), a ≠ redExpert k m s →
      M.reward c s a + M.β * ∑ s' : State3SAT k m, M.P s a s' * V_det M c (redExpert k m) s' <
        V_det M c (redExpert k m) s) := by
  intro M c
  have hNpos : (0 : ℝ) < (numPairs k m : ℝ) := by exact_mod_cast numPairs_pos k m
  have hspan : spanSeminorm M c = 1 := by
    dsimp only [M, c]
    rw [redMDP_spanSeminorm_eq]
    simp_rw [redCenterReal_idxZ, gFunc_redCenter, add_zero, sub_zero, abs_one]
    rw [Finset.sum_const, Finset.card_univ, card_pairIdx]
    field_simp [ne_of_gt hNpos]
    ring
  have hin : c ∈ CompatibleCone M (redExpert k m) := by
    dsimp only [M, c]
    rw [claim2_compatibleCone_iff]
    intro p
    rw [gFunc_redCenter, abs_zero, redCenterReal_idxZ]
    linarith
  have hint : c ∈ interior (CompatibleCone M (redExpert k m)) := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨(1 : ℝ) / 10, by norm_num, ?_⟩
    intro θ hθ
    rw [Metric.mem_ball] at hθ
    dsimp only [M]
    rw [claim2_compatibleCone_iff]
    have hcoord : ∀ i : Fin (dim3SAT k m), |θ i - redCenterReal k m i| < 1 / 10 := fun i => by
      have hd := lt_of_le_of_lt (dist_le_pi_dist θ c i) hθ
      rwa [Real.dist_eq] at hd
    have hz : 9 / 10 < θ idxZ := by
      have h := abs_lt.mp (hcoord idxZ)
      rw [redCenterReal_idxZ] at h
      linarith
    have hother : ∀ i : Fin (dim3SAT k m), i ≠ idxZ → |θ i| < 1 / 10 := by
      intro i hi
      have h := hcoord i
      rwa [redCenterReal_of_ne_idxZ hi, sub_zero] at h
    intro p
    rcases p with ⟨⟩ | j | r | r
    · have h := hother idxU0 idxZ_ne_idxU0.symm
      dsimp only [gFunc]; linarith
    · have h := hother (idxU j) (idxZ_ne_idxU j).symm
      dsimp only [gFunc]; linarith
    · have h := hother (idxW r) (idxZ_ne_idxW r).symm
      dsimp only [gFunc]; linarith
    · dsimp only [gFunc]
      rw [abs_neg]
      have h1 := hother idxU0 idxZ_ne_idxU0.symm
      have h2 := hother (idxW r) (idxZ_ne_idxW r).symm
      have h3 : |∑ q : Fin 3, litSignReal (Φ r q).2 * θ (idxU (Φ r q).1)| < 3 / 10 := by
        calc
          |∑ q : Fin 3, litSignReal (Φ r q).2 * θ (idxU (Φ r q).1)|
            ≤ ∑ q : Fin 3, |litSignReal (Φ r q).2 * θ (idxU (Φ r q).1)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ q : Fin 3, |θ (idxU (Φ r q).1)| := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [abs_mul, abs_litSignReal, one_mul]
          _ < ∑ _q : Fin 3, ((1 : ℝ) / 10) := by
              refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q _ =>
                hother (idxU (Φ r q).1) (idxZ_ne_idxU (Φ r q).1).symm
          _ = 3 / 10 := by norm_num
      have htri1 := abs_add_le (θ idxU0 + ∑ q : Fin 3, litSignReal (Φ r q).2 * θ (idxU (Φ r q).1))
        (θ (idxW r))
      have htri2 := abs_add_le (θ idxU0) (∑ q : Fin 3, litSignReal (Φ r q).2 * θ (idxU (Φ r q).1))
      linarith
  have hstrict : ∀ (s : State3SAT k m) (a : Fin 2), a ≠ redExpert k m s →
      M.reward c s a + M.β * ∑ s' : State3SAT k m, M.P s a s' * V_det M c (redExpert k m) s' <
        V_det M c (redExpert k m) s := by
    change ∀ (s : State3SAT k m) (a : Fin 2), a ≠ expertAllOnes (State3SAT k m) s → _
    have hM := redMDP_eq_rankOne Φ β hβ0 hβ1
    dsimp only [M]
    rw [hM]
    refine rankOne_strict_bellmanOpt (β : ℝ) (by exact_mod_cast hβ0) (by exact_mod_cast hβ1)
      (fun s i => (mVecRat Φ s i : ℝ)) c ?_
    intro s
    rcases s with ⟨p, b⟩
    dsimp only [c]
    cases b
    · rw [linDot_mVec_neg, gFunc_redCenter, redCenterReal_idxZ]; norm_num
    · rw [linDot_mVec_pos, gFunc_redCenter, redCenterReal_idxZ]; norm_num
  exact ⟨hspan, hin, hint, hstrict⟩

-- Valid PromisedFCSInstance I_beta(Phi) with threshold b = 1.
def redInstance {k m : ℕ} (Φ : Formula3SAT k m) (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    PromisedFCSInstance (State3SAT k m) (Fin 2) (dim3SAT k m) where
  M := redRationalMDP Φ β hβ0 hβ1
  π := redExpert k m
  c := redCenterRat k m
  b := 1
  hd := by unfold dim3SAT; omega
  hb_nonneg := by norm_num
  hb_le_two := by norm_num
  hc_span := (claim2_center_properties Φ β hβ0 hβ1).1
  hK_pos := ⟨redCenterReal k m, (claim2_center_properties Φ β hβ0 hβ1).2.1,
    by
      change 0 < spanSeminorm (redMDP Φ β hβ0 hβ1) (redCenterReal k m)
      rw [(claim2_center_properties Φ β hβ0 hβ1).1]
      norm_num⟩

-- Claim 3: Normalization ||theta||_D = z on K(pi) and exact distance identity on normalized K(pi).
theorem claim3_normalization_and_distance {k m : ℕ} (Φ : Formula3SAT k m)
    (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let M := redMDP Φ β hβ0 hβ1
    let c := redCenterReal k m
    (∀ θ ∈ CompatibleCone M (redExpert k m), spanSeminorm M θ = θ idxZ) ∧
    (∀ θ, θ ∈ NormalizedCompatible M (redExpert k m) ↔
      θ idxZ = 1 ∧ ∀ p : PairIdx k m, |gFunc Φ p θ| ≤ 1) ∧
    (∀ θ ∈ NormalizedCompatible M (redExpert k m),
      spanSeminorm M (θ - c) =
        (1 / (numPairs k m : ℝ)) * ∑ p : PairIdx k m, |gFunc Φ p θ| ∧
      spanSeminorm M (θ - c) =
        1 - (1 / (numPairs k m : ℝ)) * ∑ p : PairIdx k m, (1 - |gFunc Φ p θ|) ∧
      spanSeminorm M (θ - c) ≤ 1) := by
  intro M c
  have hNpos : (0 : ℝ) < (numPairs k m : ℝ) := by exact_mod_cast numPairs_pos k m
  have hnorm : ∀ θ ∈ CompatibleCone M (redExpert k m), spanSeminorm M θ = θ idxZ := by
    intro θ hθ
    rw [claim2_compatibleCone_iff] at hθ
    rw [redMDP_spanSeminorm_eq]
    have hterm : ∀ p : PairIdx k m,
        |θ idxZ + gFunc Φ p θ| + |θ idxZ - gFunc Φ p θ| = 2 * θ idxZ := by
      intro p
      have hp := abs_le.mp (hθ p)
      rw [abs_of_nonneg (by linarith : 0 ≤ θ idxZ + gFunc Φ p θ),
        abs_of_nonneg (by linarith : 0 ≤ θ idxZ - gFunc Φ p θ)]
      ring
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, card_pairIdx]
    field_simp [ne_of_gt hNpos]
    ring
  have hset : ∀ θ, θ ∈ NormalizedCompatible M (redExpert k m) ↔
      θ idxZ = 1 ∧ ∀ p : PairIdx k m, |gFunc Φ p θ| ≤ 1 := by
    intro θ
    constructor
    · rintro ⟨hK, h1⟩
      have hz : θ idxZ = 1 := by rw [← hnorm θ hK]; exact h1
      rw [claim2_compatibleCone_iff] at hK
      exact ⟨hz, fun p => hz ▸ hK p⟩
    · rintro ⟨hz, hg⟩
      have hK : θ ∈ CompatibleCone M (redExpert k m) := by
        rw [claim2_compatibleCone_iff]
        intro p; rw [hz]; exact hg p
      exact ⟨hK, by rw [hnorm θ hK, hz]⟩
  refine ⟨hnorm, hset, ?_⟩
  intro θ hθ
  rcases (hset θ).1 hθ with ⟨hz, hg⟩
  have hdist1 : spanSeminorm M (θ - c) =
      (1 / (numPairs k m : ℝ)) * ∑ p : PairIdx k m, |gFunc Φ p θ| := by
    rw [redMDP_spanSeminorm_eq]
    have hzsub : (θ - c) idxZ = 0 := by
      simp only [Pi.sub_apply, hz, c, redCenterReal_idxZ, sub_self]
    have hterm : ∀ p : PairIdx k m,
        |(θ - c) idxZ + gFunc Φ p (θ - c)| + |(θ - c) idxZ - gFunc Φ p (θ - c)| =
          2 * |gFunc Φ p θ| := by
      intro p
      rw [hzsub, gFunc_sub_redCenter, zero_add, zero_sub, abs_neg]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    field_simp [ne_of_gt hNpos]
  have hdist2 : spanSeminorm M (θ - c) =
      1 - (1 / (numPairs k m : ℝ)) * ∑ p : PairIdx k m, (1 - |gFunc Φ p θ|) := by
    rw [hdist1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_pairIdx]
    field_simp [ne_of_gt hNpos]
    ring
  have hle1 : spanSeminorm M (θ - c) ≤ 1 := by
    rw [hdist2]
    have hsum_nn : 0 ≤ ∑ p : PairIdx k m, (1 - |gFunc Φ p θ|) :=
      Finset.sum_nonneg fun p _ => by linarith [hg p]
    have hprod_nn : 0 ≤ (1 / (numPairs k m : ℝ)) * ∑ p : PairIdx k m, (1 - |gFunc Φ p θ|) :=
      mul_nonneg (by positivity) hsum_nn
    linarith
  exact ⟨hdist1, hdist2, hle1⟩

-- Rational magnitude / strong NP-hardness bounds on the reduction instance entries.
theorem reduction_magnitude_bounds {k m : ℕ} (Φ : Formula3SAT k m)
    (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let Mq := redRationalMDP Φ β hβ0 hβ1
    Fintype.card (State3SAT k m) = 2 * numPairs k m ∧
    Fintype.card (Fin 2) = 2 ∧
    (∀ s a s', Mq.P s a s' = 1 / (2 * numPairs k m : ℚ)) ∧
    (∀ s, Mq.μ s = 1 / (2 * numPairs k m : ℚ)) ∧
    (∀ s a i, ∃ num : ℤ,
      Mq.φ s a i = (num : ℚ) / (β.den : ℚ) ∧
      |num| ≤ 3 * (β.den : ℤ) ∧
      (DistinctVarsFormula Φ → |num| ≤ (β.den : ℤ))) ∧
    (β = 0 → DistinctVarsFormula Φ →
      ∀ s a i, Mq.φ s a i = -1 ∨ Mq.φ s a i = 0 ∨ Mq.φ s a i = 1) := by
  intro Mq
  have hden_ne : (β.den : ℚ) ≠ 0 := by exact_mod_cast β.den_nz
  have hβ_eq : β = (β.num : ℚ) / (β.den : ℚ) := (Rat.num_div_den β).symm
  have h1β_num : 1 - β = (((β.den : ℤ) - β.num : ℤ) : ℚ) / (β.den : ℚ) := by
    push_cast
    rw [sub_div, div_self hden_ne, ← hβ_eq]
  have hβ_num_nonneg : 0 ≤ β.num := Rat.num_nonneg.mpr hβ0
  have hβ_num_lt_den : β.num < (β.den : ℤ) := by
    have h : ((β.num : ℚ) / (β.den : ℚ)) < 1 := by rwa [← hβ_eq]
    have hpos : (0 : ℚ) < (β.den : ℚ) := by exact_mod_cast β.pos
    have hlt : (β.num : ℚ) < (β.den : ℚ) := by rwa [div_lt_one hpos] at h
    exact_mod_cast hlt
  have hdiff_le : |(β.den : ℤ) - β.num| ≤ (β.den : ℤ) := by
    rw [abs_of_nonneg (by omega)]
    omega
  refine ⟨card_state3SAT k m, Fintype.card_fin 2, ?_, ?_, ?_, ?_⟩
  · intro s a s'
    change 1 / (Fintype.card (State3SAT k m) : ℚ) = 1 / (2 * (numPairs k m : ℚ))
    rw [card_state3SAT]
    push_cast
    rfl
  · intro s
    change 1 / (Fintype.card (State3SAT k m) : ℚ) = 1 / (2 * (numPairs k m : ℚ))
    rw [card_state3SAT]
    push_cast
    rfl
  · intro s a i
    by_cases ha : a = 1
    · refine ⟨((β.den : ℤ) - β.num) * mVecInt Φ s i, ?_, ?_, ?_⟩
      · simp only [Mq, redRationalMDP, rankOneResetRationalMDP, ha, ↓reduceIte, mVecRat]
        rw [h1β_num]
        push_cast
        ring
      · rw [abs_mul]
        have h1 : |mVecInt Φ s i| ≤ 3 := abs_mVecInt_le_three Φ s i
        calc
          |(β.den : ℤ) - β.num| * |mVecInt Φ s i| ≤ (β.den : ℤ) * 3 :=
            mul_le_mul hdiff_le h1 (abs_nonneg _) (by omega)
          _ = 3 * (β.den : ℤ) := by ring
      · intro hdist
        rw [abs_mul]
        have h1 : |mVecInt Φ s i| ≤ 1 := abs_mVecInt_le_one_of_distinct Φ hdist s i
        calc
          |(β.den : ℤ) - β.num| * |mVecInt Φ s i| ≤ (β.den : ℤ) * 1 :=
            mul_le_mul hdiff_le h1 (abs_nonneg _) (by omega)
          _ = (β.den : ℤ) := mul_one _
    · refine ⟨0, ?_, by positivity, fun _ => by positivity⟩
      simp [Mq, redRationalMDP, rankOneResetRationalMDP, ha]
  · intro hβz hdist s a i
    by_cases ha : a = 1
    · have hval : Mq.φ s a i = (mVecInt Φ s i : ℚ) := by
        simp [Mq, redRationalMDP, rankOneResetRationalMDP, ha, hβz, mVecRat]
      rw [hval]
      have h1 : |mVecInt Φ s i| ≤ 1 := abs_mVecInt_le_one_of_distinct Φ hdist s i
      have hbounds := abs_le.mp h1
      have hcases : mVecInt Φ s i = -1 ∨ mVecInt Φ s i = 0 ∨ mVecInt Φ s i = 1 := by omega
      rcases hcases with h | h | h <;> simp [h]
    · right; left
      simp [Mq, redRationalMDP, rankOneResetRationalMDP, ha]

-- Section 12: Completeness (Phi Satisfiable => s_max(pi, c) = 1 >= b)

def satWitness {k m : ℕ} (Φ : Formula3SAT k m) (α : Assignment k) :
    Fin (dim3SAT k m) → ℝ :=
  fun i =>
    if i = idxZ then 1
    else if i = idxU0 then -1
    else if hU : ∃ j : Fin k, i = idxU j then
      litSignReal (α (Classical.choose hU))
    else if hW : ∃ r : Fin m, i = idxW r then
      let r := Classical.choose hW
      let S_r : ℝ := ∑ q : Fin 3, litSignReal (Φ r q).2 * litSignReal (α (Φ r q).1)
      if S_r = 3 then -1 else 1
    else 0

lemma satWitness_idxZ {k m : ℕ} (Φ : Formula3SAT k m) (α : Assignment k) :
    satWitness Φ α idxZ = 1 := by
  simp [satWitness]

lemma satWitness_idxU0 {k m : ℕ} (Φ : Formula3SAT k m) (α : Assignment k) :
    satWitness Φ α idxU0 = -1 := by
  simp [satWitness, idxZ_ne_idxU0.symm]

lemma satWitness_idxU {k m : ℕ} (Φ : Formula3SAT k m) (α : Assignment k) (j : Fin k) :
    satWitness Φ α (idxU j) = litSignReal (α j) := by
  unfold satWitness
  have h1 : (idxU j : Fin (dim3SAT k m)) ≠ idxZ := (idxZ_ne_idxU j).symm
  have h2 : (idxU j : Fin (dim3SAT k m)) ≠ idxU0 := (idxU0_ne_idxU j).symm
  have h3 : ∃ j' : Fin k, (idxU j : Fin (dim3SAT k m)) = idxU j' := ⟨j, rfl⟩
  simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
  have hch : Classical.choose h3 = j := (idxU_injective (Classical.choose_spec h3)).symm
  rw [hch]

lemma satWitness_idxW {k m : ℕ} (Φ : Formula3SAT k m) (α : Assignment k) (r : Fin m) :
    satWitness Φ α (idxW r) =
      if (∑ q : Fin 3, litSignReal (Φ r q).2 * litSignReal (α (Φ r q).1)) = 3 then -1 else 1 := by
  unfold satWitness
  have h1 : (idxW r : Fin (dim3SAT k m)) ≠ idxZ := (idxZ_ne_idxW r).symm
  have h2 : (idxW r : Fin (dim3SAT k m)) ≠ idxU0 := (idxU0_ne_idxW r).symm
  have h3 : ¬ ∃ j : Fin k, (idxW r : Fin (dim3SAT k m)) = idxU j := by
    rintro ⟨j, hj⟩; exact idxU_ne_idxW j r hj.symm
  have h4 : ∃ r' : Fin m, (idxW r : Fin (dim3SAT k m)) = idxW r' := ⟨r, rfl⟩
  simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte]
  have hch : Classical.choose h4 = r := (idxW_injective (Classical.choose_spec h4)).symm
  rw [hch]

lemma lit_prod_eq_one_iff {k : ℕ} (α : Assignment k) (l : Literal k) :
    litSignReal l.2 * litSignReal (α l.1) = if evalLit α l then 1 else -1 := by
  cases h1 : l.2 <;> cases h2 : α l.1 <;> simp [litSignReal, evalLit, h1, h2]

theorem theorem1_completeness {k m : ℕ} (Φ : Formula3SAT k m)
    (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hsat : Satisfiable Φ) :
    let I := redInstance Φ β hβ0 hβ1
    (∃ θ ∈ NormalizedCompatible I.M.toFiniteMDP I.π,
      spanSeminorm I.M.toFiniteMDP (θ - I.cReal) = 1) ∧
    IsGreatest ((fun θ => spanSeminorm I.M.toFiniteMDP (θ - I.cReal)) ''
      NormalizedCompatible I.M.toFiniteMDP I.π) 1 ∧
    I.score = 1 := by
  intro I
  rcases hsat with ⟨α, hα⟩
  let θ := satWitness Φ α
  have hg_abs : ∀ p : PairIdx k m, |gFunc Φ p θ| = 1 := by
    intro p
    rcases p with ⟨⟩ | j | r | r
    · simp [gFunc, θ, satWitness_idxU0]
    · simp [gFunc, θ, satWitness_idxU, abs_litSignReal]
    · simp only [gFunc, θ, satWitness_idxW]
      split_ifs <;> norm_num
    · simp only [gFunc, θ, satWitness_idxU0, satWitness_idxU, satWitness_idxW]
      let t : Fin 3 → ℝ := fun q => litSignReal (Φ r q).2 * litSignReal (α (Φ r q).1)
      have ht_pm : ∀ q : Fin 3, t q = 1 ∨ t q = -1 := by
        intro q
        dsimp only [t]
        rw [lit_prod_eq_one_iff]
        split_ifs <;> simp
      have hsat_r : ∃ q : Fin 3, t q = 1 := by
        rcases hα r with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        dsimp only [t]
        rw [lit_prod_eq_one_iff, hq]
        rfl
      have hsum3 : (∑ q : Fin 3, t q) = t 0 + t 1 + t 2 := by
        rw [Fin.sum_univ_three]
      have hS_cases : (∑ q : Fin 3, t q) = -1 ∨ (∑ q : Fin 3, t q) = 1 ∨
          (∑ q : Fin 3, t q) = 3 := by
        rw [hsum3]
        rcases ht_pm 0 with h0 | h0 <;> rcases ht_pm 1 with h1 | h1 <;>
          rcases ht_pm 2 with h2 | h2
        · right; right; linarith
        · right; left; linarith
        · right; left; linarith
        · left; linarith
        · right; left; linarith
        · left; linarith
        · left; linarith
        · exfalso
          rcases hsat_r with ⟨q, hq⟩
          have hqc : q = 0 ∨ q = 1 ∨ q = 2 := by fin_cases q <;> decide
          rcases hqc with rfl | rfl | rfl <;> linarith
      change |-(-1 + (∑ q : Fin 3, t q) + if (∑ q : Fin 3, t q) = 3 then -1 else 1)| = 1
      rcases hS_cases with hS | hS | hS <;> rw [hS] <;> norm_num
  have hθ_mem : θ ∈ NormalizedCompatible I.M.toFiniteMDP I.π := by
    change θ ∈ NormalizedCompatible (redMDP Φ β hβ0 hβ1) (redExpert k m)
    rw [(claim3_normalization_and_distance Φ β hβ0 hβ1).2.1]
    exact ⟨satWitness_idxZ Φ α, fun p => le_of_eq (hg_abs p)⟩
  have hθ_dist : spanSeminorm I.M.toFiniteMDP (θ - I.cReal) = 1 := by
    have h3 := (claim3_normalization_and_distance Φ β hβ0 hβ1).2.2 θ hθ_mem
    have hsum : ∑ p : PairIdx k m, (1 - |gFunc Φ p θ|) = 0 :=
      Finset.sum_eq_zero fun p _ => by rw [hg_abs p, sub_self]
    change spanSeminorm (redMDP Φ β hβ0 hβ1) (θ - redCenterReal k m) = 1
    rw [h3.2.1, hsum, mul_zero, sub_zero]
  have hgreat : IsGreatest ((fun θ => spanSeminorm I.M.toFiniteMDP (θ - I.cReal)) ''
      NormalizedCompatible I.M.toFiniteMDP I.π) 1 := by
    refine ⟨⟨θ, hθ_mem, hθ_dist⟩, ?_⟩
    rintro _ ⟨θ', hθ', rfl⟩
    exact ((claim3_normalization_and_distance Φ β hβ0 hβ1).2.2 θ' hθ').2.2
  exact ⟨⟨θ, hθ_mem, hθ_dist⟩, hgreat, hgreat.csSup_eq⟩

-- Section 13: Soundness and Exact Sharp Promise Gaps (1 - 2/(3N) and 1 - 2/N)

def signRound (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

lemma abs_signRound (x : ℝ) : |signRound x| = 1 := by
  unfold signRound; split_ifs <;> norm_num

lemma signRound_mul_self (x : ℝ) : signRound x * signRound x = 1 := by
  unfold signRound; split_ifs <;> norm_num

lemma abs_signRound_sub {x : ℝ} (hx : |x| ≤ 1) : |signRound x - x| = 1 - |x| := by
  have hb := abs_le.mp hx
  unfold signRound
  by_cases h : 0 ≤ x
  · simp only [h, ↓reduceIte]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg h]
  · simp only [h, ↓reduceIte]
    have hlt : x < 0 := not_le.mp h
    rw [abs_of_nonpos (by linarith : -1 - x ≤ 0), abs_of_neg hlt]
    ring

def roundedAssignment {k m : ℕ} (θ : Fin (dim3SAT k m) → ℝ) : Assignment k :=
  fun j => decide (-(signRound (θ idxU0) * signRound (θ (idxU j))) = 1)

lemma evalLit_roundedAssignment_false_iff {k m : ℕ} (θ : Fin (dim3SAT k m) → ℝ) (l : Literal k) :
    evalLit (roundedAssignment θ) l = false ↔
      litSignReal l.2 * signRound (θ (idxU l.1)) = signRound (θ idxU0) := by
  unfold evalLit roundedAssignment signRound litSignReal
  rcases l with ⟨j, b⟩
  cases b <;> by_cases h0 : 0 ≤ θ idxU0 <;> by_cases hj : 0 ≤ θ (idxU j) <;>
    simp [h0, hj] <;> norm_num

-- Key Clause-Violation Inequality (Equation 9):
-- For every clause C_r falsified by the sign-rounded assignment alpha,
-- (1 - |u_0|) + sum_{q=1}^3 (1 - |u_{j_{r,q}}|) >= 2.
theorem clause_violation_inequality {k m : ℕ} (Φ : Formula3SAT k m)
    (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (θ : Fin (dim3SAT k m) → ℝ)
    (hθ : θ ∈ NormalizedCompatible (redMDP Φ β hβ0 hβ1) (redExpert k m))
    (r : Fin m) (hfal : ¬ satClause (roundedAssignment θ) (Φ r)) :
    2 ≤ (1 - |θ idxU0|) + ∑ q : Fin 3, (1 - |θ (idxU (Φ r q).1)|) := by
  have hg := ((claim3_normalization_and_distance Φ β hβ0 hβ1).2.1 θ).1 hθ |>.2
  have hu0 : |θ idxU0| ≤ 1 := hg (Sum.inl ())
  have huj : ∀ j : Fin k, |θ (idxU j)| ≤ 1 := fun j => hg (Sum.inr (Sum.inl j))
  have hwr : |θ (idxW r)| ≤ 1 := hg (Sum.inr (Sum.inr (Sum.inl r)))
  have htr : |gFunc Φ (Sum.inr (Sum.inr (Sum.inr r))) θ| ≤ 1 :=
    hg (Sum.inr (Sum.inr (Sum.inr r)))
  have hlit_eq : ∀ q : Fin 3,
      litSignReal (Φ r q).2 * signRound (θ (idxU (Φ r q).1)) = signRound (θ idxU0) := by
    intro q
    rw [← evalLit_roundedAssignment_false_iff]
    cases he : evalLit (roundedAssignment θ) (Φ r q)
    · rfl
    · exact absurd ⟨q, he⟩ hfal
  have hhat_sum : |signRound (θ idxU0) +
      ∑ q : Fin 3, litSignReal (Φ r q).2 * signRound (θ (idxU (Φ r q).1))| = 4 := by
    simp_rw [hlit_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have h4 : signRound (θ idxU0) + (3 : ℕ) • signRound (θ idxU0) = 4 * signRound (θ idxU0) := by
      simp [nsmul_eq_mul]; ring
    rw [h4, abs_mul, abs_signRound]
    norm_num
  have hreal_sum : |θ idxU0 + ∑ q : Fin 3, litSignReal (Φ r q).2 * θ (idxU (Φ r q).1)| ≤ 2 := by
    have hEq : θ idxU0 + ∑ q : Fin 3, litSignReal (Φ r q).2 * θ (idxU (Φ r q).1) =
        -(gFunc Φ (Sum.inr (Sum.inr (Sum.inr r))) θ + θ (idxW r)) := by
      dsimp only [gFunc]; ring
    rw [hEq, abs_neg]
    exact le_trans (abs_add_le _ _) (by linarith)
  have hdecomp : signRound (θ idxU0) +
      ∑ q : Fin 3, litSignReal (Φ r q).2 * signRound (θ (idxU (Φ r q).1)) =
      (θ idxU0 + ∑ q : Fin 3, litSignReal (Φ r q).2 * θ (idxU (Φ r q).1)) +
      ((signRound (θ idxU0) - θ idxU0) +
        ∑ q : Fin 3, litSignReal (Φ r q).2 * (signRound (θ (idxU (Φ r q).1)) -
          θ (idxU (Φ r q).1))) := by
    have hsum_sub : (∑ q : Fin 3, litSignReal (Φ r q).2 *
        (signRound (θ (idxU (Φ r q).1)) - θ (idxU (Φ r q).1))) =
        (∑ q : Fin 3, litSignReal (Φ r q).2 * signRound (θ (idxU (Φ r q).1))) -
        (∑ q : Fin 3, litSignReal (Φ r q).2 * θ (idxU (Φ r q).1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hsum_sub]; ring
  have hsum_diff : |∑ q : Fin 3, litSignReal (Φ r q).2 *
      (signRound (θ (idxU (Φ r q).1)) - θ (idxU (Φ r q).1))| ≤
      ∑ q : Fin 3, (1 - |θ (idxU (Φ r q).1)|) := by
    calc
      |∑ q : Fin 3, litSignReal (Φ r q).2 *
          (signRound (θ (idxU (Φ r q).1)) - θ (idxU (Φ r q).1))|
        ≤ ∑ q : Fin 3, |litSignReal (Φ r q).2 *
            (signRound (θ (idxU (Φ r q).1)) - θ (idxU (Φ r q).1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ q : Fin 3, (1 - |θ (idxU (Φ r q).1)|) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [abs_mul, abs_litSignReal, one_mul, abs_signRound_sub (huj (Φ r q).1)]
  have htri1 := abs_add_le
    (θ idxU0 + ∑ q : Fin 3, litSignReal (Φ r q).2 * θ (idxU (Φ r q).1))
    ((signRound (θ idxU0) - θ idxU0) +
      ∑ q : Fin 3, litSignReal (Φ r q).2 *
        (signRound (θ (idxU (Φ r q).1)) - θ (idxU (Φ r q).1)))
  have htri2 := abs_add_le
    (signRound (θ idxU0) - θ idxU0)
    (∑ q : Fin 3, litSignReal (Φ r q).2 *
      (signRound (θ (idxU (Φ r q).1)) - θ (idxU (Φ r q).1)))
  rw [← hdecomp, hhat_sum] at htri1
  rw [abs_signRound_sub hu0] at htri2
  linarith

lemma sum_one_sub_abs_gFunc_ge_u0_add_u {k m : ℕ} (Φ : Formula3SAT k m)
    (θ : Fin (dim3SAT k m) → ℝ) (hg : ∀ p : PairIdx k m, |gFunc Φ p θ| ≤ 1) :
    (1 - |θ idxU0|) + (∑ j : Fin k, (1 - |θ (idxU j)|)) ≤
      ∑ p : PairIdx k m, (1 - |gFunc Φ p θ|) := by
  have hsplit : ∑ p : PairIdx k m, (1 - |gFunc Φ p θ|) =
      (1 - |θ idxU0|) + (∑ j : Fin k, (1 - |θ (idxU j)|)) +
        ∑ p : Fin m ⊕ Fin m, (1 - |gFunc Φ (Sum.inr (Sum.inr p)) θ|) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hu : (∑ x : Unit, (1 - |gFunc Φ (Sum.inl x) θ|)) = 1 - |θ idxU0| := by
      simp [gFunc]
    rw [hu]
    dsimp only [gFunc]
    ring
  have hrest_nn : 0 ≤ ∑ p : Fin m ⊕ Fin m,
      (1 - |gFunc Φ (Sum.inr (Sum.inr p)) θ|) :=
    Finset.sum_nonneg fun p _ => by linarith [hg (Sum.inr (Sum.inr p))]
  linarith

-- Soundness (General 3-SAT): Unsatisfiable Phi => s_max(pi, c) <= 1 - 2 / (3 N) < 1.
theorem theorem1_soundness_general {k m : ℕ} (Φ : Formula3SAT k m)
    (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hunsat : ¬ Satisfiable Φ) :
    let I := redInstance Φ β hβ0 hβ1
    (∀ θ ∈ NormalizedCompatible I.M.toFiniteMDP I.π,
      spanSeminorm I.M.toFiniteMDP (θ - I.cReal) ≤ 1 - 2 / (3 * (numPairs k m : ℝ))) ∧
    I.score ≤ 1 - 2 / (3 * (numPairs k m : ℝ)) ∧
    I.score < 1 := by
  intro I
  have hNpos : (0 : ℝ) < (numPairs k m : ℝ) := by exact_mod_cast numPairs_pos k m
  have hpoint : ∀ θ ∈ NormalizedCompatible I.M.toFiniteMDP I.π,
      spanSeminorm I.M.toFiniteMDP (θ - I.cReal) ≤ 1 - 2 / (3 * (numPairs k m : ℝ)) := by
    intro θ hθ
    have hg := ((claim3_normalization_and_distance Φ β hβ0 hβ1).2.1 θ).1 hθ |>.2
    have hnot : ¬ satFormula (roundedAssignment θ) Φ := fun hsat => hunsat ⟨roundedAssignment θ, hsat⟩
    unfold satFormula at hnot
    push_neg at hnot
    rcases hnot with ⟨r, hr⟩
    have hviol := clause_violation_inequality Φ β hβ0 hβ1 θ hθ r hr
    have hu0 : |θ idxU0| ≤ 1 := hg (Sum.inl ())
    have huj : ∀ j : Fin k, |θ (idxU j)| ≤ 1 := fun j => hg (Sum.inr (Sum.inl j))
    have hle_three : ∑ q : Fin 3, (1 - |θ (idxU (Φ r q).1)|) ≤
        3 * ∑ j : Fin k, (1 - |θ (idxU j)|) := by
      have hsingle : ∀ q : Fin 3, 1 - |θ (idxU (Φ r q).1)| ≤
          ∑ j : Fin k, (1 - |θ (idxU j)|) := fun q =>
        Finset.single_le_sum (f := fun j => 1 - |θ (idxU j)|)
          (fun j _ => by linarith [huj j]) (Finset.mem_univ (Φ r q).1)
      calc
        ∑ q : Fin 3, (1 - |θ (idxU (Φ r q).1)|)
          ≤ ∑ _q : Fin 3, ∑ j : Fin k, (1 - |θ (idxU j)|) :=
            Finset.sum_le_sum fun q _ => hsingle q
        _ = 3 * ∑ j : Fin k, (1 - |θ (idxU j)|) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            simp [nsmul_eq_mul]
    have hu0_nn : 0 ≤ 1 - |θ idxU0| := by linarith [hu0]
    have hsum_ge : 2 / 3 ≤ ∑ p : PairIdx k m, (1 - |gFunc Φ p θ|) := by
      have hsub := sum_one_sub_abs_gFunc_ge_u0_add_u Φ θ hg
      linarith
    have hdist := ((claim3_normalization_and_distance Φ β hβ0 hβ1).2.2 θ hθ).2.1
    change spanSeminorm (redMDP Φ β hβ0 hβ1) (θ - redCenterReal k m) ≤ _
    rw [hdist]
    have hmul : 2 / (3 * (numPairs k m : ℝ)) ≤
        (1 / (numPairs k m : ℝ)) * ∑ p : PairIdx k m, (1 - |gFunc Φ p θ|) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ 1 / (numPairs k m : ℝ))
      have heq : (1 / (numPairs k m : ℝ)) * (2 / 3) = 2 / (3 * (numPairs k m : ℝ)) := by ring
      linarith
    linarith
  have hscore_le : I.score ≤ 1 - 2 / (3 * (numPairs k m : ℝ)) := by
    refine csSup_le (I.normalizedCompatible_nonempty.image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact hpoint θ hθ
  have hlt : I.score < 1 := by
    have hgap : (0 : ℝ) < 2 / (3 * (numPairs k m : ℝ)) := by positivity
    linarith
  exact ⟨hpoint, hscore_le, hlt⟩

-- Soundness (Distinct-Variable 3-SAT): Sharp bound s_max(pi, c) <= 1 - 2 / N < 1.
theorem theorem1_soundness_distinct {k m : ℕ} (Φ : Formula3SAT k m)
    (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hdist : DistinctVarsFormula Φ) (hunsat : ¬ Satisfiable Φ) :
    let I := redInstance Φ β hβ0 hβ1
    (∀ θ ∈ NormalizedCompatible I.M.toFiniteMDP I.π,
      spanSeminorm I.M.toFiniteMDP (θ - I.cReal) ≤ 1 - 2 / (numPairs k m : ℝ)) ∧
    I.score ≤ 1 - 2 / (numPairs k m : ℝ) ∧
    I.score < 1 := by
  intro I
  have hNpos : (0 : ℝ) < (numPairs k m : ℝ) := by exact_mod_cast numPairs_pos k m
  have hpoint : ∀ θ ∈ NormalizedCompatible I.M.toFiniteMDP I.π,
      spanSeminorm I.M.toFiniteMDP (θ - I.cReal) ≤ 1 - 2 / (numPairs k m : ℝ) := by
    intro θ hθ
    have hg := ((claim3_normalization_and_distance Φ β hβ0 hβ1).2.1 θ).1 hθ |>.2
    have hnot : ¬ satFormula (roundedAssignment θ) Φ := fun hsat => hunsat ⟨roundedAssignment θ, hsat⟩
    unfold satFormula at hnot
    push_neg at hnot
    rcases hnot with ⟨r, hr⟩
    have hviol := clause_violation_inequality Φ β hβ0 hβ1 θ hθ r hr
    have huj : ∀ j : Fin k, |θ (idxU j)| ≤ 1 := fun j => hg (Sum.inr (Sum.inl j))
    have hle_vars : ∑ q : Fin 3, (1 - |θ (idxU (Φ r q).1)|) ≤
        ∑ j : Fin k, (1 - |θ (idxU j)|) := by
      have hinj : Set.InjOn (fun q : Fin 3 => (Φ r q).1) (Finset.univ : Finset (Fin 3)) :=
        fun q₁ _ q₂ _ heq => hdist r heq
      rw [← Finset.sum_image (f := fun j => 1 - |θ (idxU j)|) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => ?_
      linarith [huj j]
    have hsum_ge : 2 ≤ ∑ p : PairIdx k m, (1 - |gFunc Φ p θ|) := by
      have hsub := sum_one_sub_abs_gFunc_ge_u0_add_u Φ θ hg
      linarith
    have hdist_eq := ((claim3_normalization_and_distance Φ β hβ0 hβ1).2.2 θ hθ).2.1
    change spanSeminorm (redMDP Φ β hβ0 hβ1) (θ - redCenterReal k m) ≤ _
    rw [hdist_eq]
    have hmul : 2 / (numPairs k m : ℝ) ≤
        (1 / (numPairs k m : ℝ)) * ∑ p : PairIdx k m, (1 - |gFunc Φ p θ|) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ 1 / (numPairs k m : ℝ))
      have heq : (1 / (numPairs k m : ℝ)) * 2 = 2 / (numPairs k m : ℝ) := by ring
      linarith
    linarith
  have hscore_le : I.score ≤ 1 - 2 / (numPairs k m : ℝ) := by
    refine csSup_le (I.normalizedCompatible_nonempty.image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact hpoint θ hθ
  have hlt : I.score < 1 := by
    have hgap : (0 : ℝ) < 2 / (numPairs k m : ℝ) := by positivity
    linarith
  exact ⟨hpoint, hscore_le, hlt⟩

-- Exact Karp Reduction Equivalence (both at b = 1 and strict interior threshold 1 - 1 / (3 N)).
theorem theorem1_karp_equivalence {k m : ℕ} (Φ : Formula3SAT k m)
    (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let I := redInstance Φ β hβ0 hβ1
    (Satisfiable Φ ↔ I.score ≥ (I.b : ℝ)) ∧
    (Satisfiable Φ ↔ I.score > 1 - 1 / (3 * (numPairs k m : ℝ))) := by
  intro I
  have hNpos : (0 : ℝ) < (numPairs k m : ℝ) := by exact_mod_cast numPairs_pos k m
  have hb : (I.b : ℝ) = 1 := by simp [I, redInstance]
  constructor
  · constructor
    · intro hsat
      rw [hb, (theorem1_completeness Φ β hβ0 hβ1 hsat).2.2]
    · intro hge
      by_contra hunsat
      have hlt := (theorem1_soundness_general Φ β hβ0 hβ1 hunsat).2.2
      rw [hb] at hge
      linarith
  · constructor
    · intro hsat
      rw [(theorem1_completeness Φ β hβ0 hβ1 hsat).2.2]
      have hpos : (0 : ℝ) < 1 / (3 * (numPairs k m : ℝ)) := by positivity
      linarith
    · intro hgt
      by_contra hunsat
      have hle := (theorem1_soundness_general Φ β hβ0 hβ1 hunsat).2.1
      have hgap : 1 / (3 * (numPairs k m : ℝ)) < 2 / (3 * (numPairs k m : ℝ)) := by
        have hpos : (0 : ℝ) < 3 * (numPairs k m : ℝ) := by positivity
        exact div_lt_div_of_pos_right (by norm_num) hpos
      linarith

-- Section 14: Corollary 4 (Strong Inapproximability: No FPTAS and No PTAS via 3SAT(5))

-- Multi-clause violation bound for bounded-occurrence distinct-variable 3-SAT:
-- ||theta - c||_D <= 1 - |V| / (B * N).
theorem boundedOccurrence_violation_bound {k m B : ℕ} (hB : 1 ≤ B)
    (Φ : Formula3SAT k m) (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hdist : DistinctVarsFormula Φ) (hbdd : BoundedOccurrence B Φ)
    (θ : Fin (dim3SAT k m) → ℝ)
    (hθ : θ ∈ NormalizedCompatible (redMDP Φ β hβ0 hβ1) (redExpert k m)) :
    let V := Finset.univ.filter (fun r : Fin m => ¬ satClause (roundedAssignment θ) (Φ r))
    spanSeminorm (redMDP Φ β hβ0 hβ1) (θ - redCenterReal k m) ≤
      1 - (V.card : ℝ) / ((B : ℝ) * (numPairs k m : ℝ)) := by
  intro V
  have hNpos : (0 : ℝ) < (numPairs k m : ℝ) := by exact_mod_cast numPairs_pos k m
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hg := ((claim3_normalization_and_distance Φ β hβ0 hβ1).2.1 θ).1 hθ |>.2
  have hclause_one : ∀ r ∈ V, (1 : ℝ) ≤ ∑ q : Fin 3, (1 - |θ (idxU (Φ r q).1)|) := by
    intro r hr
    have hfal : ¬ satClause (roundedAssignment θ) (Φ r) := (Finset.mem_filter.mp hr).2
    have hviol := clause_violation_inequality Φ β hβ0 hβ1 θ hθ r hfal
    have habs : 0 ≤ |θ idxU0| := abs_nonneg _
    linarith
  have hV_le_double : (V.card : ℝ) ≤ ∑ r ∈ V, ∑ q : Fin 3, (1 - |θ (idxU (Φ r q).1)|) := by
    calc
      (V.card : ℝ) = ∑ _r ∈ V, (1 : ℝ) := by simp
      _ ≤ ∑ r ∈ V, ∑ q : Fin 3, (1 - |θ (idxU (Φ r q).1)|) :=
        Finset.sum_le_sum hclause_one
  have hu0 : |θ idxU0| ≤ 1 := hg (Sum.inl ())
  have huj : ∀ j : Fin k, |θ (idxU j)| ≤ 1 := fun j => hg (Sum.inr (Sum.inl j))
  have hdouble_le : ∑ r ∈ V, ∑ q : Fin 3, (1 - |θ (idxU (Φ r q).1)|) ≤
      (B : ℝ) * ∑ j : Fin k, (1 - |θ (idxU j)|) := by
    have hinner : ∀ r ∈ V, ∑ q : Fin 3, (1 - |θ (idxU (Φ r q).1)|) =
        ∑ j : Fin k, if (∃ q : Fin 3, (Φ r q).1 = j) then (1 - |θ (idxU j)|) else 0 := by
      intro r _
      have hinj : Set.InjOn (fun q : Fin 3 => (Φ r q).1) (Finset.univ : Finset (Fin 3)) :=
        fun q₁ _ q₂ _ heq => hdist r heq
      rw [← Finset.sum_image (f := fun j => 1 - |θ (idxU j)|) hinj, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j
      simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hsub : V.filter (fun r : Fin m => ∃ q : Fin 3, (Φ r q).1 = j) ⊆
        Finset.univ.filter (fun r : Fin m => ∃ q : Fin 3, (Φ r q).1 = j) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact hr.2
    have hcard_le : ((V.filter (fun r : Fin m => ∃ q : Fin 3, (Φ r q).1 = j)).card : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) (hbdd j)
    exact mul_le_mul_of_nonneg_right hcard_le (by linarith [huj j])
  have hvar_le_all : ∑ j : Fin k, (1 - |θ (idxU j)|) ≤
      ∑ p : PairIdx k m, (1 - |gFunc Φ p θ|) := by
    have hsub := sum_one_sub_abs_gFunc_ge_u0_add_u Φ θ hg
    have hu0_nn : 0 ≤ 1 - |θ idxU0| := by linarith [hu0]
    linarith
  have hsum_ge : (V.card : ℝ) / (B : ℝ) ≤ ∑ p : PairIdx k m, (1 - |gFunc Φ p θ|) := by
    rw [div_le_iff₀ hBpos]
    have hcomb : (V.card : ℝ) ≤ (B : ℝ) * ∑ j : Fin k, (1 - |θ (idxU j)|) :=
      le_trans hV_le_double hdouble_le
    have hcomb2 : (B : ℝ) * ∑ j : Fin k, (1 - |θ (idxU j)|) ≤
        (B : ℝ) * ∑ p : PairIdx k m, (1 - |gFunc Φ p θ|) :=
      mul_le_mul_of_nonneg_left hvar_le_all (le_of_lt hBpos)
    linarith
  have hdist_eq := ((claim3_normalization_and_distance Φ β hβ0 hβ1).2.2 θ hθ).2.1
  rw [hdist_eq]
  have hmul : (V.card : ℝ) / ((B : ℝ) * (numPairs k m : ℝ)) ≤
      (1 / (numPairs k m : ℝ)) * ∑ p : PairIdx k m, (1 - |gFunc Φ p θ|) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ 1 / (numPairs k m : ℝ))
    have heq : (1 / (numPairs k m : ℝ)) * ((V.card : ℝ) / (B : ℝ)) =
        (V.card : ℝ) / ((B : ℝ) * (numPairs k m : ℝ)) := by ring
    linarith
  linarith

-- Corollary 4(2) 3SAT(5) Constant-Gap Bound:
-- If every assignment falsifies at least eps_0 * m clauses, then s_max(pi, c) <= 1 - eps_0 / 30.
theorem corollary4_3SAT5_constant_gap {k m : ℕ} (hm : 1 ≤ m)
    (Φ : Formula3SAT k m) (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hocc : EveryVarOccurs Φ) (hdist : DistinctVarsFormula Φ) (hbdd : BoundedOccurrence 5 Φ)
    {ε₀ : ℝ} (hε0 : 0 < ε₀)
    (hgap : ∀ α : Assignment k,
      ε₀ * (m : ℝ) ≤ ((Finset.univ.filter (fun r : Fin m => ¬ satClause α (Φ r))).card : ℝ)) :
    (redInstance Φ β hβ0 hβ1).score ≤ 1 - ε₀ / 30 := by
  let I := redInstance Φ β hβ0 hβ1
  have hk : k ≤ 3 * m := everyVarOccurs_le_three_mul Φ hocc
  have hN_le : (numPairs k m : ℝ) ≤ 6 * (m : ℝ) := by
    exact_mod_cast numPairs_le_six_mul hm hk
  have hNpos : (0 : ℝ) < (numPairs k m : ℝ) := by exact_mod_cast numPairs_pos k m
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  refine csSup_le (I.normalizedCompatible_nonempty.image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  have hbound := boundedOccurrence_violation_bound (B := 5) (by norm_num) Φ β hβ0 hβ1 hdist hbdd θ hθ
  have hV := hgap (roundedAssignment θ)
  have hfrac : ε₀ / 30 ≤
      ((Finset.univ.filter (fun r : Fin m => ¬ satClause (roundedAssignment θ) (Φ r))).card : ℝ) /
        ((5 : ℝ) * (numPairs k m : ℝ)) := by
    have hden_le : (5 : ℝ) * (numPairs k m : ℝ) ≤ 30 * (m : ℝ) := by linarith
    have hden_pos : (0 : ℝ) < (5 : ℝ) * (numPairs k m : ℝ) := by positivity
    calc
      ε₀ / 30 = (ε₀ * (m : ℝ)) / (30 * (m : ℝ)) := by field_simp [ne_of_gt hmpos]
      _ ≤ (ε₀ * (m : ℝ)) / ((5 : ℝ) * (numPairs k m : ℝ)) := by
        exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      _ ≤ ((Finset.univ.filter (fun r : Fin m => ¬ satClause (roundedAssignment θ) (Φ r))).card : ℝ) /
            ((5 : ℝ) * (numPairs k m : ℝ)) := by
        exact div_le_div_of_nonneg_right hV (le_of_lt hden_pos)
  change spanSeminorm (redMDP Φ β hβ0 hβ1) (θ - redCenterReal k m) ≤ 1 - ε₀ / 30
  linarith

-- Strict Additive and Multiplicative Separation for Approximation Algorithms (< delta / 2).
theorem strict_approx_separation {δ s shat : ℝ} (hδ0 : 0 < δ) :
    ((|shat - s| < δ / 2) →
      (s = 1 → 1 - δ / 2 < shat) ∧
      (s ≤ 1 - δ → shat < 1 - δ / 2)) ∧
    ((∃ ε : ℝ, 0 ≤ ε ∧ ε < δ / 2 ∧ (1 - ε) * s ≤ shat ∧ shat ≤ (1 + ε) * s) →
      (s = 1 → 1 - δ / 2 < shat) ∧
      (0 ≤ s → s ≤ 1 - δ → shat < 1 - δ / 2)) := by
  constructor
  · intro hadd
    have habs := abs_lt.mp hadd
    constructor
    · intro hs; subst hs; linarith
    · intro hs; linarith
  · rintro ⟨ε, hε0, hεlt, hlo, hhi⟩
    constructor
    · intro hs; subst hs; linarith
    · intro hs0 hs1
      have h1 : shat ≤ (1 + δ / 2) * (1 - δ) := by
        calc
          shat ≤ (1 + ε) * s := hhi
          _ ≤ (1 + δ / 2) * s := mul_le_mul_of_nonneg_right (by linarith) hs0
          _ ≤ (1 + δ / 2) * (1 - δ) := mul_le_mul_of_nonneg_left hs1 (by linarith)
      have h2 : (1 + δ / 2) * (1 - δ) = 1 - δ / 2 - δ ^ 2 / 2 := by ring
      have h3 : 0 < δ ^ 2 / 2 := by positivity
      linarith

-- Section 15: Self-Contained Rational Fourier-Motzkin Elimination (Over Q and R)

def listMin {α : Type*} [LinearOrder α] : (l : List α) → l ≠ [] → α
  | [a], _ => a
  | a :: b :: t, _ => min a (listMin (b :: t) (List.cons_ne_nil _ _))

lemma listMin_le {α : Type*} [LinearOrder α] :
    ∀ (l : List α) (h : l ≠ []) (x : α), x ∈ l → listMin l h ≤ x
  | [a], _, x, hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      exact le_rfl
  | a :: b :: t, _, x, hx => by
      rw [List.mem_cons] at hx
      unfold listMin
      rcases hx with rfl | hx
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (listMin_le (b :: t) (List.cons_ne_nil _ _) x hx)

lemma listMin_mem {α : Type*} [LinearOrder α] :
    ∀ (l : List α) (h : l ≠ []), listMin l h ∈ l
  | [a], _ => by simp [listMin]
  | a :: b :: t, _ => by
      unfold listMin
      rcases le_total a (listMin (b :: t) (List.cons_ne_nil _ _)) with hle | hle
      · rw [min_eq_left hle]; simp
      · rw [min_eq_right hle]
        exact List.mem_cons_of_mem a (listMin_mem (b :: t) (List.cons_ne_nil _ _))

def listMax {α : Type*} [LinearOrder α] : (l : List α) → l ≠ [] → α
  | [a], _ => a
  | a :: b :: t, _ => max a (listMax (b :: t) (List.cons_ne_nil _ _))

lemma le_listMax {α : Type*} [LinearOrder α] :
    ∀ (l : List α) (h : l ≠ []) (x : α), x ∈ l → x ≤ listMax l h
  | [a], _, x, hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      exact le_rfl
  | a :: b :: t, _, x, hx => by
      rw [List.mem_cons] at hx
      unfold listMax
      rcases hx with rfl | hx
      · exact le_max_left _ _
      · exact le_trans (le_listMax (b :: t) (List.cons_ne_nil _ _) x hx) (le_max_right _ _)

structure RatLinIneq (n : ℕ) where
  coeffs : Fin n → ℚ
  rhs : ℚ

def dotQ {n : ℕ} (a x : Fin n → ℚ) : ℚ :=
  ∑ j : Fin n, a j * x j

def dotR {n : ℕ} (a : Fin n → ℚ) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (a j : ℝ) * x j

def RatLinIneq.satQ {n : ℕ} (c : RatLinIneq n) (x : Fin n → ℚ) : Prop :=
  dotQ c.coeffs x ≤ c.rhs

def RatLinIneq.satR {n : ℕ} (c : RatLinIneq n) (x : Fin n → ℝ) : Prop :=
  dotR c.coeffs x ≤ (c.rhs : ℝ)

lemma dotQ_cast {n : ℕ} (a x : Fin n → ℚ) :
    (dotQ a x : ℝ) = dotR a (fun j => (x j : ℝ)) := by
  unfold dotQ dotR
  push_cast
  rfl

lemma RatLinIneq.satQ_iff_satR_cast {n : ℕ} (c : RatLinIneq n) (x : Fin n → ℚ) :
    c.satQ x ↔ c.satR (fun j => (x j : ℝ)) := by
  unfold RatLinIneq.satQ RatLinIneq.satR
  rw [← dotQ_cast]
  exact_mod_cast Iff.rfl

def SatSysQ {n : ℕ} (cs : List (RatLinIneq n)) (x : Fin n → ℚ) : Prop :=
  ∀ c ∈ cs, c.satQ x

def SatSysR {n : ℕ} (cs : List (RatLinIneq n)) (x : Fin n → ℝ) : Prop :=
  ∀ c ∈ cs, c.satR x

lemma satSysQ_iff_satSysR_cast {n : ℕ} (cs : List (RatLinIneq n)) (x : Fin n → ℚ) :
    SatSysQ cs x ↔ SatSysR cs (fun j => (x j : ℝ)) := by
  unfold SatSysQ SatSysR
  refine forall_congr' fun c => imp_congr_right fun _ => c.satQ_iff_satR_cast x

def fmStep {n : ℕ} (cs : List (RatLinIneq (n + 1))) : List (RatLinIneq n) :=
  let zeroPart := (cs.filter (fun c => decide (c.coeffs 0 = 0))).map
    (fun c => ⟨fun j => c.coeffs j.succ, c.rhs⟩)
  let posPart := cs.filter (fun c => decide (0 < c.coeffs 0))
  let negPart := cs.filter (fun c => decide (c.coeffs 0 < 0))
  let pairPart := negPart.flatMap (fun cNeg =>
    posPart.map (fun cPos =>
      { coeffs := fun j =>
          cPos.coeffs 0 * cNeg.coeffs j.succ + (-cNeg.coeffs 0) * cPos.coeffs j.succ
        rhs := cPos.coeffs 0 * cNeg.rhs + (-cNeg.coeffs 0) * cPos.rhs }))
  zeroPart ++ pairPart

lemma fmStep_iff_Q {n : ℕ} (cs : List (RatLinIneq (n + 1))) (y : Fin n → ℚ) :
    (∃ x₀ : ℚ, SatSysQ cs (Fin.cons x₀ y)) ↔ SatSysQ (fmStep cs) y := by
  constructor
  · rintro ⟨x₀, hx⟩ c hc
    unfold fmStep at hc
    simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
      List.mem_flatMap] at hc
    rcases hc with ⟨c₀, ⟨hc₀, hzero⟩, rfl⟩ | ⟨cNeg, ⟨hcNeg, hneg⟩, cPos, ⟨hcPos, hpos⟩, rfl⟩
    · have h := hx c₀ hc₀
      unfold RatLinIneq.satQ dotQ at h ⊢
      rw [Fin.sum_univ_succ] at h
      simpa [hzero] using h
    · have hN := hx cNeg hcNeg
      have hP := hx cPos hcPos
      unfold RatLinIneq.satQ dotQ at hN hP ⊢
      rw [Fin.sum_univ_succ] at hN hP
      simp only [Fin.cons_zero, Fin.cons_succ] at hN hP
      have h1 := mul_le_mul_of_nonneg_left hN (le_of_lt hpos)
      have h2 := mul_le_mul_of_nonneg_left hP (by linarith : 0 ≤ -cNeg.coeffs 0)
      have hsum : ∑ j : Fin n,
          (cPos.coeffs 0 * cNeg.coeffs j.succ + (-cNeg.coeffs 0) * cPos.coeffs j.succ) * y j =
          cPos.coeffs 0 * (∑ j : Fin n, cNeg.coeffs j.succ * y j) +
          (-cNeg.coeffs 0) * (∑ j : Fin n, cPos.coeffs j.succ * y j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      linarith
  · intro hy
    let posPart := cs.filter (fun c => decide (0 < c.coeffs 0))
    let negPart := cs.filter (fun c => decide (c.coeffs 0 < 0))
    let tail : RatLinIneq (n + 1) → ℚ := fun c => ∑ j : Fin n, c.coeffs j.succ * y j
    let bound : RatLinIneq (n + 1) → ℚ := fun c => (c.rhs - tail c) / c.coeffs 0
    have hpair : ∀ cNeg ∈ negPart, ∀ cPos ∈ posPart, bound cNeg ≤ bound cPos := by
      intro cNeg hcNeg cPos hcPos
      have hneg : cNeg.coeffs 0 < 0 := by
        simp only [negPart, List.mem_filter, decide_eq_true_eq] at hcNeg
        exact hcNeg.2
      have hpos : 0 < cPos.coeffs 0 := by
        simp only [posPart, List.mem_filter, decide_eq_true_eq] at hcPos
        exact hcPos.2
      have hmem : (RatLinIneq.mk
          (fun j => cPos.coeffs 0 * cNeg.coeffs j.succ + (-cNeg.coeffs 0) * cPos.coeffs j.succ)
          (cPos.coeffs 0 * cNeg.rhs + (-cNeg.coeffs 0) * cPos.rhs)) ∈
          fmStep cs := by
        unfold fmStep
        simp only [List.mem_append, List.mem_flatMap, List.mem_map]
        right
        exact ⟨cNeg, hcNeg, cPos, hcPos, rfl⟩
      have hsat := hy _ hmem
      unfold RatLinIneq.satQ dotQ at hsat
      have hsum : ∑ j : Fin n,
          (cPos.coeffs 0 * cNeg.coeffs j.succ + (-cNeg.coeffs 0) * cPos.coeffs j.succ) * y j =
          cPos.coeffs 0 * tail cNeg + (-cNeg.coeffs 0) * tail cPos := by
        dsimp only [tail]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum] at hsat
      have hneg_pos : 0 < -cNeg.coeffs 0 := by linarith
      dsimp only [bound]
      have hrewrite : (cNeg.rhs - tail cNeg) / cNeg.coeffs 0 =
          (tail cNeg - cNeg.rhs) / (-cNeg.coeffs 0) := by
        field_simp [ne_of_lt hneg, ne_of_gt hneg_pos]
        ring
      rw [hrewrite, div_le_div_iff₀ hneg_pos hpos]
      linarith
    have hchoose : ∃ x₀ : ℚ,
        (∀ cPos ∈ posPart, x₀ ≤ bound cPos) ∧ (∀ cNeg ∈ negPart, bound cNeg ≤ x₀) := by
      by_cases hP : posPart = []
      · by_cases hN : negPart = []
        · exact ⟨0, by simp [hP], by simp [hN]⟩
        · have hmap_ne : negPart.map bound ≠ [] := by simp [hN]
          refine ⟨listMax (negPart.map bound) hmap_ne, by simp [hP], ?_⟩
          intro cNeg hcNeg
          exact le_listMax _ hmap_ne (bound cNeg) (List.mem_map.mpr ⟨cNeg, hcNeg, rfl⟩)
      · have hmap_ne : posPart.map bound ≠ [] := by simp [hP]
        let x₀ := listMin (posPart.map bound) hmap_ne
        refine ⟨x₀, ?_, ?_⟩
        · intro cPos hcPos
          exact listMin_le _ hmap_ne (bound cPos) (List.mem_map.mpr ⟨cPos, hcPos, rfl⟩)
        · intro cNeg hcNeg
          have hmem := listMin_mem (posPart.map bound) hmap_ne
          rcases List.mem_map.mp hmem with ⟨cPos, hcPos, hEq⟩
          dsimp only [x₀]
          rw [← hEq]
          exact hpair cNeg hcNeg cPos hcPos
    rcases hchoose with ⟨x₀, hleP, hgeN⟩
    refine ⟨x₀, fun c hc => ?_⟩
    unfold RatLinIneq.satQ dotQ
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rcases lt_trichotomy (c.coeffs 0) 0 with hlt | heq | hgt
    · have hcNeg : c ∈ negPart := by
        simp only [negPart, List.mem_filter, decide_eq_true_eq]
        exact ⟨hc, hlt⟩
      have hge := hgeN c hcNeg
      dsimp only [bound, tail] at hge
      have hneg_pos : 0 < -c.coeffs 0 := by linarith
      have hrew : (c.rhs - ∑ j : Fin n, c.coeffs j.succ * y j) / c.coeffs 0 =
          ((∑ j : Fin n, c.coeffs j.succ * y j) - c.rhs) / (-c.coeffs 0) := by
        field_simp [ne_of_lt hlt, ne_of_gt hneg_pos]
        ring
      rw [hrew, div_le_iff₀ hneg_pos] at hge
      linarith
    · have hmem : (⟨fun j => c.coeffs j.succ, c.rhs⟩ : RatLinIneq n) ∈ fmStep cs := by
        unfold fmStep
        simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
        left
        exact ⟨c, ⟨hc, heq⟩, rfl⟩
      have hsat := hy _ hmem
      unfold RatLinIneq.satQ dotQ at hsat
      rw [heq, zero_mul, zero_add]
      exact hsat
    · have hcPos : c ∈ posPart := by
        simp only [posPart, List.mem_filter, decide_eq_true_eq]
        exact ⟨hc, hgt⟩
      have hle := hleP c hcPos
      dsimp only [bound, tail] at hle
      rw [le_div_iff₀ hgt] at hle
      linarith

lemma fmStep_iff_R {n : ℕ} (cs : List (RatLinIneq (n + 1))) (y : Fin n → ℝ) :
    (∃ x₀ : ℝ, SatSysR cs (Fin.cons x₀ y)) ↔ SatSysR (fmStep cs) y := by
  constructor
  · rintro ⟨x₀, hx⟩ c hc
    unfold fmStep at hc
    simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
      List.mem_flatMap] at hc
    rcases hc with ⟨c₀, ⟨hc₀, hzero⟩, rfl⟩ | ⟨cNeg, ⟨hcNeg, hneg⟩, cPos, ⟨hcPos, hpos⟩, rfl⟩
    · have h := hx c₀ hc₀
      unfold RatLinIneq.satR dotR at h ⊢
      rw [Fin.sum_univ_succ] at h
      simpa [hzero] using h
    · have hN := hx cNeg hcNeg
      have hP := hx cPos hcPos
      unfold RatLinIneq.satR dotR at hN hP ⊢
      rw [Fin.sum_univ_succ] at hN hP
      simp only [Fin.cons_zero, Fin.cons_succ] at hN hP
      have hposR : (0 : ℝ) < (cPos.coeffs 0 : ℝ) := by exact_mod_cast hpos
      have hnegR : (cNeg.coeffs 0 : ℝ) < 0 := by exact_mod_cast hneg
      have h1 := mul_le_mul_of_nonneg_left hN (le_of_lt hposR)
      have h2 := mul_le_mul_of_nonneg_left hP (by linarith : (0 : ℝ) ≤ -(cNeg.coeffs 0 : ℝ))
      have hsum : ∑ j : Fin n,
          ((cPos.coeffs 0 * cNeg.coeffs j.succ + (-cNeg.coeffs 0) * cPos.coeffs j.succ : ℚ) : ℝ) *
            y j =
          (cPos.coeffs 0 : ℝ) * (∑ j : Fin n, (cNeg.coeffs j.succ : ℝ) * y j) +
          (-(cNeg.coeffs 0 : ℝ)) * (∑ j : Fin n, (cPos.coeffs j.succ : ℝ) * y j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [hsum]
      push_cast
      linarith
  · intro hy
    let posPart := cs.filter (fun c => decide (0 < c.coeffs 0))
    let negPart := cs.filter (fun c => decide (c.coeffs 0 < 0))
    let tail : RatLinIneq (n + 1) → ℝ := fun c => ∑ j : Fin n, (c.coeffs j.succ : ℝ) * y j
    let bound : RatLinIneq (n + 1) → ℝ := fun c => ((c.rhs : ℝ) - tail c) / (c.coeffs 0 : ℝ)
    have hpair : ∀ cNeg ∈ negPart, ∀ cPos ∈ posPart, bound cNeg ≤ bound cPos := by
      intro cNeg hcNeg cPos hcPos
      have hneg : cNeg.coeffs 0 < 0 := by
        simp only [negPart, List.mem_filter, decide_eq_true_eq] at hcNeg
        exact hcNeg.2
      have hpos : 0 < cPos.coeffs 0 := by
        simp only [posPart, List.mem_filter, decide_eq_true_eq] at hcPos
        exact hcPos.2
      have hposR : (0 : ℝ) < (cPos.coeffs 0 : ℝ) := by exact_mod_cast hpos
      have hnegR : (cNeg.coeffs 0 : ℝ) < 0 := by exact_mod_cast hneg
      have hmem : (RatLinIneq.mk
          (fun j => cPos.coeffs 0 * cNeg.coeffs j.succ + (-cNeg.coeffs 0) * cPos.coeffs j.succ)
          (cPos.coeffs 0 * cNeg.rhs + (-cNeg.coeffs 0) * cPos.rhs)) ∈
          fmStep cs := by
        unfold fmStep
        simp only [List.mem_append, List.mem_flatMap, List.mem_map]
        right
        exact ⟨cNeg, hcNeg, cPos, hcPos, rfl⟩
      have hsat := hy _ hmem
      unfold RatLinIneq.satR dotR at hsat
      have hsum : ∑ j : Fin n,
          ((cPos.coeffs 0 * cNeg.coeffs j.succ + (-cNeg.coeffs 0) * cPos.coeffs j.succ : ℚ) : ℝ) *
            y j =
          (cPos.coeffs 0 : ℝ) * tail cNeg + (-(cNeg.coeffs 0 : ℝ)) * tail cPos := by
        dsimp only [tail]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [hsum] at hsat
      push_cast at hsat
      have hneg_pos : (0 : ℝ) < -(cNeg.coeffs 0 : ℝ) := by linarith
      dsimp only [bound]
      have hrewrite : ((cNeg.rhs : ℝ) - tail cNeg) / (cNeg.coeffs 0 : ℝ) =
          (tail cNeg - (cNeg.rhs : ℝ)) / (-(cNeg.coeffs 0 : ℝ)) := by
        field_simp [ne_of_lt hnegR, ne_of_gt hneg_pos]
        ring
      rw [hrewrite, div_le_div_iff₀ hneg_pos hposR]
      linarith
    have hchoose : ∃ x₀ : ℝ,
        (∀ cPos ∈ posPart, x₀ ≤ bound cPos) ∧ (∀ cNeg ∈ negPart, bound cNeg ≤ x₀) := by
      by_cases hP : posPart = []
      · by_cases hN : negPart = []
        · exact ⟨0, by simp [hP], by simp [hN]⟩
        · have hmap_ne : negPart.map bound ≠ [] := by simp [hN]
          refine ⟨listMax (negPart.map bound) hmap_ne, by simp [hP], ?_⟩
          intro cNeg hcNeg
          exact le_listMax _ hmap_ne (bound cNeg) (List.mem_map.mpr ⟨cNeg, hcNeg, rfl⟩)
      · have hmap_ne : posPart.map bound ≠ [] := by simp [hP]
        let x₀ := listMin (posPart.map bound) hmap_ne
        refine ⟨x₀, ?_, ?_⟩
        · intro cPos hcPos
          exact listMin_le _ hmap_ne (bound cPos) (List.mem_map.mpr ⟨cPos, hcPos, rfl⟩)
        · intro cNeg hcNeg
          have hmem := listMin_mem (posPart.map bound) hmap_ne
          rcases List.mem_map.mp hmem with ⟨cPos, hcPos, hEq⟩
          dsimp only [x₀]
          rw [← hEq]
          exact hpair cNeg hcNeg cPos hcPos
    rcases hchoose with ⟨x₀, hleP, hgeN⟩
    refine ⟨x₀, fun c hc => ?_⟩
    unfold RatLinIneq.satR dotR
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rcases lt_trichotomy (c.coeffs 0) 0 with hlt | heq | hgt
    · have hcNeg : c ∈ negPart := by
        simp only [negPart, List.mem_filter, decide_eq_true_eq]
        exact ⟨hc, hlt⟩
      have hge := hgeN c hcNeg
      dsimp only [bound, tail] at hge
      have hltR : (c.coeffs 0 : ℝ) < 0 := by exact_mod_cast hlt
      have hneg_pos : (0 : ℝ) < -(c.coeffs 0 : ℝ) := by linarith
      have hrew : ((c.rhs : ℝ) - ∑ j : Fin n, (c.coeffs j.succ : ℝ) * y j) / (c.coeffs 0 : ℝ) =
          ((∑ j : Fin n, (c.coeffs j.succ : ℝ) * y j) - (c.rhs : ℝ)) / (-(c.coeffs 0 : ℝ)) := by
        field_simp [ne_of_lt hltR, ne_of_gt hneg_pos]
        ring
      rw [hrew, div_le_iff₀ hneg_pos] at hge
      linarith
    · have hmem : (⟨fun j => c.coeffs j.succ, c.rhs⟩ : RatLinIneq n) ∈ fmStep cs := by
        unfold fmStep
        simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
        left
        exact ⟨c, ⟨hc, heq⟩, rfl⟩
      have hsat := hy _ hmem
      unfold RatLinIneq.satR dotR at hsat
      rw [heq]
      simp only [Rat.cast_zero, zero_mul, zero_add]
      exact hsat
    · have hcPos : c ∈ posPart := by
        simp only [posPart, List.mem_filter, decide_eq_true_eq]
        exact ⟨hc, hgt⟩
      have hle := hleP c hcPos
      dsimp only [bound, tail] at hle
      have hgtR : (0 : ℝ) < (c.coeffs 0 : ℝ) := by exact_mod_cast hgt
      rw [le_div_iff₀ hgtR] at hle
      linarith

def appendLast {n : ℕ} {α : Type*} (x : Fin n → α) (t : α) : Fin (n + 1) → α :=
  fun i => if h : i.1 < n then x ⟨i.1, h⟩ else t

lemma appendLast_zero {α : Type*} (x : Fin 0 → α) (t : α) :
    appendLast x t = fun _ => t := by
  ext i
  simp [appendLast]

lemma appendLast_cons {n : ℕ} {α : Type*} (x₀ : α) (y : Fin n → α) (t : α) :
    appendLast (Fin.cons x₀ y) t = Fin.cons x₀ (appendLast y t) := by
  ext i
  rcases i with ⟨v, hv⟩
  cases v with
  | zero =>
      simp [appendLast, Fin.cons]
  | succ v =>
      by_cases h : v < n
      · have h' : v + 1 < n + 1 := Nat.succ_lt_succ h
        simp [appendLast, h, h', Fin.cons]
      · have h' : ¬ v + 1 < n + 1 := fun hlt => h (Nat.lt_of_succ_lt_succ hlt)
        simp [appendLast, h, h', Fin.cons]

def fmElim : ∀ (n : ℕ), List (RatLinIneq (n + 1)) → List (RatLinIneq 1)
  | 0, cs => cs
  | n + 1, cs => fmElim n (fmStep cs)

lemma fmElim_iff_Q : ∀ (n : ℕ) (cs : List (RatLinIneq (n + 1))) (t : ℚ),
    (∃ x : Fin n → ℚ, SatSysQ cs (appendLast x t)) ↔ SatSysQ (fmElim n cs) (fun _ => t)
  | 0, cs, t => by
      constructor
      · rintro ⟨x, hx⟩; rwa [appendLast_zero] at hx
      · intro ht; exact ⟨Fin.elim0, by rw [appendLast_zero]; exact ht⟩
  | n + 1, cs, t => by
      unfold fmElim
      rw [← fmElim_iff_Q n (fmStep cs) t]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨fun j => x j.succ, (fmStep_iff_Q cs _).1 ⟨x 0, ?_⟩⟩
        have heq : Fin.cons (x 0) (appendLast (fun j : Fin n => x j.succ) t) =
            appendLast x t := by
          rw [← appendLast_cons]
          congr 1
          ext i
          refine Fin.cases ?_ ?_ i <;> simp
        rwa [heq]
      · rintro ⟨y, hy⟩
        rcases (fmStep_iff_Q cs (appendLast y t)).2 hy with ⟨x₀, hx₀⟩
        refine ⟨Fin.cons x₀ y, ?_⟩
        rwa [appendLast_cons]

lemma fmElim_iff_R : ∀ (n : ℕ) (cs : List (RatLinIneq (n + 1))) (t : ℝ),
    (∃ x : Fin n → ℝ, SatSysR cs (appendLast x t)) ↔ SatSysR (fmElim n cs) (fun _ => t)
  | 0, cs, t => by
      constructor
      · rintro ⟨x, hx⟩; rwa [appendLast_zero] at hx
      · intro ht; exact ⟨Fin.elim0, by rw [appendLast_zero]; exact ht⟩
  | n + 1, cs, t => by
      unfold fmElim
      rw [← fmElim_iff_R n (fmStep cs) t]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨fun j => x j.succ, (fmStep_iff_R cs _).1 ⟨x 0, ?_⟩⟩
        have heq : Fin.cons (x 0) (appendLast (fun j : Fin n => x j.succ) t) =
            appendLast x t := by
          rw [← appendLast_cons]
          congr 1
          ext i
          refine Fin.cases ?_ ?_ i <;> simp
        rwa [heq]
      · rintro ⟨y, hy⟩
        rcases (fmStep_iff_R cs (appendLast y t)).2 hy with ⟨x₀, hx₀⟩
        refine ⟨Fin.cons x₀ y, ?_⟩
        rwa [appendLast_cons]

lemma appendLast_castSucc {n : ℕ} {α : Type*} (x : Fin n → α) (t : α) (j : Fin n) :
    appendLast x t j.castSucc = x j := by
  simp [appendLast, j.2]

lemma appendLast_last {n : ℕ} {α : Type*} (x : Fin n → α) (t : α) :
    appendLast x t (Fin.last n) = t := by
  simp [appendLast]

def padLastZero {n : ℕ} (c : RatLinIneq n) : RatLinIneq (n + 1) where
  coeffs := appendLast c.coeffs 0
  rhs := c.rhs

lemma padLastZero_satQ {n : ℕ} (c : RatLinIneq n) (x : Fin n → ℚ) (t : ℚ) :
    (padLastZero c).satQ (appendLast x t) ↔ c.satQ x := by
  unfold RatLinIneq.satQ dotQ padLastZero
  rw [Fin.sum_univ_castSucc]
  simp only [appendLast_castSucc, appendLast_last, zero_mul, add_zero]

lemma padLastZero_satR {n : ℕ} (c : RatLinIneq n) (x : Fin n → ℝ) (t : ℝ) :
    (padLastZero c).satR (appendLast x t) ↔ c.satR x := by
  unfold RatLinIneq.satR dotR padLastZero
  rw [Fin.sum_univ_castSucc]
  simp only [appendLast_castSucc, appendLast_last, Rat.cast_zero, zero_mul, add_zero]

-- Theorem (Rational LP Feasibility Transfer): Feasible over R <=> Feasible over Q.
theorem ratLP_feasibility_transfer {n : ℕ} (cs : List (RatLinIneq n)) :
    (∃ x : Fin n → ℝ, SatSysR cs x) ↔ (∃ x : Fin n → ℚ, SatSysQ cs x) := by
  let csPad := cs.map padLastZero
  constructor
  · rintro ⟨x, hx⟩
    have hR : SatSysR (fmElim n csPad) (fun _ => (0 : ℝ)) := by
      rw [← fmElim_iff_R]
      refine ⟨x, fun c hc => ?_⟩
      rcases List.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
      exact (padLastZero_satR c₀ x 0).2 (hx c₀ hc₀)
    have hQ : SatSysQ (fmElim n csPad) (fun _ => (0 : ℚ)) := by
      rw [satSysQ_iff_satSysR_cast]
      simpa using hR
    rcases (fmElim_iff_Q n csPad 0).2 hQ with ⟨xQ, hxQ⟩
    refine ⟨xQ, fun c₀ hc₀ => ?_⟩
    exact (padLastZero_satQ c₀ xQ 0).1 (hxQ _ (List.mem_map.mpr ⟨c₀, hc₀, rfl⟩))
  · rintro ⟨xQ, hxQ⟩
    exact ⟨fun j => (xQ j : ℝ), (satSysQ_iff_satSysR_cast cs xQ).1 hxQ⟩

-- Theorem (Bounded Rational LP Attainment & Rationality, including Unbounded Polyhedra):
-- Every feasible rational linear program whose rational linear objective is bounded above
-- attains its exact maximum at a rational point x* with rational optimal value t*.
theorem ratLP_bounded_rational_attainment {n : ℕ}
    (cs : List (RatLinIneq n)) (obj : Fin n → ℚ)
    (hfeas : ∃ x₀ : Fin n → ℝ, SatSysR cs x₀)
    (hbdd : ∃ M : ℝ, ∀ x : Fin n → ℝ, SatSysR cs x → dotR obj x ≤ M) :
    ∃ (xStar : Fin n → ℚ) (tStar : ℚ),
      SatSysQ cs xStar ∧
      dotQ obj xStar = tStar ∧
      ∀ x : Fin n → ℝ, SatSysR cs x → dotR obj x ≤ (tStar : ℝ) := by
  let ineqLo : RatLinIneq (n + 1) := ⟨appendLast obj (-1), 0⟩
  let ineqHi : RatLinIneq (n + 1) := ⟨appendLast (fun j => -obj j) 1, 0⟩
  let csAug : List (RatLinIneq (n + 1)) := ineqLo :: ineqHi :: cs.map padLastZero
  have hAugR : ∀ (x : Fin n → ℝ) (t : ℝ),
      SatSysR csAug (appendLast x t) ↔ SatSysR cs x ∧ dotR obj x = t := by
    intro x t
    have hLo : ineqLo.satR (appendLast x t) ↔ dotR obj x ≤ t := by
      unfold RatLinIneq.satR dotR ineqLo
      rw [Fin.sum_univ_castSucc]
      simp only [appendLast_castSucc, appendLast_last, Rat.cast_neg, Rat.cast_one, neg_mul,
        one_mul, Rat.cast_zero]
      constructor <;> intro h <;> linarith
    have hHi : ineqHi.satR (appendLast x t) ↔ t ≤ dotR obj x := by
      unfold RatLinIneq.satR dotR ineqHi
      rw [Fin.sum_univ_castSucc]
      simp only [appendLast_castSucc, appendLast_last, Rat.cast_neg, Rat.cast_one, one_mul,
        Rat.cast_zero, neg_mul, Finset.sum_neg_distrib]
      constructor <;> intro h <;> linarith
    constructor
    · intro h
      have h1 := hLo.1 (h ineqLo (by simp [csAug]))
      have h2 := hHi.1 (h ineqHi (by simp [csAug]))
      refine ⟨fun c hc => ?_, le_antisymm h1 h2⟩
      exact (padLastZero_satR c x t).1 (h (padLastZero c)
        (by simp [csAug, List.mem_map.mpr ⟨c, hc, rfl⟩]))
    · rintro ⟨hx, heq⟩ c hc
      simp only [csAug, List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | rfl | ⟨c₀, hc₀, rfl⟩
      · exact hLo.2 (le_of_eq heq)
      · exact hHi.2 (le_of_eq heq.symm)
      · exact (padLastZero_satR c₀ x t).2 (hx c₀ hc₀)
  have hAugQ : ∀ (x : Fin n → ℚ) (t : ℚ),
      SatSysQ csAug (appendLast x t) ↔ SatSysQ cs x ∧ dotQ obj x = t := by
    intro x t
    have hLo : ineqLo.satQ (appendLast x t) ↔ dotQ obj x ≤ t := by
      unfold RatLinIneq.satQ dotQ ineqLo
      rw [Fin.sum_univ_castSucc]
      simp only [appendLast_castSucc, appendLast_last, neg_mul, one_mul]
      constructor <;> intro h <;> linarith
    have hHi : ineqHi.satQ (appendLast x t) ↔ t ≤ dotQ obj x := by
      unfold RatLinIneq.satQ dotQ ineqHi
      rw [Fin.sum_univ_castSucc]
      simp only [appendLast_castSucc, appendLast_last, one_mul, neg_mul, Finset.sum_neg_distrib]
      constructor <;> intro h <;> linarith
    constructor
    · intro h
      have h1 := hLo.1 (h ineqLo (by simp [csAug]))
      have h2 := hHi.1 (h ineqHi (by simp [csAug]))
      refine ⟨fun c hc => ?_, le_antisymm h1 h2⟩
      exact (padLastZero_satQ c x t).1 (h (padLastZero c)
        (by simp [csAug, List.mem_map.mpr ⟨c, hc, rfl⟩]))
    · rintro ⟨hx, heq⟩ c hc
      simp only [csAug, List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | rfl | ⟨c₀, hc₀, rfl⟩
      · exact hLo.2 (le_of_eq heq)
      · exact hHi.2 (le_of_eq heq.symm)
      · exact (padLastZero_satQ c₀ x t).2 (hx c₀ hc₀)
  let cs1 := fmElim n csAug
  rcases hfeas with ⟨x₀, hx₀⟩
  rcases hbdd with ⟨M, hM⟩
  let t₀ : ℝ := dotR obj x₀
  have ht₀ : SatSysR cs1 (fun _ => t₀) :=
    (fmElim_iff_R n csAug t₀).1 ⟨x₀, (hAugR x₀ t₀).2 ⟨hx₀, rfl⟩⟩
  let pos1 := cs1.filter (fun c => decide (0 < c.coeffs 0))
  have hpos1_ne : pos1 ≠ [] := by
    intro hemp
    let tBig : ℝ := max t₀ (M + 1)
    have htBig : SatSysR cs1 (fun _ => tBig) := by
      intro c hc
      have h0 := ht₀ c hc
      unfold RatLinIneq.satR dotR at h0 ⊢
      simp only [Fin.sum_univ_one] at h0 ⊢
      have hnotpos : ¬ 0 < c.coeffs 0 := by
        intro hgt
        have hmem : c ∈ pos1 := by
          simp only [pos1, List.mem_filter, decide_eq_true_eq]
          exact ⟨hc, hgt⟩
        rw [hemp] at hmem
        exact List.not_mem_nil hmem
      have hle0 : (c.coeffs 0 : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hnotpos
      have hge : t₀ ≤ tBig := le_max_left _ _
      have hmul : (c.coeffs 0 : ℝ) * tBig ≤ (c.coeffs 0 : ℝ) * t₀ :=
        mul_le_mul_of_nonpos_left hge hle0
      linarith
    rcases (fmElim_iff_R n csAug tBig).2 htBig with ⟨xBig, hxBig⟩
    rcases (hAugR xBig tBig).1 hxBig with ⟨hxBig_sat, hobjBig⟩
    have hleM := hM xBig hxBig_sat
    have hgtM : M < tBig := lt_of_lt_of_le (by linarith) (le_max_right t₀ (M + 1))
    linarith
  let ub : RatLinIneq 1 → ℚ := fun c => c.rhs / c.coeffs 0
  have hmap_ne : pos1.map ub ≠ [] := by simp [hpos1_ne]
  let tStar : ℚ := listMin (pos1.map ub) hmap_ne
  have htStar_mem : tStar ∈ pos1.map ub := listMin_mem (pos1.map ub) hmap_ne
  rcases List.mem_map.mp htStar_mem with ⟨cBest, hcBest, hcBest_eq⟩
  have hcBest_in : cBest ∈ cs1 ∧ 0 < cBest.coeffs 0 := by
    simp only [pos1, List.mem_filter, decide_eq_true_eq] at hcBest
    exact hcBest
  have ht₀_le_tStar : t₀ ≤ (tStar : ℝ) := by
    have hsat := ht₀ cBest hcBest_in.1
    unfold RatLinIneq.satR dotR at hsat
    simp only [Fin.sum_univ_one] at hsat
    have hposR : (0 : ℝ) < (cBest.coeffs 0 : ℝ) := by exact_mod_cast hcBest_in.2
    have hdiv : t₀ ≤ (cBest.rhs : ℝ) / (cBest.coeffs 0 : ℝ) := by
      rw [le_div_iff₀ hposR]; linarith
    have heqR : (cBest.rhs : ℝ) / (cBest.coeffs 0 : ℝ) = (tStar : ℝ) := by
      rw [← hcBest_eq]; dsimp only [ub]; push_cast; rfl
    linarith
  have htStar_satQ : SatSysQ cs1 (fun _ => tStar) := by
    intro c hc
    unfold RatLinIneq.satQ dotQ
    simp only [Fin.sum_univ_one]
    rcases lt_trichotomy (c.coeffs 0) 0 with hlt | heq | hgt
    · have h0 := ht₀ c hc
      unfold RatLinIneq.satR dotR at h0
      simp only [Fin.sum_univ_one] at h0
      have hltR : (c.coeffs 0 : ℝ) < 0 := by exact_mod_cast hlt
      have hmul : (c.coeffs 0 : ℝ) * (tStar : ℝ) ≤ (c.coeffs 0 : ℝ) * t₀ :=
        mul_le_mul_of_nonpos_left ht₀_le_tStar (le_of_lt hltR)
      have hR : (c.coeffs 0 : ℝ) * (tStar : ℝ) ≤ (c.rhs : ℝ) := le_trans hmul h0
      exact_mod_cast hR
    · have h0 := ht₀ c hc
      unfold RatLinIneq.satR dotR at h0
      simp only [Fin.sum_univ_one, heq, Rat.cast_zero, zero_mul] at h0
      rw [heq, zero_mul]
      exact_mod_cast h0
    · have hcPos : c ∈ pos1 := by
        simp only [pos1, List.mem_filter, decide_eq_true_eq]
        exact ⟨hc, hgt⟩
      have hle : tStar ≤ c.rhs / c.coeffs 0 :=
        listMin_le (pos1.map ub) hmap_ne (ub c) (List.mem_map.mpr ⟨c, hcPos, rfl⟩)
      rw [le_div_iff₀ hgt] at hle
      linarith
  rcases (fmElim_iff_Q n csAug tStar).2 htStar_satQ with ⟨xStar, hxStar⟩
  rcases (hAugQ xStar tStar).1 hxStar with ⟨hxStar_sat, hxStar_obj⟩
  refine ⟨xStar, tStar, hxStar_sat, hxStar_obj, ?_⟩
  intro x hx
  have h1 : SatSysR cs1 (fun _ => dotR obj x) :=
    (fmElim_iff_R n csAug (dotR obj x)).1 ⟨x, (hAugR x (dotR obj x)).2 ⟨hx, rfl⟩⟩
  have hsat := h1 cBest hcBest_in.1
  unfold RatLinIneq.satR dotR at hsat
  rw [Fin.sum_univ_one] at hsat
  change (cBest.coeffs 0 : ℝ) * dotR obj x ≤ (cBest.rhs : ℝ) at hsat
  have hposR : (0 : ℝ) < (cBest.coeffs 0 : ℝ) := by exact_mod_cast hcBest_in.2
  have hdiv : dotR obj x ≤ (cBest.rhs : ℝ) / (cBest.coeffs 0 : ℝ) := by
    rw [le_div_iff₀ hposR]; linarith
  have heqR : (cBest.rhs : ℝ) / (cBest.coeffs 0 : ℝ) = (tStar : ℝ) := by
    rw [← hcBest_eq]; dsimp only [ub]; push_cast; rfl
  linarith

-- Section 16: Policy-Triple LP System L(sigma_0, sigma_+, sigma_-) and Claim 4

structure LPPointR (S : Type u) (d : ℕ) where
  θ : Fin d → ℝ
  η : Fin d → ℝ
  vPi : S → ℝ
  v0 : S → ℝ
  vPlus : S → ℝ
  vMinus : S → ℝ

structure LPPointQ (S : Type u) (d : ℕ) where
  θ : Fin d → ℚ
  η : Fin d → ℚ
  vPi : S → ℚ
  v0 : S → ℚ
  vPlus : S → ℚ
  vMinus : S → ℚ

def LPPointQ.toReal {S : Type u} {d : ℕ} (x : LPPointQ S d) : LPPointR S d where
  θ j := (x.θ j : ℝ)
  η j := (x.η j : ℝ)
  vPi s := (x.vPi s : ℝ)
  v0 s := (x.v0 s : ℝ)
  vPlus s := (x.vPlus s : ℝ)
  vMinus s := (x.vMinus s : ℝ)

def SatisfiesLP {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : FiniteMDP S A d) (π : S → A) (c : Fin d → ℝ)
    (σ₀ σP σM : S → A) (x : LPPointR S d) : Prop :=
  (∀ j : Fin d, x.η j - x.θ j = -c j) ∧
  BellmanEval M x.θ π x.vPi ∧
  BellmanOpt M x.θ x.vPi ∧
  BellmanEval M (-x.θ) σ₀ x.v0 ∧
  BellmanOpt M (-x.θ) x.v0 ∧
  (∑ s : S, M.μ s * (x.vPi s + x.v0 s) = 1) ∧
  BellmanEval M x.η σP x.vPlus ∧
  BellmanEval M x.η σM x.vMinus

def lpObj {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : FiniteMDP S A d) (x : LPPointR S d) : ℝ :=
  ∑ s : S, M.μ s * (x.vPlus s - x.vMinus s)

def SatisfiesLPb {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : FiniteMDP S A d) (π : S → A) (c : Fin d → ℝ) (b : ℝ)
    (σ₀ σP σM : S → A) (x : LPPointR S d) : Prop :=
  SatisfiesLP M π c σ₀ σP σM x ∧ b ≤ lpObj M x

def RationalMDP.rewardQ {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : RationalMDP S A d) (θ : Fin d → ℚ) (s : S) (a : A) : ℚ :=
  ∑ j : Fin d, M.φ s a j * θ j

def SatisfiesLPRat {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : RationalMDP S A d) (π : S → A) (c : Fin d → ℚ)
    (σ₀ σP σM : S → A) (x : LPPointQ S d) : Prop :=
  (∀ j : Fin d, x.η j - x.θ j = -c j) ∧
  (∀ s : S, x.vPi s = M.rewardQ x.θ s (π s) + M.β * ∑ s' : S, M.P s (π s) s' * x.vPi s') ∧
  (∀ s a, M.rewardQ x.θ s a + M.β * ∑ s' : S, M.P s a s' * x.vPi s' ≤ x.vPi s) ∧
  (∀ s : S, x.v0 s = -M.rewardQ x.θ s (σ₀ s) + M.β * ∑ s' : S, M.P s (σ₀ s) s' * x.v0 s') ∧
  (∀ s a, -M.rewardQ x.θ s a + M.β * ∑ s' : S, M.P s a s' * x.v0 s' ≤ x.v0 s) ∧
  (∑ s : S, M.μ s * (x.vPi s + x.v0 s) = 1) ∧
  (∀ s : S, x.vPlus s = M.rewardQ x.η s (σP s) + M.β * ∑ s' : S, M.P s (σP s) s' * x.vPlus s') ∧
  (∀ s : S, x.vMinus s = M.rewardQ x.η s (σM s) + M.β * ∑ s' : S, M.P s (σM s) s' * x.vMinus s')

def lpObjRat {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : RationalMDP S A d) (x : LPPointQ S d) : ℚ :=
  ∑ s : S, M.μ s * (x.vPlus s - x.vMinus s)

def SatisfiesLPbRat {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : RationalMDP S A d) (π : S → A) (c : Fin d → ℚ) (b : ℚ)
    (σ₀ σP σM : S → A) (x : LPPointQ S d) : Prop :=
  SatisfiesLPRat M π c σ₀ σP σM x ∧ b ≤ lpObjRat M x

lemma rewardQ_cast {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : RationalMDP S A d) (θ : Fin d → ℚ) (s : S) (a : A) :
    (M.rewardQ θ s a : ℝ) = M.toFiniteMDP.reward (fun j => (θ j : ℝ)) s a := by
  unfold RationalMDP.rewardQ FiniteMDP.reward RationalMDP.toFiniteMDP
  push_cast
  rfl

lemma lpObjRat_cast {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : RationalMDP S A d) (x : LPPointQ S d) :
    (lpObjRat M x : ℝ) = lpObj M.toFiniteMDP x.toReal := by
  unfold lpObjRat lpObj LPPointQ.toReal RationalMDP.toFiniteMDP
  push_cast
  rfl

lemma satisfiesLPRat_iff_real {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : RationalMDP S A d) (π : S → A) (c : Fin d → ℚ)
    (σ₀ σP σM : S → A) (x : LPPointQ S d) :
    SatisfiesLPRat M π c σ₀ σP σM x ↔
      SatisfiesLP M.toFiniteMDP π (fun j => (c j : ℝ)) σ₀ σP σM x.toReal := by
  unfold SatisfiesLPRat SatisfiesLP BellmanEval BellmanOpt LPPointQ.toReal
  have hneg : ∀ s a, M.toFiniteMDP.reward (-(fun j => (x.θ j : ℝ))) s a =
      -(M.rewardQ x.θ s a : ℝ) := fun s a => by
    rw [FiniteMDP.reward_neg, rewardQ_cast]
  simp_rw [hneg, ← rewardQ_cast]
  change _ ↔
    (∀ j : Fin d, (x.η j : ℝ) - (x.θ j : ℝ) = -(c j : ℝ)) ∧
    (∀ s : S, (x.vPi s : ℝ) = (M.rewardQ x.θ s (π s) : ℝ) +
      (M.β : ℝ) * ∑ s' : S, (M.P s (π s) s' : ℝ) * (x.vPi s' : ℝ)) ∧
    (∀ s a, (M.rewardQ x.θ s a : ℝ) +
      (M.β : ℝ) * ∑ s' : S, (M.P s a s' : ℝ) * (x.vPi s' : ℝ) ≤ (x.vPi s : ℝ)) ∧
    (∀ s : S, (x.v0 s : ℝ) = -(M.rewardQ x.θ s (σ₀ s) : ℝ) +
      (M.β : ℝ) * ∑ s' : S, (M.P s (σ₀ s) s' : ℝ) * (x.v0 s' : ℝ)) ∧
    (∀ s a, -(M.rewardQ x.θ s a : ℝ) +
      (M.β : ℝ) * ∑ s' : S, (M.P s a s' : ℝ) * (x.v0 s' : ℝ) ≤ (x.v0 s : ℝ)) ∧
    (∑ s : S, (M.μ s : ℝ) * ((x.vPi s : ℝ) + (x.v0 s : ℝ)) = 1) ∧
    (∀ s : S, (x.vPlus s : ℝ) = (M.rewardQ x.η s (σP s) : ℝ) +
      (M.β : ℝ) * ∑ s' : S, (M.P s (σP s) s' : ℝ) * (x.vPlus s' : ℝ)) ∧
    (∀ s : S, (x.vMinus s : ℝ) = (M.rewardQ x.η s (σM s) : ℝ) +
      (M.β : ℝ) * ∑ s' : S, (M.P s (σM s) s' : ℝ) * (x.vMinus s' : ℝ))
  exact_mod_cast Iff.rfl

lemma satisfiesLPbRat_iff_real {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (M : RationalMDP S A d) (π : S → A) (c : Fin d → ℚ) (b : ℚ)
    (σ₀ σP σM : S → A) (x : LPPointQ S d) :
    SatisfiesLPbRat M π c b σ₀ σP σM x ↔
      SatisfiesLPb M.toFiniteMDP π (fun j => (c j : ℝ)) (b : ℝ) σ₀ σP σM x.toReal := by
  unfold SatisfiesLPbRat SatisfiesLPb
  rw [satisfiesLPRat_iff_real, ← lpObjRat_cast]
  exact_mod_cast Iff.rfl

-- Claim 4: Exact equivalence between Q(sigma_0, sigma_+, sigma_-) and the normalized compatible set.
theorem claim4_lp_equivalence
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] [Nonempty A] {d : ℕ}
    (M : FiniteMDP S A d) (π : S → A) (c : Fin d → ℝ) :
    (∀ (σ₀ σP σM : S → A) (x : LPPointR S d),
      SatisfiesLP M π c σ₀ σP σM x →
        x.θ ∈ NormalizedCompatible M π ∧
        lpObj M x = J_det M (x.θ - c) σP - J_det M (x.θ - c) σM ∧
        lpObj M x ≤ spanSeminorm M (x.θ - c) ∧
        (spanSeminorm M c = 1 → spanSeminorm M (x.θ - c) ≤ 2)) ∧
    (∀ θ ∈ NormalizedCompatible M π,
      ∃ (σ₀ σP σM : S → A) (x : LPPointR S d),
        SatisfiesLP M π c σ₀ σP σM x ∧
        x.θ = θ ∧
        lpObj M x = spanSeminorm M (θ - c)) := by
  constructor
  · intro σ₀ σP σM x hsat
    rcases hsat with ⟨hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7⟩
    have hη : x.η = x.θ - c := by
      ext j
      have hj := hL0 j
      simp only [Pi.sub_apply]
      linarith
    have hvPi : x.vPi = V_det M x.θ π :=
      (lemma1_part1_bellmanEval_iff_eq_V_det M x.θ π x.vPi).1 hL1
    have hKpi : x.θ ∈ CompatibleCone M π :=
      (mem_compatibleCone_iff_bellman M x.θ π).2 ⟨x.vPi, hL1, hL2⟩
    have hv0 : x.v0 = V_det M (-x.θ) σ₀ :=
      (lemma1_part1_bellmanEval_iff_eq_V_det M (-x.θ) σ₀ x.v0).1 hL3
    have hK0 : -x.θ ∈ CompatibleCone M σ₀ :=
      (mem_compatibleCone_iff_bellman M (-x.θ) σ₀).2 ⟨x.v0, hL3, hL4⟩
    have hvPlus : x.vPlus = V_det M (x.θ - c) σP := by
      rw [← hη]
      exact (lemma1_part1_bellmanEval_iff_eq_V_det M x.η σP x.vPlus).1 hL6
    have hvMinus : x.vMinus = V_det M (x.θ - c) σM := by
      rw [← hη]
      exact (lemma1_part1_bellmanEval_iff_eq_V_det M x.η σM x.vMinus).1 hL7
    have hspan_eq : spanSeminorm M x.θ = 1 := by
      obtain ⟨σ_max, σ_min, _, _, hJmax, hJmin, _, _, _, _, hspan⟩ :=
        lemma1_part3_policy_class_invariance M x.θ
      have hmax_le : J_det M x.θ σ_max ≤ J_det M x.θ π := by
        rw [← J_HR_detToHR_eq_J_det, ← J_HR_detToHR_eq_J_det]
        exact Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (hKpi s (detToHR σ_max)) (M.hμ_nonneg s)
      have hmax_ge : J_det M x.θ π ≤ J_det M x.θ σ_max := by
        have h := hJmax (detToHR π)
        rwa [J_HR_detToHR_eq_J_det] at h
      have hmin_ge : J_det M x.θ σ₀ ≤ J_det M x.θ σ_min := by
        have h : J_HR M (-x.θ) (detToHR σ_min) ≤ J_HR M (-x.θ) (detToHR σ₀) :=
          Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left (hK0 s (detToHR σ_min)) (M.hμ_nonneg s)
        rw [J_HR_detToHR_eq_J_det, J_HR_detToHR_eq_J_det, J_det_neg, J_det_neg] at h
        linarith
      have hmin_le : J_det M x.θ σ_min ≤ J_det M x.θ σ₀ := by
        have h := hJmin (detToHR σ₀)
        rwa [J_HR_detToHR_eq_J_det] at h
      have hsum : J_det M x.θ π - J_det M x.θ σ₀ = 1 := by
        have h1 : ∑ s : S, M.μ s * x.vPi s = J_det M x.θ π := by
          rw [hvPi]; rfl
        have h2 : ∑ s : S, M.μ s * x.v0 s = -J_det M x.θ σ₀ := by
          rw [hv0]
          change J_det M (-x.θ) σ₀ = -J_det M x.θ σ₀
          exact J_det_neg M x.θ σ₀
        have hsplit : ∑ s : S, M.μ s * (x.vPi s + x.v0 s) =
            (∑ s : S, M.μ s * x.vPi s) + (∑ s : S, M.μ s * x.v0 s) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
        linarith
      linarith
    have hobj : lpObj M x = J_det M (x.θ - c) σP - J_det M (x.θ - c) σM := by
      unfold lpObj J_det
      rw [hvPlus, hvMinus]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    refine ⟨⟨hKpi, hspan_eq⟩, hobj, ?_, ?_⟩
    · rw [hobj]
      exact J_det_sub_J_det_le_spanSeminorm M (x.θ - c) σP σM
    · intro hc1
      have htri := spanSeminorm_sub_le M x.θ c
      linarith
  · intro θ hθ
    rcases hθ with ⟨hKpi, hspan1⟩
    obtain ⟨σ_max, σ₀, _, hK0, hJmax, hJmin, _, _, _, _, hspanθ⟩ :=
      lemma1_part3_policy_class_invariance M θ
    obtain ⟨σP, σM, _, _, _, _, _, _, _, _, hspan_diff⟩ :=
      lemma1_part3_policy_class_invariance M (θ - c)
    let x : LPPointR S d :=
      { θ := θ
        η := θ - c
        vPi := V_det M θ π
        v0 := V_det M (-θ) σ₀
        vPlus := V_det M (θ - c) σP
        vMinus := V_det M (θ - c) σM }
    have hL5 : ∑ s : S, M.μ s * (x.vPi s + x.v0 s) = 1 := by
      have hsplit : ∑ s : S, M.μ s * (x.vPi s + x.v0 s) =
          J_det M θ π - J_det M θ σ₀ := by
        dsimp only [x]
        simp_rw [mul_add, Finset.sum_add_distrib]
        have hneg : ∑ s : S, M.μ s * V_det M (-θ) σ₀ s = -J_det M θ σ₀ := by
          change J_det M (-θ) σ₀ = -J_det M θ σ₀
          exact J_det_neg M θ σ₀
        rw [hneg]
        change J_det M θ π + -J_det M θ σ₀ = J_det M θ π - J_det M θ σ₀
        ring
      have hmax_le : J_det M θ σ_max ≤ J_det M θ π := by
        rw [← J_HR_detToHR_eq_J_det, ← J_HR_detToHR_eq_J_det]
        exact Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (hKpi s (detToHR σ_max)) (M.hμ_nonneg s)
      have hmax_ge : J_det M θ π ≤ J_det M θ σ_max := by
        have h := hJmax (detToHR π)
        rwa [J_HR_detToHR_eq_J_det] at h
      linarith
    have hL12 : BellmanEval M θ π (V_det M θ π) ∧ BellmanOpt M θ (V_det M θ π) :=
      ⟨V_det_bellmanEval M θ π, (mem_compatibleCone_iff_V_det_bellmanOpt M θ π).1 hKpi⟩
    have hL34 : BellmanEval M (-θ) σ₀ (V_det M (-θ) σ₀) ∧ BellmanOpt M (-θ) (V_det M (-θ) σ₀) :=
      ⟨V_det_bellmanEval M (-θ) σ₀, (mem_compatibleCone_iff_V_det_bellmanOpt M (-θ) σ₀).1 hK0⟩
    refine ⟨σ₀, σP, σM, x, ?_, rfl, ?_⟩
    · exact ⟨fun j => by dsimp only [x]; simp, hL12.1, hL12.2, hL34.1, hL34.2, hL5,
        V_det_bellmanEval M (θ - c) σP, V_det_bellmanEval M (θ - c) σM⟩
    · unfold lpObj
      dsimp only [x]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      exact hspan_diff.symm

-- Section 17: Explicit Linear-Inequality Encoding of L(sigma_0, sigma_+, sigma_-)

def lpNumVars (S : Type u) [Fintype S] (d : ℕ) : ℕ :=
  2 * d + 4 * Fintype.card S

def lpNumLogicalConstraints (S A : Type u) [Fintype S] [Fintype A] (d : ℕ) : ℕ :=
  d + 4 * Fintype.card S + 2 * Fintype.card S * Fintype.card A + 2

lemma card_policy_triples (S A : Type u) [Fintype S] [Fintype A] [DecidableEq S] :
    Fintype.card ((S → A) × (S → A) × (S → A)) = Fintype.card A ^ (3 * Fintype.card S) := by
  simp only [Fintype.card_prod, Fintype.card_fun]
  rw [← pow_add, ← pow_add]
  congr 1
  omega

def singleCoeff {n : ℕ} (k : Fin n) (w : ℚ) : Fin n → ℚ :=
  fun i => if i = k then w else 0

lemma dotQ_singleCoeff {n : ℕ} (k : Fin n) (w : ℚ) (x : Fin n → ℚ) :
    dotQ (singleCoeff k w) x = w * x k := by
  unfold dotQ singleCoeff
  have h : ∀ i : Fin n, (if i = k then w else 0) * x i = if i = k then w * x i else 0 := by
    intro i; by_cases hi : i = k <;> simp [hi]
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma dotR_singleCoeff {n : ℕ} (k : Fin n) (w : ℚ) (x : Fin n → ℝ) :
    dotR (singleCoeff k w) x = (w : ℝ) * x k := by
  unfold dotR singleCoeff
  have h : ∀ i : Fin n, ((if i = k then w else 0 : ℚ) : ℝ) * x i =
      if i = k then (w : ℝ) * x i else 0 := by
    intro i; by_cases hi : i = k <;> simp [hi]
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma dotQ_add {n : ℕ} (a b x : Fin n → ℚ) :
    dotQ (fun i => a i + b i) x = dotQ a x + dotQ b x := by
  unfold dotQ; simp_rw [add_mul, Finset.sum_add_distrib]

lemma dotR_add {n : ℕ} (a b : Fin n → ℚ) (x : Fin n → ℝ) :
    dotR (fun i => a i + b i) x = dotR a x + dotR b x := by
  unfold dotR; simp_rw [Rat.cast_add, add_mul, Finset.sum_add_distrib]

lemma dotQ_sub {n : ℕ} (a b x : Fin n → ℚ) :
    dotQ (fun i => a i - b i) x = dotQ a x - dotQ b x := by
  unfold dotQ; simp_rw [sub_mul, Finset.sum_sub_distrib]

lemma dotR_sub {n : ℕ} (a b : Fin n → ℚ) (x : Fin n → ℝ) :
    dotR (fun i => a i - b i) x = dotR a x - dotR b x := by
  unfold dotR; simp_rw [Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]

lemma dotQ_neg {n : ℕ} (a x : Fin n → ℚ) :
    dotQ (fun i => -a i) x = -dotQ a x := by
  unfold dotQ; simp_rw [neg_mul, Finset.sum_neg_distrib]

lemma dotR_neg {n : ℕ} (a : Fin n → ℚ) (x : Fin n → ℝ) :
    dotR (fun i => -a i) x = -dotR a x := by
  unfold dotR; simp_rw [Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]

lemma dotQ_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Fin n → ℚ) (x : Fin n → ℚ) :
    dotQ (fun i => ∑ a ∈ s, F a i) x = ∑ a ∈ s, dotQ (F a) x := by
  unfold dotQ
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

lemma dotR_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Fin n → ℚ) (x : Fin n → ℝ) :
    dotR (fun i => ∑ a ∈ s, F a i) x = ∑ a ∈ s, dotR (F a) x := by
  unfold dotR
  simp_rw [Rat.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

def eqIneqs {n : ℕ} (a : Fin n → ℚ) (r : ℚ) : List (RatLinIneq n) :=
  [⟨a, r⟩, ⟨fun i => -a i, -r⟩]

lemma satSysQ_eqIneqs {n : ℕ} (a : Fin n → ℚ) (r : ℚ) (x : Fin n → ℚ) :
    (∀ c ∈ eqIneqs a r, c.satQ x) ↔ dotQ a x = r := by
  simp only [eqIneqs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    RatLinIneq.satQ, dotQ_neg]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro heq; exact ⟨le_of_eq heq, by linarith⟩

lemma satSysR_eqIneqs {n : ℕ} (a : Fin n → ℚ) (r : ℚ) (x : Fin n → ℝ) :
    (∀ c ∈ eqIneqs a r, c.satR x) ↔ dotR a x = (r : ℝ) := by
  simp only [eqIneqs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    RatLinIneq.satR, dotR_neg, Rat.cast_neg]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro heq; exact ⟨le_of_eq heq, by linarith⟩

def lpIdxTheta {S : Type u} [Fintype S] {d : ℕ} (j : Fin d) : Fin (lpNumVars S d) :=
  ⟨j.1, by unfold lpNumVars; omega⟩

def lpIdxEta {S : Type u} [Fintype S] {d : ℕ} (j : Fin d) : Fin (lpNumVars S d) :=
  ⟨d + j.1, by unfold lpNumVars; omega⟩

def lpIdxVPi {S : Type u} [Fintype S] {d : ℕ} (eS : S ≃ Fin (Fintype.card S)) (s : S) :
    Fin (lpNumVars S d) :=
  ⟨2 * d + (eS s).1, by unfold lpNumVars; omega⟩

def lpIdxV0 {S : Type u} [Fintype S] {d : ℕ} (eS : S ≃ Fin (Fintype.card S)) (s : S) :
    Fin (lpNumVars S d) :=
  ⟨2 * d + Fintype.card S + (eS s).1, by unfold lpNumVars; omega⟩

def lpIdxVPlus {S : Type u} [Fintype S] {d : ℕ} (eS : S ≃ Fin (Fintype.card S)) (s : S) :
    Fin (lpNumVars S d) :=
  ⟨2 * d + 2 * Fintype.card S + (eS s).1, by unfold lpNumVars; omega⟩

def lpIdxVMinus {S : Type u} [Fintype S] {d : ℕ} (eS : S ≃ Fin (Fintype.card S)) (s : S) :
    Fin (lpNumVars S d) :=
  ⟨2 * d + 3 * Fintype.card S + (eS s).1, by unfold lpNumVars; omega⟩

def unpackLP {S : Type u} [Fintype S] {d : ℕ} {α : Type*}
    (eS : S ≃ Fin (Fintype.card S)) (v : Fin (lpNumVars S d) → α) :
    (Fin d → α) × (Fin d → α) × (S → α) × (S → α) × (S → α) × (S → α) :=
  (fun j => v (lpIdxTheta j),
   fun j => v (lpIdxEta j),
   fun s => v (lpIdxVPi eS s),
   fun s => v (lpIdxV0 eS s),
   fun s => v (lpIdxVPlus eS s),
   fun s => v (lpIdxVMinus eS s))

def unpackLPR {S : Type u} [Fintype S] {d : ℕ}
    (eS : S ≃ Fin (Fintype.card S)) (v : Fin (lpNumVars S d) → ℝ) : LPPointR S d where
  θ j := v (lpIdxTheta j)
  η j := v (lpIdxEta j)
  vPi s := v (lpIdxVPi eS s)
  v0 s := v (lpIdxV0 eS s)
  vPlus s := v (lpIdxVPlus eS s)
  vMinus s := v (lpIdxVMinus eS s)

def unpackLPQ {S : Type u} [Fintype S] {d : ℕ}
    (eS : S ≃ Fin (Fintype.card S)) (v : Fin (lpNumVars S d) → ℚ) : LPPointQ S d where
  θ j := v (lpIdxTheta j)
  η j := v (lpIdxEta j)
  vPi s := v (lpIdxVPi eS s)
  v0 s := v (lpIdxV0 eS s)
  vPlus s := v (lpIdxVPlus eS s)
  vMinus s := v (lpIdxVMinus eS s)

lemma unpackLPQ_toReal {S : Type u} [Fintype S] {d : ℕ}
    (eS : S ≃ Fin (Fintype.card S)) (v : Fin (lpNumVars S d) → ℚ) :
    (unpackLPQ eS v).toReal = unpackLPR eS (fun i => (v i : ℝ)) := rfl

def packLPR {S : Type u} [Fintype S] {d : ℕ}
    (eS : S ≃ Fin (Fintype.card S)) (x : LPPointR S d) : Fin (lpNumVars S d) → ℝ :=
  fun i =>
    let nS := Fintype.card S
    if h1 : i.1 < d then x.θ ⟨i.1, h1⟩
    else if h2 : i.1 < 2 * d then x.η ⟨i.1 - d, by omega⟩
    else if h3 : i.1 < 2 * d + nS then x.vPi (eS.symm ⟨i.1 - 2 * d, by omega⟩)
    else if h4 : i.1 < 2 * d + 2 * nS then x.v0 (eS.symm ⟨i.1 - (2 * d + nS), by omega⟩)
    else if h5 : i.1 < 2 * d + 3 * nS then x.vPlus (eS.symm ⟨i.1 - (2 * d + 2 * nS), by omega⟩)
    else x.vMinus (eS.symm ⟨i.1 - (2 * d + 3 * nS), by have hi := i.2; unfold lpNumVars at hi; omega⟩)

lemma unpackLPR_packLPR {S : Type u} [Fintype S] {d : ℕ}
    (eS : S ≃ Fin (Fintype.card S)) (x : LPPointR S d) :
    unpackLPR eS (packLPR eS x) = x := by
  cases x
  simp only [unpackLPR, packLPR, lpIdxTheta, lpIdxEta, lpIdxVPi, lpIdxV0, lpIdxVPlus, lpIdxVMinus]
  congr 1
  · funext j; simp
  · funext j
    have h1 : ¬ d + j.1 < d := by omega
    have h2 : d + j.1 < 2 * d := by omega
    simp only [h1, h2, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  · funext s
    have hs := (eS s).2
    have h1 : ¬ 2 * d + (eS s).1 < d := by omega
    have h2 : ¬ 2 * d + (eS s).1 < 2 * d := by omega
    have h3 : 2 * d + (eS s).1 < 2 * d + Fintype.card S := by omega
    simp only [h1, h2, h3, ↓reduceDIte]
    have hfin : (⟨2 * d + (eS s).1 - 2 * d, by omega⟩ : Fin (Fintype.card S)) = eS s :=
      Fin.ext (by dsimp; omega)
    rw [hfin, eS.symm_apply_apply]
  · funext s
    have hs := (eS s).2
    have h1 : ¬ 2 * d + Fintype.card S + (eS s).1 < d := by omega
    have h2 : ¬ 2 * d + Fintype.card S + (eS s).1 < 2 * d := by omega
    have h3 : ¬ 2 * d + Fintype.card S + (eS s).1 < 2 * d + Fintype.card S := by omega
    have h4 : 2 * d + Fintype.card S + (eS s).1 < 2 * d + 2 * Fintype.card S := by omega
    simp only [h1, h2, h3, h4, ↓reduceDIte]
    have hfin : (⟨2 * d + Fintype.card S + (eS s).1 - (2 * d + Fintype.card S), by omega⟩ :
        Fin (Fintype.card S)) = eS s := Fin.ext (by dsimp; omega)
    rw [hfin, eS.symm_apply_apply]
  · funext s
    have hs := (eS s).2
    have h1 : ¬ 2 * d + 2 * Fintype.card S + (eS s).1 < d := by omega
    have h2 : ¬ 2 * d + 2 * Fintype.card S + (eS s).1 < 2 * d := by omega
    have h3 : ¬ 2 * d + 2 * Fintype.card S + (eS s).1 < 2 * d + Fintype.card S := by omega
    have h4 : ¬ 2 * d + 2 * Fintype.card S + (eS s).1 < 2 * d + 2 * Fintype.card S := by omega
    have h5 : 2 * d + 2 * Fintype.card S + (eS s).1 < 2 * d + 3 * Fintype.card S := by omega
    simp only [h1, h2, h3, h4, h5, ↓reduceDIte]
    have hfin : (⟨2 * d + 2 * Fintype.card S + (eS s).1 - (2 * d + 2 * Fintype.card S), by omega⟩ :
        Fin (Fintype.card S)) = eS s := Fin.ext (by dsimp; omega)
    rw [hfin, eS.symm_apply_apply]
  · funext s
    have hs := (eS s).2
    have h1 : ¬ 2 * d + 3 * Fintype.card S + (eS s).1 < d := by omega
    have h2 : ¬ 2 * d + 3 * Fintype.card S + (eS s).1 < 2 * d := by omega
    have h3 : ¬ 2 * d + 3 * Fintype.card S + (eS s).1 < 2 * d + Fintype.card S := by omega
    have h4 : ¬ 2 * d + 3 * Fintype.card S + (eS s).1 < 2 * d + 2 * Fintype.card S := by omega
    have h5 : ¬ 2 * d + 3 * Fintype.card S + (eS s).1 < 2 * d + 3 * Fintype.card S := by omega
    simp only [h1, h2, h3, h4, h5, ↓reduceDIte]
    have hfin : (⟨2 * d + 3 * Fintype.card S + (eS s).1 - (2 * d + 3 * Fintype.card S), by omega⟩ :
        Fin (Fintype.card S)) = eS s := Fin.ext (by dsimp; omega)
    rw [hfin, eS.symm_apply_apply]

def lpConstraints {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (eS : S ≃ Fin (Fintype.card S)) (M : RationalMDP S A d)
    (π : S → A) (c : Fin d → ℚ) (σ₀ σP σM : S → A) :
    List (RatLinIneq (lpNumVars S d)) :=
  let allD : List (Fin d) := (Finset.univ : Finset (Fin d)).toList
  let allS : List S := (Finset.univ : Finset S).toList
  let allSA : List (S × A) := (Finset.univ : Finset (S × A)).toList
  let cL0 : List (RatLinIneq (lpNumVars S d)) :=
    allD.flatMap fun j =>
      eqIneqs (fun i => singleCoeff (lpIdxEta j) 1 i - singleCoeff (lpIdxTheta j) 1 i) (-c j)
  let cL1 : List (RatLinIneq (lpNumVars S d)) :=
    allS.flatMap fun s =>
      eqIneqs (fun i =>
        singleCoeff (lpIdxVPi eS s) 1 i -
        (∑ j : Fin d, singleCoeff (lpIdxTheta j) (M.φ s (π s) j) i) -
        (∑ s' : S, singleCoeff (lpIdxVPi eS s') (M.β * M.P s (π s) s') i)) 0
  let cL2 : List (RatLinIneq (lpNumVars S d)) :=
    allSA.map fun sa =>
      ⟨fun i =>
        (∑ j : Fin d, singleCoeff (lpIdxTheta j) (M.φ sa.1 sa.2 j) i) +
        (∑ s' : S, singleCoeff (lpIdxVPi eS s') (M.β * M.P sa.1 sa.2 s') i) -
        singleCoeff (lpIdxVPi eS sa.1) 1 i, 0⟩
  let cL3 : List (RatLinIneq (lpNumVars S d)) :=
    allS.flatMap fun s =>
      eqIneqs (fun i =>
        singleCoeff (lpIdxV0 eS s) 1 i +
        (∑ j : Fin d, singleCoeff (lpIdxTheta j) (M.φ s (σ₀ s) j) i) -
        (∑ s' : S, singleCoeff (lpIdxV0 eS s') (M.β * M.P s (σ₀ s) s') i)) 0
  let cL4 : List (RatLinIneq (lpNumVars S d)) :=
    allSA.map fun sa =>
      ⟨fun i =>
        -(∑ j : Fin d, singleCoeff (lpIdxTheta j) (M.φ sa.1 sa.2 j) i) +
        (∑ s' : S, singleCoeff (lpIdxV0 eS s') (M.β * M.P sa.1 sa.2 s') i) -
        singleCoeff (lpIdxV0 eS sa.1) 1 i, 0⟩
  let cL5 : List (RatLinIneq (lpNumVars S d)) :=
    eqIneqs (fun i =>
      ∑ s : S, (singleCoeff (lpIdxVPi eS s) (M.μ s) i +
        singleCoeff (lpIdxV0 eS s) (M.μ s) i)) 1
  let cL6 : List (RatLinIneq (lpNumVars S d)) :=
    allS.flatMap fun s =>
      eqIneqs (fun i =>
        singleCoeff (lpIdxVPlus eS s) 1 i -
        (∑ j : Fin d, singleCoeff (lpIdxEta j) (M.φ s (σP s) j) i) -
        (∑ s' : S, singleCoeff (lpIdxVPlus eS s') (M.β * M.P s (σP s) s') i)) 0
  let cL7 : List (RatLinIneq (lpNumVars S d)) :=
    allS.flatMap fun s =>
      eqIneqs (fun i =>
        singleCoeff (lpIdxVMinus eS s) 1 i -
        (∑ j : Fin d, singleCoeff (lpIdxEta j) (M.φ s (σM s) j) i) -
        (∑ s' : S, singleCoeff (lpIdxVMinus eS s') (M.β * M.P s (σM s) s') i)) 0
  cL0 ++ cL1 ++ cL2 ++ cL3 ++ cL4 ++ cL5 ++ cL6 ++ cL7

def lpObjVec {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (eS : S ≃ Fin (Fintype.card S)) (M : RationalMDP S A d) :
    Fin (lpNumVars S d) → ℚ :=
  fun i => ∑ s : S, (singleCoeff (lpIdxVPlus eS s) (M.μ s) i -
    singleCoeff (lpIdxVMinus eS s) (M.μ s) i)

lemma dotR_lpObjVec {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (eS : S ≃ Fin (Fintype.card S)) (M : RationalMDP S A d)
    (v : Fin (lpNumVars S d) → ℝ) :
    dotR (lpObjVec eS M) v = lpObj M.toFiniteMDP (unpackLPR eS v) := by
  unfold lpObjVec lpObj unpackLPR RationalMDP.toFiniteMDP
  rw [dotR_finset_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dotR_sub, dotR_singleCoeff, dotR_singleCoeff]
  ring

lemma dotQ_lpObjVec {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (eS : S ≃ Fin (Fintype.card S)) (M : RationalMDP S A d)
    (v : Fin (lpNumVars S d) → ℚ) :
    dotQ (lpObjVec eS M) v = lpObjRat M (unpackLPQ eS v) := by
  unfold lpObjVec lpObjRat unpackLPQ
  rw [dotQ_finset_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dotQ_sub, dotQ_singleCoeff, dotQ_singleCoeff]
  ring

lemma satSysR_lpConstraints_iff {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (eS : S ≃ Fin (Fintype.card S)) (M : RationalMDP S A d)
    (π : S → A) (c : Fin d → ℚ) (σ₀ σP σM : S → A)
    (v : Fin (lpNumVars S d) → ℝ) :
    SatSysR (lpConstraints eS M π c σ₀ σP σM) v ↔
      SatisfiesLP M.toFiniteMDP π (fun j => (c j : ℝ)) σ₀ σP σM (unpackLPR eS v) := by
  unfold SatSysR lpConstraints
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and, or_imp, forall_and, forall_exists_index]
  have hL0 : (∀ (j : Fin d) (q : RatLinIneq (lpNumVars S d)),
      q ∈ eqIneqs (fun i => singleCoeff (lpIdxEta j) 1 i - singleCoeff (lpIdxTheta j) 1 i) (-c j) →
      q.satR v) ↔
      (∀ j : Fin d, (unpackLPR eS v).η j - (unpackLPR eS v).θ j = -(c j : ℝ)) := by
    refine forall_congr' fun j => ?_
    rw [satSysR_eqIneqs, dotR_sub, dotR_singleCoeff, dotR_singleCoeff]
    simp [unpackLPR]
  have hL1 : (∀ (s : S) (q : RatLinIneq (lpNumVars S d)),
      q ∈ eqIneqs (fun i => singleCoeff (lpIdxVPi eS s) 1 i -
        (∑ j : Fin d, singleCoeff (lpIdxTheta j) (M.φ s (π s) j) i) -
        (∑ s' : S, singleCoeff (lpIdxVPi eS s') (M.β * M.P s (π s) s') i)) 0 →
      q.satR v) ↔
      BellmanEval M.toFiniteMDP (unpackLPR eS v).θ π (unpackLPR eS v).vPi := by
    refine forall_congr' fun s => ?_
    rw [satSysR_eqIneqs, dotR_sub, dotR_sub, dotR_singleCoeff, dotR_finset_sum, dotR_finset_sum]
    simp_rw [dotR_singleCoeff, Rat.cast_mul, mul_assoc, ← Finset.mul_sum]
    simp only [Rat.cast_one, one_mul, Rat.cast_zero, unpackLPR, FiniteMDP.reward,
      RationalMDP.toFiniteMDP]
    constructor <;> intro h <;> linarith
  have hL2 : (∀ (sa : S × A),
      (⟨fun i => (∑ j : Fin d, singleCoeff (lpIdxTheta j) (M.φ sa.1 sa.2 j) i) +
        (∑ s' : S, singleCoeff (lpIdxVPi eS s') (M.β * M.P sa.1 sa.2 s') i) -
        singleCoeff (lpIdxVPi eS sa.1) 1 i, 0⟩ : RatLinIneq (lpNumVars S d)).satR v) ↔
      BellmanOpt M.toFiniteMDP (unpackLPR eS v).θ (unpackLPR eS v).vPi := by
    rw [Prod.forall]
    refine forall_congr' fun s => forall_congr' fun a => ?_
    unfold RatLinIneq.satR
    rw [dotR_sub, dotR_add, dotR_finset_sum, dotR_finset_sum, dotR_singleCoeff]
    simp_rw [dotR_singleCoeff, Rat.cast_mul, mul_assoc, ← Finset.mul_sum]
    simp only [Rat.cast_one, one_mul, Rat.cast_zero, unpackLPR, FiniteMDP.reward,
      RationalMDP.toFiniteMDP]
    constructor <;> intro h <;> linarith
  have hL3 : (∀ (s : S) (q : RatLinIneq (lpNumVars S d)),
      q ∈ eqIneqs (fun i => singleCoeff (lpIdxV0 eS s) 1 i +
        (∑ j : Fin d, singleCoeff (lpIdxTheta j) (M.φ s (σ₀ s) j) i) -
        (∑ s' : S, singleCoeff (lpIdxV0 eS s') (M.β * M.P s (σ₀ s) s') i)) 0 →
      q.satR v) ↔
      BellmanEval M.toFiniteMDP (-(unpackLPR eS v).θ) σ₀ (unpackLPR eS v).v0 := by
    refine forall_congr' fun s => ?_
    rw [satSysR_eqIneqs, dotR_sub, dotR_add, dotR_singleCoeff, dotR_finset_sum, dotR_finset_sum]
    simp_rw [dotR_singleCoeff, Rat.cast_mul, mul_assoc, ← Finset.mul_sum]
    rw [FiniteMDP.reward_neg]
    simp only [Rat.cast_one, one_mul, Rat.cast_zero, unpackLPR, FiniteMDP.reward,
      RationalMDP.toFiniteMDP]
    constructor <;> intro h <;> linarith
  have hL4 : (∀ (sa : S × A),
      (⟨fun i => -(∑ j : Fin d, singleCoeff (lpIdxTheta j) (M.φ sa.1 sa.2 j) i) +
        (∑ s' : S, singleCoeff (lpIdxV0 eS s') (M.β * M.P sa.1 sa.2 s') i) -
        singleCoeff (lpIdxV0 eS sa.1) 1 i, 0⟩ : RatLinIneq (lpNumVars S d)).satR v) ↔
      BellmanOpt M.toFiniteMDP (-(unpackLPR eS v).θ) (unpackLPR eS v).v0 := by
    rw [Prod.forall]
    refine forall_congr' fun s => forall_congr' fun a => ?_
    unfold RatLinIneq.satR
    rw [dotR_sub, dotR_add, dotR_neg, dotR_finset_sum, dotR_finset_sum, dotR_singleCoeff]
    simp_rw [dotR_singleCoeff, Rat.cast_mul, mul_assoc, ← Finset.mul_sum]
    rw [FiniteMDP.reward_neg]
    simp only [Rat.cast_one, one_mul, Rat.cast_zero, unpackLPR, FiniteMDP.reward,
      RationalMDP.toFiniteMDP]
    constructor <;> intro h <;> linarith
  have hL5 : (∀ q, q ∈ eqIneqs (fun i =>
      ∑ s : S, (singleCoeff (lpIdxVPi eS s) (M.μ s) i +
        singleCoeff (lpIdxV0 eS s) (M.μ s) i)) 1 → q.satR v) ↔
      ∑ s : S, M.toFiniteMDP.μ s * ((unpackLPR eS v).vPi s + (unpackLPR eS v).v0 s) = 1 := by
    rw [satSysR_eqIneqs, dotR_finset_sum]
    have hsum : (∑ s : S, dotR (fun i => singleCoeff (lpIdxVPi eS s) (M.μ s) i +
        singleCoeff (lpIdxV0 eS s) (M.μ s) i) v) =
        ∑ s : S, M.toFiniteMDP.μ s * ((unpackLPR eS v).vPi s + (unpackLPR eS v).v0 s) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [dotR_add, dotR_singleCoeff, dotR_singleCoeff]
      simp only [unpackLPR, RationalMDP.toFiniteMDP]
      ring
    rw [hsum, Rat.cast_one]
  have hL6 : (∀ (s : S) (q : RatLinIneq (lpNumVars S d)),
      q ∈ eqIneqs (fun i => singleCoeff (lpIdxVPlus eS s) 1 i -
        (∑ j : Fin d, singleCoeff (lpIdxEta j) (M.φ s (σP s) j) i) -
        (∑ s' : S, singleCoeff (lpIdxVPlus eS s') (M.β * M.P s (σP s) s') i)) 0 →
      q.satR v) ↔
      BellmanEval M.toFiniteMDP (unpackLPR eS v).η σP (unpackLPR eS v).vPlus := by
    refine forall_congr' fun s => ?_
    rw [satSysR_eqIneqs, dotR_sub, dotR_sub, dotR_singleCoeff, dotR_finset_sum, dotR_finset_sum]
    simp_rw [dotR_singleCoeff, Rat.cast_mul, mul_assoc, ← Finset.mul_sum]
    simp only [Rat.cast_one, one_mul, Rat.cast_zero, unpackLPR, FiniteMDP.reward,
      RationalMDP.toFiniteMDP]
    constructor <;> intro h <;> linarith
  have hL7 : (∀ (s : S) (q : RatLinIneq (lpNumVars S d)),
      q ∈ eqIneqs (fun i => singleCoeff (lpIdxVMinus eS s) 1 i -
        (∑ j : Fin d, singleCoeff (lpIdxEta j) (M.φ s (σM s) j) i) -
        (∑ s' : S, singleCoeff (lpIdxVMinus eS s') (M.β * M.P s (σM s) s') i)) 0 →
      q.satR v) ↔
      BellmanEval M.toFiniteMDP (unpackLPR eS v).η σM (unpackLPR eS v).vMinus := by
    refine forall_congr' fun s => ?_
    rw [satSysR_eqIneqs, dotR_sub, dotR_sub, dotR_singleCoeff, dotR_finset_sum, dotR_finset_sum]
    simp_rw [dotR_singleCoeff, Rat.cast_mul, mul_assoc, ← Finset.mul_sum]
    simp only [Rat.cast_one, one_mul, Rat.cast_zero, unpackLPR, FiniteMDP.reward,
      RationalMDP.toFiniteMDP]
    constructor <;> intro h <;> linarith
  have hL0' : (∀ c_1 x, c_1 ∈ eqIneqs
      (fun i => singleCoeff (lpIdxEta x) 1 i - singleCoeff (lpIdxTheta x) 1 i) (-c x) →
      c_1.satR v) ↔
      (∀ j : Fin d, (unpackLPR eS v).η j - (unpackLPR eS v).θ j = -(c j : ℝ)) := by
    rw [forall_comm]; exact hL0
  have hL1' : (∀ c_1 x, c_1 ∈ eqIneqs (fun i => singleCoeff (lpIdxVPi eS x) 1 i -
      (∑ j : Fin d, singleCoeff (lpIdxTheta j) (M.φ x (π x) j) i) -
      (∑ s' : S, singleCoeff (lpIdxVPi eS s') (M.β * M.P x (π x) s') i)) 0 → c_1.satR v) ↔
      BellmanEval M.toFiniteMDP (unpackLPR eS v).θ π (unpackLPR eS v).vPi := by
    rw [forall_comm]; exact hL1
  have hL2' : (∀ (c_1 : RatLinIneq (lpNumVars S d)) (sa : S × A),
      RatLinIneq.mk (fun i => (∑ j : Fin d, singleCoeff (lpIdxTheta j) (M.φ sa.1 sa.2 j) i) +
        (∑ s' : S, singleCoeff (lpIdxVPi eS s') (M.β * M.P sa.1 sa.2 s') i) -
        singleCoeff (lpIdxVPi eS sa.1) 1 i) 0 = c_1 → c_1.satR v) ↔
      BellmanOpt M.toFiniteMDP (unpackLPR eS v).θ (unpackLPR eS v).vPi := by
    constructor
    · intro h
      refine hL2.1 fun sa => h _ sa rfl
    · intro h c₁ sa heq
      subst heq
      exact hL2.2 h sa
  have hL3' : (∀ c_1 x, c_1 ∈ eqIneqs (fun i => singleCoeff (lpIdxV0 eS x) 1 i +
      (∑ j : Fin d, singleCoeff (lpIdxTheta j) (M.φ x (σ₀ x) j) i) -
      (∑ s' : S, singleCoeff (lpIdxV0 eS s') (M.β * M.P x (σ₀ x) s') i)) 0 → c_1.satR v) ↔
      BellmanEval M.toFiniteMDP (-(unpackLPR eS v).θ) σ₀ (unpackLPR eS v).v0 := by
    rw [forall_comm]; exact hL3
  have hL4' : (∀ (c_1 : RatLinIneq (lpNumVars S d)) (sa : S × A),
      RatLinIneq.mk (fun i => -(∑ j : Fin d, singleCoeff (lpIdxTheta j) (M.φ sa.1 sa.2 j) i) +
        (∑ s' : S, singleCoeff (lpIdxV0 eS s') (M.β * M.P sa.1 sa.2 s') i) -
        singleCoeff (lpIdxV0 eS sa.1) 1 i) 0 = c_1 → c_1.satR v) ↔
      BellmanOpt M.toFiniteMDP (-(unpackLPR eS v).θ) (unpackLPR eS v).v0 := by
    constructor
    · intro h
      refine hL4.1 fun sa => h _ sa rfl
    · intro h c₁ sa heq
      subst heq
      exact hL4.2 h sa
  have hL6' : (∀ c_1 x, c_1 ∈ eqIneqs (fun i => singleCoeff (lpIdxVPlus eS x) 1 i -
      (∑ j : Fin d, singleCoeff (lpIdxEta j) (M.φ x (σP x) j) i) -
      (∑ s' : S, singleCoeff (lpIdxVPlus eS s') (M.β * M.P x (σP x) s') i)) 0 → c_1.satR v) ↔
      BellmanEval M.toFiniteMDP (unpackLPR eS v).η σP (unpackLPR eS v).vPlus := by
    rw [forall_comm]; exact hL6
  have hL7' : (∀ c_1 x, c_1 ∈ eqIneqs (fun i => singleCoeff (lpIdxVMinus eS x) 1 i -
      (∑ j : Fin d, singleCoeff (lpIdxEta j) (M.φ x (σM x) j) i) -
      (∑ s' : S, singleCoeff (lpIdxVMinus eS s') (M.β * M.P x (σM x) s') i)) 0 → c_1.satR v) ↔
      BellmanEval M.toFiniteMDP (unpackLPR eS v).η σM (unpackLPR eS v).vMinus := by
    rw [forall_comm]; exact hL7
  unfold SatisfiesLP
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩
    exact ⟨hL0'.1 a0, hL1'.1 a1, hL2'.1 a2, hL3'.1 a3, hL4'.1 a4, hL5.1 a5, hL6'.1 a6, hL7'.1 a7⟩
  · rintro ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
    exact ⟨⟨⟨⟨⟨⟨⟨hL0'.2 b0, hL1'.2 b1⟩, hL2'.2 b2⟩, hL3'.2 b3⟩, hL4'.2 b4⟩, hL5.2 b5⟩,
      hL6'.2 b6⟩, hL7'.2 b7⟩

lemma satSysQ_lpConstraints_iff {S A : Type u} [Fintype S] [Fintype A] {d : ℕ}
    (eS : S ≃ Fin (Fintype.card S)) (M : RationalMDP S A d)
    (π : S → A) (c : Fin d → ℚ) (σ₀ σP σM : S → A)
    (v : Fin (lpNumVars S d) → ℚ) :
    SatSysQ (lpConstraints eS M π c σ₀ σP σM) v ↔
      SatisfiesLPRat M π c σ₀ σP σM (unpackLPQ eS v) := by
  rw [satSysQ_iff_satSysR_cast, satSysR_lpConstraints_iff, ← unpackLPQ_toReal,
    ← satisfiesLPRat_iff_real]

-- Section 18: Theorem 2 (Rational Attainment in [0, 2] cap Q and NP Membership Decomposition)

theorem theorem2_attainment_rationality_and_np
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [Nonempty S] [Nonempty A] {d : ℕ}
    (I : PromisedFCSInstance S A d) :
    (∃ (θStar : Fin d → ℚ) (sQ : ℚ),
      (fun j => (θStar j : ℝ)) ∈ NormalizedCompatible I.M.toFiniteMDP I.π ∧
      IsGreatest ((fun θ => spanSeminorm I.M.toFiniteMDP (θ - I.cReal)) ''
        NormalizedCompatible I.M.toFiniteMDP I.π) (sQ : ℝ) ∧
      spanSeminorm I.M.toFiniteMDP ((fun j => (θStar j : ℝ)) - I.cReal) = (sQ : ℝ) ∧
      I.score = (sQ : ℝ) ∧
      0 ≤ sQ ∧ sQ ≤ 2) ∧
    (I.score ≥ (I.b : ℝ) ↔
      ∃ (σ₀ σP σM : S → A) (x : LPPointR S d),
        SatisfiesLPb I.M.toFiniteMDP I.π I.cReal (I.b : ℝ) σ₀ σP σM x) ∧
    (I.score ≥ (I.b : ℝ) ↔
      ∃ (σ₀ σP σM : S → A) (x : LPPointQ S d),
        SatisfiesLPbRat I.M I.π I.c I.b σ₀ σP σM x) := by
  classical
  let eS : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let M := I.M.toFiniteMDP
  let cR := I.cReal
  let Triple := (S → A) × (S → A) × (S → A)
  let Feas (tr : Triple) : Prop :=
    ∃ x : LPPointR S d, SatisfiesLP M I.π cR tr.1 tr.2.1 tr.2.2 x
  have htriple_opt : ∀ tr : Triple, Feas tr →
      ∃ (xQ : LPPointQ S d) (valQ : ℚ),
        SatisfiesLPRat I.M I.π I.c tr.1 tr.2.1 tr.2.2 xQ ∧
        lpObjRat I.M xQ = valQ ∧
        ∀ x : LPPointR S d, SatisfiesLP M I.π cR tr.1 tr.2.1 tr.2.2 x →
          lpObj M x ≤ (valQ : ℝ) := by
    intro tr htr
    rcases htr with ⟨x₀, hx₀⟩
    let cs := lpConstraints eS I.M I.π I.c tr.1 tr.2.1 tr.2.2
    let obj := lpObjVec eS I.M
    have hfeas : ∃ v : Fin (lpNumVars S d) → ℝ, SatSysR cs v := by
      refine ⟨packLPR eS x₀, ?_⟩
      rw [satSysR_lpConstraints_iff, unpackLPR_packLPR]
      exact hx₀
    have hbdd : ∃ B : ℝ, ∀ v : Fin (lpNumVars S d) → ℝ, SatSysR cs v → dotR obj v ≤ B := by
      refine ⟨2, fun v hv => ?_⟩
      rw [dotR_lpObjVec]
      have hsat : SatisfiesLP M I.π cR tr.1 tr.2.1 tr.2.2 (unpackLPR eS v) :=
        (satSysR_lpConstraints_iff eS I.M I.π I.c tr.1 tr.2.1 tr.2.2 v).1 hv
      have h4 := (claim4_lp_equivalence M I.π cR).1 tr.1 tr.2.1 tr.2.2 (unpackLPR eS v) hsat
      exact le_trans h4.2.2.1 (h4.2.2.2 I.hc_span)
    rcases ratLP_bounded_rational_attainment cs obj hfeas hbdd with ⟨vQ, valQ, hvQ, hobjQ, hmaxR⟩
    refine ⟨unpackLPQ eS vQ, valQ,
      (satSysQ_lpConstraints_iff eS I.M I.π I.c tr.1 tr.2.1 tr.2.2 vQ).1 hvQ,
      by rwa [← dotQ_lpObjVec eS I.M vQ], ?_⟩
    intro x hx
    have hsatR : SatSysR cs (packLPR eS x) := by
      rw [satSysR_lpConstraints_iff, unpackLPR_packLPR]
      exact hx
    have hle := hmaxR (packLPR eS x) hsatR
    rwa [dotR_lpObjVec, unpackLPR_packLPR] at hle
  let Fset : Finset Triple := Finset.univ.filter (fun tr => Feas tr)
  have hFne : Fset.Nonempty := by
    rcases I.normalizedCompatible_nonempty with ⟨θ₀, hθ₀⟩
    rcases (claim4_lp_equivalence M I.π cR).2 θ₀ hθ₀ with ⟨σ₀, σP, σM, x₀, hx₀, _, _⟩
    refine ⟨(σ₀, σP, σM), ?_⟩
    simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x₀, hx₀⟩
  let optVal : Triple → ℚ := fun tr =>
    if h : Feas tr then (Classical.choose_spec (htriple_opt tr h)).choose else 0
  have hopt_spec : ∀ tr : Triple, (h : Feas tr) →
      ∃ xQ : LPPointQ S d,
        SatisfiesLPRat I.M I.π I.c tr.1 tr.2.1 tr.2.2 xQ ∧
        lpObjRat I.M xQ = optVal tr ∧
        ∀ x : LPPointR S d, SatisfiesLP M I.π cR tr.1 tr.2.1 tr.2.2 x →
          lpObj M x ≤ (optVal tr : ℝ) := by
    intro tr h
    refine ⟨Classical.choose (htriple_opt tr h), ?_⟩
    have hsp := Classical.choose_spec (Classical.choose_spec (htriple_opt tr h))
    simp only [optVal, h, ↓reduceDIte]
    exact hsp
  obtain ⟨trStar, htrStar_mem, htrStar_max⟩ := Finset.exists_max_image Fset optVal hFne
  have htrStar_feas : Feas trStar := (Finset.mem_filter.mp htrStar_mem).2
  obtain ⟨xStarQ, hxStarQ_sat, hxStarQ_obj, _⟩ := hopt_spec trStar htrStar_feas
  let sQ : ℚ := optVal trStar
  let θStarQ : Fin d → ℚ := xStarQ.θ
  let θStarR : Fin d → ℝ := fun j => (θStarQ j : ℝ)
  have hxStarR_sat : SatisfiesLP M I.π cR trStar.1 trStar.2.1 trStar.2.2 xStarQ.toReal :=
    (satisfiesLPRat_iff_real I.M I.π I.c trStar.1 trStar.2.1 trStar.2.2 xStarQ).1 hxStarQ_sat
  have h4Star := (claim4_lp_equivalence M I.π cR).1 trStar.1 trStar.2.1 trStar.2.2
    xStarQ.toReal hxStarR_sat
  have hθStar_norm : θStarR ∈ NormalizedCompatible M I.π := h4Star.1
  have hobj_eq : lpObj M xStarQ.toReal = (sQ : ℝ) := by
    rw [← lpObjRat_cast, hxStarQ_obj]
  have hsQ_le_dist : (sQ : ℝ) ≤ spanSeminorm M (θStarR - cR) := by
    rw [← hobj_eq]; exact h4Star.2.2.1
  have hall_le_sQ : ∀ θ ∈ NormalizedCompatible M I.π,
      spanSeminorm M (θ - cR) ≤ (sQ : ℝ) := by
    intro θ hθ
    rcases (claim4_lp_equivalence M I.π cR).2 θ hθ with ⟨σ₀, σP, σM, x, hx, _, hobjx⟩
    let tr : Triple := (σ₀, σP, σM)
    have hfeas_tr : Feas tr := ⟨x, hx⟩
    have hmem_tr : tr ∈ Fset := by
      simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hfeas_tr
    obtain ⟨_, _, _, hle_opt⟩ := hopt_spec tr hfeas_tr
    have h1 : spanSeminorm M (θ - cR) ≤ (optVal tr : ℝ) := by
      rw [← hobjx]; exact hle_opt x hx
    have h2 : (optVal tr : ℝ) ≤ (sQ : ℝ) := by exact_mod_cast htrStar_max tr hmem_tr
    linarith
  have hdist_eq_sQ : spanSeminorm M (θStarR - cR) = (sQ : ℝ) :=
    le_antisymm (hall_le_sQ θStarR hθStar_norm) hsQ_le_dist
  have hgreat : IsGreatest ((fun θ => spanSeminorm M (θ - cR)) ''
      NormalizedCompatible M I.π) (sQ : ℝ) := by
    refine ⟨⟨θStarR, hθStar_norm, hdist_eq_sQ⟩, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact hall_le_sQ θ hθ
  have hscore_eq : I.score = (sQ : ℝ) := hgreat.csSup_eq
  have hsQ_nonneg : 0 ≤ sQ := by
    have hR : (0 : ℝ) ≤ (sQ : ℝ) := by
      rw [← hdist_eq_sQ]; exact spanSeminorm_nonneg M (θStarR - cR)
    exact_mod_cast hR
  have hsQ_le_two : sQ ≤ 2 := by
    have hR : (sQ : ℝ) ≤ 2 := by
      rw [← hdist_eq_sQ]; exact h4Star.2.2.2 I.hc_span
    exact_mod_cast hR
  refine ⟨⟨θStarQ, sQ, hθStar_norm, hgreat, hdist_eq_sQ, hscore_eq, hsQ_nonneg, hsQ_le_two⟩, ?_, ?_⟩
  · constructor
    · intro hge
      refine ⟨trStar.1, trStar.2.1, trStar.2.2, xStarQ.toReal, hxStarR_sat, ?_⟩
      rw [hobj_eq, ← hscore_eq]
      exact hge
    · rintro ⟨σ₀, σP, σM, x, hx_sat, hx_ge⟩
      have h4 := (claim4_lp_equivalence M I.π cR).1 σ₀ σP σM x hx_sat
      have hle_sQ := hall_le_sQ x.θ h4.1
      rw [hscore_eq]
      linarith [h4.2.2.1]
  · constructor
    · intro hge
      refine ⟨trStar.1, trStar.2.1, trStar.2.2, xStarQ, hxStarQ_sat, ?_⟩
      rw [hxStarQ_obj]
      have hR : (I.b : ℝ) ≤ (sQ : ℝ) := by rw [← hscore_eq]; exact hge
      exact_mod_cast hR
    · rintro ⟨σ₀, σP, σM, xQ, hxQ⟩
      have hxR := (satisfiesLPbRat_iff_real I.M I.π I.c I.b σ₀ σP σM xQ).1 hxQ
      have h4 := (claim4_lp_equivalence M I.π cR).1 σ₀ σP σM xQ.toReal hxR.1
      have hle_sQ := hall_le_sQ xQ.toReal.θ h4.1
      rw [hscore_eq]
      linarith [hxR.2, h4.2.2.1]

end

namespace Certificate

noncomputable section

-- Target 1: Lemma 1 (General Finite Tabular Discounted MDP Bellman Characterization & Policy-Class Invariance)
-- and Lemma 2 (Rank-1 Reset MDP Identities & beta = 0 Arbitrary-P Remark).
def mdpBellmanAndRankOne : Prop :=
  (∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] [Nonempty A]
      (d : ℕ) (M : FiniteMDP S A d) (θ : Fin d → ℝ),
    (∀ σ : S → A,
      IsUnit (1 - M.β • policyMatrix M σ) ∧
      (∀ v : S → ℝ, BellmanEval M θ σ v ↔ v = V_det M θ σ) ∧
      (∀ s : S, V_HR M θ (detToHR σ) s = V_det M θ σ s) ∧
      J_HR M θ (detToHR σ) = J_det M θ σ ∧
      (θ ∈ CompatibleCone M σ ↔
        ∀ (s : S) (σ' : S → A), V_det M θ σ' s ≤ V_det M θ σ s) ∧
      ((∀ (s : S) (σ' : S → A), V_det M θ σ' s ≤ V_det M θ σ s) ↔
        ∃ v : S → ℝ, BellmanEval M θ σ v ∧ BellmanOpt M θ v)) ∧
    (∃ (σ_max σ_min : S → A),
      θ ∈ CompatibleCone M σ_max ∧
      (-θ) ∈ CompatibleCone M σ_min ∧
      (∀ τ : HRPolicy S A, J_HR M θ τ ≤ J_det M θ σ_max) ∧
      (∀ τ : HRPolicy S A, J_det M θ σ_min ≤ J_HR M θ τ) ∧
      spanSeminorm M θ = J_det M θ σ_max - J_det M θ σ_min) ∧
    (spanSeminorm M θ = 0 ↔ ∀ τ₁ τ₂ : HRPolicy S A, J_HR M θ τ₁ = J_HR M θ τ₂)) ∧
  (∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (d : ℕ)
      (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (m : S → Fin d → ℝ) (θ : Fin d → ℝ),
    let M := rankOneResetMDP β hβ0 hβ1 m
    (∀ σ : S → Fin 2,
      (1 - M.β • policyMatrix M σ)⁻¹ = 1 + (β / (1 - β)) • rankOneMatrix M.μ ∧
      J_det M θ σ = (1 / (Fintype.card S : ℝ)) *
        ∑ s : S, (if σ s = 1 then linDot (m s) θ else 0) ∧
      ∀ s : S, V_det M θ σ s = M.reward θ s (σ s) + β * J_det M θ σ) ∧
    spanSeminorm M θ = (1 / (Fintype.card S : ℝ)) * ∑ s : S, |linDot (m s) θ| ∧
    (θ ∈ CompatibleCone M (expertAllOnes S) ↔ ∀ s : S, 0 ≤ linDot (m s) θ)) ∧
  (∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (d : ℕ)
      (M : FiniteMDP S (Fin 2) d) (m : S → Fin d → ℝ),
    M.β = 0 →
    (∀ s : S, M.μ s = 1 / (Fintype.card S : ℝ)) →
    (∀ (s : S) (j : Fin d), M.φ s 0 j = 0) →
    (∀ (s : S) (j : Fin d), M.φ s 1 j = m s j) →
    (∀ (θ : Fin d → ℝ) (σ : S → Fin 2) (s : S), V_det M θ σ s = M.reward θ s (σ s)) ∧
    (∀ (θ : Fin d → ℝ) (σ : S → Fin 2),
      J_det M θ σ = (1 / (Fintype.card S : ℝ)) *
        ∑ s : S, if σ s = 1 then linDot (m s) θ else 0) ∧
    (∀ θ : Fin d → ℝ,
      spanSeminorm M θ = (1 / (Fintype.card S : ℝ)) * ∑ s : S, |linDot (m s) θ|) ∧
    (∀ θ : Fin d → ℝ,
      θ ∈ CompatibleCone M (expertAllOnes S) ↔ ∀ s : S, 0 ≤ linDot (m s) θ))

theorem checkedMDPBellmanAndRankOne : mdpBellmanAndRankOne := by
  refine ⟨?_, ?_, ?_⟩
  · intro S A _ _ _ _ _ d M θ
    refine ⟨?_, ?_, spanSeminorm_eq_zero_iff M θ⟩
    · intro σ
      have htfae := lemma1_part2_optimality_tfae M θ σ
      exact ⟨isUnit_one_sub_beta_policyMatrix M σ,
        lemma1_part1_bellmanEval_iff_eq_V_det M θ σ,
        V_HR_detToHR_eq_V_det M θ σ,
        J_HR_detToHR_eq_J_det M θ σ,
        htfae.1, htfae.2⟩
    · obtain ⟨σ_max, σ_min, h1, h2, h3, h4, _, _, _, _, hspan⟩ :=
        lemma1_part3_policy_class_invariance M θ
      exact ⟨σ_max, σ_min, h1, h2, h3, h4, hspan⟩
  · intro S _ _ _ d β hβ0 hβ1 m θ
    exact ⟨fun σ => lemma2_part1_rankOne_V_and_J β hβ0 hβ1 m θ σ,
      lemma2_part2_rankOne_spanSeminorm β hβ0 hβ1 m θ,
      lemma2_part3_rankOne_compatibleCone β hβ0 hβ1 m θ⟩
  · intro S _ _ _ d M m hβ hμ hφ0 hφ1
    exact lemma2_remark_beta_zero_arbitrary_P M m hβ hμ hφ0 hφ1

-- Target 2: Theorem 1 Structural Properties, Polynomial Magnitude Bounds, and Claims 1-3.
def reductionStructureAndPromise : Prop :=
  ∀ (k m : ℕ) (Φ : Formula3SAT k m) (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1),
    let Mq := redRationalMDP Φ β hβ0 hβ1
    let M := redMDP Φ β hβ0 hβ1
    let c := redCenterReal k m
    Fintype.card (State3SAT k m) = 2 * numPairs k m ∧
    Fintype.card (Fin 2) = 2 ∧
    (1 ≤ m → EveryVarOccurs Φ →
      k ≤ 3 * m ∧ numPairs k m ≤ 6 * m ∧ dim3SAT k m ≤ 4 * m + 2) ∧
    (∀ s a s', Mq.P s a s' = 1 / (2 * numPairs k m : ℚ)) ∧
    (∀ s, Mq.μ s = 1 / (2 * numPairs k m : ℚ)) ∧
    (∀ s a i, ∃ num : ℤ,
      Mq.φ s a i = (num : ℚ) / (β.den : ℚ) ∧
      |num| ≤ 3 * (β.den : ℤ) ∧
      (DistinctVarsFormula Φ → |num| ≤ (β.den : ℤ))) ∧
    (β = 0 → DistinctVarsFormula Φ →
      ∀ s a i, Mq.φ s a i = -1 ∨ Mq.φ s a i = 0 ∨ Mq.φ s a i = 1) ∧
    (∀ θ : Fin (dim3SAT k m) → ℝ, spanSeminorm M θ = 0 ↔ θ = 0) ∧
    (∀ θ : Fin (dim3SAT k m) → ℝ,
      θ ∈ CompatibleCone M (redExpert k m) ↔ ∀ p : PairIdx k m, |gFunc Φ p θ| ≤ θ idxZ) ∧
    spanSeminorm M c = 1 ∧
    c ∈ interior (CompatibleCone M (redExpert k m)) ∧
    (∀ (s : State3SAT k m) (a : Fin 2), a ≠ redExpert k m s →
      M.reward c s a + M.β * ∑ s' : State3SAT k m, M.P s a s' * V_det M c (redExpert k m) s' <
        V_det M c (redExpert k m) s) ∧
    (∀ θ ∈ CompatibleCone M (redExpert k m), spanSeminorm M θ = θ idxZ) ∧
    (∀ θ ∈ NormalizedCompatible M (redExpert k m),
      spanSeminorm M (θ - c) =
        (1 / (numPairs k m : ℝ)) * ∑ p : PairIdx k m, |gFunc Φ p θ| ∧
      spanSeminorm M (θ - c) =
        1 - (1 / (numPairs k m : ℝ)) * ∑ p : PairIdx k m, (1 - |gFunc Φ p θ|) ∧
      spanSeminorm M (θ - c) ≤ 1)

theorem checkedReductionStructureAndPromise : reductionStructureAndPromise := by
  intro k m Φ β hβ0 hβ1
  have hmag := reduction_magnitude_bounds Φ β hβ0 hβ1
  have hc2 := claim2_center_properties Φ β hβ0 hβ1
  have hc3 := claim3_normalization_and_distance Φ β hβ0 hβ1
  refine ⟨hmag.1, hmag.2.1, ?_, hmag.2.2.1, hmag.2.2.2.1, hmag.2.2.2.2.1, hmag.2.2.2.2.2,
    claim1_genuine_norm Φ β hβ0 hβ1, claim2_compatibleCone_iff Φ β hβ0 hβ1,
    hc2.1, hc2.2.2.1, hc2.2.2.2, hc3.1, hc3.2.2⟩
  intro hm hocc
  have hk := everyVarOccurs_le_three_mul Φ hocc
  exact ⟨hk, numPairs_le_six_mul hm hk, dim3SAT_le_four_mul_add_two hk⟩

-- Target 3: Theorem 1 Completeness, Soundness, Sharp Promise Gaps (1 - 2/(3N) and 1 - 2/N),
-- and Exact Karp-Reduction Equivalence across all rational discount factors beta in [0, 1).
def reduction3SATCompletenessAndGap : Prop :=
  ∀ (k m : ℕ) (Φ : Formula3SAT k m) (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1),
    let I := redInstance Φ β hβ0 hβ1
    (Satisfiable Φ →
      (∃ θ ∈ NormalizedCompatible I.M.toFiniteMDP I.π,
        spanSeminorm I.M.toFiniteMDP (θ - I.cReal) = 1) ∧
      IsGreatest ((fun θ => spanSeminorm I.M.toFiniteMDP (θ - I.cReal)) ''
        NormalizedCompatible I.M.toFiniteMDP I.π) 1 ∧
      I.score = 1) ∧
    (¬ Satisfiable Φ →
      (∀ θ ∈ NormalizedCompatible I.M.toFiniteMDP I.π,
        spanSeminorm I.M.toFiniteMDP (θ - I.cReal) ≤ 1 - 2 / (3 * (numPairs k m : ℝ))) ∧
      I.score ≤ 1 - 2 / (3 * (numPairs k m : ℝ)) ∧
      I.score < 1) ∧
    (DistinctVarsFormula Φ → ¬ Satisfiable Φ →
      (∀ θ ∈ NormalizedCompatible I.M.toFiniteMDP I.π,
        spanSeminorm I.M.toFiniteMDP (θ - I.cReal) ≤ 1 - 2 / (numPairs k m : ℝ)) ∧
      I.score ≤ 1 - 2 / (numPairs k m : ℝ) ∧
      I.score < 1) ∧
    (Satisfiable Φ ↔ I.score ≥ (I.b : ℝ)) ∧
    (Satisfiable Φ ↔ I.score > 1 - 1 / (3 * (numPairs k m : ℝ)))

theorem checkedReduction3SATCompletenessAndGap : reduction3SATCompletenessAndGap := by
  intro k m Φ β hβ0 hβ1
  have hkarp := theorem1_karp_equivalence Φ β hβ0 hβ1
  exact ⟨theorem1_completeness Φ β hβ0 hβ1,
    theorem1_soundness_general Φ β hβ0 hβ1,
    theorem1_soundness_distinct Φ β hβ0 hβ1,
    hkarp.1, hkarp.2⟩

-- Target 4: Theorem 2 (Rational Attainment in [0, 2] cap Q, Exact Policy-Triple LP Decomposition
-- with Real and Rational Witnesses, Polynomial LP Dimensions, and Remark 5 Policy-Triple Count).
def attainmentAndNPDecomposition : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
      [Nonempty S] [Nonempty A] (d : ℕ) (I : PromisedFCSInstance S A d),
    (∃ (θStar : Fin d → ℚ) (sQ : ℚ),
      (fun j => (θStar j : ℝ)) ∈ NormalizedCompatible I.M.toFiniteMDP I.π ∧
      IsGreatest ((fun θ => spanSeminorm I.M.toFiniteMDP (θ - I.cReal)) ''
        NormalizedCompatible I.M.toFiniteMDP I.π) (sQ : ℝ) ∧
      spanSeminorm I.M.toFiniteMDP ((fun j => (θStar j : ℝ)) - I.cReal) = (sQ : ℝ) ∧
      I.score = (sQ : ℝ) ∧
      0 ≤ sQ ∧ sQ ≤ 2) ∧
    (I.score ≥ (I.b : ℝ) ↔
      ∃ (σ₀ σP σM : S → A) (x : LPPointR S d),
        SatisfiesLPb I.M.toFiniteMDP I.π I.cReal (I.b : ℝ) σ₀ σP σM x) ∧
    (I.score ≥ (I.b : ℝ) ↔
      ∃ (σ₀ σP σM : S → A) (x : LPPointQ S d),
        SatisfiesLPbRat I.M I.π I.c I.b σ₀ σP σM x) ∧
    lpNumVars S d = 2 * d + 4 * Fintype.card S ∧
    lpNumLogicalConstraints S A d =
      d + 4 * Fintype.card S + 2 * Fintype.card S * Fintype.card A + 2 ∧
    Fintype.card ((S → A) × (S → A) × (S → A)) = Fintype.card A ^ (3 * Fintype.card S)

theorem checkedAttainmentAndNPDecomposition : attainmentAndNPDecomposition := by
  intro S A _ _ _ _ _ _ d I
  have h2 := theorem2_attainment_rationality_and_np I
  exact ⟨h2.1, h2.2.1, h2.2.2, rfl, rfl, card_policy_triples S A⟩

-- Target 5: Corollary 4 (No FPTAS and No PTAS via 3SAT(5) Constant-Gap Bound 1 - eps_0 / 30
-- and Strict Additive/Multiplicative Separation < delta_0 / 2) and Master Resolution Bundle.
def inapproximabilityAndMainResolution : Prop :=
  (∀ (k m B : ℕ), 1 ≤ B →
    ∀ (Φ : Formula3SAT k m) (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1),
      DistinctVarsFormula Φ → BoundedOccurrence B Φ →
      ∀ θ ∈ NormalizedCompatible (redMDP Φ β hβ0 hβ1) (redExpert k m),
        let V := Finset.univ.filter (fun r : Fin m => ¬ satClause (roundedAssignment θ) (Φ r))
        spanSeminorm (redMDP Φ β hβ0 hβ1) (θ - redCenterReal k m) ≤
          1 - (V.card : ℝ) / ((B : ℝ) * (numPairs k m : ℝ))) ∧
  (∀ (k m : ℕ), 1 ≤ m →
    ∀ (Φ : Formula3SAT k m) (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1),
      EveryVarOccurs Φ → DistinctVarsFormula Φ → BoundedOccurrence 5 Φ →
      ∀ (ε₀ : ℝ), 0 < ε₀ →
        (∀ α : Assignment k,
          ε₀ * (m : ℝ) ≤
            ((Finset.univ.filter (fun r : Fin m => ¬ satClause α (Φ r))).card : ℝ)) →
        (redInstance Φ β hβ0 hβ1).score ≤ 1 - ε₀ / 30) ∧
  (∀ (δ s shat : ℝ), 0 < δ →
    ((|shat - s| < δ / 2) →
      (s = 1 → 1 - δ / 2 < shat) ∧
      (s ≤ 1 - δ → shat < 1 - δ / 2)) ∧
    ((∃ ε : ℝ, 0 ≤ ε ∧ ε < δ / 2 ∧ (1 - ε) * s ≤ shat ∧ shat ≤ (1 + ε) * s) →
      (s = 1 → 1 - δ / 2 < shat) ∧
      (0 ≤ s → s ≤ 1 - δ → shat < 1 - δ / 2))) ∧
  reduction3SATCompletenessAndGap ∧
  attainmentAndNPDecomposition

theorem checkedInapproximabilityAndMainResolution : inapproximabilityAndMainResolution := by
  refine ⟨?_, ?_, ?_, checkedReduction3SATCompletenessAndGap, checkedAttainmentAndNPDecomposition⟩
  · intro k m B hB Φ β hβ0 hβ1 hdist hbdd θ hθ
    exact boundedOccurrence_violation_bound hB Φ β hβ0 hβ1 hdist hbdd θ hθ
  · intro k m hm Φ β hβ0 hβ1 hocc hdist hbdd ε₀ hε0 hgap
    exact corollary4_3SAT5_constant_gap hm Φ β hβ0 hβ1 hocc hdist hbdd hε0 hgap
  · intro δ s shat hδ0
    exact strict_approx_separation hδ0

end

end Certificate

end FrontierRL.FarthestReward562

-- Public target comparisons and axiom reports.
example : FrontierRL.FarthestReward562.Certificate.mdpBellmanAndRankOne := FrontierRL.FarthestReward562.Certificate.checkedMDPBellmanAndRankOne
#print axioms FrontierRL.FarthestReward562.Certificate.checkedMDPBellmanAndRankOne
example : FrontierRL.FarthestReward562.Certificate.reductionStructureAndPromise := FrontierRL.FarthestReward562.Certificate.checkedReductionStructureAndPromise
#print axioms FrontierRL.FarthestReward562.Certificate.checkedReductionStructureAndPromise
example : FrontierRL.FarthestReward562.Certificate.reduction3SATCompletenessAndGap := FrontierRL.FarthestReward562.Certificate.checkedReduction3SATCompletenessAndGap
#print axioms FrontierRL.FarthestReward562.Certificate.checkedReduction3SATCompletenessAndGap
example : FrontierRL.FarthestReward562.Certificate.attainmentAndNPDecomposition := FrontierRL.FarthestReward562.Certificate.checkedAttainmentAndNPDecomposition
#print axioms FrontierRL.FarthestReward562.Certificate.checkedAttainmentAndNPDecomposition
example : FrontierRL.FarthestReward562.Certificate.inapproximabilityAndMainResolution := FrontierRL.FarthestReward562.Certificate.checkedInapproximabilityAndMainResolution
#print axioms FrontierRL.FarthestReward562.Certificate.checkedInapproximabilityAndMainResolution

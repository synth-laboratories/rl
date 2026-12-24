-- FrontierRL FRL-123: Disproof of First-Visit Monte Carlo Control Convergence at High Discounts.
-- Formalization of Theorem 1 and Lemmas 1-10 in Lean 4.24.0 + Mathlib.

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Log

set_option autoImplicit false

noncomputable section

namespace FrontierRL.MonteCarloControl123
-- ============================================================================
-- Stage S01_MDP
-- ============================================================================
section Stage_S01_MDP

-- Section 1: Explicit 3-state counterexample MDP M (Section 2.1 of draft)

inductive State : Type
  | s
  | g
  | perp
  deriving DecidableEq

instance : Nonempty State := ⟨.s⟩

def State.equivFin3 : State ≃ Fin 3 where
  toFun
    | .s => 0
    | .g => 1
    | .perp => 2
  invFun
    | ⟨0, _⟩ => .s
    | ⟨1, _⟩ => .g
    | ⟨2, _⟩ => .perp
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype State := Fintype.ofEquiv (Fin 3) State.equivFin3.symm

lemma State.sum_univ (f : State → ℝ) :
    (∑ x : State, f x) = f .s + f .g + f .perp := by
  rw [Fintype.sum_equiv State.equivFin3 f (fun i => f (State.equivFin3.symm i)) (fun x => by simp)]
  simp [Fin.sum_univ_three, State.equivFin3, add_assoc]

abbrev Action : State → Type
  | .s => Fin 21
  | .g => Fin 2
  | .perp => Fin 1

instance (x : State) : Fintype (Action x) := by
  cases x <;> infer_instance

instance (x : State) : DecidableEq (Action x) := by
  cases x <;> infer_instance

instance (x : State) : Nonempty (Action x) := by
  cases x <;> exact ⟨0⟩

abbrev SA : Type := Sigma Action

instance : Nonempty SA := ⟨⟨.s, 0⟩⟩

-- Exact rational parameters of the counterexample MDP
def gamma : ℝ := 99 / 100
def qProb : ℝ := 999 / 1000
def K_sub : ℕ := 20
def r_g : ℝ := 1
def r_e : ℝ := 5
def r_0 : ℝ := -35
def eta : ℝ := 1 / 1000
def theta : ℝ := 3 / 5
def mu_s : ℝ := 1 / 10000
def mu_g : ℝ := 9998 / 10000
def mu_perp : ℝ := 1 / 10000

def mu0 : State → ℝ
  | .s => mu_s
  | .g => mu_g
  | .perp => mu_perp

def h_sg : ℝ := mu_s + mu_g
def h_g_cr : ℝ := mu_g + qProb * mu_s
def q_s_star : ℝ := gamma * r_e
def R_max : ℝ := 35001 / 1000
def B_max : ℝ := R_max / (1 - gamma)
def V_max_g : ℝ := (r_g + eta) / (1 - gamma ^ 2)
def J_max : ℝ := (r_0 + eta + gamma * V_max_g) - q_s_star
def B_min_se : ℝ := -(r_0 + eta)
def B_max_Y_se : ℝ := q_s_star - (r_0 - eta)
def L_prefix : ℕ := 440
def C_sim : ℝ := 2 * gamma * B_max / (1 - gamma)

lemma gamma_mem : (1 / 2 : ℝ) ≤ gamma ∧ gamma < 1 := by
  norm_num [gamma]

lemma gamma_pos : 0 < gamma := by
  norm_num [gamma]

lemma theta_mem : (0 : ℝ) < theta ∧ theta ≤ 1 := by
  norm_num [theta]

lemma mu0_pos (x : State) : 0 < mu0 x := by
  cases x <;> norm_num [mu0, mu_s, mu_g, mu_perp]

lemma mu0_sum : ∑ x : State, mu0 x = 1 := by
  rw [State.sum_univ]
  norm_num [mu0, mu_s, mu_g, mu_perp]

lemma B_max_val : B_max = 35001 / 10 := by
  norm_num [B_max, R_max, gamma]

lemma V_max_g_val : V_max_g = 10010 / 199 := by
  norm_num [V_max_g, r_g, eta, gamma]

lemma q_s_star_val : q_s_star = 99 / 20 := by
  norm_num [q_s_star, gamma, r_e]

lemma h_sg_val : h_sg = 9999 / 10000 := by
  norm_num [h_sg, mu_s, mu_g]

lemma h_g_cr_val : h_g_cr = 9998999 / 10000000 := by
  norm_num [h_g_cr, mu_g, qProb, mu_s]

lemma C_sim_val : C_sim = 6930198 / 10 := by
  norm_num [C_sim, gamma, B_max, R_max]

lemma J_max_add_one_lt_B_min_se : J_max + 1 < B_min_se := by
  norm_num [J_max, B_min_se, r_0, eta, gamma, V_max_g, r_g, q_s_star, r_e]

-- Transition kernel P(y | x, a)
def transProb : (x : State) → Action x → State → ℝ
  | .s, a, y =>
      if a = 0 then (if y = .g then 1 else 0)
      else (if y = .g then qProb else if y = .perp then 1 - qProb else 0)
  | .g, a, y =>
      if a = 0 then (if y = .s then 1 else 0)
      else (if y = .perp then 1 else 0)
  | .perp, _, y =>
      if y = .perp then 1 else 0

lemma transProb_nonneg (x : State) (a : Action x) (y : State) : 0 ≤ transProb x a y := by
  cases x with
  | s =>
    simp only [transProb]
    split_ifs <;> norm_num [qProb]
  | g =>
    simp only [transProb]
    split_ifs <;> norm_num
  | perp =>
    simp only [transProb]
    split_ifs <;> norm_num

lemma transProb_sum (x : State) (a : Action x) : ∑ y : State, transProb x a y = 1 := by
  rw [State.sum_univ]
  cases x with
  | s =>
    by_cases ha : a = 0 <;> simp [transProb, ha]
  | g =>
    by_cases ha : a = 0 <;> simp [transProb, ha]
  | perp =>
    simp [transProb]

-- Mean immediate reward bar r(x, a)
def meanReward : (x : State) → Action x → ℝ
  | .s, a => if a = 0 then 0 else r_0
  | .g, a => if a = 0 then r_g else r_e
  | .perp, _ => 0

lemma abs_meanReward_le (x : State) (a : Action x) : |meanReward x a| ≤ R_max := by
  cases x with
  | s =>
    by_cases ha : a = 0 <;> simp [meanReward, ha] <;> norm_num [r_0, R_max]
  | g =>
    by_cases ha : a = 0 <;> simp [meanReward, ha] <;> norm_num [r_g, r_e, R_max]
  | perp =>
    norm_num [meanReward, R_max]

-- Realized step reward given noise in [-eta, eta]
def realizedReward (x : State) (a : Action x) (noise : ℝ) : ℝ :=
  match x with
  | .s => if a = 0 then 0 else r_0 + noise
  | .g => if a = 0 then r_g + noise else r_e
  | .perp => 0

lemma abs_realizedReward_le (x : State) (a : Action x) {noise : ℝ} (hnoise : |noise| ≤ eta) :
    |realizedReward x a noise| ≤ R_max := by
  have h1 : -eta ≤ noise ∧ noise ≤ eta := abs_le.mp hnoise
  cases x with
  | s =>
    by_cases ha : a = 0
    · simp only [realizedReward, ha, ↓reduceIte]; norm_num [R_max]
    · simp only [realizedReward, ha, ↓reduceIte]
      rw [abs_le]
      unfold r_0 eta R_max at *
      constructor <;> linarith
  | g =>
    by_cases ha : a = 0
    · simp only [realizedReward, ha, ↓reduceIte]
      rw [abs_le]
      unfold r_g eta R_max at *
      constructor <;> linarith
    · simp only [realizedReward, ha, ↓reduceIte]; norm_num [r_e, R_max]
  | perp =>
    norm_num [realizedReward, R_max]

-- Stationary randomized policy and Bellman evaluation operator
abbrev Policy : Type := (x : State) → Action x → ℝ

def IsStochasticPolicy (π : Policy) : Prop :=
  (∀ x a, 0 ≤ π x a) ∧ (∀ x, ∑ a : Action x, π x a = 1)

def supNorm (u v : State → ℝ) : ℝ :=
  max |u .s - v .s| (max |u .g - v .g| |u .perp - v .perp|)

lemma supNorm_nonneg (u v : State → ℝ) : 0 ≤ supNorm u v := by
  unfold supNorm
  exact le_trans (abs_nonneg _) (le_max_left _ _)

lemma abs_sub_le_supNorm (u v : State → ℝ) (x : State) : |u x - v x| ≤ supNorm u v := by
  unfold supNorm
  cases x
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

lemma supNorm_le_iff {u v : State → ℝ} {c : ℝ} :
    supNorm u v ≤ c ↔ ∀ x : State, |u x - v x| ≤ c := by
  constructor
  · intro h x; exact le_trans (abs_sub_le_supNorm u v x) h
  · intro h
    unfold supNorm
    exact max_le (h .s) (max_le (h .g) (h .perp))

lemma supNorm_eq_finset_sup (u v : State → ℝ) :
    supNorm u v = Finset.univ.sup' Finset.univ_nonempty (fun x : State => |u x - v x|) := by
  apply le_antisymm
  · rw [supNorm_le_iff]
    intro x
    exact Finset.le_sup' (fun y : State => |u y - v y|) (Finset.mem_univ x)
  · exact Finset.sup'_le _ _ (fun x _ => abs_sub_le_supNorm u v x)

lemma supNorm_eq_zero_iff (u v : State → ℝ) : supNorm u v = 0 ↔ u = v := by
  constructor
  · intro h
    funext x
    have hx : |u x - v x| ≤ 0 := by simpa [h] using abs_sub_le_supNorm u v x
    linarith [abs_nonpos_iff.mp hx]
  · rintro rfl
    apply le_antisymm _ (supNorm_nonneg _ _)
    rw [supNorm_le_iff]
    intro x; simp

lemma supNorm_triangle (u v w : State → ℝ) :
    supNorm u w ≤ supNorm u v + supNorm v w := by
  rw [supNorm_le_iff]
  intro x
  have h1 := abs_sub_le_supNorm u v x
  have h2 := abs_sub_le_supNorm v w x
  have h3 : |u x - w x| ≤ |u x - v x| + |v x - w x| := abs_sub_le (u x) (v x) (w x)
  linarith

def supNormSA (u v : SA → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : SA => |u p - v p|)

lemma abs_sub_le_supNormSA (u v : SA → ℝ) (p : SA) : |u p - v p| ≤ supNormSA u v := by
  unfold supNormSA
  exact Finset.le_sup' (fun q : SA => |u q - v q|) (Finset.mem_univ p)

lemma supNormSA_le_iff {u v : SA → ℝ} {c : ℝ} :
    supNormSA u v ≤ c ↔ ∀ p : SA, |u p - v p| ≤ c := by
  constructor
  · intro h p; exact le_trans (abs_sub_le_supNormSA u v p) h
  · intro h
    unfold supNormSA
    exact Finset.sup'_le _ _ (fun p _ => h p)

-- Bellman operator T^pi
def bellmanOp (π : Policy) (v : State → ℝ) (x : State) : ℝ :=
  ∑ a : Action x, π x a * (meanReward x a + gamma * ∑ y : State, transProb x a y * v y)

lemma bellmanOp_contraction {π : Policy} (hπ : IsStochasticPolicy π) (u v : State → ℝ) :
    supNorm (bellmanOp π u) (bellmanOp π v) ≤ gamma * supNorm u v := by
  rw [supNorm_le_iff]
  intro x
  have hdiff :
      bellmanOp π u x - bellmanOp π v x =
      ∑ a : Action x, π x a * (gamma * ∑ y : State, transProb x a y * (u y - v y)) := by
    unfold bellmanOp
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinner :
        (∑ y : State, transProb x a y * u y) - (∑ y : State, transProb x a y * v y) =
        ∑ y : State, transProb x a y * (u y - v y) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    calc
      π x a * (meanReward x a + gamma * ∑ y, transProb x a y * u y) -
          π x a * (meanReward x a + gamma * ∑ y, transProb x a y * v y)
        = π x a * (gamma * ((∑ y, transProb x a y * u y) - (∑ y, transProb x a y * v y))) := by ring
      _ = π x a * (gamma * ∑ y, transProb x a y * (u y - v y)) := by rw [hinner]
  rw [hdiff]
  calc
    |∑ a : Action x, π x a * (gamma * ∑ y : State, transProb x a y * (u y - v y))|
      ≤ ∑ a : Action x, |π x a * (gamma * ∑ y : State, transProb x a y * (u y - v y))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Action x, π x a * (gamma * supNorm u v) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hπ.1 x a), abs_of_nonneg (le_of_lt gamma_pos)]
        refine mul_le_mul_of_nonneg_left ?_ (hπ.1 x a)
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt gamma_pos)
        calc
          |∑ y : State, transProb x a y * (u y - v y)|
            ≤ ∑ y : State, |transProb x a y * (u y - v y)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ y : State, transProb x a y * supNorm u v := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [abs_mul, abs_of_nonneg (transProb_nonneg x a y)]
              exact mul_le_mul_of_nonneg_left (abs_sub_le_supNorm u v y) (transProb_nonneg x a y)
          _ = (∑ y : State, transProb x a y) * supNorm u v := by rw [Finset.sum_mul]
          _ = supNorm u v := by rw [transProb_sum, one_mul]
    _ = (∑ a : Action x, π x a) * (gamma * supNorm u v) := by rw [Finset.sum_mul]
    _ = gamma * supNorm u v := by rw [hπ.2 x, one_mul]

lemma bellmanOp_fixedPoint_unique {π : Policy} (hπ : IsStochasticPolicy π)
    {u v : State → ℝ} (hu : bellmanOp π u = u) (hv : bellmanOp π v = v) :
    u = v := by
  have h1 : supNorm u v ≤ gamma * supNorm u v := by
    simpa [hu, hv] using bellmanOp_contraction hπ u v
  have h2 : (1 - gamma) * supNorm u v ≤ 0 := by linarith
  have h3 : 0 < 1 - gamma := by linarith [gamma_mem.2]
  have h4 : supNorm u v ≤ 0 := nonpos_of_mul_nonpos_right h2 h3
  exact (supNorm_eq_zero_iff u v).mp (le_antisymm h4 (supNorm_nonneg u v))

-- Exact closed-form 2-state solution V^pi and Q^pi for any stochastic policy pi
def policySubMass (π : Policy) : ℝ :=
  ∑ a : Action .s, if a = 0 then 0 else π .s a

def policyPsg (π : Policy) : ℝ :=
  π .s 0 + policySubMass π * qProb

def policyPgs (π : Policy) : ℝ :=
  π .g 0

def policyRs (π : Policy) : ℝ :=
  policySubMass π * r_0

def policyRg (π : Policy) : ℝ :=
  π .g 0 * r_g + π .g 1 * r_e

lemma policySubMass_add_zero {π : Policy} (hπ : IsStochasticPolicy π) :
    π .s 0 + policySubMass π = 1 := by
  unfold policySubMass
  have hsplit : (∑ a : Action .s, π .s a) = π .s 0 + ∑ a : Action .s, if a = 0 then 0 else π .s a := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Action .s))]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext a
    simp [Finset.mem_erase]
  linarith [hπ.2 .s]

lemma policySubMass_nonneg {π : Policy} (hπ : IsStochasticPolicy π) :
    0 ≤ policySubMass π := by
  unfold policySubMass
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs
  · exact le_rfl
  · exact hπ.1 .s a

lemma policyPsg_mem {π : Policy} (hπ : IsStochasticPolicy π) :
    0 ≤ policyPsg π ∧ policyPsg π ≤ 1 := by
  have h0 := hπ.1 .s 0
  have hsub := policySubMass_nonneg hπ
  have hsum := policySubMass_add_zero hπ
  unfold policyPsg
  constructor
  · have hq : 0 ≤ qProb := by norm_num [qProb]
    nlinarith
  · have hq : qProb ≤ 1 := by norm_num [qProb]
    nlinarith

lemma policyPgs_mem {π : Policy} (hπ : IsStochasticPolicy π) :
    0 ≤ policyPgs π ∧ policyPgs π ≤ 1 := by
  unfold policyPgs
  have hsum : π .g 0 + π .g 1 = 1 := by
    have := hπ.2 .g
    simpa [Fin.sum_univ_two] using this
  constructor
  · exact hπ.1 .g 0
  · linarith [hπ.1 .g 1]

lemma denom_bellman_pos {π : Policy} (hπ : IsStochasticPolicy π) :
    0 < 1 - gamma ^ 2 * policyPsg π * policyPgs π := by
  have hsg := policyPsg_mem hπ
  have hgs := policyPgs_mem hπ
  have hprod : policyPsg π * policyPgs π ≤ 1 := by nlinarith
  have hg2 : gamma ^ 2 < 1 := by norm_num [gamma]
  have hg2_nn : 0 ≤ gamma ^ 2 := sq_nonneg _
  nlinarith

def V_bellman (π : Policy) : State → ℝ
  | .s => (policyRs π + gamma * policyPsg π * policyRg π) /
      (1 - gamma ^ 2 * policyPsg π * policyPgs π)
  | .g => (policyRg π + gamma * policyPgs π * policyRs π) /
      (1 - gamma ^ 2 * policyPsg π * policyPgs π)
  | .perp => 0

def Q_bellman (π : Policy) (p : SA) : ℝ :=
  meanReward p.1 p.2 + gamma * ∑ y : State, transProb p.1 p.2 y * V_bellman π y

lemma bellmanOp_V_bellman {π : Policy} (hπ : IsStochasticPolicy π) :
    bellmanOp π (V_bellman π) = V_bellman π := by
  have hden : 1 - gamma ^ 2 * policyPsg π * policyPgs π ≠ 0 :=
    ne_of_gt (denom_bellman_pos hπ)
  funext x
  cases x with
  | perp =>
    unfold bellmanOp
    rw [Fin.sum_univ_one]
    simp [meanReward, transProb, V_bellman]
  | g =>
    unfold bellmanOp
    rw [Fin.sum_univ_two]
    simp [meanReward, transProb, V_bellman]
    unfold policyRg policyPgs at *
    have hden' : 1 - π .g 0 * gamma ^ 2 * policyPsg π ≠ 0 := by
      convert hden using 1; ring
    field_simp [hden']
    ring
  | s =>
    unfold bellmanOp
    have hstep :
        ∑ a : Action .s, π .s a *
          (meanReward .s a + gamma * ∑ y : State, transProb .s a y * V_bellman π y) =
        policyRs π + gamma * policyPsg π * V_bellman π .g := by
      have hterm : ∀ a : Action .s,
          π .s a * (meanReward .s a + gamma * ∑ y : State, transProb .s a y * V_bellman π y) =
          (if a = 0 then 0 else π .s a) * r_0 +
          gamma * (if a = 0 then π .s a else (if a = 0 then 0 else π .s a) * qProb) * V_bellman π .g := by
        intro a
        by_cases ha : a = 0
        · subst ha
          simp [meanReward, transProb, V_bellman]
          ring
        · simp [ha, State.sum_univ, meanReward, transProb, V_bellman]
          ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : (∑ a : Action .s, (if a = 0 then 0 else π .s a) * r_0) = policyRs π := by
        rw [← Finset.sum_mul]; rfl
      have h2 :
          (∑ a : Action .s,
            gamma * (if a = 0 then π .s a else (if a = 0 then 0 else π .s a) * qProb) *
              V_bellman π .g) =
          gamma * policyPsg π * V_bellman π .g := by
        have h2a :
            (∑ a : Action .s,
              gamma * (if a = 0 then π .s a else (if a = 0 then 0 else π .s a) * qProb) *
                V_bellman π .g) =
            gamma * (∑ a : Action .s,
              if a = 0 then π .s a else (if a = 0 then 0 else π .s a) * qProb) *
              V_bellman π .g := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [h2a]
        congr 2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Action .s))]
        simp only [↓reduceIte]
        unfold policyPsg policySubMass
        congr 1
        rw [Finset.sum_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Action .s))]
        simp only [↓reduceIte, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hne : a ≠ 0 := (Finset.mem_erase.mp ha).1
        simp [hne]
      rw [h1, h2]
    rw [hstep]
    simp only [V_bellman]
    field_simp [hden]
    ring

lemma abs_V_bellman_le_B_max {π : Policy} (hπ : IsStochasticPolicy π) (x : State) :
    |V_bellman π x| ≤ B_max := by
  have h1 : supNorm (V_bellman π) (fun _ => 0) ≤ R_max + gamma * supNorm (V_bellman π) (fun _ => 0) := by
    have htri := supNorm_triangle (bellmanOp π (V_bellman π)) (bellmanOp π (fun _ => 0)) (fun _ => 0)
    have hc := bellmanOp_contraction hπ (V_bellman π) (fun _ => 0)
    rw [bellmanOp_V_bellman hπ] at htri hc
    have h0 : supNorm (bellmanOp π (fun _ => 0)) (fun _ => 0) ≤ R_max := by
      rw [supNorm_le_iff]
      intro y
      simp only [sub_zero, bellmanOp, mul_zero, Finset.sum_const_zero, add_zero]
      calc
        |∑ a : Action y, π y a * meanReward y a|
          ≤ ∑ a : Action y, |π y a * meanReward y a| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Action y, π y a * R_max := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [abs_mul, abs_of_nonneg (hπ.1 y a)]
            exact mul_le_mul_of_nonneg_left (abs_meanReward_le y a) (hπ.1 y a)
        _ = R_max := by rw [← Finset.sum_mul, hπ.2 y, one_mul]
    linarith
  have h2 : supNorm (V_bellman π) (fun _ => 0) ≤ B_max := by
    unfold B_max
    rw [le_div_iff₀ (by linarith [gamma_mem.2])]
    linarith
  have hx := abs_sub_le_supNorm (V_bellman π) (fun _ => 0) x
  simpa using le_trans hx h2

lemma abs_Q_bellman_le_B_max {π : Policy} (hπ : IsStochasticPolicy π) (p : SA) :
    |Q_bellman π p| ≤ B_max := by
  unfold Q_bellman
  have hsum_bd : |∑ y : State, transProb p.1 p.2 y * V_bellman π y| ≤ B_max := by
    calc
      |∑ y : State, transProb p.1 p.2 y * V_bellman π y|
        ≤ ∑ y : State, |transProb p.1 p.2 y * V_bellman π y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : State, transProb p.1 p.2 y * B_max := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [abs_mul, abs_of_nonneg (transProb_nonneg p.1 p.2 y)]
          exact mul_le_mul_of_nonneg_left (abs_V_bellman_le_B_max hπ y)
            (transProb_nonneg p.1 p.2 y)
      _ = B_max := by rw [← Finset.sum_mul, transProb_sum, one_mul]
  calc
    |meanReward p.1 p.2 + gamma * ∑ y : State, transProb p.1 p.2 y * V_bellman π y|
      ≤ |meanReward p.1 p.2| + |gamma * ∑ y : State, transProb p.1 p.2 y * V_bellman π y| :=
        abs_add_le _ _
    _ ≤ R_max + gamma * B_max := by
        have h1 := abs_meanReward_le p.1 p.2
        have h2 : |gamma * ∑ y : State, transProb p.1 p.2 y * V_bellman π y| ≤ gamma * B_max := by
          rw [abs_mul, abs_of_nonneg (le_of_lt gamma_pos)]
          exact mul_le_mul_of_nonneg_left hsum_bd (le_of_lt gamma_pos)
        linarith
    _ = B_max := by
        unfold B_max
        have hg : 1 - gamma ≠ 0 := ne_of_gt (by linarith [gamma_mem.2])
        field_simp [hg]
        ring

-- Deterministic policies
def detPolicy (a_s : Action .s) (a_g : Action .g) : Policy
  | .s, a => if a = a_s then 1 else 0
  | .g, a => if a = a_g then 1 else 0
  | .perp, _ => 1

lemma isStochasticPolicy_detPolicy (a_s : Action .s) (a_g : Action .g) :
    IsStochasticPolicy (detPolicy a_s a_g) := by
  constructor
  · intro x a
    cases x <;> simp [detPolicy] <;> split_ifs <;> norm_num
  · intro x
    cases x with
    | s => simp [detPolicy]
    | g => simp [detPolicy]
    | perp => simp [detPolicy]

def pi_star : Policy := detPolicy 0 0
def pi_wait : Policy := detPolicy 0 1
def pi_crash (j0 : Action .s) : Policy := detPolicy j0 0
def pi_se (j0 : Action .s) : Policy := detPolicy j0 1

-- Lemma 1(1): Exact policy values and uniqueness of optimal policy pi* = (0, 0)
def V_star : State → ℝ := V_bellman pi_star
def V_wait : State → ℝ := V_bellman pi_wait
def V_cr_s : ℝ := (r_0 + gamma * qProb * r_g) / (1 - gamma ^ 2 * qProb)
def V_cr_g : ℝ := (r_g + gamma * r_0) / (1 - gamma ^ 2 * qProb)
def Q_star_sub : ℝ := r_0 + gamma * qProb * V_star .g
def Q_wait_g0 : ℝ := r_g + gamma ^ 2 * r_e
def Q_wait_sub : ℝ := r_0 + gamma * qProb * r_e

lemma policySubMass_detPolicy_zero (a_g : Action .g) :
    policySubMass (detPolicy 0 a_g) = 0 := by
  unfold policySubMass detPolicy
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : a = 0 <;> simp [ha]

lemma policySubMass_detPolicy_nonzero {j0 : Action .s} (hj0 : j0 ≠ 0) (a_g : Action .g) :
    policySubMass (detPolicy j0 a_g) = 1 := by
  unfold policySubMass detPolicy
  rw [Finset.sum_eq_single j0]
  · simp [hj0]
  · intro a _ ha
    by_cases ha0 : a = 0 <;> simp [ha0, ha]
  · intro h; exact absurd (Finset.mem_univ j0) h

lemma V_star_g_eq : V_star .g = 10000 / 199 := by
  unfold V_star V_bellman pi_star policyRg policyRs policyPsg policyPgs
  rw [policySubMass_detPolicy_zero]
  simp only [detPolicy, ↓reduceIte, one_ne_zero]
  norm_num [r_g, r_e, r_0, gamma, qProb]

lemma V_star_s_eq : V_star .s = 9900 / 199 := by
  unfold V_star V_bellman pi_star policyRg policyRs policyPsg policyPgs
  rw [policySubMass_detPolicy_zero]
  simp only [detPolicy, ↓reduceIte, one_ne_zero]
  norm_num [r_g, r_e, r_0, gamma, qProb]

lemma V_star_perp_eq : V_star .perp = 0 := rfl

lemma V_wait_g_eq : V_wait .g = r_e := by
  unfold V_wait V_bellman pi_wait policyRg policyRs policyPsg policyPgs
  rw [policySubMass_detPolicy_zero]
  simp only [detPolicy, ↓reduceIte, zero_ne_one]
  norm_num [r_g, r_e, r_0, gamma, qProb]

lemma V_wait_s_eq : V_wait .s = q_s_star := by
  unfold V_wait V_bellman pi_wait policyRg policyRs policyPsg policyPgs
  rw [policySubMass_detPolicy_zero]
  simp only [detPolicy, ↓reduceIte, zero_ne_one]
  norm_num [r_g, r_e, r_0, gamma, qProb, q_s_star]

lemma Q_star_g0_eq : Q_bellman pi_star ⟨.g, 0⟩ = V_star .g := by
  unfold Q_bellman
  simp [meanReward, transProb]
  change r_g + gamma * V_star .s = V_star .g
  rw [V_star_s_eq, V_star_g_eq]
  norm_num [r_g, gamma]

lemma Q_star_s0_eq : Q_bellman pi_star ⟨.s, 0⟩ = V_star .s := by
  unfold Q_bellman
  simp [meanReward, transProb]
  change gamma * V_star .g = V_star .s
  rw [V_star_s_eq, V_star_g_eq]
  norm_num [gamma]

lemma Q_star_sub_eq {j : Action .s} (hj : j ≠ 0) :
    Q_bellman pi_star ⟨.s, j⟩ = Q_star_sub := by
  unfold Q_bellman Q_star_sub
  simp [State.sum_univ, meanReward, transProb, hj, V_star, V_bellman]
  ring

lemma Q_wait_g0_eq : Q_bellman pi_wait ⟨.g, 0⟩ = Q_wait_g0 := by
  unfold Q_bellman Q_wait_g0
  simp [meanReward, transProb]
  change gamma * V_wait .s = gamma ^ 2 * r_e
  rw [V_wait_s_eq, q_s_star]
  ring

lemma Q_wait_sub_eq {j : Action .s} (hj : j ≠ 0) :
    Q_bellman pi_wait ⟨.s, j⟩ = Q_wait_sub := by
  unfold Q_bellman Q_wait_sub
  simp [State.sum_univ, meanReward, transProb, hj]
  have hp : V_bellman pi_wait .perp = 0 := rfl
  rw [hp, mul_zero, add_zero]
  change gamma * (qProb * V_wait .g) = gamma * qProb * r_e
  rw [V_wait_g_eq]; ring

lemma V_crash_s_eq {j0 : Action .s} (hj0 : j0 ≠ 0) :
    V_bellman (pi_crash j0) .s = V_cr_s := by
  unfold V_bellman pi_crash policyRg policyRs policyPsg policyPgs V_cr_s
  rw [policySubMass_detPolicy_nonzero hj0]
  have h0ne : (0 : Action .s) ≠ j0 := hj0.symm
  simp only [detPolicy, h0ne, ↓reduceIte, one_ne_zero, one_mul, zero_mul, zero_add, add_zero, mul_one]

lemma V_crash_g_eq {j0 : Action .s} (hj0 : j0 ≠ 0) :
    V_bellman (pi_crash j0) .g = V_cr_g := by
  unfold V_bellman pi_crash policyRg policyRs policyPsg policyPgs V_cr_g
  rw [policySubMass_detPolicy_nonzero hj0]
  have h0ne : (0 : Action .s) ≠ j0 := hj0.symm
  simp only [detPolicy, h0ne, ↓reduceIte, one_ne_zero, one_mul, zero_mul, zero_add, add_zero, mul_one]

lemma Q_crash_g0_eq {j0 : Action .s} (hj0 : j0 ≠ 0) :
    Q_bellman (pi_crash j0) ⟨.g, 0⟩ = V_cr_g := by
  unfold Q_bellman
  simp [meanReward, transProb]
  rw [V_crash_s_eq hj0]
  unfold V_cr_s V_cr_g
  have hden : 1 - gamma ^ 2 * qProb ≠ 0 := by norm_num [gamma, qProb]
  field_simp [hden]; ring

lemma Q_crash_sub_eq {j0 j : Action .s} (hj0 : j0 ≠ 0) (hj : j ≠ 0) :
    Q_bellman (pi_crash j0) ⟨.s, j⟩ = V_cr_s := by
  unfold Q_bellman
  simp [State.sum_univ, meanReward, transProb, hj]
  have hp : V_bellman (pi_crash j0) .perp = 0 := rfl
  rw [hp, mul_zero, add_zero, V_crash_g_eq hj0]
  unfold V_cr_s V_cr_g
  have hden : 1 - gamma ^ 2 * qProb ≠ 0 := by norm_num [gamma, qProb]
  field_simp [hden]; ring

lemma V_star_gap_wait : V_star .g - V_wait .g = 9005 / 199 := by
  rw [V_star_g_eq, V_wait_g_eq]
  norm_num [r_e]

-- Bellman optimality: V_star dominates every stationary stochastic policy pi
lemma bellmanOp_le_V_star {π : Policy} (hπ : IsStochasticPolicy π) (x : State) :
    bellmanOp π V_star x ≤ V_star x := by
  unfold bellmanOp
  have hbound : ∀ a : Action x,
      meanReward x a + gamma * ∑ y : State, transProb x a y * V_star y ≤ V_star x := by
    intro a
    cases x with
    | perp =>
      simp [meanReward, transProb, V_star_perp_eq]
    | g =>
      fin_cases a
      · simp [meanReward, transProb]
        rw [V_star_s_eq, V_star_g_eq]; norm_num [r_g, gamma]
      · simp [meanReward, transProb]
        rw [V_star_perp_eq, V_star_g_eq]; norm_num [r_e, gamma]
    | s =>
      by_cases ha : a = 0
      · subst ha
        simp [meanReward, transProb]
        rw [V_star_s_eq, V_star_g_eq]; norm_num [gamma]
      · simp [State.sum_univ, meanReward, transProb, ha]
        rw [V_star_perp_eq, V_star_s_eq, V_star_g_eq]; norm_num [r_0, gamma, qProb]
  calc
    ∑ a : Action x, π x a * (meanReward x a + gamma * ∑ y : State, transProb x a y * V_star y)
      ≤ ∑ a : Action x, π x a * V_star x :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hbound a) (hπ.1 x a)
    _ = V_star x := by rw [← Finset.sum_mul, hπ.2 x, one_mul]

lemma V_bellman_le_V_star {π : Policy} (hπ : IsStochasticPolicy π) (x : State) :
    V_bellman π x ≤ V_star x := by
  let M : ℝ := max 0 (max (V_bellman π .s - V_star .s)
    (max (V_bellman π .g - V_star .g) (V_bellman π .perp - V_star .perp)))
  have hM_nn : 0 ≤ M := le_max_left _ _
  have hM_ge : ∀ y : State, V_bellman π y - V_star y ≤ M := by
    intro y
    cases y
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hstep : ∀ y : State, V_bellman π y - V_star y ≤ gamma * M := by
    intro y
    have hfp : V_bellman π y = bellmanOp π (V_bellman π) y := (congrFun (bellmanOp_V_bellman hπ) y).symm
    have hopt := bellmanOp_le_V_star hπ y
    rw [hfp]
    calc
      bellmanOp π (V_bellman π) y - V_star y
        ≤ bellmanOp π (V_bellman π) y - bellmanOp π V_star y := by linarith
      _ = ∑ a : Action y, π y a * (gamma * ∑ z : State, transProb y a z * (V_bellman π z - V_star z)) := by
          unfold bellmanOp
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hi :
              (∑ z : State, transProb y a z * V_bellman π z) -
              (∑ z : State, transProb y a z * V_star z) =
              ∑ z : State, transProb y a z * (V_bellman π z - V_star z) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun z _ => by ring
          calc
            π y a * (meanReward y a + gamma * ∑ z, transProb y a z * V_bellman π z) -
                π y a * (meanReward y a + gamma * ∑ z, transProb y a z * V_star z)
              = π y a * (gamma * ((∑ z, transProb y a z * V_bellman π z) -
                  (∑ z, transProb y a z * V_star z))) := by ring
            _ = π y a * (gamma * ∑ z, transProb y a z * (V_bellman π z - V_star z)) := by rw [hi]
      _ ≤ ∑ a : Action y, π y a * (gamma * M) := by
          refine Finset.sum_le_sum fun a _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (hπ.1 y a)
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt gamma_pos)
          calc
            ∑ z : State, transProb y a z * (V_bellman π z - V_star z)
              ≤ ∑ z : State, transProb y a z * M :=
                Finset.sum_le_sum fun z _ =>
                  mul_le_mul_of_nonneg_left (hM_ge z) (transProb_nonneg y a z)
            _ = M := by rw [← Finset.sum_mul, transProb_sum, one_mul]
      _ = gamma * M := by rw [← Finset.sum_mul, hπ.2 y, one_mul]
  have hM_le : M ≤ gamma * M := by
    refine max_le ?_ (max_le (hstep .s) (max_le (hstep .g) (hstep .perp)))
    exact mul_nonneg (le_of_lt gamma_pos) hM_nn
  have hM0 : M ≤ 0 := by
    have : (1 - gamma) * M ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right this (by linarith [gamma_mem.2])
  linarith [hM_ge x]

-- Lemma 2: Simulation Lemma (perturbation of V^pi and Q^pi)
lemma simulation_lemma_V {π : Policy} (hπ : IsStochasticPolicy π)
    (a_s : Action .s) (a_g : Action .g) {eps_max : ℝ}
    (hs : 1 - π .s a_s ≤ eps_max) (hg : 1 - π .g a_g ≤ eps_max) :
    supNorm (V_bellman π) (V_bellman (detPolicy a_s a_g)) ≤
      (2 * B_max / (1 - gamma)) * eps_max := by
  let π_gr := detPolicy a_s a_g
  have hgr : IsStochasticPolicy π_gr := isStochasticPolicy_detPolicy a_s a_g
  have hstep : supNorm (bellmanOp π (V_bellman π_gr)) (bellmanOp π_gr (V_bellman π_gr)) ≤
      2 * B_max * eps_max := by
    rw [supNorm_le_iff]
    intro x
    let a_star : Action x := match x with | .s => a_s | .g => a_g | .perp => 0
    have hgr_eq : bellmanOp π_gr (V_bellman π_gr) x = Q_bellman π_gr ⟨x, a_star⟩ := by
      unfold bellmanOp Q_bellman
      cases x with
      | s =>
        simp [π_gr, detPolicy, a_star]
      | g =>
        simp [π_gr, detPolicy, a_star]
      | perp =>
        rw [Fin.sum_univ_one]
        simp [π_gr, detPolicy, a_star]
    have hpi_eq : bellmanOp π (V_bellman π_gr) x =
        ∑ a : Action x, π x a * Q_bellman π_gr ⟨x, a⟩ := rfl
    have hdiff :
        bellmanOp π (V_bellman π_gr) x - bellmanOp π_gr (V_bellman π_gr) x =
        ∑ a : Action x, π x a * (Q_bellman π_gr ⟨x, a⟩ - Q_bellman π_gr ⟨x, a_star⟩) := by
      rw [hpi_eq, hgr_eq]
      calc
        (∑ a : Action x, π x a * Q_bellman π_gr ⟨x, a⟩) - Q_bellman π_gr ⟨x, a_star⟩
          = (∑ a : Action x, π x a * Q_bellman π_gr ⟨x, a⟩) -
            (∑ a : Action x, π x a) * Q_bellman π_gr ⟨x, a_star⟩ := by rw [hπ.2 x, one_mul]
        _ = (∑ a : Action x, π x a * Q_bellman π_gr ⟨x, a⟩) -
            (∑ a : Action x, π x a * Q_bellman π_gr ⟨x, a_star⟩) := by rw [Finset.sum_mul]
        _ = ∑ a : Action x, π x a * (Q_bellman π_gr ⟨x, a⟩ - Q_bellman π_gr ⟨x, a_star⟩) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a _ => by ring
    rw [hdiff]
    have hmiss : 1 - π x a_star ≤ eps_max := by
      cases x with
      | s => exact hs
      | g => exact hg
      | perp =>
        have h1 : π .perp 0 = 1 := by simpa [Fin.sum_univ_one] using hπ.2 .perp
        have hnn : 0 ≤ eps_max := by
          have : π .s a_s ≤ 1 := by
            calc π .s a_s ≤ ∑ a : Action .s, π .s a :=
                  Finset.single_le_sum (fun a _ => hπ.1 .s a) (Finset.mem_univ a_s)
              _ = 1 := hπ.2 .s
          linarith
        linarith
    calc
      |∑ a : Action x, π x a * (Q_bellman π_gr ⟨x, a⟩ - Q_bellman π_gr ⟨x, a_star⟩)|
        ≤ ∑ a : Action x, |π x a * (Q_bellman π_gr ⟨x, a⟩ - Q_bellman π_gr ⟨x, a_star⟩)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Action x, (if a = a_star then 0 else π x a) * (2 * B_max) := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases ha : a = a_star
          · subst ha; simp
          · simp only [ha, ↓reduceIte]
            rw [abs_mul, abs_of_nonneg (hπ.1 x a)]
            refine mul_le_mul_of_nonneg_left ?_ (hπ.1 x a)
            have h1 := abs_Q_bellman_le_B_max hgr ⟨x, a⟩
            have h2 := abs_Q_bellman_le_B_max hgr ⟨x, a_star⟩
            linarith [abs_sub (Q_bellman π_gr ⟨x, a⟩) (Q_bellman π_gr ⟨x, a_star⟩)]
      _ = (∑ a : Action x, if a = a_star then 0 else π x a) * (2 * B_max) := by
          rw [← Finset.sum_mul]
      _ = (1 - π x a_star) * (2 * B_max) := by
          congr 1
          have hsum := hπ.2 x
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a_star)] at hsum
          have hfilt : (∑ a : Action x, if a = a_star then 0 else π x a) =
              ∑ a ∈ Finset.univ.erase a_star, π x a := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a_star)]
            simp only [↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun a ha => ?_
            simp [(Finset.mem_erase.mp ha).1]
          linarith
      _ ≤ eps_max * (2 * B_max) := by
          have hB : 0 ≤ 2 * B_max := by rw [B_max_val]; norm_num
          exact mul_le_mul_of_nonneg_right hmiss hB
      _ = 2 * B_max * eps_max := by ring
  have htri :
      supNorm (V_bellman π) (V_bellman π_gr) ≤
      gamma * supNorm (V_bellman π) (V_bellman π_gr) + 2 * B_max * eps_max := by
    have h1 := supNorm_triangle (bellmanOp π (V_bellman π))
      (bellmanOp π (V_bellman π_gr)) (bellmanOp π_gr (V_bellman π_gr))
    have h2 := bellmanOp_contraction hπ (V_bellman π) (V_bellman π_gr)
    rw [bellmanOp_V_bellman hπ] at h1 h2
    rw [bellmanOp_V_bellman hgr] at h1 hstep
    linarith
  have hg_pos : 0 < 1 - gamma := by linarith [gamma_mem.2]
  rw [div_mul_eq_mul_div, le_div_iff₀ hg_pos]
  linarith

lemma simulation_lemma_Q {π : Policy} (hπ : IsStochasticPolicy π)
    (a_s : Action .s) (a_g : Action .g) {eps_max : ℝ}
    (hs : 1 - π .s a_s ≤ eps_max) (hg : 1 - π .g a_g ≤ eps_max) (p : SA) :
    |Q_bellman π p - Q_bellman (detPolicy a_s a_g) p| ≤ C_sim * eps_max := by
  let π_gr := detPolicy a_s a_g
  have hV := simulation_lemma_V hπ a_s a_g hs hg
  have hdiff :
      Q_bellman π p - Q_bellman π_gr p =
      gamma * ∑ y : State, transProb p.1 p.2 y * (V_bellman π y - V_bellman π_gr y) := by
    unfold Q_bellman
    have hi :
        (∑ y : State, transProb p.1 p.2 y * V_bellman π y) -
        (∑ y : State, transProb p.1 p.2 y * V_bellman π_gr y) =
        ∑ y : State, transProb p.1 p.2 y * (V_bellman π y - V_bellman π_gr y) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    calc
      meanReward p.1 p.2 + gamma * ∑ y, transProb p.1 p.2 y * V_bellman π y -
          (meanReward p.1 p.2 + gamma * ∑ y, transProb p.1 p.2 y * V_bellman π_gr y)
        = gamma * ((∑ y, transProb p.1 p.2 y * V_bellman π y) -
            (∑ y, transProb p.1 p.2 y * V_bellman π_gr y)) := by ring
      _ = gamma * ∑ y, transProb p.1 p.2 y * (V_bellman π y - V_bellman π_gr y) := by rw [hi]
  rw [hdiff, abs_mul, abs_of_nonneg (le_of_lt gamma_pos)]
  have hinner :
      |∑ y : State, transProb p.1 p.2 y * (V_bellman π y - V_bellman π_gr y)| ≤
      supNorm (V_bellman π) (V_bellman π_gr) := by
    calc
      |∑ y : State, transProb p.1 p.2 y * (V_bellman π y - V_bellman π_gr y)|
        ≤ ∑ y : State, |transProb p.1 p.2 y * (V_bellman π y - V_bellman π_gr y)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : State, transProb p.1 p.2 y * supNorm (V_bellman π) (V_bellman π_gr) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [abs_mul, abs_of_nonneg (transProb_nonneg p.1 p.2 y)]
          exact mul_le_mul_of_nonneg_left (abs_sub_le_supNorm _ _ y)
            (transProb_nonneg p.1 p.2 y)
      _ = supNorm (V_bellman π) (V_bellman π_gr) := by
          rw [← Finset.sum_mul, transProb_sum, one_mul]
  calc
    gamma * |∑ y : State, transProb p.1 p.2 y * (V_bellman π y - V_bellman π_gr y)|
      ≤ gamma * supNorm (V_bellman π) (V_bellman π_gr) :=
        mul_le_mul_of_nonneg_left hinner (le_of_lt gamma_pos)
    _ ≤ gamma * ((2 * B_max / (1 - gamma)) * eps_max) :=
        mul_le_mul_of_nonneg_left hV (le_of_lt gamma_pos)
    _ = C_sim * eps_max := by unfold C_sim; ring

-- Lemma 1(2) & (3): Pathwise superharmonic return upper bounds and L = 440 prefix lower bounds
def ValidTransition (x : State) (a : Action x) (y : State) : Prop :=
  transProb x a y > 0

def superharmonicV : State → ℝ
  | .s => gamma * V_max_g
  | .g => V_max_g
  | .perp => 0

lemma superharmonicV_nonneg (x : State) : 0 ≤ superharmonicV x := by
  cases x with
  | s => rw [superharmonicV, V_max_g_val]; norm_num [gamma]
  | g => rw [superharmonicV, V_max_g_val]; norm_num
  | perp => simp [superharmonicV]

lemma superharmonic_step {x y : State} {a : Action x} {noise : ℝ}
    (ht : ValidTransition x a y) (hn : |noise| ≤ eta) :
    realizedReward x a noise + gamma * superharmonicV y ≤ superharmonicV x := by
  have h1 : -eta ≤ noise ∧ noise ≤ eta := abs_le.mp hn
  cases x with
  | s =>
    by_cases ha : a = 0
    · subst ha
      have hy : y = .g := by
        unfold ValidTransition transProb at ht
        by_contra hne
        simp [hne] at ht
      subst hy
      simp [realizedReward, superharmonicV]
    · simp only [realizedReward, ha, ↓reduceIte, superharmonicV]
      cases y with
      | s =>
        unfold ValidTransition transProb at ht
        simp [ha] at ht
      | g =>
        unfold r_0 eta gamma at *
        linarith
      | perp =>
        rw [V_max_g_val]
        unfold r_0 eta gamma at *
        linarith
  | g =>
    by_cases ha : a = 0
    · subst ha
      have hy : y = .s := by
        unfold ValidTransition transProb at ht
        by_contra hne
        simp [hne] at ht
      subst hy
      simp only [realizedReward, ↓reduceIte, superharmonicV]
      rw [V_max_g_val]
      unfold r_g eta gamma at *
      linarith
    · have hy : y = .perp := by
        unfold ValidTransition transProb at ht
        by_contra hne
        simp [ha, hne] at ht
      subst hy
      simp only [realizedReward, ha, ↓reduceIte, superharmonicV, mul_zero, add_zero]
      rw [V_max_g_val]
      norm_num [r_e]
  | perp =>
    have hy : y = .perp := by
      unfold ValidTransition transProb at ht
      by_contra hne
      simp [hne] at ht
    subst hy
    simp [realizedReward, superharmonicV]

lemma summable_discounted_bounded {R : ℕ → ℝ} (hR : ∀ m, |R m| ≤ R_max) :
    Summable (fun m : ℕ => gamma ^ m * R m) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ => R_max * gamma ^ m) ?_ ?_
  · exact (summable_geometric_of_lt_one (le_of_lt gamma_pos) gamma_mem.2).mul_left R_max
  · intro m
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (le_of_lt gamma_pos)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hR m) (pow_nonneg (le_of_lt gamma_pos) m)

lemma abs_tsum_discounted_le_B_max {R : ℕ → ℝ} (hR : ∀ m, |R m| ≤ R_max) :
    |∑' m : ℕ, gamma ^ m * R m| ≤ B_max := by
  have hgeom : Summable (fun m : ℕ => R_max * gamma ^ m) :=
    (summable_geometric_of_lt_one (le_of_lt gamma_pos) gamma_mem.2).mul_left R_max
  have hnorm_le : ∀ m : ℕ, ‖gamma ^ m * R m‖ ≤ R_max * gamma ^ m := by
    intro m
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (le_of_lt gamma_pos), mul_comm]
    exact mul_le_mul_of_nonneg_right (hR m) (pow_nonneg (le_of_lt gamma_pos) m)
  have hsum_norm : Summable (fun m : ℕ => ‖gamma ^ m * R m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hgeom
  calc
    |∑' m : ℕ, gamma ^ m * R m|
      ≤ ∑' m : ℕ, ‖gamma ^ m * R m‖ := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' m : ℕ, R_max * gamma ^ m :=
        hsum_norm.tsum_le_tsum hnorm_le hgeom
    _ = R_max * (1 - gamma)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt gamma_pos) gamma_mem.2]
    _ = B_max := by unfold B_max; ring

lemma pathwise_return_le_superharmonic {S : ℕ → State} {A : (m : ℕ) → Action (S m)}
    {noise : ℕ → ℝ}
    (ht : ∀ m, ValidTransition (S m) (A m) (S (m + 1)))
    (hn : ∀ m, |noise m| ≤ eta) :
    (∑' m : ℕ, gamma ^ m * realizedReward (S m) (A m) (noise m)) ≤ superharmonicV (S 0) := by
  have hR : ∀ m, |realizedReward (S m) (A m) (noise m)| ≤ R_max :=
    fun m => abs_realizedReward_le (S m) (A m) (hn m)
  have hsum := summable_discounted_bounded hR
  have hcancel : ∀ T : ℕ,
      (∑ m ∈ Finset.range T, (gamma ^ m * superharmonicV (S m) -
        gamma ^ (m + 1) * superharmonicV (S (m + 1)))) =
      superharmonicV (S 0) - gamma ^ T * superharmonicV (S T) := by
    intro T
    induction T with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hpart : ∀ T : ℕ,
      (∑ m ∈ Finset.range T, gamma ^ m * realizedReward (S m) (A m) (noise m)) ≤
      superharmonicV (S 0) := by
    intro T
    have htele :
        (∑ m ∈ Finset.range T, gamma ^ m * realizedReward (S m) (A m) (noise m)) ≤
        ∑ m ∈ Finset.range T, (gamma ^ m * superharmonicV (S m) -
          gamma ^ (m + 1) * superharmonicV (S (m + 1))) := by
      refine Finset.sum_le_sum fun m _ => ?_
      have hs := superharmonic_step (ht m) (hn m)
      have hgm : 0 ≤ gamma ^ m := pow_nonneg (le_of_lt gamma_pos) m
      have hmul := mul_le_mul_of_nonneg_left hs hgm
      calc
        gamma ^ m * realizedReward (S m) (A m) (noise m)
          ≤ gamma ^ m * superharmonicV (S m) - gamma ^ m * (gamma * superharmonicV (S (m + 1))) := by
            linarith
        _ = gamma ^ m * superharmonicV (S m) - gamma ^ (m + 1) * superharmonicV (S (m + 1)) := by
            rw [pow_succ']; ring
    rw [hcancel T] at htele
    have hnn : 0 ≤ gamma ^ T * superharmonicV (S T) :=
      mul_nonneg (pow_nonneg (le_of_lt gamma_pos) T) (superharmonicV_nonneg (S T))
    linarith
  exact le_of_tendsto hsum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpart)

-- Fast rational power bound: gamma ^ 438 < 123 / 10000
lemma gamma_pow_438_lt : gamma ^ 438 < (123 / 10000 : ℝ) := by
  have h10 : gamma ^ 10 < (9044 / 10000 : ℝ) := by norm_num [gamma]
  have h40 : gamma ^ 40 < (6691 / 10000 : ℝ) := by
    have h4 : ((9044 / 10000 : ℝ) ^ 4) < 6691 / 10000 := by norm_num
    have h1 : (gamma ^ 10) ^ 4 < (9044 / 10000 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ h10 (pow_nonneg (le_of_lt gamma_pos) 10) (by omega)
    calc gamma ^ 40 = (gamma ^ 10) ^ 4 := by ring
      _ < (9044 / 10000 : ℝ) ^ 4 := h1
      _ < 6691 / 10000 := h4
  have h440 : gamma ^ 440 < (1205 / 100000 : ℝ) := by
    have h11 : ((6691 / 10000 : ℝ) ^ 11) < 1205 / 100000 := by norm_num
    have h1 : (gamma ^ 40) ^ 11 < (6691 / 10000 : ℝ) ^ 11 :=
      pow_lt_pow_left₀ h40 (pow_nonneg (le_of_lt gamma_pos) 40) (by omega)
    calc gamma ^ 440 = (gamma ^ 40) ^ 11 := by ring
      _ < (6691 / 10000 : ℝ) ^ 11 := h1
      _ < 1205 / 100000 := h11
  have h440_eq : gamma ^ 440 = gamma ^ 438 * gamma ^ 2 := by ring
  rw [h440_eq] at h440
  have hg2 : (0 : ℝ) < gamma ^ 2 := sq_pos_of_pos gamma_pos
  have hdiv : gamma ^ 438 < (1205 / 100000 : ℝ) / gamma ^ 2 := (lt_div_iff₀ hg2).mpr h440
  have hnum : (1205 / 100000 : ℝ) / gamma ^ 2 < 123 / 10000 := by norm_num [gamma]
  linarith

-- Lemma 1(3): Exploration-free opt prefix (219 complete g -> s cycles = 438 steps)
lemma opt_prefix_438_gt_65 {R : ℕ → ℝ}
    (hR_bd : ∀ m, |R m| ≤ R_max)
    (hR_even : ∀ i < 219, r_g - eta ≤ R (2 * i))
    (hR_odd : ∀ i < 219, 0 ≤ R (2 * i + 1)) :
    (65 / 10 : ℝ) < ∑' m : ℕ, gamma ^ m * R m := by
  have hsum := summable_discounted_bounded hR_bd
  have hsplit : (∑' m : ℕ, gamma ^ m * R m) =
      (∑ m ∈ Finset.range 438, gamma ^ m * R m) +
      ∑' r : ℕ, gamma ^ (r + 438) * R (r + 438) :=
    (hsum.sum_add_tsum_nat_add 438).symm
  rw [hsplit]
  have hhead : (r_g - eta) * (1 - gamma ^ 438) / (1 - gamma ^ 2) ≤
      ∑ m ∈ Finset.range 438, gamma ^ m * R m := by
    have hpair : ∀ n : ℕ,
        ∑ m ∈ Finset.range (2 * n), gamma ^ m * R m =
        ∑ i ∈ Finset.range n, (gamma ^ (2 * i) * R (2 * i) + gamma ^ (2 * i + 1) * R (2 * i + 1)) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
        ring
    rw [show (438 : ℕ) = 2 * 219 by norm_num, hpair 219]
    have hlb :
        ∑ i ∈ Finset.range 219, (r_g - eta) * (gamma ^ 2) ^ i ≤
        ∑ i ∈ Finset.range 219, (gamma ^ (2 * i) * R (2 * i) + gamma ^ (2 * i + 1) * R (2 * i + 1)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i < 219 := Finset.mem_range.mp hi
      have h1 : (r_g - eta) * (gamma ^ 2) ^ i ≤ gamma ^ (2 * i) * R (2 * i) := by
        rw [← pow_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (hR_even i hi') (pow_nonneg (le_of_lt gamma_pos) (2 * i))
      have h2 : 0 ≤ gamma ^ (2 * i + 1) * R (2 * i + 1) :=
        mul_nonneg (pow_nonneg (le_of_lt gamma_pos) (2 * i + 1)) (hR_odd i hi')
      linarith
    have hgeom :
        ∑ i ∈ Finset.range 219, (r_g - eta) * (gamma ^ 2) ^ i =
        (r_g - eta) * (1 - gamma ^ 438) / (1 - gamma ^ 2) := by
      rw [← Finset.mul_sum, geom_sum_eq (by norm_num [gamma])]
      have hpow : (gamma ^ 2) ^ 219 = gamma ^ 438 := by rw [← pow_mul]
      rw [hpow]
      generalize gamma ^ 438 = x
      have hne : gamma ^ 2 - 1 ≠ 0 := by norm_num [gamma]
      have hne2 : 1 - gamma ^ 2 ≠ 0 := by norm_num [gamma]
      field_simp [hne, hne2]
      ring
    exact hgeom.symm.trans_le hlb
  have htail : -(gamma ^ 438 * B_max) ≤ ∑' r : ℕ, gamma ^ (r + 438) * R (r + 438) := by
    have hshift :
        (∑' r : ℕ, gamma ^ (r + 438) * R (r + 438)) =
        gamma ^ 438 * ∑' r : ℕ, gamma ^ r * R (r + 438) := by
      have hfn : (fun r : ℕ => gamma ^ (r + 438) * R (r + 438)) =
          (fun r : ℕ => gamma ^ 438 * (gamma ^ r * R (r + 438))) := by
        funext r; rw [pow_add, mul_comm (gamma ^ r), mul_assoc]
      rw [hfn, tsum_mul_left]
    rw [hshift]
    have hbd := abs_tsum_discounted_le_B_max (fun r => hR_bd (r + 438))
    have hneg : -B_max ≤ ∑' r : ℕ, gamma ^ r * R (r + 438) := (abs_le.mp hbd).1
    have hg438 : 0 ≤ gamma ^ 438 := pow_nonneg (le_of_lt gamma_pos) 438
    have hmul := mul_le_mul_of_nonneg_left hneg hg438
    simpa [mul_neg] using hmul
  have hg438 := gamma_pow_438_lt
  have hden : (1 - gamma ^ 2 : ℝ) = 199 / 10000 := by norm_num [gamma]
  have hnum : (65 / 10 : ℝ) < (r_g - eta) * (1 - gamma ^ 438) / (1 - gamma ^ 2) - gamma ^ 438 * B_max := by
    rw [hden, B_max_val]
    have hx : ∀ x : ℝ, x < 123 / 10000 → (65 / 10 : ℝ) < (r_g - eta) * (1 - x) / (199 / 10000) - x * (35001 / 10) := by
      intro x hx
      unfold r_g eta
      linarith
    exact hx (gamma ^ 438) hg438
  have hcomb : (r_g - eta) * (1 - gamma ^ 438) / (1 - gamma ^ 2) - gamma ^ 438 * B_max ≤
      (∑ m ∈ Finset.range 438, gamma ^ m * R m) + ∑' r : ℕ, gamma ^ (r + 438) * R (r + 438) := by
    simpa [sub_eq_add_neg] using add_le_add hhead htail
  exact lt_of_lt_of_le hnum hcomb

lemma opt_prefix_438_lb {R : ℕ → ℝ}
    (hR_bd : ∀ m, |R m| ≤ R_max)
    (hR_even : ∀ i < 219, r_g - eta ≤ R (2 * i))
    (hR_odd : ∀ i < 219, 0 ≤ R (2 * i + 1)) :
    r_e + 1 < ∑' m : ℕ, gamma ^ m * R m := by
  have h65 := opt_prefix_438_gt_65 hR_bd hR_even hR_odd
  unfold r_e at *; linarith

lemma opt_prefix_438_s0_lb {R : ℕ → ℝ}
    (hR_bd : ∀ m, |R m| ≤ R_max)
    (hR_even : ∀ i < 219, r_g - eta ≤ R (2 * i))
    (hR_odd : ∀ i < 219, 0 ≤ R (2 * i + 1)) :
    q_s_star + 1 < gamma * ∑' m : ℕ, gamma ^ m * R m := by
  have h65 := opt_prefix_438_gt_65 hR_bd hR_even hR_odd
  have hmul : gamma * (65 / 10 : ℝ) < gamma * ∑' m : ℕ, gamma ^ m * R m :=
    mul_lt_mul_of_pos_left h65 gamma_pos
  have hq : q_s_star + 1 < gamma * (65 / 10 : ℝ) := by
    rw [q_s_star_val]; norm_num [gamma]
  linarith

end Stage_S01_MDP

-- ============================================================================
-- Stage S02_Space
-- ============================================================================
section Stage_S02_Space
open MeasureTheory
open scoped ENNReal

-- Discrete measurable spaces on finite MDP types
instance : MeasurableSpace State := ⊤
instance : DiscreteMeasurableSpace State := ⟨fun _ => trivial⟩
instance (x : State) : MeasurableSpace (Action x) := by cases x <;> infer_instance
instance (x : State) : DiscreteMeasurableSpace (Action x) := by cases x <;> infer_instance
instance : MeasurableSpace SA := ⊤
instance : DiscreteMeasurableSpace SA := ⟨fun _ => trivial⟩

lemma measurable_to_discrete {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] [Countable β] {f : α → β}
    (hf : ∀ b : β, MeasurableSet (f ⁻¹' {b})) : Measurable f := by
  classical
  intro s _
  have heq : f ⁻¹' s = ⋃ b : β, if b ∈ s then f ⁻¹' {b} else ∅ := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro h; exact ⟨f a, by simp [h]⟩
    · rintro ⟨b, hb⟩
      by_cases hbs : b ∈ s
      · simp only [hbs, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff] at hb
        exact hb ▸ hbs
      · simp [hbs] at hb
  rw [heq]
  exact MeasurableSet.iUnion fun b => by split_ifs; exact hf b; exact MeasurableSet.empty

-- Section 2.1: Uniform probability measure on unitInterval = Set.Icc (0 : ℝ) 1

def μUnit : Measure unitInterval :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).comap Subtype.val

lemma measurableEmbedding_unitInterval_val :
    MeasurableEmbedding (Subtype.val : unitInterval → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc

lemma μUnit_apply {s : Set unitInterval} (hs : MeasurableSet s) :
    μUnit s = volume (Subtype.val '' s) := by
  unfold μUnit
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun t ht => measurableEmbedding_unitInterval_val.measurableSet_image.mpr ht) _ hs]
  rw [Measure.restrict_apply (measurableEmbedding_unitInterval_val.measurableSet_image.mpr hs)]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_image, and_iff_left_iff_imp]
  rintro ⟨u, -, rfl⟩
  exact u.2

instance : IsProbabilityMeasure μUnit where
  measure_univ := by
    rw [μUnit_apply MeasurableSet.univ]
    have himg : Subtype.val '' (Set.univ : Set unitInterval) = Set.Icc (0 : ℝ) 1 := by
      ext x; simp [unitInterval]
    rw [himg, Real.volume_Icc]
    norm_num

lemma μUnit_Iio {b : ℝ} (hb1 : b ≤ 1) :
    μUnit {u : unitInterval | (u : ℝ) < b} = ENNReal.ofReal b := by
  have hm : MeasurableSet {u : unitInterval | (u : ℝ) < b} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  rw [μUnit_apply hm]
  have himg : Subtype.val '' {u : unitInterval | (u : ℝ) < b} = Set.Ico 0 b := by
    ext x
    simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_Ico]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u.2.1, hu⟩
    · rintro ⟨hx0, hxb⟩; exact ⟨⟨x, hx0, le_trans (le_of_lt hxb) hb1⟩, hxb, rfl⟩
  rw [himg, Real.volume_Ico, sub_zero]

lemma μUnit_Ico {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1) :
    μUnit {u : unitInterval | a ≤ (u : ℝ) ∧ (u : ℝ) < b} = ENNReal.ofReal (b - a) := by
  have hm : MeasurableSet {u : unitInterval | a ≤ (u : ℝ) ∧ (u : ℝ) < b} :=
    (measurableSet_le measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  rw [μUnit_apply hm]
  have himg : Subtype.val '' {u : unitInterval | a ≤ (u : ℝ) ∧ (u : ℝ) < b} = Set.Ico a b := by
    ext x
    simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_Ico]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · rintro ⟨hax, hxb⟩
      exact ⟨⟨x, le_trans ha0 hax, le_trans (le_of_lt hxb) hb1⟩, ⟨hax, hxb⟩, rfl⟩
  rw [himg, Real.volume_Ico]

lemma μUnit_Icc {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1) :
    μUnit {u : unitInterval | a ≤ (u : ℝ) ∧ (u : ℝ) ≤ b} = ENNReal.ofReal (b - a) := by
  have hm : MeasurableSet {u : unitInterval | a ≤ (u : ℝ) ∧ (u : ℝ) ≤ b} :=
    (measurableSet_le measurable_const measurable_subtype_coe).inter
      (measurableSet_le measurable_subtype_coe measurable_const)
  rw [μUnit_apply hm]
  have himg : Subtype.val '' {u : unitInterval | a ≤ (u : ℝ) ∧ (u : ℝ) ≤ b} = Set.Icc a b := by
    ext x
    simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_Icc]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · rintro ⟨hax, hxb⟩
      exact ⟨⟨x, le_trans ha0 hax, le_trans hxb hb1⟩, ⟨hax, hxb⟩, rfl⟩
  rw [himg, Real.volume_Icc]

lemma μUnit_Ici {a : ℝ} (ha0 : 0 ≤ a) :
    μUnit {u : unitInterval | a ≤ (u : ℝ)} = ENNReal.ofReal (1 - a) := by
  have heq : {u : unitInterval | a ≤ (u : ℝ)} =
      {u : unitInterval | a ≤ (u : ℝ) ∧ (u : ℝ) ≤ 1} := by
    ext u; simp [u.2.2]
  rw [heq]
  exact μUnit_Icc ha0 le_rfl

lemma μUnit_singleton (c : ℝ) :
    μUnit {u : unitInterval | (u : ℝ) = c} = 0 := by
  have hm : MeasurableSet {u : unitInterval | (u : ℝ) = c} :=
    measurableSet_eq_fun measurable_subtype_coe measurable_const
  rw [μUnit_apply hm]
  have hsub : Subtype.val '' {u : unitInterval | (u : ℝ) = c} ⊆ ({c} : Set ℝ) := by
    rintro x ⟨u, hu, rfl⟩; exact hu
  exact measure_mono_null hsub (Real.volume_singleton)

-- Reflection u -> 1 - u on unitInterval preserves μUnit
def unitReflect : unitInterval ≃ᵐ unitInterval where
  toFun u := ⟨1 - (u : ℝ), by linarith [u.2.2], by linarith [u.2.1]⟩
  invFun u := ⟨1 - (u : ℝ), by linarith [u.2.2], by linarith [u.2.1]⟩
  left_inv u := by ext; dsimp; ring
  right_inv u := by ext; dsimp; ring
  measurable_toFun := by
    refine Measurable.subtype_mk ?_
    exact measurable_const.sub measurable_subtype_coe
  measurable_invFun := by
    refine Measurable.subtype_mk ?_
    exact measurable_const.sub measurable_subtype_coe

lemma measurePreserving_unitReflect : MeasurePreserving unitReflect μUnit μUnit where
  measurable := unitReflect.measurable
  map_eq := by
    ext s hs
    rw [Measure.map_apply unitReflect.measurable hs,
      μUnit_apply (hs.preimage unitReflect.measurable), μUnit_apply hs]
    have himg : Subtype.val '' (unitReflect ⁻¹' s) =
        (fun x : ℝ => 1 - x) ⁻¹' (Subtype.val '' s) := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨unitReflect u, hu, rfl⟩
      · rintro ⟨v, hv, hxv⟩
        have hx0 : 0 ≤ x := by linarith [v.2.2]
        have hx1 : x ≤ 1 := by linarith [v.2.1]
        refine ⟨⟨x, hx0, hx1⟩, ?_, rfl⟩
        have heq : unitReflect ⟨x, hx0, hx1⟩ = v := by ext; exact hxv.symm
        rwa [heq]
    rw [himg]
    have hmap : (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun x : ℝ => (1 : ℝ) - x) =
        volume.restrict (Set.Icc (0 : ℝ) 1) := by
      have hm : Measurable (fun x : ℝ => (1 : ℝ) - x) := measurable_const.sub measurable_id
      haveI : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
        constructor; rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      haveI : IsFiniteMeasure ((volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun x : ℝ => (1 : ℝ) - x)) :=
        Measure.isFiniteMeasure_map _ _
      refine Measure.ext_of_Ioc _ _ fun a b _ => ?_
      rw [Measure.map_apply hm measurableSet_Ioc,
        Measure.restrict_apply (measurableSet_Ioc.preimage hm),
        Measure.restrict_apply measurableSet_Ioc]
      have hI_eq : ∀ (s : Set ℝ) (u v : ℝ), Set.Ioo u v ⊆ s → s ⊆ Set.Icc u v →
          volume s = ENNReal.ofReal (v - u) := by
        intro s u v h1 h2
        apply le_antisymm
        · exact le_trans (measure_mono h2) (by rw [Real.volume_Icc])
        · exact le_trans (by rw [Real.volume_Ioo]) (measure_mono h1)
      have hv1 : volume ((fun x : ℝ => (1 : ℝ) - x) ⁻¹' Set.Ioc a b ∩ Set.Icc (0 : ℝ) 1) =
          ENNReal.ofReal (min (1 - a) 1 - max (1 - b) 0) := by
        refine hI_eq _ _ _ (fun x hx => ?_) (fun x hx => ?_)
        · simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hx
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_Icc]
          exact ⟨⟨by linarith, by linarith⟩, ⟨le_of_lt hx.1.2, le_of_lt hx.2.2⟩⟩
        · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_Icc] at hx
          simp only [Set.mem_Icc, max_le_iff, le_min_iff]
          exact ⟨⟨by linarith, hx.2.1⟩, ⟨by linarith, hx.2.2⟩⟩
      have hv2 : volume (Set.Ioc a b ∩ Set.Icc (0 : ℝ) 1) =
          ENNReal.ofReal (min b 1 - max a 0) := by
        refine hI_eq _ _ _ (fun x hx => ?_) (fun x hx => ?_)
        · simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hx
          simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
          exact ⟨⟨hx.1.1, le_of_lt hx.2.1⟩, ⟨le_of_lt hx.1.2, le_of_lt hx.2.2⟩⟩
        · simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc] at hx
          simp only [Set.mem_Icc, max_le_iff, le_min_iff]
          exact ⟨⟨le_of_lt hx.1.1, hx.2.1⟩, ⟨hx.1.2, hx.2.2⟩⟩
      rw [hv1, hv2]
      congr 1
      rcases le_total a 0 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
        simp [min_def, max_def] <;> split_ifs <;> linarith
    have himg2 : (fun x : ℝ => (1 : ℝ) - x) ⁻¹' (Subtype.val '' s) ∩ Set.Icc (0 : ℝ) 1 =
        (fun x : ℝ => (1 : ℝ) - x) ⁻¹' (Subtype.val '' s) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_Icc, and_iff_left_iff_imp]
      rintro ⟨v, -, hv⟩
      constructor <;> linarith [v.2.1, v.2.2]
    have hsub : Subtype.val '' s ∩ Set.Icc (0 : ℝ) 1 = Subtype.val '' s := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_image, and_iff_left_iff_imp]
      rintro ⟨v, -, rfl⟩; exact v.2
    have hms : MeasurableSet (Subtype.val '' s) :=
      measurableEmbedding_unitInterval_val.measurableSet_image.mpr hs
    have hm : Measurable (fun x : ℝ => (1 : ℝ) - x) := measurable_const.sub measurable_id
    have heval := congrArg (fun m : Measure ℝ => m (Subtype.val '' s)) hmap
    dsimp only at heval
    rw [Measure.map_apply hm hms, Measure.restrict_apply (hms.preimage hm),
      Measure.restrict_apply hms, himg2, hsub] at heval
    exact heval

-- Uniform[-eta, eta] reward noise from unitInterval
def unitNoise (u : unitInterval) : ℝ :=
  eta * (2 * (u : ℝ) - 1)

lemma abs_unitNoise_le_eta (u : unitInterval) : |unitNoise u| ≤ eta := by
  unfold unitNoise
  have h0 : (0 : ℝ) ≤ u := u.2.1
  have h1 : (u : ℝ) ≤ 1 := u.2.2
  have heta : 0 ≤ eta := by norm_num [eta]
  rw [abs_mul, abs_of_nonneg heta]
  have h2 : |2 * (u : ℝ) - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  nlinarith

lemma measurable_unitNoise : Measurable unitNoise := by
  unfold unitNoise
  fun_prop

lemma integral_unitNoise : ∫ u : unitInterval, unitNoise u ∂μUnit = 0 := by
  have hneg : ∀ u : unitInterval, unitNoise (unitReflect u) = -unitNoise u := by
    intro u; simp [unitNoise, unitReflect]; ring
  have h1 : (∫ u : unitInterval, unitNoise (unitReflect u) ∂μUnit) =
      ∫ u : unitInterval, unitNoise u ∂μUnit :=
    measurePreserving_unitReflect.integral_comp' unitNoise
  simp_rw [hneg, integral_neg] at h1
  linarith

-- Section 2.2: Master infinitePi splitting & Fubini infrastructure

lemma measurePreserving_piEquivPiSubtypeProd_infinitePi
    {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (ν : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (ν i)]
    (p : ι → Prop) [DecidablePred p] :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd X p)
      (Measure.infinitePi ν)
      ((Measure.infinitePi (fun i : Subtype p => ν i)).prod
        (Measure.infinitePi (fun i : {i // ¬ p i} => ν i))) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd X p
  let μ1 := Measure.infinitePi (fun i : Subtype p => ν i)
  let μ2 := Measure.infinitePi (fun i : {i // ¬ p i} => ν i)
  have hsymm : (μ1.prod μ2).map e.symm = Measure.infinitePi ν := by
    refine Measure.eq_infinitePi ν fun s t ht => ?_
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.pi s.countable_toSet ht)]
    let s1 : Finset (Subtype p) := s.subtype p
    let s2 : Finset {i // ¬ p i} := s.subtype (fun i => ¬ p i)
    have hpre : e.symm ⁻¹' ((s : Set ι).pi t) =
        ((s1 : Set (Subtype p)).pi (fun i => t i.1)) ×ˢ
        ((s2 : Set {i // ¬ p i}).pi (fun i => t i.1)) := by
      ext ⟨f1, f2⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe,
        Finset.mem_subtype, s1, s2, e, MeasurableEquiv.piEquivPiSubtypeProd]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · simpa [i.2] using h i.1 hi
        · simpa [i.2] using h i.1 hi
      · rintro ⟨h1, h2⟩ i hi
        by_cases hp : p i
        · simpa [hp] using h1 ⟨i, hp⟩ hi
        · simpa [hp] using h2 ⟨i, hp⟩ hi
    rw [hpre, Measure.prod_prod]
    rw [Measure.infinitePi_pi _ (fun i hi => ht i.1 (Finset.mem_subtype.mp hi)),
        Measure.infinitePi_pi _ (fun i hi => ht i.1 (Finset.mem_subtype.mp hi))]
    have hp1 : ∏ i ∈ s1, ν i.1 (t i.1) = ∏ i ∈ s.filter p, ν i (t i) :=
      Finset.prod_subtype_eq_prod_filter (fun i => ν i (t i))
    have hp2 : ∏ i ∈ s2, ν i.1 (t i.1) = ∏ i ∈ s.filter (fun i => ¬ p i), ν i (t i) :=
      Finset.prod_subtype_eq_prod_filter (fun i => ν i (t i))
    rw [hp1, hp2, Finset.prod_filter_mul_prod_filter_not]
  refine ⟨e.measurable, ?_⟩
  rw [← hsymm, Measure.map_map e.measurable e.symm.measurable]
  have hid : (⇑e ∘ ⇑e.symm) = id := funext (fun x => e.apply_symm_apply x)
  rw [hid, Measure.map_id]

-- Homogeneous single-coordinate split: (ι → α) ≃ᵐ α × ({i // i ≠ i₀} → α)
def piSplitAtHomog {ι α : Type*} [DecidableEq ι] [MeasurableSpace α] (i₀ : ι) :
    (ι → α) ≃ᵐ α × ({i : ι // i ≠ i₀} → α) where
  toFun f := (f i₀, fun j => f j.1)
  invFun p i := if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
  left_inv f := by
    ext i
    by_cases h : i = i₀
    · subst h; simp
    · simp [h]
  right_inv p := by
    ext
    · simp
    · rename_i j
      simp [j.2]
  measurable_toFun := by
    refine Measurable.prodMk (measurable_pi_apply i₀) ?_
    exact measurable_pi_lambda _ (fun j => measurable_pi_apply j.1)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun i => ?_
    change Measurable (fun p : α × ({i : ι // i ≠ i₀} → α) => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩)
    by_cases h : i = i₀
    · simp only [h, ↓reduceDIte]
      exact measurable_fst
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply (⟨i, h⟩ : {j : ι // j ≠ i₀})).comp measurable_snd

lemma measurePreserving_piSplitAtHomog
    {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (i₀ : ι) :
    MeasurePreserving (piSplitAtHomog (α := α) i₀)
      (Measure.infinitePi (fun _ : ι => ν))
      (ν.prod (Measure.infinitePi (fun _ : {i : ι // i ≠ i₀} => ν))) := by
  let e := piSplitAtHomog (α := α) i₀
  let μRest := Measure.infinitePi (fun _ : {i : ι // i ≠ i₀} => ν)
  have hsymm : (ν.prod μRest).map e.symm = Measure.infinitePi (fun _ : ι => ν) := by
    refine Measure.eq_infinitePi (fun _ : ι => ν) fun s t ht => ?_
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.pi s.countable_toSet ht)]
    by_cases hi₀ : i₀ ∈ s
    · let sRest : Finset {i : ι // i ≠ i₀} := s.subtype (fun i => i ≠ i₀)
      have hpre : e.symm ⁻¹' ((s : Set ι).pi t) =
          t i₀ ×ˢ ((sRest : Set {i : ι // i ≠ i₀}).pi (fun j => t j.1)) := by
        ext ⟨x, rest⟩
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe,
          Finset.mem_subtype, sRest, e, piSplitAtHomog]
        constructor
        · intro h
          refine ⟨by simpa using h i₀ hi₀, fun j hj => by simpa [j.2] using h j.1 hj⟩
        · rintro ⟨hx, hrest⟩ i hi
          by_cases h : i = i₀
          · subst h; simpa using hx
          · simpa [h] using hrest ⟨i, h⟩ hi
      rw [hpre, Measure.prod_prod,
        Measure.infinitePi_pi _ (fun j hj => ht j.1 (Finset.mem_subtype.mp hj))]
      have hp : ∏ j ∈ sRest, ν (t j.1) = ∏ i ∈ s.erase i₀, ν (t i) := by
        have hp' : ∏ j ∈ sRest, ν (t j.1) = ∏ i ∈ s.filter (fun i => i ≠ i₀), ν (t i) :=
          Finset.prod_subtype_eq_prod_filter (fun i => ν (t i))
        rw [hp']
        refine Finset.prod_congr ?_ (fun _ _ => rfl)
        ext i; simp [Finset.mem_erase, and_comm]
      rw [hp, Finset.mul_prod_erase s (fun i => ν (t i)) hi₀]
    · let sRest : Finset {i : ι // i ≠ i₀} := s.subtype (fun i => i ≠ i₀)
      have hpre : e.symm ⁻¹' ((s : Set ι).pi t) =
          Set.univ ×ˢ ((sRest : Set {i : ι // i ≠ i₀}).pi (fun j => t j.1)) := by
        ext ⟨x, rest⟩
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Set.mem_univ, true_and,
          Finset.mem_coe, Finset.mem_subtype, sRest, e, piSplitAtHomog]
        constructor
        · intro h j hj; simpa [j.2] using h j.1 hj
        · intro hrest i hi
          have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
          simpa [hne] using hrest ⟨i, hne⟩ hi
      rw [hpre, Measure.prod_prod, measure_univ, one_mul,
        Measure.infinitePi_pi _ (fun j hj => ht j.1 (Finset.mem_subtype.mp hj))]
      have hp' : ∏ j ∈ sRest, ν (t j.1) = ∏ i ∈ s.filter (fun i => i ≠ i₀), ν (t i) :=
        Finset.prod_subtype_eq_prod_filter (fun i => ν (t i))
      rw [hp']
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hi h; exact hi₀ (h ▸ hi)
  refine ⟨e.measurable, ?_⟩
  rw [← hsymm, Measure.map_map e.measurable e.symm.measurable]
  have hid : (⇑e ∘ ⇑e.symm) = id := funext (fun x => e.apply_symm_apply x)
  rw [hid, Measure.map_id]

lemma piSplitAtHomog_symm_update {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (i₀ : ι) (x y : α) (rest : {i : ι // i ≠ i₀} → α) :
    Function.update ((piSplitAtHomog (α := α) i₀).symm (x, rest)) i₀ y =
      (piSplitAtHomog (α := α) i₀).symm (y, rest) := by
  ext i
  by_cases h : i = i₀
  · subst h; simp [piSplitAtHomog]
  · simp [Function.update, h, piSplitAtHomog]

lemma integral_eq_integral_update
    {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (i₀ : ι)
    {f : (ι → α) → ℝ}
    (hf : Integrable f (Measure.infinitePi (fun _ : ι => ν))) :
    ∫ ω, f ω ∂Measure.infinitePi (fun _ : ι => ν) =
      ∫ ω, (∫ y, f (Function.update ω i₀ y) ∂ν) ∂Measure.infinitePi (fun _ : ι => ν) := by
  let μP := Measure.infinitePi (fun _ : ι => ν)
  let μRest := Measure.infinitePi (fun _ : {i : ι // i ≠ i₀} => ν)
  let e := piSplitAtHomog (α := α) i₀
  have hmp := measurePreserving_piSplitAtHomog (α := α) ν i₀
  have hf_comp : Integrable (fun p : α × ({i : ι // i ≠ i₀} → α) => f (e.symm p)) (ν.prod μRest) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  have hlhs : ∫ ω, f ω ∂μP = ∫ rest, (∫ y, f (e.symm (y, rest)) ∂ν) ∂μRest := by
    rw [← hmp.symm.integral_comp' f, MeasureTheory.integral_prod_symm _ hf_comp]
  have hrhs : ∫ ω, (∫ y, f (Function.update ω i₀ y) ∂ν) ∂μP =
      ∫ rest, (∫ y, f (e.symm (y, rest)) ∂ν) ∂μRest := by
    rw [← hmp.symm.integral_comp' (fun ω => ∫ y, f (Function.update ω i₀ y) ∂ν)]
    have hconst : (fun p : α × ({i : ι // i ≠ i₀} → α) =>
        ∫ y, f (Function.update (e.symm p) i₀ y) ∂ν) =
        fun p => ∫ y, f (e.symm (y, p.2)) ∂ν := by
      funext ⟨x, rest⟩
      congr 1; funext y
      rw [piSplitAtHomog_symm_update]
    rw [hconst]
    have hint_g : Integrable (fun rest : {i : ι // i ≠ i₀} → α =>
        ∫ y, f (e.symm (y, rest)) ∂ν) μRest :=
      hf_comp.integral_prod_right
    rw [MeasureTheory.integral_prod_symm _ (hint_g.comp_snd ν)]
    simp
  rw [hlhs, hrhs]

lemma lintegral_eq_lintegral_update
    {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (i₀ : ι)
    {f : (ι → α) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂Measure.infinitePi (fun _ : ι => ν) =
      ∫⁻ ω, (∫⁻ y, f (Function.update ω i₀ y) ∂ν) ∂Measure.infinitePi (fun _ : ι => ν) := by
  let μP := Measure.infinitePi (fun _ : ι => ν)
  let μRest := Measure.infinitePi (fun _ : {i : ι // i ≠ i₀} => ν)
  let e := piSplitAtHomog (α := α) i₀
  have hmp := measurePreserving_piSplitAtHomog (α := α) ν i₀
  have hf_comp : Measurable (fun p : α × ({i : ι // i ≠ i₀} → α) => f (e.symm p)) :=
    hf.comp e.symm.measurable
  have hlhs : ∫⁻ ω, f ω ∂μP = ∫⁻ rest, (∫⁻ y, f (e.symm (y, rest)) ∂ν) ∂μRest := by
    rw [← hmp.symm.lintegral_comp hf, MeasureTheory.lintegral_prod_symm _ hf_comp.aemeasurable]
  have hinner_meas : Measurable (fun ω : ι → α => ∫⁻ y, f (Function.update ω i₀ y) ∂ν) := by
    have hupd : Measurable (fun p : (ι → α) × α => Function.update p.1 i₀ p.2) := by
      refine measurable_pi_lambda _ fun i => ?_
      by_cases h : i = i₀
      · subst h; simp only [Function.update_self]; exact measurable_snd
      · simp only [Function.update_of_ne h]; exact (measurable_pi_apply i).comp measurable_fst
    exact Measurable.lintegral_prod_right' (hf.comp hupd)
  have hrhs : ∫⁻ ω, (∫⁻ y, f (Function.update ω i₀ y) ∂ν) ∂μP =
      ∫⁻ rest, (∫⁻ y, f (e.symm (y, rest)) ∂ν) ∂μRest := by
    rw [← hmp.symm.lintegral_comp hinner_meas]
    have hconst : (fun p : α × ({i : ι // i ≠ i₀} → α) =>
        ∫⁻ y, f (Function.update (e.symm p) i₀ y) ∂ν) =
        fun p => ∫⁻ y, f (e.symm (y, p.2)) ∂ν := by
      funext ⟨x, rest⟩
      congr 1; funext y
      rw [piSplitAtHomog_symm_update]
    rw [hconst]
    have hm2 : Measurable (fun rest : {i : ι // i ≠ i₀} → α =>
        ∫⁻ y, f (e.symm (y, rest)) ∂ν) :=
      Measurable.lintegral_prod_left' hf_comp
    have hm2' : Measurable (fun p : α × ({i : ι // i ≠ i₀} → α) =>
        ∫⁻ y, f (e.symm (y, p.2)) ∂ν) := hm2.comp measurable_snd
    rw [MeasureTheory.lintegral_prod_symm _ hm2'.aemeasurable]
    simp [μRest]
  rw [hlhs, hrhs]

lemma measure_eq_lintegral_update
    {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (i₀ : ι)
    {S : Set (ι → α)} (hS : MeasurableSet S) :
    Measure.infinitePi (fun _ : ι => ν) S =
      ∫⁻ ω, ν {y | Function.update ω i₀ y ∈ S} ∂Measure.infinitePi (fun _ : ι => ν) := by
  have h1 := lintegral_eq_lintegral_update ν i₀ (f := S.indicator 1) (measurable_const.indicator hS)
  rw [lintegral_indicator_one hS] at h1
  rw [h1]
  congr 1; funext ω
  have hSω : MeasurableSet {y | Function.update ω i₀ y ∈ S} := by
    have hupd : Measurable (fun y : α => Function.update ω i₀ y) := by
      refine measurable_pi_lambda _ fun i => ?_
      by_cases h : i = i₀
      · subst h; simp only [Function.update_self]; exact measurable_id
      · simp only [Function.update_of_ne h]; exact measurable_const
    exact hS.preimage hupd
  rw [← lintegral_indicator_one hSω]
  refine lintegral_congr fun y => ?_
  by_cases hy : Function.update ω i₀ y ∈ S
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ {y | Function.update ω i₀ y ∈ S} from hy)]; rfl
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ {y | Function.update ω i₀ y ∈ S} from hy)]

-- Independence of two events depending on disjoint coordinate sets p and ¬p
lemma measure_inter_of_split
    {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (ν : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (ν i)]
    (p : ι → Prop) [DecidablePred p]
    {A B : Set ((i : ι) → X i)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA_dep : ∀ f g, (∀ i, p i → f i = g i) → (f ∈ A ↔ g ∈ A))
    (hB_dep : ∀ f g, (∀ i, ¬ p i → f i = g i) → (f ∈ B ↔ g ∈ B)) :
    Measure.infinitePi ν (A ∩ B) = Measure.infinitePi ν A * Measure.infinitePi ν B := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd X p
  let μ1 := Measure.infinitePi (fun i : Subtype p => ν i)
  let μ2 := Measure.infinitePi (fun i : {i // ¬ p i} => ν i)
  have hmp := measurePreserving_piEquivPiSubtypeProd_infinitePi ν p
  have hne : Nonempty ((i : ι) → X i) :=
    ⟨fun i => Classical.choice (ProbabilityMeasure.nonempty ⟨ν i, inferInstance⟩)⟩
  let f₀ : (i : ι) → X i := Classical.choice hne
  let A1 : Set ((i : Subtype p) → X i) := {a | e.symm (a, fun j => f₀ j.1) ∈ A}
  let B2 : Set ((i : {i // ¬ p i}) → X i) := {b | e.symm (fun i => f₀ i.1, b) ∈ B}
  have hpreA : e.symm ⁻¹' A = A1 ×ˢ Set.univ := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, A1]
    exact hA_dep _ _ fun i hi => by simp [e, MeasurableEquiv.piEquivPiSubtypeProd, hi]
  have hpreB : e.symm ⁻¹' B = Set.univ ×ˢ B2 := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, B2]
    exact hB_dep _ _ fun i hi => by simp [e, MeasurableEquiv.piEquivPiSubtypeProd, hi]
  have hpreAB : e.symm ⁻¹' (A ∩ B) = A1 ×ˢ B2 := by
    rw [Set.preimage_inter, hpreA, hpreB, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter]
  have hmA : Measure.infinitePi ν A = μ1 A1 := by
    rw [← hmp.symm.measure_preimage hA.nullMeasurableSet, hpreA, Measure.prod_prod,
      measure_univ, mul_one]
  have hmB : Measure.infinitePi ν B = μ2 B2 := by
    rw [← hmp.symm.measure_preimage hB.nullMeasurableSet, hpreB, Measure.prod_prod,
      measure_univ, one_mul]
  have hmAB : Measure.infinitePi ν (A ∩ B) = μ1 A1 * μ2 B2 := by
    rw [← hmp.symm.measure_preimage (hA.inter hB).nullMeasurableSet, hpreAB, Measure.prod_prod]
  rw [hmAB, hmA, hmB]

lemma integral_mul_of_split
    {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (ν : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (ν i)]
    (p : ι → Prop) [DecidablePred p]
    {F G : ((i : ι) → X i) → ℝ}
    (hF : Integrable F (Measure.infinitePi ν))
    (hG : Integrable G (Measure.infinitePi ν))
    (hF_dep : ∀ f g, (∀ i, p i → f i = g i) → F f = F g)
    (hG_dep : ∀ f g, (∀ i, ¬ p i → f i = g i) → G f = G g) :
    ∫ ω, F ω * G ω ∂Measure.infinitePi ν =
      (∫ ω, F ω ∂Measure.infinitePi ν) * (∫ ω, G ω ∂Measure.infinitePi ν) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd X p
  let μ1 := Measure.infinitePi (fun i : Subtype p => ν i)
  let μ2 := Measure.infinitePi (fun i : {i // ¬ p i} => ν i)
  have hmp : MeasurePreserving e (Measure.infinitePi ν) (μ1.prod μ2) :=
    measurePreserving_piEquivPiSubtypeProd_infinitePi ν p
  have hne : Nonempty ((i : ι) → X i) :=
    ⟨fun i => Classical.choice (ProbabilityMeasure.nonempty ⟨ν i, inferInstance⟩)⟩
  let f₀ : (i : ι) → X i := Classical.choice hne
  let F1 : ((i : Subtype p) → X i) → ℝ := fun a => F (e.symm (a, fun j => f₀ j.1))
  let G2 : ((i : {i // ¬ p i}) → X i) → ℝ := fun b => G (e.symm (fun i => f₀ i.1, b))
  have hF_eq : ∀ z, F (e.symm z) = F1 z.1 := fun ⟨a, b⟩ =>
    hF_dep _ _ fun i hi => by simp [e, MeasurableEquiv.piEquivPiSubtypeProd, hi]
  have hG_eq : ∀ z, G (e.symm z) = G2 z.2 := fun ⟨a, b⟩ =>
    hG_dep _ _ fun i hi => by simp [e, MeasurableEquiv.piEquivPiSubtypeProd, hi]
  rw [← hmp.symm.integral_comp' (fun ω => F ω * G ω),
      ← hmp.symm.integral_comp' F, ← hmp.symm.integral_comp' G]
  simp_rw [hF_eq, hG_eq]
  rw [MeasureTheory.integral_prod_mul F1 G2]
  have h1 : (∫ z : _ × _, F1 z.1 ∂(μ1.prod μ2)) = ∫ a, F1 a ∂μ1 := by
    haveI : IsProbabilityMeasure μ2 := by dsimp [μ2]; infer_instance
    have hFi : Integrable (fun z : _ × _ => F1 z.1) (μ1.prod μ2) := by
      have := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
      simpa [Function.comp_def, hF_eq] using this
    rw [MeasureTheory.integral_prod _ hFi]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    change (∫ _ : _, F1 a ∂μ2) = F1 a
    simp only [integral_const, smul_eq_mul, measureReal_univ_eq_one, one_mul]
  have h2 : (∫ z : _ × _, G2 z.2 ∂(μ1.prod μ2)) = ∫ b, G2 b ∂μ2 := by
    haveI : IsProbabilityMeasure μ1 := by dsimp [μ1]; infer_instance
    have hGi : Integrable (fun z : _ × _ => G2 z.2) (μ1.prod μ2) := by
      have := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hG
      simpa [Function.comp_def, hG_eq] using this
    rw [MeasureTheory.integral_prod_symm _ hGi]
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    change (∫ _ : _, G2 b ∂μ1) = G2 b
    simp only [integral_const, smul_eq_mul, measureReal_univ_eq_one, one_mul]
  rw [h1, h2]

-- Section 2.3: Canonical probability space Omega = N -> (Slot -> unitInterval)

abbrev Slot : Type := Option (ℕ × Fin 4)

abbrev EpSpace : Type := Slot → unitInterval

def μEp : Measure EpSpace := Measure.infinitePi (fun _ : Slot => μUnit)

instance : IsProbabilityMeasure μEp := by unfold μEp; infer_instance

abbrev Ω : Type := ℕ → EpSpace

def μ : Measure Ω := Measure.infinitePi (fun _ : ℕ => μEp)

instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

-- Canonical step conditional expectation and prefix dependence
def stepExp (k : ℕ) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ e : EpSpace, f (Function.update ω k e) ∂μEp

def stepLInt (k : ℕ) (f : Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ e : EpSpace, f (Function.update ω k e) ∂μEp

def DependsOnPrefix {α : Type*} (k : ℕ) (f : Ω → α) : Prop :=
  ∀ ω₁ ω₂ : Ω, (∀ t < k, ω₁ t = ω₂ t) → f ω₁ = f ω₂

lemma dependsOnPrefix_mono {α : Type*} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {f : Ω → α}
    (hf : DependsOnPrefix k₁ f) : DependsOnPrefix k₂ f :=
  fun ω₁ ω₂ heq => hf ω₁ ω₂ (fun t ht => heq t (lt_of_lt_of_le ht h))

lemma dependsOnPrefix_update_self {α : Type*} {k : ℕ} {f : Ω → α}
    (hf : DependsOnPrefix k f) (ω : Ω) (e : EpSpace) :
    f (Function.update ω k e) = f ω :=
  hf _ _ fun _ ht => Function.update_of_ne (ne_of_lt ht) e ω

lemma dependsOnPrefix_stepExp {k : ℕ} {f : Ω → ℝ} (hf : DependsOnPrefix (k + 1) f) :
    DependsOnPrefix k (stepExp k f) := by
  intro ω₁ ω₂ heq
  unfold stepExp
  congr 1; funext e
  refine hf _ _ fun t ht => ?_
  by_cases htk : t = k
  · subst htk; simp
  · have hlt : t < k := by omega
    simp [Function.update_of_ne htk, heq t hlt]

lemma integral_mul_stepExp {k : ℕ} {g f : Ω → ℝ}
    (hg_dep : DependsOnPrefix k g)
    (hgf : Integrable (fun ω => g ω * f ω) μ) :
    ∫ ω, g ω * f ω ∂μ = ∫ ω, g ω * stepExp k f ω ∂μ := by
  have h1 : ∫ ω, g ω * f ω ∂μ =
      ∫ ω, (∫ e, g (Function.update ω k e) * f (Function.update ω k e) ∂μEp) ∂μ :=
    integral_eq_integral_update μEp k hgf
  rw [h1]
  congr 1; funext ω
  have hpull : (fun e : EpSpace => g (Function.update ω k e) * f (Function.update ω k e)) =
      fun e => g ω * f (Function.update ω k e) := by
    funext e; rw [dependsOnPrefix_update_self hg_dep]
  rw [hpull, integral_const_mul]
  rfl

lemma lintegral_mul_stepLInt {k : ℕ} {g f : Ω → ℝ≥0∞}
    (hg_dep : DependsOnPrefix k g)
    (hg : Measurable g) (hf : Measurable f) :
    ∫⁻ ω, g ω * f ω ∂μ = ∫⁻ ω, g ω * stepLInt k f ω ∂μ := by
  have h1 : ∫⁻ ω, g ω * f ω ∂μ =
      ∫⁻ ω, (∫⁻ e, g (Function.update ω k e) * f (Function.update ω k e) ∂μEp) ∂μ :=
    lintegral_eq_lintegral_update μEp k (hg.mul hf)
  rw [h1]
  congr 1; funext ω
  have hpull : (fun e : EpSpace => g (Function.update ω k e) * f (Function.update ω k e)) =
      fun e => g ω * f (Function.update ω k e) := by
    funext e; rw [dependsOnPrefix_update_self hg_dep]
  rw [hpull]
  have hmeas_upd : Measurable (fun e : EpSpace => f (Function.update ω k e)) :=
    hf.comp (measurable_pi_lambda _ fun i => by
      by_cases h : i = k
      · subst h; simp only [Function.update_self]; exact measurable_id
      · simp only [Function.update_of_ne h]; exact measurable_const)
  exact lintegral_const_mul (g ω) hmeas_upd

-- Bounded measurable functions on a probability space are integrable
lemma integrable_of_bounded_measurable {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ} {C : ℝ}
    (hm : Measurable f) (hb : ∀ x, |f x| ≤ C) :
    Integrable f ν := by
  refine Integrable.of_bound hm.aestronglyMeasurable C ?_
  filter_upwards with x
  simpa [Real.norm_eq_abs] using hb x

-- Section 2.4: Uniform action sampling from any nonempty Finset (Fin n)

def pickUnif {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty) (u : unitInterval) : Fin n :=
  let L := A.sort (· ≤ ·)
  let idx := min (Nat.floor ((u : ℝ) * (A.card : ℝ))) (A.card - 1)
  have hlen : L.length = A.card := Finset.length_sort _
  have hpos : 0 < A.card := Finset.Nonempty.card_pos hA
  have hlt : idx < L.length := by rw [hlen]; omega
  L[idx]'hlt

lemma pickUnif_mem {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty) (u : unitInterval) :
    pickUnif A hA u ∈ A := by
  unfold pickUnif
  have hmem := List.getElem_mem (l := A.sort (· ≤ ·))
    (n := min (Nat.floor ((u : ℝ) * (A.card : ℝ))) (A.card - 1))
    (by rw [Finset.length_sort]; have := Finset.Nonempty.card_pos hA; omega)
  exact (Finset.mem_sort (· ≤ ·)).mp hmem

lemma pickUnif_preimage_eq {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty) (a : Fin n) :
    (a ∉ A → {u : unitInterval | pickUnif A hA u = a} = ∅) ∧
    (a ∈ A → ∃ i : ℕ, i < A.card ∧
      (i + 1 < A.card →
        {u : unitInterval | pickUnif A hA u = a} =
          {u : unitInterval | (i : ℝ) / A.card ≤ (u : ℝ) ∧ (u : ℝ) < ((i + 1 : ℕ) : ℝ) / A.card}) ∧
      (i + 1 = A.card →
        {u : unitInterval | pickUnif A hA u = a} =
          {u : unitInterval | (i : ℝ) / A.card ≤ (u : ℝ) ∧ (u : ℝ) ≤ 1})) := by
  constructor
  · intro hna
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro heq
    exact hna (heq ▸ pickUnif_mem A hA u)
  · intro ha
    let L := A.sort (· ≤ ·)
    have hlen : L.length = A.card := Finset.length_sort _
    have hnodup : L.Nodup := Finset.sort_nodup _ _
    have haL : a ∈ L := (Finset.mem_sort (· ≤ ·)).mpr ha
    obtain ⟨i, hiL, hLi⟩ := List.mem_iff_getElem.mp haL
    have hi : i < A.card := hlen ▸ hiL
    have hcard_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hA)
    refine ⟨i, hi, ?_, ?_⟩
    · intro hilt
      ext u
      simp only [Set.mem_setOf_eq, pickUnif]
      have hidx_eq :
          (L[min (Nat.floor ((u : ℝ) * (A.card : ℝ))) (A.card - 1)]'(by rw [hlen]; omega) = a) ↔
          min (Nat.floor ((u : ℝ) * (A.card : ℝ))) (A.card - 1) = i := by
        rw [← hLi]
        exact List.Nodup.getElem_inj_iff hnodup
      rw [hidx_eq]
      have hfl_nn : 0 ≤ (u : ℝ) * A.card := mul_nonneg u.2.1 (le_of_lt hcard_pos)
      constructor
      · intro hmin
        have hfl : Nat.floor ((u : ℝ) * A.card) = i := by omega
        have h1 : (i : ℝ) ≤ (u : ℝ) * A.card := by
          rw [← hfl]; exact Nat.floor_le hfl_nn
        have h2 : (u : ℝ) * A.card < ((i + 1 : ℕ) : ℝ) := by
          have hlt' : (u : ℝ) * A.card < (Nat.floor ((u : ℝ) * A.card) : ℝ) + 1 :=
            Nat.lt_floor_add_one ((u : ℝ) * A.card)
          rw [hfl] at hlt'
          simpa [Nat.cast_add, Nat.cast_one] using hlt'
        exact ⟨(div_le_iff₀ hcard_pos).mpr h1, (lt_div_iff₀ hcard_pos).mpr h2⟩
      · rintro ⟨h1, h2⟩
        have h1' : (i : ℝ) ≤ (u : ℝ) * A.card := (div_le_iff₀ hcard_pos).mp h1
        have h2' : (u : ℝ) * A.card < (i : ℝ) + 1 := by
          simpa [Nat.cast_add, Nat.cast_one] using (lt_div_iff₀ hcard_pos).mp h2
        have hfl : Nat.floor ((u : ℝ) * A.card) = i := (Nat.floor_eq_iff hfl_nn).mpr ⟨h1', h2'⟩
        omega
    · intro hieq
      ext u
      simp only [Set.mem_setOf_eq, pickUnif]
      have hidx_eq :
          (L[min (Nat.floor ((u : ℝ) * (A.card : ℝ))) (A.card - 1)]'(by rw [hlen]; omega) = a) ↔
          min (Nat.floor ((u : ℝ) * (A.card : ℝ))) (A.card - 1) = i := by
        rw [← hLi]
        exact List.Nodup.getElem_inj_iff hnodup
      rw [hidx_eq]
      have hfl_nn : 0 ≤ (u : ℝ) * A.card := mul_nonneg u.2.1 (le_of_lt hcard_pos)
      constructor
      · intro hmin
        have hge : i ≤ Nat.floor ((u : ℝ) * A.card) := by omega
        have h1 : (i : ℝ) ≤ (u : ℝ) * A.card :=
          le_trans (Nat.cast_le.mpr hge) (Nat.floor_le hfl_nn)
        exact ⟨(div_le_iff₀ hcard_pos).mpr h1, u.2.2⟩
      · rintro ⟨h1, _⟩
        have h1' : (i : ℝ) ≤ (u : ℝ) * A.card := (div_le_iff₀ hcard_pos).mp h1
        have hge : i ≤ Nat.floor ((u : ℝ) * A.card) := Nat.le_floor h1'
        omega

lemma measurable_pickUnif {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty) :
    Measurable (pickUnif A hA) := by
  refine measurable_to_discrete fun a => ?_
  by_cases ha : a ∈ A
  · obtain ⟨i, _, h1, h2⟩ := (pickUnif_preimage_eq A hA a).2 ha
    by_cases hlt : i + 1 < A.card
    · rw [show pickUnif A hA ⁻¹' {a} = {u | pickUnif A hA u = a} from rfl, h1 hlt]
      exact (measurableSet_le measurable_const measurable_subtype_coe).inter
        (measurableSet_lt measurable_subtype_coe measurable_const)
    · have heq : i + 1 = A.card := by omega
      rw [show pickUnif A hA ⁻¹' {a} = {u | pickUnif A hA u = a} from rfl, h2 heq]
      exact (measurableSet_le measurable_const measurable_subtype_coe).inter
        (measurableSet_le measurable_subtype_coe measurable_const)
  · rw [show pickUnif A hA ⁻¹' {a} = {u | pickUnif A hA u = a} from rfl,
      (pickUnif_preimage_eq A hA a).1 ha]
    exact MeasurableSet.empty

lemma μUnit_pickUnif {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty) (a : Fin n) :
    μUnit {u : unitInterval | pickUnif A hA u = a} =
      if a ∈ A then ENNReal.ofReal (1 / (A.card : ℝ)) else 0 := by
  by_cases ha : a ∈ A
  · simp only [ha, ↓reduceIte]
    obtain ⟨i, _, h1, h2⟩ := (pickUnif_preimage_eq A hA a).2 ha
    have hcard_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hA)
    by_cases hlt : i + 1 < A.card
    · rw [h1 hlt, μUnit_Ico (div_nonneg (Nat.cast_nonneg i) (le_of_lt hcard_pos))
        ((div_le_one hcard_pos).mpr (by exact_mod_cast le_of_lt hlt))]
      congr 1
      have hne : (A.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
      push_cast; field_simp [hne]; ring
    · have heq : i + 1 = A.card := by omega
      rw [h2 heq, μUnit_Icc (div_nonneg (Nat.cast_nonneg i) (le_of_lt hcard_pos)) le_rfl]
      congr 1
      have hne : (A.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
      have hcast : (i : ℝ) + 1 = (A.card : ℝ) := by exact_mod_cast heq
      field_simp [hne]; linarith
  · simp only [ha, ↓reduceIte]
    rw [(pickUnif_preimage_eq A hA a).1 ha, measure_empty]

-- Section 2.5: Discrete countable PolicyParam and exact Algorithm 2 policy

structure PolicyParam : Type where
  Ns : ℕ
  Ng : ℕ
  Ms : {A : Finset (Action .s) // A.Nonempty}
  Mg : {B : Finset (Action .g) // B.Nonempty}
  deriving DecidableEq

instance : MeasurableSpace PolicyParam := ⊤

instance : DiscreteMeasurableSpace PolicyParam := ⟨fun _ => trivial⟩

instance : Countable PolicyParam := by
  have hinj : Function.Injective (fun p : PolicyParam => (p.Ns, p.Ng, p.Ms, p.Mg)) := by
    rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  exact hinj.countable

def epsOfCount (n : ℕ) : ℝ :=
  (1 + (n : ℝ)) ^ (-theta)

lemma epsOfCount_pos (n : ℕ) : 0 < epsOfCount n := by
  unfold epsOfCount
  exact Real.rpow_pos_of_pos (by positivity) _

lemma epsOfCount_le_one (n : ℕ) : epsOfCount n ≤ 1 := by
  unfold epsOfCount
  have h1 : (1 : ℝ) ≤ 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hneg : -theta ≤ 0 := by norm_num [theta]
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 hneg

def paramEps (θ : PolicyParam) : State → ℝ
  | .s => epsOfCount θ.Ns
  | .g => epsOfCount θ.Ng
  | .perp => 1

lemma paramEps_pos (θ : PolicyParam) (x : State) : 0 < paramEps θ x := by
  cases x
  · exact epsOfCount_pos θ.Ns
  · exact epsOfCount_pos θ.Ng
  · norm_num [paramEps]

lemma paramEps_le_one (θ : PolicyParam) (x : State) : paramEps θ x ≤ 1 := by
  cases x
  · exact epsOfCount_le_one θ.Ns
  · exact epsOfCount_le_one θ.Ng
  · norm_num [paramEps]

def paramGreedy (θ : PolicyParam) : (x : State) → {A : Finset (Action x) // A.Nonempty}
  | .s => θ.Ms
  | .g => θ.Mg
  | .perp => ⟨Finset.univ, Finset.univ_nonempty⟩

def policyOf (θ : PolicyParam) : Policy := fun x a =>
  let eps := paramEps θ x
  let M := (paramGreedy θ x).1
  eps / (Fintype.card (Action x) : ℝ) +
    (1 - eps) * (if a ∈ M then 1 / (M.card : ℝ) else 0)

lemma isStochasticPolicy_policyOf (θ : PolicyParam) : IsStochasticPolicy (policyOf θ) := by
  constructor
  · intro x a
    unfold policyOf
    dsimp only
    have h1 : 0 ≤ paramEps θ x := le_of_lt (paramEps_pos θ x)
    have h2 : 0 ≤ 1 - paramEps θ x := by linarith [paramEps_le_one θ x]
    have h3 : (0 : ℝ) ≤ Fintype.card (Action x) := Nat.cast_nonneg _
    have h4 : 0 ≤ (if a ∈ (paramGreedy θ x).1 then 1 / ((paramGreedy θ x).1.card : ℝ) else 0) := by
      split_ifs
      · positivity
      · exact le_rfl
    exact add_nonneg (div_nonneg h1 h3) (mul_nonneg h2 h4)
  · intro x
    unfold policyOf
    dsimp only
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_pos : (Fintype.card (Action x) : ℝ) ≠ 0 := by
      cases x <;> norm_num
    have hfirst : (Fintype.card (Action x) : ℝ) * (paramEps θ x / (Fintype.card (Action x) : ℝ)) =
        paramEps θ x := by field_simp [hcard_pos]
    have hM_pos : ((paramGreedy θ x).1.card : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (Finset.Nonempty.card_pos (paramGreedy θ x).2))
    have hsecond :
        (∑ a : Action x, (1 - paramEps θ x) *
          (if a ∈ (paramGreedy θ x).1 then 1 / ((paramGreedy θ x).1.card : ℝ) else 0)) =
        1 - paramEps θ x := by
      rw [← Finset.mul_sum]
      have hsum : (∑ a : Action x, if a ∈ (paramGreedy θ x).1 then 1 / ((paramGreedy θ x).1.card : ℝ) else 0) = 1 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        field_simp [hM_pos]
      rw [hsum, mul_one]
    rw [hfirst, hsecond]
    ring

-- Joint measurability helper for countable discrete parameter
lemma measurable_prod_of_countable_left {α β γ : Type*}
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    [MeasurableSpace β] [MeasurableSpace γ]
    {f : α × β → γ} (hf : ∀ a : α, Measurable (fun b => f (a, b))) :
    Measurable f := by
  intro s hs
  have heq : f ⁻¹' s = ⋃ a : α, ({a} : Set α) ×ˢ ((fun b => f (a, b)) ⁻¹' s) := by
    ext ⟨a, b⟩
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun a => (MeasurableSet.of_discrete).prod (hf a hs)

-- Section 2.6: Single-episode rollout mechanics on EpSpace

def initState (u : unitInterval) : State :=
  if (u : ℝ) < mu_s then .s
  else if (u : ℝ) < mu_s + mu_g then .g
  else .perp

lemma measurable_initState : Measurable initState := by
  refine measurable_to_discrete fun x => ?_
  have hm1 : MeasurableSet {u : unitInterval | (u : ℝ) < mu_s} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  have hm2 : MeasurableSet {u : unitInterval | (u : ℝ) < mu_s + mu_g} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  cases x with
  | s =>
    have heq : initState ⁻¹' {.s} = {u : unitInterval | (u : ℝ) < mu_s} := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, initState]
      split_ifs <;> simp_all
    rw [heq]; exact hm1
  | g =>
    have heq : initState ⁻¹' {.g} =
        {u : unitInterval | (u : ℝ) < mu_s}ᶜ ∩ {u : unitInterval | (u : ℝ) < mu_s + mu_g} := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        Set.mem_compl_iff, Set.mem_setOf_eq, initState]
      split_ifs <;> simp_all
    rw [heq]; exact hm1.compl.inter hm2
  | perp =>
    have heq : initState ⁻¹' {.perp} =
        {u : unitInterval | (u : ℝ) < mu_s}ᶜ ∩ {u : unitInterval | (u : ℝ) < mu_s + mu_g}ᶜ := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        Set.mem_compl_iff, Set.mem_setOf_eq, initState]
      split_ifs <;> simp_all
    rw [heq]; exact hm1.compl.inter hm2.compl

lemma μUnit_initState (x : State) :
    μUnit {u : unitInterval | initState u = x} = ENNReal.ofReal (mu0 x) := by
  cases x with
  | s =>
    have heq : {u : unitInterval | initState u = .s} = {u : unitInterval | (u : ℝ) < mu_s} := by
      ext u; simp only [Set.mem_setOf_eq, initState]; split_ifs <;> simp_all
    rw [heq, μUnit_Iio (by norm_num [mu_s])]; rfl
  | g =>
    have heq : {u : unitInterval | initState u = .g} =
        {u : unitInterval | mu_s ≤ (u : ℝ) ∧ (u : ℝ) < mu_s + mu_g} := by
      ext u; unfold initState; by_cases h1 : (u : ℝ) < mu_s
      · simp [h1, not_le_of_gt h1]
      · have hle : mu_s ≤ (u : ℝ) := le_of_not_gt h1
        by_cases h2 : (u : ℝ) < mu_s + mu_g <;> simp [h1, h2, hle]
    rw [heq, μUnit_Ico (by norm_num [mu_s]) (by norm_num [mu_s, mu_g])]
    simp [mu0]
  | perp =>
    have heq : {u : unitInterval | initState u = .perp} =
        {u : unitInterval | mu_s + mu_g ≤ (u : ℝ)} := by
      ext u; unfold initState
      by_cases h1 : (u : ℝ) < mu_s
      · have hlt : (u : ℝ) < mu_s + mu_g := by unfold mu_g at *; linarith
        simp [h1, not_le_of_gt hlt]
      · by_cases h2 : (u : ℝ) < mu_s + mu_g
        · simp [h1, h2, not_le_of_gt h2]
        · simp [h1, h2, le_of_not_gt h2]
    rw [heq, μUnit_Ici (by norm_num [mu_s, mu_g])]
    congr 1; norm_num [mu0, mu_s, mu_g, mu_perp]

def stepExplore (θ : PolicyParam) (x : State) (u : unitInterval) : Bool :=
  decide ((u : ℝ) < paramEps θ x)

def stepAction (θ : PolicyParam) : (x : State) → unitInterval → unitInterval → Action x
  | .s, uExp, uAct =>
      if stepExplore θ .s uExp then
        pickUnif Finset.univ Finset.univ_nonempty uAct
      else
        pickUnif θ.Ms.1 θ.Ms.2 uAct
  | .g, uExp, uAct =>
      if stepExplore θ .g uExp then
        pickUnif Finset.univ Finset.univ_nonempty uAct
      else
        pickUnif θ.Mg.1 θ.Mg.2 uAct
  | .perp, _, _ => 0

def stepNext (x : State) (a : Action x) (uTr : unitInterval) : State :=
  match x with
  | .s => if a = 0 then .g else if (uTr : ℝ) < qProb then .g else .perp
  | .g => if a = 0 then .s else .perp
  | .perp => .perp

lemma validTransition_stepNext (x : State) (a : Action x) (uTr : unitInterval) :
    ValidTransition x a (stepNext x a uTr) := by
  cases x with
  | s =>
    by_cases ha : a = 0
    · simp [ValidTransition, transProb, stepNext, ha]
    · by_cases hq : (uTr : ℝ) < qProb
      · simp [ValidTransition, transProb, stepNext, ha, hq]; norm_num [qProb]
      · simp [ValidTransition, transProb, stepNext, ha, hq]; norm_num [qProb]
  | g =>
    by_cases ha : a = 0 <;> simp [ValidTransition, transProb, stepNext, ha]
  | perp =>
    simp [ValidTransition, transProb, stepNext]

lemma μUnit_stepNext (x : State) (a : Action x) (y : State) :
    μUnit {u : unitInterval | stepNext x a u = y} = ENNReal.ofReal (transProb x a y) := by
  cases x with
  | s =>
    by_cases ha : a = 0
    · subst ha
      cases y <;> simp [stepNext, transProb, measure_univ]
    · cases y with
      | s =>
        have hempty : {u : unitInterval | stepNext .s a u = .s} = ∅ := by
          ext u; simp [stepNext, ha]; split_ifs <;> decide
        rw [hempty, measure_empty]; simp [transProb, ha]
      | g =>
        have heq : {u : unitInterval | stepNext .s a u = .g} = {u : unitInterval | (u : ℝ) < qProb} := by
          ext u; simp [stepNext, ha]
        rw [heq, μUnit_Iio (by norm_num [qProb])]
        simp [transProb, ha]
      | perp =>
        have heq : {u : unitInterval | stepNext .s a u = .perp} = {u : unitInterval | qProb ≤ (u : ℝ)} := by
          ext u; simp [stepNext, ha]
        rw [heq, μUnit_Ici (by norm_num [qProb])]
        simp [transProb, ha]
  | g =>
    by_cases ha : a = 0
    · subst ha; cases y <;> simp [stepNext, transProb, measure_univ]
    · cases y <;> simp [stepNext, transProb, ha, measure_univ]
  | perp =>
    cases y <;> simp [stepNext, transProb, measure_univ]

lemma μUnit_stepExplore (θ : PolicyParam) (x : State) :
    μUnit {u : unitInterval | stepExplore θ x u = true} = ENNReal.ofReal (paramEps θ x) := by
  have heq : {u : unitInterval | stepExplore θ x u = true} =
      {u : unitInterval | (u : ℝ) < paramEps θ x} := by
    ext u; simp [stepExplore]
  rw [heq, μUnit_Iio (paramEps_le_one θ x)]

lemma μUnit_stepExplore_false (θ : PolicyParam) (x : State) :
    μUnit {u : unitInterval | stepExplore θ x u = false} = ENNReal.ofReal (1 - paramEps θ x) := by
  have heq : {u : unitInterval | stepExplore θ x u = false} =
      {u : unitInterval | paramEps θ x ≤ (u : ℝ)} := by
    ext u; simp [stepExplore]
  rw [heq, μUnit_Ici (le_of_lt (paramEps_pos θ x))]

-- Step-by-step rollout starting from an arbitrary initial state x0
def rolloutStateFrom (θ : PolicyParam) (x₀ : State) (e : EpSpace) : ℕ → State
  | 0 => x₀
  | m + 1 =>
      let xm := rolloutStateFrom θ x₀ e m
      let am := stepAction θ xm (e (some (m, 0))) (e (some (m, 1)))
      stepNext xm am (e (some (m, 2)))

def rolloutExploreFrom (θ : PolicyParam) (x₀ : State) (e : EpSpace) (m : ℕ) : Bool :=
  stepExplore θ (rolloutStateFrom θ x₀ e m) (e (some (m, 0)))

def rolloutActionFrom (θ : PolicyParam) (x₀ : State) (e : EpSpace) (m : ℕ) :
    Action (rolloutStateFrom θ x₀ e m) :=
  stepAction θ (rolloutStateFrom θ x₀ e m) (e (some (m, 0))) (e (some (m, 1)))

def rolloutSAFrom (θ : PolicyParam) (x₀ : State) (e : EpSpace) (m : ℕ) : SA :=
  ⟨rolloutStateFrom θ x₀ e m, rolloutActionFrom θ x₀ e m⟩

def rolloutRewardFrom (θ : PolicyParam) (x₀ : State) (e : EpSpace) (m : ℕ) : ℝ :=
  realizedReward (rolloutStateFrom θ x₀ e m) (rolloutActionFrom θ x₀ e m)
    (unitNoise (e (some (m, 3))))

def rolloutReturnFrom (θ : PolicyParam) (x₀ : State) (e : EpSpace) (m : ℕ) : ℝ :=
  ∑' r : ℕ, gamma ^ r * rolloutRewardFrom θ x₀ e (m + r)

-- Full rollout starting from initState (e none) ~ mu0
def rolloutState (θ : PolicyParam) (e : EpSpace) (m : ℕ) : State :=
  rolloutStateFrom θ (initState (e none)) e m

def rolloutExplore (θ : PolicyParam) (e : EpSpace) (m : ℕ) : Bool :=
  rolloutExploreFrom θ (initState (e none)) e m

def rolloutAction (θ : PolicyParam) (e : EpSpace) (m : ℕ) : Action (rolloutState θ e m) :=
  rolloutActionFrom θ (initState (e none)) e m

def rolloutSA (θ : PolicyParam) (e : EpSpace) (m : ℕ) : SA :=
  rolloutSAFrom θ (initState (e none)) e m

def rolloutReward (θ : PolicyParam) (e : EpSpace) (m : ℕ) : ℝ :=
  rolloutRewardFrom θ (initState (e none)) e m

def rolloutReturn (θ : PolicyParam) (e : EpSpace) (m : ℕ) : ℝ :=
  rolloutReturnFrom θ (initState (e none)) e m

-- Shift operator on EpSpace (for Markov property)
def epShift (e : EpSpace) : EpSpace
  | none => e none
  | some (m, j) => e (some (m + 1, j))

lemma rolloutStateFrom_succ (θ : PolicyParam) (x₀ : State) (e : EpSpace) (m : ℕ) :
    rolloutStateFrom θ x₀ e (m + 1) =
      rolloutStateFrom θ (stepNext x₀ (stepAction θ x₀ (e (some (0, 0))) (e (some (0, 1))))
        (e (some (0, 2)))) (epShift e) m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change stepNext (rolloutStateFrom θ x₀ e (k + 1))
      (stepAction θ (rolloutStateFrom θ x₀ e (k + 1)) (e (some (k + 1, 0))) (e (some (k + 1, 1))))
      (e (some (k + 1, 2))) = _
    rw [ih]
    rfl

lemma rolloutSAFrom_succ (θ : PolicyParam) (x₀ : State) (e : EpSpace) (m : ℕ) :
    rolloutSAFrom θ x₀ e (m + 1) =
      rolloutSAFrom θ (stepNext x₀ (stepAction θ x₀ (e (some (0, 0))) (e (some (0, 1))))
        (e (some (0, 2)))) (epShift e) m := by
  unfold rolloutSAFrom rolloutActionFrom
  have hgen : ∀ (x₁ x₂ : State) (u0 u1 : unitInterval), x₁ = x₂ →
      (⟨x₁, stepAction θ x₁ u0 u1⟩ : SA) = ⟨x₂, stepAction θ x₂ u0 u1⟩ := by
    rintro x₁ _ u0 u1 rfl; rfl
  exact hgen _ _ _ _ (rolloutStateFrom_succ θ x₀ e m)

lemma rolloutRewardFrom_succ (θ : PolicyParam) (x₀ : State) (e : EpSpace) (m : ℕ) :
    rolloutRewardFrom θ x₀ e (m + 1) =
      rolloutRewardFrom θ (stepNext x₀ (stepAction θ x₀ (e (some (0, 0))) (e (some (0, 1))))
        (e (some (0, 2)))) (epShift e) m := by
  unfold rolloutRewardFrom rolloutActionFrom
  have hgen : ∀ (x₁ x₂ : State) (u0 u1 u3 : unitInterval), x₁ = x₂ →
      realizedReward x₁ (stepAction θ x₁ u0 u1) (unitNoise u3) =
      realizedReward x₂ (stepAction θ x₂ u0 u1) (unitNoise u3) := by
    rintro x₁ _ u0 u1 u3 rfl; rfl
  exact hgen _ _ _ _ _ (rolloutStateFrom_succ θ x₀ e m)

-- Pointwise bounds on rollout rewards and returns
lemma abs_rolloutRewardFrom_le (θ : PolicyParam) (x₀ : State) (e : EpSpace) (m : ℕ) :
    |rolloutRewardFrom θ x₀ e m| ≤ R_max :=
  abs_realizedReward_le _ _ (abs_unitNoise_le_eta _)

lemma abs_rolloutReturnFrom_le (θ : PolicyParam) (x₀ : State) (e : EpSpace) (m : ℕ) :
    |rolloutReturnFrom θ x₀ e m| ≤ B_max :=
  abs_tsum_discounted_le_B_max (fun r => abs_rolloutRewardFrom_le θ x₀ e (m + r))

lemma rolloutReturnFrom_le_superharmonic (θ : PolicyParam) (x₀ : State) (e : EpSpace) (m : ℕ) :
    rolloutReturnFrom θ x₀ e m ≤ superharmonicV (rolloutStateFrom θ x₀ e m) := by
  unfold rolloutReturnFrom rolloutRewardFrom
  exact pathwise_return_le_superharmonic
    (S := fun r => rolloutStateFrom θ x₀ e (m + r))
    (A := fun r => rolloutActionFrom θ x₀ e (m + r))
    (noise := fun r => unitNoise (e (some (m + r, 3))))
    (fun r => validTransition_stepNext _ _ _)
    (fun r => abs_unitNoise_le_eta _)

-- First-visit predicates and first-visit return G(x, a)
def visitedFrom (θ : PolicyParam) (x₀ : State) (e : EpSpace) (p : SA) : Prop :=
  ∃ m : ℕ, rolloutSAFrom θ x₀ e m = p

def visited (θ : PolicyParam) (e : EpSpace) (p : SA) : Prop :=
  visitedFrom θ (initState (e none)) e p

def firstVisitInd (θ : PolicyParam) (e : EpSpace) (p : SA) : ℝ :=
  by classical exact if visited θ e p then 1 else 0

def firstVisitReturn (θ : PolicyParam) (e : EpSpace) (p : SA) : ℝ :=
  by classical exact if h : visited θ e p then rolloutReturn θ e (Nat.find h) else 0

lemma abs_firstVisitReturn_le (θ : PolicyParam) (e : EpSpace) (p : SA) :
    |firstVisitReturn θ e p| ≤ B_max := by
  unfold firstVisitReturn
  classical
  split_ifs
  · exact abs_rolloutReturnFrom_le θ (initState (e none)) e _
  · rw [abs_zero, B_max_val]; norm_num

-- Measurability of rollout observables (for fixed θ, hence jointly via Countable PolicyParam)
lemma measurable_stepExplore (θ : PolicyParam) (x : State) :
    Measurable (stepExplore θ x) := by
  refine measurable_to_discrete fun b => ?_
  cases b
  · have heq : stepExplore θ x ⁻¹' {false} = {u : unitInterval | ¬ ((u : ℝ) < paramEps θ x)} := by
      ext u; simp [stepExplore]
    rw [heq]; exact (measurableSet_lt measurable_subtype_coe measurable_const).compl
  · have heq : stepExplore θ x ⁻¹' {true} = {u : unitInterval | (u : ℝ) < paramEps θ x} := by
      ext u; simp [stepExplore]
    rw [heq]; exact measurableSet_lt measurable_subtype_coe measurable_const

lemma measurable_stepAction_pair (θ : PolicyParam) (x : State) :
    Measurable (fun p : unitInterval × unitInterval => stepAction θ x p.1 p.2) := by
  cases x with
  | s =>
    refine measurable_to_discrete fun a => ?_
    have heq : (fun p : unitInterval × unitInterval => stepAction θ .s p.1 p.2) ⁻¹' {a} =
        ({u | stepExplore θ .s u = true} ×ˢ {u | pickUnif Finset.univ Finset.univ_nonempty u = a}) ∪
        ({u | stepExplore θ .s u = false} ×ˢ {u | pickUnif θ.Ms.1 θ.Ms.2 u = a}) := by
      ext ⟨u1, u2⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_prod,
        Set.mem_setOf_eq, stepAction]
      cases stepExplore θ .s u1 <;> simp
    rw [heq]
    refine (MeasurableSet.prod ?_ ?_).union (MeasurableSet.prod ?_ ?_)
    · exact measurable_stepExplore θ .s (MeasurableSet.singleton true)
    · exact measurable_pickUnif Finset.univ Finset.univ_nonempty (MeasurableSet.singleton a)
    · exact measurable_stepExplore θ .s (MeasurableSet.singleton false)
    · exact measurable_pickUnif θ.Ms.1 θ.Ms.2 (MeasurableSet.singleton a)
  | g =>
    refine measurable_to_discrete fun a => ?_
    have heq : (fun p : unitInterval × unitInterval => stepAction θ .g p.1 p.2) ⁻¹' {a} =
        ({u | stepExplore θ .g u = true} ×ˢ {u | pickUnif Finset.univ Finset.univ_nonempty u = a}) ∪
        ({u | stepExplore θ .g u = false} ×ˢ {u | pickUnif θ.Mg.1 θ.Mg.2 u = a}) := by
      ext ⟨u1, u2⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_prod,
        Set.mem_setOf_eq, stepAction]
      cases stepExplore θ .g u1 <;> simp
    rw [heq]
    refine (MeasurableSet.prod ?_ ?_).union (MeasurableSet.prod ?_ ?_)
    · exact measurable_stepExplore θ .g (MeasurableSet.singleton true)
    · exact measurable_pickUnif Finset.univ Finset.univ_nonempty (MeasurableSet.singleton a)
    · exact measurable_stepExplore θ .g (MeasurableSet.singleton false)
    · exact measurable_pickUnif θ.Mg.1 θ.Mg.2 (MeasurableSet.singleton a)
  | perp =>
    refine measurable_to_discrete fun a => ?_
    have hconst : ∀ p : unitInterval × unitInterval, stepAction θ .perp p.1 p.2 = a := fun p =>
      Subsingleton.elim _ _
    have heq : (fun p : unitInterval × unitInterval => stepAction θ .perp p.1 p.2) ⁻¹' {a} = Set.univ := by
      ext p; simp [hconst p]
    rw [heq]; exact MeasurableSet.univ

lemma measurable_stepNext (x : State) (a : Action x) :
    Measurable (stepNext x a) := by
  cases x with
  | s =>
    by_cases ha : a = 0
    · subst ha
      have hconst : stepNext .s 0 = fun _ => .g := rfl
      rw [hconst]; exact measurable_const
    · refine measurable_to_discrete fun y => ?_
      cases y with
      | s =>
        have : stepNext .s a ⁻¹' {.s} = ∅ := by ext u; simp [stepNext, ha]; split_ifs <;> decide
        rw [this]; exact MeasurableSet.empty
      | g =>
        have : stepNext .s a ⁻¹' {.g} = {u : unitInterval | (u : ℝ) < qProb} := by
          ext u; simp [stepNext, ha]
        rw [this]; exact measurableSet_lt measurable_subtype_coe measurable_const
      | perp =>
        have : stepNext .s a ⁻¹' {.perp} = {u : unitInterval | ¬ ((u : ℝ) < qProb)} := by
          ext u; simp [stepNext, ha]
        rw [this]; exact (measurableSet_lt measurable_subtype_coe measurable_const).compl
  | g =>
    have hconst : stepNext .g a = fun _ => if a = 0 then .s else .perp := rfl
    rw [hconst]; exact measurable_const
  | perp =>
    have hconst : stepNext .perp a = fun _ => .perp := rfl
    rw [hconst]; exact measurable_const

lemma measurable_rolloutStateFrom_and_SAFrom (θ : PolicyParam) (x₀ : State) (m : ℕ) :
    Measurable (fun e : EpSpace => rolloutStateFrom θ x₀ e m) ∧
    Measurable (fun e : EpSpace => rolloutSAFrom θ x₀ e m) := by
  have hmS : ∀ k : ℕ, Measurable (fun e : EpSpace => rolloutStateFrom θ x₀ e k) := by
    intro k
    induction k with
    | zero => exact measurable_const
    | succ n ih =>
      refine measurable_to_discrete fun y => ?_
      have heq : (fun e : EpSpace => rolloutStateFrom θ x₀ e (n + 1)) ⁻¹' {y} =
          ⋃ x : State, ⋃ a : Action x,
            ({e : EpSpace | rolloutStateFrom θ x₀ e n = x} ∩
             {e : EpSpace | stepAction θ x (e (some (n, 0))) (e (some (n, 1))) = a} ∩
             {e : EpSpace | stepNext x a (e (some (n, 2))) = y}) := by
        ext e
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_setOf_eq]
        constructor
        · intro hy
          refine ⟨rolloutStateFrom θ x₀ e n, rolloutActionFrom θ x₀ e n, ⟨rfl, rfl⟩, hy⟩
        · rintro ⟨x, a, ⟨hx, ha⟩, hy⟩
          change stepNext (rolloutStateFrom θ x₀ e n)
            (stepAction θ (rolloutStateFrom θ x₀ e n) (e (some (n, 0))) (e (some (n, 1))))
            (e (some (n, 2))) = y
          subst hx; rw [ha]; exact hy
      rw [heq]
      refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun a => ?_
      refine ((ih (MeasurableSet.singleton x)).inter ?_).inter ?_
      · have hm01 : Measurable (fun e : EpSpace => (e (some (n, 0)), e (some (n, 1)))) :=
          (measurable_pi_apply (some (n, 0) : Slot)).prodMk (measurable_pi_apply (some (n, 1) : Slot))
        cases x
        · exact ((measurable_stepAction_pair θ .s).comp hm01) (MeasurableSet.singleton a)
        · exact ((measurable_stepAction_pair θ .g).comp hm01) (MeasurableSet.singleton a)
        · exact ((measurable_stepAction_pair θ .perp).comp hm01) (MeasurableSet.singleton a)
      · exact ((measurable_stepNext x a).comp (measurable_pi_apply (some (n, 2) : Slot)))
          (MeasurableSet.singleton y)
  refine ⟨hmS m, ?_⟩
  refine measurable_to_discrete fun p => ?_
  have heq : (fun e : EpSpace => rolloutSAFrom θ x₀ e m) ⁻¹' {p} =
      {e : EpSpace | rolloutStateFrom θ x₀ e m = p.1} ∩
      {e : EpSpace | stepAction θ p.1 (e (some (m, 0))) (e (some (m, 1))) = p.2} := by
    ext e
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_setOf_eq,
      rolloutSAFrom, rolloutActionFrom]
    rcases p with ⟨x, a⟩
    constructor
    · intro h
      have h1 : rolloutStateFrom θ x₀ e m = x := congrArg Sigma.fst h
      refine ⟨h1, ?_⟩
      cases h1; simpa using h
    · rintro ⟨h1, h2⟩
      cases h1; simp [h2]
  rw [heq]
  refine (hmS m (MeasurableSet.singleton p.1)).inter ?_
  have hm01 : Measurable (fun e : EpSpace => (e (some (m, 0)), e (some (m, 1)))) :=
    (measurable_pi_apply (some (m, 0) : Slot)).prodMk (measurable_pi_apply (some (m, 1) : Slot))
  rcases p with ⟨x, a⟩
  cases x
  · exact ((measurable_stepAction_pair θ .s).comp hm01) (MeasurableSet.singleton a)
  · exact ((measurable_stepAction_pair θ .g).comp hm01) (MeasurableSet.singleton a)
  · exact ((measurable_stepAction_pair θ .perp).comp hm01) (MeasurableSet.singleton a)

lemma measurable_rolloutSA (θ : PolicyParam) (m : ℕ) :
    Measurable (fun e : EpSpace => rolloutSA θ e m) := by
  refine measurable_to_discrete fun p => ?_
  have heq : (fun e : EpSpace => rolloutSA θ e m) ⁻¹' {p} =
      ⋃ x₀ : State, ({e : EpSpace | initState (e none) = x₀} ∩
        {e : EpSpace | rolloutSAFrom θ x₀ e m = p}) := by
    ext e
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_setOf_eq, rolloutSA]
    constructor
    · intro h; exact ⟨initState (e none), rfl, h⟩
    · rintro ⟨x₀, hx₀, h⟩; rw [hx₀]; exact h
  rw [heq]
  exact MeasurableSet.iUnion fun x₀ =>
    ((measurable_initState.comp (measurable_pi_apply none)) (MeasurableSet.singleton x₀)).inter
      ((measurable_rolloutStateFrom_and_SAFrom θ x₀ m).2 (MeasurableSet.singleton p))

lemma measurable_rolloutState (θ : PolicyParam) (m : ℕ) :
    Measurable (fun e : EpSpace => rolloutState θ e m) :=
  measurable_to_discrete fun x => by
    have heq : (fun e : EpSpace => rolloutState θ e m) ⁻¹' {x} =
        ⋃ a : Action x, (fun e : EpSpace => rolloutSA θ e m) ⁻¹' {⟨x, a⟩} := by
      ext e
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, rolloutSA,
        rolloutState, rolloutSAFrom]
      constructor
      · intro hx
        refine ⟨hx ▸ rolloutAction θ e m, ?_⟩
        cases hx; rfl
      · rintro ⟨a, ha⟩
        exact congrArg Sigma.fst ha
    rw [heq]
    exact MeasurableSet.iUnion fun a => measurable_rolloutSA θ m (MeasurableSet.singleton (⟨x, a⟩ : SA))

lemma measurable_rolloutExplore (θ : PolicyParam) (m : ℕ) :
    Measurable (fun e : EpSpace => rolloutExplore θ e m) := by
  refine measurable_to_discrete fun b => ?_
  have heq : (fun e : EpSpace => rolloutExplore θ e m) ⁻¹' {b} =
      ⋃ x : State, ({e : EpSpace | rolloutState θ e m = x} ∩
        {e : EpSpace | stepExplore θ x (e (some (m, 0))) = b}) := by
    ext e
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_setOf_eq, rolloutExplore, rolloutExploreFrom, rolloutState]
    constructor
    · intro hb; exact ⟨rolloutStateFrom θ (initState (e none)) e m, rfl, hb⟩
    · rintro ⟨x, hx, hb⟩; rw [hx]; exact hb
  rw [heq]
  exact MeasurableSet.iUnion fun x =>
    (measurable_rolloutState θ m (MeasurableSet.singleton x)).inter
      ((measurable_stepExplore θ x).comp (measurable_pi_apply (some (m, 0)))
        (MeasurableSet.singleton b))

lemma measurable_rolloutRewardFrom (θ : PolicyParam) (x₀ : State) (m : ℕ) :
    Measurable (fun e : EpSpace => rolloutRewardFrom θ x₀ e m) := by
  have hfn : Measurable (fun p : SA × ℝ => realizedReward p.1.1 p.1.2 p.2) := by
    refine measurable_prod_of_countable_left fun p => ?_
    rcases p with ⟨x, a⟩
    cases x with
    | s =>
      by_cases ha : a = 0
      · simp only [realizedReward, ha, ↓reduceIte]; exact measurable_const
      · simp only [realizedReward, ha, ↓reduceIte]; exact measurable_const.add measurable_id
    | g =>
      by_cases ha : a = 0
      · simp only [realizedReward, ha, ↓reduceIte]; exact measurable_const.add measurable_id
      · simp only [realizedReward, ha, ↓reduceIte]; exact measurable_const
    | perp => simp only [realizedReward]; exact measurable_const
  exact hfn.comp ((measurable_rolloutStateFrom_and_SAFrom θ x₀ m).2.prodMk
    (measurable_unitNoise.comp (measurable_pi_apply (some (m, 3) : Slot))))

lemma measurable_rolloutReward (θ : PolicyParam) (m : ℕ) :
    Measurable (fun e : EpSpace => rolloutReward θ e m) := by
  have hfn : Measurable (fun p : SA × ℝ => realizedReward p.1.1 p.1.2 p.2) := by
    refine measurable_prod_of_countable_left fun p => ?_
    rcases p with ⟨x, a⟩
    cases x with
    | s =>
      by_cases ha : a = 0
      · simp only [realizedReward, ha, ↓reduceIte]; exact measurable_const
      · simp only [realizedReward, ha, ↓reduceIte]; exact measurable_const.add measurable_id
    | g =>
      by_cases ha : a = 0
      · simp only [realizedReward, ha, ↓reduceIte]; exact measurable_const.add measurable_id
      · simp only [realizedReward, ha, ↓reduceIte]; exact measurable_const
    | perp => simp only [realizedReward]; exact measurable_const
  exact hfn.comp ((measurable_rolloutSA θ m).prodMk
    (measurable_unitNoise.comp (measurable_pi_apply (some (m, 3) : Slot))))

lemma measurable_rolloutReturnFrom (θ : PolicyParam) (x₀ : State) (m : ℕ) :
    Measurable (fun e : EpSpace => rolloutReturnFrom θ x₀ e m) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N e => ∑ r ∈ Finset.range N, gamma ^ r * rolloutRewardFrom θ x₀ e (m + r))
    (fun N => Finset.measurable_sum _ fun r _ =>
      measurable_const.mul (measurable_rolloutRewardFrom θ x₀ (m + r))) ?_
  rw [tendsto_pi_nhds]
  intro e
  exact (summable_discounted_bounded (fun r => abs_rolloutRewardFrom_le θ x₀ e (m + r))).hasSum.tendsto_sum_nat

lemma measurable_rolloutReturn (θ : PolicyParam) (m : ℕ) :
    Measurable (fun e : EpSpace => rolloutReturn θ e m) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N e => ∑ r ∈ Finset.range N, gamma ^ r * rolloutReward θ e (m + r))
    (fun N => Finset.measurable_sum _ fun r _ =>
      measurable_const.mul (measurable_rolloutReward θ (m + r))) ?_
  rw [tendsto_pi_nhds]
  intro e
  exact (summable_discounted_bounded (fun r => abs_rolloutRewardFrom_le θ (initState (e none)) e (m + r))).hasSum.tendsto_sum_nat

lemma measurableSet_visitedFrom (θ : PolicyParam) (x₀ : State) (p : SA) :
    MeasurableSet {e : EpSpace | visitedFrom θ x₀ e p} := by
  have heq : {e : EpSpace | visitedFrom θ x₀ e p} =
      ⋃ m : ℕ, (fun e => rolloutSAFrom θ x₀ e m) ⁻¹' {p} := by
    ext e; simp [visitedFrom]
  rw [heq]
  exact MeasurableSet.iUnion fun m =>
    (measurable_rolloutStateFrom_and_SAFrom θ x₀ m).2 (MeasurableSet.singleton p)

lemma measurableSet_visited (θ : PolicyParam) (p : SA) :
    MeasurableSet {e : EpSpace | visited θ e p} := by
  have heq : {e : EpSpace | visited θ e p} =
      ⋃ m : ℕ, (fun e => rolloutSA θ e m) ⁻¹' {p} := by
    ext e; simp [visited, visitedFrom, rolloutSA]
  rw [heq]
  exact MeasurableSet.iUnion fun m => measurable_rolloutSA θ m (MeasurableSet.singleton p)

lemma measurableSet_firstVisit_eq (θ : PolicyParam) (p : SA) (m : ℕ) :
    MeasurableSet {e : EpSpace | ∃ h : visited θ e p, Nat.find h = m} := by
  classical
  have heq : {e : EpSpace | ∃ h : visited θ e p, Nat.find h = m} =
      ((fun e => rolloutSA θ e m) ⁻¹' {p}) ∩
      ⋂ j ∈ Finset.range m, ((fun e => rolloutSA θ e j) ⁻¹' {p})ᶜ := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_iInter, Set.mem_compl_iff, Finset.mem_range]
    constructor
    · rintro ⟨h, hm⟩
      refine ⟨hm ▸ Nat.find_spec h, fun j hj => ?_⟩
      exact Nat.find_min h (hm.symm ▸ hj)
    · rintro ⟨hm, hprev⟩
      have h : visited θ e p := ⟨m, hm⟩
      refine ⟨h, le_antisymm (Nat.find_min' h hm) ?_⟩
      by_contra hlt
      exact hprev (Nat.find h) (lt_of_not_ge hlt) (Nat.find_spec h)
  rw [heq]
  exact (measurable_rolloutSA θ m (MeasurableSet.singleton p)).inter
    (MeasurableSet.biInter (Finset.countable_toSet _) fun j _ =>
      (measurable_rolloutSA θ j (MeasurableSet.singleton p)).compl)

lemma measurable_firstVisitInd (θ : PolicyParam) (p : SA) :
    Measurable (fun e : EpSpace => firstVisitInd θ e p) := by
  unfold firstVisitInd
  classical
  exact measurable_const.ite (measurableSet_visited θ p) measurable_const

lemma measurable_firstVisitReturn (θ : PolicyParam) (p : SA) :
    Measurable (fun e : EpSpace => firstVisitReturn θ e p) := by
  classical
  have heq : (fun e : EpSpace => firstVisitReturn θ e p) =
      fun e => ∑' m : ℕ, ({e' | ∃ h : visited θ e' p, Nat.find h = m}).indicator
        (fun e' => rolloutReturn θ e' m) e := by
    funext e
    by_cases hv : visited θ e p
    · rw [tsum_eq_single (Nat.find hv)]
      · simp [firstVisitReturn, hv]
      · intro m hm
        have hnot : e ∉ {e' | ∃ h : visited θ e' p, Nat.find h = m} := by
          rintro ⟨h', heq'⟩; exact hm heq'.symm
        simp [hnot]
    · have hzero : (fun m : ℕ => ({e' | ∃ h : visited θ e' p, Nat.find h = m}).indicator
          (fun e' => rolloutReturn θ e' m) e) = fun _ => 0 := by
        funext m
        have hnot : e ∉ {e' | ∃ h : visited θ e' p, Nat.find h = m} := by
          rintro ⟨h', -⟩; exact hv h'
        simp [hnot]
      rw [hzero, tsum_zero]
      simp [firstVisitReturn, hv]
  rw [heq]
  refine measurable_of_tendsto_metrizable
    (f := fun N e => ∑ m ∈ Finset.range N,
      ({e' | ∃ h : visited θ e' p, Nat.find h = m}).indicator (fun e' => rolloutReturn θ e' m) e)
    (fun N => Finset.measurable_sum _ fun m _ =>
      (measurable_rolloutReturn θ m).indicator (measurableSet_firstVisit_eq θ p m)) ?_
  rw [tendsto_pi_nhds]
  intro e
  have hsum : Summable (fun m : ℕ =>
      ({e' | ∃ h : visited θ e' p, Nat.find h = m}).indicator (fun e' => rolloutReturn θ e' m) e) := by
    by_cases hv : visited θ e p
    · refine summable_of_ne_finset_zero (s := {Nat.find hv}) fun m hm => ?_
      have hne : m ≠ Nat.find hv := Finset.notMem_singleton.mp hm
      have hnot : e ∉ {e' | ∃ h : visited θ e' p, Nat.find h = m} := by
        rintro ⟨h', heq'⟩; exact hne heq'.symm
      simp [hnot]
    · refine summable_of_ne_finset_zero (s := ∅) fun m _ => ?_
      have hnot : e ∉ {e' | ∃ h : visited θ e' p, Nat.find h = m} := by
        rintro ⟨h', -⟩; exact hv h'
      simp [hnot]
  exact hsum.hasSum.tendsto_sum_nat

end Stage_S02_Space

-- ============================================================================
-- Stage S03a_Markov
-- ============================================================================
section Stage_S03a_Markov
open MeasureTheory Function
open scoped ENNReal

lemma μEp_eval_eq (s : Slot) {A : Set unitInterval} (hA : MeasurableSet A) :
    μEp {e : EpSpace | e s ∈ A} = μUnit A := by
  have heval := measurePreserving_eval_infinitePi (fun _ : Slot => μUnit) s
  exact heval.measure_preimage hA.nullMeasurableSet

lemma μEp_inter_of_split (p : Slot → Prop) [DecidablePred p]
    {A B : Set EpSpace} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA_dep : ∀ f g : EpSpace, (∀ s, p s → f s = g s) → (f ∈ A ↔ g ∈ A))
    (hB_dep : ∀ f g : EpSpace, (∀ s, ¬ p s → f s = g s) → (f ∈ B ↔ g ∈ B)) :
    μEp (A ∩ B) = μEp A * μEp B :=
  measure_inter_of_split (fun _ : Slot => μUnit) p hA hB hA_dep hB_dep

lemma integral_μEp_mul_of_split (p : Slot → Prop) [DecidablePred p]
    {F G : EpSpace → ℝ} (hF : Integrable F μEp) (hG : Integrable G μEp)
    (hF_dep : ∀ f g : EpSpace, (∀ s, p s → f s = g s) → F f = F g)
    (hG_dep : ∀ f g : EpSpace, (∀ s, ¬ p s → f s = g s) → G f = G g) :
    ∫ e : EpSpace, F e * G e ∂μEp = (∫ e : EpSpace, F e ∂μEp) * (∫ e : EpSpace, G e ∂μEp) :=
  integral_mul_of_split (fun _ : Slot => μUnit) p hF hG hF_dep hG_dep

-- Section 3.1: Shift measure-preservation and single-step marginals on EpSpace

def shiftSlot : Slot → Slot
  | none => none
  | some (m, j) => some (m + 1, j)

lemma shiftSlot_injective : Function.Injective shiftSlot := by
  intro s1 s2 h
  cases s1 with
  | none => cases s2 with | none => rfl | some p => cases h
  | some p1 =>
    cases s2 with
    | none => cases h
    | some p2 =>
      rcases p1 with ⟨m1, j1⟩
      rcases p2 with ⟨m2, j2⟩
      simp only [shiftSlot, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hm, rfl⟩
      have : m1 = m2 := by omega
      subst this; rfl

lemma epShift_eq (e : EpSpace) (s : Slot) : epShift e s = e (shiftSlot s) := by
  cases s with
  | none => rfl
  | some p => rfl

lemma measurable_epShift : Measurable epShift :=
  measurable_pi_lambda _ fun s => by
    simpa only [epShift_eq] using measurable_pi_apply (shiftSlot s)

lemma measurePreserving_epShift : MeasurePreserving epShift μEp μEp := by
  refine ⟨measurable_epShift, ?_⟩
  refine Measure.eq_infinitePi (fun _ : Slot => μUnit) fun s t ht => ?_
  rw [Measure.map_apply measurable_epShift (MeasurableSet.pi s.countable_toSet ht)]
  let s' : Finset Slot := s.image shiftSlot
  let t' : Slot → Set unitInterval := fun u =>
    if h : ∃ v ∈ s, shiftSlot v = u then t (Classical.choose h) else Set.univ
  have hpre : epShift ⁻¹' ((s : Set Slot).pi t) = (s' : Set Slot).pi t' := by
    ext e
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, s', Finset.mem_image, t']
    constructor
    · intro h u hu
      rcases hu with ⟨v, hv, rfl⟩
      have hex : ∃ w ∈ s, shiftSlot w = shiftSlot v := ⟨v, hv, rfl⟩
      rw [dif_pos hex]
      have hch : Classical.choose hex = v := shiftSlot_injective (Classical.choose_spec hex).2
      rw [hch]
      simpa only [epShift_eq] using h v hv
    · intro h v hv
      have hu : ∃ w ∈ s, shiftSlot w = shiftSlot v := ⟨v, hv, rfl⟩
      have h1 := h (shiftSlot v) hu
      rw [dif_pos hu] at h1
      have hch : Classical.choose hu = v := shiftSlot_injective (Classical.choose_spec hu).2
      rw [hch] at h1
      simpa only [epShift_eq] using h1
  have ht' : ∀ u ∈ s', MeasurableSet (t' u) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
    have hex : ∃ w ∈ s, shiftSlot w = shiftSlot v := ⟨v, hv, rfl⟩
    dsimp only [t']
    rw [dif_pos hex]
    exact ht _ (Classical.choose_spec hex).1
  rw [hpre, μEp, Measure.infinitePi_pi _ ht', Finset.prod_image (fun a _ b _ hab => shiftSlot_injective hab)]
  refine Finset.prod_congr rfl fun v hv => ?_
  have hex : ∃ w ∈ s, shiftSlot w = shiftSlot v := ⟨v, hv, rfl⟩
  dsimp only [t']
  rw [dif_pos hex]
  have hch : Classical.choose hex = v := shiftSlot_injective (Classical.choose_spec hex).2
  rw [hch]

lemma measurePreserving_epShift_iterate (k : ℕ) : MeasurePreserving (epShift^[k]) μEp μEp := by
  induction k with
  | zero => exact MeasurePreserving.id μEp
  | succ n ih =>
    rw [Function.iterate_succ]
    exact ih.comp measurePreserving_epShift

lemma epShift_iterate_some (k m : ℕ) (j : Fin 4) (e : EpSpace) :
    (epShift^[k] e) (some (m, j)) = e (some (m + k, j)) := by
  induction k generalizing m with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (epShift^[n] e) (some (m + 1, j)) = e (some (m + (n + 1), j))
    rw [ih (m + 1), show m + 1 + n = m + (n + 1) by omega]

-- Step-m action marginal probability equals policyOf
lemma μEp_stepAction (θ : PolicyParam) (x : State) (m : ℕ) (a : Action x) :
    μEp {e : EpSpace | stepAction θ x (e (some (m, 0))) (e (some (m, 1))) = a} =
      ENNReal.ofReal (policyOf θ x a) := by
  cases x with
  | perp =>
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    have huniv : {e : EpSpace | stepAction θ .perp (e (some (m, 0))) (e (some (m, 1))) = 0} = Set.univ := by
      ext e; simp [stepAction]
    rw [huniv, measure_univ]
    have hp1 : policyOf θ .perp 0 = 1 := by
      simpa [Fin.sum_univ_one] using (isStochasticPolicy_policyOf θ).2 .perp
    rw [hp1, ENNReal.ofReal_one]
  | s =>
    let A1 : Set EpSpace := {e | stepExplore θ .s (e (some (m, 0))) = true}
    let B1 : Set EpSpace := {e | pickUnif Finset.univ Finset.univ_nonempty (e (some (m, 1))) = a}
    let A2 : Set EpSpace := {e | stepExplore θ .s (e (some (m, 0))) = false}
    let B2 : Set EpSpace := {e | pickUnif θ.Ms.1 θ.Ms.2 (e (some (m, 1))) = a}
    have heq : {e : EpSpace | stepAction θ .s (e (some (m, 0))) (e (some (m, 1))) = a} =
        (A1 ∩ B1) ∪ (A2 ∩ B2) := by
      ext e
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, A1, B1, A2, B2, stepAction]
      cases stepExplore θ .s (e (some (m, 0))) <;> simp
    have hdisj : Disjoint (A1 ∩ B1) (A2 ∩ B2) := by
      rw [Set.disjoint_left]
      intro e h1 h2
      have h1' : stepExplore θ .s (e (some (m, 0))) = true := h1.1
      have h2' : stepExplore θ .s (e (some (m, 0))) = false := h2.1
      rw [h1'] at h2'; cases h2'
    have hmA1 : MeasurableSet A1 :=
      ((measurable_stepExplore θ .s).comp (measurable_pi_apply (some (m, 0) : Slot)))
        (MeasurableSet.singleton true)
    have hmA2 : MeasurableSet A2 :=
      ((measurable_stepExplore θ .s).comp (measurable_pi_apply (some (m, 0) : Slot)))
        (MeasurableSet.singleton false)
    have hmB1 : MeasurableSet B1 :=
      ((measurable_pickUnif Finset.univ Finset.univ_nonempty).comp (measurable_pi_apply (some (m, 1) : Slot)))
        (MeasurableSet.singleton a)
    have hmB2 : MeasurableSet B2 :=
      ((measurable_pickUnif θ.Ms.1 θ.Ms.2).comp (measurable_pi_apply (some (m, 1) : Slot)))
        (MeasurableSet.singleton a)
    rw [heq, measure_union hdisj (hmA2.inter hmB2)]
    have hne01 : (some (m, (1 : Fin 4)) : Slot) ≠ some (m, 0) := by simp
    have h1 : μEp (A1 ∩ B1) = μEp A1 * μEp B1 :=
      measure_inter_of_split (fun _ : Slot => μUnit) (· = some (m, 0)) hmA1 hmB1
        (fun f g h => by simp [A1, h _ rfl]) (fun f g h => by simp [B1, h _ hne01])
    have h2 : μEp (A2 ∩ B2) = μEp A2 * μEp B2 :=
      measure_inter_of_split (fun _ : Slot => μUnit) (· = some (m, 0)) hmA2 hmB2
        (fun f g h => by simp [A2, h _ rfl]) (fun f g h => by simp [B2, h _ hne01])
    rw [h1, h2]
    have hm_A1 : μEp A1 = ENNReal.ofReal (paramEps θ .s) := by
      have h := μEp_eval_eq (some (m, 0)) ((measurable_stepExplore θ .s) (MeasurableSet.singleton true))
      exact h.trans (μUnit_stepExplore θ .s)
    have hm_A2 : μEp A2 = ENNReal.ofReal (1 - paramEps θ .s) := by
      have h := μEp_eval_eq (some (m, 0)) ((measurable_stepExplore θ .s) (MeasurableSet.singleton false))
      exact h.trans (μUnit_stepExplore_false θ .s)
    have hm_B1 : μEp B1 = ENNReal.ofReal (1 / (Fintype.card (Action .s) : ℝ)) := by
      have h := μEp_eval_eq (some (m, 1))
        ((measurable_pickUnif Finset.univ Finset.univ_nonempty) (MeasurableSet.singleton a))
      have hu := μUnit_pickUnif (Finset.univ : Finset (Action .s)) Finset.univ_nonempty a
      simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ] at hu
      exact h.trans hu
    have hm_B2 : μEp B2 = ENNReal.ofReal (if a ∈ θ.Ms.1 then 1 / (θ.Ms.1.card : ℝ) else 0) := by
      have h := μEp_eval_eq (some (m, 1))
        ((measurable_pickUnif θ.Ms.1 θ.Ms.2) (MeasurableSet.singleton a))
      have hu := μUnit_pickUnif θ.Ms.1 θ.Ms.2 a
      have hu' : μUnit {u | pickUnif θ.Ms.1 θ.Ms.2 u = a} =
          ENNReal.ofReal (if a ∈ θ.Ms.1 then 1 / (θ.Ms.1.card : ℝ) else 0) := by
        rw [hu]; split_ifs <;> simp
      exact h.trans hu'
    rw [hm_A1, hm_A2, hm_B1, hm_B2]
    have hp1 : 0 ≤ paramEps θ .s := le_of_lt (paramEps_pos θ .s)
    have hp2 : 0 ≤ 1 - paramEps θ .s := by linarith [paramEps_le_one θ .s]
    have hq1 : 0 ≤ 1 / (Fintype.card (Action .s) : ℝ) := by positivity
    have hq2 : 0 ≤ (if a ∈ θ.Ms.1 then 1 / (θ.Ms.1.card : ℝ) else 0) := by
      split_ifs; positivity; exact le_rfl
    rw [← ENNReal.ofReal_mul hp1, ← ENNReal.ofReal_mul hp2,
      ← ENNReal.ofReal_add (mul_nonneg hp1 hq1) (mul_nonneg hp2 hq2)]
    congr 1
    unfold policyOf paramGreedy
    ring
  | g =>
    let A1 : Set EpSpace := {e | stepExplore θ .g (e (some (m, 0))) = true}
    let B1 : Set EpSpace := {e | pickUnif Finset.univ Finset.univ_nonempty (e (some (m, 1))) = a}
    let A2 : Set EpSpace := {e | stepExplore θ .g (e (some (m, 0))) = false}
    let B2 : Set EpSpace := {e | pickUnif θ.Mg.1 θ.Mg.2 (e (some (m, 1))) = a}
    have heq : {e : EpSpace | stepAction θ .g (e (some (m, 0))) (e (some (m, 1))) = a} =
        (A1 ∩ B1) ∪ (A2 ∩ B2) := by
      ext e
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, A1, B1, A2, B2, stepAction]
      cases stepExplore θ .g (e (some (m, 0))) <;> simp
    have hdisj : Disjoint (A1 ∩ B1) (A2 ∩ B2) := by
      rw [Set.disjoint_left]
      intro e h1 h2
      have h1' : stepExplore θ .g (e (some (m, 0))) = true := h1.1
      have h2' : stepExplore θ .g (e (some (m, 0))) = false := h2.1
      rw [h1'] at h2'; cases h2'
    have hmA1 : MeasurableSet A1 :=
      ((measurable_stepExplore θ .g).comp (measurable_pi_apply (some (m, 0) : Slot)))
        (MeasurableSet.singleton true)
    have hmA2 : MeasurableSet A2 :=
      ((measurable_stepExplore θ .g).comp (measurable_pi_apply (some (m, 0) : Slot)))
        (MeasurableSet.singleton false)
    have hmB1 : MeasurableSet B1 :=
      ((measurable_pickUnif Finset.univ Finset.univ_nonempty).comp (measurable_pi_apply (some (m, 1) : Slot)))
        (MeasurableSet.singleton a)
    have hmB2 : MeasurableSet B2 :=
      ((measurable_pickUnif θ.Mg.1 θ.Mg.2).comp (measurable_pi_apply (some (m, 1) : Slot)))
        (MeasurableSet.singleton a)
    rw [heq, measure_union hdisj (hmA2.inter hmB2)]
    have hne01 : (some (m, (1 : Fin 4)) : Slot) ≠ some (m, 0) := by simp
    have h1 : μEp (A1 ∩ B1) = μEp A1 * μEp B1 :=
      measure_inter_of_split (fun _ : Slot => μUnit) (· = some (m, 0)) hmA1 hmB1
        (fun f g h => by simp [A1, h _ rfl]) (fun f g h => by simp [B1, h _ hne01])
    have h2 : μEp (A2 ∩ B2) = μEp A2 * μEp B2 :=
      measure_inter_of_split (fun _ : Slot => μUnit) (· = some (m, 0)) hmA2 hmB2
        (fun f g h => by simp [A2, h _ rfl]) (fun f g h => by simp [B2, h _ hne01])
    rw [h1, h2]
    have hm_A1 : μEp A1 = ENNReal.ofReal (paramEps θ .g) := by
      have h := μEp_eval_eq (some (m, 0)) ((measurable_stepExplore θ .g) (MeasurableSet.singleton true))
      exact h.trans (μUnit_stepExplore θ .g)
    have hm_A2 : μEp A2 = ENNReal.ofReal (1 - paramEps θ .g) := by
      have h := μEp_eval_eq (some (m, 0)) ((measurable_stepExplore θ .g) (MeasurableSet.singleton false))
      exact h.trans (μUnit_stepExplore_false θ .g)
    have hm_B1 : μEp B1 = ENNReal.ofReal (1 / (Fintype.card (Action .g) : ℝ)) := by
      have h := μEp_eval_eq (some (m, 1))
        ((measurable_pickUnif Finset.univ Finset.univ_nonempty) (MeasurableSet.singleton a))
      have hu := μUnit_pickUnif (Finset.univ : Finset (Action .g)) Finset.univ_nonempty a
      simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ] at hu
      exact h.trans hu
    have hm_B2 : μEp B2 = ENNReal.ofReal (if a ∈ θ.Mg.1 then 1 / (θ.Mg.1.card : ℝ) else 0) := by
      have h := μEp_eval_eq (some (m, 1))
        ((measurable_pickUnif θ.Mg.1 θ.Mg.2) (MeasurableSet.singleton a))
      have hu := μUnit_pickUnif θ.Mg.1 θ.Mg.2 a
      have hu' : μUnit {u | pickUnif θ.Mg.1 θ.Mg.2 u = a} =
          ENNReal.ofReal (if a ∈ θ.Mg.1 then 1 / (θ.Mg.1.card : ℝ) else 0) := by
        rw [hu]; split_ifs <;> simp
      exact h.trans hu'
    rw [hm_A1, hm_A2, hm_B1, hm_B2]
    have hp1 : 0 ≤ paramEps θ .g := le_of_lt (paramEps_pos θ .g)
    have hp2 : 0 ≤ 1 - paramEps θ .g := by linarith [paramEps_le_one θ .g]
    have hq1 : 0 ≤ 1 / (Fintype.card (Action .g) : ℝ) := by positivity
    have hq2 : 0 ≤ (if a ∈ θ.Mg.1 then 1 / (θ.Mg.1.card : ℝ) else 0) := by
      split_ifs; positivity; exact le_rfl
    rw [← ENNReal.ofReal_mul hp1, ← ENNReal.ofReal_mul hp2,
      ← ENNReal.ofReal_add (mul_nonneg hp1 hq1) (mul_nonneg hp2 hq2)]
    congr 1
    unfold policyOf paramGreedy
    ring

lemma μEp_stepNext (x : State) (a : Action x) (m : ℕ) (y : State) :
    μEp {e : EpSpace | stepNext x a (e (some (m, 2))) = y} =
      ENNReal.ofReal (transProb x a y) :=
  (μEp_eval_eq (some (m, 2)) ((measurable_stepNext x a) (MeasurableSet.singleton y))).trans
    (μUnit_stepNext x a y)

lemma μEp_initState (x : State) :
    μEp {e : EpSpace | initState (e none) = x} = ENNReal.ofReal (mu0 x) :=
  (μEp_eval_eq none (measurable_initState (MeasurableSet.singleton x))).trans (μUnit_initState x)

lemma integral_realizedReward_unitNoise (x : State) (a : Action x) (m : ℕ) :
    ∫ e : EpSpace, realizedReward x a (unitNoise (e (some (m, 3)))) ∂μEp = meanReward x a := by
  have heval := measurePreserving_eval_infinitePi (fun _ : Slot => μUnit) (some (m, 3))
  have h2 : ∫ e : EpSpace, realizedReward x a (unitNoise (e (some (m, 3)))) ∂μEp =
      ∫ u : unitInterval, realizedReward x a (unitNoise u) ∂μUnit := by
    have hmeas : Measurable (fun u : unitInterval => realizedReward x a (unitNoise u)) := by
      cases x with
      | s =>
        by_cases ha : a = 0
        · simp only [realizedReward, ha, ↓reduceIte]; exact measurable_const
        · simp only [realizedReward, ha, ↓reduceIte]; exact measurable_const.add measurable_unitNoise
      | g =>
        by_cases ha : a = 0
        · simp only [realizedReward, ha, ↓reduceIte]; exact measurable_const.add measurable_unitNoise
        · simp only [realizedReward, ha, ↓reduceIte]; exact measurable_const
      | perp => simp only [realizedReward]; exact measurable_const
    rw [← heval.map_eq, integral_map heval.measurable.aemeasurable hmeas.aestronglyMeasurable]
    rfl
  rw [h2]
  cases x with
  | s =>
    by_cases ha : a = 0
    · simp [realizedReward, meanReward, ha]
    · simp only [realizedReward, meanReward, ha, ↓reduceIte]
      rw [integral_add (integrable_const r_0)
        (integrable_of_bounded_measurable measurable_unitNoise abs_unitNoise_le_eta),
        integral_const, integral_unitNoise]
      simp
  | g =>
    by_cases ha : a = 0
    · simp only [realizedReward, meanReward, ha, ↓reduceIte]
      rw [integral_add (integrable_const r_g)
        (integrable_of_bounded_measurable measurable_unitNoise abs_unitNoise_le_eta),
        integral_const, integral_unitNoise]
      simp
    · simp [realizedReward, meanReward, ha]
  | perp => simp [realizedReward, meanReward]

-- Coordinate dependence helpers for rolloutFrom
lemma rolloutStateFrom_dep (θ : PolicyParam) (x₀ : State) (m : ℕ) (e₁ e₂ : EpSpace)
    (h : ∀ k < m, ∀ j : Fin 4, j ≠ 3 → e₁ (some (k, j)) = e₂ (some (k, j))) :
    rolloutStateFrom θ x₀ e₁ m = rolloutStateFrom θ x₀ e₂ m := by
  induction m with
  | zero => rfl
  | succ n ih =>
    have hprev := ih (fun k hk j hj => h k (Nat.lt_succ_of_lt hk) j hj)
    change stepNext (rolloutStateFrom θ x₀ e₁ n)
      (stepAction θ (rolloutStateFrom θ x₀ e₁ n) (e₁ (some (n, 0))) (e₁ (some (n, 1))))
      (e₁ (some (n, 2))) =
      stepNext (rolloutStateFrom θ x₀ e₂ n)
      (stepAction θ (rolloutStateFrom θ x₀ e₂ n) (e₂ (some (n, 0))) (e₂ (some (n, 1))))
      (e₂ (some (n, 2)))
    rw [hprev, h n (Nat.lt_succ_self n) 0 (by decide),
      h n (Nat.lt_succ_self n) 1 (by decide), h n (Nat.lt_succ_self n) 2 (by decide)]

lemma rolloutSAFrom_dep (θ : PolicyParam) (x₀ : State) (m : ℕ) (e₁ e₂ : EpSpace)
    (hprev : ∀ k < m, ∀ j : Fin 4, j ≠ 3 → e₁ (some (k, j)) = e₂ (some (k, j)))
    (h0 : e₁ (some (m, 0)) = e₂ (some (m, 0)))
    (h1 : e₁ (some (m, 1)) = e₂ (some (m, 1))) :
    rolloutSAFrom θ x₀ e₁ m = rolloutSAFrom θ x₀ e₂ m := by
  unfold rolloutSAFrom rolloutActionFrom
  have hs := rolloutStateFrom_dep θ x₀ m e₁ e₂ hprev
  have hgen : ∀ (x₁ x₂ : State) (u0 u1 v0 v1 : unitInterval), x₁ = x₂ → u0 = v0 → u1 = v1 →
      (⟨x₁, stepAction θ x₁ u0 u1⟩ : SA) = ⟨x₂, stepAction θ x₂ v0 v1⟩ := by
    rintro x₁ _ u0 u1 _ _ rfl rfl rfl; rfl
  exact hgen _ _ _ _ _ _ hs h0 h1

lemma rolloutReturnFrom_dep_tail (θ : PolicyParam) (x₀ : State) (m : ℕ) (e₁ e₂ : EpSpace)
    (h : ∀ k ≥ m, ∀ j : Fin 4, e₁ (some (k, j)) = e₂ (some (k, j))) :
    rolloutReturnFrom θ x₀ (epShift^[m] e₁) 0 = rolloutReturnFrom θ x₀ (epShift^[m] e₂) 0 := by
  unfold rolloutReturnFrom
  congr 1; funext r; congr 1
  unfold rolloutRewardFrom rolloutActionFrom
  have hs : rolloutStateFrom θ x₀ (epShift^[m] e₁) (0 + r) =
      rolloutStateFrom θ x₀ (epShift^[m] e₂) (0 + r) := by
    refine rolloutStateFrom_dep θ x₀ (0 + r) _ _ fun k _ j _ => ?_
    rw [epShift_iterate_some, epShift_iterate_some]
    exact h (k + m) (by omega) j
  have h0 : (epShift^[m] e₁) (some (0 + r, 0)) = (epShift^[m] e₂) (some (0 + r, 0)) := by
    rw [epShift_iterate_some, epShift_iterate_some]; exact h (0 + r + m) (by omega) 0
  have h1 : (epShift^[m] e₁) (some (0 + r, 1)) = (epShift^[m] e₂) (some (0 + r, 1)) := by
    rw [epShift_iterate_some, epShift_iterate_some]; exact h (0 + r + m) (by omega) 1
  have h3 : (epShift^[m] e₁) (some (0 + r, 3)) = (epShift^[m] e₂) (some (0 + r, 3)) := by
    rw [epShift_iterate_some, epShift_iterate_some]; exact h (0 + r + m) (by omega) 3
  have hgen : ∀ (x₁ x₂ : State) (u0 u1 u3 v0 v1 v3 : unitInterval),
      x₁ = x₂ → u0 = v0 → u1 = v1 → u3 = v3 →
      realizedReward x₁ (stepAction θ x₁ u0 u1) (unitNoise u3) =
      realizedReward x₂ (stepAction θ x₂ v0 v1) (unitNoise v3) := by
    rintro x₁ _ u0 u1 u3 _ _ _ rfl rfl rfl rfl; rfl
  exact hgen _ _ _ _ _ _ _ _ hs h0 h1 h3

lemma visitedFrom_dep_tail (θ : PolicyParam) (x₀ : State) (p : SA) (e₁ e₂ : EpSpace)
    (h : ∀ m : ℕ, ∀ j : Fin 4, j ≠ 3 → e₁ (some (m, j)) = e₂ (some (m, j))) :
    visitedFrom θ x₀ e₁ p ↔ visitedFrom θ x₀ e₂ p := by
  unfold visitedFrom
  refine exists_congr fun m => ?_
  rw [rolloutSAFrom_dep θ x₀ m e₁ e₂ (fun k _ j hj => h k j hj) (h m 0 (by decide)) (h m 1 (by decide))]

-- Section 3.2: Expected discounted return equals V_bellman (and Q_bellman)

lemma rolloutReturnFrom_succ_eq (θ : PolicyParam) (x₀ : State) (e : EpSpace) :
    rolloutReturnFrom θ x₀ e 0 =
      rolloutRewardFrom θ x₀ e 0 +
      gamma * rolloutReturnFrom θ
        (stepNext x₀ (stepAction θ x₀ (e (some (0, 0))) (e (some (0, 1)))) (e (some (0, 2))))
        (epShift e) 0 := by
  unfold rolloutReturnFrom
  have hsum := summable_discounted_bounded (fun r => abs_rolloutRewardFrom_le θ x₀ e (0 + r))
  rw [hsum.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, add_zero]
  congr 1
  have hfn : (fun r : ℕ => gamma ^ (r + 1) * rolloutRewardFrom θ x₀ e (0 + (r + 1))) =
      fun r : ℕ => gamma * (gamma ^ r * rolloutRewardFrom θ
        (stepNext x₀ (stepAction θ x₀ (e (some (0, 0))) (e (some (0, 1)))) (e (some (0, 2))))
        (epShift e) (0 + r)) := by
    funext r
    simp only [zero_add, pow_succ', mul_assoc]
    congr 2
    exact rolloutRewardFrom_succ θ x₀ e r
  rw [hfn, tsum_mul_left]

lemma expected_returnFrom_eq_V_bellman (θ : PolicyParam) (x₀ : State) :
    ∫ e : EpSpace, rolloutReturnFrom θ x₀ e 0 ∂μEp = V_bellman (policyOf θ) x₀ := by
  let v : State → ℝ := fun x => ∫ e : EpSpace, rolloutReturnFrom θ x e 0 ∂μEp
  suffices hv : bellmanOp (policyOf θ) v = v by
    have huniq := bellmanOp_fixedPoint_unique (isStochasticPolicy_policyOf θ) hv
      (bellmanOp_V_bellman (isStochasticPolicy_policyOf θ))
    exact congrFun huniq x₀
  funext x
  change bellmanOp (policyOf θ) v x = ∫ e : EpSpace, rolloutReturnFrom θ x e 0 ∂μEp
  symm
  have hsplit_eq : (fun e : EpSpace => rolloutReturnFrom θ x e 0) =
      fun e => rolloutRewardFrom θ x e 0 +
        gamma * rolloutReturnFrom θ
          (stepNext x (stepAction θ x (e (some (0, 0))) (e (some (0, 1)))) (e (some (0, 2))))
          (epShift e) 0 := funext (rolloutReturnFrom_succ_eq θ x)
  rw [hsplit_eq]
  have hint1 : Integrable (fun e : EpSpace => rolloutRewardFrom θ x e 0) μEp :=
    integrable_of_bounded_measurable (measurable_rolloutRewardFrom θ x 0)
      (fun e => abs_rolloutRewardFrom_le θ x e 0)
  have hint2 : Integrable (fun e : EpSpace =>
      gamma * rolloutReturnFrom θ
        (stepNext x (stepAction θ x (e (some (0, 0))) (e (some (0, 1)))) (e (some (0, 2))))
        (epShift e) 0) μEp := by
    have hsub : (fun e : EpSpace =>
        gamma * rolloutReturnFrom θ
          (stepNext x (stepAction θ x (e (some (0, 0))) (e (some (0, 1)))) (e (some (0, 2))))
          (epShift e) 0) =
        fun e => rolloutReturnFrom θ x e 0 - rolloutRewardFrom θ x e 0 := by
      funext e; linarith [rolloutReturnFrom_succ_eq θ x e]
    rw [hsub]
    exact (integrable_of_bounded_measurable (measurable_rolloutReturnFrom θ x 0)
      (fun e => abs_rolloutReturnFrom_le θ x e 0)).sub hint1
  rw [integral_add hint1 hint2]
  -- Part 1: integral of step-0 reward = ∑ a, π(x, a) * meanReward x a
  have hpart1 : (∫ e : EpSpace, rolloutRewardFrom θ x e 0 ∂μEp) =
      ∑ a : Action x, policyOf θ x a * meanReward x a := by
    have hdecomp : (fun e : EpSpace => rolloutRewardFrom θ x e 0) =
        fun e => ∑ a : Action x,
          ({e' : EpSpace | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a}).indicator
            (fun _ => (1 : ℝ)) e * realizedReward x a (unitNoise (e (some (0, 3)))) := by
      funext e
      rw [Finset.sum_eq_single (stepAction θ x (e (some (0, 0))) (e (some (0, 1))))]
      · simp [rolloutRewardFrom, rolloutStateFrom, rolloutActionFrom]
      · intro a _ ha
        have hnot : e ∉ {e' : EpSpace | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a} := by
          simp [Ne.symm ha]
        simp [Set.indicator_of_notMem hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdecomp, integral_finset_sum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      have hmA : MeasurableSet {e' : EpSpace | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a} := by
        have hm01 : Measurable (fun e : EpSpace => (e (some (0, 0)), e (some (0, 1)))) :=
          (measurable_pi_apply (some (0, 0) : Slot)).prodMk (measurable_pi_apply (some (0, 1) : Slot))
        exact ((measurable_stepAction_pair θ x).comp hm01) (MeasurableSet.singleton a)
      have hF : Integrable (({e' : EpSpace | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a}).indicator
          (fun _ => (1 : ℝ))) μEp :=
        integrable_of_bounded_measurable (C := 1) (measurable_const.indicator hmA) (fun e => by
          by_cases h : e ∈ {e' : EpSpace | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a}
          · rw [Set.indicator_of_mem h]; norm_num
          · rw [Set.indicator_of_notMem h]; norm_num)
      have hGm : Measurable (fun e : EpSpace => realizedReward x a (unitNoise (e (some (0, 3))))) := by
        cases x with
        | s =>
          by_cases ha : a = 0
          · simp only [realizedReward, ha, ↓reduceIte]; exact measurable_const
          · simp only [realizedReward, ha, ↓reduceIte]
            exact measurable_const.add (measurable_unitNoise.comp (measurable_pi_apply (some (0, 3) : Slot)))
        | g =>
          by_cases ha : a = 0
          · simp only [realizedReward, ha, ↓reduceIte]
            exact measurable_const.add (measurable_unitNoise.comp (measurable_pi_apply (some (0, 3) : Slot)))
          · simp only [realizedReward, ha, ↓reduceIte]; exact measurable_const
        | perp => simp only [realizedReward]; exact measurable_const
      have hG : Integrable (fun e : EpSpace => realizedReward x a (unitNoise (e (some (0, 3))))) μEp :=
        integrable_of_bounded_measurable hGm (fun e => abs_realizedReward_le x a (abs_unitNoise_le_eta _))
      rw [integral_μEp_mul_of_split
        (fun s => s = some (0, 0) ∨ s = some (0, 1)) hF hG
        (fun f g h => by
          have h0 := h (some (0, 0)) (Or.inl rfl)
          have h1 := h (some (0, 1)) (Or.inr rfl)
          have hiff : f ∈ {e' : EpSpace | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a} ↔
              g ∈ {e' : EpSpace | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a} := by
            simp [h0, h1]
          by_cases hf : f ∈ {e' : EpSpace | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a}
          · rw [Set.indicator_of_mem hf, Set.indicator_of_mem (hiff.mp hf)]
          · rw [Set.indicator_of_notMem hf, Set.indicator_of_notMem (mt hiff.mpr hf)])
        (fun f g h => by
          have hne : ¬ ((some (0, (3 : Fin 4)) : Slot) = some (0, 0) ∨
            (some (0, (3 : Fin 4)) : Slot) = some (0, 1)) := by decide
          rw [h _ hne])]
      rw [integral_indicator_const (1 : ℝ) hmA, smul_eq_mul, mul_one, integral_realizedReward_unitNoise]
      change μEp.real {e' | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a} * meanReward x a = _
      rw [Measure.real, μEp_stepAction θ x 0 a,
        ENNReal.toReal_ofReal ((isStochasticPolicy_policyOf θ).1 x a)]
    · intro a _
      have hmA : MeasurableSet {e' : EpSpace | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a} := by
        have hm01 : Measurable (fun e : EpSpace => (e (some (0, 0)), e (some (0, 1)))) :=
          (measurable_pi_apply (some (0, 0) : Slot)).prodMk (measurable_pi_apply (some (0, 1) : Slot))
        exact ((measurable_stepAction_pair θ x).comp hm01) (MeasurableSet.singleton a)
      have hGm : Measurable (fun e : EpSpace => realizedReward x a (unitNoise (e (some (0, 3))))) := by
        cases x with
        | s =>
          by_cases ha : a = 0
          · simp only [realizedReward, ha, ↓reduceIte]; exact measurable_const
          · simp only [realizedReward, ha, ↓reduceIte]
            exact measurable_const.add (measurable_unitNoise.comp (measurable_pi_apply (some (0, 3) : Slot)))
        | g =>
          by_cases ha : a = 0
          · simp only [realizedReward, ha, ↓reduceIte]
            exact measurable_const.add (measurable_unitNoise.comp (measurable_pi_apply (some (0, 3) : Slot)))
          · simp only [realizedReward, ha, ↓reduceIte]; exact measurable_const
        | perp => simp only [realizedReward]; exact measurable_const
      refine integrable_of_bounded_measurable (C := R_max) ((measurable_const.indicator hmA).mul hGm) fun e => ?_
      rw [abs_mul]
      have h1 : |({e' : EpSpace | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a}).indicator
          (fun _ => (1 : ℝ)) e| ≤ 1 := by
        by_cases h : e ∈ {e' : EpSpace | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a}
        · simp [Set.indicator_of_mem h]
        · simp [Set.indicator_of_notMem h]
      have h2 := abs_realizedReward_le x a (abs_unitNoise_le_eta (e (some (0, 3))))
      have hR : 0 ≤ R_max := by norm_num [R_max]
      nlinarith [abs_nonneg (realizedReward x a (unitNoise (e (some (0, 3)))))]
  -- Part 2: integral of discounted continuation = gamma * ∑ a, π(x, a) * ∑ y, P(y|x,a) * v y
  have hpart2 :
      (∫ e : EpSpace, gamma * rolloutReturnFrom θ
        (stepNext x (stepAction θ x (e (some (0, 0))) (e (some (0, 1)))) (e (some (0, 2))))
        (epShift e) 0 ∂μEp) =
      ∑ a : Action x, policyOf θ x a * (gamma * ∑ y : State, transProb x a y * v y) := by
    rw [integral_const_mul]
    have hdecomp :
        (fun e : EpSpace => rolloutReturnFrom θ
          (stepNext x (stepAction θ x (e (some (0, 0))) (e (some (0, 1)))) (e (some (0, 2))))
          (epShift e) 0) =
        fun e => ∑ a : Action x, ∑ y : State,
          (({e' : EpSpace | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a} ∩
            {e' : EpSpace | stepNext x a (e' (some (0, 2))) = y}).indicator (fun _ => (1 : ℝ)) e *
            rolloutReturnFrom θ y (epShift e) 0) := by
      funext e
      rw [Finset.sum_eq_single (stepAction θ x (e (some (0, 0))) (e (some (0, 1))))]
      · rw [Finset.sum_eq_single (stepNext x (stepAction θ x (e (some (0, 0))) (e (some (0, 1)))) (e (some (0, 2))))]
        · simp
        · intro y _ hy
          have hnot : e ∉ {e' : EpSpace | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) =
              stepAction θ x (e (some (0, 0))) (e (some (0, 1)))} ∩
              {e' : EpSpace | stepNext x (stepAction θ x (e (some (0, 0))) (e (some (0, 1))))
                (e' (some (0, 2))) = y} := by
            intro h; exact hy h.2.symm
          simp [Set.indicator_of_notMem hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        refine Finset.sum_eq_zero fun y _ => ?_
        have hnot : e ∉ {e' : EpSpace | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a} ∩
            {e' : EpSpace | stepNext x a (e' (some (0, 2))) = y} := by
          intro h; exact ha h.1.symm
        simp [Set.indicator_of_notMem hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdecomp, integral_finset_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finset_sum]
      · have hsum_y :
            (∑ y : State, ∫ e : EpSpace,
              (({e' : EpSpace | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a} ∩
                {e' : EpSpace | stepNext x a (e' (some (0, 2))) = y}).indicator (fun _ => (1 : ℝ)) e *
                rolloutReturnFrom θ y (epShift e) 0) ∂μEp) =
            ∑ y : State, policyOf θ x a * transProb x a y * v y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          let Sa : Set EpSpace := {e' | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a}
          let Sy : Set EpSpace := {e' | stepNext x a (e' (some (0, 2))) = y}
          have hmSa : MeasurableSet Sa := by
            have hm01 : Measurable (fun e : EpSpace => (e (some (0, 0)), e (some (0, 1)))) :=
              (measurable_pi_apply (some (0, 0) : Slot)).prodMk (measurable_pi_apply (some (0, 1) : Slot))
            exact ((measurable_stepAction_pair θ x).comp hm01) (MeasurableSet.singleton a)
          have hmSy : MeasurableSet Sy :=
            ((measurable_stepNext x a).comp (measurable_pi_apply (some (0, 2) : Slot)))
              (MeasurableSet.singleton y)
          have hF : Integrable ((Sa ∩ Sy).indicator (fun _ => (1 : ℝ))) μEp :=
            integrable_of_bounded_measurable (C := 1) (measurable_const.indicator (hmSa.inter hmSy)) (fun e => by
              by_cases h : e ∈ Sa ∩ Sy
              · rw [Set.indicator_of_mem h]; norm_num
              · rw [Set.indicator_of_notMem h]; norm_num)
          have hG : Integrable (fun e : EpSpace => rolloutReturnFrom θ y (epShift e) 0) μEp :=
            integrable_of_bounded_measurable ((measurable_rolloutReturnFrom θ y 0).comp measurable_epShift)
              (fun e => abs_rolloutReturnFrom_le θ y (epShift e) 0)
          let p0 : Slot → Prop := fun s => match s with | some (0, _) => True | _ => False
          haveI : DecidablePred p0 := fun s => by
            cases s with
            | none => exact isFalse (by simp [p0])
            | some q => rcases q with ⟨m, j⟩; cases m <;> [exact isTrue (by simp [p0]); exact isFalse (by simp [p0])]
          rw [integral_μEp_mul_of_split p0 hF hG
            (fun f g h => by
              have h0 := h (some (0, 0)) (by simp [p0])
              have h1 := h (some (0, 1)) (by simp [p0])
              have h2 := h (some (0, 2)) (by simp [p0])
              have hiff : f ∈ Sa ∩ Sy ↔ g ∈ Sa ∩ Sy := by simp [Sa, Sy, h0, h1, h2]
              by_cases hf : f ∈ Sa ∩ Sy
              · rw [Set.indicator_of_mem hf, Set.indicator_of_mem (hiff.mp hf)]
              · rw [Set.indicator_of_notMem hf, Set.indicator_of_notMem (mt hiff.mpr hf)])
            (fun f g h => by
              have htail := rolloutReturnFrom_dep_tail θ y 1 f g (fun k hk j => h (some (k, j)) (by
                cases k with | zero => omega | succ n => simp [p0]))
              simpa [Function.iterate_one] using htail)]
          rw [integral_indicator_const (1 : ℝ) (hmSa.inter hmSy), smul_eq_mul, mul_one]
          have hshift_int : (∫ e : EpSpace, rolloutReturnFrom θ y (epShift e) 0 ∂μEp) = v y := by
            change (∫ e : EpSpace, (fun e' => rolloutReturnFrom θ y e' 0) (epShift e) ∂μEp) = v y
            rw [← integral_map measurable_epShift.aemeasurable (measurable_rolloutReturnFrom θ y 0).aestronglyMeasurable,
              measurePreserving_epShift.map_eq]
          rw [hshift_int]
          have hsplit_m : μEp (Sa ∩ Sy) = μEp Sa * μEp Sy :=
            μEp_inter_of_split
              (fun s => s = some (0, 0) ∨ s = some (0, 1)) hmSa hmSy
              (fun f g h => by simp [Sa, h _ (Or.inl rfl), h _ (Or.inr rfl)])
              (fun f g h => by
                have hne : ¬ ((some (0, (2 : Fin 4)) : Slot) = some (0, 0) ∨
                  (some (0, (2 : Fin 4)) : Slot) = some (0, 1)) := by decide
                simp [Sy, h _ hne])
          change μEp.real (Sa ∩ Sy) * v y = _
          rw [Measure.real, hsplit_m, μEp_stepAction θ x 0 a, μEp_stepNext x a 0 y,
            ← ENNReal.ofReal_mul ((isStochasticPolicy_policyOf θ).1 x a),
            ENNReal.toReal_ofReal (mul_nonneg ((isStochasticPolicy_policyOf θ).1 x a) (transProb_nonneg x a y))]
        rw [hsum_y, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      · intro y _
        have hmSa : MeasurableSet {e' : EpSpace | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a} := by
          have hm01 : Measurable (fun e : EpSpace => (e (some (0, 0)), e (some (0, 1)))) :=
            (measurable_pi_apply (some (0, 0) : Slot)).prodMk (measurable_pi_apply (some (0, 1) : Slot))
          exact ((measurable_stepAction_pair θ x).comp hm01) (MeasurableSet.singleton a)
        have hmSy : MeasurableSet {e' : EpSpace | stepNext x a (e' (some (0, 2))) = y} :=
          ((measurable_stepNext x a).comp (measurable_pi_apply (some (0, 2) : Slot)))
            (MeasurableSet.singleton y)
        refine integrable_of_bounded_measurable (C := B_max)
          ((measurable_const.indicator (hmSa.inter hmSy)).mul
            ((measurable_rolloutReturnFrom θ y 0).comp measurable_epShift)) fun e => ?_
        rw [abs_mul]
        have h1 : |(({e' : EpSpace | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a} ∩
            {e' : EpSpace | stepNext x a (e' (some (0, 2))) = y}).indicator (fun _ => (1 : ℝ)) e)| ≤ 1 := by
          by_cases h : e ∈ {e' : EpSpace | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a} ∩
            {e' : EpSpace | stepNext x a (e' (some (0, 2))) = y}
          · rw [Set.indicator_of_mem h]; norm_num
          · rw [Set.indicator_of_notMem h]; norm_num
        have h2 := abs_rolloutReturnFrom_le θ y (epShift e) 0
        have hB : 0 ≤ B_max := by rw [B_max_val]; norm_num
        nlinarith [abs_nonneg (rolloutReturnFrom θ y (epShift e) 0)]
    · intro a _
      refine integrable_finset_sum _ fun y _ => ?_
      have hmSa : MeasurableSet {e' : EpSpace | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a} := by
        have hm01 : Measurable (fun e : EpSpace => (e (some (0, 0)), e (some (0, 1)))) :=
          (measurable_pi_apply (some (0, 0) : Slot)).prodMk (measurable_pi_apply (some (0, 1) : Slot))
        exact ((measurable_stepAction_pair θ x).comp hm01) (MeasurableSet.singleton a)
      have hmSy : MeasurableSet {e' : EpSpace | stepNext x a (e' (some (0, 2))) = y} :=
        ((measurable_stepNext x a).comp (measurable_pi_apply (some (0, 2) : Slot)))
          (MeasurableSet.singleton y)
      refine integrable_of_bounded_measurable (C := B_max)
        ((measurable_const.indicator (hmSa.inter hmSy)).mul
          ((measurable_rolloutReturnFrom θ y 0).comp measurable_epShift)) fun e => ?_
      rw [abs_mul]
      have h1 : |(({e' : EpSpace | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a} ∩
          {e' : EpSpace | stepNext x a (e' (some (0, 2))) = y}).indicator (fun _ => (1 : ℝ)) e)| ≤ 1 := by
        by_cases h : e ∈ {e' : EpSpace | stepAction θ x (e' (some (0, 0))) (e' (some (0, 1))) = a} ∩
          {e' : EpSpace | stepNext x a (e' (some (0, 2))) = y}
        · rw [Set.indicator_of_mem h]; norm_num
        · rw [Set.indicator_of_notMem h]; norm_num
      have h2 := abs_rolloutReturnFrom_le θ y (epShift e) 0
      have hB : 0 ≤ B_max := by rw [B_max_val]; norm_num
      nlinarith [abs_nonneg (rolloutReturnFrom θ y (epShift e) 0)]
  rw [hpart1, hpart2, ← Finset.sum_add_distrib]
  unfold bellmanOp
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_add]

-- Section 3.3: Strong Markov first-visit identity on EpSpace

def pHit (θ : PolicyParam) (p : SA) : ℝ :=
  (μEp {e : EpSpace | visited θ e p}).toReal

lemma pHit_nonneg (θ : PolicyParam) (p : SA) : 0 ≤ pHit θ p :=
  ENNReal.toReal_nonneg

lemma pHit_le_one (θ : PolicyParam) (p : SA) : pHit θ p ≤ 1 := by
  unfold pHit
  have hle : μEp {e : EpSpace | visited θ e p} ≤ 1 := by
    calc μEp {e : EpSpace | visited θ e p} ≤ μEp Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle) ENNReal.one_ne_top).mpr hle

lemma integral_firstVisitInd (θ : PolicyParam) (p : SA) :
    ∫ e : EpSpace, firstVisitInd θ e p ∂μEp = pHit θ p := by
  have heq : (fun e : EpSpace => firstVisitInd θ e p) =
      ({e : EpSpace | visited θ e p}).indicator (fun _ => (1 : ℝ)) := by
    funext e
    unfold firstVisitInd
    classical
    by_cases hv : visited θ e p <;> simp [hv]
  rw [heq, integral_indicator_const (1 : ℝ) (measurableSet_visited θ p), smul_eq_mul, mul_one]
  rfl

-- Tail return starting from a fixed state-action pair (x, a) at step m
def returnFromSA (θ : PolicyParam) (p : SA) (m : ℕ) (e : EpSpace) : ℝ :=
  realizedReward p.1 p.2 (unitNoise (e (some (m, 3)))) +
    gamma * rolloutReturnFrom θ (stepNext p.1 p.2 (e (some (m, 2)))) (epShift^[m + 1] e) 0

lemma rolloutReturn_eq_returnFromSA (θ : PolicyParam) (p : SA) (m : ℕ) (e : EpSpace)
    (hSA : rolloutSA θ e m = p) :
    rolloutReturn θ e m = returnFromSA θ p m e := by
  unfold rolloutReturn rolloutReturnFrom returnFromSA
  have hsum := summable_discounted_bounded
    (fun r => abs_rolloutRewardFrom_le θ (initState (e none)) e (m + r))
  rw [hsum.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, add_zero]
  have hhead : rolloutRewardFrom θ (initState (e none)) e m =
      realizedReward p.1 p.2 (unitNoise (e (some (m, 3)))) := by
    have hgen : ∀ (q₁ q₂ : SA) (u : unitInterval), q₁ = q₂ →
        realizedReward q₁.1 q₁.2 (unitNoise u) = realizedReward q₂.1 q₂.2 (unitNoise u) := by
      rintro q₁ _ u rfl; rfl
    exact hgen (rolloutSA θ e m) p (e (some (m, 3))) hSA
  have hnext : rolloutStateFrom θ (initState (e none)) e (m + 1) =
      stepNext p.1 p.2 (e (some (m, 2))) := by
    have hgen : ∀ (q₁ q₂ : SA) (u : unitInterval), q₁ = q₂ →
        stepNext q₁.1 q₁.2 u = stepNext q₂.1 q₂.2 u := by
      rintro q₁ _ u rfl; rfl
    exact hgen (rolloutSA θ e m) p (e (some (m, 2))) hSA
  have hshift_state : ∀ r : ℕ,
      rolloutStateFrom θ (initState (e none)) e (m + (r + 1)) =
      rolloutStateFrom θ (stepNext p.1 p.2 (e (some (m, 2)))) (epShift^[m + 1] e) r := by
    intro r
    induction r with
    | zero => simpa using hnext
    | succ k ih =>
      have hidx : m + (k + 1 + 1) = (m + (k + 1)) + 1 := by omega
      rw [hidx]
      change stepNext (rolloutStateFrom θ (initState (e none)) e (m + (k + 1)))
        (stepAction θ (rolloutStateFrom θ (initState (e none)) e (m + (k + 1)))
          (e (some (m + (k + 1), 0))) (e (some (m + (k + 1), 1))))
        (e (some (m + (k + 1), 2))) = _
      rw [ih]
      have h0 : e (some (m + (k + 1), 0)) = (epShift^[m + 1] e) (some (k, 0)) := by
        rw [epShift_iterate_some, show k + (m + 1) = m + (k + 1) by omega]
      have h1 : e (some (m + (k + 1), 1)) = (epShift^[m + 1] e) (some (k, 1)) := by
        rw [epShift_iterate_some, show k + (m + 1) = m + (k + 1) by omega]
      have h2 : e (some (m + (k + 1), 2)) = (epShift^[m + 1] e) (some (k, 2)) := by
        rw [epShift_iterate_some, show k + (m + 1) = m + (k + 1) by omega]
      rw [h0, h1, h2]
      rfl
  have htail :
      (∑' r : ℕ, gamma ^ (r + 1) * rolloutRewardFrom θ (initState (e none)) e (m + (r + 1))) =
      gamma * ∑' r : ℕ, gamma ^ r *
        rolloutRewardFrom θ (stepNext p.1 p.2 (e (some (m, 2)))) (epShift^[m + 1] e) (0 + r) := by
    have hfn :
        (fun r : ℕ => gamma ^ (r + 1) * rolloutRewardFrom θ (initState (e none)) e (m + (r + 1))) =
        fun r : ℕ => gamma * (gamma ^ r *
          rolloutRewardFrom θ (stepNext p.1 p.2 (e (some (m, 2)))) (epShift^[m + 1] e) (0 + r)) := by
      funext r
      rw [pow_succ', mul_assoc]
      congr 2
      rw [zero_add]
      unfold rolloutRewardFrom rolloutActionFrom
      have hs := hshift_state r
      have h0 : e (some (m + (r + 1), 0)) = (epShift^[m + 1] e) (some (r, 0)) := by
        rw [epShift_iterate_some, show r + (m + 1) = m + (r + 1) by omega]
      have h1 : e (some (m + (r + 1), 1)) = (epShift^[m + 1] e) (some (r, 1)) := by
        rw [epShift_iterate_some, show r + (m + 1) = m + (r + 1) by omega]
      have h3 : e (some (m + (r + 1), 3)) = (epShift^[m + 1] e) (some (r, 3)) := by
        rw [epShift_iterate_some, show r + (m + 1) = m + (r + 1) by omega]
      have hgen : ∀ (x₁ x₂ : State) (u0 u1 u3 v0 v1 v3 : unitInterval),
          x₁ = x₂ → u0 = v0 → u1 = v1 → u3 = v3 →
          realizedReward x₁ (stepAction θ x₁ u0 u1) (unitNoise u3) =
          realizedReward x₂ (stepAction θ x₂ v0 v1) (unitNoise v3) := by
        rintro x₁ _ u0 u1 u3 _ _ _ rfl rfl rfl rfl; rfl
      exact hgen _ _ _ _ _ _ _ _ hs h0 h1 h3
    rw [hfn, tsum_mul_left]
  rw [hhead, htail]
  rfl

lemma measurable_returnFromSA (θ : PolicyParam) (p : SA) (m : ℕ) :
    Measurable (returnFromSA θ p m) := by
  unfold returnFromSA
  have hm1 : Measurable (fun e : EpSpace => realizedReward p.1 p.2 (unitNoise (e (some (m, 3))))) := by
    rcases p with ⟨x, a⟩
    cases x with
    | s =>
      by_cases ha : a = 0
      · simp only [realizedReward, ha, ↓reduceIte]; exact measurable_const
      · simp only [realizedReward, ha, ↓reduceIte]
        exact measurable_const.add (measurable_unitNoise.comp (measurable_pi_apply (some (m, 3) : Slot)))
    | g =>
      by_cases ha : a = 0
      · simp only [realizedReward, ha, ↓reduceIte]
        exact measurable_const.add (measurable_unitNoise.comp (measurable_pi_apply (some (m, 3) : Slot)))
      · simp only [realizedReward, ha, ↓reduceIte]; exact measurable_const
    | perp => simp only [realizedReward]; exact measurable_const
  have hm2 : Measurable (fun e : EpSpace =>
      rolloutReturnFrom θ (stepNext p.1 p.2 (e (some (m, 2)))) (epShift^[m + 1] e) 0) := by
    have hpair : Measurable (fun z : State × EpSpace => rolloutReturnFrom θ z.1 z.2 0) :=
      measurable_prod_of_countable_left (fun y => measurable_rolloutReturnFrom θ y 0)
    exact hpair.comp (((measurable_stepNext p.1 p.2).comp (measurable_pi_apply (some (m, 2) : Slot))).prodMk
      (measurable_epShift.iterate (m + 1)))
  exact hm1.add (measurable_const.mul hm2)

lemma abs_returnFromSA_le (θ : PolicyParam) (p : SA) (m : ℕ) (e : EpSpace) :
    |returnFromSA θ p m e| ≤ R_max + gamma * B_max := by
  unfold returnFromSA
  have h1 := abs_realizedReward_le p.1 p.2 (abs_unitNoise_le_eta (e (some (m, 3))))
  have h2 := abs_rolloutReturnFrom_le θ (stepNext p.1 p.2 (e (some (m, 2)))) (epShift^[m + 1] e) 0
  have h3 : |gamma * rolloutReturnFrom θ (stepNext p.1 p.2 (e (some (m, 2)))) (epShift^[m + 1] e) 0| ≤
      gamma * B_max := by
    rw [abs_mul, abs_of_nonneg (le_of_lt gamma_pos)]
    exact mul_le_mul_of_nonneg_left h2 (le_of_lt gamma_pos)
  linarith [abs_add_le (realizedReward p.1 p.2 (unitNoise (e (some (m, 3)))))
    (gamma * rolloutReturnFrom θ (stepNext p.1 p.2 (e (some (m, 2)))) (epShift^[m + 1] e) 0)]

lemma integral_returnFromSA_eq_Q_bellman (θ : PolicyParam) (p : SA) (m : ℕ) :
    ∫ e : EpSpace, returnFromSA θ p m e ∂μEp = Q_bellman (policyOf θ) p := by
  unfold returnFromSA Q_bellman
  have hm1 : Measurable (fun e : EpSpace => realizedReward p.1 p.2 (unitNoise (e (some (m, 3))))) := by
    rcases p with ⟨x, a⟩
    cases x with
    | s =>
      by_cases ha : a = 0
      · simp only [realizedReward, ha, ↓reduceIte]; exact measurable_const
      · simp only [realizedReward, ha, ↓reduceIte]
        exact measurable_const.add (measurable_unitNoise.comp (measurable_pi_apply (some (m, 3) : Slot)))
    | g =>
      by_cases ha : a = 0
      · simp only [realizedReward, ha, ↓reduceIte]
        exact measurable_const.add (measurable_unitNoise.comp (measurable_pi_apply (some (m, 3) : Slot)))
      · simp only [realizedReward, ha, ↓reduceIte]; exact measurable_const
    | perp => simp only [realizedReward]; exact measurable_const
  have hint1 : Integrable (fun e : EpSpace => realizedReward p.1 p.2 (unitNoise (e (some (m, 3))))) μEp :=
    integrable_of_bounded_measurable hm1 (fun e => abs_realizedReward_le p.1 p.2 (abs_unitNoise_le_eta _))
  have hm2 : Measurable (fun e : EpSpace =>
      rolloutReturnFrom θ (stepNext p.1 p.2 (e (some (m, 2)))) (epShift^[m + 1] e) 0) := by
    have hpair : Measurable (fun z : State × EpSpace => rolloutReturnFrom θ z.1 z.2 0) :=
      measurable_prod_of_countable_left (fun y => measurable_rolloutReturnFrom θ y 0)
    exact hpair.comp (((measurable_stepNext p.1 p.2).comp (measurable_pi_apply (some (m, 2) : Slot))).prodMk
      (measurable_epShift.iterate (m + 1)))
  have hint2 : Integrable (fun e : EpSpace =>
      gamma * rolloutReturnFrom θ (stepNext p.1 p.2 (e (some (m, 2)))) (epShift^[m + 1] e) 0) μEp :=
    (integrable_of_bounded_measurable hm2 (fun e => abs_rolloutReturnFrom_le θ _ _ 0)).const_mul gamma
  rw [integral_add hint1 hint2, integral_realizedReward_unitNoise, integral_const_mul]
  congr 2
  have hdecomp :
      (fun e : EpSpace => rolloutReturnFrom θ (stepNext p.1 p.2 (e (some (m, 2)))) (epShift^[m + 1] e) 0) =
      fun e => ∑ y : State,
        ({e' : EpSpace | stepNext p.1 p.2 (e' (some (m, 2))) = y}).indicator (fun _ => (1 : ℝ)) e *
          rolloutReturnFrom θ y (epShift^[m + 1] e) 0 := by
    funext e
    rw [Finset.sum_eq_single (stepNext p.1 p.2 (e (some (m, 2))))]
    · simp
    · intro y _ hy
      have hnot : e ∉ {e' : EpSpace | stepNext p.1 p.2 (e' (some (m, 2))) = y} := by
        intro h; exact hy h.symm
      simp [Set.indicator_of_notMem hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdecomp, integral_finset_sum]
  · refine Finset.sum_congr rfl fun y _ => ?_
    let Sy : Set EpSpace := {e' | stepNext p.1 p.2 (e' (some (m, 2))) = y}
    have hmSy : MeasurableSet Sy :=
      ((measurable_stepNext p.1 p.2).comp (measurable_pi_apply (some (m, 2) : Slot)))
        (MeasurableSet.singleton y)
    have hF : Integrable (Sy.indicator (fun _ => (1 : ℝ))) μEp :=
      integrable_of_bounded_measurable (C := 1) (measurable_const.indicator hmSy) (fun e => by
        by_cases h : e ∈ Sy
        · rw [Set.indicator_of_mem h]; norm_num
        · rw [Set.indicator_of_notMem h]; norm_num)
    have hG : Integrable (fun e : EpSpace => rolloutReturnFrom θ y (epShift^[m + 1] e) 0) μEp :=
      integrable_of_bounded_measurable
        ((measurable_rolloutReturnFrom θ y 0).comp (measurable_epShift.iterate (m + 1)))
        (fun e => abs_rolloutReturnFrom_le θ y _ 0)
    rw [integral_μEp_mul_of_split (· = some (m, 2)) hF hG
      (fun f g h => by
        have h2 := h (some (m, 2)) rfl
        have hiff : f ∈ Sy ↔ g ∈ Sy := by simp [Sy, h2]
        by_cases hf : f ∈ Sy
        · rw [Set.indicator_of_mem hf, Set.indicator_of_mem (hiff.mp hf)]
        · rw [Set.indicator_of_notMem hf, Set.indicator_of_notMem (mt hiff.mpr hf)])
      (fun f g h => rolloutReturnFrom_dep_tail θ y (m + 1) f g fun k hk j =>
        h (some (k, j)) (by intro heq; simp only [Option.some.injEq, Prod.mk.injEq] at heq; omega))]
    rw [integral_indicator_const (1 : ℝ) hmSy, smul_eq_mul, mul_one]
    have hshift : (∫ e : EpSpace, rolloutReturnFrom θ y (epShift^[m + 1] e) 0 ∂μEp) =
        V_bellman (policyOf θ) y := by
      have hmp := measurePreserving_epShift_iterate (m + 1)
      change (∫ e : EpSpace, (fun e' => rolloutReturnFrom θ y e' 0) (epShift^[m + 1] e) ∂μEp) = _
      rw [← integral_map hmp.measurable.aemeasurable (measurable_rolloutReturnFrom θ y 0).aestronglyMeasurable,
        hmp.map_eq]
      exact expected_returnFrom_eq_V_bellman θ y
    rw [hshift]
    change μEp.real Sy * V_bellman (policyOf θ) y = _
    rw [Measure.real, μEp_stepNext p.1 p.2 m y, ENNReal.toReal_ofReal (transProb_nonneg p.1 p.2 y)]
  · intro y _
    have hmSy : MeasurableSet {e' : EpSpace | stepNext p.1 p.2 (e' (some (m, 2))) = y} :=
      ((measurable_stepNext p.1 p.2).comp (measurable_pi_apply (some (m, 2) : Slot)))
        (MeasurableSet.singleton y)
    refine integrable_of_bounded_measurable (C := B_max)
      ((measurable_const.indicator hmSy).mul
        ((measurable_rolloutReturnFrom θ y 0).comp (measurable_epShift.iterate (m + 1)))) fun e => ?_
    rw [abs_mul]
    have h1 : |({e' : EpSpace | stepNext p.1 p.2 (e' (some (m, 2))) = y}).indicator (fun _ => (1 : ℝ)) e| ≤ 1 := by
      by_cases h : e ∈ {e' : EpSpace | stepNext p.1 p.2 (e' (some (m, 2))) = y}
      · rw [Set.indicator_of_mem h]; norm_num
      · rw [Set.indicator_of_notMem h]; norm_num
    have h2 := abs_rolloutReturnFrom_le θ y (epShift^[m + 1] e) 0
    have hB : 0 ≤ B_max := by rw [B_max_val]; norm_num
    nlinarith [abs_nonneg (rolloutReturnFrom θ y (epShift^[m + 1] e) 0)]

-- Coordinate predicate for past of step m up to action selection
def slotPast (m : ℕ) : Slot → Prop
  | none => True
  | some (k, j) => k < m ∨ (k = m ∧ (j = 0 ∨ j = 1))

instance (m : ℕ) : DecidablePred (slotPast m) := fun s => by
  cases s with
  | none => exact isTrue trivial
  | some q =>
    rcases q with ⟨k, j⟩
    dsimp [slotPast]
    infer_instance

lemma strong_markov_first_visit (θ : PolicyParam) (p : SA) (c : ℝ) :
    ∫ e : EpSpace, firstVisitInd θ e p * (firstVisitReturn θ e p - c) ∂μEp =
      pHit θ p * (Q_bellman (policyOf θ) p - c) := by
  classical
  let E : ℕ → Set EpSpace := fun m => {e : EpSpace | ∃ h : visited θ e p, Nat.find h = m}
  have hmE : ∀ m, MeasurableSet (E m) := fun m => measurableSet_firstVisit_eq θ p m
  have hdisj : Pairwise fun m1 m2 => Disjoint (E m1) (E m2) := by
    intro m1 m2 hne
    rw [Set.disjoint_left]
    rintro e ⟨h1, hm1⟩ ⟨h2, hm2⟩
    exact hne (hm1.symm.trans hm2)
  have hunion : (⋃ m : ℕ, E m) = {e : EpSpace | visited θ e p} := by
    ext e
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, E]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨Nat.find h, h, rfl⟩⟩
  -- Pointwise decomposition as a limit of finite partial sums
  let f : ℕ → EpSpace → ℝ := fun m e =>
    (E m).indicator (fun _ => (1 : ℝ)) e * (returnFromSA θ p m e - c)
  have hf_meas : ∀ m, Measurable (f m) := fun m =>
    (measurable_const.indicator (hmE m)).mul ((measurable_returnFromSA θ p m).sub measurable_const)
  have hf_eq : ∀ N e,
      ∑ m ∈ Finset.range N, f m e =
      (⋃ m ∈ Finset.range N, E m).indicator (fun e' => firstVisitInd θ e' p * (firstVisitReturn θ e' p - c)) e := by
    intro N e
    by_cases hv : ∃ m ∈ Finset.range N, e ∈ E m
    · rcases hv with ⟨m₀, hm₀N, hm₀⟩
      have hmem : e ∈ ⋃ m ∈ Finset.range N, E m := Set.mem_biUnion hm₀N hm₀
      rw [Set.indicator_of_mem hmem, Finset.sum_eq_single m₀]
      · rcases hm₀ with ⟨hvis, hfind⟩
        have hSA : rolloutSA θ e m₀ = p := hfind ▸ Nat.find_spec hvis
        simp only [f, Set.indicator_of_mem (show e ∈ E m₀ from ⟨hvis, hfind⟩), one_mul]
        unfold firstVisitInd firstVisitReturn
        rw [if_pos hvis, dif_pos hvis, one_mul, hfind, rolloutReturn_eq_returnFromSA θ p m₀ e hSA]
      · intro m _ hmne
        have hnot : e ∉ E m := Set.disjoint_left.mp (hdisj hmne.symm) hm₀
        simp [f, Set.indicator_of_notMem hnot]
      · intro h; exact absurd hm₀N h
    · have hnot : e ∉ ⋃ m ∈ Finset.range N, E m := by
        simpa [Set.mem_iUnion] using hv
      rw [Set.indicator_of_notMem hnot]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hnotm : e ∉ E m := fun h => hv ⟨m, hm, h⟩
      simp [f, Set.indicator_of_notMem hnotm]
  have htend : ∀ e : EpSpace,
      Filter.Tendsto (fun N => ∑ m ∈ Finset.range N, f m e) Filter.atTop
        (nhds (firstVisitInd θ e p * (firstVisitReturn θ e p - c))) := by
    intro e
    by_cases hv : visited θ e p
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (Nat.find hv)] with N hN
      rw [hf_eq N e, Set.indicator_of_mem]
      exact Set.mem_biUnion (Finset.mem_range.mpr hN) ⟨hv, rfl⟩
    · have hzero : ∀ N, ∑ m ∈ Finset.range N, f m e = 0 := by
        intro N
        rw [hf_eq N e, Set.indicator_of_notMem]
        rintro h
        rcases Set.mem_iUnion₂.mp h with ⟨_, _, h', _⟩
        exact hv h'
      simp_rw [hzero]
      have hrhs : firstVisitInd θ e p * (firstVisitReturn θ e p - c) = 0 := by
        unfold firstVisitInd; rw [if_neg hv, zero_mul]
      rw [hrhs]
      exact tendsto_const_nhds
  -- Dominated convergence for the finite partial sums
  have hbound : ∀ N e, ‖∑ m ∈ Finset.range N, f m e‖ ≤ B_max + |c| := by
    intro N e
    rw [hf_eq N e, Real.norm_eq_abs]
    by_cases h : e ∈ ⋃ m ∈ Finset.range N, E m
    · rw [Set.indicator_of_mem h]
      unfold firstVisitInd
      by_cases hv : visited θ e p
      · rw [if_pos hv, one_mul]
        linarith [abs_sub (firstVisitReturn θ e p) c, abs_firstVisitReturn_le θ e p]
      · rw [if_neg hv, zero_mul, abs_zero]
        have hB : 0 ≤ B_max := by rw [B_max_val]; norm_num
        linarith [abs_nonneg c]
    · rw [Set.indicator_of_notMem h, abs_zero]
      have hB : 0 ≤ B_max := by rw [B_max_val]; norm_num
      linarith [abs_nonneg c]
  have hlim_int : Filter.Tendsto (fun N => ∫ e : EpSpace, ∑ m ∈ Finset.range N, f m e ∂μEp)
      Filter.atTop (nhds (∫ e : EpSpace, firstVisitInd θ e p * (firstVisitReturn θ e p - c) ∂μEp)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B_max + |c|)
      (fun N => (Finset.measurable_sum _ fun m _ => hf_meas m).aestronglyMeasurable)
      (integrable_const _) (fun N => ae_of_all _ (hbound N)) (ae_of_all _ htend)
  -- Evaluate each term ∫ f m by product splitting at slotPast m
  have hterm : ∀ m : ℕ, ∫ e : EpSpace, f m e ∂μEp =
      (μEp (E m)).toReal * (Q_bellman (policyOf θ) p - c) := by
    intro m
    have hF : Integrable ((E m).indicator (fun _ => (1 : ℝ))) μEp :=
      integrable_of_bounded_measurable (C := 1) (measurable_const.indicator (hmE m)) (fun e => by
        by_cases h : e ∈ E m
        · rw [Set.indicator_of_mem h]; norm_num
        · rw [Set.indicator_of_notMem h]; norm_num)
    have hG : Integrable (fun e : EpSpace => returnFromSA θ p m e - c) μEp :=
      (integrable_of_bounded_measurable (measurable_returnFromSA θ p m)
        (abs_returnFromSA_le θ p m)).sub (integrable_const c)
    have hF_dep : ∀ e₁ e₂, (∀ s, slotPast m s → e₁ s = e₂ s) →
        (E m).indicator (fun _ => (1 : ℝ)) e₁ = (E m).indicator (fun _ => (1 : ℝ)) e₂ := by
      intro e₁ e₂ h
      have hnone : e₁ none = e₂ none := h none trivial
      have hSA_le : ∀ k ≤ m, rolloutSA θ e₁ k = rolloutSA θ e₂ k := by
        intro k hk
        unfold rolloutSA
        rw [hnone]
        exact rolloutSAFrom_dep θ (initState (e₂ none)) k e₁ e₂
          (fun j hj r _ => h (some (j, r)) (Or.inl (lt_of_lt_of_le hj hk)))
          (h (some (k, 0)) (by
            rcases lt_or_eq_of_le hk with hlt | rfl
            · exact Or.inl hlt
            · exact Or.inr ⟨rfl, Or.inl rfl⟩))
          (h (some (k, 1)) (by
            rcases lt_or_eq_of_le hk with hlt | rfl
            · exact Or.inl hlt
            · exact Or.inr ⟨rfl, Or.inr rfl⟩))
      have hiff : e₁ ∈ E m ↔ e₂ ∈ E m := by
        have hmem_char : ∀ e : EpSpace, e ∈ E m ↔
            (rolloutSA θ e m = p ∧ ∀ j < m, rolloutSA θ e j ≠ p) := by
          intro e
          constructor
          · rintro ⟨hvis, hfind⟩
            exact ⟨hfind ▸ Nat.find_spec hvis, fun j hj => Nat.find_min hvis (hfind.symm ▸ hj)⟩
          · rintro ⟨hm, hprev⟩
            have hvis : visited θ e p := ⟨m, hm⟩
            refine ⟨hvis, le_antisymm (Nat.find_min' hvis hm) ?_⟩
            by_contra hlt
            exact hprev (Nat.find hvis) (lt_of_not_ge hlt) (Nat.find_spec hvis)
        rw [hmem_char, hmem_char, hSA_le m le_rfl]
        refine and_congr_right fun _ => forall_congr' fun j => ?_
        constructor <;> intro hj hlt
        · rw [← hSA_le j (le_of_lt hlt)]; exact hj hlt
        · rw [hSA_le j (le_of_lt hlt)]; exact hj hlt
      by_cases hm1 : e₁ ∈ E m
      · rw [Set.indicator_of_mem hm1, Set.indicator_of_mem (hiff.mp hm1)]
      · rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem (mt hiff.mpr hm1)]
    have hG_dep : ∀ e₁ e₂, (∀ s, ¬ slotPast m s → e₁ s = e₂ s) →
        returnFromSA θ p m e₁ - c = returnFromSA θ p m e₂ - c := by
      intro e₁ e₂ h
      unfold returnFromSA
      have h2 : e₁ (some (m, 2)) = e₂ (some (m, 2)) := h (some (m, 2)) (by
        simp [slotPast])
      have h3 : e₁ (some (m, 3)) = e₂ (some (m, 3)) := h (some (m, 3)) (by
        simp [slotPast])
      rw [h2, h3, rolloutReturnFrom_dep_tail θ _ (m + 1) e₁ e₂ (fun k hk j =>
        h (some (k, j)) (by simp [slotPast]; omega))]
    rw [integral_μEp_mul_of_split (slotPast m) hF hG hF_dep hG_dep,
      integral_indicator_const (1 : ℝ) (hmE m), smul_eq_mul, mul_one,
      integral_sub (integrable_of_bounded_measurable (measurable_returnFromSA θ p m)
        (abs_returnFromSA_le θ p m)) (integrable_const c),
      integral_returnFromSA_eq_Q_bellman, integral_const]
    simp [Measure.real]
  -- Evaluate the limit of the partial sums via countable additivity of μEp
  have hpart_eq : ∀ N : ℕ,
      (∫ e : EpSpace, ∑ m ∈ Finset.range N, f m e ∂μEp) =
      (∑ m ∈ Finset.range N, (μEp (E m)).toReal) * (Q_bellman (policyOf θ) p - c) := by
    intro N
    rw [integral_finset_sum]
    · simp_rw [hterm, ← Finset.sum_mul]
    · intro m _
      refine integrable_of_bounded_measurable (C := R_max + gamma * B_max + |c|) (hf_meas m) fun e => ?_
      rw [abs_mul]
      have h1 : |(E m).indicator (fun _ => (1 : ℝ)) e| ≤ 1 := by by_cases h : e ∈ E m <;> simp [h]
      have h2 : |returnFromSA θ p m e - c| ≤ R_max + gamma * B_max + |c| := by
        linarith [abs_sub (returnFromSA θ p m e) c, abs_returnFromSA_le θ p m e]
      have hnn : 0 ≤ R_max + gamma * B_max + |c| := by
        have hR : 0 ≤ R_max := by norm_num [R_max]
        have hB : 0 ≤ B_max := by rw [B_max_val]; norm_num
        nlinarith [gamma_pos, abs_nonneg c]
      nlinarith [abs_nonneg (returnFromSA θ p m e - c)]
  have hsum_meas : Filter.Tendsto (fun N => ∑ m ∈ Finset.range N, (μEp (E m)).toReal)
      Filter.atTop (nhds (pHit θ p)) := by
    have htsum : (∑' m : ℕ, μEp (E m)) = μEp {e : EpSpace | visited θ e p} := by
      rw [← hunion, measure_iUnion hdisj hmE]
    have hne : ∀ m, μEp (E m) ≠ ⊤ := fun m => measure_ne_top μEp _
    have hsum_ne : (∑' m : ℕ, μEp (E m)) ≠ ⊤ := htsum ▸ measure_ne_top μEp _
    have hs : Summable (fun m : ℕ => (μEp (E m)).toReal) :=
      ENNReal.summable_toReal hsum_ne
    have htsum_real : (∑' m : ℕ, (μEp (E m)).toReal) = pHit θ p := by
      unfold pHit
      rw [← htsum, ENNReal.tsum_toReal_eq hne]
    simpa [htsum_real] using hs.hasSum.tendsto_sum_nat
  have hlim2 : Filter.Tendsto (fun N => ∫ e : EpSpace, ∑ m ∈ Finset.range N, f m e ∂μEp)
      Filter.atTop (nhds (pHit θ p * (Q_bellman (policyOf θ) p - c))) := by
    simp_rw [hpart_eq]
    exact hsum_meas.mul_const _
  exact tendsto_nhds_unique hlim_int hlim2

-- Section 3.4: Exact 2-state hitting probabilities and Lemma 5

def uHit (θ : PolicyParam) (p : SA) (x : State) : ℝ :=
  (μEp {e : EpSpace | visitedFrom θ x e p}).toReal

lemma rolloutStateFrom_perp (θ : PolicyParam) (e : EpSpace) (m : ℕ) :
    rolloutStateFrom θ .perp e m = .perp := by
  induction m with
  | zero => rfl
  | succ n ih =>
    change stepNext (rolloutStateFrom θ .perp e n) _ _ = .perp
    rw [ih]; rfl

lemma uHit_perp_eq_zero (θ : PolicyParam) {p : SA} (hp : p.1 ≠ .perp) :
    uHit θ p .perp = 0 := by
  unfold uHit
  have hempty : {e : EpSpace | visitedFrom θ .perp e p} = ∅ := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, visitedFrom, not_exists]
    intro m hm
    have h1 : rolloutStateFrom θ .perp e m = p.1 := congrArg Sigma.fst hm
    rw [rolloutStateFrom_perp] at h1
    exact hp h1.symm
  rw [hempty, measure_empty, ENNReal.toReal_zero]

lemma pHit_eq_sum_uHit (θ : PolicyParam) (p : SA) :
    pHit θ p = mu_s * uHit θ p .s + mu_g * uHit θ p .g + mu_perp * uHit θ p .perp := by
  have heq : {e : EpSpace | visited θ e p} =
      ⋃ x : State, ({e : EpSpace | initState (e none) = x} ∩ {e : EpSpace | visitedFrom θ x e p}) := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, visited]
    exact ⟨fun h => ⟨initState (e none), rfl, h⟩, fun ⟨x, hx, h⟩ => hx ▸ h⟩
  have hdisj : Pairwise fun x1 x2 : State =>
      Disjoint ({e : EpSpace | initState (e none) = x1} ∩ {e : EpSpace | visitedFrom θ x1 e p})
        ({e : EpSpace | initState (e none) = x2} ∩ {e : EpSpace | visitedFrom θ x2 e p}) := by
    intro x1 x2 hne
    rw [Set.disjoint_left]
    rintro e ⟨h1, _⟩ ⟨h2, _⟩
    exact hne (h1.symm.trans h2)
  have hm : ∀ x : State, MeasurableSet
      ({e : EpSpace | initState (e none) = x} ∩ {e : EpSpace | visitedFrom θ x e p}) := fun x =>
    ((measurable_initState.comp (measurable_pi_apply none)) (MeasurableSet.singleton x)).inter
      (measurableSet_visitedFrom θ x p)
  have hsum : μEp {e : EpSpace | visited θ e p} =
      ∑ x : State, ENNReal.ofReal (mu0 x) * μEp {e : EpSpace | visitedFrom θ x e p} := by
    rw [heq, measure_iUnion hdisj hm, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hmInit : MeasurableSet {e : EpSpace | initState (e none) = x} :=
      (measurable_initState.comp (measurable_pi_apply (none : Slot))) (MeasurableSet.singleton x)
    rw [μEp_inter_of_split (· = none) hmInit (measurableSet_visitedFrom θ x p)
      (fun f g h => by simp [h none rfl])
      (fun f g h => visitedFrom_dep_tail θ x p f g (fun m j _ => h (some (m, j)) (by simp))),
      μEp_initState]
  unfold pHit uHit
  rw [hsum, ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  rw [State.sum_univ]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt (mu0_pos _))]
  rfl

-- One-step hitting recursion for uHit
lemma uHit_step_eq (θ : PolicyParam) (p : SA) (x : State) :
    uHit θ p x =
      (if hx : x = p.1 then
        policyOf θ x (hx ▸ p.2) +
        ∑ a : Action x, if a = (hx ▸ p.2) then 0 else
          policyOf θ x a * ∑ y : State, transProb x a y * uHit θ p y
      else
        ∑ a : Action x, policyOf θ x a * ∑ y : State, transProb x a y * uHit θ p y) := by
  let S_hit : Set EpSpace := {e | visitedFrom θ x e p}
  let Sa : Action x → Set EpSpace := fun a =>
    {e | stepAction θ x (e (some (0, 0))) (e (some (0, 1))) = a}
  let Sy : Action x → State → Set EpSpace := fun a y =>
    {e | stepNext x a (e (some (0, 2))) = y}
  let Stail : State → Set EpSpace := fun y =>
    {e | visitedFrom θ y (epShift e) p}
  have hmSa : ∀ a, MeasurableSet (Sa a) := fun a => by
    have hm01 : Measurable (fun e : EpSpace => (e (some (0, 0)), e (some (0, 1)))) :=
      (measurable_pi_apply (some (0, 0) : Slot)).prodMk (measurable_pi_apply (some (0, 1) : Slot))
    exact ((measurable_stepAction_pair θ x).comp hm01) (MeasurableSet.singleton a)
  have hmSy : ∀ a y, MeasurableSet (Sy a y) := fun a y =>
    ((measurable_stepNext x a).comp (measurable_pi_apply (some (0, 2) : Slot))) (MeasurableSet.singleton y)
  have hmStail : ∀ y, MeasurableSet (Stail y) := fun y =>
    (measurableSet_visitedFrom θ y p).preimage measurable_epShift
  let p0 : Slot → Prop := fun s => match s with | some (0, _) => True | _ => False
  haveI : DecidablePred p0 := fun s => by
    cases s with
    | none => exact isFalse (by simp [p0])
    | some q => rcases q with ⟨m, j⟩; cases m <;> [exact isTrue (by simp [p0]); exact isFalse (by simp [p0])]
  have hm_ay : ∀ a y, μEp (Sa a ∩ Sy a y ∩ Stail y) =
      ENNReal.ofReal (policyOf θ x a) * ENNReal.ofReal (transProb x a y) *
        μEp {e | visitedFrom θ y e p} := by
    intro a y
    have h1 : μEp ((Sa a ∩ Sy a y) ∩ Stail y) = μEp (Sa a ∩ Sy a y) * μEp (Stail y) :=
      μEp_inter_of_split p0 ((hmSa a).inter (hmSy a y)) (hmStail y)
        (fun f g h => by
          simp [Sa, Sy, h (some (0, 0)) (by simp [p0]),
            h (some (0, 1)) (by simp [p0]), h (some (0, 2)) (by simp [p0])])
        (fun f g h => by
          refine visitedFrom_dep_tail θ y p (epShift f) (epShift g) fun m j _ => ?_
          exact h (some (m + 1, j)) (by simp [p0]))
    have h2 : μEp (Sa a ∩ Sy a y) = μEp (Sa a) * μEp (Sy a y) :=
      μEp_inter_of_split
        (fun s => s = some (0, 0) ∨ s = some (0, 1)) (hmSa a) (hmSy a y)
        (fun f g h => by simp [Sa, h _ (Or.inl rfl), h _ (Or.inr rfl)])
        (fun f g h => by
          have hne : ¬ ((some (0, (2 : Fin 4)) : Slot) = some (0, 0) ∨
            (some (0, (2 : Fin 4)) : Slot) = some (0, 1)) := by decide
          simp [Sy, h _ hne])
    have h3 : μEp (Stail y) = μEp {e | visitedFrom θ y e p} :=
      measurePreserving_epShift.measure_preimage (measurableSet_visitedFrom θ y p).nullMeasurableSet
    rw [h1, h2, h3, μEp_stepAction θ x 0 a, μEp_stepNext x a 0 y]
  -- Helper: measure of ⋃ y, Sa a ∩ Sy a y ∩ Stail y
  have hm_a_tail : ∀ a : Action x,
      μEp (Sa a ∩ {e | ∃ m : ℕ, rolloutSAFrom θ x e (m + 1) = p}) =
      ∑ y : State, ENNReal.ofReal (policyOf θ x a) * ENNReal.ofReal (transProb x a y) *
        μEp {e | visitedFrom θ y e p} := by
    intro a
    have heq : Sa a ∩ {e | ∃ m : ℕ, rolloutSAFrom θ x e (m + 1) = p} =
        ⋃ y : State, (Sa a ∩ Sy a y ∩ Stail y) := by
      ext e
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iUnion, Sa, Sy, Stail, visitedFrom]
      constructor
      · rintro ⟨ha, m, hm⟩
        refine ⟨stepNext x a (e (some (0, 2))), ⟨ha, rfl⟩, m, ?_⟩
        rw [rolloutSAFrom_succ, ha] at hm
        exact hm
      · rintro ⟨y, ⟨ha, hy⟩, m, hm⟩
        refine ⟨ha, m, ?_⟩
        rw [rolloutSAFrom_succ, ha, hy]
        exact hm
    have hdisj : Pairwise fun y1 y2 : State =>
        Disjoint (Sa a ∩ Sy a y1 ∩ Stail y1) (Sa a ∩ Sy a y2 ∩ Stail y2) := by
      intro y1 y2 hne
      rw [Set.disjoint_left]
      rintro e ⟨⟨_, h1⟩, _⟩ ⟨⟨_, h2⟩, _⟩
      exact hne (h1.symm.trans h2)
    rw [heq, measure_iUnion hdisj (fun y => ((hmSa a).inter (hmSy a y)).inter (hmStail y)), tsum_fintype]
    exact Finset.sum_congr rfl fun y _ => hm_ay a y
  -- Partition S_hit by step-0 action a
  have hpart : S_hit = ⋃ a : Action x, (Sa a ∩ S_hit) := by
    ext e; simp only [Set.mem_iUnion, Set.mem_inter_iff, Sa]
    exact ⟨fun h => ⟨stepAction θ x (e (some (0, 0))) (e (some (0, 1))), rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  have hdisj_a : Pairwise fun a1 a2 : Action x => Disjoint (Sa a1 ∩ S_hit) (Sa a2 ∩ S_hit) := by
    intro a1 a2 hne
    rw [Set.disjoint_left]
    rintro e ⟨h1, _⟩ ⟨h2, _⟩
    exact hne (h1.symm.trans h2)
  have hm_part : μEp S_hit = ∑ a : Action x, μEp (Sa a ∩ S_hit) := by
    nth_rw 1 [hpart]
    rw [measure_iUnion hdisj_a (fun a => (hmSa a).inter (measurableSet_visitedFrom θ x p)),
      tsum_fintype]
  have hstep0 : ∀ e : EpSpace, visitedFrom θ x e p ↔
      (rolloutSAFrom θ x e 0 = p ∨ ∃ m : ℕ, rolloutSAFrom θ x e (m + 1) = p) := by
    intro e
    unfold visitedFrom
    constructor
    · rintro ⟨m, hm⟩
      cases m with | zero => exact Or.inl hm | succ k => exact Or.inr ⟨k, hm⟩
    · rintro (h | ⟨k, hk⟩)
      · exact ⟨0, h⟩
      · exact ⟨k + 1, hk⟩
  by_cases hx : x = p.1
  · simp only [hx, ↓reduceDIte]
    subst hx
    have hterm_a : ∀ a : Action p.1,
        (μEp (Sa a ∩ S_hit)).toReal =
        if a = p.2 then policyOf θ p.1 p.2
        else policyOf θ p.1 a * ∑ y : State, transProb p.1 a y * uHit θ p y := by
      intro a
      by_cases ha : a = p.2
      · subst ha
        simp only [↓reduceIte]
        have heq : Sa p.2 ∩ S_hit = Sa p.2 := by
          ext e
          simp only [Set.mem_inter_iff, and_iff_left_iff_imp, Sa, S_hit, visitedFrom]
          intro h
          refine ⟨0, ?_⟩
          change (⟨p.1, stepAction θ p.1 (e (some (0, 0))) (e (some (0, 1)))⟩ : SA) = p
          rw [h]
        rw [heq, μEp_stepAction θ p.1 0 p.2, ENNReal.toReal_ofReal ((isStochasticPolicy_policyOf θ).1 p.1 p.2)]
      · simp only [ha, ↓reduceIte]
        have heq : Sa a ∩ S_hit = Sa a ∩ {e | ∃ m : ℕ, rolloutSAFrom θ p.1 e (m + 1) = p} := by
          ext e
          simp only [Set.mem_inter_iff, Set.mem_setOf_eq, S_hit, hstep0]
          refine and_congr_right fun hsa => ?_
          have hne0 : rolloutSAFrom θ p.1 e 0 ≠ p := by
            intro h0
            have h2 : stepAction θ p.1 (e (some (0, 0))) (e (some (0, 1))) = p.2 := by
              have := congrArg (fun q : SA => q) h0
              cases p; simpa [rolloutSAFrom, rolloutStateFrom, rolloutActionFrom] using this
            exact ha (hsa.symm.trans h2)
          simp [hne0]
        rw [heq, hm_a_tail a, ENNReal.toReal_sum (fun y _ =>
          ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
            (measure_ne_top _ _))]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal ((isStochasticPolicy_policyOf θ).1 p.1 a),
          ENNReal.toReal_ofReal (transProb_nonneg p.1 a y)]
        unfold uHit; ring
    unfold uHit
    change (μEp S_hit).toReal = _
    rw [hm_part, ENNReal.toReal_sum (fun a _ => measure_ne_top _ _)]
    simp_rw [hterm_a]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.2)]
    simp only [↓reduceIte]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.2)]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [if_neg (Finset.mem_erase.mp ha).1]
    rfl
  · simp only [hx, ↓reduceDIte]
    have hterm_a : ∀ a : Action x,
        (μEp (Sa a ∩ S_hit)).toReal =
        policyOf θ x a * ∑ y : State, transProb x a y * uHit θ p y := by
      intro a
      have heq : Sa a ∩ S_hit = Sa a ∩ {e | ∃ m : ℕ, rolloutSAFrom θ x e (m + 1) = p} := by
        ext e
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, S_hit, hstep0]
        refine and_congr_right fun _ => ?_
        have hne0 : rolloutSAFrom θ x e 0 ≠ p := fun h0 => hx (congrArg Sigma.fst h0)
        simp [hne0]
      rw [heq, hm_a_tail a, ENNReal.toReal_sum (fun y _ =>
        ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          (measure_ne_top _ _))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal ((isStochasticPolicy_policyOf θ).1 x a),
        ENNReal.toReal_ofReal (transProb_nonneg x a y)]
      unfold uHit; ring
    unfold uHit
    change (μEp S_hit).toReal = _
    rw [hm_part, ENNReal.toReal_sum (fun a _ => measure_ne_top _ _)]
    exact Finset.sum_congr rfl fun a _ => hterm_a a

-- Clean 2-state hitting linear equations on {s, g}
lemma uHit_s_equations (θ : PolicyParam) (a : Action .s) :
    uHit θ ⟨.s, a⟩ .g = policyPgs (policyOf θ) * uHit θ ⟨.s, a⟩ .s ∧
    uHit θ ⟨.s, a⟩ .s = policyOf θ .s a +
      (policyPsg (policyOf θ) - policyOf θ .s a * transProb .s a .g) * uHit θ ⟨.s, a⟩ .g := by
  have hp0 : uHit θ ⟨.s, a⟩ .perp = 0 := uHit_perp_eq_zero θ (by intro h; cases h)
  constructor
  · have hg := uHit_step_eq θ ⟨.s, a⟩ .g
    simp only [show (State.g = State.s) ↔ False by decide, ↓reduceDIte, Fin.sum_univ_two] at hg
    simp [transProb, hp0] at hg
    simpa [policyPgs] using hg
  · have hs := uHit_step_eq θ ⟨.s, a⟩ .s
    simp only [↓reduceDIte] at hs
    rw [hs]
    congr 1
    have hterm : ∀ b : Action .s,
        (if b = a then 0 else policyOf θ .s b * ∑ y : State, transProb .s b y * uHit θ ⟨.s, a⟩ y) =
        (if b = a then 0 else policyOf θ .s b * transProb .s b .g) * uHit θ ⟨.s, a⟩ .g := by
      intro b
      by_cases hba : b = a
      · simp [hba]
      · simp only [hba, ↓reduceIte, State.sum_univ, hp0, mul_zero, add_zero]
        have ht0 : transProb .s b .s = 0 := by by_cases hb : b = 0 <;> simp [transProb, hb]
        rw [ht0, zero_mul, zero_add, mul_assoc]
    simp_rw [hterm, ← Finset.sum_mul]
    congr 1
    have hsum_all : (∑ b : Action .s, policyOf θ .s b * transProb .s b .g) = policyPsg (policyOf θ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Action .s))]
      have h0 : transProb .s 0 .g = 1 := by simp [transProb]
      rw [h0, mul_one]
      unfold policyPsg policySubMass
      congr 1
      rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Action .s))]
      simp only [↓reduceIte, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hne : b ≠ 0 := (Finset.mem_erase.mp hb).1
      simp [transProb, hne]
    rw [← hsum_all, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    rw [← Finset.add_sum_erase (s := Finset.univ) (f := fun b => policyOf θ .s b * transProb .s b .g)
      (Finset.mem_univ a)]
    simp only [↓reduceIte, zero_add]
    have hrest : (∑ b ∈ Finset.univ.erase a, if b = a then 0 else policyOf θ .s b * transProb .s b .g) =
        ∑ b ∈ Finset.univ.erase a, policyOf θ .s b * transProb .s b .g := by
      refine Finset.sum_congr rfl fun b hb => ?_
      simp [(Finset.mem_erase.mp hb).1]
    rw [hrest]; ring

lemma uHit_g_equations (θ : PolicyParam) (a : Action .g) :
    uHit θ ⟨.g, a⟩ .s = policyPsg (policyOf θ) * uHit θ ⟨.g, a⟩ .g ∧
    (a = 0 → uHit θ ⟨.g, 0⟩ .g = policyOf θ .g 0) ∧
    (a = 1 → policyOf θ .g 1 ≤ uHit θ ⟨.g, 1⟩ .g ∧ uHit θ ⟨.g, 1⟩ .g ≤ 1) := by
  have hp0 : uHit θ ⟨.g, a⟩ .perp = 0 := uHit_perp_eq_zero θ (by intro h; cases h)
  have hu_nn : ∀ x, 0 ≤ uHit θ ⟨.g, a⟩ x := fun _ => ENNReal.toReal_nonneg
  have hu_le1 : ∀ x, uHit θ ⟨.g, a⟩ x ≤ 1 := fun x => by
    unfold uHit
    have hle : μEp {e : EpSpace | visitedFrom θ x e ⟨.g, a⟩} ≤ 1 := by
      calc μEp {e : EpSpace | visitedFrom θ x e ⟨.g, a⟩} ≤ μEp Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle) ENNReal.one_ne_top).mpr hle
  refine ⟨?_, ?_, ?_⟩
  · have hs := uHit_step_eq θ ⟨.g, a⟩ .s
    simp only [show (State.s = State.g) ↔ False by decide, ↓reduceDIte] at hs
    rw [hs]
    have hterm : ∀ b : Action .s,
        policyOf θ .s b * ∑ y : State, transProb .s b y * uHit θ ⟨.g, a⟩ y =
        (policyOf θ .s b * transProb .s b .g) * uHit θ ⟨.g, a⟩ .g := by
      intro b
      simp only [State.sum_univ, hp0, mul_zero, add_zero]
      have ht0 : transProb .s b .s = 0 := by by_cases hb : b = 0 <;> simp [transProb, hb]
      rw [ht0, zero_mul, zero_add, mul_assoc]
    simp_rw [hterm, ← Finset.sum_mul]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Action .s))]
    have h0 : transProb .s 0 .g = 1 := by simp [transProb]
    rw [h0, mul_one]
    unfold policyPsg policySubMass
    congr 1
    rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Action .s))]
    simp only [↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hne : b ≠ 0 := (Finset.mem_erase.mp hb).1
    simp [transProb, hne]
  · intro ha
    subst ha
    have hg := uHit_step_eq θ ⟨.g, 0⟩ .g
    simp only [↓reduceDIte] at hg
    rw [hg, Fin.sum_univ_two]
    simp [transProb, hp0]
  · intro ha
    subst ha
    refine ⟨?_, hu_le1 .g⟩
    have hg := uHit_step_eq θ ⟨.g, 1⟩ .g
    simp only [↓reduceDIte] at hg
    rw [hg, Fin.sum_univ_two]
    simp [transProb]
    exact mul_nonneg ((isStochasticPolicy_policyOf θ).1 .g 0) (hu_nn .s)

-- Helper bounds for uHit and policyOf in singleton greedy regimes
def d_s_of (θ : PolicyParam) : ℝ := paramEps θ .s / 21
def d_g_of (θ : PolicyParam) : ℝ := paramEps θ .g / 2
def lam_hit : ℝ := 1 + 19 * (1 - qProb)

lemma d_s_of_pos (θ : PolicyParam) : 0 < d_s_of θ := by
  unfold d_s_of; linarith [paramEps_pos θ .s]

lemma d_s_of_le (θ : PolicyParam) : d_s_of θ ≤ 1 / 21 := by
  unfold d_s_of; linarith [paramEps_le_one θ .s]

lemma d_g_of_pos (θ : PolicyParam) : 0 < d_g_of θ := by
  unfold d_g_of; linarith [paramEps_pos θ .g]

lemma d_g_of_le (θ : PolicyParam) : d_g_of θ ≤ 1 / 2 := by
  unfold d_g_of; linarith [paramEps_le_one θ .g]

lemma policyOf_singleton_s {θ : PolicyParam} {a₀ : Action .s} (hM : θ.Ms.1 = {a₀}) (a : Action .s) :
    policyOf θ .s a = if a = a₀ then 1 - 20 * d_s_of θ else d_s_of θ := by
  unfold policyOf paramGreedy d_s_of
  simp only [hM, Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one, Fintype.card_fin]
  by_cases ha : a = a₀
  · simp only [ha, ↓reduceIte]; norm_num; ring
  · simp only [ha, ↓reduceIte]; norm_num

lemma policyOf_singleton_g {θ : PolicyParam} {b₀ : Action .g} (hM : θ.Mg.1 = {b₀}) (b : Action .g) :
    policyOf θ .g b = if b = b₀ then 1 - d_g_of θ else d_g_of θ := by
  unfold policyOf paramGreedy d_g_of
  simp only [hM, Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one, Fintype.card_fin]
  by_cases hb : b = b₀
  · simp only [hb, ↓reduceIte]; norm_num; ring
  · simp only [hb, ↓reduceIte]; norm_num

lemma policyPsg_singleton_s0 {θ : PolicyParam} (hMs : θ.Ms.1 = {0}) :
    policyPsg (policyOf θ) = 1 - 20 * (1 - qProb) * d_s_of θ := by
  unfold policyPsg policySubMass
  have hsub : (∑ a : Action .s, if a = 0 then 0 else policyOf θ .s a) = 20 * d_s_of θ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Action .s))]
    simp only [↓reduceIte, zero_add]
    have heq : (∑ a ∈ Finset.univ.erase (0 : Action .s), if a = 0 then 0 else policyOf θ .s a) =
        ∑ _a ∈ Finset.univ.erase (0 : Action .s), d_s_of θ := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hne : a ≠ 0 := (Finset.mem_erase.mp ha).1
      rw [if_neg hne, policyOf_singleton_s hMs a, if_neg hne]
    rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    norm_num
  rw [hsub, policyOf_singleton_s hMs 0, if_pos rfl]
  ring

lemma policyPsg_singleton_sub {θ : PolicyParam} {j₀ : Action .s} (hj₀ : j₀ ≠ 0) (hMs : θ.Ms.1 = {j₀}) :
    policyPsg (policyOf θ) = qProb + (1 - qProb) * d_s_of θ := by
  unfold policyPsg
  have h0 : policyOf θ .s 0 = d_s_of θ := by
    rw [policyOf_singleton_s hMs 0, if_neg hj₀.symm]
  have hsub : policySubMass (policyOf θ) = 1 - d_s_of θ := by
    linarith [policySubMass_add_zero (isStochasticPolicy_policyOf θ), h0]
  rw [h0, hsub]; ring

-- Lemma 5(1): Exact hitting probabilities in Regime 1 (wait: Ms = {0}, Mg = {1})
lemma lemma5_wait {θ : PolicyParam} (hMs : θ.Ms.1 = {0}) (hMg : θ.Mg.1 = {1}) :
    (mu_s * (1 - 20 * d_s_of θ) ≤ pHit θ ⟨.s, 0⟩ ∧ pHit θ ⟨.s, 0⟩ ≤ mu_s + mu_g * d_g_of θ) ∧
    (h_sg * (1 - 20 * (1 - qProb) * d_s_of θ) * (1 - d_g_of θ) ≤ pHit θ ⟨.g, 1⟩ ∧ pHit θ ⟨.g, 1⟩ ≤ h_sg) ∧
    (pHit θ ⟨.g, 0⟩ = (h_sg - mu_s * 20 * (1 - qProb) * d_s_of θ) * d_g_of θ ∧
      pHit θ ⟨.g, 0⟩ ≤ h_sg * d_g_of θ) ∧
    (∀ j : Action .s, j ≠ 0 →
      mu_s * d_s_of θ ≤ pHit θ ⟨.s, j⟩ ∧
      pHit θ ⟨.s, j⟩ ≤ (mu_s + mu_g * d_g_of θ) * d_s_of θ / (1 - d_g_of θ)) := by
  have hPsg := policyPsg_singleton_s0 hMs
  have hPgs : policyPgs (policyOf θ) = d_g_of θ := by
    unfold policyPgs; rw [policyOf_singleton_g hMg 0]; simp
  have hpg1 : policyOf θ .g 1 = 1 - d_g_of θ := by
    rw [policyOf_singleton_g hMg 1]; simp
  have hpg0 : policyOf θ .g 0 = d_g_of θ := by
    rw [policyOf_singleton_g hMg 0]; simp
  have hds0 : 0 < d_s_of θ := d_s_of_pos θ
  have hds1 : d_s_of θ ≤ 1 / 21 := d_s_of_le θ
  have hdg0 : 0 < d_g_of θ := d_g_of_pos θ
  have hdg1 : d_g_of θ ≤ 1 / 2 := d_g_of_le θ
  have hms_pos : 0 < mu_s := by norm_num [mu_s]
  have hmg_pos : 0 < mu_g := by norm_num [mu_g]
  have hq_lt : 0 < 1 - qProb := by norm_num [qProb]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (s, 0)
    have ⟨hg, hs⟩ := uHit_s_equations θ 0
    have hp0 := uHit_perp_eq_zero θ (p := ⟨.s, 0⟩) (by decide)
    have hp := pHit_eq_sum_uHit θ ⟨.s, 0⟩
    rw [hp0, mul_zero, add_zero, hg, hPgs] at hp
    have hu_nn : 0 ≤ uHit θ ⟨.s, 0⟩ .s := ENNReal.toReal_nonneg
    have hu_le1 : uHit θ ⟨.s, 0⟩ .s ≤ 1 := by
      unfold uHit
      have hle : μEp {e : EpSpace | visitedFrom θ .s e ⟨.s, 0⟩} ≤ 1 := by
        calc μEp {e : EpSpace | visitedFrom θ .s e ⟨.s, 0⟩} ≤ μEp Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle) ENNReal.one_ne_top).mpr hle
    have hu_ge : 1 - 20 * d_s_of θ ≤ uHit θ ⟨.s, 0⟩ .s := by
      rw [hs, hg, hPgs, hPsg, policyOf_singleton_s hMs 0, if_pos rfl]
      have ht : transProb .s 0 .g = 1 := by simp [transProb]
      rw [ht, mul_one]
      have hcoeff : 0 ≤ (1 - 20 * (1 - qProb) * d_s_of θ - (1 - 20 * d_s_of θ)) * (d_g_of θ * uHit θ ⟨.s, 0⟩ .s) := by
        have hqnn : 0 ≤ qProb := by norm_num [qProb]
        have h1 : 0 ≤ 20 * qProb * d_s_of θ := by nlinarith
        have h2 : 1 - 20 * (1 - qProb) * d_s_of θ - (1 - 20 * d_s_of θ) = 20 * qProb * d_s_of θ := by ring
        rw [h2]
        exact mul_nonneg h1 (mul_nonneg (le_of_lt hdg0) hu_nn)
      linarith
    constructor
    · rw [hp]
      have h1 : mu_s * (1 - 20 * d_s_of θ) ≤ mu_s * uHit θ ⟨.s, 0⟩ .s :=
        mul_le_mul_of_nonneg_left hu_ge (le_of_lt hms_pos)
      have h2 : 0 ≤ mu_g * (d_g_of θ * uHit θ ⟨.s, 0⟩ .s) :=
        mul_nonneg (le_of_lt hmg_pos) (mul_nonneg (le_of_lt hdg0) hu_nn)
      linarith
    · rw [hp]
      have h1 : mu_s * uHit θ ⟨.s, 0⟩ .s ≤ mu_s := by nlinarith
      have h2 : mu_g * (d_g_of θ * uHit θ ⟨.s, 0⟩ .s) ≤ mu_g * d_g_of θ := by
        have : d_g_of θ * uHit θ ⟨.s, 0⟩ .s ≤ d_g_of θ := by nlinarith
        exact mul_le_mul_of_nonneg_left this (le_of_lt hmg_pos)
      linarith
  · -- (g, 1)
    have ⟨hs, _, hg_bounds⟩ := uHit_g_equations θ 1
    have ⟨hg_lo, hg_hi⟩ := hg_bounds rfl
    have hp0 := uHit_perp_eq_zero θ (p := ⟨.g, 1⟩) (by decide)
    have hp := pHit_eq_sum_uHit θ ⟨.g, 1⟩
    rw [hp0, mul_zero, add_zero, hs, hPsg] at hp
    have hlo : 1 - d_g_of θ ≤ uHit θ ⟨.g, 1⟩ .g := by rw [← hpg1]; exact hg_lo
    have hhi : uHit θ ⟨.g, 1⟩ .g ≤ 1 := hg_hi
    have hcoef_lo : h_sg * (1 - 20 * (1 - qProb) * d_s_of θ) ≤
        mu_s * (1 - 20 * (1 - qProb) * d_s_of θ) + mu_g := by
      unfold h_sg
      have : 0 ≤ mu_g * (20 * (1 - qProb) * d_s_of θ) := by positivity
      linarith
    have hcoef_hi : mu_s * (1 - 20 * (1 - qProb) * d_s_of θ) + mu_g ≤ h_sg := by
      unfold h_sg
      have : 0 ≤ mu_s * (20 * (1 - qProb) * d_s_of θ) := by positivity
      linarith
    have hp' : pHit θ ⟨.g, 1⟩ = (mu_s * (1 - 20 * (1 - qProb) * d_s_of θ) + mu_g) * uHit θ ⟨.g, 1⟩ .g := by
      rw [hp]; ring
    rw [hp']
    constructor
    · have hnn : 0 ≤ 1 - d_g_of θ := by linarith
      have hnn1 : 0 ≤ h_sg * (1 - 20 * (1 - qProb) * d_s_of θ) := by
        unfold h_sg mu_s mu_g qProb at *; nlinarith
      have hnn2 : 0 ≤ mu_s * (1 - 20 * (1 - qProb) * d_s_of θ) + mu_g := by linarith
      calc
        h_sg * (1 - 20 * (1 - qProb) * d_s_of θ) * (1 - d_g_of θ)
          ≤ (mu_s * (1 - 20 * (1 - qProb) * d_s_of θ) + mu_g) * (1 - d_g_of θ) :=
            mul_le_mul_of_nonneg_right hcoef_lo hnn
        _ ≤ (mu_s * (1 - 20 * (1 - qProb) * d_s_of θ) + mu_g) * uHit θ ⟨.g, 1⟩ .g :=
            mul_le_mul_of_nonneg_left hlo hnn2
    · have hu_nn : 0 ≤ uHit θ ⟨.g, 1⟩ .g := ENNReal.toReal_nonneg
      have hh_nn : 0 ≤ h_sg := by unfold h_sg mu_s mu_g; norm_num
      calc
        (mu_s * (1 - 20 * (1 - qProb) * d_s_of θ) + mu_g) * uHit θ ⟨.g, 1⟩ .g
          ≤ h_sg * uHit θ ⟨.g, 1⟩ .g := mul_le_mul_of_nonneg_right hcoef_hi hu_nn
        _ ≤ h_sg * 1 := mul_le_mul_of_nonneg_left hhi hh_nn
        _ = h_sg := mul_one _
  · -- (g, 0)
    have ⟨hs, hg0, _⟩ := uHit_g_equations θ 0
    have hp0 := uHit_perp_eq_zero θ (p := ⟨.g, 0⟩) (by decide)
    have hp := pHit_eq_sum_uHit θ ⟨.g, 0⟩
    rw [hp0, mul_zero, add_zero, hs, hg0 rfl, hPsg, hpg0] at hp
    have heq : pHit θ ⟨.g, 0⟩ = (h_sg - mu_s * 20 * (1 - qProb) * d_s_of θ) * d_g_of θ := by
      rw [hp]; unfold h_sg; ring
    refine ⟨heq, ?_⟩
    rw [heq]
    have h1 : 0 ≤ mu_s * 20 * (1 - qProb) * d_s_of θ := by positivity
    nlinarith
  · -- (s, j) for j ≠ 0
    intro j hj
    have ⟨hg, hs⟩ := uHit_s_equations θ j
    have hp0 := uHit_perp_eq_zero θ (p := ⟨.s, j⟩) (by intro h; cases h)
    have hp := pHit_eq_sum_uHit θ ⟨.s, j⟩
    rw [hp0, mul_zero, add_zero, hg, hPgs] at hp
    have hpsj : policyOf θ .s j = d_s_of θ := by rw [policyOf_singleton_s hMs j, if_neg hj]
    have htsj : transProb .s j .g = qProb := by simp [transProb, hj]
    rw [hg, hPgs, hPsg, hpsj, htsj] at hs
    have hrem : 1 - 20 * (1 - qProb) * d_s_of θ - d_s_of θ * qProb = 1 - lam_hit * d_s_of θ := by
      unfold lam_hit; ring
    rw [hrem] at hs
    have hu_nn : 0 ≤ uHit θ ⟨.s, j⟩ .s := ENNReal.toReal_nonneg
    have hlam_pos : 0 < lam_hit := by unfold lam_hit qProb; norm_num
    have hlam_ds : lam_hit * d_s_of θ < 1 := by unfold lam_hit qProb at *; nlinarith
    have hcoef_nn : 0 ≤ 1 - lam_hit * d_s_of θ := by linarith
    have hu_lo : d_s_of θ ≤ uHit θ ⟨.s, j⟩ .s := by
      have hterm_nn : 0 ≤ (1 - lam_hit * d_s_of θ) * (d_g_of θ * uHit θ ⟨.s, j⟩ .s) :=
        mul_nonneg hcoef_nn (mul_nonneg (le_of_lt hdg0) hu_nn)
      linarith
    have hu_hi : uHit θ ⟨.s, j⟩ .s ≤ d_s_of θ / (1 - d_g_of θ) := by
      have h1dg : 0 < 1 - d_g_of θ := by linarith
      rw [le_div_iff₀ h1dg]
      have hle1 : 1 - lam_hit * d_s_of θ ≤ 1 := by nlinarith
      have hterm_le : (1 - lam_hit * d_s_of θ) * (d_g_of θ * uHit θ ⟨.s, j⟩ .s) ≤
          d_g_of θ * uHit θ ⟨.s, j⟩ .s := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hle1 (mul_nonneg (le_of_lt hdg0) hu_nn)
      linarith
    have hp' : pHit θ ⟨.s, j⟩ = (mu_s + mu_g * d_g_of θ) * uHit θ ⟨.s, j⟩ .s := by rw [hp]; ring
    rw [hp']
    constructor
    · have h1 : mu_s * d_s_of θ ≤ mu_s * uHit θ ⟨.s, j⟩ .s :=
        mul_le_mul_of_nonneg_left hu_lo (le_of_lt hms_pos)
      have h2 : 0 ≤ mu_g * d_g_of θ * uHit θ ⟨.s, j⟩ .s :=
        mul_nonneg (mul_nonneg (le_of_lt hmg_pos) (le_of_lt hdg0)) hu_nn
      linarith
    · rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hu_hi (by nlinarith)

-- Lemma 5(2): Exact hitting probabilities in Regime 2 (opt: Ms = {0}, Mg = {0})
lemma lemma5_opt {θ : PolicyParam} (hMs : θ.Ms.1 = {0}) (hMg : θ.Mg.1 = {0}) :
    (h_sg * (1 - 20 * d_s_of θ) * (1 - d_g_of θ) ≤ pHit θ ⟨.g, 0⟩ ∧ pHit θ ⟨.g, 0⟩ ≤ h_sg) ∧
    (∀ j : Action .s, j ≠ 0 →
      (h_sg - mu_g * d_g_of θ) / (lam_hit + d_g_of θ / d_s_of θ) ≤ pHit θ ⟨.s, j⟩ ∧
      pHit θ ⟨.s, j⟩ ≤ h_sg) := by
  have hPsg := policyPsg_singleton_s0 hMs
  have hPgs : policyPgs (policyOf θ) = 1 - d_g_of θ := by
    unfold policyPgs; rw [policyOf_singleton_g hMg 0]; simp
  have hpg0 : policyOf θ .g 0 = 1 - d_g_of θ := by
    rw [policyOf_singleton_g hMg 0]; simp
  have hds0 : 0 < d_s_of θ := d_s_of_pos θ
  have hds1 : d_s_of θ ≤ 1 / 21 := d_s_of_le θ
  have hdg0 : 0 < d_g_of θ := d_g_of_pos θ
  have hdg1 : d_g_of θ ≤ 1 / 2 := d_g_of_le θ
  have hms_pos : 0 < mu_s := by norm_num [mu_s]
  have hmg_pos : 0 < mu_g := by norm_num [mu_g]
  have hq0 : 0 < qProb := by norm_num [qProb]
  have hq1 : 0 < 1 - qProb := by norm_num [qProb]
  constructor
  · -- (g, 0)
    have ⟨hs, hg0, _⟩ := uHit_g_equations θ 0
    have hp0 := uHit_perp_eq_zero θ (p := ⟨.g, 0⟩) (by decide)
    have hp := pHit_eq_sum_uHit θ ⟨.g, 0⟩
    rw [hp0, mul_zero, add_zero, hs, hg0 rfl, hPsg, hpg0] at hp
    have hp' : pHit θ ⟨.g, 0⟩ = (mu_s * (1 - 20 * (1 - qProb) * d_s_of θ) + mu_g) * (1 - d_g_of θ) := by
      rw [hp]; ring
    rw [hp']
    constructor
    · have h1 : h_sg * (1 - 20 * d_s_of θ) ≤ mu_s * (1 - 20 * (1 - qProb) * d_s_of θ) + mu_g := by
        unfold h_sg
        have hq_nn : 0 ≤ 20 * mu_s * qProb * d_s_of θ := by positivity
        have hmg_nn : 0 ≤ 20 * mu_g * d_s_of θ := by positivity
        linarith
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    · have h1 : mu_s * (1 - 20 * (1 - qProb) * d_s_of θ) + mu_g ≤ h_sg := by
        unfold h_sg
        have : 0 ≤ mu_s * (20 * (1 - qProb) * d_s_of θ) := by positivity
        linarith
      have hh_nn : 0 ≤ h_sg := by unfold h_sg mu_s mu_g; norm_num
      calc
        (mu_s * (1 - 20 * (1 - qProb) * d_s_of θ) + mu_g) * (1 - d_g_of θ)
          ≤ h_sg * (1 - d_g_of θ) := mul_le_mul_of_nonneg_right h1 (by linarith)
        _ ≤ h_sg * 1 := mul_le_mul_of_nonneg_left (by linarith) hh_nn
        _ = h_sg := mul_one _
  · -- (s, j) for j ≠ 0
    intro j hj
    have ⟨hg, hs⟩ := uHit_s_equations θ j
    have hp0 := uHit_perp_eq_zero θ (p := ⟨.s, j⟩) (by intro h; cases h)
    have hp := pHit_eq_sum_uHit θ ⟨.s, j⟩
    rw [hp0, mul_zero, add_zero, hg, hPgs] at hp
    have hpsj : policyOf θ .s j = d_s_of θ := by rw [policyOf_singleton_s hMs j, if_neg hj]
    have htsj : transProb .s j .g = qProb := by simp [transProb, hj]
    rw [hg, hPgs, hPsg, hpsj, htsj] at hs
    have hrem : 1 - 20 * (1 - qProb) * d_s_of θ - d_s_of θ * qProb = 1 - lam_hit * d_s_of θ := by
      unfold lam_hit; ring
    rw [hrem] at hs
    have hsolve : (lam_hit * d_s_of θ + d_g_of θ - lam_hit * d_s_of θ * d_g_of θ) * uHit θ ⟨.s, j⟩ .s =
        d_s_of θ := by linarith
    have hu_nn : 0 ≤ uHit θ ⟨.s, j⟩ .s := ENNReal.toReal_nonneg
    have hlam_pos : 0 < lam_hit := by unfold lam_hit qProb; norm_num
    have hden_pos : 0 < lam_hit * d_s_of θ + d_g_of θ := by nlinarith
    have hu_lo : d_s_of θ / (lam_hit * d_s_of θ + d_g_of θ) ≤ uHit θ ⟨.s, j⟩ .s := by
      rw [div_le_iff₀ hden_pos]
      have hprod : 0 ≤ lam_hit * d_s_of θ * d_g_of θ * uHit θ ⟨.s, j⟩ .s := by
        exact mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hlam_pos) (le_of_lt hds0)) (le_of_lt hdg0)) hu_nn
      linarith
    have hfrac_eq : d_s_of θ / (lam_hit * d_s_of θ + d_g_of θ) = 1 / (lam_hit + d_g_of θ / d_s_of θ) := by
      have hds_ne : d_s_of θ ≠ 0 := ne_of_gt hds0
      have hden_ne : lam_hit * d_s_of θ + d_g_of θ ≠ 0 := ne_of_gt hden_pos
      have hden2_ne : lam_hit + d_g_of θ / d_s_of θ ≠ 0 := by
        have : 0 < lam_hit + d_g_of θ / d_s_of θ := by
          exact add_pos hlam_pos (div_pos hdg0 hds0)
        exact ne_of_gt this
      field_simp [hds_ne, hden_ne, hden2_ne]
    rw [hfrac_eq] at hu_lo
    have hp' : pHit θ ⟨.s, j⟩ = (h_sg - mu_g * d_g_of θ) * uHit θ ⟨.s, j⟩ .s := by
      rw [hp]; unfold h_sg; ring
    have hcoef_nn : 0 ≤ h_sg - mu_g * d_g_of θ := by unfold h_sg mu_s mu_g at *; nlinarith
    have hu_le1 : uHit θ ⟨.s, j⟩ .s ≤ 1 := by
      unfold uHit
      have hle : μEp {e : EpSpace | visitedFrom θ .s e ⟨.s, j⟩} ≤ 1 := by
        calc μEp {e : EpSpace | visitedFrom θ .s e ⟨.s, j⟩} ≤ μEp Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle) ENNReal.one_ne_top).mpr hle
    rw [hp']
    constructor
    · calc
        (h_sg - mu_g * d_g_of θ) / (lam_hit + d_g_of θ / d_s_of θ)
          = (h_sg - mu_g * d_g_of θ) * (1 / (lam_hit + d_g_of θ / d_s_of θ)) := by ring
        _ ≤ (h_sg - mu_g * d_g_of θ) * uHit θ ⟨.s, j⟩ .s :=
            mul_le_mul_of_nonneg_left hu_lo hcoef_nn
    · nlinarith

-- Lemma 5(3): Exact hitting probabilities in Regime 3 (crash: Ms = {j0}, Mg = {0}, j0 ≠ 0)
lemma lemma5_crash {θ : PolicyParam} {j₀ : Action .s} (hj₀ : j₀ ≠ 0)
    (hMs : θ.Ms.1 = {j₀}) (hMg : θ.Mg.1 = {0}) :
    (h_g_cr * (1 - d_g_of θ) ≤ pHit θ ⟨.g, 0⟩ ∧ pHit θ ⟨.g, 0⟩ ≤ h_sg) ∧
    (pHit θ ⟨.s, j₀⟩ ≤ h_sg) ∧
    (∀ j : Action .s, j ≠ 0 → j ≠ j₀ → pHit θ ⟨.s, j⟩ ≤ h_sg * d_s_of θ / (1 - qProb)) := by
  have hPsg := policyPsg_singleton_sub hj₀ hMs
  have hPgs : policyPgs (policyOf θ) = 1 - d_g_of θ := by
    unfold policyPgs; rw [policyOf_singleton_g hMg 0]; simp
  have hpg0 : policyOf θ .g 0 = 1 - d_g_of θ := by
    rw [policyOf_singleton_g hMg 0]; simp
  have hds0 : 0 < d_s_of θ := d_s_of_pos θ
  have hdg0 : 0 < d_g_of θ := d_g_of_pos θ
  have hdg1 : d_g_of θ ≤ 1 / 2 := d_g_of_le θ
  have hms_pos : 0 < mu_s := by norm_num [mu_s]
  have hmg_pos : 0 < mu_g := by norm_num [mu_g]
  have hq1 : 0 < 1 - qProb := by norm_num [qProb]
  refine ⟨?_, ?_, ?_⟩
  · -- (g, 0)
    have ⟨hs, hg0, _⟩ := uHit_g_equations θ 0
    have hp0 := uHit_perp_eq_zero θ (p := ⟨.g, 0⟩) (by decide)
    have hp := pHit_eq_sum_uHit θ ⟨.g, 0⟩
    rw [hp0, mul_zero, add_zero, hs, hg0 rfl, hPsg, hpg0] at hp
    have hp' : pHit θ ⟨.g, 0⟩ = (h_g_cr + mu_s * (1 - qProb) * d_s_of θ) * (1 - d_g_of θ) := by
      rw [hp]; unfold h_g_cr; ring
    rw [hp']
    constructor
    · have h1 : 0 ≤ mu_s * (1 - qProb) * d_s_of θ := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · have hds1 : d_s_of θ ≤ 1 / 21 := d_s_of_le θ
      have hle : h_g_cr + mu_s * (1 - qProb) * d_s_of θ ≤ h_sg := by
        unfold h_g_cr h_sg
        have h1 : mu_s * (1 - qProb) * d_s_of θ ≤ mu_s * (1 - qProb) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have hh : 0 ≤ h_sg := by unfold h_sg mu_s mu_g; norm_num
      calc
        (h_g_cr + mu_s * (1 - qProb) * d_s_of θ) * (1 - d_g_of θ)
          ≤ h_sg * (1 - d_g_of θ) := mul_le_mul_of_nonneg_right hle (by linarith)
        _ ≤ h_sg * 1 := mul_le_mul_of_nonneg_left (by linarith) hh
        _ = h_sg := mul_one _
  · -- (s, j0) <= h_sg
    have hp0 := uHit_perp_eq_zero θ (p := ⟨.s, j₀⟩) (by intro h; cases h)
    have hp := pHit_eq_sum_uHit θ ⟨.s, j₀⟩
    rw [hp0, mul_zero, add_zero] at hp
    have hu_le : ∀ x, uHit θ ⟨.s, j₀⟩ x ≤ 1 := fun x => by
      unfold uHit
      have hle : μEp {e : EpSpace | visitedFrom θ x e ⟨.s, j₀⟩} ≤ 1 := by
        calc μEp _ ≤ μEp Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle) ENNReal.one_ne_top).mpr hle
    rw [hp]; unfold h_sg; nlinarith [hu_le .s, hu_le .g]
  · -- (s, j) for j ≠ 0, j ≠ j0
    intro j hj hjj0
    have ⟨hg, hs⟩ := uHit_s_equations θ j
    have hp0 := uHit_perp_eq_zero θ (p := ⟨.s, j⟩) (by intro h; cases h)
    have hp := pHit_eq_sum_uHit θ ⟨.s, j⟩
    rw [hp0, mul_zero, add_zero, hg, hPgs] at hp
    have hpsj : policyOf θ .s j = d_s_of θ := by rw [policyOf_singleton_s hMs j, if_neg hjj0]
    have htsj : transProb .s j .g = qProb := by simp [transProb, hj]
    rw [hg, hPgs, hPsg, hpsj, htsj] at hs
    have hu_nn : 0 ≤ uHit θ ⟨.s, j⟩ .s := ENNReal.toReal_nonneg
    have hq_gt_half : (1 : ℝ) - 2 * qProb < 0 := by norm_num [qProb]
    have hrem_le : qProb + (1 - qProb) * d_s_of θ - d_s_of θ * qProb ≤ qProb := by
      have : (1 - qProb) * d_s_of θ - d_s_of θ * qProb = (1 - 2 * qProb) * d_s_of θ := by ring
      nlinarith
    have hrem_nn : 0 ≤ qProb + (1 - qProb) * d_s_of θ - d_s_of θ * qProb := by
      have hds1 := d_s_of_le θ
      unfold qProb at *; nlinarith
    have hstep_le : uHit θ ⟨.s, j⟩ .s ≤ d_s_of θ + qProb * uHit θ ⟨.s, j⟩ .s := by
      have h1 : (1 - d_g_of θ) * uHit θ ⟨.s, j⟩ .s ≤ uHit θ ⟨.s, j⟩ .s := by nlinarith
      have h2 : (qProb + (1 - qProb) * d_s_of θ - d_s_of θ * qProb) *
          ((1 - d_g_of θ) * uHit θ ⟨.s, j⟩ .s) ≤ qProb * uHit θ ⟨.s, j⟩ .s := by
        calc
          (qProb + (1 - qProb) * d_s_of θ - d_s_of θ * qProb) * ((1 - d_g_of θ) * uHit θ ⟨.s, j⟩ .s)
            ≤ (qProb + (1 - qProb) * d_s_of θ - d_s_of θ * qProb) * uHit θ ⟨.s, j⟩ .s :=
              mul_le_mul_of_nonneg_left h1 hrem_nn
          _ ≤ qProb * uHit θ ⟨.s, j⟩ .s := mul_le_mul_of_nonneg_right hrem_le hu_nn
      linarith
    have hu_hi : uHit θ ⟨.s, j⟩ .s ≤ d_s_of θ / (1 - qProb) := by
      rw [le_div_iff₀ hq1]; linarith
    have hp_le : pHit θ ⟨.s, j⟩ ≤ h_sg * uHit θ ⟨.s, j⟩ .s := by
      rw [hp]; unfold h_sg
      have h1 : mu_g * ((1 - d_g_of θ) * uHit θ ⟨.s, j⟩ .s) ≤ mu_g * uHit θ ⟨.s, j⟩ .s := by
        have : (1 - d_g_of θ) * uHit θ ⟨.s, j⟩ .s ≤ uHit θ ⟨.s, j⟩ .s := by nlinarith
        exact mul_le_mul_of_nonneg_left this (le_of_lt hmg_pos)
      linarith
    have hh_nn : 0 ≤ h_sg := by unfold h_sg mu_s mu_g; norm_num
    calc
      pHit θ ⟨.s, j⟩ ≤ h_sg * uHit θ ⟨.s, j⟩ .s := hp_le
      _ ≤ h_sg * (d_s_of θ / (1 - qProb)) := mul_le_mul_of_nonneg_left hu_hi hh_nn
      _ = h_sg * d_s_of θ / (1 - qProb) := by ring

-- Section 3.5: Almost-sure absorption at .perp under every PolicyParam θ

lemma measure_not_absorbed_le (θ : PolicyParam) (m : ℕ) :
    let rho : ℝ := min ((1 - qProb) * (paramEps θ .s / 21)) (paramEps θ .g / 2)
    (μEp {e : EpSpace | rolloutState θ e m ≠ .perp}).toReal ≤ (1 - rho) ^ m := by
  intro rho
  have hrho_pos : 0 < rho := by
    refine lt_min ?_ ?_
    · have h1 : 0 < 1 - qProb := by norm_num [qProb]
      have h2 : 0 < paramEps θ .s := paramEps_pos θ .s
      positivity
    · linarith [paramEps_pos θ .g]
  have hrho_le1 : rho ≤ 1 := by
    calc rho ≤ paramEps θ .g / 2 := min_le_right _ _
      _ ≤ 1 / 2 := by linarith [paramEps_le_one θ .g]
      _ ≤ 1 := by norm_num
  have h1rho_nn : 0 ≤ 1 - rho := by linarith
  -- Prove uniform 1-step survival probability <= 1 - rho from every state
  have hstep : ∀ n : ℕ,
      (μEp {e : EpSpace | rolloutState θ e (n + 1) ≠ .perp}).toReal ≤
      (1 - rho) * (μEp {e : EpSpace | rolloutState θ e n ≠ .perp}).toReal := by
    intro n
    let S_n : Set EpSpace := {e | rolloutState θ e n ≠ .perp}
    let S_s : Set EpSpace := {e | rolloutState θ e n = .s}
    let S_g : Set EpSpace := {e | rolloutState θ e n = .g}
    have hm_s : MeasurableSet S_s := by exact measurable_rolloutState θ n (MeasurableSet.singleton .s)
    have hm_g : MeasurableSet S_g := by exact measurable_rolloutState θ n (MeasurableSet.singleton .g)
    -- If state is perp at n, it stays perp at n+1
    have hsub : {e : EpSpace | rolloutState θ e (n + 1) ≠ .perp} ⊆
        (S_s ∩ {e | stepNext .s (stepAction θ .s (e (some (n, 0))) (e (some (n, 1)))) (e (some (n, 2))) ≠ .perp}) ∪
        (S_g ∩ {e | stepNext .g (stepAction θ .g (e (some (n, 0))) (e (some (n, 1)))) (e (some (n, 2))) ≠ .perp}) := by
      intro e he
      have hgen : ∀ (x₁ x₂ : State) (u0 u1 u2 : unitInterval), x₁ = x₂ →
          stepNext x₁ (stepAction θ x₁ u0 u1) u2 = stepNext x₂ (stepAction θ x₂ u0 u1) u2 := by
        rintro x₁ _ u0 u1 u2 rfl; rfl
      have hstep_eq : rolloutState θ e (n + 1) =
          stepNext (rolloutState θ e n) (stepAction θ (rolloutState θ e n) (e (some (n, 0))) (e (some (n, 1))))
            (e (some (n, 2))) := rfl
      have hcases : rolloutState θ e n = .s ∨ rolloutState θ e n = .g ∨ rolloutState θ e n = .perp := by
        cases rolloutState θ e n <;> simp
      rcases hcases with hs | hg | hp
      · left
        refine ⟨hs, ?_⟩
        dsimp only [Set.mem_setOf_eq] at he ⊢
        rw [hstep_eq, hgen _ _ _ _ _ hs] at he; exact he
      · right
        refine ⟨hg, ?_⟩
        dsimp only [Set.mem_setOf_eq] at he ⊢
        rw [hstep_eq, hgen _ _ _ _ _ hg] at he; exact he
      · exfalso
        dsimp only [Set.mem_setOf_eq] at he
        rw [hstep_eq, hgen _ _ _ _ _ hp] at he; exact he rfl
    -- Bound the 1-step survival set from s and g (independent of past slots < n)
    let T_s : Set EpSpace :=
      {e | stepNext .s (stepAction θ .s (e (some (n, 0))) (e (some (n, 1)))) (e (some (n, 2))) ≠ .perp}
    let T_g : Set EpSpace :=
      {e | stepNext .g (stepAction θ .g (e (some (n, 0))) (e (some (n, 1)))) (e (some (n, 2))) ≠ .perp}
    have hm_Ts : MeasurableSet T_s := by
      have hm_next : Measurable (fun e : EpSpace =>
          stepNext .s (stepAction θ .s (e (some (n, 0))) (e (some (n, 1)))) (e (some (n, 2)))) := by
        have hpair : Measurable (fun z : Action .s × unitInterval => stepNext .s z.1 z.2) :=
          measurable_prod_of_countable_left (fun a => measurable_stepNext .s a)
        have hm01 : Measurable (fun e : EpSpace => (e (some (n, 0)), e (some (n, 1)))) :=
          (measurable_pi_apply (some (n, 0) : Slot)).prodMk (measurable_pi_apply (some (n, 1) : Slot))
        exact hpair.comp (((measurable_stepAction_pair θ .s).comp hm01).prodMk
          (measurable_pi_apply (some (n, 2) : Slot)))
      exact (hm_next (MeasurableSet.singleton .perp)).compl
    have hm_Tg : MeasurableSet T_g := by
      have hm_next : Measurable (fun e : EpSpace =>
          stepNext .g (stepAction θ .g (e (some (n, 0))) (e (some (n, 1)))) (e (some (n, 2)))) := by
        have hpair : Measurable (fun z : Action .g × unitInterval => stepNext .g z.1 z.2) :=
          measurable_prod_of_countable_left (fun a => measurable_stepNext .g a)
        have hm01 : Measurable (fun e : EpSpace => (e (some (n, 0)), e (some (n, 1)))) :=
          (measurable_pi_apply (some (n, 0) : Slot)).prodMk (measurable_pi_apply (some (n, 1) : Slot))
        exact hpair.comp (((measurable_stepAction_pair θ .g).comp hm01).prodMk
          (measurable_pi_apply (some (n, 2) : Slot)))
      exact (hm_next (MeasurableSet.singleton .perp)).compl
    -- Complement of T_s contains {action = 1} ∩ {uTr >= qProb}, measure >= (1 - q) * eps_s / 21 >= rho
    have hTs_le : μEp T_s ≤ ENNReal.ofReal (1 - rho) := by
      let A1 : Set EpSpace := {e | stepAction θ .s (e (some (n, 0))) (e (some (n, 1))) = (1 : Action .s)}
      let B1 : Set EpSpace := {e | stepNext .s (1 : Action .s) (e (some (n, 2))) = .perp}
      have hmA1 : MeasurableSet A1 := by
        have hm01 : Measurable (fun e : EpSpace => (e (some (n, 0)), e (some (n, 1)))) :=
          (measurable_pi_apply (some (n, 0) : Slot)).prodMk (measurable_pi_apply (some (n, 1) : Slot))
        exact ((measurable_stepAction_pair θ .s).comp hm01) (MeasurableSet.singleton (1 : Action .s))
      have hmB1 : MeasurableSet B1 := by
        have hm2 : Measurable (fun e : EpSpace => e (some (n, 2))) := measurable_pi_apply (some (n, 2) : Slot)
        exact ((measurable_stepNext .s (1 : Action .s)).comp hm2) (MeasurableSet.singleton .perp)
      have hdisj : Disjoint T_s (A1 ∩ B1) := by
        rw [Set.disjoint_left]
        rintro e hT ⟨hA, hB⟩
        exact hT (by rw [hA]; exact hB)
      have hAB : μEp (A1 ∩ B1) = ENNReal.ofReal (policyOf θ .s 1 * (1 - qProb)) := by
        rw [μEp_inter_of_split
          (fun s => s = some (n, 0) ∨ s = some (n, 1)) hmA1 hmB1
          (fun f g h => by simp [A1, h _ (Or.inl rfl), h _ (Or.inr rfl)])
          (fun f g h => by
            have hne : ¬ ((some (n, (2 : Fin 4)) : Slot) = some (n, 0) ∨
              (some (n, (2 : Fin 4)) : Slot) = some (n, 1)) := by
              rintro (h0 | h1)
              · simp at h0
              · simp at h1
            simp [B1, h _ hne]),
          μEp_stepAction θ .s n 1, μEp_stepNext .s 1 n .perp]
        have htp : transProb .s (1 : Action .s) .perp = 1 - qProb := by
          simp [transProb]
        rw [htp, ← ENNReal.ofReal_mul ((isStochasticPolicy_policyOf θ).1 .s 1)]
      have hpi1 : paramEps θ .s / 21 ≤ policyOf θ .s 1 := by
        unfold policyOf; dsimp only
        have hnn : 0 ≤ (1 - paramEps θ .s) *
            (if (1 : Action .s) ∈ (paramGreedy θ .s).1 then 1 / ((paramGreedy θ .s).1.card : ℝ) else 0) := by
          refine mul_nonneg (by linarith [paramEps_le_one θ .s]) ?_
          split_ifs; positivity; exact le_rfl
        have hcard : (Fintype.card (Action .s) : ℝ) = 21 := by norm_num
        rw [hcard]; linarith
      have hrho_le : rho ≤ policyOf θ .s 1 * (1 - qProb) := by
        have h1 : rho ≤ (1 - qProb) * (paramEps θ .s / 21) := min_le_left _ _
        have hq : 0 ≤ 1 - qProb := by norm_num [qProb]
        nlinarith
      have hsum_le : μEp T_s + μEp (A1 ∩ B1) ≤ 1 := by
        rw [← measure_union hdisj (hmA1.inter hmB1)]
        calc μEp _ ≤ μEp Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      have hge : ENNReal.ofReal rho ≤ μEp (A1 ∩ B1) := by
        rw [hAB]; exact ENNReal.ofReal_le_ofReal hrho_le
      have hadd : ENNReal.ofReal (1 - rho) + ENNReal.ofReal rho = 1 := by
        rw [← ENNReal.ofReal_add h1rho_nn (le_of_lt hrho_pos)]; norm_num
      have hfin : ENNReal.ofReal rho ≠ ⊤ := ENNReal.ofReal_ne_top
      have hle2 : μEp T_s + ENNReal.ofReal rho ≤ ENNReal.ofReal (1 - rho) + ENNReal.ofReal rho := by
        rw [hadd]; exact le_trans (add_le_add_left hge _) hsum_le
      exact (ENNReal.add_le_add_iff_right hfin).mp hle2
    -- Complement of T_g contains {action = 1}, measure >= eps_g / 2 >= rho
    have hTg_le : μEp T_g ≤ ENNReal.ofReal (1 - rho) := by
      let A1 : Set EpSpace := {e | stepAction θ .g (e (some (n, 0))) (e (some (n, 1))) = (1 : Action .g)}
      have hmA1 : MeasurableSet A1 := by
        have hm01 : Measurable (fun e : EpSpace => (e (some (n, 0)), e (some (n, 1)))) :=
          (measurable_pi_apply (some (n, 0) : Slot)).prodMk (measurable_pi_apply (some (n, 1) : Slot))
        exact ((measurable_stepAction_pair θ .g).comp hm01) (MeasurableSet.singleton (1 : Action .g))
      have hdisj : Disjoint T_g A1 := by
        rw [Set.disjoint_left]
        intro e hT hA
        exact hT (by rw [hA]; rfl)
      have hpi1 : paramEps θ .g / 2 ≤ policyOf θ .g 1 := by
        unfold policyOf; dsimp only
        have hnn : 0 ≤ (1 - paramEps θ .g) *
            (if (1 : Action .g) ∈ (paramGreedy θ .g).1 then 1 / ((paramGreedy θ .g).1.card : ℝ) else 0) := by
          refine mul_nonneg (by linarith [paramEps_le_one θ .g]) ?_
          split_ifs; positivity; exact le_rfl
        have hcard : (Fintype.card (Action .g) : ℝ) = 2 := by norm_num
        rw [hcard]; linarith
      have hrho_le : rho ≤ policyOf θ .g 1 := le_trans (min_le_right _ _) hpi1
      have hsum_le : μEp T_g + μEp A1 ≤ 1 := by
        rw [← measure_union hdisj hmA1]
        calc μEp _ ≤ μEp Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      have hge : ENNReal.ofReal rho ≤ μEp A1 := by
        rw [μEp_stepAction θ .g n 1]; exact ENNReal.ofReal_le_ofReal hrho_le
      have hadd : ENNReal.ofReal (1 - rho) + ENNReal.ofReal rho = 1 := by
        rw [← ENNReal.ofReal_add h1rho_nn (le_of_lt hrho_pos)]; norm_num
      have hle2 : μEp T_g + ENNReal.ofReal rho ≤ ENNReal.ofReal (1 - rho) + ENNReal.ofReal rho := by
        rw [hadd]; exact le_trans (add_le_add_left hge _) hsum_le
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hle2
    -- Split past (< n) vs step n
    let p_lt : Slot → Prop := fun s => match s with | none => True | some (k, _) => k < n
    haveI : DecidablePred p_lt := fun s => by
      cases s with | none => exact isTrue trivial | some q => dsimp [p_lt]; infer_instance
    have hsplit_s : μEp (S_s ∩ T_s) = μEp S_s * μEp T_s :=
      μEp_inter_of_split p_lt hm_s hm_Ts
        (fun f g h => by
          have h0 : f none = g none := h none trivial
          have hs := rolloutStateFrom_dep θ (initState (g none)) n f g (fun k hk j _ => h (some (k, j)) hk)
          simp [S_s, rolloutState, h0, hs])
        (fun f g h => by
          have h0 : f (some (n, 0)) = g (some (n, 0)) := h (some (n, 0)) (by simp [p_lt])
          have h1 : f (some (n, 1)) = g (some (n, 1)) := h (some (n, 1)) (by simp [p_lt])
          have h2 : f (some (n, 2)) = g (some (n, 2)) := h (some (n, 2)) (by simp [p_lt])
          simp [T_s, h0, h1, h2])
    have hsplit_g : μEp (S_g ∩ T_g) = μEp S_g * μEp T_g :=
      μEp_inter_of_split p_lt hm_g hm_Tg
        (fun f g h => by
          have h0 : f none = g none := h none trivial
          have hs := rolloutStateFrom_dep θ (initState (g none)) n f g (fun k hk j _ => h (some (k, j)) hk)
          simp [S_g, rolloutState, h0, hs])
        (fun f g h => by
          have h0 : f (some (n, 0)) = g (some (n, 0)) := h (some (n, 0)) (by simp [p_lt])
          have h1 : f (some (n, 1)) = g (some (n, 1)) := h (some (n, 1)) (by simp [p_lt])
          have h2 : f (some (n, 2)) = g (some (n, 2)) := h (some (n, 2)) (by simp [p_lt])
          simp [T_g, h0, h1, h2])
    have hSn_eq : S_n = S_s ∪ S_g := by
      ext e; simp only [Set.mem_setOf_eq, Set.mem_union, S_n, S_s, S_g]
      cases rolloutState θ e n <;> simp
    have hdisj_sg : Disjoint S_s S_g := by
      rw [Set.disjoint_left]; intro e h1 h2
      dsimp only [S_s, S_g, Set.mem_setOf_eq] at h1 h2; rw [h1] at h2; cases h2
    have hm_le : μEp {e : EpSpace | rolloutState θ e (n + 1) ≠ .perp} ≤
        ENNReal.ofReal (1 - rho) * μEp S_n := by
      have hunion_m : μEp S_s + μEp S_g = μEp S_n := by
        rw [hSn_eq, measure_union hdisj_sg hm_g]
      calc
        μEp {e : EpSpace | rolloutState θ e (n + 1) ≠ .perp}
          ≤ μEp ((S_s ∩ T_s) ∪ (S_g ∩ T_g)) := measure_mono hsub
        _ ≤ μEp (S_s ∩ T_s) + μEp (S_g ∩ T_g) := measure_union_le _ _
        _ = μEp S_s * μEp T_s + μEp S_g * μEp T_g := by rw [hsplit_s, hsplit_g]
        _ ≤ μEp S_s * ENNReal.ofReal (1 - rho) + μEp S_g * ENNReal.ofReal (1 - rho) :=
            add_le_add (mul_le_mul_left' hTs_le _) (mul_le_mul_left' hTg_le _)
        _ = ENNReal.ofReal (1 - rho) * (μEp S_s + μEp S_g) := by ring
        _ = ENNReal.ofReal (1 - rho) * μEp S_n := by rw [hunion_m]
    have hto := (ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mpr hm_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1rho_nn] at hto
    exact hto
  induction m with
  | zero =>
    rw [pow_zero]
    have hle : μEp {e : EpSpace | rolloutState θ e 0 ≠ .perp} ≤ 1 := by
      calc μEp _ ≤ μEp Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle) ENNReal.one_ne_top).mpr hle
  | succ k ih =>
    calc
      (μEp {e : EpSpace | rolloutState θ e (k + 1) ≠ .perp}).toReal
        ≤ (1 - rho) * (μEp {e : EpSpace | rolloutState θ e k ≠ .perp}).toReal := hstep k
      _ ≤ (1 - rho) * (1 - rho) ^ k := mul_le_mul_of_nonneg_left ih h1rho_nn
      _ = (1 - rho) ^ (k + 1) := by rw [pow_succ']

lemma measure_never_hits_perp (θ : PolicyParam) :
    μEp {e : EpSpace | ∀ m : ℕ, rolloutState θ e m ≠ .perp} = 0 := by
  let rho : ℝ := min ((1 - qProb) * (paramEps θ .s / 21)) (paramEps θ .g / 2)
  have hrho_pos : 0 < rho := by
    refine lt_min ?_ ?_
    · have h1 : 0 < 1 - qProb := by norm_num [qProb]
      have h2 : 0 < paramEps θ .s := paramEps_pos θ .s
      positivity
    · linarith [paramEps_pos θ .g]
  have hrho_le1 : rho ≤ 1 := by
    calc rho ≤ paramEps θ .g / 2 := min_le_right _ _
      _ ≤ 1 / 2 := by linarith [paramEps_le_one θ .g]
      _ ≤ 1 := by norm_num
  have h1rho_nn : 0 ≤ 1 - rho := by linarith
  have h1rho_lt1 : 1 - rho < 1 := by linarith
  have hto0 : (μEp {e : EpSpace | ∀ m : ℕ, rolloutState θ e m ≠ .perp}).toReal = 0 := by
    apply le_antisymm _ ENNReal.toReal_nonneg
    refine ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one h1rho_nn h1rho_lt1) ?_
    filter_upwards with m
    have hmono : μEp {e : EpSpace | ∀ m : ℕ, rolloutState θ e m ≠ .perp} ≤
        μEp {e : EpSpace | rolloutState θ e m ≠ .perp} :=
      measure_mono (fun e he => he m)
    have hle := (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr hmono
    exact le_trans hle (measure_not_absorbed_le θ m)
  rw [ENNReal.toReal_eq_zero_iff] at hto0
  exact hto0.resolve_right (measure_ne_top _ _)

end Stage_S03a_Markov

-- ============================================================================
-- Stage S03b_Alg2_NoTie
-- ============================================================================
section Stage_S03b_Alg2_NoTie
open MeasureTheory Function
open scoped ENNReal

section Alg2Section
open Classical

local instance instMeasurableSpaceNonemptyFinset {n : ℕ} :
    MeasurableSpace {A : Finset (Fin n) // A.Nonempty} := ⊤

local instance instDiscreteMeasurableSpaceNonemptyFinset {n : ℕ} :
    DiscreteMeasurableSpace {A : Finset (Fin n) // A.Nonempty} := ⟨fun _ => trivial⟩

lemma measurable_ite_prop {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : α → Prop} [∀ a, Decidable (P a)] {f g : α → β}
    (hP : MeasurableSet {a | P a}) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => if P a then f a else g a) := by
  have heq : (fun a => if P a then f a else g a) = {a | P a}.piecewise f g := by
    funext a
    simp only [Set.piecewise, Set.mem_setOf_eq]
  rw [heq]
  exact hf.piecewise hP hg

-- Section 3.6: Exact literal First-Visit Monte Carlo Control (Algorithm 2)

def greedySet {n : ℕ} [NeZero n] (f : Fin n → ℝ) : {A : Finset (Fin n) // A.Nonempty} :=
  ⟨Finset.univ.filter (fun a : Fin n => ∀ b : Fin n, f b ≤ f a), by
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    exact ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, fun b => ha₀ b (Finset.mem_univ b)⟩⟩⟩

lemma mem_greedySet_iff {n : ℕ} [NeZero n] (f : Fin n → ℝ) (a : Fin n) :
    a ∈ (greedySet f).1 ↔ ∀ b : Fin n, f b ≤ f a := by
  simp [greedySet]

lemma greedySet_eq_singleton_of_strict {n : ℕ} [NeZero n] {f : Fin n → ℝ} {a₀ : Fin n}
    (h : ∀ b : Fin n, b ≠ a₀ → f b < f a₀) :
    (greedySet f).1 = {a₀} := by
  ext a
  rw [mem_greedySet_iff, Finset.mem_singleton]
  constructor
  · intro ha
    by_contra hne
    have hlt := h a hne
    have hle := ha a₀
    linarith
  · rintro rfl b
    by_cases hb : b = a
    · subst hb; exact le_rfl
    · exact le_of_lt (h b hb)

lemma measurable_greedySet {α : Type*} [MeasurableSpace α] {n : ℕ} [NeZero n]
    {f : α → Fin n → ℝ} (hf : ∀ a : Fin n, Measurable (fun x => f x a)) :
    Measurable (fun x => greedySet (f x)) := by
  refine measurable_to_discrete fun A => ?_
  have heq : (fun x => greedySet (f x)) ⁻¹' {A} =
      (⋂ a ∈ A.1, ⋂ b : Fin n, {x | f x b ≤ f x a}) ∩
      (⋂ a ∈ Finset.univ \ A.1, ⋃ b : Fin n, {x | f x a < f x b}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_sdiff, Finset.mem_univ, true_and]
    rw [Subtype.ext_iff, Finset.ext_iff]
    constructor
    · intro h
      refine ⟨fun a ha b => (mem_greedySet_iff (f x) a).mp ((h a).mpr ha) b, fun a hna => ?_⟩
      have hnot : ¬ ∀ b : Fin n, f x b ≤ f x a := by
        intro hall; exact hna ((h a).mp ((mem_greedySet_iff (f x) a).mpr hall))
      push_neg at hnot
      exact hnot
    · rintro ⟨h1, h2⟩ a
      rw [mem_greedySet_iff]
      constructor
      · intro hall
        by_contra hna
        obtain ⟨b, hb⟩ := h2 a hna
        linarith [hall b]
      · intro ha; exact h1 a ha
  rw [heq]
  refine (MeasurableSet.biInter (Finset.countable_toSet _) fun a _ =>
      MeasurableSet.iInter fun b => measurableSet_le (hf b) (hf a)).inter ?_
  exact MeasurableSet.biInter (Finset.countable_toSet _) fun a _ =>
    MeasurableSet.iUnion fun b => measurableSet_lt (hf a) (hf b)

def stateCount (N : SA → ℕ) (x : State) : ℕ :=
  ∑ a : Action x, N ⟨x, a⟩

def paramOfState (N : SA → ℕ) (Q : SA → ℝ) : PolicyParam where
  Ns := stateCount N .s
  Ng := stateCount N .g
  Ms := greedySet (fun a : Action .s => Q ⟨.s, a⟩)
  Mg := greedySet (fun a : Action .g => Q ⟨.g, a⟩)

def algStep (Nk : SA → ℕ) (Qk : SA → ℝ) (e : EpSpace) : (SA → ℕ) × (SA → ℝ) :=
  let θ := paramOfState Nk Qk
  (fun p => Nk p + if visited θ e p then 1 else 0,
   fun p =>
     if visited θ e p then
       ((Nk p : ℝ) * Qk p + firstVisitReturn θ e p) / ((Nk p : ℝ) + 1)
     else Qk p)

def algState : ℕ → Ω → (SA → ℕ) × (SA → ℝ)
  | 0, _ => (fun _ => 0, fun _ => 0)
  | k + 1, ω => algStep (algState k ω).1 (algState k ω).2 (ω k)

def N_alg (k : ℕ) (ω : Ω) (p : SA) : ℕ := (algState k ω).1 p
def Q_alg (k : ℕ) (ω : Ω) (p : SA) : ℝ := (algState k ω).2 p
def N_state (k : ℕ) (ω : Ω) (x : State) : ℕ := stateCount (N_alg k ω) x
def param_alg (k : ℕ) (ω : Ω) : PolicyParam := paramOfState (N_alg k ω) (Q_alg k ω)
def pi_alg (k : ℕ) (ω : Ω) : Policy := policyOf (param_alg k ω)

lemma N_alg_zero (ω : Ω) (p : SA) : N_alg 0 ω p = 0 := rfl
lemma Q_alg_zero (ω : Ω) (p : SA) : Q_alg 0 ω p = 0 := rfl

lemma N_alg_succ (k : ℕ) (ω : Ω) (p : SA) :
    N_alg (k + 1) ω p = N_alg k ω p + if visited (param_alg k ω) (ω k) p then 1 else 0 :=
  rfl

lemma Q_alg_succ (k : ℕ) (ω : Ω) (p : SA) :
    Q_alg (k + 1) ω p =
      if visited (param_alg k ω) (ω k) p then
        ((N_alg k ω p : ℝ) * Q_alg k ω p + firstVisitReturn (param_alg k ω) (ω k) p) /
          ((N_alg k ω p : ℝ) + 1)
      else Q_alg k ω p :=
  rfl

lemma N_alg_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (ω : Ω) (p : SA) :
    N_alg k₁ ω p ≤ N_alg k₂ ω p := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [N_alg_succ]
    omega

lemma N_alg_le_k (k : ℕ) (ω : Ω) (p : SA) : N_alg k ω p ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ n ih =>
    rw [N_alg_succ]
    classical
    split_ifs <;> omega

lemma abs_Q_alg_le_B_max (k : ℕ) (ω : Ω) (p : SA) : |Q_alg k ω p| ≤ B_max := by
  induction k with
  | zero =>
    rw [Q_alg_zero, abs_zero, B_max_val]; norm_num
  | succ n ih =>
    rw [Q_alg_succ]
    classical
    split_ifs with hv
    · have hden : (0 : ℝ) < (N_alg n ω p : ℝ) + 1 := by positivity
      rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
      have h1 : |(N_alg n ω p : ℝ) * Q_alg n ω p| ≤ (N_alg n ω p : ℝ) * B_max := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)
      have h2 := abs_firstVisitReturn_le (param_alg n ω) (ω n) p
      linarith [abs_add_le ((N_alg n ω p : ℝ) * Q_alg n ω p) (firstVisitReturn (param_alg n ω) (ω n) p)]
    · exact ih

-- Exact algebraic update identity for N_k(p) * (Q_k(p) - c)
lemma excess_update_eq (k : ℕ) (ω : Ω) (p : SA) (c : ℝ) :
    (N_alg (k + 1) ω p : ℝ) * (Q_alg (k + 1) ω p - c) -
      (N_alg k ω p : ℝ) * (Q_alg k ω p - c) =
    firstVisitInd (param_alg k ω) (ω k) p * (firstVisitReturn (param_alg k ω) (ω k) p - c) := by
  rw [N_alg_succ, Q_alg_succ]
  unfold firstVisitInd
  classical
  by_cases hv : visited (param_alg k ω) (ω k) p
  · simp only [hv, ↓reduceIte, Nat.cast_add, Nat.cast_one, one_mul]
    have hden : (N_alg k ω p : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden]
    ring
  · simp [hv]

-- Deterministic value of Q_k(g, 1) = r_e whenever N_k(g, 1) >= 1
lemma firstVisitReturn_g1 (θ : PolicyParam) (e : EpSpace) (hv : visited θ e ⟨.g, 1⟩) :
    firstVisitReturn θ e ⟨.g, 1⟩ = r_e := by
  unfold firstVisitReturn
  classical
  rw [dif_pos hv]
  have hSA : rolloutSA θ e (Nat.find hv) = ⟨.g, 1⟩ := Nat.find_spec hv
  rw [rolloutReturn_eq_returnFromSA θ ⟨.g, 1⟩ (Nat.find hv) e hSA]
  unfold returnFromSA
  have hr : realizedReward .g 1 (unitNoise (e (some (Nat.find hv, 3)))) = r_e := by
    simp [realizedReward]
  have hnext : stepNext .g 1 (e (some (Nat.find hv, 2))) = .perp := by
    simp [stepNext]
  rw [hr, hnext]
  have htail0 : rolloutReturnFrom θ .perp (epShift^[Nat.find hv + 1] e) 0 = 0 := by
    unfold rolloutReturnFrom
    have hz : ∀ r : ℕ, rolloutRewardFrom θ .perp (epShift^[Nat.find hv + 1] e) (0 + r) = 0 := by
      intro r
      unfold rolloutRewardFrom rolloutActionFrom
      have hp := rolloutStateFrom_perp θ (epShift^[Nat.find hv + 1] e) (0 + r)
      have hgen : ∀ (x : State) (u0 u1 u3 : unitInterval), x = .perp →
          realizedReward x (stepAction θ x u0 u1) (unitNoise u3) = 0 := by
        rintro _ u0 u1 u3 rfl; rfl
      exact hgen _ _ _ _ hp
    simp_rw [hz, mul_zero, tsum_zero]
  rw [htail0, mul_zero, add_zero]

lemma Q_alg_g1_eq_re (k : ℕ) (ω : Ω) (hN : 1 ≤ N_alg k ω ⟨.g, 1⟩) :
    Q_alg k ω ⟨.g, 1⟩ = r_e := by
  induction k with
  | zero => simp [N_alg_zero] at hN
  | succ n ih =>
    rw [Q_alg_succ]
    rw [N_alg_succ] at hN
    classical
    by_cases hv : visited (param_alg n ω) (ω n) ⟨.g, 1⟩
    · simp only [hv, ↓reduceIte]
      rw [firstVisitReturn_g1 (param_alg n ω) (ω n) hv]
      by_cases hn0 : N_alg n ω ⟨.g, 1⟩ = 0
      · simp [hn0]
      · have hge : 1 ≤ N_alg n ω ⟨.g, 1⟩ := by omega
        rw [ih hge]
        have hden : (N_alg n ω ⟨.g, 1⟩ : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hden]
    · simp only [hv, ↓reduceIte] at hN ⊢
      exact ih (by omega)

-- Prefix dependence and measurability of Algorithm 2 state (induction on k)
lemma algState_dependsOnPrefix_and_measurable (k : ℕ) :
    DependsOnPrefix k (algState k) ∧
    (∀ p : SA, Measurable (fun ω : Ω => N_alg k ω p)) ∧
    (∀ p : SA, Measurable (fun ω : Ω => Q_alg k ω p)) ∧
    Measurable (param_alg k) := by
  induction k with
  | zero =>
    refine ⟨fun _ _ _ => rfl, fun _ => measurable_const, fun _ => measurable_const, ?_⟩
    change Measurable (fun _ : Ω => paramOfState (fun _ => 0) (fun _ => 0))
    exact measurable_const
  | succ n ih =>
    rcases ih with ⟨hdep, hmN, hmQ, hmP⟩
    have hdep_succ : DependsOnPrefix (n + 1) (algState (n + 1)) := by
      intro ω₁ ω₂ heq
      have hprev : algState n ω₁ = algState n ω₂ :=
        hdep ω₁ ω₂ (fun t ht => heq t (Nat.lt_succ_of_lt ht))
      have hn : ω₁ n = ω₂ n := heq n (Nat.lt_succ_self n)
      simp only [algState, hprev, hn]
    have hm_vis : ∀ p : SA, MeasurableSet {ω : Ω | visited (param_alg n ω) (ω n) p} := by
      intro p
      have hfn : Measurable (fun z : PolicyParam × EpSpace => firstVisitInd z.1 z.2 p) :=
        measurable_prod_of_countable_left (fun θ => measurable_firstVisitInd θ p)
      have hcomp := hfn.comp (hmP.prodMk (measurable_pi_apply n))
      have heq : {ω : Ω | visited (param_alg n ω) (ω n) p} =
          (fun ω => firstVisitInd (param_alg n ω) (ω n) p) ⁻¹' {1} := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff, firstVisitInd]
        classical
        by_cases hv : visited (param_alg n ω) (ω n) p <;> simp [hv]
      rw [heq]
      exact hcomp (MeasurableSet.singleton (1 : ℝ))
    have hm_ret : ∀ p : SA, Measurable (fun ω : Ω => firstVisitReturn (param_alg n ω) (ω n) p) := by
      intro p
      have hfn : Measurable (fun z : PolicyParam × EpSpace => firstVisitReturn z.1 z.2 p) :=
        measurable_prod_of_countable_left (fun θ => measurable_firstVisitReturn θ p)
      have hcomp := hfn.comp (hmP.prodMk (measurable_pi_apply n))
      exact hcomp
    have hmN_succ : ∀ p : SA, Measurable (fun ω : Ω => N_alg (n + 1) ω p) := by
      intro p
      have heq : (fun ω : Ω => N_alg (n + 1) ω p) =
          fun ω => N_alg n ω p + if visited (param_alg n ω) (ω n) p then 1 else 0 :=
        funext (fun ω => N_alg_succ n ω p)
      rw [heq]
      exact (hmN p).add (measurable_ite_prop (hm_vis p) measurable_const measurable_const)
    have hmQ_succ : ∀ p : SA, Measurable (fun ω : Ω => Q_alg (n + 1) ω p) := by
      intro p
      have heq : (fun ω : Ω => Q_alg (n + 1) ω p) =
          fun ω => if visited (param_alg n ω) (ω n) p then
            ((N_alg n ω p : ℝ) * Q_alg n ω p + firstVisitReturn (param_alg n ω) (ω n) p) /
              ((N_alg n ω p : ℝ) + 1)
          else Q_alg n ω p :=
        funext (fun ω => Q_alg_succ n ω p)
      rw [heq]
      refine measurable_ite_prop (hm_vis p) ?_ (hmQ p)
      have hmCast : Measurable (fun ω : Ω => (N_alg n ω p : ℝ)) :=
        measurable_from_top.comp (hmN p)
      exact ((hmCast.mul (hmQ p)).add (hm_ret p)).div (hmCast.add measurable_const)
    have hmP_succ : Measurable (param_alg (n + 1)) := by
      have hmNs : Measurable (fun ω : Ω => stateCount (N_alg (n + 1) ω) .s) :=
        Finset.measurable_sum _ fun a _ => hmN_succ ⟨.s, a⟩
      have hmNg : Measurable (fun ω : Ω => stateCount (N_alg (n + 1) ω) .g) :=
        Finset.measurable_sum _ fun a _ => hmN_succ ⟨.g, a⟩
      have hmMs : Measurable (fun ω : Ω => greedySet (fun a : Action .s => Q_alg (n + 1) ω ⟨.s, a⟩)) :=
        measurable_greedySet (fun a => hmQ_succ ⟨.s, a⟩)
      have hmMg : Measurable (fun ω : Ω => greedySet (fun a : Action .g => Q_alg (n + 1) ω ⟨.g, a⟩)) :=
        measurable_greedySet (fun a => hmQ_succ ⟨.g, a⟩)
      refine measurable_to_discrete fun θ => ?_
      have heq : param_alg (n + 1) ⁻¹' {θ} =
          ((fun ω => stateCount (N_alg (n + 1) ω) .s) ⁻¹' {θ.Ns}) ∩
          ((fun ω => stateCount (N_alg (n + 1) ω) .g) ⁻¹' {θ.Ng}) ∩
          ((fun ω => greedySet (fun a : Action .s => Q_alg (n + 1) ω ⟨.s, a⟩)) ⁻¹' {θ.Ms}) ∩
          ((fun ω => greedySet (fun a : Action .g => Q_alg (n + 1) ω ⟨.g, a⟩)) ⁻¹' {θ.Mg}) := by
        ext ω
        cases θ
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, param_alg,
          paramOfState, PolicyParam.mk.injEq, and_assoc]
      rw [heq]
      exact (((hmNs (MeasurableSet.singleton _)).inter (hmNg (MeasurableSet.singleton _))).inter
        (hmMs (MeasurableSet.singleton _))).inter (hmMg (MeasurableSet.singleton _))
    exact ⟨hdep_succ, hmN_succ, hmQ_succ, hmP_succ⟩

lemma dependsOnPrefix_N_alg (k : ℕ) (p : SA) : DependsOnPrefix k (fun ω => N_alg k ω p) :=
  fun ω₁ ω₂ h => congrArg (fun z => z.1 p) ((algState_dependsOnPrefix_and_measurable k).1 ω₁ ω₂ h)

lemma dependsOnPrefix_Q_alg (k : ℕ) (p : SA) : DependsOnPrefix k (fun ω => Q_alg k ω p) :=
  fun ω₁ ω₂ h => congrArg (fun z => z.2 p) ((algState_dependsOnPrefix_and_measurable k).1 ω₁ ω₂ h)

lemma dependsOnPrefix_param_alg (k : ℕ) : DependsOnPrefix k (param_alg k) :=
  fun ω₁ ω₂ h => by
    unfold param_alg N_alg Q_alg
    rw [(algState_dependsOnPrefix_and_measurable k).1 ω₁ ω₂ h]

lemma measurable_N_alg (k : ℕ) (p : SA) : Measurable (fun ω => N_alg k ω p) :=
  (algState_dependsOnPrefix_and_measurable k).2.1 p

lemma measurable_Q_alg (k : ℕ) (p : SA) : Measurable (fun ω => Q_alg k ω p) :=
  (algState_dependsOnPrefix_and_measurable k).2.2.1 p

lemma measurable_param_alg (k : ℕ) : Measurable (param_alg k) :=
  (algState_dependsOnPrefix_and_measurable k).2.2.2

-- Exact stepExp of first-visit indicators and excess-return updates
lemma stepExp_firstVisitInd (k : ℕ) (p : SA) (ω : Ω) :
    stepExp k (fun ω' => firstVisitInd (param_alg k ω') (ω' k) p) ω = pHit (param_alg k ω) p := by
  unfold stepExp
  have heq : (fun e : EpSpace => firstVisitInd (param_alg k (Function.update ω k e))
      ((Function.update ω k e) k) p) = fun e => firstVisitInd (param_alg k ω) e p := by
    funext e
    rw [dependsOnPrefix_update_self (dependsOnPrefix_param_alg k) ω e, Function.update_self]
  rw [heq, integral_firstVisitInd]

lemma stepExp_excess_update (k : ℕ) (p : SA) (c : ℝ) (ω : Ω) :
    stepExp k (fun ω' =>
      (N_alg (k + 1) ω' p : ℝ) * (Q_alg (k + 1) ω' p - c) -
      (N_alg k ω' p : ℝ) * (Q_alg k ω' p - c)) ω =
    pHit (param_alg k ω) p * (Q_bellman (pi_alg k ω) p - c) := by
  unfold stepExp
  have heq : (fun e : EpSpace =>
      (N_alg (k + 1) (Function.update ω k e) p : ℝ) * (Q_alg (k + 1) (Function.update ω k e) p - c) -
      (N_alg k (Function.update ω k e) p : ℝ) * (Q_alg k (Function.update ω k e) p - c)) =
      fun e => firstVisitInd (param_alg k ω) e p * (firstVisitReturn (param_alg k ω) e p - c) := by
    funext e
    rw [excess_update_eq, dependsOnPrefix_update_self (dependsOnPrefix_param_alg k) ω e,
      Function.update_self]
  rw [heq, strong_markov_first_visit]
  rfl

-- Section 3.7: Lemma 3 (Almost-Sure Absence of Ties via Open-Loop Coupling)

abbrev GreedyPair : Type :=
  {A : Finset (Action .s) // A.Nonempty} × {B : Finset (Action .g) // B.Nonempty}

def greedyPairOf (Q : SA → ℝ) : GreedyPair :=
  (greedySet (fun a : Action .s => Q ⟨.s, a⟩), greedySet (fun a : Action .g => Q ⟨.g, a⟩))

def openLoopParam (Nk : SA → ℕ) (gp : GreedyPair) : PolicyParam where
  Ns := stateCount Nk .s
  Ng := stateCount Nk .g
  Ms := gp.1
  Mg := gp.2

def openLoopStep (Nk : SA → ℕ) (Qk : SA → ℝ) (gp : GreedyPair) (e : EpSpace) :
    (SA → ℕ) × (SA → ℝ) :=
  let θ := openLoopParam Nk gp
  (fun p => Nk p + if visited θ e p then 1 else 0,
   fun p =>
     if visited θ e p then
       ((Nk p : ℝ) * Qk p + firstVisitReturn θ e p) / ((Nk p : ℝ) + 1)
     else Qk p)

def openLoopState : (k : ℕ) → (ℕ → GreedyPair) → Ω → (SA → ℕ) × (SA → ℝ)
  | 0, _, _ => (fun _ => 0, fun _ => 0)
  | k + 1, ms, ω =>
      let prev := openLoopState k ms ω
      openLoopStep prev.1 prev.2 (ms k) (ω k)

def openLoopN (k : ℕ) (ms : ℕ → GreedyPair) (ω : Ω) (p : SA) : ℕ :=
  (openLoopState k ms ω).1 p

def openLoopQ (k : ℕ) (ms : ℕ → GreedyPair) (ω : Ω) (p : SA) : ℝ :=
  (openLoopState k ms ω).2 p

def openLoopParamAt (t : ℕ) (ms : ℕ → GreedyPair) (ω : Ω) : PolicyParam :=
  openLoopParam (openLoopN t ms ω) (ms t)

-- Exact coupling between Algorithm 2 and open-loop process
lemma algState_eq_openLoop (k : ℕ) (ms : ℕ → GreedyPair) (ω : Ω)
    (hmatch : ∀ t < k, greedyPairOf (Q_alg t ω) = ms t) :
    algState k ω = openLoopState k ms ω := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hprev := ih (fun t ht => hmatch t (Nat.lt_succ_of_lt ht))
    have hm : greedyPairOf (Q_alg n ω) = ms n := hmatch n (Nat.lt_succ_self n)
    change algStep (algState n ω).1 (algState n ω).2 (ω n) =
      openLoopStep (openLoopState n ms ω).1 (openLoopState n ms ω).2 (ms n) (ω n)
    rw [← hprev]
    have hparam : paramOfState (algState n ω).1 (algState n ω).2 =
        openLoopParam (algState n ω).1 (ms n) := by
      unfold paramOfState openLoopParam
      have h1 : greedySet (fun a : Action .s => (algState n ω).2 ⟨.s, a⟩) = (ms n).1 :=
        congrArg Prod.fst hm
      have h2 : greedySet (fun a : Action .g => (algState n ω).2 ⟨.g, a⟩) = (ms n).2 :=
        congrArg Prod.snd hm
      rw [h1, h2]
    unfold algStep openLoopStep
    rw [hparam]

-- Open-loop N and trajectories NEVER depend on reward-noise slot 3!
lemma openLoopN_update_noise (k : ℕ) (ms : ℕ → GreedyPair) (ω : Ω)
    (tstar mstar : ℕ) (u : unitInterval) (p : SA) :
    openLoopN k ms (Function.update ω tstar (Function.update (ω tstar) (some (mstar, 3)) u)) p =
      openLoopN k ms ω p := by
  let ω' := Function.update ω tstar (Function.update (ω tstar) (some (mstar, 3)) u)
  suffices h : ∀ n p, openLoopN n ms ω' p = openLoopN n ms ω p from h k p
  intro n
  induction n with
  | zero => intro _; rfl
  | succ j ih =>
    intro p
    have hN : openLoopN j ms ω' = openLoopN j ms ω := funext ih
    have hparam : openLoopParam (openLoopN j ms ω') (ms j) =
        openLoopParam (openLoopN j ms ω) (ms j) := by
      unfold openLoopParam; rw [hN]
    have hvis : visited (openLoopParam (openLoopN j ms ω') (ms j)) (ω' j) p ↔
        visited (openLoopParam (openLoopN j ms ω) (ms j)) (ω j) p := by
      rw [hparam]
      unfold visited
      by_cases hjt : j = tstar
      · subst hjt
        have heq_e : ω' j = Function.update (ω j) (some (mstar, 3)) u := by
          simp [ω']
        rw [heq_e]
        have hnone : Function.update (ω j) (some (mstar, 3)) u none = ω j none :=
          Function.update_of_ne (by simp) _ _
        rw [hnone]
        refine visitedFrom_dep_tail _ _ p _ _ fun m r hr => ?_
        refine Function.update_of_ne ?_ _ _
        intro heq
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        exact hr heq.2
      · have heq_e : ω' j = ω j := Function.update_of_ne hjt _ _
        rw [heq_e]
    change openLoopN j ms ω' p + (if visited (openLoopParam (openLoopN j ms ω') (ms j)) (ω' j) p then 1 else 0) =
      openLoopN j ms ω p + (if visited (openLoopParam (openLoopN j ms ω) (ms j)) (ω j) p then 1 else 0)
    rw [hvis, hN]

-- Single-slot noise perturbation of firstVisitReturn in a single episode
def hasNoiseSA : SA → ℝ
  | ⟨.s, a⟩ => if a = 0 then 0 else 1
  | ⟨.g, a⟩ => if a = 0 then 1 else 0
  | ⟨.perp, _⟩ => 0

lemma firstVisitReturn_update_noise (θ : PolicyParam) (e : EpSpace)
    (mstar : ℕ) (u : unitInterval) (p : SA) :
    let e' := Function.update e (some (mstar, 3)) u
    firstVisitReturn θ e' p - firstVisitReturn θ e p =
      if h : visited θ e p then
        if Nat.find h ≤ mstar then
          gamma ^ (mstar - Nat.find h) * hasNoiseSA (rolloutSA θ e mstar) *
            (unitNoise u - unitNoise (e (some (mstar, 3))))
        else 0
      else 0 := by
  intro e'
  have hnone : e' none = e none := Function.update_of_ne (by simp) _ _
  have hSA_eq : ∀ m : ℕ, rolloutSA θ e' m = rolloutSA θ e m := by
    intro m
    unfold rolloutSA
    rw [hnone]
    refine rolloutSAFrom_dep θ (initState (e none)) m e' e
      (fun k _ r hr => Function.update_of_ne (by intro h; simp only [Option.some.injEq, Prod.mk.injEq] at h; exact hr h.2) _ _)
      (Function.update_of_ne (by intro h; simp only [Option.some.injEq, Prod.mk.injEq] at h; exact (by decide : (0 : Fin 4) ≠ 3) h.2) _ _)
      (Function.update_of_ne (by intro h; simp only [Option.some.injEq, Prod.mk.injEq] at h; exact (by decide : (1 : Fin 4) ≠ 3) h.2) _ _)
  have hvis_iff : visited θ e' p ↔ visited θ e p := by
    unfold visited visitedFrom
    rw [hnone]
    exact exists_congr fun m => by simpa [rolloutSA, hnone] using congrArg (· = p) (hSA_eq m)
  by_cases hv : visited θ e p
  · have hv' : visited θ e' p := hvis_iff.mpr hv
    have hfind_eq : Nat.find hv' = Nat.find hv := by
      apply le_antisymm
      · refine Nat.find_min' hv' ?_
        have hspec : rolloutSA θ e (Nat.find hv) = p := Nat.find_spec hv
        change rolloutSA θ e' (Nat.find hv) = p
        rw [hSA_eq, hspec]
      · refine Nat.find_min' hv ?_
        have hspec : rolloutSA θ e' (Nat.find hv') = p := Nat.find_spec hv'
        change rolloutSA θ e (Nat.find hv') = p
        rw [← hSA_eq, hspec]
    unfold firstVisitReturn
    rw [dif_pos hv', dif_pos hv, hfind_eq]
    simp only [hv, ↓reduceDIte]
    unfold rolloutReturn rolloutReturnFrom
    have hs1 := summable_discounted_bounded (fun r => abs_rolloutRewardFrom_le θ (initState (e' none)) e' (Nat.find hv + r))
    have hs2 := summable_discounted_bounded (fun r => abs_rolloutRewardFrom_le θ (initState (e none)) e (Nat.find hv + r))
    rw [← hs1.tsum_sub hs2]
    have hrew_diff : ∀ m : ℕ,
        rolloutRewardFrom θ (initState (e' none)) e' m - rolloutRewardFrom θ (initState (e none)) e m =
        if m = mstar then hasNoiseSA (rolloutSA θ e mstar) * (unitNoise u - unitNoise (e (some (mstar, 3))))
        else 0 := by
      intro m
      have hgen : ∀ (q₁ q₂ : SA) (u1 u2 : unitInterval), q₁ = q₂ →
          realizedReward q₁.1 q₁.2 (unitNoise u1) - realizedReward q₂.1 q₂.2 (unitNoise u2) =
          hasNoiseSA q₂ * (unitNoise u1 - unitNoise u2) := by
        rintro q₁ _ u1 u2 rfl
        rcases q₁ with ⟨x, a⟩
        cases x with
        | s => by_cases ha : a = 0 <;> simp [realizedReward, hasNoiseSA, ha]
        | g => by_cases ha : a = 0 <;> simp [realizedReward, hasNoiseSA, ha]
        | perp => simp [realizedReward, hasNoiseSA]
      have hd := hgen (rolloutSA θ e' m) (rolloutSA θ e m) (e' (some (m, 3))) (e (some (m, 3))) (hSA_eq m)
      change realizedReward (rolloutSA θ e' m).1 (rolloutSA θ e' m).2 (unitNoise (e' (some (m, 3)))) -
        realizedReward (rolloutSA θ e m).1 (rolloutSA θ e m).2 (unitNoise (e (some (m, 3)))) = _
      rw [hd]
      by_cases hm : m = mstar
      · subst hm
        simp [e']
      · simp only [hm, ↓reduceIte]
        have hne : (some (m, (3 : Fin 4)) : Slot) ≠ some (mstar, 3) := by
          intro h; simp only [Option.some.injEq, Prod.mk.injEq] at h; exact hm h.1
        simp [e', Function.update_of_ne hne]
    by_cases hle : Nat.find hv ≤ mstar
    · simp only [hle, ↓reduceIte]
      rw [tsum_eq_single (mstar - Nat.find hv)]
      · have hadd : Nat.find hv + (mstar - Nat.find hv) = mstar := Nat.add_sub_of_le hle
        rw [← mul_sub, hrew_diff, if_pos hadd, mul_assoc]
      · intro r hr
        have hne : Nat.find hv + r ≠ mstar := by omega
        rw [← mul_sub, hrew_diff, if_neg hne, mul_zero]
    · simp only [hle, ↓reduceIte]
      have hz : ∀ r : ℕ, gamma ^ r * rolloutRewardFrom θ (initState (e' none)) e' (Nat.find hv + r) -
          gamma ^ r * rolloutRewardFrom θ (initState (e none)) e (Nat.find hv + r) = 0 := by
        intro r
        have hne : Nat.find hv + r ≠ mstar := by omega
        rw [← mul_sub, hrew_diff, if_neg hne, mul_zero]
      simp_rw [hz, tsum_zero]
  · have hv' : ¬ visited θ e' p := fun h => hv (hvis_iff.mp h)
    unfold firstVisitReturn
    rw [dif_neg hv', dif_neg hv, sub_self, dif_neg hv]

-- Exact linear dependence of openLoopQ on a single noise slot (t*, some (m*, 3))
def noiseCoeff (k : ℕ) (ms : ℕ → GreedyPair) (tstar mstar : ℕ) (p : SA) (ω : Ω) : ℝ :=
  if tstar < k then
    if h : visited (openLoopParamAt tstar ms ω) (ω tstar) p then
      if Nat.find h ≤ mstar then
        gamma ^ (mstar - Nat.find h) *
          hasNoiseSA (rolloutSA (openLoopParamAt tstar ms ω) (ω tstar) mstar) /
          (openLoopN k ms ω p : ℝ)
      else 0
    else 0
  else 0

lemma openLoopQ_update_noise (k : ℕ) (ms : ℕ → GreedyPair) (tstar mstar : ℕ)
    (p : SA) (ω : Ω) (u : unitInterval) :
    let ω' := Function.update ω tstar (Function.update (ω tstar) (some (mstar, 3)) u)
    openLoopQ k ms ω' p - openLoopQ k ms ω p =
      noiseCoeff k ms tstar mstar p ω * (unitNoise u - unitNoise (ω tstar (some (mstar, 3)))) := by
  intro ω'
  -- Prove the scaled identity N_k * (Q'_k - Q_k) first by induction on k!
  have hscaled : ∀ n : ℕ,
      (openLoopN n ms ω p : ℝ) * (openLoopQ n ms ω' p - openLoopQ n ms ω p) =
      if tstar < n then
        if h : visited (openLoopParamAt tstar ms ω) (ω tstar) p then
          if Nat.find h ≤ mstar then
            gamma ^ (mstar - Nat.find h) *
              hasNoiseSA (rolloutSA (openLoopParamAt tstar ms ω) (ω tstar) mstar) *
              (unitNoise u - unitNoise (ω tstar (some (mstar, 3))))
          else 0
        else 0
      else 0 := by
    intro n
    induction n with
    | zero => simp [openLoopN, openLoopState]
    | succ j ih =>
      classical
      have hNj : openLoopN j ms ω' = openLoopN j ms ω :=
        funext (fun q => openLoopN_update_noise j ms ω tstar mstar u q)
      have hNj1 : openLoopN (j + 1) ms ω' p = openLoopN (j + 1) ms ω p :=
        openLoopN_update_noise (j + 1) ms ω tstar mstar u p
      have hparam : openLoopParamAt j ms ω' = openLoopParamAt j ms ω := by
        unfold openLoopParamAt openLoopParam; rw [hNj]
      -- Algebraic step for openLoopState: N_{j+1} Q_{j+1} = N_j Q_j + I_{j+1} G_{j+1}
      have hstep_alg : ∀ ω₀ : Ω,
          (openLoopN (j + 1) ms ω₀ p : ℝ) * openLoopQ (j + 1) ms ω₀ p =
          (openLoopN j ms ω₀ p : ℝ) * openLoopQ j ms ω₀ p +
          firstVisitInd (openLoopParamAt j ms ω₀) (ω₀ j) p *
            firstVisitReturn (openLoopParamAt j ms ω₀) (ω₀ j) p := by
        intro ω₀
        change ((openLoopN j ms ω₀ p + if visited (openLoopParamAt j ms ω₀) (ω₀ j) p then 1 else 0 : ℕ) : ℝ) *
          (if visited (openLoopParamAt j ms ω₀) (ω₀ j) p then
            ((openLoopN j ms ω₀ p : ℝ) * openLoopQ j ms ω₀ p +
              firstVisitReturn (openLoopParamAt j ms ω₀) (ω₀ j) p) / ((openLoopN j ms ω₀ p : ℝ) + 1)
          else openLoopQ j ms ω₀ p) = _
        unfold firstVisitInd
        by_cases hv : visited (openLoopParamAt j ms ω₀) (ω₀ j) p
        · simp only [hv, ↓reduceIte, Nat.cast_add, Nat.cast_one, one_mul]
          have hden : (openLoopN j ms ω₀ p : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hden]
        · simp [hv]
      have hdiff_step :
          (openLoopN (j + 1) ms ω p : ℝ) * (openLoopQ (j + 1) ms ω' p - openLoopQ (j + 1) ms ω p) =
          (openLoopN j ms ω p : ℝ) * (openLoopQ j ms ω' p - openLoopQ j ms ω p) +
          (firstVisitInd (openLoopParamAt j ms ω') (ω' j) p *
            firstVisitReturn (openLoopParamAt j ms ω') (ω' j) p -
           firstVisitInd (openLoopParamAt j ms ω) (ω j) p *
            firstVisitReturn (openLoopParamAt j ms ω) (ω j) p) := by
        have h1 := hstep_alg ω'
        have h2 := hstep_alg ω
        rw [hNj1, hNj] at h1
        linarith
      rw [hdiff_step, ih, hparam]
      by_cases hjt : j = tstar
      · subst hjt
        have hnotlt : ¬ (j < j) := Nat.lt_irrefl j
        have hlt : j < j + 1 := Nat.lt_succ_self j
        simp only [hnotlt, hlt, ↓reduceIte, zero_add]
        have heq_e : ω' j = Function.update (ω j) (some (mstar, 3)) u := by simp [ω']
        rw [heq_e]
        have hvis_iff : visited (openLoopParamAt j ms ω) (Function.update (ω j) (some (mstar, 3)) u) p ↔
            visited (openLoopParamAt j ms ω) (ω j) p := by
          unfold visited
          have hnone : Function.update (ω j) (some (mstar, 3)) u none = ω j none :=
            Function.update_of_ne (by simp) _ _
          rw [hnone]
          exact visitedFrom_dep_tail _ _ p _ _ fun m r hr =>
            Function.update_of_ne (by intro h; simp only [Option.some.injEq, Prod.mk.injEq] at h; exact hr h.2) _ _
        have hF_eq : firstVisitInd (openLoopParamAt j ms ω) (Function.update (ω j) (some (mstar, 3)) u) p =
            firstVisitInd (openLoopParamAt j ms ω) (ω j) p := by
          unfold firstVisitInd; rw [hvis_iff]
        rw [hF_eq, ← mul_sub, firstVisitReturn_update_noise]
        unfold firstVisitInd
        by_cases hv : visited (openLoopParamAt j ms ω) (ω j) p
        · simp [hv]
        · simp [hv]
      · have heq_e : ω' j = ω j := Function.update_of_ne hjt _ _
        rw [heq_e, sub_self, add_zero]
        have hlt_iff : tstar < j + 1 ↔ tstar < j := by omega
        simp [hlt_iff]
  classical
  have hs := hscaled k
  unfold noiseCoeff
  by_cases hN0 : openLoopN k ms ω p = 0
  · -- If N_k(p) = 0, then p was never visited before k, so Q'_k(p) = Q_k(p) = 0 and coeff = 0
    have hQ0 : ∀ n : ℕ, ∀ ω₀ : Ω, openLoopN n ms ω₀ p = 0 → openLoopQ n ms ω₀ p = 0 := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ j ihj =>
        intro ω₀ h0
        change openLoopN j ms ω₀ p + (if visited (openLoopParamAt j ms ω₀) (ω₀ j) p then 1 else 0) = 0 at h0
        have hn0 : openLoopN j ms ω₀ p = 0 := by omega
        have hnv : ¬ visited (openLoopParamAt j ms ω₀) (ω₀ j) p := by
          intro hv; rw [if_pos hv] at h0; omega
        change (if visited (openLoopParamAt j ms ω₀) (ω₀ j) p then _ else openLoopQ j ms ω₀ p) = 0
        rw [if_neg hnv]
        exact ihj ω₀ hn0
    have hN0' : openLoopN k ms ω' p = 0 := (openLoopN_update_noise k ms ω tstar mstar u p).trans hN0
    rw [hQ0 k ω' hN0', hQ0 k ω hN0, sub_self, hN0]
    simp
  · have hNpos : (openLoopN k ms ω p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    apply mul_left_cancel₀ hNpos
    rw [hs]
    split_ifs <;> (field_simp [hNpos]; try ring)

-- Measurability of openLoopQ for fixed ms
lemma measurable_openLoop (k : ℕ) (ms : ℕ → GreedyPair) :
    (∀ p : SA, Measurable (fun ω : Ω => openLoopN k ms ω p)) ∧
    (∀ p : SA, Measurable (fun ω : Ω => openLoopQ k ms ω p)) ∧
    Measurable (openLoopParamAt k ms) := by
  induction k with
  | zero =>
    refine ⟨fun _ => measurable_const, fun _ => measurable_const, ?_⟩
    change Measurable (fun _ : Ω => openLoopParam (fun _ => 0) (ms 0))
    exact measurable_const
  | succ n ih =>
    rcases ih with ⟨hmN, hmQ, hmP⟩
    have hm_vis : ∀ p : SA, MeasurableSet {ω : Ω | visited (openLoopParamAt n ms ω) (ω n) p} := by
      intro p
      have hfn : Measurable (fun z : PolicyParam × EpSpace => firstVisitInd z.1 z.2 p) :=
        measurable_prod_of_countable_left (fun θ => measurable_firstVisitInd θ p)
      have hcomp := hfn.comp (hmP.prodMk (measurable_pi_apply n))
      have heq : {ω : Ω | visited (openLoopParamAt n ms ω) (ω n) p} =
          (fun ω => firstVisitInd (openLoopParamAt n ms ω) (ω n) p) ⁻¹' {1} := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff, firstVisitInd]
        by_cases hv : visited (openLoopParamAt n ms ω) (ω n) p <;> simp [hv]
      rw [heq]; exact hcomp (MeasurableSet.singleton (1 : ℝ))
    have hm_ret : ∀ p : SA, Measurable (fun ω : Ω => firstVisitReturn (openLoopParamAt n ms ω) (ω n) p) := by
      intro p
      have hfn : Measurable (fun z : PolicyParam × EpSpace => firstVisitReturn z.1 z.2 p) :=
        measurable_prod_of_countable_left (fun θ => measurable_firstVisitReturn θ p)
      have hcomp := hfn.comp (hmP.prodMk (measurable_pi_apply n))
      exact hcomp
    have hmN_succ : ∀ p : SA, Measurable (fun ω : Ω => openLoopN (n + 1) ms ω p) := by
      intro p
      change Measurable (fun ω => openLoopN n ms ω p +
        if visited (openLoopParamAt n ms ω) (ω n) p then 1 else 0)
      exact (hmN p).add (measurable_ite_prop (hm_vis p) measurable_const measurable_const)
    have hmQ_succ : ∀ p : SA, Measurable (fun ω : Ω => openLoopQ (n + 1) ms ω p) := by
      intro p
      change Measurable (fun ω => if visited (openLoopParamAt n ms ω) (ω n) p then
        ((openLoopN n ms ω p : ℝ) * openLoopQ n ms ω p +
          firstVisitReturn (openLoopParamAt n ms ω) (ω n) p) /
          ((openLoopN n ms ω p : ℝ) + 1)
        else openLoopQ n ms ω p)
      refine measurable_ite_prop (hm_vis p) ?_ (hmQ p)
      have hmCast : Measurable (fun ω : Ω => (openLoopN n ms ω p : ℝ)) :=
        measurable_from_top.comp (hmN p)
      exact ((hmCast.mul (hmQ p)).add (hm_ret p)).div (hmCast.add measurable_const)
    have hmP_succ : Measurable (openLoopParamAt (n + 1) ms) := by
      have hmNs : Measurable (fun ω : Ω => stateCount (openLoopN (n + 1) ms ω) .s) :=
        Finset.measurable_sum _ fun a _ => hmN_succ ⟨.s, a⟩
      have hmNg : Measurable (fun ω : Ω => stateCount (openLoopN (n + 1) ms ω) .g) :=
        Finset.measurable_sum _ fun a _ => hmN_succ ⟨.g, a⟩
      refine measurable_to_discrete fun θ => ?_
      by_cases hM : (ms (n + 1)).1 = θ.Ms ∧ (ms (n + 1)).2 = θ.Mg
      · have heq : openLoopParamAt (n + 1) ms ⁻¹' {θ} =
            ((fun ω => stateCount (openLoopN (n + 1) ms ω) .s) ⁻¹' {θ.Ns}) ∩
            ((fun ω => stateCount (openLoopN (n + 1) ms ω) .g) ⁻¹' {θ.Ng}) := by
          ext ω
          cases θ
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, openLoopParamAt,
            openLoopParam, PolicyParam.mk.injEq, hM.1, hM.2, and_true]
        rw [heq]
        exact (hmNs (MeasurableSet.singleton _)).inter (hmNg (MeasurableSet.singleton _))
      · have heq : openLoopParamAt (n + 1) ms ⁻¹' {θ} = ∅ := by
          ext ω
          cases θ
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
            openLoopParamAt, openLoopParam, PolicyParam.mk.injEq]
          rintro ⟨_, _, h1, h2⟩
          exact hM ⟨h1, h2⟩
        rw [heq]; exact MeasurableSet.empty
    exact ⟨hmN_succ, hmQ_succ, hmP_succ⟩

-- Core null-set lemma: for fixed (k, ms, tstar, mstar, p1, p2),
-- {ω | coeff(p1) ≠ coeff(p2) ∧ openLoopQ p1 = openLoopQ p2} has μ-measure 0!
lemma measure_openLoop_tie_fixed_slot_zero
    (k : ℕ) (ms : ℕ → GreedyPair) (tstar mstar : ℕ) (p₁ p₂ : SA) :
    μ {ω : Ω | noiseCoeff k ms tstar mstar p₁ ω ≠ noiseCoeff k ms tstar mstar p₂ ω ∧
      openLoopQ k ms ω p₁ = openLoopQ k ms ω p₂} = 0 := by
  let S : Set Ω := {ω : Ω | noiseCoeff k ms tstar mstar p₁ ω ≠ noiseCoeff k ms tstar mstar p₂ ω ∧
      openLoopQ k ms ω p₁ = openLoopQ k ms ω p₂}
  -- First show noiseCoeff is measurable
  have hm_coeff : ∀ p : SA, Measurable (noiseCoeff k ms tstar mstar p) := by
    intro p
    unfold noiseCoeff
    classical
    by_cases ht : tstar < k
    · simp only [ht, ↓reduceIte]
      have hfn : Measurable (fun z : PolicyParam × EpSpace =>
          if h : visited z.1 z.2 p then
            if Nat.find h ≤ mstar then
              gamma ^ (mstar - Nat.find h) * hasNoiseSA (rolloutSA z.1 z.2 mstar)
            else 0
          else 0) := by
        refine measurable_prod_of_countable_left fun θ => ?_
        have heq : (fun e : EpSpace =>
            if h : visited θ e p then
              if Nat.find h ≤ mstar then
                gamma ^ (mstar - Nat.find h) * hasNoiseSA (rolloutSA θ e mstar)
              else 0
            else 0) =
            fun e => ∑ m ∈ Finset.range (mstar + 1),
              ({e' | ∃ h : visited θ e' p, Nat.find h = m}).indicator
                (fun e' => gamma ^ (mstar - m) * hasNoiseSA (rolloutSA θ e' mstar)) e := by
          funext e
          by_cases hv : visited θ e p
          · rw [dif_pos hv]
            by_cases hle : Nat.find hv ≤ mstar
            · rw [if_pos hle, Finset.sum_eq_single (Nat.find hv)]
              · simp [Set.indicator_of_mem (show e ∈ {e' | ∃ h : visited θ e' p, Nat.find h = Nat.find hv} from ⟨hv, rfl⟩)]
              · intro m _ hmne
                have hnot : e ∉ {e' | ∃ h : visited θ e' p, Nat.find h = m} := by
                  rintro ⟨h', heq'⟩; exact hmne heq'.symm
                simp [Set.indicator_of_notMem hnot]
              · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) h
            · rw [if_neg hle]
              symm; refine Finset.sum_eq_zero fun m hm => ?_
              have hnot : e ∉ {e' | ∃ h : visited θ e' p, Nat.find h = m} := by
                rintro ⟨h', heq'⟩
                have := Finset.mem_range.mp hm
                omega
              simp [Set.indicator_of_notMem hnot]
          · rw [dif_neg hv]
            symm; refine Finset.sum_eq_zero fun m _ => ?_
            have hnot : e ∉ {e' | ∃ h : visited θ e' p, Nat.find h = m} := by
              rintro ⟨h', -⟩; exact hv h'
            simp [Set.indicator_of_notMem hnot]
        rw [heq]
        refine Finset.measurable_sum _ fun m _ => ?_
        refine Measurable.indicator ?_ (measurableSet_firstVisit_eq θ p m)
        exact measurable_const.mul ((measurable_from_top (f := hasNoiseSA)).comp (measurable_rolloutSA θ mstar))
      have hm_num := hfn.comp ((measurable_openLoop tstar ms).2.2.prodMk (measurable_pi_apply tstar))
      have hm_den : Measurable (fun ω : Ω => (openLoopN k ms ω p : ℝ)) :=
        measurable_from_top.comp ((measurable_openLoop k ms).1 p)
      have hdiv : (fun ω : Ω =>
          if h : visited (openLoopParamAt tstar ms ω) (ω tstar) p then
            if Nat.find h ≤ mstar then
              gamma ^ (mstar - Nat.find h) *
                hasNoiseSA (rolloutSA (openLoopParamAt tstar ms ω) (ω tstar) mstar) /
                (openLoopN k ms ω p : ℝ)
            else 0
          else 0) =
          fun ω => (if h : visited (openLoopParamAt tstar ms ω) (ω tstar) p then
            if Nat.find h ≤ mstar then
              gamma ^ (mstar - Nat.find h) *
                hasNoiseSA (rolloutSA (openLoopParamAt tstar ms ω) (ω tstar) mstar)
            else 0
          else 0) / (openLoopN k ms ω p : ℝ) := by
        funext ω; split_ifs <;> simp
      rw [hdiv]
      exact hm_num.div hm_den
    · simp only [ht, ↓reduceIte]; exact measurable_const
  have hmS : MeasurableSet S :=
    (measurableSet_eq_fun (hm_coeff p₁) (hm_coeff p₂)).compl.inter
      (measurableSet_eq_fun ((measurable_openLoop k ms).2.1 p₁) ((measurable_openLoop k ms).2.1 p₂))
  -- Apply two-level single-coordinate update Fubini: episode tstar, then slot (mstar, 3)
  have h1 : μ S = ∫⁻ ω, μEp {e : EpSpace | Function.update ω tstar e ∈ S} ∂μ :=
    measure_eq_lintegral_update μEp tstar hmS
  rw [h1]
  have hzero : ∀ ω : Ω, μEp {e : EpSpace | Function.update ω tstar e ∈ S} = 0 := by
    intro ω
    have hm_ep : MeasurableSet {e : EpSpace | Function.update ω tstar e ∈ S} := by
      have hupd : Measurable (fun e : EpSpace => Function.update ω tstar e) := by
        refine measurable_pi_lambda _ fun t => ?_
        by_cases h : t = tstar
        · subst h; simp only [Function.update_self]; exact measurable_id
        · simp only [Function.update_of_ne h]; exact measurable_const
      exact hmS.preimage hupd
    have h2 : μEp {e : EpSpace | Function.update ω tstar e ∈ S} =
        ∫⁻ e, μUnit {u : unitInterval |
          Function.update ω tstar (Function.update e (some (mstar, 3)) u) ∈ S} ∂μEp :=
      measure_eq_lintegral_update μUnit (some (mstar, 3)) hm_ep
    rw [h2]
    have hinner : ∀ e : EpSpace,
        μUnit {u : unitInterval |
          Function.update ω tstar (Function.update e (some (mstar, 3)) u) ∈ S} = 0 := by
      intro e
      let ω₀ := Function.update ω tstar e
      have hupd_eq : ∀ u : unitInterval,
          Function.update ω tstar (Function.update e (some (mstar, 3)) u) =
          Function.update ω₀ tstar (Function.update (ω₀ tstar) (some (mstar, 3)) u) := by
        intro u
        ext t s
        by_cases ht : t = tstar
        · subst ht; simp [ω₀]
        · simp [ω₀, Function.update_of_ne ht]
      -- If the set is empty, measure is 0; if u₀ is in it, then every u in it must equal u₀!
      by_cases hne : ∃ u₀ : unitInterval,
          Function.update ω tstar (Function.update e (some (mstar, 3)) u₀) ∈ S
      · rcases hne with ⟨u₀, hu₀⟩
        let ω₁ := Function.update ω tstar (Function.update e (some (mstar, 3)) u₀)
        have hsub : {u : unitInterval |
            Function.update ω tstar (Function.update e (some (mstar, 3)) u) ∈ S} ⊆
            {u : unitInterval | (u : ℝ) = (u₀ : ℝ)} := by
          intro u hu
          have hupd1 : Function.update ω tstar (Function.update e (some (mstar, 3)) u) =
              Function.update ω₁ tstar (Function.update (ω₁ tstar) (some (mstar, 3)) u) := by
            ext t s
            by_cases ht : t = tstar
            · subst ht
              simp only [Function.update_self, ω₁]
              by_cases hs : s = some (mstar, 3)
              · subst hs; simp
              · simp [Function.update_of_ne hs]
            · simp [ω₁, Function.update_of_ne ht]
          have hq1 := openLoopQ_update_noise k ms tstar mstar p₁ ω₁ u
          have hq2 := openLoopQ_update_noise k ms tstar mstar p₂ ω₁ u
          dsimp only at hq1 hq2
          rw [← hupd1] at hq1 hq2
          have hc_ne : noiseCoeff k ms tstar mstar p₁ ω₁ - noiseCoeff k ms tstar mstar p₂ ω₁ ≠ 0 :=
            sub_ne_zero.mpr hu₀.1
          have hdiff0 : (noiseCoeff k ms tstar mstar p₁ ω₁ - noiseCoeff k ms tstar mstar p₂ ω₁) *
              (unitNoise u - unitNoise (ω₁ tstar (some (mstar, 3)))) = 0 := by
            have heq_u : openLoopQ k ms (Function.update ω tstar (Function.update e (some (mstar, 3)) u)) p₁ =
                openLoopQ k ms (Function.update ω tstar (Function.update e (some (mstar, 3)) u)) p₂ := hu.2
            have heq_u0 : openLoopQ k ms ω₁ p₁ = openLoopQ k ms ω₁ p₂ := hu₀.2
            linarith
          have hnoise_eq : unitNoise u - unitNoise (ω₁ tstar (some (mstar, 3))) = 0 :=
            (mul_eq_zero.mp hdiff0).resolve_left hc_ne
          have hω1_u0 : ω₁ tstar (some (mstar, 3)) = u₀ := by simp [ω₁]
          rw [hω1_u0] at hnoise_eq
          unfold unitNoise at hnoise_eq
          have heta_ne : eta ≠ 0 := by norm_num [eta]
          have h2 : 2 * (u : ℝ) - 1 = 2 * (u₀ : ℝ) - 1 := by
            have := mul_eq_zero.mp (show eta * ((2 * (u : ℝ) - 1) - (2 * (u₀ : ℝ) - 1)) = 0 by linarith)
            linarith [this.resolve_left heta_ne]
          show (u : ℝ) = (u₀ : ℝ)
          linarith
        exact measure_mono_null hsub (μUnit_singleton (u₀ : ℝ))
      · push_neg at hne
        have hempty : {u : unitInterval |
            Function.update ω tstar (Function.update e (some (mstar, 3)) u) ∈ S} = ∅ := by
          ext u; simp [hne u]
        rw [hempty, measure_empty]
    simp_rw [hinner, lintegral_zero]
  simp_rw [hzero, lintegral_zero]

-- Positive-count condition E_k and No-Tie event G_notie
def E_notie_cond (k : ℕ) (ω : Ω) : Prop :=
  (∀ j : Action .s, j ≠ 0 → 1 ≤ N_alg k ω ⟨.s, j⟩ ∧ N_alg k ω ⟨.s, j⟩ < N_alg k ω ⟨.s, 0⟩) ∧
  1 ≤ N_alg k ω ⟨.g, 0⟩ ∧ 1 ≤ N_alg k ω ⟨.g, 1⟩

def NoTieAt (k : ℕ) (ω : Ω) : Prop :=
  (∀ a₁ a₂ : Action .s, a₁ ≠ a₂ → Q_alg k ω ⟨.s, a₁⟩ ≠ Q_alg k ω ⟨.s, a₂⟩) ∧
  Q_alg k ω ⟨.g, 0⟩ ≠ Q_alg k ω ⟨.g, 1⟩

def G_notie : Set Ω :=
  {ω : Ω | ∀ k : ℕ, 1 ≤ k → E_notie_cond k ω → NoTieAt k ω}

-- Helper: if openLoopN k ms ω p >= 1, there exists t < k visiting p
lemma exists_visit_of_openLoopN_pos (k : ℕ) (ms : ℕ → GreedyPair) (ω : Ω) (p : SA)
    (hpos : 1 ≤ openLoopN k ms ω p) :
    ∃ t < k, visited (openLoopParamAt t ms ω) (ω t) p := by
  induction k with
  | zero => simp [openLoopN, openLoopState] at hpos
  | succ n ih =>
    classical
    by_cases hv : visited (openLoopParamAt n ms ω) (ω n) p
    · exact ⟨n, Nat.lt_succ_self n, hv⟩
    · have hprev : openLoopN (n + 1) ms ω p = openLoopN n ms ω p := by
        change openLoopN n ms ω p + (if visited (openLoopParamAt n ms ω) (ω n) p then 1 else 0) = _
        simp [hv]
      rw [hprev] at hpos
      obtain ⟨t, ht, hvt⟩ := ih hpos
      exact ⟨t, Nat.lt_succ_of_lt ht, hvt⟩

-- Lemma 3: Almost-sure absence of ties
lemma lemma3_no_tie : μ G_notieᶜ = 0 := by
  classical
  -- Countable union over k >= 1
  have hsub_k : G_notieᶜ ⊆ ⋃ k : ℕ, {ω : Ω | E_notie_cond k ω ∧ ¬ NoTieAt k ω} := by
    intro ω hω
    simp only [Set.mem_compl_iff, G_notie, Set.mem_setOf_eq, not_forall] at hω
    rcases hω with ⟨k, _, hE, hnot⟩
    exact Set.mem_iUnion.mpr ⟨k, hE, hnot⟩
  refine measure_mono_null hsub_k (measure_iUnion_null fun k => ?_)
  -- Finite union over all deterministic greedy-set prefixes m : Fin k → GreedyPair
  let extMs (m : Fin k → GreedyPair) : ℕ → GreedyPair := fun t =>
    if ht : t < k then m ⟨t, ht⟩ else (⟨Finset.univ, Finset.univ_nonempty⟩, ⟨Finset.univ, Finset.univ_nonempty⟩)
  have hsub_m : {ω : Ω | E_notie_cond k ω ∧ ¬ NoTieAt k ω} ⊆
      ⋃ m : Fin k → GreedyPair,
        ({ω : Ω | (∀ j : Action .s, j ≠ 0 → 1 ≤ openLoopN k (extMs m) ω ⟨.s, j⟩ ∧
            openLoopN k (extMs m) ω ⟨.s, j⟩ < openLoopN k (extMs m) ω ⟨.s, 0⟩) ∧
          1 ≤ openLoopN k (extMs m) ω ⟨.g, 0⟩ ∧ 1 ≤ openLoopN k (extMs m) ω ⟨.g, 1⟩} ∩
        ((⋃ a₁ : Action .s, ⋃ a₂ : Action .s,
            if a₁ ≠ a₂ then {ω | openLoopQ k (extMs m) ω ⟨.s, a₁⟩ = openLoopQ k (extMs m) ω ⟨.s, a₂⟩} else ∅) ∪
          {ω | openLoopQ k (extMs m) ω ⟨.g, 0⟩ = openLoopQ k (extMs m) ω ⟨.g, 1⟩})) := by
    intro ω ⟨hE, hnot⟩
    let m : Fin k → GreedyPair := fun t => greedyPairOf (Q_alg t.1 ω)
    have hmatch : ∀ t < k, greedyPairOf (Q_alg t ω) = extMs m t := by
      intro t ht; simp [extMs, ht, m]
    have hcoup := algState_eq_openLoop k (extMs m) ω hmatch
    have hN_eq : ∀ p, N_alg k ω p = openLoopN k (extMs m) ω p := fun p => congrArg (fun z => z.1 p) hcoup
    have hQ_eq : ∀ p, Q_alg k ω p = openLoopQ k (extMs m) ω p := fun p => congrArg (fun z => z.2 p) hcoup
    refine Set.mem_iUnion.mpr ⟨m, ?_, ?_⟩
    · simp only [Set.mem_setOf_eq]
      exact ⟨fun j hj => by simpa [hN_eq] using hE.1 j hj,
        by simpa [hN_eq] using hE.2.1, by simpa [hN_eq] using hE.2.2⟩
    · unfold NoTieAt at hnot
      push_neg at hnot
      by_cases hs : ∃ a₁ a₂ : Action .s, a₁ ≠ a₂ ∧ Q_alg k ω ⟨.s, a₁⟩ = Q_alg k ω ⟨.s, a₂⟩
      · rcases hs with ⟨a₁, a₂, hne, heq⟩
        left
        refine Set.mem_iUnion.mpr ⟨a₁, Set.mem_iUnion.mpr ⟨a₂, ?_⟩⟩
        rw [if_pos hne]
        simpa [hQ_eq] using heq
      · right
        push_neg at hs
        have hg := hnot hs
        simpa [hQ_eq] using hg
  refine measure_mono_null hsub_m (measure_iUnion_null fun m => ?_)
  let ms := extMs m
  let tildeE : Set Ω := {ω : Ω |
    (∀ j : Action .s, j ≠ 0 → 1 ≤ openLoopN k ms ω ⟨.s, j⟩ ∧
      openLoopN k ms ω ⟨.s, j⟩ < openLoopN k ms ω ⟨.s, 0⟩) ∧
    1 ≤ openLoopN k ms ω ⟨.g, 0⟩ ∧ 1 ≤ openLoopN k ms ω ⟨.g, 1⟩}
  -- Helper: show tildeE ∩ {openLoopQ p1 = openLoopQ p2} has measure 0 whenever every ω in it
  -- has some (tstar, mstar) with noiseCoeff p1 ≠ noiseCoeff p2
  have hnull_of_witness : ∀ (p₁ p₂ : SA),
      (∀ ω ∈ tildeE, ∃ tstar mstar : ℕ,
        noiseCoeff k ms tstar mstar p₁ ω ≠ noiseCoeff k ms tstar mstar p₂ ω) →
      μ (tildeE ∩ {ω | openLoopQ k ms ω p₁ = openLoopQ k ms ω p₂}) = 0 := by
    intro p₁ p₂ hwit
    have hsub : tildeE ∩ {ω | openLoopQ k ms ω p₁ = openLoopQ k ms ω p₂} ⊆
        ⋃ tstar : ℕ, ⋃ mstar : ℕ,
          {ω | noiseCoeff k ms tstar mstar p₁ ω ≠ noiseCoeff k ms tstar mstar p₂ ω ∧
            openLoopQ k ms ω p₁ = openLoopQ k ms ω p₂} := by
      rintro ω ⟨hE, heq⟩
      obtain ⟨tstar, mstar, hc⟩ := hwit ω hE
      exact Set.mem_iUnion.mpr ⟨tstar, Set.mem_iUnion.mpr ⟨mstar, hc, heq⟩⟩
    exact measure_mono_null hsub (measure_iUnion_null fun tstar =>
      measure_iUnion_null fun mstar => measure_openLoop_tie_fixed_slot_zero k ms tstar mstar p₁ p₂)
  -- Distribute intersection across the union of pairs
  rw [Set.inter_union_distrib_left]
  refine measure_union_null ?_ ?_
  · -- Class 1 & 2: pairs at state s
    rw [Set.inter_iUnion]
    refine measure_iUnion_null fun a₁ => ?_
    rw [Set.inter_iUnion]
    refine measure_iUnion_null fun a₂ => ?_
    by_cases hne : a₁ ≠ a₂
    · rw [if_pos hne]
      refine hnull_of_witness ⟨.s, a₁⟩ ⟨.s, a₂⟩ fun ω hE => ?_
      by_cases ha1 : a₁ = 0
      · subst ha1
        have ha2 : a₂ ≠ 0 := hne.symm
        obtain ⟨hN2_pos, hN2_lt⟩ := hE.1 a₂ ha2
        obtain ⟨tstar, htstar, hv2⟩ := exists_visit_of_openLoopN_pos k ms ω ⟨.s, a₂⟩ hN2_pos
        refine ⟨tstar, Nat.find hv2, ?_⟩
        -- Coeff in (s, a2) is 1 / N(s, a2); coeff in (s, 0) is <= 1 / N(s, 0) < 1 / N(s, a2)
        have hSA : rolloutSA (openLoopParamAt tstar ms ω) (ω tstar) (Nat.find hv2) = ⟨.s, a₂⟩ :=
          Nat.find_spec hv2
        have hc2 : noiseCoeff k ms tstar (Nat.find hv2) ⟨.s, a₂⟩ ω = 1 / (openLoopN k ms ω ⟨.s, a₂⟩ : ℝ) := by
          unfold noiseCoeff
          rw [if_pos htstar, dif_pos hv2, if_pos le_rfl, Nat.sub_self, pow_zero, one_mul, hSA]
          simp [hasNoiseSA, ha2]
        have hc1_le : noiseCoeff k ms tstar (Nat.find hv2) ⟨.s, 0⟩ ω ≤ 1 / (openLoopN k ms ω ⟨.s, 0⟩ : ℝ) := by
          unfold noiseCoeff
          rw [if_pos htstar]
          by_cases hv1 : visited (openLoopParamAt tstar ms ω) (ω tstar) ⟨.s, 0⟩
          · rw [dif_pos hv1]
            by_cases hle : Nat.find hv1 ≤ Nat.find hv2
            · rw [if_pos hle, hSA]
              simp only [hasNoiseSA, ha2, ↓reduceIte, mul_one]
              have hgp : gamma ^ (Nat.find hv2 - Nat.find hv1) ≤ 1 :=
                pow_le_one₀ (le_of_lt gamma_pos) (le_of_lt gamma_mem.2)
              exact div_le_div_of_nonneg_right hgp (Nat.cast_nonneg _)
            · rw [if_neg hle]; positivity
          · rw [dif_neg hv1]; positivity
        have hlt : 1 / (openLoopN k ms ω ⟨.s, 0⟩ : ℝ) < 1 / (openLoopN k ms ω ⟨.s, a₂⟩ : ℝ) := by
          exact one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (by omega)) (Nat.cast_lt.mpr hN2_lt)
        linarith
      · by_cases ha2 : a₂ = 0
        · subst ha2
          obtain ⟨hN1_pos, hN1_lt⟩ := hE.1 a₁ ha1
          obtain ⟨tstar, htstar, hv1⟩ := exists_visit_of_openLoopN_pos k ms ω ⟨.s, a₁⟩ hN1_pos
          refine ⟨tstar, Nat.find hv1, ?_⟩
          have hSA : rolloutSA (openLoopParamAt tstar ms ω) (ω tstar) (Nat.find hv1) = ⟨.s, a₁⟩ :=
            Nat.find_spec hv1
          have hc1 : noiseCoeff k ms tstar (Nat.find hv1) ⟨.s, a₁⟩ ω = 1 / (openLoopN k ms ω ⟨.s, a₁⟩ : ℝ) := by
            unfold noiseCoeff
            rw [if_pos htstar, dif_pos hv1, if_pos le_rfl, Nat.sub_self, pow_zero, one_mul, hSA]
            simp [hasNoiseSA, ha1]
          have hc2_le : noiseCoeff k ms tstar (Nat.find hv1) ⟨.s, 0⟩ ω ≤ 1 / (openLoopN k ms ω ⟨.s, 0⟩ : ℝ) := by
            unfold noiseCoeff
            rw [if_pos htstar]
            by_cases hv2 : visited (openLoopParamAt tstar ms ω) (ω tstar) ⟨.s, 0⟩
            · rw [dif_pos hv2]
              by_cases hle : Nat.find hv2 ≤ Nat.find hv1
              · rw [if_pos hle, hSA]
                simp only [hasNoiseSA, ha1, ↓reduceIte, mul_one]
                have hgp : gamma ^ (Nat.find hv1 - Nat.find hv2) ≤ 1 :=
                  pow_le_one₀ (le_of_lt gamma_pos) (le_of_lt gamma_mem.2)
                exact div_le_div_of_nonneg_right hgp (Nat.cast_nonneg _)
              · rw [if_neg hle]; positivity
            · rw [dif_neg hv2]; positivity
          have hlt : 1 / (openLoopN k ms ω ⟨.s, 0⟩ : ℝ) < 1 / (openLoopN k ms ω ⟨.s, a₁⟩ : ℝ) :=
            one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (by omega)) (Nat.cast_lt.mpr hN1_lt)
          linarith
        · -- Both a1, a2 ≠ 0 and a1 ≠ a2
          obtain ⟨hN1_pos, _⟩ := hE.1 a₁ ha1
          obtain ⟨hN2_pos, _⟩ := hE.1 a₂ ha2
          obtain ⟨tstar, htstar, hv1⟩ := exists_visit_of_openLoopN_pos k ms ω ⟨.s, a₁⟩ hN1_pos
          by_cases hv2 : visited (openLoopParamAt tstar ms ω) (ω tstar) ⟨.s, a₂⟩
          · have hneq_find : Nat.find hv1 ≠ Nat.find hv2 := by
              intro heq
              have h1 := Nat.find_spec hv1
              have h2 := Nat.find_spec hv2
              rw [heq] at h1
              have hpair : (⟨.s, a₁⟩ : SA) = ⟨.s, a₂⟩ := h1.symm.trans h2
              exact hne (by simpa using hpair)
            rcases lt_or_gt_of_ne hneq_find with hlt | hgt
            · refine ⟨tstar, Nat.find hv1, ?_⟩
              have hSA : rolloutSA (openLoopParamAt tstar ms ω) (ω tstar) (Nat.find hv1) = ⟨.s, a₁⟩ :=
                Nat.find_spec hv1
              have hc1 : noiseCoeff k ms tstar (Nat.find hv1) ⟨.s, a₁⟩ ω = 1 / (openLoopN k ms ω ⟨.s, a₁⟩ : ℝ) := by
                unfold noiseCoeff
                rw [if_pos htstar, dif_pos hv1, if_pos le_rfl, Nat.sub_self, pow_zero, one_mul, hSA]
                simp [hasNoiseSA, ha1]
              have hc2 : noiseCoeff k ms tstar (Nat.find hv1) ⟨.s, a₂⟩ ω = 0 := by
                unfold noiseCoeff
                rw [if_pos htstar, dif_pos hv2, if_neg (not_le_of_gt hlt)]
              have hpos : (0 : ℝ) < 1 / (openLoopN k ms ω ⟨.s, a₁⟩ : ℝ) := by
                have : (0 : ℝ) < (openLoopN k ms ω ⟨.s, a₁⟩ : ℝ) := Nat.cast_pos.mpr (by omega)
                positivity
              linarith
            · refine ⟨tstar, Nat.find hv2, ?_⟩
              have hSA : rolloutSA (openLoopParamAt tstar ms ω) (ω tstar) (Nat.find hv2) = ⟨.s, a₂⟩ :=
                Nat.find_spec hv2
              have hc2 : noiseCoeff k ms tstar (Nat.find hv2) ⟨.s, a₂⟩ ω = 1 / (openLoopN k ms ω ⟨.s, a₂⟩ : ℝ) := by
                unfold noiseCoeff
                rw [if_pos htstar, dif_pos hv2, if_pos le_rfl, Nat.sub_self, pow_zero, one_mul, hSA]
                simp [hasNoiseSA, ha2]
              have hc1 : noiseCoeff k ms tstar (Nat.find hv2) ⟨.s, a₁⟩ ω = 0 := by
                unfold noiseCoeff
                rw [if_pos htstar, dif_pos hv1, if_neg (not_le_of_gt hgt)]
              have hpos : (0 : ℝ) < 1 / (openLoopN k ms ω ⟨.s, a₂⟩ : ℝ) := by
                have : (0 : ℝ) < (openLoopN k ms ω ⟨.s, a₂⟩ : ℝ) := Nat.cast_pos.mpr (by omega)
                positivity
              linarith
          · refine ⟨tstar, Nat.find hv1, ?_⟩
            have hSA : rolloutSA (openLoopParamAt tstar ms ω) (ω tstar) (Nat.find hv1) = ⟨.s, a₁⟩ :=
              Nat.find_spec hv1
            have hc1 : noiseCoeff k ms tstar (Nat.find hv1) ⟨.s, a₁⟩ ω = 1 / (openLoopN k ms ω ⟨.s, a₁⟩ : ℝ) := by
              unfold noiseCoeff
              rw [if_pos htstar, dif_pos hv1, if_pos le_rfl, Nat.sub_self, pow_zero, one_mul, hSA]
              simp [hasNoiseSA, ha1]
            have hc2 : noiseCoeff k ms tstar (Nat.find hv1) ⟨.s, a₂⟩ ω = 0 := by
              unfold noiseCoeff
              rw [if_pos htstar, dif_neg hv2]
            have hpos : (0 : ℝ) < 1 / (openLoopN k ms ω ⟨.s, a₁⟩ : ℝ) := by
              have : (0 : ℝ) < (openLoopN k ms ω ⟨.s, a₁⟩ : ℝ) := Nat.cast_pos.mpr (by omega)
              positivity
            linarith
    · rw [if_neg hne, Set.inter_empty, measure_empty]
  · -- Class 3: (g, 0) vs (g, 1)
    refine hnull_of_witness ⟨.g, 0⟩ ⟨.g, 1⟩ fun ω hE => ?_
    obtain ⟨tstar, htstar, hv0⟩ := exists_visit_of_openLoopN_pos k ms ω ⟨.g, 0⟩ hE.2.1
    refine ⟨tstar, Nat.find hv0, ?_⟩
    have hSA : rolloutSA (openLoopParamAt tstar ms ω) (ω tstar) (Nat.find hv0) = ⟨.g, 0⟩ :=
      Nat.find_spec hv0
    have hc0 : noiseCoeff k ms tstar (Nat.find hv0) ⟨.g, 0⟩ ω = 1 / (openLoopN k ms ω ⟨.g, 0⟩ : ℝ) := by
      unfold noiseCoeff
      rw [if_pos htstar, dif_pos hv0, if_pos le_rfl, Nat.sub_self, pow_zero, one_mul, hSA]
      simp [hasNoiseSA]
    have hc1 : noiseCoeff k ms tstar (Nat.find hv0) ⟨.g, 1⟩ ω = 0 := by
      unfold noiseCoeff
      rw [if_pos htstar]
      by_cases hv1 : visited (openLoopParamAt tstar ms ω) (ω tstar) ⟨.g, 1⟩
      · rw [dif_pos hv1]
        -- Note (g, 1) goes immediately to perp, so after Nat.find hv1 all states are perp!
        -- Therefore Nat.find hv1 CANNOT be <= Nat.find hv0 (since at Nat.find hv0 state is g)!
        have hnotle : ¬ (Nat.find hv1 ≤ Nat.find hv0) := by
          intro hle
          have hSA1 : rolloutSA (openLoopParamAt tstar ms ω) (ω tstar) (Nat.find hv1) = ⟨.g, 1⟩ :=
            Nat.find_spec hv1
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [heq] at hSA1
            have hpair : (⟨.g, 1⟩ : SA) = ⟨.g, 0⟩ := hSA1.symm.trans hSA
            simp at hpair
          · -- At step Nat.find hv1 + 1, state is perp, and stays perp forever!
            have hperp_next : rolloutState (openLoopParamAt tstar ms ω) (ω tstar) (Nat.find hv1 + 1) = .perp := by
              have hgen : ∀ (q : SA) (u : unitInterval), q = ⟨.g, 1⟩ → stepNext q.1 q.2 u = .perp := by
                rintro _ u rfl; rfl
              exact hgen (rolloutSA (openLoopParamAt tstar ms ω) (ω tstar) (Nat.find hv1)) _ hSA1
            have hperp_all : ∀ d : ℕ,
                rolloutState (openLoopParamAt tstar ms ω) (ω tstar) (Nat.find hv1 + 1 + d) = .perp := by
              intro d
              induction d with
              | zero => simpa using hperp_next
              | succ r ih =>
                have hgen : ∀ (x : State) (u0 u1 u2 : unitInterval), x = .perp →
                    stepNext x (stepAction (openLoopParamAt tstar ms ω) x u0 u1) u2 = .perp := by
                  rintro _ u0 u1 u2 rfl; rfl
                exact hgen _ _ _ _ ih
            have hperp_at : rolloutState (openLoopParamAt tstar ms ω) (ω tstar) (Nat.find hv0) = .perp := by
              have hsub : Nat.find hv1 + 1 + (Nat.find hv0 - (Nat.find hv1 + 1)) = Nat.find hv0 := by omega
              rw [← hsub]
              exact hperp_all _
            have hg_at : rolloutState (openLoopParamAt tstar ms ω) (ω tstar) (Nat.find hv0) = .g :=
              congrArg Sigma.fst hSA
            rw [hperp_at] at hg_at
            cases hg_at
        rw [if_neg hnotle]
      · rw [dif_neg hv1]
    have hpos : (0 : ℝ) < 1 / (openLoopN k ms ω ⟨.g, 0⟩ : ℝ) := by
      have : (0 : ℝ) < (openLoopN k ms ω ⟨.g, 0⟩ : ℝ) := Nat.cast_pos.mpr hE.2.1
      positivity
    linarith

lemma measurableSet_G_notie : MeasurableSet G_notie := by
  have heq : G_notie = ⋂ k : ℕ, ⋂ _ : 1 ≤ k,
      ({ω : Ω | E_notie_cond k ω}ᶜ ∪ {ω : Ω | NoTieAt k ω}) := by
    ext ω
    simp only [G_notie, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
    exact forall_congr' fun k => forall_congr' fun _ => imp_iff_not_or
  rw [heq]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  have hmE : MeasurableSet {ω : Ω | E_notie_cond k ω} := by
    have he : {ω : Ω | E_notie_cond k ω} =
        (⋂ j : Action .s, ⋂ _ : j ≠ 0,
          ({ω | 1 ≤ N_alg k ω ⟨.s, j⟩} ∩ {ω | N_alg k ω ⟨.s, j⟩ < N_alg k ω ⟨.s, 0⟩})) ∩
        ({ω | 1 ≤ N_alg k ω ⟨.g, 0⟩} ∩ {ω | 1 ≤ N_alg k ω ⟨.g, 1⟩}) := by
      ext ω; simp [E_notie_cond]
    rw [he]
    refine (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_).inter ?_
    · exact (measurableSet_le measurable_const (measurable_N_alg k ⟨.s, j⟩)).inter
        (measurableSet_lt (measurable_N_alg k ⟨.s, j⟩) (measurable_N_alg k ⟨.s, 0⟩))
    · exact (measurableSet_le measurable_const (measurable_N_alg k ⟨.g, 0⟩)).inter
        (measurableSet_le measurable_const (measurable_N_alg k ⟨.g, 1⟩))
  have hmNT : MeasurableSet {ω : Ω | NoTieAt k ω} := by
    have hnt : {ω : Ω | NoTieAt k ω} =
        (⋂ a₁ : Action .s, ⋂ a₂ : Action .s, ⋂ _ : a₁ ≠ a₂,
          {ω | Q_alg k ω ⟨.s, a₁⟩ = Q_alg k ω ⟨.s, a₂⟩}ᶜ) ∩
        {ω | Q_alg k ω ⟨.g, 0⟩ = Q_alg k ω ⟨.g, 1⟩}ᶜ := by
      ext ω; simp [NoTieAt]
    rw [hnt]
    refine (MeasurableSet.iInter fun a₁ => MeasurableSet.iInter fun a₂ =>
        MeasurableSet.iInter fun _ => ?_).inter ?_
    · exact (measurableSet_eq_fun (measurable_Q_alg k ⟨.s, a₁⟩) (measurable_Q_alg k ⟨.s, a₂⟩)).compl
    · exact (measurableSet_eq_fun (measurable_Q_alg k ⟨.g, 0⟩) (measurable_Q_alg k ⟨.g, 1⟩)).compl
  exact hmE.compl.union hmNT

end Alg2Section

end Stage_S03b_Alg2_NoTie

-- ============================================================================
-- Stage S04_Freedman
-- ============================================================================
section Stage_S04_Freedman
open MeasureTheory Function
open scoped ENNReal

-- Section 4.1: Measurability and elementary properties of stepExp

lemma measurable_update_pair (k : ℕ) :
    Measurable (fun p : Ω × EpSpace => Function.update p.1 k p.2) := by
  refine measurable_pi_lambda _ fun t => ?_
  by_cases h : t = k
  · subst h; simp only [Function.update_self]; exact measurable_snd
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply t).comp measurable_fst

lemma measurable_update_ep (k : ℕ) (ω : Ω) :
    Measurable (fun e : EpSpace => Function.update ω k e) := by
  refine measurable_pi_lambda _ fun t => ?_
  by_cases h : t = k
  · subst h; simp only [Function.update_self]; exact measurable_id
  · simp only [Function.update_of_ne h]; exact measurable_const

lemma measurable_stepExp (k : ℕ) {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (stepExp k f) :=
  (hf.comp (measurable_update_pair k)).stronglyMeasurable.integral_prod_right'.measurable

lemma stepExp_const (k : ℕ) (c : ℝ) (ω : Ω) :
    stepExp k (fun _ => c) ω = c := by
  simp [stepExp, integral_const, measureReal_univ_eq_one]

lemma stepExp_nonneg (k : ℕ) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (ω : Ω) :
    0 ≤ stepExp k f ω :=
  integral_nonneg fun _ => hf _

lemma stepExp_neg (k : ℕ) (f : Ω → ℝ) (ω : Ω) :
    stepExp k (fun ω' => -f ω') ω = -stepExp k f ω := by
  unfold stepExp
  exact integral_neg _

lemma stepExp_const_mul (k : ℕ) (c : ℝ) (f : Ω → ℝ) (ω : Ω) :
    stepExp k (fun ω' => c * f ω') ω = c * stepExp k f ω := by
  unfold stepExp
  exact integral_const_mul c _

lemma stepExp_add (k : ℕ) {f g : Ω → ℝ} {Cf Cg : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ ω, |f ω| ≤ Cf) (hgb : ∀ ω, |g ω| ≤ Cg) (ω : Ω) :
    stepExp k (fun ω' => f ω' + g ω') ω = stepExp k f ω + stepExp k g ω := by
  unfold stepExp
  exact integral_add
    (integrable_of_bounded_measurable (hf.comp (measurable_update_ep k ω)) (fun e => hfb _))
    (integrable_of_bounded_measurable (hg.comp (measurable_update_ep k ω)) (fun e => hgb _))

lemma stepExp_mono (k : ℕ) {f g : Ω → ℝ} {Cf Cg : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ ω, |f ω| ≤ Cf) (hgb : ∀ ω, |g ω| ≤ Cg)
    (hle : ∀ ω, f ω ≤ g ω) (ω : Ω) :
    stepExp k f ω ≤ stepExp k g ω := by
  unfold stepExp
  exact integral_mono
    (integrable_of_bounded_measurable (hf.comp (measurable_update_ep k ω)) (fun e => hfb _))
    (integrable_of_bounded_measurable (hg.comp (measurable_update_ep k ω)) (fun e => hgb _))
    (fun e => hle _)

lemma abs_stepExp_le (k : ℕ) {f : Ω → ℝ} {C : ℝ}
    (hb : ∀ ω, |f ω| ≤ C) (ω : Ω) :
    |stepExp k f ω| ≤ C := by
  unfold stepExp
  calc
    |∫ e, f (Function.update ω k e) ∂μEp|
        ≤ ∫ e, |f (Function.update ω k e)| ∂μEp := abs_integral_le_integral_abs
    _ ≤ ∫ _e, C ∂μEp := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (integrable_const C) (ae_of_all _ fun e => hb _)
    _ = C := by simp [integral_const, measureReal_univ_eq_one]

lemma stepExp_of_dependsOnPrefix {k : ℕ} {f : Ω → ℝ}
    (hf : DependsOnPrefix k f) (ω : Ω) :
    stepExp k f ω = f ω := by
  unfold stepExp
  have heq : (fun e : EpSpace => f (Function.update ω k e)) = fun _ => f ω :=
    funext (dependsOnPrefix_update_self hf ω)
  rw [heq, integral_const, smul_eq_mul, measureReal_univ_eq_one, one_mul]

lemma stepExp_mul_of_dependsOnPrefix {k : ℕ} {g f : Ω → ℝ}
    (hg : DependsOnPrefix k g) (ω : Ω) :
    stepExp k (fun ω' => g ω' * f ω') ω = g ω * stepExp k f ω := by
  unfold stepExp
  have heq : (fun e : EpSpace => g (Function.update ω k e) * f (Function.update ω k e)) =
      fun e => g ω * f (Function.update ω k e) := by
    funext e; rw [dependsOnPrefix_update_self hg]
  rw [heq, integral_const_mul]

-- Section 4.2: Elementary exponential bounds for Freedman's inequality

def freedmanPhi (z : ℝ) : ℝ := Real.exp z - 1 - z

lemma freedmanPhi_nonneg (z : ℝ) : 0 ≤ freedmanPhi z := by
  unfold freedmanPhi
  linarith [Real.add_one_le_exp z]

lemma freedman_g_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (t - 2) * Real.exp t + t + 2 := by
  let g1 : ℝ → ℝ := fun x => (x - 1) * Real.exp x + 1
  have hg1_deriv : ∀ x : ℝ, HasDerivAt g1 (x * Real.exp x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have h2 := h1.mul (Real.hasDerivAt_exp x)
    have h3 := h2.add_const (1 : ℝ)
    convert h3 using 1
    ring
  have hg1_mono : MonotoneOn g1 (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hg1_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hg1_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hg1_deriv x).deriv]
    have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
    exact mul_nonneg hx0 (le_of_lt (Real.exp_pos x))
  have hg1_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ g1 x := by
    intro x hx
    have h0 := hg1_mono (Set.left_mem_Ici) (Set.mem_Ici.mpr hx) hx
    simpa [g1] using h0
  let g : ℝ → ℝ := fun x => (x - 2) * Real.exp x + x + 2
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g1 x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y - 2) 1 x := (hasDerivAt_id x).sub_const 2
    have h2 := h1.mul (Real.hasDerivAt_exp x)
    have h3 := (h2.add (hasDerivAt_id x)).add_const (2 : ℝ)
    convert h3 using 1
    simp [g1]; ring
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hg_deriv x).deriv]
    have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
    exact hg1_nn x hx0
  have h0 := hg_mono (Set.left_mem_Ici) (Set.mem_Ici.mpr ht) ht
  simpa [g] using h0

lemma exp_le_quad_of_nonpos {y : ℝ} (hy : y ≤ 0) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x => Real.exp x - 1 - x - x ^ 2 / 2
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (Real.exp x - 1 - x) x := by
    intro x
    have h1 := ((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) x x := by
      have hp := (hasDerivAt_pow 2 x).div_const 2
      convert hp using 1
      ring
    exact h1.sub h2
  have hf_mono : Monotone f := by
    refine monotone_of_deriv_nonneg (fun x => (hf_deriv x).differentiableAt) fun x => ?_
    rw [(hf_deriv x).deriv]
    linarith [Real.add_one_le_exp x]
  have h0 : f y ≤ f 0 := hf_mono hy
  simp only [f, Real.exp_zero, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div] at h0
  linarith

lemma quad_le_exp_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    1 + a + a ^ 2 / 2 ≤ Real.exp a := by
  let f : ℝ → ℝ := fun x => Real.exp x - 1 - x - x ^ 2 / 2
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (Real.exp x - 1 - x) x := by
    intro x
    have h1 := ((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) x x := by
      have hp := (hasDerivAt_pow 2 x).div_const 2
      convert hp using 1
      ring
    exact h1.sub h2
  have hf_mono : Monotone f := by
    refine monotone_of_deriv_nonneg (fun x => (hf_deriv x).differentiableAt) fun x => ?_
    rw [(hf_deriv x).deriv]
    linarith [Real.add_one_le_exp x]
  have h0 : f 0 ≤ f a := hf_mono ha
  simp only [f, Real.exp_zero, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div] at h0
  linarith

lemma exp_le_quadratic_bound {lam R x : ℝ} (hlam : 0 < lam) (hR : 0 < R) (hx : x ≤ R) :
    Real.exp (lam * x) ≤ 1 + lam * x + (freedmanPhi (lam * R) / R ^ 2) * x ^ 2 := by
  set y := lam * x
  set a := lam * R
  have ha : 0 < a := mul_pos hlam hR
  have hya : y ≤ a := mul_le_mul_of_nonneg_left hx (le_of_lt hlam)
  have hscale : (freedmanPhi a / R ^ 2) * x ^ 2 = (freedmanPhi a / a ^ 2) * y ^ 2 := by
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    have hR_ne : R ≠ 0 := ne_of_gt hR
    simp only [y, a]
    field_simp [hlam_ne, hR_ne]
  rw [hscale]
  by_cases hy0 : y ≤ 0
  · have h1 : Real.exp y ≤ 1 + y + y ^ 2 / 2 := exp_le_quad_of_nonpos hy0
    have h2 : (1 : ℝ) / 2 ≤ freedmanPhi a / a ^ 2 := by
      rw [le_div_iff₀ (pow_pos ha 2)]
      unfold freedmanPhi
      linarith [quad_le_exp_of_nonneg (le_of_lt ha)]
    have h3 : y ^ 2 / 2 ≤ (freedmanPhi a / a ^ 2) * y ^ 2 := by
      have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
      nlinarith
    linarith
  · have hypos : 0 < y := lt_of_not_ge hy0
    let q : ℝ → ℝ := fun t => freedmanPhi t / t ^ 2
    have hq_deriv : ∀ t : ℝ, 0 < t →
        HasDerivAt q (((t - 2) * Real.exp t + t + 2) / t ^ 3) t := by
      intro t ht
      have hphi : HasDerivAt freedmanPhi (Real.exp t - 1) t := by
        unfold freedmanPhi
        exact ((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)
      have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have ht2 : t ^ 2 ≠ 0 := ne_of_gt (pow_pos ht 2)
      have hd := hphi.div hsq ht2
      convert hd using 1
      have ht_ne : t ≠ 0 := ne_of_gt ht
      unfold freedmanPhi
      field_simp [ht_ne]
      ring
    have hq_mono : MonotoneOn q (Set.Ioi 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun t ht => (hq_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hq_deriv t (by simpa [interior_Ioi] using ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have htpos : 0 < t := by simpa [interior_Ioi] using ht
      rw [(hq_deriv t htpos).deriv]
      exact div_nonneg (freedman_g_nonneg (le_of_lt htpos)) (le_of_lt (pow_pos htpos 3))
    have hle : q y ≤ q a := hq_mono hypos ha hya
    have hy2 : 0 < y ^ 2 := pow_pos hypos 2
    have hmul : freedmanPhi y ≤ (freedmanPhi a / a ^ 2) * y ^ 2 := by
      have := mul_le_mul_of_nonneg_right hle (le_of_lt hy2)
      simpa [q, div_mul_cancel₀ _ (ne_of_gt hy2)] using this
    unfold freedmanPhi at hmul ⊢
    linarith

lemma phi_le_bernstein {z : ℝ} (hz0 : 0 ≤ z) (hz3 : z < 3) :
    freedmanPhi z ≤ z ^ 2 / (2 * (1 - z / 3)) := by
  have hden : 0 < 1 - z / 3 := by linarith
  rw [le_div_iff₀ (by positivity : 0 < 2 * (1 - z / 3))]
  -- Prove psi(t) = t^2 / 2 - (1 - t/3) * freedmanPhi t >= 0 using psi'(t) = g(t)/3 >= 0!
  let psi : ℝ → ℝ := fun t => t ^ 2 / 2 - (1 - t / 3) * freedmanPhi t
  have hpsi_deriv : ∀ t : ℝ, HasDerivAt psi (((t - 2) * Real.exp t + t + 2) / 3) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2
      convert this using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => 1 - x / 3) (-(1 / 3)) t := by
      have := (hasDerivAt_id t).div_const 3
      simpa using (hasDerivAt_const t (1 : ℝ)).sub this
    have h3 : HasDerivAt freedmanPhi (Real.exp t - 1) t := by
      unfold freedmanPhi
      exact ((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)
    have h4 := h1.sub (h2.mul h3)
    convert h4 using 1
    unfold freedmanPhi
    ring
  have hpsi_mono : MonotoneOn psi (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hpsi_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hpsi_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hpsi_deriv t).deriv]
    have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    exact div_nonneg (freedman_g_nonneg ht0) (by norm_num)
  have h0 := hpsi_mono Set.left_mem_Ici (Set.mem_Ici.mpr hz0) hz0
  simp only [psi, freedmanPhi, Real.exp_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div,
    sub_zero, sub_self, mul_zero] at h0
  unfold freedmanPhi
  linarith

-- Section 4.3: Lemma 4 (Freedman's Inequality on (Omega, mu))

section FreedmanProof
open Classical

lemma freedman_one_sided
    {k₀ N : ℕ} (hkN : k₀ ≤ N)
    {A : Set Ω} (hAm : MeasurableSet A)
    (hA_dep : ∀ ω₁ ω₂ : Ω, (∀ t < k₀, ω₁ t = ω₂ t) → (ω₁ ∈ A ↔ ω₂ ∈ A))
    {D : ℕ → Ω → ℝ} {R : ℝ} (hR : 0 < R)
    (hDm : ∀ t, Measurable (D t))
    (hD_dep : ∀ t, DependsOnPrefix (t + 1) (D t))
    (hDb : ∀ t ω, |D t ω| ≤ R)
    (hD0 : ∀ t ω, stepExp t (D t) ω = 0)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    μ (A ∩ {ω : Ω |
      (∃ k ∈ Finset.Icc k₀ N, u ≤ ∑ t ∈ Finset.Ico k₀ k, D t ω) ∧
      (∑ t ∈ Finset.Ico k₀ N, stepExp t (fun ω' => (D t ω') ^ 2) ω) ≤ v}) ≤
    ENNReal.ofReal (Real.exp (-(u ^ 2 / (2 * (v + R * u / 3))))) * μ A := by
  let W : ℕ → Ω → ℝ := fun t => stepExp t (fun ω' => (D t ω') ^ 2)
  have hWm : ∀ t, Measurable (W t) := fun t =>
    measurable_stepExp t ((hDm t).pow_const 2)
  have hW_dep : ∀ t, DependsOnPrefix t (W t) := fun t =>
    dependsOnPrefix_stepExp (fun ω₁ ω₂ heq => congrArg (· ^ 2) (hD_dep t ω₁ ω₂ heq))
  have hW_nn : ∀ t ω, 0 ≤ W t ω := fun t ω =>
    stepExp_nonneg t (fun _ => sq_nonneg _) ω
  have hW_le : ∀ t ω, W t ω ≤ R ^ 2 := fun t ω => by
    have habs := abs_stepExp_le t (f := fun ω' => (D t ω') ^ 2) (C := R ^ 2) (fun ω' => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 := hDb t ω'
      nlinarith [abs_nonneg (D t ω'), sq_abs (D t ω')]) ω
    exact (abs_le.mp habs).2
  let M : ℕ → Ω → ℝ := fun k ω => ∑ t ∈ Finset.Ico k₀ k, D t ω
  let V : ℕ → Ω → ℝ := fun k ω => ∑ t ∈ Finset.Ico k₀ k, W t ω
  have hMm : ∀ k, Measurable (M k) := fun k =>
    Finset.measurable_sum _ fun t _ => hDm t
  have hM_dep : ∀ k, DependsOnPrefix k (M k) := fun k ω₁ ω₂ heq => by
    refine Finset.sum_congr rfl fun t ht => ?_
    have hlt : t < k := (Finset.mem_Ico.mp ht).2
    exact hD_dep t ω₁ ω₂ fun s hs => heq s (by omega)
  let NotHit : ℕ → Ω → Prop := fun k ω => ∀ j ∈ Finset.Icc k₀ k, M j ω < u
  have hNH_meas : ∀ k, MeasurableSet {ω : Ω | NotHit k ω} := fun k => by
    have heq : {ω : Ω | NotHit k ω} = ⋂ j ∈ Finset.Icc k₀ k, {ω | M j ω < u} := by
      ext ω; simp [NotHit]
    rw [heq]
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun j _ =>
      measurableSet_lt (hMm j) measurable_const
  have hNH_dep : ∀ k ω₁ ω₂, (∀ t < k, ω₁ t = ω₂ t) → (NotHit k ω₁ ↔ NotHit k ω₂) := by
    intro k ω₁ ω₂ heq
    refine forall₂_congr fun j hj => ?_
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    rw [hM_dep j ω₁ ω₂ fun s hs => heq s (lt_of_lt_of_le hs hjk)]
  -- Choose optimal Bernstein parameter lam = u / (v + R * u / 3)
  let lam : ℝ := u / (v + R * u / 3)
  have hden_pos : 0 < v + R * u / 3 := by positivity
  have hlam : 0 < lam := div_pos hu hden_pos
  let c : ℝ := freedmanPhi (lam * R) / R ^ 2
  have hc_nn : 0 ≤ c := div_nonneg (freedmanPhi_nonneg _) (sq_nonneg R)
  -- Stopped martingale and variance sums
  let Ms : ℕ → Ω → ℝ := fun k ω => ∑ t ∈ Finset.Ico k₀ k, if NotHit t ω then D t ω else 0
  let Vs : ℕ → Ω → ℝ := fun k ω => ∑ t ∈ Finset.Ico k₀ k, if NotHit t ω then W t ω else 0
  let Z : ℕ → Ω → ℝ := fun k ω => A.indicator (fun ω' => Real.exp (lam * Ms k ω' - c * Vs k ω')) ω
  have hMs_m : ∀ k, Measurable (Ms k) := fun k =>
    Finset.measurable_sum _ fun t _ => measurable_ite_prop (hNH_meas t) (hDm t) measurable_const
  have hVs_m : ∀ k, Measurable (Vs k) := fun k =>
    Finset.measurable_sum _ fun t _ => measurable_ite_prop (hNH_meas t) (hWm t) measurable_const
  have hZm : ∀ k, Measurable (Z k) := fun k =>
    (Real.measurable_exp.comp (((measurable_const.mul (hMs_m k)).sub
      (measurable_const.mul (hVs_m k))))).indicator hAm
  have hMs_dep : ∀ k, DependsOnPrefix k (Ms k) := fun k ω₁ ω₂ heq => by
    refine Finset.sum_congr rfl fun t ht => ?_
    have htk : t < k := (Finset.mem_Ico.mp ht).2
    have hnh := hNH_dep t ω₁ ω₂ fun s hs => heq s (lt_trans hs htk)
    have hdt := hD_dep t ω₁ ω₂ fun s hs => heq s (by omega)
    simp only [hnh, hdt]
  have hVs_dep : ∀ k, DependsOnPrefix k (Vs k) := fun k ω₁ ω₂ heq => by
    refine Finset.sum_congr rfl fun t ht => ?_
    have htk : t < k := (Finset.mem_Ico.mp ht).2
    have hnh := hNH_dep t ω₁ ω₂ fun s hs => heq s (lt_trans hs htk)
    have hwt := hW_dep t ω₁ ω₂ fun s hs => heq s (lt_trans hs htk)
    simp only [hnh, hwt]
  have hZ_dep : ∀ k, k₀ ≤ k → DependsOnPrefix k (Z k) := fun k hk ω₁ ω₂ heq => by
    have hA_iff := hA_dep ω₁ ω₂ fun t ht => heq t (lt_of_lt_of_le ht hk)
    unfold Z
    by_cases h1 : ω₁ ∈ A
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hA_iff.mp h1),
        hMs_dep k ω₁ ω₂ heq, hVs_dep k ω₁ ω₂ heq]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hA_iff.mpr h1)]
  have hZ_nn : ∀ k ω, 0 ≤ Z k ω := fun k ω => by
    unfold Z
    by_cases hA : ω ∈ A
    · rw [Set.indicator_of_mem hA]; exact le_of_lt (Real.exp_pos _)
    · rw [Set.indicator_of_notMem hA]
  have hZ_bound : ∀ k ω, |Z k ω| ≤ Real.exp (lam * (k : ℝ) * R) := fun k ω => by
    rw [abs_of_nonneg (hZ_nn k ω)]
    unfold Z
    by_cases hA : ω ∈ A
    · rw [Set.indicator_of_mem hA]
      apply Real.exp_le_exp.mpr
      have hVs_nn : 0 ≤ Vs k ω := Finset.sum_nonneg fun t _ => by
        split_ifs
        · exact hW_nn t ω
        · exact le_rfl
      have hMs_le : Ms k ω ≤ (k : ℝ) * R := by
        calc
          Ms k ω ≤ ∑ t ∈ Finset.Ico k₀ k, R := by
            refine Finset.sum_le_sum fun t _ => ?_
            split_ifs
            · exact (abs_le.mp (hDb t ω)).2
            · exact le_of_lt hR
          _ = ((Finset.Ico k₀ k).card : ℝ) * R := by simp
          _ ≤ (k : ℝ) * R := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hR)
            have : (Finset.Ico k₀ k).card ≤ k := by rw [Nat.card_Ico]; omega
            exact Nat.cast_le.mpr this
      nlinarith
    · rw [Set.indicator_of_notMem hA]
      exact le_of_lt (Real.exp_pos _)
  -- Supermartingale step: for k >= k0, ∫ Z (k+1) <= ∫ Z k
  have hstep : ∀ k, k₀ ≤ k → ∫ ω, Z (k + 1) ω ∂μ ≤ ∫ ω, Z k ω ∂μ := by
    intro k hk
    let F : Ω → ℝ := fun ω => if NotHit k ω then Real.exp (lam * D k ω - c * W k ω) else 1
    have hFm : Measurable F :=
      measurable_ite_prop (hNH_meas k)
        (Real.measurable_exp.comp ((measurable_const.mul (hDm k)).sub (measurable_const.mul (hWm k))))
        measurable_const
    have hF_bound : ∀ ω, |F ω| ≤ Real.exp (lam * R) := fun ω => by
      dsimp only [F]
      split_ifs
      · rw [abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        have h1 := (abs_le.mp (hDb k ω)).2
        have h2 := hW_nn k ω
        nlinarith
      · rw [abs_one]
        exact Real.one_le_exp (by positivity)
    have hZ_eq : ∀ ω, Z (k + 1) ω = Z k ω * F ω := fun ω => by
      have hMs_step : Ms (k + 1) ω = Ms k ω + if NotHit k ω then D k ω else 0 := by
        dsimp only [Ms]
        rw [Finset.sum_Ico_succ_top hk]
      have hVs_step : Vs (k + 1) ω = Vs k ω + if NotHit k ω then W k ω else 0 := by
        dsimp only [Vs]
        rw [Finset.sum_Ico_succ_top hk]
      unfold Z
      by_cases hA : ω ∈ A
      · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA, hMs_step, hVs_step]
        dsimp only [F]
        split_ifs
        · rw [← Real.exp_add]; congr 1; ring
        · simp
      · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA, zero_mul]
    have hZF_int : Integrable (fun ω => Z k ω * F ω) μ := by
      refine integrable_of_bounded_measurable ((hZm k).mul hFm) (C := Real.exp (lam * (k : ℝ) * R) * Real.exp (lam * R)) fun ω => ?_
      rw [abs_mul]
      exact mul_le_mul (hZ_bound k ω) (hF_bound ω) (abs_nonneg _) (le_of_lt (Real.exp_pos _))
    have hrewrite : ∫ ω, Z (k + 1) ω ∂μ = ∫ ω, Z k ω * stepExp k F ω ∂μ := by
      simp_rw [hZ_eq]
      exact integral_mul_stepExp (hZ_dep k hk) hZF_int
    rw [hrewrite]
    -- Show stepExp k F ω <= 1 for every ω
    have hstepF_le : ∀ ω, stepExp k F ω ≤ 1 := by
      intro ω
      by_cases hnh : NotHit k ω
      · have hF_upd : (fun e : EpSpace => F (Function.update ω k e)) =
            fun e => Real.exp (-(c * W k ω)) * Real.exp (lam * D k (Function.update ω k e)) := by
          funext e
          have hnh' : NotHit k (Function.update ω k e) :=
            (hNH_dep k (Function.update ω k e) ω fun t ht =>
              Function.update_of_ne (ne_of_lt ht) e ω).mpr hnh
          have hW' : W k (Function.update ω k e) = W k ω :=
            dependsOnPrefix_update_self (hW_dep k) ω e
          dsimp only [F]
          rw [if_pos hnh', hW', ← Real.exp_add]
          congr 1; ring
        have hEq : stepExp k F ω =
            Real.exp (-(c * W k ω)) * stepExp k (fun ω' => Real.exp (lam * D k ω')) ω := by
          unfold stepExp
          rw [hF_upd, integral_const_mul]
        rw [hEq]
        -- Apply exp_le_quadratic_bound pointwise inside stepExp
        have hquad : stepExp k (fun ω' => Real.exp (lam * D k ω')) ω ≤
            1 + c * W k ω := by
          have hbound : stepExp k (fun ω' => Real.exp (lam * D k ω')) ω ≤
              stepExp k (fun ω' => 1 + lam * D k ω' + c * (D k ω') ^ 2) ω := by
            refine stepExp_mono k
              (f := fun ω' => Real.exp (lam * D k ω'))
              (g := fun ω' => 1 + lam * D k ω' + c * (D k ω') ^ 2)
              (Real.measurable_exp.comp (measurable_const.mul (hDm k)))
              ((measurable_const.add (measurable_const.mul (hDm k))).add
                (measurable_const.mul ((hDm k).pow_const 2)))
              (Cf := Real.exp (lam * R)) (Cg := 1 + lam * R + c * R ^ 2)
              (fun ω' => by
                rw [abs_of_pos (Real.exp_pos _)]
                exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (hDb k ω')).2 (le_of_lt hlam)))
              (fun ω' => by
                have h1 := hDb k ω'
                have hsq : (D k ω') ^ 2 ≤ R ^ 2 := by nlinarith [abs_nonneg (D k ω'), sq_abs (D k ω')]
                have h2 : |lam * D k ω'| ≤ lam * R := by
                  rw [abs_mul, abs_of_pos hlam]; exact mul_le_mul_of_nonneg_left h1 (le_of_lt hlam)
                have h3 : |c * (D k ω') ^ 2| ≤ c * R ^ 2 := by
                  rw [abs_mul, abs_of_nonneg hc_nn, abs_of_nonneg (sq_nonneg _)]
                  exact mul_le_mul_of_nonneg_left hsq hc_nn
                have := abs_add_le (1 + lam * D k ω') (c * (D k ω') ^ 2)
                have := abs_add_le (1 : ℝ) (lam * D k ω')
                rw [abs_one] at this
                linarith)
              (fun ω' => exp_le_quadratic_bound hlam hR (abs_le.mp (hDb k ω')).2) ω
          have hlin : stepExp k (fun ω' => 1 + lam * D k ω' + c * (D k ω') ^ 2) ω =
              1 + c * W k ω := by
            rw [stepExp_add k (measurable_const.add (measurable_const.mul (hDm k)))
                  (measurable_const.mul ((hDm k).pow_const 2))
                  (Cf := 1 + lam * R) (Cg := c * R ^ 2)
                  (fun ω' => by
                    have h1 := hDb k ω'
                    have h2 : |lam * D k ω'| ≤ lam * R := by
                      rw [abs_mul, abs_of_pos hlam]; exact mul_le_mul_of_nonneg_left h1 (le_of_lt hlam)
                    have := abs_add_le (1 : ℝ) (lam * D k ω')
                    rw [abs_one] at this; linarith)
                  (fun ω' => by
                    have h1 := hDb k ω'
                    have hsq : (D k ω') ^ 2 ≤ R ^ 2 := by nlinarith [abs_nonneg (D k ω'), sq_abs (D k ω')]
                    rw [abs_mul, abs_of_nonneg hc_nn, abs_of_nonneg (sq_nonneg _)]
                    exact mul_le_mul_of_nonneg_left hsq hc_nn),
                stepExp_add k measurable_const (measurable_const.mul (hDm k))
                  (Cf := 1) (Cg := lam * R)
                  (fun _ => by simp)
                  (fun ω' => by
                    rw [abs_mul, abs_of_pos hlam]
                    exact mul_le_mul_of_nonneg_left (hDb k ω') (le_of_lt hlam)),
                stepExp_const, stepExp_const_mul, stepExp_const_mul, hD0 k ω]
            simp [W]
          linarith
        have hexp : 1 + c * W k ω ≤ Real.exp (c * W k ω) := by
          linarith [Real.add_one_le_exp (c * W k ω)]
        have hmul := mul_le_mul_of_nonneg_left (le_trans hquad hexp) (le_of_lt (Real.exp_pos (-(c * W k ω))))
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      · have hF_upd : (fun e : EpSpace => F (Function.update ω k e)) = fun _ => (1 : ℝ) := by
          funext e
          have hnh' : ¬ NotHit k (Function.update ω k e) := by
            intro h
            exact hnh ((hNH_dep k (Function.update ω k e) ω fun t ht =>
              Function.update_of_ne (ne_of_lt ht) e ω).mp h)
          dsimp only [F]
          rw [if_neg hnh']
        have hEq : stepExp k F ω = 1 := by
          unfold stepExp; rw [hF_upd, integral_const, smul_eq_mul, measureReal_univ_eq_one, one_mul]
        linarith
    have hZstepF_int : Integrable (fun ω => Z k ω * stepExp k F ω) μ := by
      refine integrable_of_bounded_measurable ((hZm k).mul (measurable_stepExp k hFm))
        (C := Real.exp (lam * (k : ℝ) * R) * Real.exp (lam * R)) fun ω => ?_
      rw [abs_mul]
      exact mul_le_mul (hZ_bound k ω) (abs_stepExp_le k hF_bound ω)
        (abs_nonneg _) (le_of_lt (Real.exp_pos _))
    have hZk_int : Integrable (Z k) μ :=
      integrable_of_bounded_measurable (hZm k) (hZ_bound k)
    refine integral_mono hZstepF_int hZk_int fun ω => ?_
    calc
      Z k ω * stepExp k F ω ≤ Z k ω * 1 := mul_le_mul_of_nonneg_left (hstepF_le ω) (hZ_nn k ω)
      _ = Z k ω := mul_one _
  -- Induction from k0 to N
  have hZN_le : ∫ ω, Z N ω ∂μ ≤ ∫ ω, Z k₀ ω ∂μ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkN
    induction m with
    | zero => simp
    | succ d ih =>
      calc
        ∫ ω, Z (k₀ + d + 1) ω ∂μ ≤ ∫ ω, Z (k₀ + d) ω ∂μ := hstep (k₀ + d) (by omega)
        _ ≤ ∫ ω, Z k₀ ω ∂μ := ih (by omega)
  have hZk0_eq : ∫ ω, Z k₀ ω ∂μ = (μ A).toReal := by
    have hZ0 : Z k₀ = A.indicator (fun _ => (1 : ℝ)) := by
      funext ω
      unfold Z
      by_cases hA : ω ∈ A
      · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA]
        simp [Ms, Vs]
      · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA]
    rw [hZ0, integral_indicator_const _ hAm, smul_eq_mul, mul_one]
    rfl
  -- Lower bound on Z N on the bad event E
  let E : Set Ω := A ∩ {ω : Ω |
    (∃ k ∈ Finset.Icc k₀ N, u ≤ M k ω) ∧ V N ω ≤ v}
  have hEm : MeasurableSet E := by
    have h1 : MeasurableSet {ω : Ω | ∃ k ∈ Finset.Icc k₀ N, u ≤ M k ω} := by
      have heq : {ω : Ω | ∃ k ∈ Finset.Icc k₀ N, u ≤ M k ω} =
          ⋃ k ∈ Finset.Icc k₀ N, {ω | u ≤ M k ω} := by
        ext ω; simp
      rw [heq]
      exact MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ =>
        measurableSet_le measurable_const (hMm k)
    have h2 : MeasurableSet {ω : Ω | V N ω ≤ v} :=
      measurableSet_le (Finset.measurable_sum _ fun t _ => hWm t) measurable_const
    exact hAm.inter (h1.inter h2)
  have hZN_lb : ∀ ω ∈ E, Real.exp (lam * u - c * v) ≤ Z N ω := by
    rintro ω ⟨hA, ⟨k₁, hk₁, hMk₁⟩, hVN⟩
    have hex : ∃ k : ℕ, k₀ ≤ k ∧ u ≤ M k ω := ⟨k₁, (Finset.mem_Icc.mp hk₁).1, hMk₁⟩
    let kstar := Nat.find hex
    have hkstar_spec : k₀ ≤ kstar ∧ u ≤ M kstar ω := Nat.find_spec hex
    have hkstar_le : kstar ≤ N :=
      le_trans (Nat.find_min' hex ⟨(Finset.mem_Icc.mp hk₁).1, hMk₁⟩) (Finset.mem_Icc.mp hk₁).2
    -- For t in [k0, N), NotHit t ω holds iff t < kstar!
    have hnh_iff : ∀ t ∈ Finset.Ico k₀ N, NotHit t ω ↔ t < kstar := by
      intro t ht
      constructor
      · intro hnh
        by_contra hge
        have hle : kstar ≤ t := le_of_not_gt hge
        have hmem : kstar ∈ Finset.Icc k₀ t := Finset.mem_Icc.mpr ⟨hkstar_spec.1, hle⟩
        linarith [hnh kstar hmem, hkstar_spec.2]
      · intro hlt j hj
        have hjk : j < kstar := lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 hlt
        have hj0 : k₀ ≤ j := (Finset.mem_Icc.mp hj).1
        by_contra hge
        exact Nat.find_min hex hjk ⟨hj0, le_of_not_gt hge⟩
    have hMs_eq : Ms N ω = M kstar ω := by
      dsimp only [Ms, M]
      rw [← Finset.sum_Ico_consecutive _ hkstar_spec.1 hkstar_le]
      have hleft : ∑ t ∈ Finset.Ico k₀ kstar, (if NotHit t ω then D t ω else 0) =
          ∑ t ∈ Finset.Ico k₀ kstar, D t ω := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have htN : t ∈ Finset.Ico k₀ N := Finset.mem_Ico.mpr
          ⟨(Finset.mem_Ico.mp ht).1, lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hkstar_le⟩
        rw [if_pos ((hnh_iff t htN).mpr (Finset.mem_Ico.mp ht).2)]
      have hright : ∑ t ∈ Finset.Ico kstar N, (if NotHit t ω then D t ω else 0) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have htN : t ∈ Finset.Ico k₀ N := Finset.mem_Ico.mpr
          ⟨le_trans hkstar_spec.1 (Finset.mem_Ico.mp ht).1, (Finset.mem_Ico.mp ht).2⟩
        have hnotlt : ¬ (t < kstar) := not_lt_of_ge (Finset.mem_Ico.mp ht).1
        rw [if_neg (mt (hnh_iff t htN).mp hnotlt)]
      rw [hleft, hright, add_zero]
    have hVs_le : Vs N ω ≤ V N ω := by
      refine Finset.sum_le_sum fun t _ => ?_
      split_ifs
      · exact le_rfl
      · exact hW_nn t ω
    unfold Z
    rw [Set.indicator_of_mem hA]
    apply Real.exp_le_exp.mpr
    have h1 : lam * u ≤ lam * Ms N ω := by
      rw [hMs_eq]; exact mul_le_mul_of_nonneg_left hkstar_spec.2 (le_of_lt hlam)
    have h2 : c * Vs N ω ≤ c * v :=
      mul_le_mul_of_nonneg_left (le_trans hVs_le hVN) hc_nn
    linarith
  -- Markov's inequality
  have hmarkov : Real.exp (lam * u - c * v) * (μ E).toReal ≤ (μ A).toReal := by
    have hleft : ∫ ω, E.indicator (fun _ => Real.exp (lam * u - c * v)) ω ∂μ =
        Real.exp (lam * u - c * v) * (μ E).toReal := by
      rw [integral_indicator_const _ hEm, smul_eq_mul, mul_comm]; rfl
    rw [← hleft, ← hZk0_eq]
    refine le_trans (integral_mono
      ((integrable_const _).indicator hEm)
      (integrable_of_bounded_measurable (hZm N) (hZ_bound N)) fun ω => ?_) hZN_le
    by_cases hE : ω ∈ E
    · rw [Set.indicator_of_mem hE]; exact hZN_lb ω hE
    · rw [Set.indicator_of_notMem hE]; exact hZ_nn N ω
  -- Bernstein exponent simplification: lam * u - c * v >= u^2 / (2 * (v + R * u / 3))
  have hexp_ge : u ^ 2 / (2 * (v + R * u / 3)) ≤ lam * u - c * v := by
    have hz0 : 0 ≤ lam * R := le_of_lt (mul_pos hlam hR)
    have hz3 : lam * R < 3 := by
      dsimp only [lam]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
      linarith
    have hphi := phi_le_bernstein hz0 hz3
    have h1mz : 1 - lam * R / 3 = v / (v + R * u / 3) := by
      dsimp only [lam]
      have hdn : v + R * u / 3 ≠ 0 := ne_of_gt hden_pos
      field_simp [hdn]
      ring
    have hc_le : c * v ≤ u ^ 2 / (2 * (v + R * u / 3)) := by
      have hc1 : c ≤ (lam * R) ^ 2 / (2 * (1 - lam * R / 3)) / R ^ 2 :=
        div_le_div_of_nonneg_right hphi (sq_nonneg R)
      have hceq : (lam * R) ^ 2 / (2 * (1 - lam * R / 3)) / R ^ 2 * v =
          u ^ 2 / (2 * (v + R * u / 3)) := by
        rw [h1mz]
        dsimp only [lam]
        have hdn : v + R * u / 3 ≠ 0 := ne_of_gt hden_pos
        have hRn : R ≠ 0 := ne_of_gt hR
        have hvn : v ≠ 0 := ne_of_gt hv
        field_simp [hdn, hRn, hvn]
      calc
        c * v ≤ ((lam * R) ^ 2 / (2 * (1 - lam * R / 3)) / R ^ 2) * v :=
          mul_le_mul_of_nonneg_right hc1 (le_of_lt hv)
        _ = u ^ 2 / (2 * (v + R * u / 3)) := hceq
    have hlu : lam * u = u ^ 2 / (v + R * u / 3) := by
      dsimp only [lam]; ring
    have hhalf : u ^ 2 / (v + R * u / 3) - u ^ 2 / (2 * (v + R * u / 3)) =
        u ^ 2 / (2 * (v + R * u / 3)) := by
      have hdn : v + R * u / 3 ≠ 0 := ne_of_gt hden_pos
      field_simp [hdn]
      ring
    linarith
  -- Convert back to ENNReal
  have hreal : (μ E).toReal ≤ Real.exp (-(u ^ 2 / (2 * (v + R * u / 3)))) * (μ A).toReal := by
    have hpos : 0 < Real.exp (lam * u - c * v) := Real.exp_pos _
    have h1 : (μ E).toReal ≤ Real.exp (-(lam * u - c * v)) * (μ A).toReal := by
      rw [Real.exp_neg]
      have := (le_div_iff₀' hpos).mpr hmarkov
      simpa [div_eq_inv_mul] using this
    have h2 : Real.exp (-(lam * u - c * v)) ≤ Real.exp (-(u ^ 2 / (2 * (v + R * u / 3)))) :=
      Real.exp_le_exp.mpr (neg_le_neg hexp_ge)
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 ENNReal.toReal_nonneg)
  have hfinE : μ E ≠ ⊤ := measure_ne_top μ E
  have hfinA : μ A ≠ ⊤ := measure_ne_top μ A
  rw [← ENNReal.ofReal_toReal hfinE, ← ENNReal.ofReal_toReal hfinA,
    ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
  exact ENNReal.ofReal_le_ofReal hreal

-- Lemma 4: Two-sided Freedman's Inequality
lemma freedman_ineq
    {k₀ N : ℕ} (hkN : k₀ ≤ N)
    {A : Set Ω} (hAm : MeasurableSet A)
    (hA_dep : ∀ ω₁ ω₂ : Ω, (∀ t < k₀, ω₁ t = ω₂ t) → (ω₁ ∈ A ↔ ω₂ ∈ A))
    {D : ℕ → Ω → ℝ} {R : ℝ} (hR : 0 < R)
    (hDm : ∀ t, Measurable (D t))
    (hD_dep : ∀ t, DependsOnPrefix (t + 1) (D t))
    (hDb : ∀ t ω, |D t ω| ≤ R)
    (hD0 : ∀ t ω, stepExp t (D t) ω = 0)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    μ (A ∩ {ω : Ω |
      (∃ k ∈ Finset.Icc k₀ N, u ≤ |∑ t ∈ Finset.Ico k₀ k, D t ω|) ∧
      (∑ t ∈ Finset.Ico k₀ N, stepExp t (fun ω' => (D t ω') ^ 2) ω) ≤ v}) ≤
    ENNReal.ofReal (2 * Real.exp (-(u ^ 2 / (2 * (v + R * u / 3))))) * μ A := by
  let Epos : Set Ω := A ∩ {ω : Ω |
    (∃ k ∈ Finset.Icc k₀ N, u ≤ ∑ t ∈ Finset.Ico k₀ k, D t ω) ∧
    (∑ t ∈ Finset.Ico k₀ N, stepExp t (fun ω' => (D t ω') ^ 2) ω) ≤ v}
  let Eneg : Set Ω := A ∩ {ω : Ω |
    (∃ k ∈ Finset.Icc k₀ N, u ≤ ∑ t ∈ Finset.Ico k₀ k, (-D t ω)) ∧
    (∑ t ∈ Finset.Ico k₀ N, stepExp t (fun ω' => (-D t ω') ^ 2) ω) ≤ v}
  have hsub : A ∩ {ω : Ω |
      (∃ k ∈ Finset.Icc k₀ N, u ≤ |∑ t ∈ Finset.Ico k₀ k, D t ω|) ∧
      (∑ t ∈ Finset.Ico k₀ N, stepExp t (fun ω' => (D t ω') ^ 2) ω) ≤ v} ⊆ Epos ∪ Eneg := by
    rintro ω ⟨hA, ⟨k, hk, habs⟩, hvle⟩
    rcases le_abs.mp habs with h1 | h2
    · left; exact ⟨hA, ⟨k, hk, h1⟩, hvle⟩
    · right
      refine ⟨hA, ⟨k, hk, by simpa [Finset.sum_neg_distrib] using h2⟩, ?_⟩
      simpa using hvle
  have h1 := freedman_one_sided hkN hAm hA_dep hR hDm hD_dep hDb hD0 hu hv
  have h2 := freedman_one_sided hkN hAm hA_dep hR (fun t => (hDm t).neg)
    (fun t ω₁ ω₂ heq => congrArg Neg.neg (hD_dep t ω₁ ω₂ heq))
    (fun t ω => by simpa using hDb t ω)
    (fun t ω => by rw [stepExp_neg, hD0 t ω, neg_zero]) hu hv
  calc
    μ (A ∩ _) ≤ μ (Epos ∪ Eneg) := measure_mono hsub
    _ ≤ μ Epos + μ Eneg := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(u ^ 2 / (2 * (v + R * u / 3))))) * μ A +
        ENNReal.ofReal (Real.exp (-(u ^ 2 / (2 * (v + R * u / 3))))) * μ A := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * Real.exp (-(u ^ 2 / (2 * (v + R * u / 3))))) * μ A := by
      rw [← add_mul, ← ENNReal.ofReal_add (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)),
        ← two_mul]

end FreedmanProof

-- Section 4.4: Dyadic exponential tail sum bound

lemma rpow_two_two_fifths_ge : (5 : ℝ) / 4 ≤ (2 : ℝ) ^ ((2 : ℝ) / 5) := by
  have h5 : ((5 : ℝ) / 4) ^ (5 : ℕ) ≤ ((2 : ℝ) ^ ((2 : ℝ) / 5)) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) / 5)) 5, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hnn1 : 0 ≤ (5 : ℝ) / 4 := by norm_num
  have hnn2 : 0 ≤ (2 : ℝ) ^ ((2 : ℝ) / 5) := by positivity
  by_contra hlt
  have hgt : (2 : ℝ) ^ ((2 : ℝ) / 5) < (5 : ℝ) / 4 := lt_of_not_ge hlt
  have hpow := pow_lt_pow_left₀ hgt hnn2 (by norm_num : 5 ≠ 0)
  linarith

lemma rpow_two_two_fifths_le : (2 : ℝ) ^ ((2 : ℝ) / 5) ≤ (4 : ℝ) / 3 := by
  have h5 : ((2 : ℝ) ^ ((2 : ℝ) / 5)) ^ (5 : ℕ) ≤ ((4 : ℝ) / 3) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) / 5)) 5, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hnn1 : 0 ≤ (2 : ℝ) ^ ((2 : ℝ) / 5) := by positivity
  have hnn2 : 0 ≤ (4 : ℝ) / 3 := by norm_num
  by_contra hlt
  have hgt : (4 : ℝ) / 3 < (2 : ℝ) ^ ((2 : ℝ) / 5) := lt_of_not_ge hlt
  have hpow := pow_lt_pow_left₀ hgt hnn2 (by norm_num : 5 ≠ 0)
  linarith

lemma bernoulli_five_fourths (n : ℕ) : (1 : ℝ) + (n : ℝ) / 4 ≤ ((5 : ℝ) / 4) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [pow_succ]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith

lemma exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h1

lemma dyadic_exp_tail_le {c p : ℝ} {k₀ : ℕ}
    (hc : 0 < c) (hp : (2 : ℝ) / 5 ≤ p) (hk₀ : 1 ≤ k₀)
    (h1000 : 1000 ≤ c * (k₀ : ℝ) ^ p) :
    ∑' n : ℕ, ENNReal.ofReal (2 * Real.exp (-(c * ((2 ^ n * k₀ : ℕ) : ℝ) ^ p))) ≤
      ENNReal.ofReal (1 / (10 : ℝ) ^ 110) := by
  have hkpos : (0 : ℝ) < k₀ := Nat.cast_pos.mpr hk₀
  have hterm : ∀ n : ℕ,
      2 * Real.exp (-(c * ((2 ^ n * k₀ : ℕ) : ℝ) ^ p)) ≤
        (2 * Real.exp (-1000)) * ((1 : ℝ) / 2) ^ n := by
    intro n
    have hsplit : ((2 ^ n * k₀ : ℕ) : ℝ) ^ p = ((2 : ℝ) ^ p) ^ n * (k₀ : ℝ) ^ p := by
      push_cast
      rw [Real.mul_rpow (by positivity) (le_of_lt hkpos),
        ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ) p,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have h2p : (5 : ℝ) / 4 ≤ (2 : ℝ) ^ p :=
      le_trans rpow_two_two_fifths_ge (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)
    have hpow : (1 : ℝ) + (n : ℝ) / 4 ≤ ((2 : ℝ) ^ p) ^ n :=
      le_trans (bernoulli_five_fourths n) (pow_le_pow_left₀ (by norm_num) h2p n)
    have hexp_ge : 1000 + 250 * (n : ℝ) ≤ c * ((2 ^ n * k₀ : ℕ) : ℝ) ^ p := by
      rw [hsplit]
      have h1 : (1 + (n : ℝ) / 4) * (c * (k₀ : ℝ) ^ p) ≤
          ((2 : ℝ) ^ p) ^ n * (c * (k₀ : ℝ) ^ p) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      have h2 : (1 + (n : ℝ) / 4) * 1000 ≤ (1 + (n : ℝ) / 4) * (c * (k₀ : ℝ) ^ p) :=
        mul_le_mul_of_nonneg_left h1000 (by positivity)
      linarith
    have he1 : Real.exp (-(c * ((2 ^ n * k₀ : ℕ) : ℝ) ^ p)) ≤
        Real.exp (-1000) * (Real.exp (-250)) ^ n := by
      calc
        Real.exp (-(c * ((2 ^ n * k₀ : ℕ) : ℝ) ^ p))
            ≤ Real.exp (-(1000 + 250 * (n : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hexp_ge)
        _ = Real.exp (-1000) * Real.exp (n * (-250)) := by rw [← Real.exp_add]; congr 1; ring
        _ = Real.exp (-1000) * (Real.exp (-250)) ^ n := by rw [Real.exp_nat_mul]
    have he250 : Real.exp (-250) ≤ 1 / 2 := by
      have h250 : Real.exp (-250) = (Real.exp (-1)) ^ (250 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h250]
      calc
        (Real.exp (-1)) ^ (250 : ℕ) ≤ (1 / 2 : ℝ) ^ (250 : ℕ) :=
          pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) exp_neg_one_le_half 250
        _ ≤ 1 / 2 := by
          have : (1 / 2 : ℝ) ^ (250 : ℕ) ≤ (1 / 2 : ℝ) ^ (1 : ℕ) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
          simpa using this
    have hpow2 : (Real.exp (-250)) ^ n ≤ ((1 : ℝ) / 2) ^ n :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he250 n
    calc
      2 * Real.exp (-(c * ((2 ^ n * k₀ : ℕ) : ℝ) ^ p))
          ≤ 2 * (Real.exp (-1000) * (Real.exp (-250)) ^ n) :=
            mul_le_mul_of_nonneg_left he1 (by norm_num)
      _ ≤ 2 * (Real.exp (-1000) * ((1 : ℝ) / 2) ^ n) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow2 (le_of_lt (Real.exp_pos _))) (by norm_num)
      _ = (2 * Real.exp (-1000)) * ((1 : ℝ) / 2) ^ n := by ring
  have hsum_geo : Summable (fun n : ℕ => (2 * Real.exp (-1000)) * ((1 : ℝ) / 2) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_val : ∑' n : ℕ, (2 * Real.exp (-1000)) * ((1 : ℝ) / 2) ^ n = 4 * Real.exp (-1000) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hle_const : 4 * Real.exp (-1000) ≤ 1 / (10 : ℝ) ^ 110 := by
    have h1000_eq : Real.exp (-1000) = (Real.exp (-1)) ^ (1000 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1000_eq]
    have hpow : (Real.exp (-1)) ^ (1000 : ℕ) ≤ ((1 : ℝ) / 2) ^ (1000 : ℕ) :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) exp_neg_one_le_half 1000
    have hnum : 4 * ((1 : ℝ) / 2) ^ (1000 : ℕ) ≤ 1 / (10 : ℝ) ^ 110 := by
      have h2_10 : (10 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 10 := by norm_num
      have h2_400 : (10 : ℝ) ^ 120 ≤ (2 : ℝ) ^ 400 := by
        calc
          (10 : ℝ) ^ 120 = ((10 : ℝ) ^ 3) ^ 40 := by rw [← pow_mul]
          _ ≤ ((2 : ℝ) ^ 10) ^ 40 := pow_le_pow_left₀ (by norm_num) h2_10 40
          _ = (2 : ℝ) ^ 400 := by rw [← pow_mul]
      have h2_998 : (10 : ℝ) ^ 110 ≤ (2 : ℝ) ^ 998 := by
        have h1 : (10 : ℝ) ^ 110 ≤ (10 : ℝ) ^ 120 :=
          pow_le_pow_right₀ (by norm_num) (by norm_num)
        have h2 : (2 : ℝ) ^ 400 ≤ (2 : ℝ) ^ 998 :=
          pow_le_pow_right₀ (by norm_num) (by norm_num)
        exact le_trans (le_trans h1 h2_400) h2
      have heq4 : 4 * ((1 : ℝ) / 2) ^ (1000 : ℕ) = 1 / (2 : ℝ) ^ 998 := by
        rw [one_div, inv_pow]
        have h2p : (2 : ℝ) ^ 1000 = 4 * (2 : ℝ) ^ 998 := by
          have : (2 : ℝ) ^ 1000 = (2 : ℝ) ^ 2 * (2 : ℝ) ^ 998 := by rw [← pow_add]
          rw [this]; norm_num
        rw [h2p]
        have hne : (2 : ℝ) ^ 998 ≠ 0 := by positivity
        field_simp [hne]
      rw [heq4]
      exact one_div_le_one_div_of_le (by positivity) h2_998
    exact le_trans (mul_le_mul_of_nonneg_left hpow (by norm_num)) hnum
  calc
    ∑' n : ℕ, ENNReal.ofReal (2 * Real.exp (-(c * ((2 ^ n * k₀ : ℕ) : ℝ) ^ p)))
        ≤ ∑' n : ℕ, ENNReal.ofReal ((2 * Real.exp (-1000)) * ((1 : ℝ) / 2) ^ n) :=
          ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (hterm n)
    _ = ENNReal.ofReal (∑' n : ℕ, (2 * Real.exp (-1000)) * ((1 : ℝ) / 2) ^ n) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_geo).symm
    _ = ENNReal.ofReal (4 * Real.exp (-1000)) := by rw [hsum_val]
    _ ≤ ENNReal.ofReal (1 / (10 : ℝ) ^ 110) := ENNReal.ofReal_le_ofReal hle_const

end Stage_S04_Freedman

-- ============================================================================
-- Stage S05_Constants
-- ============================================================================
section Stage_S05_Constants
open MeasureTheory Function
open scoped ENNReal

-- Section 5.1: Acyclic Rational Constant Hierarchy (Section 5 of the proof)

def alphaW : ℝ := 2
def betaY : ℝ := 1

-- Rational 5th-power bounds for theta = 3/5
def kappa_min : ℝ := 221
def c_eps_s : ℝ := 268
def c_eps_g : ℝ := 107 / 100
def c_eps : ℝ := c_eps_s

def p_sub_min : ℝ := h_sg / (lam_hit + (K_sub + 1 : ℝ) / (2 * kappa_min))

def a11 : ℝ := h_sg * (V_star .g - r_e)
def a21_min : ℝ := p_sub_min * (Q_star_sub - q_s_star)
def a12 : ℝ := h_g_cr * (r_e - V_cr_g)
def a22 : ℝ := h_sg * (q_s_star - V_cr_s)

def delta_opt : ℝ := betaY * (K_sub : ℝ) * a21_min - alphaW * a11
def delta_cr : ℝ := alphaW * a12 - betaY * a22
def delta_cr_tilde : ℝ := delta_cr - betaY * (K_sub : ℝ) * B_max_Y_se

def c_cyc_max : ℝ := (h_sg / 2) * c_eps_g
def c_sub_max : ℝ := (mu_s / (K_sub + 1 : ℝ)) * c_eps_s
def c_X_wait : ℝ := (mu_s / 2) * c_eps_g

def b1_max : ℝ := c_cyc_max * (Q_wait_g0 - r_e)
def b2_max : ℝ := c_sub_max * (q_s_star - Q_wait_sub)
def C_wait : ℝ := (alphaW * b1_max + betaY * (K_sub : ℝ) * b2_max) / (1 - theta)

def C_opt : ℝ := 4 * C_wait / delta_opt
def C_cr : ℝ := 4 * C_wait / delta_cr_tilde
def C_se : ℝ := (2 * (K_sub : ℝ) / mu_s) * C_cr
def C_T : ℝ := C_opt + C_cr + C_se

def C_X : ℝ := 2 * (V_max_g * C_opt + c_X_wait / (1 - theta))
def c_sub_plus : ℝ := 2 * (2 * c_sub_max / (1 - theta) + C_opt + ((K_sub : ℝ) + 1) * C_cr)
def c_cyc_plus : ℝ := 2 * (2 * c_cyc_max / (1 - theta) + C_opt + C_cr)
def M_H : ℝ := alphaW * (B_max + r_e) + betaY * (K_sub : ℝ) * (B_max + q_s_star)
def H_low : ℝ := betaY * (K_sub : ℝ) * (J_max + 1) + alphaW * (r_e + B_max)
def C_B : ℝ := 2000 * c_eps
def C_p_wait : ℝ := c_cyc_max + 2 * (K_sub : ℝ) * c_sub_max
def V_H_const : ℝ := M_H ^ 2 * (C_opt + C_cr + 1 + C_p_wait / (1 - theta))

def k0 : ℕ := 10 ^ 55

-- Section 5.2: Clean rational sandwich bounds for every constant

lemma kappa_min_5th :
    kappa_min ^ (5 : ℕ) ≤ ((89 / 100 : ℝ) * h_sg / ((11 / 10 : ℝ) * mu_s)) ^ (3 : ℕ) := by
  norm_num [kappa_min, h_sg, mu_s, mu_g]

lemma c_eps_s_5th :
    (1 / ((9 / 10 : ℝ) * mu_s)) ^ (3 : ℕ) ≤ c_eps_s ^ (5 : ℕ) := by
  norm_num [c_eps_s, mu_s]

lemma c_eps_g_5th :
    (1 / ((9 / 10 : ℝ) * h_sg)) ^ (3 : ℕ) ≤ c_eps_g ^ (5 : ℕ) := by
  norm_num [c_eps_g, h_sg, mu_s, mu_g]

lemma rpow_le_of_pow_five_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ (3 : ℕ) ≤ b ^ (5 : ℕ)) : a ^ ((3 : ℝ) / 5) ≤ b := by
  have h5 : (a ^ ((3 : ℝ) / 5)) ^ (5 : ℕ) ≤ b ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast (a ^ ((3 : ℝ) / 5)) 5, ← Real.rpow_mul ha]
    have hmul : (3 : ℝ) / 5 * (5 : ℕ) = (3 : ℕ) := by norm_num
    rw [hmul, Real.rpow_natCast]
    exact h
  by_contra hlt
  have hgt : b < a ^ ((3 : ℝ) / 5) := lt_of_not_ge hlt
  linarith [pow_lt_pow_left₀ hgt hb (by norm_num : 5 ≠ 0)]

lemma le_rpow_of_pow_five_le {a b : ℝ} (ha : 0 ≤ a)
    (h : b ^ (5 : ℕ) ≤ a ^ (3 : ℕ)) : b ≤ a ^ ((3 : ℝ) / 5) := by
  have h5 : b ^ (5 : ℕ) ≤ (a ^ ((3 : ℝ) / 5)) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast (a ^ ((3 : ℝ) / 5)) 5, ← Real.rpow_mul ha]
    have hmul : (3 : ℝ) / 5 * (5 : ℕ) = (3 : ℕ) := by norm_num
    rw [hmul, Real.rpow_natCast]
    exact h
  by_contra hlt
  have hgt : a ^ ((3 : ℝ) / 5) < b := lt_of_not_ge hlt
  have hnn : 0 ≤ a ^ ((3 : ℝ) / 5) := Real.rpow_nonneg ha _
  linarith [pow_lt_pow_left₀ hgt hnn (by norm_num : 5 ≠ 0)]

lemma k0_pos : 0 < k0 := by
  unfold k0; exact pow_pos (by decide : 0 < 10) 55

lemma k0_cast_pow : (k0 : ℝ) = (10 : ℝ) ^ 55 := by
  unfold k0; rw [Nat.cast_pow, Nat.cast_ofNat]

lemma k0_cast_eq : (k0 : ℝ) = ((10 : ℝ) ^ 11) ^ (5 : ℕ) := by
  rw [k0_cast_pow, ← pow_mul]

lemma k0_rpow_one_fifth : ((k0 : ℝ) ^ ((1 : ℝ) / 5)) = (10 : ℝ) ^ 11 := by
  rw [k0_cast_eq, ← Real.rpow_natCast ((10 : ℝ) ^ 11) 5, ← Real.rpow_mul (by positivity)]
  norm_num

lemma k0_rpow_two_fifths : ((k0 : ℝ) ^ ((2 : ℝ) / 5)) = (10 : ℝ) ^ 22 := by
  rw [k0_cast_eq, ← Real.rpow_natCast ((10 : ℝ) ^ 11) 5, ← Real.rpow_mul (by positivity)]
  have hmul : ((5 : ℕ) : ℝ) * ((2 : ℝ) / 5) = (2 : ℕ) := by norm_num
  rw [hmul, Real.rpow_natCast, ← pow_mul]

lemma k0_rpow_three_fifths : ((k0 : ℝ) ^ ((3 : ℝ) / 5)) = (10 : ℝ) ^ 33 := by
  rw [k0_cast_eq, ← Real.rpow_natCast ((10 : ℝ) ^ 11) 5, ← Real.rpow_mul (by positivity)]
  have hmul : ((5 : ℕ) : ℝ) * ((3 : ℝ) / 5) = (3 : ℕ) := by norm_num
  rw [hmul, Real.rpow_natCast, ← pow_mul]

lemma k0_rpow_neg_three_fifths : ((k0 : ℝ) ^ (-theta)) = 1 / (10 : ℝ) ^ 33 := by
  rw [Real.rpow_neg (by positivity), theta, k0_rpow_three_fifths, one_div]

lemma k0_rpow_one_sub_theta : ((k0 : ℝ) ^ (1 - theta)) = (10 : ℝ) ^ 22 := by
  have h : 1 - theta = (2 : ℝ) / 5 := by norm_num [theta]
  rw [h, k0_rpow_two_fifths]

lemma p_sub_min_bounds : (937 / 1000 : ℝ) ≤ p_sub_min ∧ p_sub_min ≤ 938 / 1000 := by
  unfold p_sub_min h_sg mu_s mu_g lam_hit qProb K_sub kappa_min
  norm_num

lemma a11_bounds : (452 / 10 : ℝ) ≤ a11 ∧ a11 ≤ 453 / 10 := by
  unfold a11 h_sg mu_s mu_g r_e
  rw [V_star_g_eq]
  norm_num

lemma a21_min_bounds : (913 / 100 : ℝ) ≤ a21_min ∧ a21_min ≤ 915 / 100 := by
  unfold a21_min
  have h1 := p_sub_min_bounds
  have h2 : Q_star_sub - q_s_star = 38801 / 3980 := by
    unfold Q_star_sub r_0 gamma qProb
    rw [V_star_g_eq, q_s_star_val]; norm_num
  rw [h2]; constructor <;> linarith

lemma a12_bounds : (16164 / 10 : ℝ) ≤ a12 ∧ a12 ≤ 16165 / 10 := by
  unfold a12 h_g_cr V_cr_g
  norm_num [mu_s, mu_g, qProb, r_e, r_g, r_0, gamma]

lemma a22_bounds : (16336 / 10 : ℝ) ≤ a22 ∧ a22 ≤ 16337 / 10 := by
  unfold a22 h_sg V_cr_s
  rw [q_s_star_val]
  norm_num [mu_s, mu_g, r_0, r_g, gamma, qProb]

lemma J_max_bounds : (984 / 100 : ℝ) ≤ J_max ∧ J_max ≤ 985 / 100 := by
  unfold J_max r_0 eta gamma
  rw [V_max_g_val, q_s_star_val]
  norm_num

lemma B_min_se_val : B_min_se = 34999 / 1000 := by
  norm_num [B_min_se, r_0, eta]

lemma B_max_Y_se_val : B_max_Y_se = 39951 / 1000 := by
  unfold B_max_Y_se r_0 eta; rw [q_s_star_val]; norm_num

lemma delta_opt_bounds : (92 : ℝ) ≤ delta_opt ∧ delta_opt ≤ 93 := by
  unfold delta_opt alphaW betaY K_sub
  have h1 := a11_bounds; have h2 := a21_min_bounds
  constructor <;> norm_num at * <;> linarith

lemma delta_cr_bounds : (15991 / 10 : ℝ) ≤ delta_cr ∧ delta_cr ≤ 1600 := by
  unfold delta_cr alphaW betaY
  have h1 := a12_bounds; have h2 := a22_bounds
  constructor <;> linarith

lemma delta_cr_tilde_bounds : (800 : ℝ) ≤ delta_cr_tilde ∧ delta_cr_tilde ≤ 801 := by
  unfold delta_cr_tilde betaY K_sub
  have h1 := delta_cr_bounds; rw [B_max_Y_se_val]
  constructor <;> norm_num at * <;> linarith

lemma c_cyc_max_bounds : (534 / 1000 : ℝ) ≤ c_cyc_max ∧ c_cyc_max ≤ 54 / 100 := by
  norm_num [c_cyc_max, h_sg, mu_s, mu_g, c_eps_g]

lemma c_sub_max_bounds : (127 / 100000 : ℝ) ≤ c_sub_max ∧ c_sub_max ≤ 13 / 10000 := by
  norm_num [c_sub_max, mu_s, K_sub, c_eps_s]

lemma c_X_wait_bounds : (5 / 100000 : ℝ) ≤ c_X_wait ∧ c_X_wait ≤ 6 / 100000 := by
  norm_num [c_X_wait, mu_s, c_eps_g]

lemma b1_max_bounds : (48 / 100 : ℝ) ≤ b1_max ∧ b1_max ≤ 49 / 100 := by
  unfold b1_max Q_wait_g0 r_g r_e gamma
  have h1 := c_cyc_max_bounds
  constructor <;> norm_num at * <;> linarith

lemma b2_max_bounds : (44 / 1000 : ℝ) ≤ b2_max ∧ b2_max ≤ 46 / 1000 := by
  unfold b2_max Q_wait_sub r_0 gamma qProb r_e
  have h1 := c_sub_max_bounds
  rw [q_s_star_val]
  constructor <;> norm_num at * <;> linarith

lemma C_wait_bounds : (46 / 10 : ℝ) ≤ C_wait ∧ C_wait ≤ 48 / 10 := by
  unfold C_wait alphaW betaY K_sub theta
  have h1 := b1_max_bounds; have h2 := b2_max_bounds
  constructor <;> norm_num at * <;> linarith

lemma C_opt_bounds : (19 / 100 : ℝ) ≤ C_opt ∧ C_opt ≤ 21 / 100 := by
  unfold C_opt
  have h1 := C_wait_bounds; have h2 := delta_opt_bounds
  constructor
  · rw [le_div_iff₀ (by linarith : 0 < delta_opt)]; nlinarith
  · rw [div_le_iff₀ (by linarith : 0 < delta_opt)]; nlinarith

lemma C_cr_bounds : (22 / 1000 : ℝ) ≤ C_cr ∧ C_cr ≤ 24 / 1000 := by
  unfold C_cr
  have h1 := C_wait_bounds; have h2 := delta_cr_tilde_bounds
  constructor
  · rw [le_div_iff₀ (by linarith : 0 < delta_cr_tilde)]; nlinarith
  · rw [div_le_iff₀ (by linarith : 0 < delta_cr_tilde)]; nlinarith

lemma C_se_bounds : (8800 : ℝ) ≤ C_se ∧ C_se ≤ 9600 := by
  unfold C_se K_sub mu_s
  have h1 := C_cr_bounds
  constructor <;> norm_num at * <;> linarith

lemma C_T_bounds : (8800 : ℝ) ≤ C_T ∧ C_T ≤ 9601 := by
  unfold C_T
  have h1 := C_opt_bounds; have h2 := C_cr_bounds; have h3 := C_se_bounds
  constructor <;> linarith

lemma C_X_bounds : (19 : ℝ) ≤ C_X ∧ C_X ≤ 22 := by
  unfold C_X theta
  have h1 := C_opt_bounds; have h2 := c_X_wait_bounds
  have hv : (50 : ℝ) ≤ V_max_g ∧ V_max_g ≤ 51 := by rw [V_max_g_val]; norm_num
  have hth : (1 : ℝ) - 3 / 5 = 2 / 5 := by norm_num
  rw [hth]
  constructor <;> nlinarith

lemma c_sub_plus_bounds : (13 / 10 : ℝ) ≤ c_sub_plus ∧ c_sub_plus ≤ 15 / 10 := by
  unfold c_sub_plus theta K_sub
  have h1 := c_sub_max_bounds; have h2 := C_opt_bounds; have h3 := C_cr_bounds
  constructor <;> norm_num at * <;> linarith

lemma c_cyc_plus_bounds : (57 / 10 : ℝ) ≤ c_cyc_plus ∧ c_cyc_plus ≤ 6 := by
  unfold c_cyc_plus theta
  have h1 := c_cyc_max_bounds; have h2 := C_opt_bounds; have h3 := C_cr_bounds
  constructor <;> norm_num at * <;> linarith

lemma M_H_val : M_H = 771112 / 10 := by
  unfold M_H alphaW betaY K_sub r_e
  rw [B_max_val, q_s_star_val]
  norm_num

lemma H_low_bounds : (7227 : ℝ) ≤ H_low ∧ H_low ≤ 7228 := by
  unfold H_low alphaW betaY K_sub r_e
  rw [B_max_val]
  have h1 := J_max_bounds
  constructor <;> norm_num at * <;> linarith

lemma C_B_val : C_B = 536000 := by
  norm_num [C_B, c_eps, c_eps_s]

lemma C_p_wait_bounds : (57 / 100 : ℝ) ≤ C_p_wait ∧ C_p_wait ≤ 6 / 10 := by
  unfold C_p_wait K_sub
  have h1 := c_cyc_max_bounds; have h2 := c_sub_max_bounds
  constructor <;> norm_num at * <;> linarith

lemma V_H_const_bounds : (0 : ℝ) < V_H_const ∧ V_H_const ≤ 2 * (10 : ℝ) ^ 10 := by
  unfold V_H_const theta
  rw [M_H_val]
  have h1 := C_opt_bounds; have h2 := C_cr_bounds; have h3 := C_p_wait_bounds
  have hth : (1 : ℝ) - 3 / 5 = 2 / 5 := by norm_num
  rw [hth]
  constructor
  · have : (0 : ℝ) < C_opt + C_cr + 1 + C_p_wait / (2 / 5) := by linarith
    positivity
  · have : C_opt + C_cr + 1 + C_p_wait / (2 / 5) ≤ 3 := by linarith
    have hm : ((771112 / 10 : ℝ) ^ 2) * 3 ≤ 2 * (10 : ℝ) ^ 10 := by norm_num
    nlinarith

-- Section 5.3: Key threshold inequalities at k0 = 10^55

lemma star_Q_bound_const :
    (C_X + B_max) / ((8 / 10 : ℝ) * mu_s) / (10 : ℝ) ^ 33 ≤ 5 / 100 := by
  have hX := C_X_bounds
  rw [B_max_val]
  have hden : (8 / 10 : ℝ) * mu_s = 8 / 100000 := by norm_num [mu_s]
  rw [hden]
  have h1 : (C_X + 35001 / 10) / (8 / 100000 : ℝ) ≤ 5 * (10 : ℝ) ^ 7 := by linarith
  have h2 : 5 * (10 : ℝ) ^ 7 / (10 : ℝ) ^ 33 ≤ 5 / 100 := by norm_num
  have hdiv : (C_X + 35001 / 10) / (8 / 100000 : ℝ) / (10 : ℝ) ^ 33 ≤
      5 * (10 : ℝ) ^ 7 / (10 : ℝ) ^ 33 :=
    div_le_div_of_nonneg_right h1 (by positivity)
  exact le_trans hdiv h2

lemma star_Nj_bound_const :
    (c_sub_plus + 1) * (C_X + B_max) / ((8 / 10 : ℝ) * mu_s) / (10 : ℝ) ^ 11 ≤ 1 := by
  have hX := C_X_bounds
  have hsub := c_sub_plus_bounds
  rw [B_max_val]
  have hden : (8 / 10 : ℝ) * mu_s = 8 / 100000 := by norm_num [mu_s]
  rw [hden]
  have h1 : (c_sub_plus + 1) * (C_X + 35001 / 10) / (8 / 100000 : ℝ) ≤ 2 * (10 : ℝ) ^ 8 := by nlinarith
  have h2 : 2 * (10 : ℝ) ^ 8 / (10 : ℝ) ^ 11 ≤ 1 := by norm_num
  have hdiv := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 11)
  exact le_trans hdiv h2

lemma p_bad_ub_lt_third :
    (4 * c_eps ^ 2 + 2 * theta * C_B * (C_T + 1)) / (2 * theta - 1) *
      ((101 / 100 : ℝ) / (10 : ℝ) ^ 11) < 1 / 3 := by
  have hT := C_T_bounds
  rw [C_B_val]
  unfold c_eps c_eps_s theta
  norm_num
  linarith

lemma H_init_plus_low_le :
    726 + H_low ≤ (1 / 10 : ℝ) * C_wait * (10 : ℝ) ^ 22 := by
  have hL := H_low_bounds; have hW := C_wait_bounds
  have h10 : (10 : ℝ) ^ 5 ≤ (10 : ℝ) ^ 22 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  nlinarith

lemma one_le_005_CX :
    (1 : ℝ) ≤ (5 / 100 : ℝ) * C_X * (10 : ℝ) ^ 22 := by
  have hX := C_X_bounds
  have h10 : (10 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 22 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  nlinarith

-- Section 5.4: Coordinates, Four Regimes, Regime Counts, Bad Exploration, Invariants, tau, E_init

def X_coord (k : ℕ) (ω : Ω) : ℝ :=
  (N_alg k ω ⟨.s, 0⟩ : ℝ) * (Q_alg k ω ⟨.s, 0⟩ - q_s_star)

def Y_coord (k : ℕ) (ω : Ω) (j : Action .s) : ℝ :=
  (N_alg k ω ⟨.s, j⟩ : ℝ) * (Q_alg k ω ⟨.s, j⟩ - q_s_star)

def subActions : Finset (Action .s) := Finset.univ.erase 0

lemma card_subActions : subActions.card = K_sub := by
  decide

lemma mem_subActions_iff (j : Action .s) : j ∈ subActions ↔ j ≠ 0 := by
  simp [subActions]

def Y_sum (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ subActions, Y_coord k ω j

def W_coord (k : ℕ) (ω : Ω) : ℝ :=
  (N_alg k ω ⟨.g, 0⟩ : ℝ) * (Q_alg k ω ⟨.g, 0⟩ - r_e)

def E_coord (k : ℕ) (ω : Ω) (j : Action .s) : ℝ :=
  (N_alg k ω ⟨.s, j⟩ : ℝ) * (Q_alg k ω ⟨.s, j⟩ - Q_alg k ω ⟨.s, 0⟩)

def H_pot (k : ℕ) (ω : Ω) : ℝ :=
  alphaW * W_coord k ω - betaY * Y_sum k ω

lemma E_coord_eq_Y_sub (k : ℕ) (ω : Ω) (j : Action .s) :
    E_coord k ω j = Y_coord k ω j - (N_alg k ω ⟨.s, j⟩ : ℝ) * (Q_alg k ω ⟨.s, 0⟩ - q_s_star) := by
  unfold E_coord Y_coord
  ring

lemma delta_X_eq (t : ℕ) (ω : Ω) :
    X_coord (t + 1) ω - X_coord t ω =
      firstVisitInd (param_alg t ω) (ω t) ⟨.s, 0⟩ *
        (firstVisitReturn (param_alg t ω) (ω t) ⟨.s, 0⟩ - q_s_star) :=
  excess_update_eq t ω ⟨.s, 0⟩ q_s_star

lemma delta_Y_eq (t : ℕ) (ω : Ω) (j : Action .s) :
    Y_coord (t + 1) ω j - Y_coord t ω j =
      firstVisitInd (param_alg t ω) (ω t) ⟨.s, j⟩ *
        (firstVisitReturn (param_alg t ω) (ω t) ⟨.s, j⟩ - q_s_star) :=
  excess_update_eq t ω ⟨.s, j⟩ q_s_star

lemma delta_W_eq (t : ℕ) (ω : Ω) :
    W_coord (t + 1) ω - W_coord t ω =
      firstVisitInd (param_alg t ω) (ω t) ⟨.g, 0⟩ *
        (firstVisitReturn (param_alg t ω) (ω t) ⟨.g, 0⟩ - r_e) :=
  excess_update_eq t ω ⟨.g, 0⟩ r_e

lemma delta_E_eq (t : ℕ) (ω : Ω) (j : Action .s) :
    E_coord (t + 1) ω j - E_coord t ω j =
      firstVisitInd (param_alg t ω) (ω t) ⟨.s, j⟩ *
        (firstVisitReturn (param_alg t ω) (ω t) ⟨.s, j⟩ - Q_alg t ω ⟨.s, 0⟩) -
      (N_alg (t + 1) ω ⟨.s, j⟩ : ℝ) * (Q_alg (t + 1) ω ⟨.s, 0⟩ - Q_alg t ω ⟨.s, 0⟩) := by
  have h1 := excess_update_eq t ω ⟨.s, j⟩ (Q_alg t ω ⟨.s, 0⟩)
  unfold E_coord
  linarith

lemma delta_H_eq (t : ℕ) (ω : Ω) :
    H_pot (t + 1) ω - H_pot t ω =
      alphaW * (W_coord (t + 1) ω - W_coord t ω) -
      betaY * ∑ j ∈ subActions, (Y_coord (t + 1) ω j - Y_coord t ω j) := by
  unfold H_pot Y_sum
  rw [Finset.sum_sub_distrib]
  ring

lemma abs_delta_H_le (t : ℕ) (ω : Ω) :
    |H_pot (t + 1) ω - H_pot t ω| ≤ M_H := by
  rw [delta_H_eq, delta_W_eq]
  have hW : |firstVisitInd (param_alg t ω) (ω t) ⟨.g, 0⟩ *
      (firstVisitReturn (param_alg t ω) (ω t) ⟨.g, 0⟩ - r_e)| ≤ B_max + r_e := by
    rw [abs_mul]
    have hI : |firstVisitInd (param_alg t ω) (ω t) ⟨.g, 0⟩| ≤ 1 := by
      unfold firstVisitInd; classical split_ifs <;> norm_num
    have hR : |firstVisitReturn (param_alg t ω) (ω t) ⟨.g, 0⟩ - r_e| ≤ B_max + r_e := by
      have h1 := abs_firstVisitReturn_le (param_alg t ω) (ω t) ⟨.g, 0⟩
      have h2 := abs_sub (firstVisitReturn (param_alg t ω) (ω t) ⟨.g, 0⟩) r_e
      rw [show |r_e| = r_e by norm_num [r_e]] at h2
      linarith
    have hnn : 0 ≤ B_max + r_e := by rw [B_max_val]; norm_num [r_e]
    calc
      |firstVisitInd (param_alg t ω) (ω t) ⟨.g, 0⟩| * |firstVisitReturn (param_alg t ω) (ω t) ⟨.g, 0⟩ - r_e|
          ≤ 1 * (B_max + r_e) := mul_le_mul hI hR (abs_nonneg _) (by norm_num)
      _ = B_max + r_e := one_mul _
  have hY : |∑ j ∈ subActions, (Y_coord (t + 1) ω j - Y_coord t ω j)| ≤
      (K_sub : ℝ) * (B_max + q_s_star) := by
    calc
      |∑ j ∈ subActions, (Y_coord (t + 1) ω j - Y_coord t ω j)|
          ≤ ∑ j ∈ subActions, |Y_coord (t + 1) ω j - Y_coord t ω j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ subActions, (B_max + q_s_star) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [delta_Y_eq, abs_mul]
          have hI : |firstVisitInd (param_alg t ω) (ω t) ⟨.s, j⟩| ≤ 1 := by
            unfold firstVisitInd; classical split_ifs <;> norm_num
          have hR : |firstVisitReturn (param_alg t ω) (ω t) ⟨.s, j⟩ - q_s_star| ≤ B_max + q_s_star := by
            have h1 := abs_firstVisitReturn_le (param_alg t ω) (ω t) ⟨.s, j⟩
            have h2 := abs_sub (firstVisitReturn (param_alg t ω) (ω t) ⟨.s, j⟩) q_s_star
            rw [show |q_s_star| = q_s_star by rw [q_s_star_val]; norm_num] at h2
            linarith
          calc
            |firstVisitInd (param_alg t ω) (ω t) ⟨.s, j⟩| *
                |firstVisitReturn (param_alg t ω) (ω t) ⟨.s, j⟩ - q_s_star|
                ≤ 1 * (B_max + q_s_star) := mul_le_mul hI hR (abs_nonneg _) (by norm_num)
            _ = B_max + q_s_star := one_mul _
      _ = (K_sub : ℝ) * (B_max + q_s_star) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_subActions]
  have htri := abs_sub (alphaW * (firstVisitInd (param_alg t ω) (ω t) ⟨.g, 0⟩ *
      (firstVisitReturn (param_alg t ω) (ω t) ⟨.g, 0⟩ - r_e)))
    (betaY * ∑ j ∈ subActions, (Y_coord (t + 1) ω j - Y_coord t ω j))
  rw [abs_mul alphaW, abs_mul betaY, show |alphaW| = alphaW by norm_num [alphaW],
    show |betaY| = betaY by norm_num [betaY]] at htri
  unfold M_H
  have ha : 0 ≤ alphaW := by norm_num [alphaW]
  have hb : 0 ≤ betaY := by norm_num [betaY]
  nlinarith

-- Four exhaustive regimes (depending only on param_alg t)
def IsWait (t : ℕ) (ω : Ω) : Prop :=
  (param_alg t ω).Ms.1 = {0} ∧ (param_alg t ω).Mg.1 = {1}

def IsOpt (t : ℕ) (ω : Ω) : Prop :=
  (param_alg t ω).Ms.1 = {0} ∧ (param_alg t ω).Mg.1 = {0}

def IsCrash (t : ℕ) (ω : Ω) : Prop :=
  (∃ j₀ : Action .s, j₀ ≠ 0 ∧ (param_alg t ω).Ms.1 = {j₀}) ∧ (param_alg t ω).Mg.1 = {0}

def IsCase4 (t : ℕ) (ω : Ω) : Prop :=
  (∃ j₀ : Action .s, j₀ ≠ 0 ∧ (param_alg t ω).Ms.1 = {j₀}) ∧ (param_alg t ω).Mg.1 = {1}

lemma regimes_disjoint (t : ℕ) (ω : Ω) :
    (IsWait t ω → ¬ IsOpt t ω ∧ ¬ IsCrash t ω ∧ ¬ IsCase4 t ω) ∧
    (IsOpt t ω → ¬ IsCrash t ω ∧ ¬ IsCase4 t ω) ∧
    (IsCrash t ω → ¬ IsCase4 t ω) := by
  have h01g : ({(0 : Action .g)} : Finset (Action .g)) ≠ {1} := by decide
  have h0j : ∀ j₀ : Action .s, j₀ ≠ 0 → ({(0 : Action .s)} : Finset (Action .s)) ≠ {j₀} := by
    intro j₀ hj heq
    have : (0 : Action .s) ∈ ({j₀} : Finset (Action .s)) := heq ▸ Finset.mem_singleton_self 0
    exact hj (Finset.mem_singleton.mp this).symm
  refine ⟨fun hw => ⟨fun ho => h01g (ho.2.symm.trans hw.2),
      fun hc => h01g (hc.2.symm.trans hw.2),
      fun h4 => by rcases h4.1 with ⟨j₀, hj₀, hMs⟩; exact h0j j₀ hj₀ (hw.1.symm.trans hMs)⟩,
    fun ho => ⟨fun hc => by rcases hc.1 with ⟨j₀, hj₀, hMs⟩; exact h0j j₀ hj₀ (ho.1.symm.trans hMs),
      fun h4 => h01g (ho.2.symm.trans h4.2)⟩,
    fun hc h4 => h01g (hc.2.symm.trans h4.2)⟩

lemma regimes_exhaustive {t : ℕ} {ω : Ω}
    (hs : (param_alg t ω).Ms.1.card = 1) (hg : (param_alg t ω).Mg.1.card = 1) :
    IsWait t ω ∨ IsOpt t ω ∨ IsCrash t ω ∨ IsCase4 t ω := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hs
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hg
  have hb01 : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  by_cases ha0 : a = 0
  · subst ha0
    rcases hb01 with rfl | rfl
    · right; left; exact ⟨ha, hb⟩
    · left; exact ⟨ha, hb⟩
  · rcases hb01 with rfl | rfl
    · right; right; left; exact ⟨⟨a, ha0, ha⟩, hb⟩
    · right; right; right; exact ⟨⟨a, ha0, ha⟩, hb⟩

-- Regime counts after k0
section CountsAndStopping
open Classical

def T_opt (k : ℕ) (ω : Ω) : ℕ :=
  ∑ t ∈ Finset.Ico k0 k, if IsOpt t ω then 1 else 0

def T_cr (k : ℕ) (ω : Ω) : ℕ :=
  ∑ t ∈ Finset.Ico k0 k, if IsCrash t ω then 1 else 0

def T_se (k : ℕ) (ω : Ω) : ℕ :=
  ∑ t ∈ Finset.Ico k0 k, if IsCase4 t ω then 1 else 0

def T_nw (k : ℕ) (ω : Ω) : ℕ :=
  T_opt k ω + T_cr k ω + T_se k ω

-- Bad-exploration events on a single episode
def HasDoubleExplore (θ : PolicyParam) (e : EpSpace) : Prop :=
  ∃ m₁ m₂ : ℕ, m₁ < m₂ ∧
    rolloutState θ e m₁ ≠ .perp ∧ rolloutExplore θ e m₁ = true ∧
    rolloutState θ e m₂ ≠ .perp ∧ rolloutExplore θ e m₂ = true

def HasExploreBefore (θ : PolicyParam) (e : EpSpace) (L : ℕ) : Prop :=
  ∃ m < L, rolloutState θ e m ≠ .perp ∧ rolloutExplore θ e m = true

def HasAnyExplore (θ : PolicyParam) (e : EpSpace) : Prop :=
  ∃ m : ℕ, rolloutState θ e m ≠ .perp ∧ rolloutExplore θ e m = true

def D_dbl (t : ℕ) (ω : Ω) : ℕ :=
  if IsWait t ω ∧ HasDoubleExplore (param_alg t ω) (ω t) then 1 else 0

def B_bad (t : ℕ) (ω : Ω) : ℕ :=
  if (IsOpt t ω ∧ HasExploreBefore (param_alg t ω) (ω t) L_prefix) ∨
     ((IsCrash t ω ∨ IsCase4 t ω) ∧ HasAnyExplore (param_alg t ω) (ω t))
  then 1 else 0

-- Wait-regime J_X indicator: S_0 = s, A_0 = 0, A_1 = 0
def J_X_ind (t : ℕ) (ω : Ω) : ℝ :=
  if rolloutSA (param_alg t ω) (ω t) 0 = ⟨.s, 0⟩ ∧
     rolloutSA (param_alg t ω) (ω t) 1 = ⟨.g, 0⟩
  then 1 else 0

-- Five invariants (I1)-(I5)
def Inv1 (k : ℕ) (ω : Ω) : Prop :=
  (9 / 10 : ℝ) * mu_s * (k : ℝ) ≤ (N_alg k ω ⟨.s, 0⟩ : ℝ) ∧
  (N_state k ω .s : ℝ) ≤ (11 / 10 : ℝ) * mu_s * (k : ℝ) ∧
  (9 / 10 : ℝ) * h_sg * (k : ℝ) ≤ (N_alg k ω ⟨.g, 1⟩ : ℝ) ∧
  (N_state k ω .g : ℝ) ≤ (11 / 10 : ℝ) * h_sg * (k : ℝ)

def Inv2 (k : ℕ) (ω : Ω) : Prop :=
  (∀ j ∈ subActions, (N_alg k ω ⟨.s, j⟩ : ℝ) ≤ c_sub_plus * (k : ℝ) ^ (1 - theta)) ∧
  (N_alg k ω ⟨.g, 0⟩ : ℝ) ≤ c_cyc_plus * (k : ℝ) ^ (1 - theta)

def Inv3 (k : ℕ) (ω : Ω) : Prop :=
  (T_opt k ω : ℝ) ≤ C_opt * (k : ℝ) ^ (1 - theta) ∧
  (T_cr k ω : ℝ) ≤ C_cr * (k : ℝ) ^ (1 - theta) ∧
  (T_se k ω : ℝ) ≤ C_se * (k : ℝ) ^ (1 - theta)

def Inv4 (k : ℕ) (ω : Ω) : Prop :=
  0 < X_coord k ω ∧ X_coord k ω ≤ C_X * (k : ℝ) ^ (1 - theta)

def Inv5 (k : ℕ) (ω : Ω) : Prop :=
  (param_alg k ω).Ms.1.card = 1 ∧ (param_alg k ω).Mg.1.card = 1 ∧ W_coord k ω ≠ 0 ∧
  (k0 < k → B_bad (k - 1) ω = 0 ∧ D_dbl (k - 1) ω = 0)

def AllInv (k : ℕ) (ω : Ω) : Prop :=
  Inv1 k ω ∧ Inv2 k ω ∧ Inv3 k ω ∧ Inv4 k ω ∧ Inv5 k ω

def tau (ω : Ω) : ℕ∞ :=
  if h : ∃ k : ℕ, k0 ≤ k ∧ ¬ AllInv k ω then (Nat.find h : ℕ∞) else ⊤

-- Initial trapping box E_init = {(N_{k0}, Q_{k0}) in B(k0)}
def E_init : Set Ω :=
  {ω : Ω |
    (95 / 100 : ℝ) * mu_s * (k0 : ℝ) ≤ (N_alg k0 ω ⟨.s, 0⟩ : ℝ) ∧
    (N_alg k0 ω ⟨.s, 0⟩ : ℝ) ≤ (105 / 100 : ℝ) * mu_s * (k0 : ℝ) ∧
    (95 / 100 : ℝ) * h_sg * (k0 : ℝ) ≤ (N_alg k0 ω ⟨.g, 1⟩ : ℝ) ∧
    (N_alg k0 ω ⟨.g, 1⟩ : ℝ) ≤ (105 / 100 : ℝ) * h_sg * (k0 : ℝ) ∧
    1 ≤ N_alg k0 ω ⟨.g, 0⟩ ∧
    (N_alg k0 ω ⟨.g, 0⟩ : ℝ) ≤ (1 / 4 : ℝ) * c_cyc_plus * (k0 : ℝ) ^ (1 - theta) ∧
    (∀ j ∈ subActions, 1 ≤ N_alg k0 ω ⟨.s, j⟩ ∧
      (N_alg k0 ω ⟨.s, j⟩ : ℝ) ≤ (1 / 4 : ℝ) * c_sub_plus * (k0 : ℝ) ^ (1 - theta)) ∧
    0 < X_coord k0 ω ∧ X_coord k0 ω ≤ 1 ∧
    -(r_e + B_max) ≤ W_coord k0 ω ∧ W_coord k0 ω < 0 ∧
    (∀ j ∈ subActions, Y_coord k0 ω j < 0) ∧
    H_pot k0 ω ≤ 726}

-- Section 5.5: Exact equivalences for tau, measurability, and prefix dependence

lemma lt_tau_iff (k : ℕ) (ω : Ω) :
    (k : ℕ∞) < tau ω ↔ ∀ j ∈ Finset.Icc k0 k, AllInv j ω := by
  unfold tau
  by_cases h : ∃ n : ℕ, k0 ≤ n ∧ ¬ AllInv n ω
  · rw [dif_pos h]
    rw [Nat.cast_lt]
    constructor
    · intro hlt j hj
      have hj0 := (Finset.mem_Icc.mp hj).1
      have hjk := (Finset.mem_Icc.mp hj).2
      by_contra hnot
      exact Nat.find_min h (lt_of_le_of_lt hjk hlt) ⟨hj0, hnot⟩
    · intro hall
      by_contra hge
      have hle : Nat.find h ≤ k := le_of_not_gt hge
      have hspec := Nat.find_spec h
      exact hspec.2 (hall (Nat.find h) (Finset.mem_Icc.mpr ⟨hspec.1, hle⟩))
  · rw [dif_neg h]
    simp only [ENat.coe_lt_top, true_iff]
    intro j hj
    push_neg at h
    exact h j (Finset.mem_Icc.mp hj).1

lemma le_tau_iff (k : ℕ) (ω : Ω) :
    (k : ℕ∞) ≤ tau ω ↔ ∀ j ∈ Finset.Ico k0 k, AllInv j ω := by
  unfold tau
  by_cases h : ∃ n : ℕ, k0 ≤ n ∧ ¬ AllInv n ω
  · rw [dif_pos h, Nat.cast_le]
    constructor
    · intro hle j hj
      have hj0 := (Finset.mem_Ico.mp hj).1
      have hjk := (Finset.mem_Ico.mp hj).2
      by_contra hnot
      exact Nat.find_min h (lt_of_lt_of_le hjk hle) ⟨hj0, hnot⟩
    · intro hall
      by_contra hgt
      have hlt : Nat.find h < k := lt_of_not_ge hgt
      have hspec := Nat.find_spec h
      exact hspec.2 (hall (Nat.find h) (Finset.mem_Ico.mpr ⟨hspec.1, hlt⟩))
  · rw [dif_neg h]
    simp only [le_top, true_iff]
    intro j hj
    push_neg at h
    exact h j (Finset.mem_Ico.mp hj).1

lemma allInv_of_lt_tau {t : ℕ} {ω : Ω} (ht0 : k0 ≤ t) (ht : (t : ℕ∞) < tau ω) :
    AllInv t ω :=
  (lt_tau_iff t ω).mp ht t (Finset.mem_Icc.mpr ⟨ht0, le_rfl⟩)

lemma tau_eq_top_iff (ω : Ω) :
    tau ω = ⊤ ↔ ∀ k : ℕ, k0 ≤ k → AllInv k ω := by
  unfold tau
  by_cases h : ∃ n : ℕ, k0 ≤ n ∧ ¬ AllInv n ω
  · rw [dif_pos h]
    constructor
    · intro heq; exact absurd heq (ENat.coe_ne_top _)
    · intro hall; rcases h with ⟨n, hn, hnot⟩; exact absurd (hall n hn) hnot
  · rw [dif_neg h]
    push_neg at h
    exact ⟨fun _ => h, fun _ => rfl⟩

lemma tau_ne_top_iff (ω : Ω) :
    tau ω ≠ ⊤ ↔ ∃ k : ℕ, k0 ≤ k ∧ ¬ AllInv k ω := by
  rw [ne_eq, tau_eq_top_iff]
  push_neg
  rfl

lemma tau_spec_of_ne_top {ω : Ω} (hne : tau ω ≠ ⊤) :
    ∃ n : ℕ, tau ω = (n : ℕ∞) ∧ k0 ≤ n ∧ ¬ AllInv n ω ∧ ∀ j ∈ Finset.Ico k0 n, AllInv j ω := by
  have hex := (tau_ne_top_iff ω).mp hne
  refine ⟨Nat.find hex, ?_, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  · unfold tau; rw [dif_pos hex]
  · intro j hj
    by_contra hnot
    exact Nat.find_min hex (Finset.mem_Ico.mp hj).2 ⟨(Finset.mem_Ico.mp hj).1, hnot⟩

-- Measurability and prefix dependence of coordinates, regimes, bad exploration, tau, E_init
lemma measurable_N_state (k : ℕ) (x : State) : Measurable (fun ω => N_state k ω x) :=
  Finset.measurable_sum _ fun a _ => measurable_N_alg k ⟨x, a⟩

lemma measurable_X_coord (k : ℕ) : Measurable (X_coord k) :=
  (measurable_from_top.comp (measurable_N_alg k ⟨.s, 0⟩)).mul
    ((measurable_Q_alg k ⟨.s, 0⟩).sub measurable_const)

lemma measurable_Y_coord (k : ℕ) (j : Action .s) : Measurable (fun ω => Y_coord k ω j) :=
  (measurable_from_top.comp (measurable_N_alg k ⟨.s, j⟩)).mul
    ((measurable_Q_alg k ⟨.s, j⟩).sub measurable_const)

lemma measurable_Y_sum (k : ℕ) : Measurable (Y_sum k) :=
  Finset.measurable_sum _ fun j _ => measurable_Y_coord k j

lemma measurable_W_coord (k : ℕ) : Measurable (W_coord k) :=
  (measurable_from_top.comp (measurable_N_alg k ⟨.g, 0⟩)).mul
    ((measurable_Q_alg k ⟨.g, 0⟩).sub measurable_const)

lemma measurable_H_pot (k : ℕ) : Measurable (H_pot k) :=
  (measurable_const.mul (measurable_W_coord k)).sub (measurable_const.mul (measurable_Y_sum k))

lemma measurableSet_of_param_pred (t : ℕ) (P : PolicyParam → Prop) :
    MeasurableSet {ω : Ω | P (param_alg t ω)} :=
  measurable_param_alg t (show MeasurableSet {θ : PolicyParam | P θ} from trivial)

lemma measurableSet_IsWait (t : ℕ) : MeasurableSet {ω | IsWait t ω} :=
  measurableSet_of_param_pred t (fun θ => θ.Ms.1 = {0} ∧ θ.Mg.1 = {1})

lemma measurableSet_IsOpt (t : ℕ) : MeasurableSet {ω | IsOpt t ω} :=
  measurableSet_of_param_pred t (fun θ => θ.Ms.1 = {0} ∧ θ.Mg.1 = {0})

lemma measurableSet_IsCrash (t : ℕ) : MeasurableSet {ω | IsCrash t ω} :=
  measurableSet_of_param_pred t (fun θ => (∃ j₀ : Action .s, j₀ ≠ 0 ∧ θ.Ms.1 = {j₀}) ∧ θ.Mg.1 = {0})

lemma measurableSet_IsCase4 (t : ℕ) : MeasurableSet {ω | IsCase4 t ω} :=
  measurableSet_of_param_pred t (fun θ => (∃ j₀ : Action .s, j₀ ≠ 0 ∧ θ.Ms.1 = {j₀}) ∧ θ.Mg.1 = {1})

lemma measurable_T_opt (k : ℕ) : Measurable (T_opt k) :=
  Finset.measurable_sum _ fun t _ =>
    measurable_ite_prop (measurableSet_IsOpt t) measurable_const measurable_const

lemma measurable_T_cr (k : ℕ) : Measurable (T_cr k) :=
  Finset.measurable_sum _ fun t _ =>
    measurable_ite_prop (measurableSet_IsCrash t) measurable_const measurable_const

lemma measurable_T_se (k : ℕ) : Measurable (T_se k) :=
  Finset.measurable_sum _ fun t _ =>
    measurable_ite_prop (measurableSet_IsCase4 t) measurable_const measurable_const

lemma measurableSet_HasDoubleExplore (θ : PolicyParam) :
    MeasurableSet {e : EpSpace | HasDoubleExplore θ e} := by
  have heq : {e : EpSpace | HasDoubleExplore θ e} =
      ⋃ m₁ : ℕ, ⋃ m₂ : ℕ, ⋃ _ : m₁ < m₂,
        (((fun e => rolloutState θ e m₁) ⁻¹' {.perp})ᶜ ∩
        ((fun e => rolloutExplore θ e m₁) ⁻¹' {true})) ∩
        (((fun e => rolloutState θ e m₂) ⁻¹' {.perp})ᶜ ∩
        ((fun e => rolloutExplore θ e m₂) ⁻¹' {true})) := by
    ext e
    simp only [Set.mem_setOf_eq, HasDoubleExplore, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨m₁, m₂, hlt, h1, h2, h3, h4⟩; exact ⟨m₁, m₂, hlt, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    · rintro ⟨m₁, m₂, hlt, ⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨m₁, m₂, hlt, h1, h2, h3, h4⟩
  rw [heq]
  refine MeasurableSet.iUnion fun m₁ => MeasurableSet.iUnion fun m₂ =>
    MeasurableSet.iUnion fun _ => ?_
  exact ((measurable_rolloutState θ m₁ (MeasurableSet.singleton .perp)).compl.inter
      (measurable_rolloutExplore θ m₁ (MeasurableSet.singleton true))).inter
    ((measurable_rolloutState θ m₂ (MeasurableSet.singleton .perp)).compl.inter
      (measurable_rolloutExplore θ m₂ (MeasurableSet.singleton true)))

lemma measurableSet_HasExploreBefore (θ : PolicyParam) (L : ℕ) :
    MeasurableSet {e : EpSpace | HasExploreBefore θ e L} := by
  have heq : {e : EpSpace | HasExploreBefore θ e L} =
      ⋃ m ∈ Finset.range L,
        ((fun e => rolloutState θ e m) ⁻¹' {.perp})ᶜ ∩
        ((fun e => rolloutExplore θ e m) ⁻¹' {true}) := by
    ext e
    simp only [Set.mem_setOf_eq, HasExploreBefore, Set.mem_iUnion, Finset.mem_range,
      Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨m, hm, h1, h2⟩; exact ⟨m, hm, h1, h2⟩
    · rintro ⟨m, hm, h1, h2⟩; exact ⟨m, hm, h1, h2⟩
  rw [heq]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun m _ =>
    (measurable_rolloutState θ m (MeasurableSet.singleton .perp)).compl.inter
      (measurable_rolloutExplore θ m (MeasurableSet.singleton true))

lemma measurableSet_HasAnyExplore (θ : PolicyParam) :
    MeasurableSet {e : EpSpace | HasAnyExplore θ e} := by
  have heq : {e : EpSpace | HasAnyExplore θ e} =
      ⋃ m : ℕ,
        ((fun e => rolloutState θ e m) ⁻¹' {.perp})ᶜ ∩
        ((fun e => rolloutExplore θ e m) ⁻¹' {true}) := by
    ext e; simp [HasAnyExplore]
  rw [heq]
  exact MeasurableSet.iUnion fun m =>
    (measurable_rolloutState θ m (MeasurableSet.singleton .perp)).compl.inter
      (measurable_rolloutExplore θ m (MeasurableSet.singleton true))

lemma measurableSet_ep_pred (t : ℕ) {P : PolicyParam → EpSpace → Prop}
    (hP : ∀ θ : PolicyParam, MeasurableSet {e : EpSpace | P θ e}) :
    MeasurableSet {ω : Ω | P (param_alg t ω) (ω t)} := by
  have hfn : Measurable (fun z : PolicyParam × EpSpace => if P z.1 z.2 then (1 : ℝ) else 0) :=
    measurable_prod_of_countable_left fun θ =>
      measurable_ite_prop (hP θ) measurable_const measurable_const
  have hcomp := hfn.comp ((measurable_param_alg t).prodMk (measurable_pi_apply t))
  have heq : {ω : Ω | P (param_alg t ω) (ω t)} =
      ((fun z : PolicyParam × EpSpace => if P z.1 z.2 then (1 : ℝ) else 0) ∘
        fun ω => (param_alg t ω, ω t)) ⁻¹' {1} := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff]
    by_cases h : P (param_alg t ω) (ω t) <;> simp [h]
  rw [heq]
  exact hcomp (MeasurableSet.singleton (1 : ℝ))

lemma measurable_D_dbl (t : ℕ) : Measurable (D_dbl t) :=
  measurable_ite_prop
    ((measurableSet_IsWait t).inter (measurableSet_ep_pred t measurableSet_HasDoubleExplore))
    measurable_const measurable_const

lemma measurable_B_bad (t : ℕ) : Measurable (B_bad t) :=
  measurable_ite_prop
    (((measurableSet_IsOpt t).inter (measurableSet_ep_pred t (fun θ => measurableSet_HasExploreBefore θ L_prefix))).union
      (((measurableSet_IsCrash t).union (measurableSet_IsCase4 t)).inter
        (measurableSet_ep_pred t measurableSet_HasAnyExplore)))
    measurable_const measurable_const

lemma measurable_J_X_ind (t : ℕ) : Measurable (J_X_ind t) := by
  have hm : MeasurableSet {ω : Ω |
      rolloutSA (param_alg t ω) (ω t) 0 = ⟨.s, 0⟩ ∧
      rolloutSA (param_alg t ω) (ω t) 1 = ⟨.g, 0⟩} :=
    measurableSet_ep_pred t fun θ => by
      change MeasurableSet (((fun e => rolloutSA θ e 0) ⁻¹' {⟨.s, 0⟩}) ∩
        ((fun e => rolloutSA θ e 1) ⁻¹' {⟨.g, 0⟩}))
      exact (measurable_rolloutSA θ 0 (MeasurableSet.singleton ⟨.s, 0⟩)).inter
        (measurable_rolloutSA θ 1 (MeasurableSet.singleton ⟨.g, 0⟩))
  exact measurable_ite_prop hm measurable_const measurable_const

lemma dependsOnPrefix_D_dbl (t : ℕ) : DependsOnPrefix (t + 1) (D_dbl t) := by
  intro ω₁ ω₂ heq
  have hp := dependsOnPrefix_param_alg t ω₁ ω₂ fun s hs => heq s (Nat.lt_succ_of_lt hs)
  have ht : ω₁ t = ω₂ t := heq t (Nat.lt_succ_self t)
  unfold D_dbl
  refine if_congr ?_ rfl rfl
  simp only [IsWait, hp, ht]

lemma dependsOnPrefix_B_bad (t : ℕ) : DependsOnPrefix (t + 1) (B_bad t) := by
  intro ω₁ ω₂ heq
  have hp := dependsOnPrefix_param_alg t ω₁ ω₂ fun s hs => heq s (Nat.lt_succ_of_lt hs)
  have ht : ω₁ t = ω₂ t := heq t (Nat.lt_succ_self t)
  unfold B_bad
  refine if_congr ?_ rfl rfl
  simp only [IsOpt, IsCrash, IsCase4, hp, ht]

lemma dependsOnPrefix_J_X_ind (t : ℕ) : DependsOnPrefix (t + 1) (J_X_ind t) := by
  intro ω₁ ω₂ heq
  have hp := dependsOnPrefix_param_alg t ω₁ ω₂ fun s hs => heq s (Nat.lt_succ_of_lt hs)
  have ht : ω₁ t = ω₂ t := heq t (Nat.lt_succ_self t)
  unfold J_X_ind
  refine if_congr ?_ rfl rfl
  simp only [hp, ht]

lemma dependsOnPrefix_AllInv (k : ℕ) (ω₁ ω₂ : Ω) (heq : ∀ s < k, ω₁ s = ω₂ s) :
    AllInv k ω₁ ↔ AllInv k ω₂ := by
  have hst : algState k ω₁ = algState k ω₂ := (algState_dependsOnPrefix_and_measurable k).1 ω₁ ω₂ heq
  have hN : ∀ p, N_alg k ω₁ p = N_alg k ω₂ p := fun p => congrArg (fun z => z.1 p) hst
  have hQ : ∀ p, Q_alg k ω₁ p = Q_alg k ω₂ p := fun p => congrArg (fun z => z.2 p) hst
  have hP : param_alg k ω₁ = param_alg k ω₂ := dependsOnPrefix_param_alg k ω₁ ω₂ heq
  have hNs : ∀ x, N_state k ω₁ x = N_state k ω₂ x := fun x =>
    Finset.sum_congr rfl fun a _ => hN ⟨x, a⟩
  have hTopt : T_opt k ω₁ = T_opt k ω₂ := Finset.sum_congr rfl fun t ht => by
    have hpt := dependsOnPrefix_param_alg t ω₁ ω₂ fun s hs => heq s (lt_trans hs (Finset.mem_Ico.mp ht).2)
    exact if_congr (by simp only [IsOpt, hpt]) rfl rfl
  have hTcr : T_cr k ω₁ = T_cr k ω₂ := Finset.sum_congr rfl fun t ht => by
    have hpt := dependsOnPrefix_param_alg t ω₁ ω₂ fun s hs => heq s (lt_trans hs (Finset.mem_Ico.mp ht).2)
    exact if_congr (by simp only [IsCrash, hpt]) rfl rfl
  have hTse : T_se k ω₁ = T_se k ω₂ := Finset.sum_congr rfl fun t ht => by
    have hpt := dependsOnPrefix_param_alg t ω₁ ω₂ fun s hs => heq s (lt_trans hs (Finset.mem_Ico.mp ht).2)
    exact if_congr (by simp only [IsCase4, hpt]) rfl rfl
  have hX : X_coord k ω₁ = X_coord k ω₂ := by unfold X_coord; rw [hN, hQ]
  have hW : W_coord k ω₁ = W_coord k ω₂ := by unfold W_coord; rw [hN, hQ]
  have hBD : k0 < k → (B_bad (k - 1) ω₁ = B_bad (k - 1) ω₂ ∧ D_dbl (k - 1) ω₁ = D_dbl (k - 1) ω₂) := by
    intro hlt
    have heq' : ∀ s < (k - 1) + 1, ω₁ s = ω₂ s := fun s hs => heq s (by omega)
    exact ⟨dependsOnPrefix_B_bad (k - 1) ω₁ ω₂ heq', dependsOnPrefix_D_dbl (k - 1) ω₁ ω₂ heq'⟩
  unfold AllInv Inv1 Inv2 Inv3 Inv4 Inv5
  rw [hN, hN, hN, hNs, hNs, hTopt, hTcr, hTse, hX, hW, hP]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  · constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun j hj => by simpa [hN] using h1 j hj, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun j hj => by simpa [hN] using h1 j hj, h2⟩
  · refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    constructor
    · intro h hlt; rw [← (hBD hlt).1, ← (hBD hlt).2]; exact h hlt
    · intro h hlt; rw [(hBD hlt).1, (hBD hlt).2]; exact h hlt

lemma measurableSet_AllInv (k : ℕ) : MeasurableSet {ω : Ω | AllInv k ω} := by
  have hm1 : MeasurableSet {ω | Inv1 k ω} := by
    have hmN : ∀ p, Measurable (fun ω => (N_alg k ω p : ℝ)) := fun p =>
      measurable_from_top.comp (measurable_N_alg k p)
    have hmNs : ∀ x, Measurable (fun ω => (N_state k ω x : ℝ)) := fun x =>
      measurable_from_top.comp (measurable_N_state k x)
    have heq : {ω | Inv1 k ω} =
        ({ω | (9 / 10 : ℝ) * mu_s * (k : ℝ) ≤ (N_alg k ω ⟨.s, 0⟩ : ℝ)} ∩
          {ω | (N_state k ω .s : ℝ) ≤ (11 / 10 : ℝ) * mu_s * (k : ℝ)}) ∩
        ({ω | (9 / 10 : ℝ) * h_sg * (k : ℝ) ≤ (N_alg k ω ⟨.g, 1⟩ : ℝ)} ∩
          {ω | (N_state k ω .g : ℝ) ≤ (11 / 10 : ℝ) * h_sg * (k : ℝ)}) := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Inv1, and_assoc]
    rw [heq]
    exact ((measurableSet_le measurable_const (hmN ⟨.s, 0⟩)).inter
      (measurableSet_le (hmNs .s) measurable_const)).inter
      ((measurableSet_le measurable_const (hmN ⟨.g, 1⟩)).inter
        (measurableSet_le (hmNs .g) measurable_const))
  have hm2 : MeasurableSet {ω | Inv2 k ω} := by
    have hmN : ∀ p, Measurable (fun ω => (N_alg k ω p : ℝ)) := fun p =>
      measurable_from_top.comp (measurable_N_alg k p)
    have heq : {ω | Inv2 k ω} =
        (⋂ j ∈ subActions, {ω | (N_alg k ω ⟨.s, j⟩ : ℝ) ≤ c_sub_plus * (k : ℝ) ^ (1 - theta)}) ∩
        {ω | (N_alg k ω ⟨.g, 0⟩ : ℝ) ≤ c_cyc_plus * (k : ℝ) ^ (1 - theta)} := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Inv2]
    rw [heq]
    exact (MeasurableSet.biInter (Finset.countable_toSet _) fun j _ =>
      measurableSet_le (hmN ⟨.s, j⟩) measurable_const).inter
      (measurableSet_le (hmN ⟨.g, 0⟩) measurable_const)
  have hm3 : MeasurableSet {ω | Inv3 k ω} := by
    have heq : {ω | Inv3 k ω} =
        ({ω | (T_opt k ω : ℝ) ≤ C_opt * (k : ℝ) ^ (1 - theta)} ∩
          {ω | (T_cr k ω : ℝ) ≤ C_cr * (k : ℝ) ^ (1 - theta)}) ∩
        {ω | (T_se k ω : ℝ) ≤ C_se * (k : ℝ) ^ (1 - theta)} := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Inv3, and_assoc]
    rw [heq]
    exact ((measurableSet_le ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp (measurable_T_opt k))
        measurable_const).inter
      (measurableSet_le ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp (measurable_T_cr k))
        measurable_const)).inter
      (measurableSet_le ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp (measurable_T_se k))
        measurable_const)
  have hm4 : MeasurableSet {ω | Inv4 k ω} :=
    (measurableSet_lt measurable_const (measurable_X_coord k)).inter
      (measurableSet_le (measurable_X_coord k) measurable_const)
  have hm5 : MeasurableSet {ω | Inv5 k ω} := by
    have hp := measurableSet_of_param_pred k (fun θ => θ.Ms.1.card = 1 ∧ θ.Mg.1.card = 1)
    have hW : MeasurableSet {ω | W_coord k ω = 0}ᶜ :=
      (measurableSet_eq_fun (measurable_W_coord k) measurable_const).compl
    have hBD : MeasurableSet {ω : Ω | k0 < k → B_bad (k - 1) ω = 0 ∧ D_dbl (k - 1) ω = 0} := by
      by_cases hlt : k0 < k
      · have heq : {ω : Ω | k0 < k → B_bad (k - 1) ω = 0 ∧ D_dbl (k - 1) ω = 0} =
            (B_bad (k - 1) ⁻¹' {0}) ∩ (D_dbl (k - 1) ⁻¹' {0}) := by
          ext ω; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_singleton_iff, hlt, true_implies]
        rw [heq]
        exact (measurable_B_bad (k - 1) (MeasurableSet.singleton 0)).inter
          (measurable_D_dbl (k - 1) (MeasurableSet.singleton 0))
      · have heq : {ω : Ω | k0 < k → B_bad (k - 1) ω = 0 ∧ D_dbl (k - 1) ω = 0} = Set.univ := by
          ext ω; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]; intro h; exact absurd h hlt
        rw [heq]; exact MeasurableSet.univ
    have heq : {ω | Inv5 k ω} = {ω | (param_alg k ω).Ms.1.card = 1 ∧ (param_alg k ω).Mg.1.card = 1} ∩
        ({ω | W_coord k ω = 0}ᶜ ∩ {ω | k0 < k → B_bad (k - 1) ω = 0 ∧ D_dbl (k - 1) ω = 0}) := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff, Inv5, and_assoc]
    rw [heq]
    exact hp.inter (hW.inter hBD)
  exact hm1.inter (hm2.inter (hm3.inter (hm4.inter hm5)))

lemma measurableSet_lt_tau (k : ℕ) : MeasurableSet {ω : Ω | (k : ℕ∞) < tau ω} := by
  have heq : {ω : Ω | (k : ℕ∞) < tau ω} = ⋂ j ∈ Finset.Icc k0 k, {ω | AllInv j ω} := by
    ext ω; simp [lt_tau_iff]
  rw [heq]
  exact MeasurableSet.biInter (Finset.countable_toSet _) fun j _ => measurableSet_AllInv j

lemma dependsOnPrefix_lt_tau (k : ℕ) (ω₁ ω₂ : Ω) (heq : ∀ s < k, ω₁ s = ω₂ s) :
    (k : ℕ∞) < tau ω₁ ↔ (k : ℕ∞) < tau ω₂ := by
  rw [lt_tau_iff, lt_tau_iff]
  refine forall₂_congr fun j hj => ?_
  exact dependsOnPrefix_AllInv j ω₁ ω₂ fun s hs => heq s (lt_of_lt_of_le hs (Finset.mem_Icc.mp hj).2)

lemma measurableSet_E_init : MeasurableSet E_init := by
  have hmN : ∀ p, Measurable (fun ω => (N_alg k0 ω p : ℝ)) := fun p =>
    measurable_from_top.comp (measurable_N_alg k0 p)
  have h1 : MeasurableSet {ω | (95 / 100 : ℝ) * mu_s * (k0 : ℝ) ≤ (N_alg k0 ω ⟨.s, 0⟩ : ℝ) ∧
      (N_alg k0 ω ⟨.s, 0⟩ : ℝ) ≤ (105 / 100 : ℝ) * mu_s * (k0 : ℝ)} :=
    (measurableSet_le measurable_const (hmN ⟨.s, 0⟩)).inter
      (measurableSet_le (hmN ⟨.s, 0⟩) measurable_const)
  have h2 : MeasurableSet {ω | (95 / 100 : ℝ) * h_sg * (k0 : ℝ) ≤ (N_alg k0 ω ⟨.g, 1⟩ : ℝ) ∧
      (N_alg k0 ω ⟨.g, 1⟩ : ℝ) ≤ (105 / 100 : ℝ) * h_sg * (k0 : ℝ)} :=
    (measurableSet_le measurable_const (hmN ⟨.g, 1⟩)).inter
      (measurableSet_le (hmN ⟨.g, 1⟩) measurable_const)
  have h3 : MeasurableSet {ω | 1 ≤ N_alg k0 ω ⟨.g, 0⟩ ∧
      (N_alg k0 ω ⟨.g, 0⟩ : ℝ) ≤ (1 / 4 : ℝ) * c_cyc_plus * (k0 : ℝ) ^ (1 - theta)} :=
    (measurableSet_le measurable_const (measurable_N_alg k0 ⟨.g, 0⟩)).inter
      (measurableSet_le (hmN ⟨.g, 0⟩) measurable_const)
  have h4 : MeasurableSet {ω | ∀ j ∈ subActions, 1 ≤ N_alg k0 ω ⟨.s, j⟩ ∧
      (N_alg k0 ω ⟨.s, j⟩ : ℝ) ≤ (1 / 4 : ℝ) * c_sub_plus * (k0 : ℝ) ^ (1 - theta)} := by
    have heq : {ω | ∀ j ∈ subActions, 1 ≤ N_alg k0 ω ⟨.s, j⟩ ∧
        (N_alg k0 ω ⟨.s, j⟩ : ℝ) ≤ (1 / 4 : ℝ) * c_sub_plus * (k0 : ℝ) ^ (1 - theta)} =
        ⋂ j ∈ subActions,
          ({ω | 1 ≤ N_alg k0 ω ⟨.s, j⟩} ∩
            {ω | (N_alg k0 ω ⟨.s, j⟩ : ℝ) ≤ (1 / 4 : ℝ) * c_sub_plus * (k0 : ℝ) ^ (1 - theta)}) := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff]
    rw [heq]
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun j _ =>
      (measurableSet_le measurable_const (measurable_N_alg k0 ⟨.s, j⟩)).inter
        (measurableSet_le (hmN ⟨.s, j⟩) measurable_const)
  have h5 : MeasurableSet {ω | 0 < X_coord k0 ω ∧ X_coord k0 ω ≤ 1} :=
    (measurableSet_lt measurable_const (measurable_X_coord k0)).inter
      (measurableSet_le (measurable_X_coord k0) measurable_const)
  have h6 : MeasurableSet {ω | -(r_e + B_max) ≤ W_coord k0 ω ∧ W_coord k0 ω < 0} :=
    (measurableSet_le measurable_const (measurable_W_coord k0)).inter
      (measurableSet_lt (measurable_W_coord k0) measurable_const)
  have h7 : MeasurableSet {ω | ∀ j ∈ subActions, Y_coord k0 ω j < 0} := by
    have heq : {ω | ∀ j ∈ subActions, Y_coord k0 ω j < 0} =
        ⋂ j ∈ subActions, {ω | Y_coord k0 ω j < 0} := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rw [heq]
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun j _ =>
      measurableSet_lt (measurable_Y_coord k0 j) measurable_const
  have h8 : MeasurableSet {ω | H_pot k0 ω ≤ 726} :=
    measurableSet_le (measurable_H_pot k0) measurable_const
  have hall := h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))
  have heq : E_init =
      {ω | (95 / 100 : ℝ) * mu_s * (k0 : ℝ) ≤ (N_alg k0 ω ⟨.s, 0⟩ : ℝ) ∧
        (N_alg k0 ω ⟨.s, 0⟩ : ℝ) ≤ (105 / 100 : ℝ) * mu_s * (k0 : ℝ)} ∩
      ({ω | (95 / 100 : ℝ) * h_sg * (k0 : ℝ) ≤ (N_alg k0 ω ⟨.g, 1⟩ : ℝ) ∧
        (N_alg k0 ω ⟨.g, 1⟩ : ℝ) ≤ (105 / 100 : ℝ) * h_sg * (k0 : ℝ)} ∩
      ({ω | 1 ≤ N_alg k0 ω ⟨.g, 0⟩ ∧
        (N_alg k0 ω ⟨.g, 0⟩ : ℝ) ≤ (1 / 4 : ℝ) * c_cyc_plus * (k0 : ℝ) ^ (1 - theta)} ∩
      ({ω | ∀ j ∈ subActions, 1 ≤ N_alg k0 ω ⟨.s, j⟩ ∧
        (N_alg k0 ω ⟨.s, j⟩ : ℝ) ≤ (1 / 4 : ℝ) * c_sub_plus * (k0 : ℝ) ^ (1 - theta)} ∩
      ({ω | 0 < X_coord k0 ω ∧ X_coord k0 ω ≤ 1} ∩
      ({ω | -(r_e + B_max) ≤ W_coord k0 ω ∧ W_coord k0 ω < 0} ∩
      ({ω | ∀ j ∈ subActions, Y_coord k0 ω j < 0} ∩
      {ω | H_pot k0 ω ≤ 726})))))) := by
    ext ω; simp only [E_init, Set.mem_setOf_eq, Set.mem_inter_iff, and_assoc]
  rw [heq]; exact hall

lemma dependsOnPrefix_E_init (ω₁ ω₂ : Ω) (heq : ∀ s < k0, ω₁ s = ω₂ s) :
    ω₁ ∈ E_init ↔ ω₂ ∈ E_init := by
  have hst := (algState_dependsOnPrefix_and_measurable k0).1 ω₁ ω₂ heq
  have hN : ∀ p, N_alg k0 ω₁ p = N_alg k0 ω₂ p := fun p => congrArg (fun z => z.1 p) hst
  have hQ : ∀ p, Q_alg k0 ω₁ p = Q_alg k0 ω₂ p := fun p => congrArg (fun z => z.2 p) hst
  have hX : X_coord k0 ω₁ = X_coord k0 ω₂ := by unfold X_coord; rw [hN, hQ]
  have hW : W_coord k0 ω₁ = W_coord k0 ω₂ := by unfold W_coord; rw [hN, hQ]
  have hY : ∀ j, Y_coord k0 ω₁ j = Y_coord k0 ω₂ j := fun j => by unfold Y_coord; rw [hN, hQ]
  have hYsum : Y_sum k0 ω₁ = Y_sum k0 ω₂ := Finset.sum_congr rfl fun j _ => hY j
  have hH : H_pot k0 ω₁ = H_pot k0 ω₂ := by unfold H_pot; rw [hW, hYsum]
  simp only [E_init, Set.mem_setOf_eq, hN, hX, hW, hY, hH]

-- Section 5.6: E_init implies tau > k0, and (*) bounds on [k0, tau]

lemma N_state_s_eq (k : ℕ) (ω : Ω) :
    N_state k ω .s = N_alg k ω ⟨.s, 0⟩ + ∑ j ∈ subActions, N_alg k ω ⟨.s, j⟩ := by
  unfold N_state stateCount subActions
  exact (Finset.add_sum_erase Finset.univ (fun a : Action .s => N_alg k ω ⟨.s, a⟩) (Finset.mem_univ 0)).symm

lemma N_state_g_eq (k : ℕ) (ω : Ω) :
    N_state k ω .g = N_alg k ω ⟨.g, 0⟩ + N_alg k ω ⟨.g, 1⟩ := by
  unfold N_state stateCount
  rw [Fin.sum_univ_two]

lemma k0_lt_tau_of_E_init {ω : Ω} (hE : ω ∈ E_init) : (k0 : ℕ∞) < tau ω := by
  rw [lt_tau_iff]
  intro j hj
  have hjk : j = k0 := le_antisymm (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hj).1
  subst hjk
  rcases hE with ⟨hs0_lb, hs0_ub, hg1_lb, hg1_ub, hg0_pos, hg0_ub, hsj, hX_pos, hX_ub, hW_lb, hW_neg, hY_neg, _⟩
  have hk25 : ((k0 : ℝ) ^ (1 - theta)) = (10 : ℝ) ^ 22 := k0_rpow_one_sub_theta
  have hk_val : (k0 : ℝ) = (10 : ℝ) ^ 55 := k0_cast_pow
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Inv1
    refine ⟨by linarith, ?_, by linarith, ?_⟩
    · rw [N_state_s_eq, Nat.cast_add, Nat.cast_sum]
      have hsum : ∑ j ∈ subActions, (N_alg k0 ω ⟨.s, j⟩ : ℝ) ≤
          (K_sub : ℝ) * ((1 / 4 : ℝ) * c_sub_plus * (10 : ℝ) ^ 22) := by
        calc
          ∑ j ∈ subActions, (N_alg k0 ω ⟨.s, j⟩ : ℝ)
              ≤ ∑ _j ∈ subActions, ((1 / 4 : ℝ) * c_sub_plus * (10 : ℝ) ^ 22) :=
                Finset.sum_le_sum fun j hj => by simpa [hk25] using (hsj j hj).2
          _ = (K_sub : ℝ) * ((1 / 4 : ℝ) * c_sub_plus * (10 : ℝ) ^ 22) := by
                rw [Finset.sum_const, nsmul_eq_mul, card_subActions]
      have hsub := c_sub_plus_bounds
      have htiny : (K_sub : ℝ) * ((1 / 4 : ℝ) * c_sub_plus * (10 : ℝ) ^ 22) ≤
          (5 / 100 : ℝ) * mu_s * (k0 : ℝ) := by
        rw [hk_val]; unfold K_sub mu_s
        have h10 : (10 : ℝ) ^ 22 * (10 : ℝ) ^ 10 ≤ (10 : ℝ) ^ 55 := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
        nlinarith
      linarith
    · rw [N_state_g_eq, Nat.cast_add]
      have hcyc := c_cyc_plus_bounds
      have htiny : (1 / 4 : ℝ) * c_cyc_plus * (10 : ℝ) ^ 22 ≤ (5 / 100 : ℝ) * h_sg * (k0 : ℝ) := by
        rw [hk_val]; unfold h_sg mu_s mu_g
        have h10 : (10 : ℝ) ^ 22 * (10 : ℝ) ^ 10 ≤ (10 : ℝ) ^ 55 := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
        nlinarith
      rw [hk25] at hg0_ub
      linarith
  · -- Inv2
    have hsub := c_sub_plus_bounds; have hcyc := c_cyc_plus_bounds
    refine ⟨fun j hj => ?_, ?_⟩
    · have := (hsj j hj).2; rw [hk25] at this ⊢; linarith
    · rw [hk25] at hg0_ub ⊢; linarith
  · -- Inv3
    have hopt : 0 ≤ C_opt := by linarith [C_opt_bounds]
    have hcr : 0 ≤ C_cr := by linarith [C_cr_bounds]
    have hse : 0 ≤ C_se := by linarith [C_se_bounds]
    simp only [Inv3, T_opt, T_cr, T_se, Finset.Ico_self, Finset.sum_empty, Nat.cast_zero, hk25]
    refine ⟨by positivity, by positivity, by positivity⟩
  · -- Inv4
    refine ⟨hX_pos, ?_⟩
    rw [hk25]
    have := one_le_005_CX
    have hX := C_X_bounds
    linarith
  · -- Inv5
    have hNs0_pos : (0 : ℝ) < (N_alg k0 ω ⟨.s, 0⟩ : ℝ) := by
      have : (0 : ℝ) < (95 / 100 : ℝ) * mu_s * (k0 : ℝ) := by
        rw [hk_val]; unfold mu_s; positivity
      linarith
    have hQ_s0_gt : q_s_star < Q_alg k0 ω ⟨.s, 0⟩ := by
      unfold X_coord at hX_pos
      nlinarith
    have hMs : (param_alg k0 ω).Ms.1 = {0} := by
      refine greedySet_eq_singleton_of_strict fun b hb => ?_
      have hbm : b ∈ subActions := (mem_subActions_iff b).mpr hb
      have hNb_pos : (0 : ℝ) < (N_alg k0 ω ⟨.s, b⟩ : ℝ) := Nat.cast_pos.mpr (hsj b hbm).1
      have hYb := hY_neg b hbm
      unfold Y_coord at hYb
      have hQb_lt : Q_alg k0 ω ⟨.s, b⟩ < q_s_star := by nlinarith
      linarith
    have hNg1_pos : 1 ≤ N_alg k0 ω ⟨.g, 1⟩ := by
      have h1 : (1 : ℝ) ≤ (N_alg k0 ω ⟨.g, 1⟩ : ℝ) := by
        have h10 : (10 : ℝ) ^ 2 ≤ (k0 : ℝ) := by
          rw [hk_val]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
        unfold h_sg mu_s mu_g at hg1_lb; linarith
      exact_mod_cast h1
    have hQg1 : Q_alg k0 ω ⟨.g, 1⟩ = r_e := Q_alg_g1_eq_re k0 ω hNg1_pos
    have hQg0_lt : Q_alg k0 ω ⟨.g, 0⟩ < Q_alg k0 ω ⟨.g, 1⟩ := by
      rw [hQg1]
      have hNg0_pos : (0 : ℝ) < (N_alg k0 ω ⟨.g, 0⟩ : ℝ) := Nat.cast_pos.mpr hg0_pos
      unfold W_coord at hW_neg
      nlinarith
    have hMg : (param_alg k0 ω).Mg.1 = {1} := by
      refine greedySet_eq_singleton_of_strict fun b hb => ?_
      have hb0 : b = 0 := by fin_cases b <;> simp_all
      subst hb0; exact hQg0_lt
    refine ⟨by rw [hMs]; simp, by rw [hMg]; simp, ne_of_lt hW_neg, fun h => absurd h (lt_irrefl k0)⟩

-- Exploration-rate bounds on {t < tau} (for t >= k0)
lemma eps_bounds_of_Inv1 {t : ℕ} {ω : Ω} (ht0 : k0 ≤ t) (h1 : Inv1 t ω) :
    paramEps (param_alg t ω) .s ≤ c_eps_s * (t : ℝ) ^ (-theta) ∧
    paramEps (param_alg t ω) .g ≤ c_eps_g * (t : ℝ) ^ (-theta) ∧
    kappa_min ≤ paramEps (param_alg t ω) .s / paramEps (param_alg t ω) .g := by
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le k0_pos ht0)
  have ht_ge : (k0 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht0
  have hNs_lb : (9 / 10 : ℝ) * mu_s * (t : ℝ) ≤ 1 + (N_state t ω .s : ℝ) := by
    have hle : N_alg t ω ⟨.s, 0⟩ ≤ N_state t ω .s := by rw [N_state_s_eq]; omega
    have hleR : (N_alg t ω ⟨.s, 0⟩ : ℝ) ≤ (N_state t ω .s : ℝ) := Nat.cast_le.mpr hle
    linarith [h1.1]
  have hNg_lb : (9 / 10 : ℝ) * h_sg * (t : ℝ) ≤ 1 + (N_state t ω .g : ℝ) := by
    have hle : N_alg t ω ⟨.g, 1⟩ ≤ N_state t ω .g := by rw [N_state_g_eq]; omega
    have hleR : (N_alg t ω ⟨.g, 1⟩ : ℝ) ≤ (N_state t ω .g : ℝ) := Nat.cast_le.mpr hle
    linarith [h1.2.2.1]
  have h_eps_s : paramEps (param_alg t ω) .s ≤ c_eps_s * (t : ℝ) ^ (-theta) := by
    change epsOfCount (N_state t ω .s) ≤ c_eps_s * (t : ℝ) ^ (-theta)
    unfold epsOfCount
    have h1_pos : (0 : ℝ) < (9 / 10 : ℝ) * mu_s * (t : ℝ) :=
      mul_pos (mul_pos (by norm_num) (by norm_num [mu_s])) htpos
    have hNs_nn : (0 : ℝ) ≤ 1 + (N_state t ω .s : ℝ) := add_nonneg zero_le_one (Nat.cast_nonneg _)
    have hanti : (1 + (N_state t ω .s : ℝ)) ^ (-theta) ≤
        ((9 / 10 : ℝ) * mu_s * (t : ℝ)) ^ (-theta) := by
      rw [Real.rpow_neg hNs_nn, Real.rpow_neg (le_of_lt h1_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos h1_pos _)
        (Real.rpow_le_rpow (le_of_lt h1_pos) hNs_lb (by norm_num [theta]))
    have hsplit : ((9 / 10 : ℝ) * mu_s * (t : ℝ)) ^ (-theta) =
        (1 / ((9 / 10 : ℝ) * mu_s)) ^ ((3 : ℝ) / 5) * (t : ℝ) ^ (-theta) := by
      have hms_nn : (0 : ℝ) ≤ (9 / 10 : ℝ) * mu_s := by norm_num [mu_s]
      rw [Real.mul_rpow hms_nn (le_of_lt htpos),
        Real.rpow_neg hms_nn, ← Real.inv_rpow hms_nn, one_div, theta]
    have hc := rpow_le_of_pow_five_le (by norm_num [mu_s]) (by norm_num [c_eps_s]) c_eps_s_5th
    calc
      (1 + (N_state t ω .s : ℝ)) ^ (-theta)
          ≤ (1 / ((9 / 10 : ℝ) * mu_s)) ^ ((3 : ℝ) / 5) * (t : ℝ) ^ (-theta) := by
            rw [← hsplit]; exact hanti
      _ ≤ c_eps_s * (t : ℝ) ^ (-theta) :=
            mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (le_of_lt htpos) _)
  have h_eps_g : paramEps (param_alg t ω) .g ≤ c_eps_g * (t : ℝ) ^ (-theta) := by
    change epsOfCount (N_state t ω .g) ≤ c_eps_g * (t : ℝ) ^ (-theta)
    unfold epsOfCount
    have h1_pos : (0 : ℝ) < (9 / 10 : ℝ) * h_sg * (t : ℝ) :=
      mul_pos (mul_pos (by norm_num) (by norm_num [h_sg, mu_s, mu_g])) htpos
    have hNg_nn : (0 : ℝ) ≤ 1 + (N_state t ω .g : ℝ) := add_nonneg zero_le_one (Nat.cast_nonneg _)
    have hanti : (1 + (N_state t ω .g : ℝ)) ^ (-theta) ≤
        ((9 / 10 : ℝ) * h_sg * (t : ℝ)) ^ (-theta) := by
      rw [Real.rpow_neg hNg_nn, Real.rpow_neg (le_of_lt h1_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos h1_pos _)
        (Real.rpow_le_rpow (le_of_lt h1_pos) hNg_lb (by norm_num [theta]))
    have hsplit : ((9 / 10 : ℝ) * h_sg * (t : ℝ)) ^ (-theta) =
        (1 / ((9 / 10 : ℝ) * h_sg)) ^ ((3 : ℝ) / 5) * (t : ℝ) ^ (-theta) := by
      have hsg_nn : (0 : ℝ) ≤ (9 / 10 : ℝ) * h_sg := by norm_num [h_sg, mu_s, mu_g]
      rw [Real.mul_rpow hsg_nn (le_of_lt htpos),
        Real.rpow_neg hsg_nn, ← Real.inv_rpow hsg_nn, one_div, theta]
    have hc := rpow_le_of_pow_five_le (by norm_num [h_sg, mu_s, mu_g]) (by norm_num [c_eps_g]) c_eps_g_5th
    calc
      (1 + (N_state t ω .g : ℝ)) ^ (-theta)
          ≤ (1 / ((9 / 10 : ℝ) * h_sg)) ^ ((3 : ℝ) / 5) * (t : ℝ) ^ (-theta) := by
            rw [← hsplit]; exact hanti
      _ ≤ c_eps_g * (t : ℝ) ^ (-theta) :=
            mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (le_of_lt htpos) _)
  have h_kappa : kappa_min ≤ paramEps (param_alg t ω) .s / paramEps (param_alg t ω) .g := by
    change kappa_min ≤ epsOfCount (N_state t ω .s) / epsOfCount (N_state t ω .g)
    unfold epsOfCount
    have hNs_nn : (0 : ℝ) ≤ 1 + (N_state t ω .s : ℝ) := add_nonneg zero_le_one (Nat.cast_nonneg _)
    have hNg_nn : (0 : ℝ) ≤ 1 + (N_state t ω .g : ℝ) := add_nonneg zero_le_one (Nat.cast_nonneg _)
    have hratio : (1 + (N_state t ω .s : ℝ)) ^ (-theta) /
        (1 + (N_state t ω .g : ℝ)) ^ (-theta) =
        ((1 + (N_state t ω .g : ℝ)) / (1 + (N_state t ω .s : ℝ))) ^ ((3 : ℝ) / 5) := by
      rw [Real.rpow_neg hNs_nn, Real.rpow_neg hNg_nn, div_eq_mul_inv, inv_inv,
        ← div_eq_inv_mul, ← Real.div_rpow hNg_nn hNs_nn, theta]
    rw [hratio]
    have hfrac : (89 / 100 : ℝ) * h_sg / ((11 / 10 : ℝ) * mu_s) ≤
        (1 + (N_state t ω .g : ℝ)) / (1 + (N_state t ω .s : ℝ)) := by
      have hden1 : (0 : ℝ) < (11 / 10 : ℝ) * mu_s := by norm_num [mu_s]
      have hden2 : (0 : ℝ) < 1 + (N_state t ω .s : ℝ) := add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg _)
      rw [div_le_div_iff₀ hden1 hden2]
      have hNs_ub : 1 + (N_state t ω .s : ℝ) ≤ (11 / 10 : ℝ) * mu_s * (t : ℝ) + 1 := by linarith [h1.2.1]
      have h1_le_t : (1 : ℝ) ≤ (1 / 100 : ℝ) * (11 / 10 : ℝ) * mu_s * (t : ℝ) := by
        have h10 : (10 : ℝ) ^ 10 ≤ (t : ℝ) := by
          have : (10 : ℝ) ^ 10 ≤ (k0 : ℝ) := by
            rw [k0_cast_pow]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
          linarith
        unfold mu_s; linarith
      have hmul1 : (89 / 100 : ℝ) * h_sg * (1 + (N_state t ω .s : ℝ)) ≤
          (89 / 100 : ℝ) * h_sg * ((11 / 10 : ℝ) * mu_s * (t : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hNs_ub (by unfold h_sg mu_s mu_g; positivity)
      have hmul2 : (9 / 10 : ℝ) * h_sg * (t : ℝ) * ((11 / 10 : ℝ) * mu_s) ≤
          (1 + (N_state t ω .g : ℝ)) * ((11 / 10 : ℝ) * mu_s) :=
        mul_le_mul_of_nonneg_right hNg_lb (le_of_lt hden1)
      have hhg : 0 ≤ h_sg := by unfold h_sg mu_s mu_g; positivity
      nlinarith
    have hpow := Real.rpow_le_rpow (by unfold h_sg mu_s mu_g; positivity) hfrac (by norm_num : (0 : ℝ) ≤ 3 / 5)
    exact le_trans (le_rpow_of_pow_five_le (by unfold h_sg mu_s mu_g; positivity)
      kappa_min_5th) hpow
  exact ⟨h_eps_s, h_eps_g, h_kappa⟩

-- Equation (*) bounds at EVERY k in [k0, tau] (including the boundary k = tau!)
lemma star_bounds {k : ℕ} {ω : Ω} (hE : ω ∈ E_init) (hk0 : k0 ≤ k) (hkt : (k : ℕ∞) ≤ tau ω) :
    Q_alg k ω ⟨.s, 0⟩ - q_s_star ≤ 5 / 100 ∧
    (∀ j ∈ subActions, (N_alg k ω ⟨.s, j⟩ : ℝ) * (Q_alg k ω ⟨.s, 0⟩ - q_s_star) ≤ 1) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le k0_pos hk0)
  have hk0pos : (0 : ℝ) < (k0 : ℝ) := Nat.cast_pos.mpr k0_pos
  have hk_ge : (k0 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk0
  have h1le_k0 : (1 : ℝ) ≤ (k0 : ℝ) := by
    rw [k0_cast_pow]; exact one_le_pow₀ (by norm_num)
  -- First establish: N_k(s,0) >= 0.8 * mu_s * k, X_k <= (C_X + B_max) k^(2/5),
  -- and N_k(s,j) <= (c_sub_plus + 1) k^(2/5).
  have hN0_lb : (8 / 10 : ℝ) * mu_s * (k : ℝ) ≤ (N_alg k ω ⟨.s, 0⟩ : ℝ) := by
    by_cases hkeq : k = k0
    · subst hkeq; linarith [hE.1]
    · have hkprev0 : k0 ≤ k - 1 := by omega
      have hprev : AllInv (k - 1) ω := (le_tau_iff k ω).mp hkt (k - 1) (Finset.mem_Ico.mpr ⟨hkprev0, by omega⟩)
      have hmono : (N_alg (k - 1) ω ⟨.s, 0⟩ : ℝ) ≤ (N_alg k ω ⟨.s, 0⟩ : ℝ) :=
        Nat.cast_le.mpr (N_alg_mono (Nat.sub_le k 1) ω ⟨.s, 0⟩)
      have h1 : (9 / 10 : ℝ) * mu_s * ((k - 1 : ℕ) : ℝ) ≤ (N_alg (k - 1) ω ⟨.s, 0⟩ : ℝ) := hprev.1.1
      have hk1 : 1 ≤ k := le_trans k0_pos hk0
      have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk1
      rw [hsub] at h1
      have hk10 : (10 : ℝ) ≤ (k : ℝ) := by
        have : (10 : ℝ) ≤ (k0 : ℝ) := by rw [k0_cast_pow]; exact le_self_pow₀ (by norm_num) (by norm_num)
        linarith
      have hms : 0 < mu_s := by norm_num [mu_s]
      nlinarith
  have hX_ub : X_coord k ω ≤ (C_X + B_max) * (k : ℝ) ^ (1 - theta) := by
    by_cases hkeq : k = k0
    · subst hkeq
      have h1 : X_coord k0 ω ≤ 1 := hE.2.2.2.2.2.2.2.2.1
      have h2 := one_le_005_CX
      have hX := C_X_bounds
      have hB : 0 ≤ B_max := by rw [B_max_val]; norm_num
      rw [k0_rpow_one_sub_theta]
      nlinarith
    · have hk1 : 1 ≤ k := le_trans k0_pos hk0
      have hkprev0 : k0 ≤ k - 1 := by omega
      have hprev : AllInv (k - 1) ω := (le_tau_iff k ω).mp hkt (k - 1) (Finset.mem_Ico.mpr ⟨hkprev0, by omega⟩)
      have hstep : X_coord k ω - X_coord (k - 1) ω ≤ B_max := by
        have hd := delta_X_eq (k - 1) ω
        rw [show (k - 1) + 1 = k by omega] at hd
        rw [hd]
        unfold firstVisitInd
        classical
        split_ifs
        · have h1 := abs_firstVisitReturn_le (param_alg (k - 1) ω) (ω (k - 1)) ⟨.s, 0⟩
          have h2 : 0 ≤ q_s_star := by rw [q_s_star_val]; norm_num
          linarith [(abs_le.mp h1).2]
        · rw [zero_mul, B_max_val]; norm_num
      have hpow : ((k - 1 : ℕ) : ℝ) ^ (1 - theta) ≤ (k : ℝ) ^ (1 - theta) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le k 1)) (by norm_num [theta])
      have h1le : (1 : ℝ) ≤ (k : ℝ) ^ (1 - theta) :=
        Real.one_le_rpow (by linarith) (by norm_num [theta])
      have hCX_nn : 0 ≤ C_X := by linarith [C_X_bounds]
      have hB_nn : 0 ≤ B_max := by rw [B_max_val]; norm_num
      nlinarith [hprev.2.2.2.1.2]
  have hNj_ub : ∀ j ∈ subActions, (N_alg k ω ⟨.s, j⟩ : ℝ) ≤ (c_sub_plus + 1) * (k : ℝ) ^ (1 - theta) := by
    intro j hj
    by_cases hkeq : k = k0
    · subst hkeq
      have h1 := (hE.2.2.2.2.2.2.1 j hj).2
      have hc := c_sub_plus_bounds
      have hpow : (0 : ℝ) ≤ (k0 : ℝ) ^ (1 - theta) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      nlinarith
    · have hk1 : 1 ≤ k := le_trans k0_pos hk0
      have hkprev0 : k0 ≤ k - 1 := by omega
      have hprev : AllInv (k - 1) ω := (le_tau_iff k ω).mp hkt (k - 1) (Finset.mem_Ico.mpr ⟨hkprev0, by omega⟩)
      have hstep : (N_alg k ω ⟨.s, j⟩ : ℝ) ≤ (N_alg (k - 1) ω ⟨.s, j⟩ : ℝ) + 1 := by
        have hd := N_alg_succ (k - 1) ω ⟨.s, j⟩
        rw [show (k - 1) + 1 = k by omega] at hd
        rw [hd]
        classical
        split_ifs <;> push_cast <;> linarith
      have hpow : ((k - 1 : ℕ) : ℝ) ^ (1 - theta) ≤ (k : ℝ) ^ (1 - theta) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le k 1)) (by norm_num [theta])
      have h1le : (1 : ℝ) ≤ (k : ℝ) ^ (1 - theta) :=
        Real.one_le_rpow (by linarith) (by norm_num [theta])
      have hc_nn : 0 ≤ c_sub_plus := by linarith [c_sub_plus_bounds]
      nlinarith [hprev.2.1.1 j hj]
  have hN0_pos : (0 : ℝ) < (N_alg k ω ⟨.s, 0⟩ : ℝ) := by
    have : (0 : ℝ) < (8 / 10 : ℝ) * mu_s * (k : ℝ) := by unfold mu_s; positivity
    linarith
  have hQ_ub : Q_alg k ω ⟨.s, 0⟩ - q_s_star ≤
      (C_X + B_max) / ((8 / 10 : ℝ) * mu_s) * (k : ℝ) ^ (-theta) := by
    have hdiv : Q_alg k ω ⟨.s, 0⟩ - q_s_star = X_coord k ω / (N_alg k ω ⟨.s, 0⟩ : ℝ) := by
      unfold X_coord; field_simp [ne_of_gt hN0_pos]
    rw [hdiv]
    have hCXB_nn : 0 ≤ C_X + B_max := by linarith [C_X_bounds, show (0 : ℝ) ≤ B_max by rw [B_max_val]; norm_num]
    have hpow_eq : (k : ℝ) ^ (1 - theta) / (k : ℝ) = (k : ℝ) ^ (-theta) := by
      rw [Real.rpow_sub hkpos, Real.rpow_one, Real.rpow_neg (le_of_lt hkpos)]
      have : (k : ℝ) ≠ 0 := ne_of_gt hkpos
      field_simp [this]
    calc
      X_coord k ω / (N_alg k ω ⟨.s, 0⟩ : ℝ)
          ≤ ((C_X + B_max) * (k : ℝ) ^ (1 - theta)) / ((8 / 10 : ℝ) * mu_s * (k : ℝ)) := by
            by_cases hXnn : 0 ≤ X_coord k ω
            · exact div_le_div₀ (by positivity) hX_ub (by unfold mu_s; positivity) hN0_lb
            · have hneg : X_coord k ω / (N_alg k ω ⟨.s, 0⟩ : ℝ) ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hXnn) (le_of_lt hN0_pos)
              have hpos : 0 ≤ ((C_X + B_max) * (k : ℝ) ^ (1 - theta)) / ((8 / 10 : ℝ) * mu_s * (k : ℝ)) := by
                unfold mu_s; positivity
              linarith
      _ = (C_X + B_max) / ((8 / 10 : ℝ) * mu_s) * ((k : ℝ) ^ (1 - theta) / (k : ℝ)) := by ring
      _ = (C_X + B_max) / ((8 / 10 : ℝ) * mu_s) * (k : ℝ) ^ (-theta) := by rw [hpow_eq]
  have hk_neg_th : (k : ℝ) ^ (-theta) ≤ 1 / (10 : ℝ) ^ 33 := by
    rw [← k0_rpow_neg_three_fifths, Real.rpow_neg (le_of_lt hkpos), Real.rpow_neg (le_of_lt hk0pos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hk0pos _)
      (Real.rpow_le_rpow (le_of_lt hk0pos) hk_ge (by norm_num [theta]))
  have hCXB_nn : 0 ≤ (C_X + B_max) / ((8 / 10 : ℝ) * mu_s) := by
    have : 0 ≤ C_X + B_max := by linarith [C_X_bounds, show (0 : ℝ) ≤ B_max by rw [B_max_val]; norm_num]
    unfold mu_s; positivity
  constructor
  · calc
      Q_alg k ω ⟨.s, 0⟩ - q_s_star
          ≤ (C_X + B_max) / ((8 / 10 : ℝ) * mu_s) * (1 / (10 : ℝ) ^ 33) :=
            le_trans hQ_ub (mul_le_mul_of_nonneg_left hk_neg_th hCXB_nn)
      _ = (C_X + B_max) / ((8 / 10 : ℝ) * mu_s) / (10 : ℝ) ^ 33 := by ring
      _ ≤ 5 / 100 := star_Q_bound_const
  · intro j hj
    have hpow_mul : (k : ℝ) ^ (1 - theta) * (k : ℝ) ^ (-theta) = (k : ℝ) ^ (-((1 : ℝ) / 5)) := by
      rw [← Real.rpow_add hkpos]
      congr 1; norm_num [theta]
    have hk_neg_15 : (k : ℝ) ^ (-((1 : ℝ) / 5)) ≤ 1 / (10 : ℝ) ^ 11 := by
      rw [Real.rpow_neg (le_of_lt hkpos), ← k0_rpow_one_fifth, one_div ((k0 : ℝ) ^ ((1 : ℝ) / 5))]
      exact inv_anti₀ (Real.rpow_pos_of_pos hk0pos _)
        (Real.rpow_le_rpow (le_of_lt hk0pos) hk_ge (by norm_num : (0 : ℝ) ≤ 1 / 5))
    calc
      (N_alg k ω ⟨.s, j⟩ : ℝ) * (Q_alg k ω ⟨.s, 0⟩ - q_s_star)
          ≤ ((c_sub_plus + 1) * (k : ℝ) ^ (1 - theta)) *
              ((C_X + B_max) / ((8 / 10 : ℝ) * mu_s) * (k : ℝ) ^ (-theta)) := by
            by_cases hQn : 0 ≤ Q_alg k ω ⟨.s, 0⟩ - q_s_star
            · exact mul_le_mul (hNj_ub j hj) hQ_ub hQn
                (mul_nonneg (by linarith [c_sub_plus_bounds]) (Real.rpow_nonneg (le_of_lt hkpos) _))
            · have hneg : (N_alg k ω ⟨.s, j⟩ : ℝ) * (Q_alg k ω ⟨.s, 0⟩ - q_s_star) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge hQn)
              have hpos : 0 ≤ ((c_sub_plus + 1) * (k : ℝ) ^ (1 - theta)) *
                  ((C_X + B_max) / ((8 / 10 : ℝ) * mu_s) * (k : ℝ) ^ (-theta)) :=
                mul_nonneg (mul_nonneg (by linarith [c_sub_plus_bounds]) (Real.rpow_nonneg (le_of_lt hkpos) _))
                  (mul_nonneg hCXB_nn (Real.rpow_nonneg (le_of_lt hkpos) _))
              linarith
      _ = ((c_sub_plus + 1) * (C_X + B_max) / ((8 / 10 : ℝ) * mu_s)) *
            ((k : ℝ) ^ (1 - theta) * (k : ℝ) ^ (-theta)) := by ring
      _ = ((c_sub_plus + 1) * (C_X + B_max) / ((8 / 10 : ℝ) * mu_s)) * (k : ℝ) ^ (-((1 : ℝ) / 5)) := by
            rw [hpow_mul]
      _ ≤ ((c_sub_plus + 1) * (C_X + B_max) / ((8 / 10 : ℝ) * mu_s)) * (1 / (10 : ℝ) ^ 11) :=
            mul_le_mul_of_nonneg_left hk_neg_15 (by
              have : 0 ≤ c_sub_plus + 1 := by linarith [c_sub_plus_bounds]
              have : 0 ≤ C_X + B_max := by linarith [C_X_bounds, show (0 : ℝ) ≤ B_max by rw [B_max_val]; norm_num]
              unfold mu_s; positivity)
      _ = (c_sub_plus + 1) * (C_X + B_max) / ((8 / 10 : ℝ) * mu_s) / (10 : ℝ) ^ 11 := by ring
      _ ≤ 1 := star_Nj_bound_const

end CountsAndStopping

end Stage_S05_Constants

-- ============================================================================
-- Stage S06_Pathwise
-- ============================================================================
section Stage_S06_Pathwise
open MeasureTheory Function
open scoped ENNReal

section PathwiseSection
open Classical

-- Section 6.1: Single-episode rollout pathwise helpers

lemma rolloutState_zero (θ : PolicyParam) (e : EpSpace) :
    rolloutState θ e 0 = initState (e none) := rfl

lemma rolloutState_succ_eq (θ : PolicyParam) (e : EpSpace) (m : ℕ) :
    rolloutState θ e (m + 1) =
      stepNext (rolloutState θ e m)
        (stepAction θ (rolloutState θ e m) (e (some (m, 0))) (e (some (m, 1))))
        (e (some (m, 2))) := rfl

lemma rolloutSA_eq_mk (θ : PolicyParam) (e : EpSpace) (m : ℕ) :
    rolloutSA θ e m =
      ⟨rolloutState θ e m,
        stepAction θ (rolloutState θ e m) (e (some (m, 0))) (e (some (m, 1)))⟩ := rfl

lemma rolloutState_perp_of_ge (θ : PolicyParam) (e : EpSpace) {m k : ℕ}
    (hm : rolloutState θ e m = .perp) (hmk : m ≤ k) :
    rolloutState θ e k = .perp := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  clear hmk
  induction d with
  | zero => simpa using hm
  | succ r ih =>
    rw [show m + (r + 1) = (m + r) + 1 by omega, rolloutState_succ_eq]
    have hgen : ∀ (x : State) (u0 u1 u2 : unitInterval), x = .perp →
        stepNext x (stepAction θ x u0 u1) u2 = .perp := by
      rintro _ u0 u1 u2 rfl; rfl
    exact hgen _ _ _ _ ih

lemma rolloutReward_of_perp (θ : PolicyParam) (e : EpSpace) {m : ℕ}
    (hm : rolloutState θ e m = .perp) :
    rolloutReward θ e m = 0 := by
  unfold rolloutReward rolloutRewardFrom rolloutActionFrom
  have hgen : ∀ (x : State) (u0 u1 u3 : unitInterval), x = .perp →
      realizedReward x (stepAction θ x u0 u1) (unitNoise u3) = 0 := by
    rintro _ u0 u1 u3 rfl; rfl
  exact hgen _ _ _ _ hm

lemma rolloutReturn_of_perp (θ : PolicyParam) (e : EpSpace) {m : ℕ}
    (hm : rolloutState θ e m = .perp) :
    rolloutReturn θ e m = 0 := by
  unfold rolloutReturn rolloutReturnFrom
  have hz : ∀ r : ℕ, gamma ^ r * rolloutRewardFrom θ (initState (e none)) e (m + r) = 0 := by
    intro r
    have hp := rolloutState_perp_of_ge θ e hm (Nat.le_add_right m r)
    have hr := rolloutReward_of_perp θ e hp
    change gamma ^ r * rolloutReward θ e (m + r) = 0
    rw [hr, mul_zero]
  simp_rw [hz, tsum_zero]

lemma rolloutReturn_step_eq (θ : PolicyParam) (e : EpSpace) (m : ℕ) :
    rolloutReturn θ e m = rolloutReward θ e m + gamma * rolloutReturn θ e (m + 1) := by
  unfold rolloutReturn rolloutReturnFrom
  have hsum := summable_discounted_bounded (fun r => abs_rolloutRewardFrom_le θ (initState (e none)) e (m + r))
  rw [hsum.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, add_zero]
  congr 1
  have hshift : (fun r : ℕ => gamma ^ (r + 1) * rolloutRewardFrom θ (initState (e none)) e (m + (r + 1))) =
      fun r => gamma * (gamma ^ r * rolloutRewardFrom θ (initState (e none)) e (m + 1 + r)) := by
    funext r
    rw [pow_succ', mul_assoc, show m + (r + 1) = m + 1 + r by omega]
  rw [hshift, tsum_mul_left]

lemma rolloutReturn_le_superharmonic (θ : PolicyParam) (e : EpSpace) (m : ℕ) :
    rolloutReturn θ e m ≤ superharmonicV (rolloutState θ e m) := by
  let S : ℕ → State := fun r => rolloutState θ e (m + r)
  let A : (r : ℕ) → Action (S r) := fun r =>
    stepAction θ (S r) (e (some (m + r, 0))) (e (some (m + r, 1)))
  let noise : ℕ → ℝ := fun r => unitNoise (e (some (m + r, 3)))
  have ht : ∀ r, ValidTransition (S r) (A r) (S (r + 1)) := fun r => by
    have hstep : S (r + 1) = stepNext (S r) (A r) (e (some (m + r, 2))) := by
      change rolloutState θ e (m + (r + 1)) = _
      rw [show m + (r + 1) = (m + r) + 1 by omega]
      rfl
    rw [hstep]
    exact validTransition_stepNext (S r) (A r) _
  have hn : ∀ r, |noise r| ≤ eta := fun r => abs_unitNoise_le_eta _
  simpa [rolloutReturn, rolloutReturnFrom, rolloutRewardFrom, rolloutActionFrom, S, A, noise] using
    pathwise_return_le_superharmonic ht hn

lemma rolloutReturn_sj_le (θ : PolicyParam) (e : EpSpace) {m : ℕ} {j : Action .s}
    (hj : j ≠ 0) (hSA : rolloutSA θ e m = ⟨.s, j⟩) :
    rolloutReturn θ e m ≤ r_0 + eta + gamma * V_max_g := by
  rw [rolloutReturn_step_eq]
  have hr : rolloutReward θ e m ≤ r_0 + eta := by
    have hgen : ∀ (q : SA) (u : unitInterval), q = ⟨.s, j⟩ →
        realizedReward q.1 q.2 (unitNoise u) ≤ r_0 + eta := by
      rintro _ u rfl
      simp only [realizedReward, hj, ↓reduceIte]
      linarith [(abs_le.mp (abs_unitNoise_le_eta u)).2]
    exact hgen (rolloutSA θ e m) (e (some (m, 3))) hSA
  have hv : superharmonicV (rolloutState θ e (m + 1)) ≤ V_max_g := by
    cases rolloutState θ e (m + 1) with
    | s =>
      simp only [superharmonicV]
      have hv0 : 0 ≤ V_max_g := by rw [V_max_g_val]; norm_num
      have hg1 : gamma ≤ 1 := le_of_lt gamma_mem.2
      nlinarith
    | g => simp [superharmonicV]
    | perp => simp only [superharmonicV]; rw [V_max_g_val]; norm_num
  have htail := le_trans (rolloutReturn_le_superharmonic θ e (m + 1)) hv
  have hgpos := le_of_lt gamma_pos
  nlinarith

lemma stepAction_of_not_explore_s (θ : PolicyParam) {a : Action .s}
    (hMs : θ.Ms.1 = {a}) {u0 u1 : unitInterval} (hne : stepExplore θ .s u0 = false) :
    stepAction θ .s u0 u1 = a := by
  simp only [stepAction, hne, Bool.false_eq_true, ↓reduceIte]
  have hmem := pickUnif_mem θ.Ms.1 θ.Ms.2 u1
  have hiff : ∀ x, x ∈ θ.Ms.1 ↔ x = a := fun x => by rw [hMs, Finset.mem_singleton]
  exact (hiff _).mp hmem

lemma stepAction_of_not_explore_g (θ : PolicyParam) {b : Action .g}
    (hMg : θ.Mg.1 = {b}) {u0 u1 : unitInterval} (hne : stepExplore θ .g u0 = false) :
    stepAction θ .g u0 u1 = b := by
  simp only [stepAction, hne, Bool.false_eq_true, ↓reduceIte]
  have hmem := pickUnif_mem θ.Mg.1 θ.Mg.2 u1
  have hiff : ∀ x, x ∈ θ.Mg.1 ↔ x = b := fun x => by rw [hMg, Finset.mem_singleton]
  exact (hiff _).mp hmem

lemma rolloutExplore_of_state (θ : PolicyParam) (e : EpSpace) {m : ℕ} {x : State}
    (hx : rolloutState θ e m = x) :
    rolloutExplore θ e m = stepExplore θ x (e (some (m, 0))) := by
  unfold rolloutExplore rolloutExploreFrom
  change stepExplore θ (rolloutState θ e m) (e (some (m, 0))) = _
  rw [hx]

lemma rolloutSA_of_state_not_explore_s (θ : PolicyParam) (e : EpSpace) {m : ℕ} {a : Action .s}
    (hMs : θ.Ms.1 = {a}) (hs : rolloutState θ e m = .s) (hne : rolloutExplore θ e m = false) :
    rolloutSA θ e m = ⟨.s, a⟩ := by
  rw [rolloutExplore_of_state θ e hs] at hne
  have hgen : ∀ (x : State) (hx : x = .s),
      (⟨x, stepAction θ x (e (some (m, 0))) (e (some (m, 1)))⟩ : SA) = ⟨.s, a⟩ := by
    rintro _ rfl
    exact congrArg (Sigma.mk State.s) (stepAction_of_not_explore_s θ hMs hne)
  exact hgen (rolloutState θ e m) hs

lemma rolloutSA_of_state_not_explore_g (θ : PolicyParam) (e : EpSpace) {m : ℕ} {b : Action .g}
    (hMg : θ.Mg.1 = {b}) (hg : rolloutState θ e m = .g) (hne : rolloutExplore θ e m = false) :
    rolloutSA θ e m = ⟨.g, b⟩ := by
  rw [rolloutExplore_of_state θ e hg] at hne
  have hgen : ∀ (x : State) (hx : x = .g),
      (⟨x, stepAction θ x (e (some (m, 0))) (e (some (m, 1)))⟩ : SA) = ⟨.g, b⟩ := by
    rintro _ rfl
    exact congrArg (Sigma.mk State.g) (stepAction_of_not_explore_g θ hMg hne)
  exact hgen (rolloutState θ e m) hg

lemma rolloutState_succ_of_SA (θ : PolicyParam) (e : EpSpace) {m : ℕ} {q : SA}
    (hSA : rolloutSA θ e m = q) :
    rolloutState θ e (m + 1) = stepNext q.1 q.2 (e (some (m, 2))) := by
  rw [rolloutState_succ_eq]
  have hgen : ∀ (q₁ q₂ : SA), q₁ = q₂ → stepNext q₁.1 q₁.2 (e (some (m, 2))) = stepNext q₂.1 q₂.2 (e (some (m, 2))) := by
    rintro _ _ rfl; rfl
  exact hgen (rolloutSA θ e m) q hSA

lemma rolloutReward_of_SA (θ : PolicyParam) (e : EpSpace) {m : ℕ} {q : SA}
    (hSA : rolloutSA θ e m = q) :
    rolloutReward θ e m = realizedReward q.1 q.2 (unitNoise (e (some (m, 3)))) := by
  have hgen : ∀ (q₁ q₂ : SA), q₁ = q₂ →
      realizedReward q₁.1 q₁.2 (unitNoise (e (some (m, 3)))) =
      realizedReward q₂.1 q₂.2 (unitNoise (e (some (m, 3)))) := by
    rintro _ _ rfl; rfl
  exact hgen (rolloutSA θ e m) q hSA

lemma firstVisitInd_of_visited (θ : PolicyParam) (e : EpSpace) (p : SA) (hv : visited θ e p) :
    firstVisitInd θ e p = 1 := by
  unfold firstVisitInd; rw [if_pos hv]

lemma firstVisitInd_of_not_visited (θ : PolicyParam) (e : EpSpace) (p : SA) (hv : ¬ visited θ e p) :
    firstVisitInd θ e p = 0 := by
  unfold firstVisitInd; rw [if_neg hv]

lemma firstVisitReturn_of_first (θ : PolicyParam) (e : EpSpace) (p : SA) (m : ℕ)
    (hm : rolloutSA θ e m = p) (hprev : ∀ k < m, rolloutSA θ e k ≠ p) :
    firstVisitReturn θ e p = rolloutReturn θ e m := by
  have hv : visited θ e p := ⟨m, hm⟩
  have hfind : Nat.find hv = m := by
    apply le_antisymm
    · exact Nat.find_min' hv hm
    · by_contra hlt
      exact hprev (Nat.find hv) (lt_of_not_ge hlt) (Nat.find_spec hv)
  unfold firstVisitReturn
  rw [dif_pos hv, hfind]

-- Section 6.2: Positive counts & regime sign equivalences on E_init

lemma counts_pos_of_E_init {k : ℕ} {ω : Ω} (hE : ω ∈ E_init) (hk0 : k0 ≤ k) :
    1 ≤ N_alg k ω ⟨.s, 0⟩ ∧ 1 ≤ N_alg k ω ⟨.g, 0⟩ ∧ 1 ≤ N_alg k ω ⟨.g, 1⟩ ∧
    (∀ j ∈ subActions, 1 ≤ N_alg k ω ⟨.s, j⟩) := by
  have h10 : (10 : ℝ) ^ 10 ≤ (k0 : ℝ) := by
    rw [k0_cast_pow]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hs0_k0 : 1 ≤ N_alg k0 ω ⟨.s, 0⟩ := by
    have h1 : (1 : ℝ) ≤ (N_alg k0 ω ⟨.s, 0⟩ : ℝ) := by
      have := hE.1; unfold mu_s at this; linarith
    exact_mod_cast h1
  have hg1_k0 : 1 ≤ N_alg k0 ω ⟨.g, 1⟩ := by
    have h1 : (1 : ℝ) ≤ (N_alg k0 ω ⟨.g, 1⟩ : ℝ) := by
      have := hE.2.2.1; unfold h_sg mu_s mu_g at this; linarith
    exact_mod_cast h1
  exact ⟨le_trans hs0_k0 (N_alg_mono hk0 ω ⟨.s, 0⟩),
    le_trans hE.2.2.2.2.1 (N_alg_mono hk0 ω ⟨.g, 0⟩),
    le_trans hg1_k0 (N_alg_mono hk0 ω ⟨.g, 1⟩),
    fun j hj => le_trans (hE.2.2.2.2.2.2.1 j hj).1 (N_alg_mono hk0 ω ⟨.s, j⟩)⟩

lemma greedy_singleton_gt_other {n : ℕ} [NeZero n] {f : Fin n → ℝ} {a b : Fin n}
    (hcard : (greedySet f).1 = {a}) (hne : b ≠ a) :
    f b < f a := by
  have ha_mem : a ∈ (greedySet f).1 := by rw [hcard]; exact Finset.mem_singleton_self a
  have hle : f b ≤ f a := (mem_greedySet_iff f a).mp ha_mem b
  have hb_not : b ∉ (greedySet f).1 := by rw [hcard, Finset.mem_singleton]; exact hne
  by_contra hge
  have heq : f b = f a := le_antisymm hle (le_of_not_gt hge)
  apply hb_not
  rw [mem_greedySet_iff]
  intro c
  rw [heq]
  exact (mem_greedySet_iff f a).mp ha_mem c

lemma regime_coord_signs {k : ℕ} {ω : Ω} (hE : ω ∈ E_init) (hk0 : k0 ≤ k) :
    (IsWait k ω → W_coord k ω < 0 ∧ ∀ j ∈ subActions, E_coord k ω j < 0) ∧
    (IsOpt k ω → 0 < W_coord k ω ∧ ∀ j ∈ subActions, E_coord k ω j < 0) ∧
    (IsCrash k ω → 0 < W_coord k ω ∧ ∀ j₀ ∈ subActions, (param_alg k ω).Ms.1 = {j₀} → 0 < E_coord k ω j₀) ∧
    (IsCase4 k ω → W_coord k ω < 0 ∧ ∀ j₀ ∈ subActions, (param_alg k ω).Ms.1 = {j₀} → 0 < E_coord k ω j₀) := by
  obtain ⟨hs0, hg0, hg1, hsj⟩ := counts_pos_of_E_init hE hk0
  have hQg1 : Q_alg k ω ⟨.g, 1⟩ = r_e := Q_alg_g1_eq_re k ω hg1
  have hNg0_pos : (0 : ℝ) < (N_alg k ω ⟨.g, 0⟩ : ℝ) := Nat.cast_pos.mpr hg0
  have hW_neg_of : (param_alg k ω).Mg.1 = {1} → W_coord k ω < 0 := fun hMg => by
    have hlt := greedy_singleton_gt_other hMg (by decide : (0 : Action .g) ≠ 1)
    rw [hQg1] at hlt
    unfold W_coord; nlinarith
  have hW_pos_of : (param_alg k ω).Mg.1 = {0} → 0 < W_coord k ω := fun hMg => by
    have hlt := greedy_singleton_gt_other hMg (by decide : (1 : Action .g) ≠ 0)
    rw [hQg1] at hlt
    unfold W_coord; nlinarith
  have hE_neg_of : (param_alg k ω).Ms.1 = {0} → ∀ j ∈ subActions, E_coord k ω j < 0 := fun hMs j hj => by
    have hlt := greedy_singleton_gt_other hMs ((mem_subActions_iff j).mp hj)
    have hNj_pos : (0 : ℝ) < (N_alg k ω ⟨.s, j⟩ : ℝ) := Nat.cast_pos.mpr (hsj j hj)
    unfold E_coord; nlinarith
  have hE_pos_of : ∀ j₀ ∈ subActions, (param_alg k ω).Ms.1 = {j₀} → 0 < E_coord k ω j₀ := fun j₀ hj₀ hMs => by
    have hlt := greedy_singleton_gt_other hMs ((mem_subActions_iff j₀).mp hj₀).symm
    have hNj_pos : (0 : ℝ) < (N_alg k ω ⟨.s, j₀⟩ : ℝ) := Nat.cast_pos.mpr (hsj j₀ hj₀)
    unfold E_coord; nlinarith
  exact ⟨fun hw => ⟨hW_neg_of hw.2, hE_neg_of hw.1⟩,
    fun ho => ⟨hW_pos_of ho.2, hE_neg_of ho.1⟩,
    fun hc => ⟨hW_pos_of hc.2, hE_pos_of⟩,
    fun h4 => ⟨hW_neg_of h4.2, hE_pos_of⟩⟩

-- Section 6.3: Lemma 6(1) — Pathwise signs and jump bounds per regime

-- Helper: in wait, after step m has state perp, no later step visits any (s, ·) or (g, ·)
lemma not_visited_of_perp_at {θ : PolicyParam} {e : EpSpace} {N : ℕ} {p : SA}
    (hp : p.1 ≠ .perp) (hperp : rolloutState θ e N = .perp)
    (hprev : ∀ m < N, rolloutSA θ e m ≠ p) :
    ¬ visited θ e p := by
  rintro ⟨m, hm⟩
  by_cases hlt : m < N
  · exact hprev m hlt hm
  · have hge : N ≤ m := le_of_not_gt hlt
    have hsm := rolloutState_perp_of_ge θ e hperp hge
    have hp1 : p.1 = .perp := by
      have : (rolloutSA θ e m).1 = p.1 := congrArg Sigma.fst hm
      rw [← this]; exact hsm
    exact hp hp1

lemma lemma6_part1_wait {t : ℕ} {ω : Ω}
    (hwait : IsWait t ω) (hD0 : D_dbl t ω = 0) :
    0 ≤ X_coord (t + 1) ω - X_coord t ω ∧
    X_coord (t + 1) ω - X_coord t ω ≤ J_X_ind t ω ∧
    0 ≤ W_coord (t + 1) ω - W_coord t ω ∧
    (∀ j ∈ subActions, Y_coord (t + 1) ω j - Y_coord t ω j ≤ 0) ∧
    (∀ j ∈ subActions, visited (param_alg t ω) (ω t) ⟨.s, j⟩ →
      ¬ visited (param_alg t ω) (ω t) ⟨.s, 0⟩) := by
  let θ := param_alg t ω
  let e := ω t
  have hno_dbl : ¬ HasDoubleExplore θ e := by
    intro h
    have : D_dbl t ω = 1 := by unfold D_dbl; rw [if_pos ⟨hwait, h⟩]
    omega
  have hMs : θ.Ms.1 = {0} := hwait.1
  have hMg : θ.Mg.1 = {1} := hwait.2
  have hJX_nn : 0 ≤ J_X_ind t ω := by unfold J_X_ind; split_ifs <;> norm_num
  -- Helper when no (s, 0), (g, 0), (s, j) is visited (only perp or (g, 1))
  have h_all_zero_of :
      (¬ visited θ e ⟨.s, 0⟩) → (¬ visited θ e ⟨.g, 0⟩) →
      (∀ j ∈ subActions, ¬ visited θ e ⟨.s, j⟩) →
      0 ≤ X_coord (t + 1) ω - X_coord t ω ∧
      X_coord (t + 1) ω - X_coord t ω ≤ J_X_ind t ω ∧
      0 ≤ W_coord (t + 1) ω - W_coord t ω ∧
      (∀ j ∈ subActions, Y_coord (t + 1) ω j - Y_coord t ω j ≤ 0) ∧
      (∀ j ∈ subActions, visited θ e ⟨.s, j⟩ → ¬ visited θ e ⟨.s, 0⟩) := by
    intro h1 h2 h3
    rw [delta_X_eq, delta_W_eq, firstVisitInd_of_not_visited θ e ⟨.s, 0⟩ h1,
      firstVisitInd_of_not_visited θ e ⟨.g, 0⟩ h2, zero_mul, zero_mul]
    refine ⟨le_rfl, hJX_nn, le_rfl, fun j hj => ?_, fun j hj hv => absurd hv (h3 j hj)⟩
    rw [delta_Y_eq, firstVisitInd_of_not_visited θ e ⟨.s, j⟩ (h3 j hj), zero_mul]
  -- Helper for s0 -> g1 -> perp trajectory starting at step 0
  have h_s0_g1_perp :
      rolloutSA θ e 0 = ⟨.s, 0⟩ → rolloutSA θ e 1 = ⟨.g, 1⟩ →
      0 ≤ X_coord (t + 1) ω - X_coord t ω ∧
      X_coord (t + 1) ω - X_coord t ω ≤ J_X_ind t ω ∧
      0 ≤ W_coord (t + 1) ω - W_coord t ω ∧
      (∀ j ∈ subActions, Y_coord (t + 1) ω j - Y_coord t ω j ≤ 0) ∧
      (∀ j ∈ subActions, visited θ e ⟨.s, j⟩ → ¬ visited θ e ⟨.s, 0⟩) := by
    intro hSA0 hSA1
    have hS2 : rolloutState θ e 2 = .perp := by
      rw [rolloutState_succ_of_SA θ e hSA1]; rfl
    have hG_s0 : firstVisitReturn θ e ⟨.s, 0⟩ = q_s_star := by
      rw [firstVisitReturn_of_first θ e ⟨.s, 0⟩ 0 hSA0 (by intro k hk; omega)]
      rw [rolloutReturn_step_eq, rolloutReward_of_SA θ e hSA0,
        rolloutReturn_step_eq, rolloutReward_of_SA θ e hSA1,
        rolloutReturn_of_perp θ e hS2]
      simp [realizedReward, q_s_star]
    have hnv_g0 : ¬ visited θ e ⟨.g, 0⟩ :=
      not_visited_of_perp_at (by decide) hS2 fun m hm => by
        interval_cases m <;> simp [hSA0, hSA1]
    have hnv_sj : ∀ j ∈ subActions, ¬ visited θ e ⟨.s, j⟩ := fun j hj =>
      not_visited_of_perp_at (by simp) hS2 fun m hm => by
        interval_cases m
        · rw [hSA0]; intro heq; exact (mem_subActions_iff j).mp hj (by simp at heq; exact heq.symm)
        · rw [hSA1]; simp
    rw [delta_X_eq, delta_W_eq, firstVisitInd_of_visited θ e ⟨.s, 0⟩ ⟨0, hSA0⟩, hG_s0, sub_self, mul_zero,
      firstVisitInd_of_not_visited θ e ⟨.g, 0⟩ hnv_g0, zero_mul]
    refine ⟨le_rfl, hJX_nn, le_rfl, fun j hj => ?_, fun j hj hv => absurd hv (hnv_sj j hj)⟩
    rw [delta_Y_eq, firstVisitInd_of_not_visited θ e ⟨.s, j⟩ (hnv_sj j hj), zero_mul]
  -- Case split on initial state S_0
  cases hS0 : initState (e none) with
  | perp =>
    have h0 : rolloutState θ e 0 = .perp := hS0
    exact h_all_zero_of
      (not_visited_of_perp_at (by simp) h0 fun m hm => by omega)
      (not_visited_of_perp_at (by simp) h0 fun m hm => by omega)
      (fun j _ => not_visited_of_perp_at (by simp) h0 fun m hm => by omega)
  | g =>
    have h0 : rolloutState θ e 0 = .g := hS0
    cases hE0 : rolloutExplore θ e 0 with
    | false =>
      have hSA0 := rolloutSA_of_state_not_explore_g θ e hMg h0 hE0
      have hS1 : rolloutState θ e 1 = .perp := by rw [rolloutState_succ_of_SA θ e hSA0]; rfl
      exact h_all_zero_of
        (not_visited_of_perp_at (by simp) hS1 fun m hm => by interval_cases m; rw [hSA0]; simp)
        (not_visited_of_perp_at (by simp) hS1 fun m hm => by interval_cases m; rw [hSA0]; simp)
        (fun j _ => not_visited_of_perp_at (by simp) hS1 fun m hm => by interval_cases m; rw [hSA0]; simp)
    | true =>
      -- Exploration #1 at m = 0; no exploration at m >= 1 when state ≠ perp!
      have hno_after0 : ∀ m ≥ 1, rolloutState θ e m ≠ .perp → rolloutExplore θ e m = false := by
        intro m hm hnp
        by_contra hne
        have htr : rolloutExplore θ e m = true := by cases hx : rolloutExplore θ e m <;> simp_all
        exact hno_dbl ⟨0, m, hm, by rw [h0]; decide, hE0, hnp, htr⟩
      let a0 : Action .g := stepAction θ .g (e (some (0, 0))) (e (some (0, 1)))
      have hSA0 : rolloutSA θ e 0 = ⟨.g, a0⟩ := by
        rw [rolloutSA_eq_mk]
        have hgen : ∀ (x : State) (hx : x = .g),
            (⟨x, stepAction θ x (e (some (0, 0))) (e (some (0, 1)))⟩ : SA) = ⟨.g, a0⟩ := by
          rintro _ rfl; rfl
        exact hgen (rolloutState θ e 0) h0
      have ha0_cases : a0 = 0 ∨ a0 = 1 := by
        have h : ∀ x : Action .g, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
        exact h a0
      rcases ha0_cases with ha0 | ha0
      · -- a0 = 0: g -(0)-> s -(0)-> g -(1)-> perp
        have hSA0' : rolloutSA θ e 0 = ⟨.g, 0⟩ := by rw [hSA0, ha0]
        have hS1 : rolloutState θ e 1 = .s := by rw [rolloutState_succ_of_SA θ e hSA0']; rfl
        have hSA1 : rolloutSA θ e 1 = ⟨.s, 0⟩ :=
          rolloutSA_of_state_not_explore_s θ e hMs hS1 (hno_after0 1 le_rfl (by rw [hS1]; decide))
        have hS2 : rolloutState θ e 2 = .g := by rw [rolloutState_succ_of_SA θ e hSA1]; rfl
        have hSA2 : rolloutSA θ e 2 = ⟨.g, 1⟩ :=
          rolloutSA_of_state_not_explore_g θ e hMg hS2 (hno_after0 2 (by omega) (by rw [hS2]; decide))
        have hS3 : rolloutState θ e 3 = .perp := by rw [rolloutState_succ_of_SA θ e hSA2]; rfl
        have hG_s0 : firstVisitReturn θ e ⟨.s, 0⟩ = q_s_star := by
          rw [firstVisitReturn_of_first θ e ⟨.s, 0⟩ 1 hSA1 (fun k hk => by interval_cases k; rw [hSA0']; simp)]
          rw [rolloutReturn_step_eq, rolloutReward_of_SA θ e hSA1,
            rolloutReturn_step_eq, rolloutReward_of_SA θ e hSA2,
            rolloutReturn_of_perp θ e hS3]
          simp [realizedReward, q_s_star]
        have hG_g0 : firstVisitReturn θ e ⟨.g, 0⟩ = r_g + unitNoise (e (some (0, 3))) + gamma ^ 2 * r_e := by
          rw [firstVisitReturn_of_first θ e ⟨.g, 0⟩ 0 hSA0' (fun k hk => by omega)]
          rw [rolloutReturn_step_eq, rolloutReward_of_SA θ e hSA0',
            rolloutReturn_step_eq, rolloutReward_of_SA θ e hSA1,
            rolloutReturn_step_eq, rolloutReward_of_SA θ e hSA2,
            rolloutReturn_of_perp θ e hS3]
          simp only [realizedReward, ↓reduceIte, mul_zero, add_zero, zero_add,
            show (1 : Action .g) ≠ 0 by decide]
          ring
        have hnv_sj : ∀ j ∈ subActions, ¬ visited θ e ⟨.s, j⟩ := fun j hj =>
          not_visited_of_perp_at (by simp) hS3 fun m hm => by
            interval_cases m
            · rw [hSA0']; simp
            · rw [hSA1]; intro heq; exact (mem_subActions_iff j).mp hj (by simp at heq; exact heq.symm)
            · rw [hSA2]; simp
        rw [delta_X_eq, delta_W_eq, firstVisitInd_of_visited θ e ⟨.s, 0⟩ ⟨1, hSA1⟩, hG_s0, sub_self, mul_zero,
          firstVisitInd_of_visited θ e ⟨.g, 0⟩ ⟨0, hSA0'⟩, one_mul, hG_g0]
        have hxi := abs_unitNoise_le_eta (e (some (0, 3)))
        have hW_nn : 0 ≤ r_g + unitNoise (e (some (0, 3))) + gamma ^ 2 * r_e - r_e := by
          have := (abs_le.mp hxi).1
          unfold r_g eta gamma r_e at *; linarith
        refine ⟨le_rfl, hJX_nn, hW_nn, fun j hj => ?_, fun j hj hv => absurd hv (hnv_sj j hj)⟩
        rw [delta_Y_eq, firstVisitInd_of_not_visited θ e ⟨.s, j⟩ (hnv_sj j hj), zero_mul]
      · -- a0 = 1: g -(1)-> perp
        have hSA0' : rolloutSA θ e 0 = ⟨.g, 1⟩ := by rw [hSA0, ha0]
        have hS1 : rolloutState θ e 1 = .perp := by rw [rolloutState_succ_of_SA θ e hSA0']; rfl
        exact h_all_zero_of
          (not_visited_of_perp_at (by simp) hS1 fun m hm => by interval_cases m; rw [hSA0']; simp)
          (not_visited_of_perp_at (by simp) hS1 fun m hm => by interval_cases m; rw [hSA0']; simp)
          (fun j _ => not_visited_of_perp_at (by simp) hS1 fun m hm => by interval_cases m; rw [hSA0']; simp)
  | s =>
    have h0 : rolloutState θ e 0 = .s := hS0
    cases hE0 : rolloutExplore θ e 0 with
    | true =>
      -- Exploration #1 at m = 0 at state s!
      have hno_after0 : ∀ m ≥ 1, rolloutState θ e m ≠ .perp → rolloutExplore θ e m = false := by
        intro m hm hnp
        by_contra hne
        have htr : rolloutExplore θ e m = true := by cases hx : rolloutExplore θ e m <;> simp_all
        exact hno_dbl ⟨0, m, hm, by rw [h0]; decide, hE0, hnp, htr⟩
      let a0 : Action .s := stepAction θ .s (e (some (0, 0))) (e (some (0, 1)))
      have hSA0 : rolloutSA θ e 0 = ⟨.s, a0⟩ := by
        rw [rolloutSA_eq_mk]
        have hgen : ∀ (x : State) (hx : x = .s),
            (⟨x, stepAction θ x (e (some (0, 0))) (e (some (0, 1)))⟩ : SA) = ⟨.s, a0⟩ := by
          rintro _ rfl; rfl
        exact hgen (rolloutState θ e 0) h0
      by_cases ha0 : a0 = 0
      · have hSA0' : rolloutSA θ e 0 = ⟨.s, 0⟩ := by rw [hSA0, ha0]
        have hS1 : rolloutState θ e 1 = .g := by rw [rolloutState_succ_of_SA θ e hSA0']; rfl
        have hSA1 : rolloutSA θ e 1 = ⟨.g, 1⟩ :=
          rolloutSA_of_state_not_explore_g θ e hMg hS1 (hno_after0 1 le_rfl (by rw [hS1]; decide))
        exact h_s0_g1_perp hSA0' hSA1
      · -- a0 = j0 ≠ 0: s -(j0)-> g or perp, then if g: g -(1)-> perp!
        have hS1_case : rolloutState θ e 1 = .g ∨ rolloutState θ e 1 = .perp := by
          rw [rolloutState_succ_of_SA θ e hSA0]
          simp only [stepNext, ha0, ↓reduceIte]
          split_ifs <;> simp
        have hS2 : rolloutState θ e 2 = .perp := by
          rcases hS1_case with h1g | h1p
          · have hSA1 := rolloutSA_of_state_not_explore_g θ e hMg h1g (hno_after0 1 le_rfl (by rw [h1g]; decide))
            rw [rolloutState_succ_of_SA θ e hSA1]; rfl
          · exact rolloutState_perp_of_ge θ e h1p (by omega)
        have hSA1_ne_s : ∀ a : Action .s, rolloutSA θ e 1 ≠ ⟨.s, a⟩ := fun a heq => by
          have hs1 : rolloutState θ e 1 = .s := congrArg Sigma.fst heq
          rcases hS1_case with h1g | h1p <;> rw [hs1] at * <;> cases ‹_›
        have hSA1_ne_g0 : rolloutSA θ e 1 ≠ ⟨.g, 0⟩ := by
          rcases hS1_case with h1g | h1p
          · have hSA1 := rolloutSA_of_state_not_explore_g θ e hMg h1g (hno_after0 1 le_rfl (by rw [h1g]; decide))
            rw [hSA1]; simp
          · intro heq; have : rolloutState θ e 1 = .g := congrArg Sigma.fst heq; rw [h1p] at this; cases this
        have hnv_s0 : ¬ visited θ e ⟨.s, 0⟩ :=
          not_visited_of_perp_at (by simp) hS2 fun m hm => by
            interval_cases m
            · rw [hSA0]; intro heq; exact ha0 (by simp at heq; exact heq)
            · exact hSA1_ne_s 0
        have hnv_g0 : ¬ visited θ e ⟨.g, 0⟩ :=
          not_visited_of_perp_at (by simp) hS2 fun m hm => by
            interval_cases m
            · rw [hSA0]; simp
            · exact hSA1_ne_g0
        have hnv_other : ∀ j ∈ subActions, j ≠ a0 → ¬ visited θ e ⟨.s, j⟩ := fun j _ hne =>
          not_visited_of_perp_at (by simp) hS2 fun m hm => by
            interval_cases m
            · rw [hSA0]; intro heq; exact hne (by simp at heq; exact heq.symm)
            · exact hSA1_ne_s j
        have hG_a0_le : firstVisitReturn θ e ⟨.s, a0⟩ ≤ r_0 + eta + q_s_star := by
          rw [firstVisitReturn_of_first θ e ⟨.s, a0⟩ 0 hSA0 (fun k hk => by omega)]
          rw [rolloutReturn_step_eq, rolloutReward_of_SA θ e hSA0]
          simp only [realizedReward, ha0, ↓reduceIte]
          have hxi := (abs_le.mp (abs_unitNoise_le_eta (e (some (0, 3))))).2
          have hret1_le : rolloutReturn θ e 1 ≤ r_e := by
            rcases hS1_case with h1g | h1p
            · have hSA1 := rolloutSA_of_state_not_explore_g θ e hMg h1g (hno_after0 1 le_rfl (by rw [h1g]; decide))
              rw [rolloutReturn_step_eq, rolloutReward_of_SA θ e hSA1, rolloutReturn_of_perp θ e hS2]
              simp [realizedReward]
            · rw [rolloutReturn_of_perp θ e h1p]; norm_num [r_e]
          unfold q_s_star
          have hgpos := le_of_lt gamma_pos
          nlinarith
        rw [delta_X_eq, delta_W_eq, firstVisitInd_of_not_visited θ e ⟨.s, 0⟩ hnv_s0, zero_mul,
          firstVisitInd_of_not_visited θ e ⟨.g, 0⟩ hnv_g0, zero_mul]
        refine ⟨le_rfl, hJX_nn, le_rfl, fun j hj => ?_, fun _ _ _ => hnv_s0⟩
        by_cases hja : j = a0
        · rw [hja, delta_Y_eq, firstVisitInd_of_visited θ e ⟨.s, a0⟩ ⟨0, hSA0⟩, one_mul]
          have : r_0 + eta ≤ 0 := by norm_num [r_0, eta]
          linarith
        · rw [delta_Y_eq, firstVisitInd_of_not_visited θ e ⟨.s, j⟩ (hnv_other j hj hja), zero_mul]
    | false =>
      -- No exploration at m = 0: 0: (s, 0) -> 1: g
      have hSA0 := rolloutSA_of_state_not_explore_s θ e hMs h0 hE0
      have hS1 : rolloutState θ e 1 = .g := by rw [rolloutState_succ_of_SA θ e hSA0]; rfl
      cases hE1 : rolloutExplore θ e 1 with
      | false =>
        have hSA1 := rolloutSA_of_state_not_explore_g θ e hMg hS1 hE1
        exact h_s0_g1_perp hSA0 hSA1
      | true =>
        -- Exploration #1 at m = 1 at state g! No exploration at m >= 2 when state ≠ perp!
        have hno_after1 : ∀ m ≥ 2, rolloutState θ e m ≠ .perp → rolloutExplore θ e m = false := by
          intro m hm hnp
          by_contra hne
          have htr : rolloutExplore θ e m = true := by cases hx : rolloutExplore θ e m <;> simp_all
          exact hno_dbl ⟨1, m, by omega, by rw [hS1]; decide, hE1, hnp, htr⟩
        let a1 : Action .g := stepAction θ .g (e (some (1, 0))) (e (some (1, 1)))
        have hSA1 : rolloutSA θ e 1 = ⟨.g, a1⟩ := by
          rw [rolloutSA_eq_mk]
          have hgen : ∀ (x : State) (hx : x = .g),
              (⟨x, stepAction θ x (e (some (1, 0))) (e (some (1, 1)))⟩ : SA) = ⟨.g, a1⟩ := by
            rintro _ rfl; rfl
          exact hgen (rolloutState θ e 1) hS1
        have ha1_cases : a1 = 0 ∨ a1 = 1 := by
          have h : ∀ x : Action .g, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
          exact h a1
        rcases ha1_cases with ha1 | ha1
        · -- a1 = 0: s -(0)-> g -(0)-> s -(0)-> g -(1)-> perp (precisely J_X = 1!)
          have hSA1' : rolloutSA θ e 1 = ⟨.g, 0⟩ := by rw [hSA1, ha1]
          have hS2 : rolloutState θ e 2 = .s := by rw [rolloutState_succ_of_SA θ e hSA1']; rfl
          have hSA2 : rolloutSA θ e 2 = ⟨.s, 0⟩ :=
            rolloutSA_of_state_not_explore_s θ e hMs hS2 (hno_after1 2 le_rfl (by rw [hS2]; decide))
          have hS3 : rolloutState θ e 3 = .g := by rw [rolloutState_succ_of_SA θ e hSA2]; rfl
          have hSA3 : rolloutSA θ e 3 = ⟨.g, 1⟩ :=
            rolloutSA_of_state_not_explore_g θ e hMg hS3 (hno_after1 3 (by omega) (by rw [hS3]; decide))
          have hS4 : rolloutState θ e 4 = .perp := by rw [rolloutState_succ_of_SA θ e hSA3]; rfl
          have hG_g0 : firstVisitReturn θ e ⟨.g, 0⟩ = r_g + unitNoise (e (some (1, 3))) + gamma ^ 2 * r_e := by
            rw [firstVisitReturn_of_first θ e ⟨.g, 0⟩ 1 hSA1' (fun k hk => by interval_cases k; rw [hSA0]; simp)]
            rw [rolloutReturn_step_eq, rolloutReward_of_SA θ e hSA1',
              rolloutReturn_step_eq, rolloutReward_of_SA θ e hSA2,
              rolloutReturn_step_eq, rolloutReward_of_SA θ e hSA3,
              rolloutReturn_of_perp θ e hS4]
            simp only [realizedReward, ↓reduceIte, mul_zero, add_zero, zero_add,
              show (1 : Action .g) ≠ 0 by decide]
            ring
          have hG_s0 : firstVisitReturn θ e ⟨.s, 0⟩ = gamma * (r_g + unitNoise (e (some (1, 3))) + gamma ^ 2 * r_e) := by
            rw [firstVisitReturn_of_first θ e ⟨.s, 0⟩ 0 hSA0 (fun k hk => by omega)]
            rw [rolloutReturn_step_eq, rolloutReward_of_SA θ e hSA0,
              rolloutReturn_step_eq, rolloutReward_of_SA θ e hSA1',
              rolloutReturn_step_eq, rolloutReward_of_SA θ e hSA2,
              rolloutReturn_step_eq, rolloutReward_of_SA θ e hSA3,
              rolloutReturn_of_perp θ e hS4]
            simp only [realizedReward, ↓reduceIte, mul_zero, add_zero, zero_add,
              show (1 : Action .g) ≠ 0 by decide]
            ring
          have hJX1 : J_X_ind t ω = 1 := by
            unfold J_X_ind; rw [if_pos ⟨hSA0, hSA1'⟩]
          have hnv_sj : ∀ j ∈ subActions, ¬ visited θ e ⟨.s, j⟩ := fun j hj =>
            not_visited_of_perp_at (by simp) hS4 fun m hm => by
              interval_cases m
              · rw [hSA0]; intro heq; exact (mem_subActions_iff j).mp hj (by simp at heq; exact heq.symm)
              · rw [hSA1']; simp
              · rw [hSA2]; intro heq; exact (mem_subActions_iff j).mp hj (by simp at heq; exact heq.symm)
              · rw [hSA3]; simp
          rw [delta_X_eq, delta_W_eq, firstVisitInd_of_visited θ e ⟨.s, 0⟩ ⟨0, hSA0⟩, one_mul, hG_s0,
            firstVisitInd_of_visited θ e ⟨.g, 0⟩ ⟨1, hSA1'⟩, one_mul, hG_g0, hJX1]
          have hxi := abs_le.mp (abs_unitNoise_le_eta (e (some (1, 3))))
          have hX_nn : 0 ≤ gamma * (r_g + unitNoise (e (some (1, 3))) + gamma ^ 2 * r_e) - q_s_star := by
            rw [q_s_star_val]; unfold gamma r_g eta r_e at *; linarith
          have hX_le1 : gamma * (r_g + unitNoise (e (some (1, 3))) + gamma ^ 2 * r_e) - q_s_star ≤ 1 := by
            rw [q_s_star_val]; unfold gamma r_g eta r_e at *; linarith
          have hW_nn : 0 ≤ r_g + unitNoise (e (some (1, 3))) + gamma ^ 2 * r_e - r_e := by
            unfold gamma r_g eta r_e at *; linarith
          refine ⟨hX_nn, hX_le1, hW_nn, fun j hj => ?_, fun j hj hv => absurd hv (hnv_sj j hj)⟩
          rw [delta_Y_eq, firstVisitInd_of_not_visited θ e ⟨.s, j⟩ (hnv_sj j hj), zero_mul]
        · -- a1 = 1: s -(0)-> g -(1)-> perp
          have hSA1' : rolloutSA θ e 1 = ⟨.g, 1⟩ := by rw [hSA1, ha1]
          exact h_s0_g1_perp hSA0 hSA1'

lemma lemma6_part1_opt {t : ℕ} {ω : Ω}
    (hopt : IsOpt t ω) (hB0 : B_bad t ω = 0)
    (hXpos : 0 < X_coord t ω) (hQ_ub : Q_alg t ω ⟨.s, 0⟩ - q_s_star ≤ 5 / 100) :
    0 ≤ X_coord (t + 1) ω - X_coord t ω ∧
    X_coord (t + 1) ω - X_coord t ω ≤ V_max_g ∧
    0 ≤ W_coord (t + 1) ω - W_coord t ω ∧
    (∀ j ∈ subActions, E_coord (t + 1) ω j - E_coord t ω j ≤ J_max) := by
  let θ := param_alg t ω
  let e := ω t
  have hno_exp : ¬ HasExploreBefore θ e L_prefix := by
    intro h
    have : B_bad t ω = 1 := by unfold B_bad; rw [if_pos (Or.inl ⟨hopt, h⟩)]
    omega
  have hMs : θ.Ms.1 = {0} := hopt.1
  have hMg : θ.Mg.1 = {0} := hopt.2
  have hQs0_gt : q_s_star < Q_alg t ω ⟨.s, 0⟩ := by
    unfold X_coord at hXpos
    by_contra hle
    have hnn : (0 : ℝ) ≤ (N_alg t ω ⟨.s, 0⟩ : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hJ_nn : 0 ≤ J_max := by linarith [J_max_bounds]
  have hV_nn : 0 ≤ V_max_g := by rw [V_max_g_val]; norm_num
  have h_no_exp_at : ∀ m < L_prefix, rolloutState θ e m ≠ .perp → rolloutExplore θ e m = false := by
    intro m hm hnp
    by_contra hne
    have htr : rolloutExplore θ e m = true := by cases hx : rolloutExplore θ e m <;> simp_all
    exact hno_exp ⟨m, hm, hnp, htr⟩
  -- Shared closure once we know G(s, 0) > q_s_star + 1 and G(g, 0) > r_e + 1 and visited (s,0), (g,0)
  have h_finish : ∀ (hv_s0 : visited θ e ⟨.s, 0⟩) (hv_g0 : visited θ e ⟨.g, 0⟩),
      q_s_star + 1 < firstVisitReturn θ e ⟨.s, 0⟩ →
      r_e + 1 < firstVisitReturn θ e ⟨.g, 0⟩ →
      0 ≤ X_coord (t + 1) ω - X_coord t ω ∧
      X_coord (t + 1) ω - X_coord t ω ≤ V_max_g ∧
      0 ≤ W_coord (t + 1) ω - W_coord t ω ∧
      (∀ j ∈ subActions, E_coord (t + 1) ω j - E_coord t ω j ≤ J_max) := by
    intro hv_s0 hv_g0 hGs0 hGg0
    have hdX : X_coord (t + 1) ω - X_coord t ω = firstVisitReturn θ e ⟨.s, 0⟩ - q_s_star := by
      rw [delta_X_eq, firstVisitInd_of_visited θ e ⟨.s, 0⟩ hv_s0, one_mul]
    have hdW : W_coord (t + 1) ω - W_coord t ω = firstVisitReturn θ e ⟨.g, 0⟩ - r_e := by
      rw [delta_W_eq, firstVisitInd_of_visited θ e ⟨.g, 0⟩ hv_g0, one_mul]
    have hGs0_ub : firstVisitReturn θ e ⟨.s, 0⟩ ≤ gamma * V_max_g := by
      unfold firstVisitReturn
      rw [dif_pos hv_s0]
      have hsp := Nat.find_spec hv_s0
      have hs : rolloutState θ e (Nat.find hv_s0) = .s := congrArg Sigma.fst hsp
      have hsup := rolloutReturn_le_superharmonic θ e (Nat.find hv_s0)
      rw [hs] at hsup
      exact hsup
    have hdX_ub : X_coord (t + 1) ω - X_coord t ω ≤ V_max_g := by
      rw [hdX]
      have hq : 0 ≤ q_s_star := by rw [q_s_star_val]; norm_num
      have hg1 : gamma ≤ 1 := le_of_lt gamma_mem.2
      nlinarith
    have hQ_inc : Q_alg t ω ⟨.s, 0⟩ ≤ Q_alg (t + 1) ω ⟨.s, 0⟩ := by
      rw [Q_alg_succ, if_pos hv_s0]
      have hden : (0 : ℝ) < (N_alg t ω ⟨.s, 0⟩ : ℝ) + 1 := by positivity
      rw [le_div_iff₀ hden]
      linarith
    refine ⟨by linarith, hdX_ub, by linarith, fun j hj => ?_⟩
    rw [delta_E_eq]
    have hterm2 : 0 ≤ (N_alg (t + 1) ω ⟨.s, j⟩ : ℝ) * (Q_alg (t + 1) ω ⟨.s, 0⟩ - Q_alg t ω ⟨.s, 0⟩) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hQ_inc)
    by_cases hvj : visited θ e ⟨.s, j⟩
    · rw [firstVisitInd_of_visited θ e ⟨.s, j⟩ hvj, one_mul]
      have hGj : firstVisitReturn θ e ⟨.s, j⟩ ≤ r_0 + eta + gamma * V_max_g := by
        unfold firstVisitReturn
        rw [dif_pos hvj]
        exact rolloutReturn_sj_le θ e ((mem_subActions_iff j).mp hj) (Nat.find_spec hvj)
      unfold J_max
      linarith
    · rw [firstVisitInd_of_not_visited θ e ⟨.s, j⟩ hvj, zero_mul]
      linarith
  cases hS0 : initState (e none) with
  | perp =>
    have h0 : rolloutState θ e 0 = .perp := hS0
    have hnv : ∀ p : SA, p.1 ≠ .perp → ¬ visited θ e p := fun p hp =>
      not_visited_of_perp_at hp h0 fun m hm => by omega
    have hQeq : Q_alg (t + 1) ω ⟨.s, 0⟩ = Q_alg t ω ⟨.s, 0⟩ := by
      rw [Q_alg_succ, if_neg (hnv ⟨.s, 0⟩ (by decide))]
    rw [delta_X_eq, delta_W_eq, firstVisitInd_of_not_visited θ e ⟨.s, 0⟩ (hnv ⟨.s, 0⟩ (by decide)),
      firstVisitInd_of_not_visited θ e ⟨.g, 0⟩ (hnv ⟨.g, 0⟩ (by decide)), zero_mul, zero_mul]
    refine ⟨le_rfl, hV_nn, le_rfl, fun j _ => ?_⟩
    rw [delta_E_eq, firstVisitInd_of_not_visited θ e ⟨.s, j⟩ (hnv ⟨.s, j⟩ (by simp)),
      hQeq, sub_self, mul_zero, zero_mul, sub_zero]
    exact hJ_nn
  | g =>
    -- Alternating g -> s -> g -> ... for all m < 440
    have halt : ∀ m < L_prefix,
        (Even m → rolloutState θ e m = .g ∧ rolloutSA θ e m = ⟨.g, 0⟩) ∧
        (Odd m → rolloutState θ e m = .s ∧ rolloutSA θ e m = ⟨.s, 0⟩) := by
      intro m
      induction m with
      | zero =>
        intro _
        have h0 : rolloutState θ e 0 = .g := hS0
        have hSA0 := rolloutSA_of_state_not_explore_g θ e hMg h0 (h_no_exp_at 0 (by decide) (by rw [h0]; decide))
        exact ⟨fun _ => ⟨h0, hSA0⟩, fun ho => by rcases ho with ⟨k, hk⟩; omega⟩
      | succ k ih =>
        intro hk1
        have hprev := ih (by omega)
        constructor
        · intro hev
          have hodd : Odd k := by rcases hev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
          have hSAk := (hprev.2 hodd).2
          have hSk1 : rolloutState θ e (k + 1) = .g := by rw [rolloutState_succ_of_SA θ e hSAk]; rfl
          have hSAk1 := rolloutSA_of_state_not_explore_g θ e hMg hSk1 (h_no_exp_at (k + 1) hk1 (by rw [hSk1]; decide))
          exact ⟨hSk1, hSAk1⟩
        · intro hodd
          have hev : Even k := by rcases hodd with ⟨r, hr⟩; exact ⟨r, by omega⟩
          have hSAk := (hprev.1 hev).2
          have hSk1 : rolloutState θ e (k + 1) = .s := by rw [rolloutState_succ_of_SA θ e hSAk]; rfl
          have hSAk1 := rolloutSA_of_state_not_explore_s θ e hMs hSk1 (h_no_exp_at (k + 1) hk1 (by rw [hSk1]; decide))
          exact ⟨hSk1, hSAk1⟩
    have hSA0 : rolloutSA θ e 0 = ⟨.g, 0⟩ := (halt 0 (by decide)).1 ⟨0, rfl⟩ |>.2
    have hSA1 : rolloutSA θ e 1 = ⟨.s, 0⟩ := (halt 1 (by decide)).2 odd_one |>.2
    have hGg0 : r_e + 1 < firstVisitReturn θ e ⟨.g, 0⟩ := by
      rw [firstVisitReturn_of_first θ e ⟨.g, 0⟩ 0 hSA0 (fun k hk => by omega)]
      unfold rolloutReturn rolloutReturnFrom
      simp only [zero_add]
      refine opt_prefix_438_lb (fun m => abs_rolloutRewardFrom_le θ (initState (e none)) e m)
        (fun i hi => ?_) (fun i hi => ?_)
      · have hSA := (halt (2 * i) (by unfold L_prefix; omega)).1 ⟨i, by omega⟩ |>.2
        change r_g - eta ≤ rolloutReward θ e (2 * i)
        rw [rolloutReward_of_SA θ e hSA]
        simp only [realizedReward, ↓reduceIte]
        linarith [(abs_le.mp (abs_unitNoise_le_eta (e (some (2 * i, 3))))).1]
      · have hSA := (halt (2 * i + 1) (by unfold L_prefix; omega)).2 ⟨i, rfl⟩ |>.2
        change 0 ≤ rolloutReward θ e (2 * i + 1)
        rw [rolloutReward_of_SA θ e hSA]
        simp [realizedReward]
    have hGs0 : q_s_star + 1 < firstVisitReturn θ e ⟨.s, 0⟩ := by
      rw [firstVisitReturn_of_first θ e ⟨.s, 0⟩ 1 hSA1 (fun k hk => by interval_cases k; rw [hSA0]; decide)]
      rw [rolloutReturn_step_eq, rolloutReward_of_SA θ e hSA1]
      simp only [realizedReward, ↓reduceIte, zero_add]
      unfold rolloutReturn rolloutReturnFrom
      refine opt_prefix_438_s0_lb (fun m => abs_rolloutRewardFrom_le θ (initState (e none)) e (2 + m))
        (fun i hi => ?_) (fun i hi => ?_)
      · have hSA := (halt (2 + 2 * i) (by unfold L_prefix; omega)).1 ⟨i + 1, by omega⟩ |>.2
        change r_g - eta ≤ rolloutReward θ e (2 + 2 * i)
        rw [rolloutReward_of_SA θ e hSA]
        simp only [realizedReward, ↓reduceIte]
        linarith [(abs_le.mp (abs_unitNoise_le_eta (e (some (2 + 2 * i, 3))))).1]
      · have hSA := (halt (2 + (2 * i + 1)) (by unfold L_prefix; omega)).2 ⟨i + 1, by omega⟩ |>.2
        change 0 ≤ rolloutReward θ e (2 + (2 * i + 1))
        rw [rolloutReward_of_SA θ e hSA]
        simp [realizedReward]
    exact h_finish ⟨1, hSA1⟩ ⟨0, hSA0⟩ hGs0 hGg0
  | s =>
    -- Alternating s -> g -> s -> ... for all m < 440
    have halt : ∀ m < L_prefix,
        (Even m → rolloutState θ e m = .s ∧ rolloutSA θ e m = ⟨.s, 0⟩) ∧
        (Odd m → rolloutState θ e m = .g ∧ rolloutSA θ e m = ⟨.g, 0⟩) := by
      intro m
      induction m with
      | zero =>
        intro _
        have h0 : rolloutState θ e 0 = .s := hS0
        have hSA0 := rolloutSA_of_state_not_explore_s θ e hMs h0 (h_no_exp_at 0 (by decide) (by rw [h0]; decide))
        exact ⟨fun _ => ⟨h0, hSA0⟩, fun ho => by rcases ho with ⟨k, hk⟩; omega⟩
      | succ k ih =>
        intro hk1
        have hprev := ih (by omega)
        constructor
        · intro hev
          have hodd : Odd k := by rcases hev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
          have hSAk := (hprev.2 hodd).2
          have hSk1 : rolloutState θ e (k + 1) = .s := by rw [rolloutState_succ_of_SA θ e hSAk]; rfl
          have hSAk1 := rolloutSA_of_state_not_explore_s θ e hMs hSk1 (h_no_exp_at (k + 1) hk1 (by rw [hSk1]; decide))
          exact ⟨hSk1, hSAk1⟩
        · intro hodd
          have hev : Even k := by rcases hodd with ⟨r, hr⟩; exact ⟨r, by omega⟩
          have hSAk := (hprev.1 hev).2
          have hSk1 : rolloutState θ e (k + 1) = .g := by rw [rolloutState_succ_of_SA θ e hSAk]; rfl
          have hSAk1 := rolloutSA_of_state_not_explore_g θ e hMg hSk1 (h_no_exp_at (k + 1) hk1 (by rw [hSk1]; decide))
          exact ⟨hSk1, hSAk1⟩
    have hSA0 : rolloutSA θ e 0 = ⟨.s, 0⟩ := (halt 0 (by decide)).1 ⟨0, rfl⟩ |>.2
    have hSA1 : rolloutSA θ e 1 = ⟨.g, 0⟩ := (halt 1 (by decide)).2 odd_one |>.2
    have hGg0 : r_e + 1 < firstVisitReturn θ e ⟨.g, 0⟩ := by
      rw [firstVisitReturn_of_first θ e ⟨.g, 0⟩ 1 hSA1 (fun k hk => by interval_cases k; rw [hSA0]; decide)]
      unfold rolloutReturn rolloutReturnFrom
      refine opt_prefix_438_lb (fun m => abs_rolloutRewardFrom_le θ (initState (e none)) e (1 + m))
        (fun i hi => ?_) (fun i hi => ?_)
      · have hSA := (halt (1 + 2 * i) (by unfold L_prefix; omega)).2 ⟨i, by omega⟩ |>.2
        change r_g - eta ≤ rolloutReward θ e (1 + 2 * i)
        rw [rolloutReward_of_SA θ e hSA]
        simp only [realizedReward, ↓reduceIte]
        linarith [(abs_le.mp (abs_unitNoise_le_eta (e (some (1 + 2 * i, 3))))).1]
      · have hSA := (halt (1 + (2 * i + 1)) (by unfold L_prefix; omega)).1 ⟨i + 1, by omega⟩ |>.2
        change 0 ≤ rolloutReward θ e (1 + (2 * i + 1))
        rw [rolloutReward_of_SA θ e hSA]
        simp [realizedReward]
    have hGs0 : q_s_star + 1 < firstVisitReturn θ e ⟨.s, 0⟩ := by
      rw [firstVisitReturn_of_first θ e ⟨.s, 0⟩ 0 hSA0 (fun k hk => by omega)]
      rw [rolloutReturn_step_eq, rolloutReward_of_SA θ e hSA0]
      simp only [realizedReward, ↓reduceIte, zero_add]
      unfold rolloutReturn rolloutReturnFrom
      refine opt_prefix_438_s0_lb (fun m => abs_rolloutRewardFrom_le θ (initState (e none)) e (1 + m))
        (fun i hi => ?_) (fun i hi => ?_)
      · have hSA := (halt (1 + 2 * i) (by unfold L_prefix; omega)).2 ⟨i, by omega⟩ |>.2
        change r_g - eta ≤ rolloutReward θ e (1 + 2 * i)
        rw [rolloutReward_of_SA θ e hSA]
        simp only [realizedReward, ↓reduceIte]
        linarith [(abs_le.mp (abs_unitNoise_le_eta (e (some (1 + 2 * i, 3))))).1]
      · have hSA := (halt (1 + (2 * i + 1)) (by unfold L_prefix; omega)).1 ⟨i + 1, by omega⟩ |>.2
        change 0 ≤ rolloutReward θ e (1 + (2 * i + 1))
        rw [rolloutReward_of_SA θ e hSA]
        simp [realizedReward]
    exact h_finish ⟨0, hSA0⟩ ⟨1, hSA1⟩ hGs0 hGg0

lemma lemma6_part1_crash {t : ℕ} {ω : Ω}
    (hcr : IsCrash t ω) (hB0 : B_bad t ω = 0) (hXpos : 0 < X_coord t ω) :
    X_coord (t + 1) ω - X_coord t ω = 0 ∧
    (∀ j ∈ subActions, Y_coord (t + 1) ω j - Y_coord t ω j ≤ 0 ∧
      E_coord (t + 1) ω j - E_coord t ω j ≤ 0) := by
  let θ := param_alg t ω
  let e := ω t
  rcases hcr with ⟨⟨j₀, hj₀, hMs⟩, hMg⟩
  have hno_exp : ¬ HasAnyExplore θ e := by
    intro h
    have : B_bad t ω = 1 := by unfold B_bad; rw [if_pos (Or.inr ⟨Or.inl ⟨⟨j₀, hj₀, hMs⟩, hMg⟩, h⟩)]
    omega
  have h_no_exp_at : ∀ m : ℕ, rolloutState θ e m ≠ .perp → rolloutExplore θ e m = false := by
    intro m hnp
    by_contra hne
    have htr : rolloutExplore θ e m = true := by cases hx : rolloutExplore θ e m <;> simp_all
    exact hno_exp ⟨m, hnp, htr⟩
  -- At EVERY step m, rolloutSA is either (s, j0), (g, 0), or (perp, 0)!
  have hSA_det : ∀ m : ℕ,
      (rolloutState θ e m = .s → rolloutSA θ e m = ⟨.s, j₀⟩) ∧
      (rolloutState θ e m = .g → rolloutSA θ e m = ⟨.g, 0⟩) := fun m =>
    ⟨fun hs => rolloutSA_of_state_not_explore_s θ e hMs hs (h_no_exp_at m (by rw [hs]; decide)),
     fun hg => rolloutSA_of_state_not_explore_g θ e hMg hg (h_no_exp_at m (by rw [hg]; decide))⟩
  have hnv_s0 : ¬ visited θ e ⟨.s, 0⟩ := by
    rintro ⟨m, hm⟩
    have hm' : rolloutSA θ e m = ⟨.s, 0⟩ := hm
    have hs : rolloutState θ e m = .s := congrArg Sigma.fst hm'
    have h1 := (hSA_det m).1 hs
    rw [hm'] at h1
    exact hj₀ (by simp at h1; exact h1.symm)
  have hnv_other : ∀ j ∈ subActions, j ≠ j₀ → ¬ visited θ e ⟨.s, j⟩ := by
    rintro j _ hne ⟨m, hm⟩
    have hm' : rolloutSA θ e m = ⟨.s, j⟩ := hm
    have hs : rolloutState θ e m = .s := congrArg Sigma.fst hm'
    have h1 := (hSA_det m).1 hs
    rw [hm'] at h1
    exact hne (by simp at h1; exact h1)
  have hQeq : Q_alg (t + 1) ω ⟨.s, 0⟩ = Q_alg t ω ⟨.s, 0⟩ := by
    rw [Q_alg_succ, if_neg hnv_s0]
  have hQs0_gt : q_s_star < Q_alg t ω ⟨.s, 0⟩ := by
    unfold X_coord at hXpos
    by_contra hle
    have hnn : (0 : ℝ) ≤ (N_alg t ω ⟨.s, 0⟩ : ℝ) := Nat.cast_nonneg _
    nlinarith
  constructor
  · rw [delta_X_eq, firstVisitInd_of_not_visited θ e ⟨.s, 0⟩ hnv_s0, zero_mul]
  · intro j hj
    by_cases hjj : j = j₀
    · subst hjj
      by_cases hv : visited θ e ⟨.s, j⟩
      · -- Group rolloutReturn θ e (Nat.find hv) into pairs (2i, 2i+1)!
        let m₀ := Nat.find hv
        have hm0_s : rolloutState θ e m₀ = .s := congrArg Sigma.fst (Nat.find_spec hv)
        have hstate_even : ∀ i : ℕ, rolloutState θ e (m₀ + 2 * i) = .s ∨ rolloutState θ e (m₀ + 2 * i) = .perp := by
          intro i
          induction i with
          | zero => left; simpa using hm0_s
          | succ k ih =>
            rcases ih with hs | hp
            · have hSA := (hSA_det (m₀ + 2 * k)).1 hs
              have hnext : rolloutState θ e (m₀ + 2 * k + 1) = .g ∨ rolloutState θ e (m₀ + 2 * k + 1) = .perp := by
                rw [rolloutState_succ_of_SA θ e hSA]
                simp only [stepNext, hj₀, ↓reduceIte]
                split_ifs <;> simp
              rcases hnext with hg | hp1
              · left
                have hSA1 := (hSA_det (m₀ + 2 * k + 1)).2 hg
                rw [show m₀ + 2 * (k + 1) = (m₀ + 2 * k + 1) + 1 by omega, rolloutState_succ_of_SA θ e hSA1]; rfl
              · right; exact rolloutState_perp_of_ge θ e hp1 (by omega)
            · right; exact rolloutState_perp_of_ge θ e hp (by omega)
        have hpair_le : ∀ i : ℕ,
            gamma ^ (2 * i) * rolloutReward θ e (m₀ + 2 * i) +
            gamma ^ (2 * i + 1) * rolloutReward θ e (m₀ + 2 * i + 1) ≤ 0 := by
          intro i
          rcases hstate_even i with hs | hp
          · have hSA := (hSA_det (m₀ + 2 * i)).1 hs
            have hr0 : rolloutReward θ e (m₀ + 2 * i) ≤ r_0 + eta := by
              rw [rolloutReward_of_SA θ e hSA]
              simp only [realizedReward, hj₀, ↓reduceIte]
              linarith [(abs_le.mp (abs_unitNoise_le_eta (e (some (m₀ + 2 * i, 3))))).2]
            have hr1 : rolloutReward θ e (m₀ + 2 * i + 1) ≤ r_g + eta := by
              have hnext : rolloutState θ e (m₀ + 2 * i + 1) = .g ∨ rolloutState θ e (m₀ + 2 * i + 1) = .perp := by
                rw [rolloutState_succ_of_SA θ e hSA]
                simp only [stepNext, hj₀, ↓reduceIte]
                split_ifs <;> simp
              rcases hnext with hg | hp1
              · rw [rolloutReward_of_SA θ e ((hSA_det _).2 hg)]
                simp only [realizedReward, ↓reduceIte]
                linarith [(abs_le.mp (abs_unitNoise_le_eta (e (some (m₀ + 2 * i + 1, 3))))).2]
              · rw [rolloutReward_of_perp θ e hp1]; norm_num [r_g, eta]
            have hcycle : r_0 + eta + gamma * (r_g + eta) ≤ 0 := by norm_num [r_0, eta, gamma, r_g]
            have hg2 : 0 ≤ gamma ^ (2 * i) := pow_nonneg (le_of_lt gamma_pos) _
            have hg1 : 0 ≤ gamma ^ (2 * i + 1) := pow_nonneg (le_of_lt gamma_pos) _
            have hpow : gamma ^ (2 * i + 1) = gamma ^ (2 * i) * gamma := pow_succ _ _
            rw [hpow] at hg1 ⊢
            nlinarith
          · have hp1 := rolloutState_perp_of_ge θ e hp (by omega : m₀ + 2 * i ≤ m₀ + 2 * i + 1)
            rw [rolloutReward_of_perp θ e hp, rolloutReward_of_perp θ e hp1]
            simp
        have hret_le : firstVisitReturn θ e ⟨.s, j⟩ ≤ 0 := by
          unfold firstVisitReturn
          rw [dif_pos hv]
          change rolloutReturn θ e m₀ ≤ 0
          let f : ℕ → ℝ := fun r => gamma ^ r * rolloutReward θ e (m₀ + r)
          have hsum : Summable f :=
            summable_discounted_bounded (fun r => abs_rolloutRewardFrom_le θ (initState (e none)) e (m₀ + r))
          have heven_sum : Summable (fun i : ℕ => f (2 * i)) :=
            hsum.comp_injective (fun a b h => by omega)
          have hodd_sum : Summable (fun i : ℕ => f (2 * i + 1)) :=
            hsum.comp_injective (fun a b h => by omega)
          have hsplit : ∑' i : ℕ, f (2 * i) + ∑' i : ℕ, f (2 * i + 1) = ∑' r : ℕ, f r :=
            tsum_even_add_odd heven_sum hodd_sum
          change ∑' r : ℕ, f r ≤ 0
          rw [← hsplit, ← heven_sum.tsum_add hodd_sum]
          refine tsum_nonpos fun i => ?_
          dsimp only [f]
          simpa [add_assoc] using hpair_le i
        have hqpos : 0 < q_s_star := by rw [q_s_star_val]; norm_num
        rw [delta_Y_eq, delta_E_eq, firstVisitInd_of_visited θ e ⟨.s, j⟩ hv, one_mul, one_mul,
          hQeq, sub_self, mul_zero, sub_zero]
        exact ⟨by linarith, by linarith⟩
      · rw [delta_Y_eq, delta_E_eq, firstVisitInd_of_not_visited θ e ⟨.s, j⟩ hv, zero_mul, zero_mul,
          hQeq, sub_self, mul_zero, sub_zero]
        exact ⟨le_rfl, le_rfl⟩
    · have hnv := hnv_other j hj hjj
      rw [delta_Y_eq, delta_E_eq, firstVisitInd_of_not_visited θ e ⟨.s, j⟩ hnv, zero_mul, zero_mul,
        hQeq, sub_self, mul_zero, sub_zero]
      exact ⟨le_rfl, le_rfl⟩

lemma lemma6_part1_case4 {t : ℕ} {ω : Ω} {j₀ : Action .s}
    (hj₀ : j₀ ∈ subActions) (hMs : (param_alg t ω).Ms.1 = {j₀}) (hMg : (param_alg t ω).Mg.1 = {1})
    (hB0 : B_bad t ω = 0) (hXpos : 0 < X_coord t ω) :
    X_coord (t + 1) ω - X_coord t ω = 0 ∧
    W_coord (t + 1) ω - W_coord t ω = 0 ∧
    (∀ j ∈ subActions, j ≠ j₀ →
      Y_coord (t + 1) ω j - Y_coord t ω j = 0 ∧ E_coord (t + 1) ω j - E_coord t ω j = 0) ∧
    (initState (ω t none) ≠ .s →
      Y_coord (t + 1) ω j₀ - Y_coord t ω j₀ = 0 ∧ E_coord (t + 1) ω j₀ - E_coord t ω j₀ = 0) ∧
    (initState (ω t none) = .s →
      -B_max_Y_se ≤ Y_coord (t + 1) ω j₀ - Y_coord t ω j₀ ∧
      Y_coord (t + 1) ω j₀ - Y_coord t ω j₀ ≤ -B_min_se ∧
      E_coord (t + 1) ω j₀ - E_coord t ω j₀ < -B_min_se) := by
  let θ := param_alg t ω
  let e := ω t
  have hj0_ne : j₀ ≠ 0 := (mem_subActions_iff j₀).mp hj₀
  have h4 : IsCase4 t ω := ⟨⟨j₀, hj0_ne, hMs⟩, hMg⟩
  have hno_exp : ¬ HasAnyExplore θ e := by
    intro h
    have : B_bad t ω = 1 := by unfold B_bad; rw [if_pos (Or.inr ⟨Or.inr h4, h⟩)]
    omega
  have h_no_exp_at : ∀ m : ℕ, rolloutState θ e m ≠ .perp → rolloutExplore θ e m = false := by
    intro m hnp
    by_contra hne
    have htr : rolloutExplore θ e m = true := by cases hx : rolloutExplore θ e m <;> simp_all
    exact hno_exp ⟨m, hnp, htr⟩
  have hSA_det : ∀ m : ℕ,
      (rolloutState θ e m = .s → rolloutSA θ e m = ⟨.s, j₀⟩) ∧
      (rolloutState θ e m = .g → rolloutSA θ e m = ⟨.g, 1⟩) := fun m =>
    ⟨fun hs => rolloutSA_of_state_not_explore_s θ e hMs hs (h_no_exp_at m (by rw [hs]; decide)),
     fun hg => rolloutSA_of_state_not_explore_g θ e hMg hg (h_no_exp_at m (by rw [hg]; decide))⟩
  have hnv_s0 : ¬ visited θ e ⟨.s, 0⟩ := by
    rintro ⟨m, hm⟩
    have hm' : rolloutSA θ e m = ⟨.s, 0⟩ := hm
    have h1 := (hSA_det m).1 (congrArg Sigma.fst hm')
    rw [hm'] at h1
    exact hj0_ne (by simp at h1; exact h1.symm)
  have hnv_g0 : ¬ visited θ e ⟨.g, 0⟩ := by
    rintro ⟨m, hm⟩
    have hm' : rolloutSA θ e m = ⟨.g, 0⟩ := hm
    have h1 := (hSA_det m).2 (congrArg Sigma.fst hm')
    rw [hm'] at h1
    simp at h1
  have hnv_other : ∀ j ∈ subActions, j ≠ j₀ → ¬ visited θ e ⟨.s, j⟩ := by
    rintro j _ hne ⟨m, hm⟩
    have hm' : rolloutSA θ e m = ⟨.s, j⟩ := hm
    have h1 := (hSA_det m).1 (congrArg Sigma.fst hm')
    rw [hm'] at h1
    exact hne (by simp at h1; exact h1)
  have hQeq : Q_alg (t + 1) ω ⟨.s, 0⟩ = Q_alg t ω ⟨.s, 0⟩ := by
    rw [Q_alg_succ, if_neg hnv_s0]
  have hQs0_gt : q_s_star < Q_alg t ω ⟨.s, 0⟩ := by
    unfold X_coord at hXpos
    by_contra hle
    have hnn : (0 : ℝ) ≤ (N_alg t ω ⟨.s, 0⟩ : ℝ) := Nat.cast_nonneg _
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [delta_X_eq, firstVisitInd_of_not_visited θ e ⟨.s, 0⟩ hnv_s0, zero_mul]
  · rw [delta_W_eq, firstVisitInd_of_not_visited θ e ⟨.g, 0⟩ hnv_g0, zero_mul]
  · intro j hj hne
    rw [delta_Y_eq, delta_E_eq, firstVisitInd_of_not_visited θ e ⟨.s, j⟩ (hnv_other j hj hne),
      zero_mul, zero_mul, hQeq, sub_self, mul_zero, sub_zero]
    exact ⟨rfl, rfl⟩
  · intro hnes
    have hnv_j0 : ¬ visited θ e ⟨.s, j₀⟩ := by
      cases hS0 : initState (e none) with
      | s => exact absurd hS0 hnes
      | perp => exact not_visited_of_perp_at (N := 0) (by simp) hS0 fun m hm => by omega
      | g =>
        have hSA0 := (hSA_det 0).2 hS0
        have hS1 : rolloutState θ e 1 = .perp := by rw [rolloutState_succ_of_SA θ e hSA0]; rfl
        exact not_visited_of_perp_at (N := 1) (by simp) hS1 fun m hm => by interval_cases m; rw [hSA0]; simp
    rw [delta_Y_eq, delta_E_eq, firstVisitInd_of_not_visited θ e ⟨.s, j₀⟩ hnv_j0,
      zero_mul, zero_mul, hQeq, sub_self, mul_zero, sub_zero]
    exact ⟨rfl, rfl⟩
  · intro hS0
    have hSA0 := (hSA_det 0).1 hS0
    have hS1_case : rolloutState θ e 1 = .g ∨ rolloutState θ e 1 = .perp := by
      rw [rolloutState_succ_of_SA θ e hSA0]
      simp only [stepNext, hj0_ne, ↓reduceIte]
      split_ifs <;> simp
    have hret1_bounds : 0 ≤ rolloutReturn θ e 1 ∧ rolloutReturn θ e 1 ≤ r_e := by
      rcases hS1_case with h1g | h1p
      · have hSA1 := (hSA_det 1).2 h1g
        have hS2 : rolloutState θ e 2 = .perp := by rw [rolloutState_succ_of_SA θ e hSA1]; rfl
        rw [rolloutReturn_step_eq, rolloutReward_of_SA θ e hSA1, rolloutReturn_of_perp θ e hS2]
        simp only [realizedReward, mul_zero, add_zero]
        exact ⟨by norm_num [r_e], le_rfl⟩
      · rw [rolloutReturn_of_perp θ e h1p]
        exact ⟨le_rfl, by norm_num [r_e]⟩
    have hG_eq : firstVisitReturn θ e ⟨.s, j₀⟩ =
        r_0 + unitNoise (e (some (0, 3))) + gamma * rolloutReturn θ e 1 := by
      rw [firstVisitReturn_of_first θ e ⟨.s, j₀⟩ 0 hSA0 (fun k hk => by omega),
        rolloutReturn_step_eq, rolloutReward_of_SA θ e hSA0]
      simp [realizedReward, hj0_ne]
    have hxi := abs_le.mp (abs_unitNoise_le_eta (e (some (0, 3))))
    have hG_lb : r_0 - eta ≤ firstVisitReturn θ e ⟨.s, j₀⟩ := by
      rw [hG_eq]
      have : 0 ≤ gamma * rolloutReturn θ e 1 := mul_nonneg (le_of_lt gamma_pos) hret1_bounds.1
      linarith
    have hG_ub : firstVisitReturn θ e ⟨.s, j₀⟩ ≤ r_0 + eta + q_s_star := by
      rw [hG_eq]
      unfold q_s_star
      have : gamma * rolloutReturn θ e 1 ≤ gamma * r_e :=
        mul_le_mul_of_nonneg_left hret1_bounds.2 (le_of_lt gamma_pos)
      linarith
    rw [delta_Y_eq, delta_E_eq, firstVisitInd_of_visited θ e ⟨.s, j₀⟩ ⟨0, hSA0⟩, one_mul,
      hQeq, sub_self, mul_zero, sub_zero]
    unfold B_max_Y_se B_min_se
    exact ⟨by linarith, by linarith, by linarith⟩

-- Section 6.4: Lemma 6(2) — Deterministic bounds on X_k, W_k, E_{k,j}, H_k

lemma lemma6_part2 {n : ℕ} {ω : Ω}
    (hE : ω ∈ E_init) (hnt : (n : ℕ∞) ≤ tau ω)
    (hclean : ∀ t ∈ Finset.Ico k0 n, B_bad t ω = 0 ∧ D_dbl t ω = 0) :
    ∀ k ∈ Finset.Icc k0 n,
      X_coord k0 ω ≤ X_coord k ω ∧
      0 < X_coord k ω ∧
      -(r_e + B_max) ≤ W_coord k ω ∧
      (∀ j ∈ subActions, E_coord k ω j < J_max) ∧
      -H_pot k ω ≤ H_low := by
  have hX0_pos : 0 < X_coord k0 ω := hE.2.2.2.2.2.2.2.1
  -- First prove X_k >= X_{k0}, W_k >= -(r_e + B_max), E_{k,j} < J_max by induction on d = k - k0
  have hind : ∀ d : ℕ, k0 + d ≤ n →
      X_coord k0 ω ≤ X_coord (k0 + d) ω ∧
      -(r_e + B_max) ≤ W_coord (k0 + d) ω ∧
      (∀ j ∈ subActions, E_coord (k0 + d) ω j < J_max) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [add_zero]
      refine ⟨le_rfl, hE.2.2.2.2.2.2.2.2.2.1, fun j hj => ?_⟩
      rw [E_coord_eq_Y_sub]
      have hYj : Y_coord k0 ω j < 0 := hE.2.2.2.2.2.2.2.2.2.2.2.1 j hj
      have hQ0 : q_s_star < Q_alg k0 ω ⟨.s, 0⟩ := by
        unfold X_coord at hX0_pos
        by_contra hle; have : (0 : ℝ) ≤ (N_alg k0 ω ⟨.s, 0⟩ : ℝ) := Nat.cast_nonneg _; nlinarith
      have hnn : 0 ≤ (N_alg k0 ω ⟨.s, j⟩ : ℝ) * (Q_alg k0 ω ⟨.s, 0⟩ - q_s_star) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      have hJpos : 0 < J_max := by linarith [J_max_bounds]
      linarith
    | succ r ih =>
      intro hrn
      have hr_le : k0 + r ≤ n := by omega
      obtain ⟨hX_ih, hW_ih, hE_ih⟩ := ih hr_le
      let t := k0 + r
      have ht_mem : t ∈ Finset.Ico k0 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hInv_t : AllInv t ω := (le_tau_iff n ω).mp hnt t ht_mem
      have hcl_t := hclean t ht_mem
      have hstar_t := star_bounds hE (by omega : k0 ≤ t)
        (le_trans (Nat.cast_le.mpr (by omega : t ≤ n)) hnt)
      have hX_t_pos : 0 < X_coord t ω := lt_of_lt_of_le hX0_pos hX_ih
      have hreg := regimes_exhaustive hInv_t.2.2.2.2.1 hInv_t.2.2.2.2.2.1
      have hsigns := regime_coord_signs hE (by omega : k0 ≤ t)
      -- First prove X_{t+1} >= X_t in all 4 regimes
      have hX_mono : X_coord t ω ≤ X_coord (t + 1) ω := by
        rcases hreg with hw | ho | hc | h4
        · linarith [(lemma6_part1_wait hw hcl_t.2).1]
        · linarith [(lemma6_part1_opt ho hcl_t.1 hX_t_pos hstar_t.1).1]
        · linarith [(lemma6_part1_crash hc hcl_t.1 hX_t_pos).1]
        · rcases h4 with ⟨⟨j₀, hj₀, hMs⟩, hMg⟩
          linarith [(lemma6_part1_case4 ((mem_subActions_iff j₀).mpr hj₀) hMs hMg hcl_t.1 hX_t_pos).1]
      have hX_next : X_coord k0 ω ≤ X_coord (t + 1) ω := le_trans hX_ih hX_mono
      have hX_next_pos : 0 < X_coord (t + 1) ω := lt_of_lt_of_le hX0_pos hX_next
      -- Second prove W_{t+1} >= -(r_e + B_max)
      have hW_next : -(r_e + B_max) ≤ W_coord (t + 1) ω := by
        have hdW_lb : -(r_e + B_max) ≤ W_coord (t + 1) ω - W_coord t ω := by
          rw [delta_W_eq]
          unfold firstVisitInd
          split_ifs
          · rw [one_mul]; linarith [(abs_le.mp (abs_firstVisitReturn_le (param_alg t ω) (ω t) ⟨.g, 0⟩)).1]
          · rw [zero_mul, B_max_val]; norm_num [r_e]
        rcases hreg with hw | ho | hc | h4
        · linarith [(lemma6_part1_wait hw hcl_t.2).2.2.1]
        · linarith [(lemma6_part1_opt ho hcl_t.1 hX_t_pos hstar_t.1).2.2.1]
        · have hWpos : 0 < W_coord t ω := (hsigns.2.2.1 hc).1; linarith
        · rcases h4 with ⟨⟨j₀, hj₀, hMs⟩, hMg⟩
          linarith [(lemma6_part1_case4 ((mem_subActions_iff j₀).mpr hj₀) hMs hMg hcl_t.1 hX_t_pos).2.1]
      -- Third prove E_{t+1, j} < J_max for all j in subActions
      have hE_next : ∀ j ∈ subActions, E_coord (t + 1) ω j < J_max := by
        intro j hj
        rcases hreg with hw | ho | hc | h4
        · -- Wait regime
          have hEj_neg : E_coord t ω j < 0 := (hsigns.1 hw).2 j hj
          have hw1 := lemma6_part1_wait hw hcl_t.2
          by_cases hvj : visited (param_alg t ω) (ω t) ⟨.s, j⟩
          · have hnv0 := hw1.2.2.2.2 j hj hvj
            have hQeq : Q_alg (t + 1) ω ⟨.s, 0⟩ = Q_alg t ω ⟨.s, 0⟩ := by
              rw [Q_alg_succ, if_neg hnv0]
            have hYj_le : Y_coord (t + 1) ω j - Y_coord t ω j ≤ 0 := hw1.2.2.2.1 j hj
            have hQ0_gt : q_s_star < Q_alg t ω ⟨.s, 0⟩ := by
              unfold X_coord at hX_t_pos
              by_contra hle; have : (0 : ℝ) ≤ (N_alg t ω ⟨.s, 0⟩ : ℝ) := Nat.cast_nonneg _; nlinarith
            have hE_le : E_coord (t + 1) ω j - E_coord t ω j ≤ 0 := by
              rw [delta_E_eq, hQeq, sub_self, mul_zero, sub_zero,
                firstVisitInd_of_visited _ _ _ hvj, one_mul]
              rw [delta_Y_eq, firstVisitInd_of_visited _ _ _ hvj, one_mul] at hYj_le
              linarith
            have hJpos : 0 < J_max := by linarith [J_max_bounds]
            linarith
          · -- (s, j) not visited in wait!
            have hNj_eq : N_alg (t + 1) ω ⟨.s, j⟩ = N_alg t ω ⟨.s, j⟩ := by
              rw [N_alg_succ, if_neg hvj, add_zero]
            have hQ_next_gt : q_s_star < Q_alg (t + 1) ω ⟨.s, 0⟩ := by
              unfold X_coord at hX_next_pos
              by_contra hle; have : (0 : ℝ) ≤ (N_alg (t + 1) ω ⟨.s, 0⟩ : ℝ) := Nat.cast_nonneg _; nlinarith
            have hE_eq : E_coord (t + 1) ω j = E_coord t ω j +
                (N_alg t ω ⟨.s, j⟩ : ℝ) * (Q_alg t ω ⟨.s, 0⟩ - Q_alg (t + 1) ω ⟨.s, 0⟩) := by
              have hd := delta_E_eq t ω j
              rw [firstVisitInd_of_not_visited _ _ _ hvj, zero_mul, hNj_eq] at hd
              linarith
            have hdiff_le : (N_alg t ω ⟨.s, j⟩ : ℝ) * (Q_alg t ω ⟨.s, 0⟩ - Q_alg (t + 1) ω ⟨.s, 0⟩) ≤ 1 := by
              have h1 : (N_alg t ω ⟨.s, j⟩ : ℝ) * (Q_alg t ω ⟨.s, 0⟩ - Q_alg (t + 1) ω ⟨.s, 0⟩) ≤
                  (N_alg t ω ⟨.s, j⟩ : ℝ) * (Q_alg t ω ⟨.s, 0⟩ - q_s_star) :=
                mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
              exact le_trans h1 (hstar_t.2 j hj)
            have h1ltJ : (1 : ℝ) < J_max := by linarith [J_max_bounds]
            linarith
        · -- Opt regime
          have hEj_neg : E_coord t ω j < 0 := (hsigns.2.1 ho).2 j hj
          have hdE := (lemma6_part1_opt ho hcl_t.1 hX_t_pos hstar_t.1).2.2.2 j hj
          linarith
        · -- Crash regime
          have hdE := ((lemma6_part1_crash hc hcl_t.1 hX_t_pos).2 j hj).2
          linarith [hE_ih j hj]
        · -- Case 4 regime
          rcases h4 with ⟨⟨j₀, hj₀, hMs⟩, hMg⟩
          have hc4 := lemma6_part1_case4 ((mem_subActions_iff j₀).mpr hj₀) hMs hMg hcl_t.1 hX_t_pos
          have hdE : E_coord (t + 1) ω j - E_coord t ω j ≤ 0 := by
            by_cases hjj : j = j₀
            · subst hjj
              by_cases hs : initState (ω t none) = .s
              · have h1 := (hc4.2.2.2.2 hs).2.2
                have hB : 0 < B_min_se := by rw [B_min_se_val]; norm_num
                linarith
              · rw [(hc4.2.2.2.1 hs).2]
            · rw [(hc4.2.2.1 j hj hjj).2]
          linarith [hE_ih j hj]
      exact ⟨hX_next, hW_next, hE_next⟩
  intro k hk
  have hk0 : k0 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk0
  obtain ⟨hX, hW, hEj⟩ := hind d hkn
  have hstar_k := star_bounds hE (by omega : k0 ≤ k0 + d)
    (le_trans (Nat.cast_le.mpr hkn) hnt)
  have hY_ub : Y_sum (k0 + d) ω ≤ (K_sub : ℝ) * (J_max + 1) := by
    calc
      Y_sum (k0 + d) ω = ∑ j ∈ subActions, Y_coord (k0 + d) ω j := rfl
      _ ≤ ∑ _j ∈ subActions, (J_max + 1) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h1 := E_coord_eq_Y_sub (k0 + d) ω j
        have h2 := hEj j hj
        have h3 := hstar_k.2 j hj
        linarith
      _ = (K_sub : ℝ) * (J_max + 1) := by rw [Finset.sum_const, nsmul_eq_mul, card_subActions]
  have hH_lb : -H_pot (k0 + d) ω ≤ H_low := by
    unfold H_pot H_low alphaW betaY
    linarith
  exact ⟨hX, lt_of_lt_of_le hX0_pos hX, hW, hEj, hH_lb⟩

-- Section 6.5: Lemma 6(3) — Exact 7-line pigeonhole injection for Case 4

def case4NonEmptyCount (n : ℕ) (ω : Ω) (j : Action .s) : ℕ :=
  ∑ t ∈ Finset.Ico k0 n,
    if IsCase4 t ω ∧ (param_alg t ω).Ms.1 = {j} ∧ initState (ω t none) = .s then 1 else 0

lemma lemma6_part3 {n : ℕ} {ω : Ω}
    (hE : ω ∈ E_init) (hnt : (n : ℕ∞) ≤ tau ω)
    (hclean : ∀ t ∈ Finset.Ico k0 n, B_bad t ω = 0 ∧ D_dbl t ω = 0) :
    (∀ j ∈ subActions, case4NonEmptyCount n ω j ≤ T_cr n ω) ∧
    (∑ t ∈ Finset.Ico k0 n, if IsCase4 t ω then H_pot (t + 1) ω - H_pot t ω else 0) ≤
      betaY * (K_sub : ℝ) * B_max_Y_se * (T_cr n ω : ℝ) := by
  have hp2 := lemma6_part2 hE hnt hclean
  have hX0_pos : 0 < X_coord k0 ω := hE.2.2.2.2.2.2.2.1
  have hm_le : ∀ j ∈ subActions, case4NonEmptyCount n ω j ≤ T_cr n ω := by
    intro j hj
    let Sj := (Finset.Ico k0 n).filter fun t =>
      IsCase4 t ω ∧ (param_alg t ω).Ms.1 = {j} ∧ initState (ω t none) = .s
    let Scr := (Finset.Ico k0 n).filter fun t => IsCrash t ω
    have hSj_card : case4NonEmptyCount n ω j = Sj.card := by
      unfold case4NonEmptyCount Sj
      rw [Finset.card_filter]
    have hScr_card : T_cr n ω = Scr.card := by
      unfold T_cr Scr
      rw [Finset.card_filter]
    rw [hSj_card, hScr_card]
    -- Helper: Y_{w+1, j} < 0 for every w in Sj
    have hY_drop : ∀ w ∈ Sj, Y_coord (w + 1) ω j < 0 ∧ E_coord (w + 1) ω j < 0 := by
      intro w hw
      have hw_mem := (Finset.mem_filter.mp hw).1
      have hw_cond := (Finset.mem_filter.mp hw).2
      have hw_Icc : w ∈ Finset.Icc k0 n := Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hw_mem).1, le_of_lt (Finset.mem_Ico.mp hw_mem).2⟩
      have hEw : E_coord w ω j < J_max := (hp2 w hw_Icc).2.2.2.1 j hj
      have hXw : 0 < X_coord w ω := (hp2 w hw_Icc).2.1
      have hc4 := lemma6_part1_case4 hj hw_cond.2.1 hw_cond.1.2 (hclean w hw_mem).1 hXw
      have hdE : E_coord (w + 1) ω j - E_coord w ω j < -B_min_se := (hc4.2.2.2.2 hw_cond.2.2).2.2
      have hEw1 : E_coord (w + 1) ω j < -1 := by
        have := J_max_add_one_lt_B_min_se
        linarith
      have hstar_w1 := star_bounds hE (by have := (Finset.mem_Ico.mp hw_mem).1; omega : k0 ≤ w + 1)
        (le_trans (Nat.cast_le.mpr (by have := (Finset.mem_Ico.mp hw_mem).2; omega : w + 1 ≤ n)) hnt)
      have hYw1 : Y_coord (w + 1) ω j < 0 := by
        have h1 := E_coord_eq_Y_sub (w + 1) ω j
        have h2 := hstar_w1.2 j hj
        linarith
      exact ⟨hYw1, by linarith⟩
    -- Helper: for every w in Sj, k0 < w and Y_{w, j} > 0
    have hw_props : ∀ w ∈ Sj, k0 < w ∧ 0 < E_coord w ω j ∧ 0 < Y_coord w ω j ∧ W_coord w ω < 0 := by
      intro w hw
      have hw_mem := (Finset.mem_filter.mp hw).1
      have hw_cond := (Finset.mem_filter.mp hw).2
      have hw0 : k0 ≤ w := (Finset.mem_Ico.mp hw_mem).1
      have hsigns := regime_coord_signs hE hw0
      have hEw_pos : 0 < E_coord w ω j := (hsigns.2.2.2 hw_cond.1).2 j hj hw_cond.2.1
      have hWw_neg : W_coord w ω < 0 := (hsigns.2.2.2 hw_cond.1).1
      have hXw_pos : 0 < X_coord w ω := (hp2 w (Finset.mem_Icc.mpr ⟨hw0, le_of_lt (Finset.mem_Ico.mp hw_mem).2⟩)).2.1
      have hQ0_gt : q_s_star < Q_alg w ω ⟨.s, 0⟩ := by
        unfold X_coord at hXw_pos
        by_contra hle
        have hle' : Q_alg w ω ⟨.s, 0⟩ - q_s_star ≤ 0 := by linarith
        exact absurd hXw_pos (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle'))
      have hYw_pos : 0 < Y_coord w ω j := by
        have h1 := E_coord_eq_Y_sub w ω j
        have hnn : 0 ≤ (N_alg w ω ⟨.s, j⟩ : ℝ) * (Q_alg w ω ⟨.s, 0⟩ - q_s_star) :=
          mul_nonneg (Nat.cast_nonneg _) (by linarith)
        linarith
      have hne_k0 : w ≠ k0 := by
        intro heq; subst heq
        linarith [hE.2.2.2.2.2.2.2.2.2.2.2.1 j hj]
      exact ⟨by omega, hEw_pos, hYw_pos, hWw_neg⟩
    -- Define s(w) = max {t in [k0, w) : Y_{t, j} <= 0}
    let Aset (w : ℕ) : Finset ℕ := (Finset.Ico k0 w).filter fun t => Y_coord t ω j ≤ 0
    have hA_ne : ∀ w ∈ Sj, (Aset w).Nonempty := fun w hw =>
      ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, (hw_props w hw).1⟩,
        le_of_lt (hE.2.2.2.2.2.2.2.2.2.2.2.1 j hj)⟩⟩
    let sOf (w : ℕ) : ℕ := if h : (Aset w).Nonempty then (Aset w).max' h else k0
    -- For every w in Sj, sOf w is in [k0, w) and IsOpt (sOf w) ω, so W_{sOf w} > 0!
    have hs_props : ∀ w ∈ Sj, k0 ≤ sOf w ∧ sOf w < w ∧ 0 < W_coord (sOf w) ω := by
      intro w hw
      have hne := hA_ne w hw
      have hs_eq : sOf w = (Aset w).max' hne := dif_pos hne
      have hs_mem := Finset.max'_mem (Aset w) hne
      rw [← hs_eq] at hs_mem
      have hs_Ico := (Finset.mem_filter.mp hs_mem).1
      have hYs_le : Y_coord (sOf w) ω j ≤ 0 := (Finset.mem_filter.mp hs_mem).2
      have hs_ge : k0 ≤ sOf w := (Finset.mem_Ico.mp hs_Ico).1
      have hs_lt : sOf w < w := (Finset.mem_Ico.mp hs_Ico).2
      have hYs1_gt : 0 < Y_coord (sOf w + 1) ω j := by
        by_cases heq : sOf w + 1 = w
        · rw [heq]; exact (hw_props w hw).2.2.1
        · by_contra hle
          have hmem' : sOf w + 1 ∈ Aset w :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, le_of_not_gt hle⟩
          have hle_max := Finset.le_max' (Aset w) (sOf w + 1) hmem'
          rw [← hs_eq] at hle_max
          omega
      -- Since Y_{s+1} - Y_s > 0, step sOf w MUST be IsOpt!
      have hs_n : sOf w ∈ Finset.Ico k0 n :=
        Finset.mem_Ico.mpr ⟨hs_ge, lt_trans hs_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp hw).1).2⟩
      have hInv_s := (le_tau_iff n ω).mp hnt (sOf w) hs_n
      have hcl_s := hclean (sOf w) hs_n
      have hXs := (hp2 (sOf w) (Finset.mem_Icc.mpr ⟨hs_ge, le_of_lt (Finset.mem_Ico.mp hs_n).2⟩)).2.1
      have hreg_s := regimes_exhaustive hInv_s.2.2.2.2.1 hInv_s.2.2.2.2.2.1
      have hopt_s : IsOpt (sOf w) ω := by
        rcases hreg_s with hw' | ho' | hc' | h4'
        · exfalso; linarith [(lemma6_part1_wait hw' hcl_s.2).2.2.2.1 j hj]
        · exact ho'
        · exfalso; linarith [((lemma6_part1_crash hc' hcl_s.1 hXs).2 j hj).1]
        · exfalso
          rcases h4' with ⟨⟨j₁, hj₁, hMs⟩, hMg⟩
          have hc4 := lemma6_part1_case4 ((mem_subActions_iff j₁).mpr hj₁) hMs hMg hcl_s.1 hXs
          by_cases hjj : j = j₁
          · subst hjj
            by_cases hss : initState (ω (sOf w) none) = .s
            · have hB : 0 < B_min_se := by rw [B_min_se_val]; norm_num
              linarith [(hc4.2.2.2.2 hss).2.1]
            · linarith [(hc4.2.2.2.1 hss).1]
          · linarith [(hc4.2.2.1 j hj hjj).1]
      exact ⟨hs_ge, hs_lt, ((regime_coord_signs hE hs_ge).2.1 hopt_s).1⟩
    -- Define f(w) = max {t in [sOf w, w) : 0 < W_coord t ω}
    let Bset (w : ℕ) : Finset ℕ := (Finset.Ico (sOf w) w).filter fun t => 0 < W_coord t ω
    have hB_ne : ∀ w ∈ Sj, (Bset w).Nonempty := fun w hw =>
      ⟨sOf w, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, (hs_props w hw).2.1⟩, (hs_props w hw).2.2⟩⟩
    let f (w : ℕ) : ℕ := if h : (Bset w).Nonempty then (Bset w).max' h else k0
    -- Verify f maps Sj into Scr and is strictly increasing (hence injective!) on Sj
    have hf_props : ∀ w ∈ Sj, sOf w ≤ f w ∧ f w < w ∧ f w ∈ Scr := by
      intro w hw
      have hne := hB_ne w hw
      have hf_eq : f w = (Bset w).max' hne := dif_pos hne
      have hf_mem := Finset.max'_mem (Bset w) hne
      rw [← hf_eq] at hf_mem
      have hf_Ico := (Finset.mem_filter.mp hf_mem).1
      have hWf_pos : 0 < W_coord (f w) ω := (Finset.mem_filter.mp hf_mem).2
      have hf_ge_s : sOf w ≤ f w := (Finset.mem_Ico.mp hf_Ico).1
      have hf_lt_w : f w < w := (Finset.mem_Ico.mp hf_Ico).2
      have hf_ge_k0 : k0 ≤ f w := le_trans (hs_props w hw).1 hf_ge_s
      have hf_lt_n : f w < n := lt_trans hf_lt_w (Finset.mem_Ico.mp (Finset.mem_filter.mp hw).1).2
      have hWf1_le : W_coord (f w + 1) ω ≤ 0 := by
        by_cases heq : f w + 1 = w
        · rw [heq]; exact le_of_lt (hw_props w hw).2.2.2
        · by_contra hgt
          have hmem' : f w + 1 ∈ Bset w :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, lt_of_not_ge hgt⟩
          have hle_max := Finset.le_max' (Bset w) (f w + 1) hmem'
          rw [← hf_eq] at hle_max
          omega
      have hf_n : f w ∈ Finset.Ico k0 n := Finset.mem_Ico.mpr ⟨hf_ge_k0, hf_lt_n⟩
      have hInv_f := (le_tau_iff n ω).mp hnt (f w) hf_n
      have hcl_f := hclean (f w) hf_n
      have hXf := (hp2 (f w) (Finset.mem_Icc.mpr ⟨hf_ge_k0, le_of_lt hf_lt_n⟩)).2.1
      have hstar_f := star_bounds hE hf_ge_k0 (le_trans (Nat.cast_le.mpr (le_of_lt hf_lt_n)) hnt)
      have hsigns_f := regime_coord_signs hE hf_ge_k0
      have hcr_f : IsCrash (f w) ω := by
        rcases regimes_exhaustive hInv_f.2.2.2.2.1 hInv_f.2.2.2.2.2.1 with hw' | ho' | hc' | h4'
        · exfalso; linarith [(hsigns_f.1 hw').1]
        · exfalso; linarith [(lemma6_part1_opt ho' hcl_f.1 hXf hstar_f.1).2.2.1]
        · exact hc'
        · exfalso; linarith [(hsigns_f.2.2.2 h4').1]
      exact ⟨hf_ge_s, hf_lt_w, Finset.mem_filter.mpr ⟨hf_n, hcr_f⟩⟩
    have hf_mono : ∀ w₁ ∈ Sj, ∀ w₂ ∈ Sj, w₁ < w₂ → f w₁ < f w₂ := by
      intro w₁ hw₁ w₂ hw₂ hlt
      have hdrop := hY_drop w₁ hw₁
      have hne_succ : w₁ + 1 ≠ w₂ := by
        intro heq; rw [← heq] at hw₂
        linarith [(hw_props (w₁ + 1) hw₂).2.1, hdrop.2]
      have hw1_ge : k0 ≤ w₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hw₁).1).1
      have hmemA : w₁ + 1 ∈ Aset w₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, le_of_lt hdrop.1⟩
      have hs2_ge : w₁ + 1 ≤ sOf w₂ := by
        have hne := hA_ne w₂ hw₂
        have hs_eq : sOf w₂ = (Aset w₂).max' hne := dif_pos hne
        rw [hs_eq]
        exact Finset.le_max' (Aset w₂) (w₁ + 1) hmemA
      have hf1_lt : f w₁ < w₁ := (hf_props w₁ hw₁).2.1
      have hf2_ge : sOf w₂ ≤ f w₂ := (hf_props w₂ hw₂).1
      omega
    refine Finset.card_le_card_of_injOn f (fun w hw => (hf_props w hw).2.2) ?_
    intro w₁ hw₁ w₂ hw₂ hfeq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hfeq (ne_of_lt (hf_mono w₁ hw₁ w₂ hw₂ hlt))
    · exact absurd hfeq.symm (ne_of_lt (hf_mono w₂ hw₂ w₁ hw₁ hgt))
  -- Deduce the Case-4 potential sum bound
  refine ⟨hm_le, ?_⟩
  have hstep_le : ∀ t ∈ Finset.Ico k0 n,
      (if IsCase4 t ω then H_pot (t + 1) ω - H_pot t ω else 0) ≤
      ∑ j ∈ subActions,
        if IsCase4 t ω ∧ (param_alg t ω).Ms.1 = {j} ∧ initState (ω t none) = .s
        then betaY * B_max_Y_se else 0 := by
    intro t ht
    by_cases h4 : IsCase4 t ω
    · rw [if_pos h4]
      obtain ⟨⟨j₀, hj₀, hMs⟩, hMg⟩ := h4
      have hj0_mem : j₀ ∈ subActions := (mem_subActions_iff j₀).mpr hj₀
      have hXt := (hp2 t (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp ht).1, le_of_lt (Finset.mem_Ico.mp ht).2⟩)).2.1
      have hc4 := lemma6_part1_case4 hj0_mem hMs hMg (hclean t ht).1 hXt
      rw [delta_H_eq, hc4.2.1, mul_zero, zero_sub]
      have hYsum_eq : ∑ j ∈ subActions, (Y_coord (t + 1) ω j - Y_coord t ω j) =
          Y_coord (t + 1) ω j₀ - Y_coord t ω j₀ := by
        rw [Finset.sum_eq_single j₀]
        · intro j hj hne; exact (hc4.2.2.1 j hj hne).1
        · intro h; exact absurd hj0_mem h
      rw [hYsum_eq]
      have h4' : IsCase4 t ω := ⟨⟨j₀, hj₀, hMs⟩, hMg⟩
      have hrhs_eq : (∑ j ∈ subActions,
          if IsCase4 t ω ∧ (param_alg t ω).Ms.1 = {j} ∧ initState (ω t none) = .s
          then betaY * B_max_Y_se else 0) =
          if initState (ω t none) = .s then betaY * B_max_Y_se else 0 := by
        rw [Finset.sum_eq_single j₀]
        · exact if_congr (by simp only [h4', hMs, true_and]) rfl rfl
        · intro j _ hne
          rw [if_neg]
          rintro ⟨_, heq, _⟩
          have : j₀ ∈ ({j} : Finset (Action .s)) := (hMs.symm.trans heq) ▸ Finset.mem_singleton_self j₀
          exact hne (Finset.mem_singleton.mp this).symm
        · intro h; exact absurd hj0_mem h
      rw [hrhs_eq]
      by_cases hs : initState (ω t none) = .s
      · rw [if_pos hs]
        have h1 := (hc4.2.2.2.2 hs).1
        unfold betaY; linarith
      · rw [if_neg hs, (hc4.2.2.2.1 hs).1, mul_zero, neg_zero]
    · rw [if_neg h4]
      refine Finset.sum_nonneg fun j _ => ?_
      split_ifs
      · unfold betaY; rw [B_max_Y_se_val]; norm_num
      · exact le_rfl
  calc
    (∑ t ∈ Finset.Ico k0 n, if IsCase4 t ω then H_pot (t + 1) ω - H_pot t ω else 0)
        ≤ ∑ t ∈ Finset.Ico k0 n, ∑ j ∈ subActions,
            if IsCase4 t ω ∧ (param_alg t ω).Ms.1 = {j} ∧ initState (ω t none) = .s
            then betaY * B_max_Y_se else 0 := Finset.sum_le_sum hstep_le
    _ = ∑ j ∈ subActions, ∑ t ∈ Finset.Ico k0 n,
            if IsCase4 t ω ∧ (param_alg t ω).Ms.1 = {j} ∧ initState (ω t none) = .s
            then betaY * B_max_Y_se else 0 := Finset.sum_comm
    _ = ∑ j ∈ subActions, (case4NonEmptyCount n ω j : ℝ) * (betaY * B_max_Y_se) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold case4NonEmptyCount
        rw [Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> simp
    _ ≤ ∑ _j ∈ subActions, (T_cr n ω : ℝ) * (betaY * B_max_Y_se) := by
        refine Finset.sum_le_sum fun j hj => ?_
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm_le j hj)) ?_
        unfold betaY; rw [B_max_Y_se_val]; norm_num
    _ = betaY * (K_sub : ℝ) * B_max_Y_se * (T_cr n ω : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_subActions]
        ring

end PathwiseSection

end Stage_S06_Pathwise

-- ============================================================================
-- Stage S07_DriftsAndBadExp
-- ============================================================================
section Stage_S07_DriftsAndBadExp
open MeasureTheory Function
open scoped ENNReal

section DriftsAndBadExp
open Classical

-- Section 7.1: Elementary MVT power-sum comparison inequalities

lemma rpow_step_le_integral_neg_two_theta {t : ℕ} (ht : 2 ≤ t) :
    (t : ℝ) ^ (-(2 * theta)) ≤
      (1 / (2 * theta - 1)) * (((t - 1 : ℕ) : ℝ) ^ (1 - 2 * theta) - (t : ℝ) ^ (1 - 2 * theta)) := by
  have ht1 : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : ((t - 1 : ℕ) : ℝ) < (t : ℝ) := Nat.cast_lt.mpr (by omega)
  have hdiff : (t : ℝ) - ((t - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ t)]; norm_num
  let f : ℝ → ℝ := fun x => -(1 / (2 * theta - 1)) * x ^ (1 - 2 * theta)
  have hderiv : ∀ x ∈ Set.Icc ((t - 1 : ℕ) : ℝ) (t : ℝ),
      HasDerivAt f (x ^ (-(2 * theta))) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ht1 hx.1
    have hd := (Real.hasDerivAt_rpow_const (p := 1 - 2 * theta) (Or.inl (ne_of_gt hxpos))).const_mul
      (-(1 / (2 * theta - 1)))
    convert hd using 1
    have h1 : (1 - 2 * theta) - 1 = -(2 * theta) := by ring
    have h2 : -(1 / (2 * theta - 1)) * (1 - 2 * theta) = 1 := by norm_num [theta]
    rw [h1, ← mul_assoc, h2, one_mul]
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (fun x => x ^ (-(2 * theta))) hlt
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
  rw [hdiff, div_one] at hc_eq
  have hcpos : 0 < c := lt_trans ht1 hc_mem.1
  have hmono : (t : ℝ) ^ (-(2 * theta)) ≤ c ^ (-(2 * theta)) := by
    rw [Real.rpow_neg (le_of_lt ht0), Real.rpow_neg (le_of_lt hcpos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hcpos _)
      (Real.rpow_le_rpow (le_of_lt hcpos) (le_of_lt hc_mem.2) (by norm_num [theta]))
  have hfeq : f (t : ℝ) - f ((t - 1 : ℕ) : ℝ) =
      (1 / (2 * theta - 1)) * (((t - 1 : ℕ) : ℝ) ^ (1 - 2 * theta) - (t : ℝ) ^ (1 - 2 * theta)) := by
    dsimp only [f]; ring
  linarith

lemma sum_rpow_neg_two_theta_le {k₁ N : ℕ} (hk : 2 ≤ k₁) :
    ∑ t ∈ Finset.Ico k₁ N, (t : ℝ) ^ (-(2 * theta)) ≤
      ((k₁ - 1 : ℕ) : ℝ) ^ (1 - 2 * theta) / (2 * theta - 1) := by
  by_cases hlt : k₁ ≤ N
  · calc
      ∑ t ∈ Finset.Ico k₁ N, (t : ℝ) ^ (-(2 * theta))
          ≤ ∑ t ∈ Finset.Ico k₁ N,
              (1 / (2 * theta - 1)) * (((t - 1 : ℕ) : ℝ) ^ (1 - 2 * theta) - (t : ℝ) ^ (1 - 2 * theta)) :=
            Finset.sum_le_sum fun t ht => rpow_step_le_integral_neg_two_theta (le_trans hk (Finset.mem_Ico.mp ht).1)
      _ = (1 / (2 * theta - 1)) *
            ∑ t ∈ Finset.Ico k₁ N, (((t - 1 : ℕ) : ℝ) ^ (1 - 2 * theta) - (t : ℝ) ^ (1 - 2 * theta)) := by
            rw [Finset.mul_sum]
      _ = (1 / (2 * theta - 1)) *
            (((k₁ - 1 : ℕ) : ℝ) ^ (1 - 2 * theta) - ((N - 1 : ℕ) : ℝ) ^ (1 - 2 * theta)) := by
            congr 1
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt
            clear hlt
            induction d with
            | zero => simp
            | succ r ih =>
              rw [show k₁ + (r + 1) = (k₁ + r) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih]
              have h1 : k₁ + r + 1 - 1 = k₁ + r := by omega
              have h2 : k₁ + r - 1 + 1 = k₁ + r := by omega
              rw [h1]
              cases r with
              | zero => simp
              | succ s =>
                have h3 : k₁ + (s + 1) - 1 = k₁ + s := by omega
                rw [h3]; ring
      _ ≤ (1 / (2 * theta - 1)) * ((k₁ - 1 : ℕ) : ℝ) ^ (1 - 2 * theta) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num [theta])
            have hnn : 0 ≤ ((N - 1 : ℕ) : ℝ) ^ (1 - 2 * theta) := Real.rpow_nonneg (Nat.cast_nonneg _) _
            linarith
      _ = ((k₁ - 1 : ℕ) : ℝ) ^ (1 - 2 * theta) / (2 * theta - 1) := by ring
  · have hemp : Finset.Ico k₁ N = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num [theta])

lemma rpow_step_le_integral_neg_theta {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ) ^ (-theta) ≤
      (1 / (1 - theta)) * ((t : ℝ) ^ (1 - theta) - ((t - 1 : ℕ) : ℝ) ^ (1 - theta)) := by
  have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hlt : ((t - 1 : ℕ) : ℝ) < (t : ℝ) := Nat.cast_lt.mpr (by omega)
  have hdiff : (t : ℝ) - ((t - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub ht]; norm_num
  let f : ℝ → ℝ := fun x => (1 / (1 - theta)) * x ^ (1 - theta)
  have hcont : ContinuousOn f (Set.Icc ((t - 1 : ℕ) : ℝ) (t : ℝ)) := by
    refine ContinuousOn.mul continuousOn_const ?_
    exact (Real.continuous_rpow_const (by norm_num [theta] : (0 : ℝ) ≤ 1 - theta)).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo ((t - 1 : ℕ) : ℝ) (t : ℝ),
      HasDerivAt f (x ^ (-theta)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg _) hx.1
    have hd := (Real.hasDerivAt_rpow_const (p := 1 - theta) (Or.inl (ne_of_gt hxpos))).const_mul
      (1 / (1 - theta))
    convert hd using 1
    have h1 : (1 - theta) - 1 = -theta := by ring
    have h2 : (1 / (1 - theta)) * (1 - theta) = 1 := by norm_num [theta]
    rw [h1, ← mul_assoc, h2, one_mul]
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (fun x => x ^ (-theta)) hlt hcont hderiv
  rw [hdiff, div_one] at hc_eq
  have hcpos : 0 < c := lt_of_le_of_lt (Nat.cast_nonneg _) hc_mem.1
  have hmono : (t : ℝ) ^ (-theta) ≤ c ^ (-theta) := by
    rw [Real.rpow_neg (le_of_lt ht0), Real.rpow_neg (le_of_lt hcpos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hcpos _)
      (Real.rpow_le_rpow (le_of_lt hcpos) (le_of_lt hc_mem.2) (by norm_num [theta]))
  have hfeq : f (t : ℝ) - f ((t - 1 : ℕ) : ℝ) =
      (1 / (1 - theta)) * ((t : ℝ) ^ (1 - theta) - ((t - 1 : ℕ) : ℝ) ^ (1 - theta)) := by
    dsimp only [f]; ring
  linarith

lemma sum_rpow_neg_theta_le {k₁ k : ℕ} (hk : 1 ≤ k₁) :
    ∑ t ∈ Finset.Ico k₁ k, (t : ℝ) ^ (-theta) ≤ (k : ℝ) ^ (1 - theta) / (1 - theta) := by
  by_cases hle : k₁ ≤ k
  · calc
      ∑ t ∈ Finset.Ico k₁ k, (t : ℝ) ^ (-theta)
          ≤ ∑ t ∈ Finset.Ico k₁ k,
              (1 / (1 - theta)) * ((t : ℝ) ^ (1 - theta) - ((t - 1 : ℕ) : ℝ) ^ (1 - theta)) :=
            Finset.sum_le_sum fun t ht => rpow_step_le_integral_neg_theta (le_trans hk (Finset.mem_Ico.mp ht).1)
      _ = (1 / (1 - theta)) *
            ∑ t ∈ Finset.Ico k₁ k, ((t : ℝ) ^ (1 - theta) - ((t - 1 : ℕ) : ℝ) ^ (1 - theta)) := by
            rw [Finset.mul_sum]
      _ = (1 / (1 - theta)) *
            (((k - 1 : ℕ) : ℝ) ^ (1 - theta) - ((k₁ - 1 : ℕ) : ℝ) ^ (1 - theta)) := by
            congr 1
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
            clear hle
            induction d with
            | zero => simp
            | succ r ih =>
              rw [show k₁ + (r + 1) = (k₁ + r) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih]
              have h1 : k₁ + r + 1 - 1 = k₁ + r := by omega
              rw [h1]
              cases r with
              | zero => simp
              | succ s =>
                have h2 : k₁ + (s + 1) - 1 = k₁ + s := by omega
                rw [h2]; ring
      _ ≤ (1 / (1 - theta)) * (k : ℝ) ^ (1 - theta) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num [theta])
            have h1 : ((k - 1 : ℕ) : ℝ) ^ (1 - theta) ≤ (k : ℝ) ^ (1 - theta) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le k 1)) (by norm_num [theta])
            have h2 : 0 ≤ ((k₁ - 1 : ℕ) : ℝ) ^ (1 - theta) := Real.rpow_nonneg (Nat.cast_nonneg _) _
            linarith
      _ = (k : ℝ) ^ (1 - theta) / (1 - theta) := by ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num [theta])

lemma rpow_neg_theta_sub_succ_le {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ) ^ (-theta) - ((t + 1 : ℕ) : ℝ) ^ (-theta) ≤ theta * (t : ℝ) ^ (-theta - 1) := by
  have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hlt : (t : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_self t)
  have hdiff : ((t + 1 : ℕ) : ℝ) - (t : ℝ) = 1 := by push_cast; ring
  let f : ℝ → ℝ := fun x => -(x ^ (-theta))
  have hderiv : ∀ x ∈ Set.Icc (t : ℝ) ((t + 1 : ℕ) : ℝ),
      HasDerivAt f (theta * x ^ (-theta - 1)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ht0 hx.1
    have hd := (Real.hasDerivAt_rpow_const (p := -theta) (Or.inl (ne_of_gt hxpos))).neg
    convert hd using 1; ring
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (fun x => theta * x ^ (-theta - 1)) hlt
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
  rw [hdiff, div_one] at hc_eq
  have hcpos : 0 < c := lt_trans ht0 hc_mem.1
  have hmono : c ^ (-theta - 1) ≤ (t : ℝ) ^ (-theta - 1) := by
    have hexp : -theta - 1 = -(theta + 1) := by ring
    rw [hexp, Real.rpow_neg (le_of_lt hcpos), Real.rpow_neg (le_of_lt ht0)]
    exact inv_anti₀ (Real.rpow_pos_of_pos ht0 _)
      (Real.rpow_le_rpow (le_of_lt ht0) (le_of_lt hc_mem.1) (by norm_num [theta]))
  have hmul : theta * c ^ (-theta - 1) ≤ theta * (t : ℝ) ^ (-theta - 1) :=
    mul_le_mul_of_nonneg_left hmono (by norm_num [theta])
  dsimp only [f] at hc_eq
  linarith

-- Section 7.2: Exact stepExp formulas for ΔH and J_X_ind

lemma stepExp_delta_H (t : ℕ) (ω : Ω) :
    stepExp t (fun ω' => H_pot (t + 1) ω' - H_pot t ω') ω =
      alphaW * (pHit (param_alg t ω) ⟨.g, 0⟩ * (Q_bellman (pi_alg t ω) ⟨.g, 0⟩ - r_e)) -
      betaY * ∑ j ∈ subActions,
        pHit (param_alg t ω) ⟨.s, j⟩ * (Q_bellman (pi_alg t ω) ⟨.s, j⟩ - q_s_star) := by
  have heq : (fun ω' : Ω => H_pot (t + 1) ω' - H_pot t ω') =
      fun ω' => alphaW * (W_coord (t + 1) ω' - W_coord t ω') +
        (-betaY) * ∑ j ∈ subActions, (Y_coord (t + 1) ω' j - Y_coord t ω' j) := by
    funext ω'; rw [delta_H_eq]; ring
  rw [heq]
  have hmW : Measurable (fun ω' => W_coord (t + 1) ω' - W_coord t ω') :=
    (measurable_W_coord (t + 1)).sub (measurable_W_coord t)
  have hmYj : ∀ j, Measurable (fun ω' => Y_coord (t + 1) ω' j - Y_coord t ω' j) := fun j =>
    (measurable_Y_coord (t + 1) j).sub (measurable_Y_coord t j)
  have hbW : ∀ ω', |W_coord (t + 1) ω' - W_coord t ω'| ≤ B_max + r_e := fun ω' => by
    rw [delta_W_eq, abs_mul]
    have hI : |firstVisitInd (param_alg t ω') (ω' t) ⟨.g, 0⟩| ≤ 1 := by
      unfold firstVisitInd; split_ifs <;> norm_num
    have hR : |firstVisitReturn (param_alg t ω') (ω' t) ⟨.g, 0⟩ - r_e| ≤ B_max + r_e := by
      have h1 := abs_firstVisitReturn_le (param_alg t ω') (ω' t) ⟨.g, 0⟩
      have h2 := abs_sub (firstVisitReturn (param_alg t ω') (ω' t) ⟨.g, 0⟩) r_e
      rw [show |r_e| = r_e by norm_num [r_e]] at h2; linarith
    calc _ ≤ 1 * (B_max + r_e) := mul_le_mul hI hR (abs_nonneg _) (by norm_num)
      _ = B_max + r_e := one_mul _
  have hbYj : ∀ j ω', |Y_coord (t + 1) ω' j - Y_coord t ω' j| ≤ B_max + q_s_star := fun j ω' => by
    rw [delta_Y_eq, abs_mul]
    have hI : |firstVisitInd (param_alg t ω') (ω' t) ⟨.s, j⟩| ≤ 1 := by
      unfold firstVisitInd; split_ifs <;> norm_num
    have hR : |firstVisitReturn (param_alg t ω') (ω' t) ⟨.s, j⟩ - q_s_star| ≤ B_max + q_s_star := by
      have h1 := abs_firstVisitReturn_le (param_alg t ω') (ω' t) ⟨.s, j⟩
      have h2 := abs_sub (firstVisitReturn (param_alg t ω') (ω' t) ⟨.s, j⟩) q_s_star
      rw [show |q_s_star| = q_s_star by rw [q_s_star_val]; norm_num] at h2; linarith
    calc _ ≤ 1 * (B_max + q_s_star) := mul_le_mul hI hR (abs_nonneg _) (by norm_num)
      _ = B_max + q_s_star := one_mul _
  have hadd := stepExp_add t (measurable_const.mul hmW)
    (measurable_const.mul (Finset.measurable_sum _ fun j _ => hmYj j))
    (Cf := |alphaW| * (B_max + r_e))
    (Cg := |-betaY| * ((K_sub : ℝ) * (B_max + q_s_star)))
    (fun ω' => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbW ω') (abs_nonneg _))
    (fun ω' => by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |∑ j ∈ subActions, (Y_coord (t + 1) ω' j - Y_coord t ω' j)|
          ≤ ∑ j ∈ subActions, |Y_coord (t + 1) ω' j - Y_coord t ω' j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ subActions, (B_max + q_s_star) := Finset.sum_le_sum fun j _ => hbYj j ω'
        _ = (K_sub : ℝ) * (B_max + q_s_star) := by rw [Finset.sum_const, nsmul_eq_mul, card_subActions]) ω
  rw [hadd, stepExp_const_mul, stepExp_const_mul]
  have hW_eq : stepExp t (fun ω' => W_coord (t + 1) ω' - W_coord t ω') ω =
      pHit (param_alg t ω) ⟨.g, 0⟩ * (Q_bellman (pi_alg t ω) ⟨.g, 0⟩ - r_e) :=
    stepExp_excess_update t ⟨.g, 0⟩ r_e ω
  have hY_eq : stepExp t (fun ω' => ∑ j ∈ subActions, (Y_coord (t + 1) ω' j - Y_coord t ω' j)) ω =
      ∑ j ∈ subActions, pHit (param_alg t ω) ⟨.s, j⟩ * (Q_bellman (pi_alg t ω) ⟨.s, j⟩ - q_s_star) := by
    unfold stepExp
    rw [integral_finset_sum]
    · refine Finset.sum_congr rfl fun j _ => stepExp_excess_update t ⟨.s, j⟩ q_s_star ω
    · intro j _
      exact integrable_of_bounded_measurable ((hmYj j).comp (measurable_update_ep t ω)) (fun e => hbYj j _)
  rw [hW_eq, hY_eq]; ring

lemma stepExp_J_X_ind (t : ℕ) (ω : Ω) :
    stepExp t (J_X_ind t) ω =
      mu_s * policyOf (param_alg t ω) .s 0 * policyOf (param_alg t ω) .g 0 := by
  let θ := param_alg t ω
  have hupd : (fun e : EpSpace => J_X_ind t (Function.update ω t e)) =
      ({e : EpSpace | rolloutSA θ e 0 = ⟨.s, 0⟩ ∧ rolloutSA θ e 1 = ⟨.g, 0⟩}).indicator (fun _ => (1 : ℝ)) := by
    funext e
    have hp : param_alg t (Function.update ω t e) = θ :=
      dependsOnPrefix_update_self (dependsOnPrefix_param_alg t) ω e
    unfold J_X_ind
    rw [hp, Function.update_self]
    by_cases h : rolloutSA θ e 0 = ⟨.s, 0⟩ ∧ rolloutSA θ e 1 = ⟨.g, 0⟩
    · rw [if_pos h, Set.indicator_of_mem (show e ∈ {e | rolloutSA θ e 0 = ⟨.s, 0⟩ ∧ rolloutSA θ e 1 = ⟨.g, 0⟩} from h)]
    · rw [if_neg h, Set.indicator_of_notMem (show e ∉ {e | rolloutSA θ e 0 = ⟨.s, 0⟩ ∧ rolloutSA θ e 1 = ⟨.g, 0⟩} from h)]
  have hmS : MeasurableSet {e : EpSpace | rolloutSA θ e 0 = ⟨.s, 0⟩ ∧ rolloutSA θ e 1 = ⟨.g, 0⟩} := by
    change MeasurableSet (((fun e => rolloutSA θ e 0) ⁻¹' {⟨.s, 0⟩}) ∩
      ((fun e => rolloutSA θ e 1) ⁻¹' {⟨.g, 0⟩}))
    exact (measurable_rolloutSA θ 0 (MeasurableSet.singleton ⟨.s, 0⟩)).inter
      (measurable_rolloutSA θ 1 (MeasurableSet.singleton ⟨.g, 0⟩))
  unfold stepExp
  rw [hupd, integral_indicator_const _ hmS, smul_eq_mul, mul_one]
  -- Rewrite the event as an intersection of 3 independent coordinate-set events!
  let A0 : Set EpSpace := {e | initState (e none) = .s}
  let A1 : Set EpSpace := {e | stepAction θ .s (e (some (0, 0))) (e (some (0, 1))) = 0}
  let A2 : Set EpSpace := {e | stepAction θ .g (e (some (1, 0))) (e (some (1, 1))) = 0}
  have hset : {e : EpSpace | rolloutSA θ e 0 = ⟨.s, 0⟩ ∧ rolloutSA θ e 1 = ⟨.g, 0⟩} =
      (A0 ∩ A1) ∩ A2 := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, A0, A1, A2]
    constructor
    · rintro ⟨h0, h1⟩
      have hs0 : initState (e none) = .s := congrArg Sigma.fst h0
      have ha0 : stepAction θ .s (e (some (0, 0))) (e (some (0, 1))) = 0 := by
        have hgen : ∀ (x : State) (hx : x = .s),
            (⟨x, stepAction θ x (e (some (0, 0))) (e (some (0, 1)))⟩ : SA) = ⟨.s, 0⟩ →
            stepAction θ .s (e (some (0, 0))) (e (some (0, 1))) = 0 := by
          rintro _ rfl heq; simpa using heq
        exact hgen (initState (e none)) hs0 h0
      have hs1 : rolloutState θ e 1 = .g := by rw [rolloutState_succ_of_SA θ e h0]; rfl
      have ha1 : stepAction θ .g (e (some (1, 0))) (e (some (1, 1))) = 0 := by
        have hgen : ∀ (x : State) (hx : x = .g),
            (⟨x, stepAction θ x (e (some (1, 0))) (e (some (1, 1)))⟩ : SA) = ⟨.g, 0⟩ →
            stepAction θ .g (e (some (1, 0))) (e (some (1, 1))) = 0 := by
          rintro _ rfl heq; simpa using heq
        exact hgen (rolloutState θ e 1) hs1 h1
      exact ⟨⟨hs0, ha0⟩, ha1⟩
    · rintro ⟨⟨hs0, ha0⟩, ha1⟩
      have h0 : rolloutSA θ e 0 = ⟨.s, 0⟩ := by
        rw [rolloutSA_eq_mk]
        have hgen : ∀ (x : State) (hx : x = .s),
            stepAction θ .s (e (some (0, 0))) (e (some (0, 1))) = 0 →
            (⟨x, stepAction θ x (e (some (0, 0))) (e (some (0, 1)))⟩ : SA) = ⟨.s, 0⟩ := by
          rintro _ rfl h; exact congrArg (Sigma.mk State.s) h
        exact hgen (rolloutState θ e 0) hs0 ha0
      have hs1 : rolloutState θ e 1 = .g := by rw [rolloutState_succ_of_SA θ e h0]; rfl
      have h1 : rolloutSA θ e 1 = ⟨.g, 0⟩ := by
        rw [rolloutSA_eq_mk]
        have hgen : ∀ (x : State) (hx : x = .g),
            stepAction θ .g (e (some (1, 0))) (e (some (1, 1))) = 0 →
            (⟨x, stepAction θ x (e (some (1, 0))) (e (some (1, 1)))⟩ : SA) = ⟨.g, 0⟩ := by
          rintro _ rfl h; exact congrArg (Sigma.mk State.g) h
        exact hgen (rolloutState θ e 1) hs1 ha1
      exact ⟨h0, h1⟩
  have hmA0 : MeasurableSet A0 := by
    change MeasurableSet ((initState ∘ fun e : EpSpace => e none) ⁻¹' {State.s})
    exact (measurable_initState.comp (measurable_pi_apply (none : Slot))) (MeasurableSet.singleton State.s)
  have hmA1 : MeasurableSet A1 := by
    change MeasurableSet (((fun p : unitInterval × unitInterval => stepAction θ .s p.1 p.2) ∘
      fun e : EpSpace => (e (some (0, 0)), e (some (0, 1)))) ⁻¹' {(0 : Action .s)})
    exact ((measurable_stepAction_pair θ .s).comp
      ((measurable_pi_apply (some (0, 0) : Slot)).prodMk (measurable_pi_apply (some (0, 1) : Slot))))
      (MeasurableSet.singleton (0 : Action .s))
  have hmA2 : MeasurableSet A2 := by
    change MeasurableSet (((fun p : unitInterval × unitInterval => stepAction θ .g p.1 p.2) ∘
      fun e : EpSpace => (e (some (1, 0)), e (some (1, 1)))) ⁻¹' {(0 : Action .g)})
    exact ((measurable_stepAction_pair θ .g).comp
      ((measurable_pi_apply (some (1, 0) : Slot)).prodMk (measurable_pi_apply (some (1, 1) : Slot))))
      (MeasurableSet.singleton (0 : Action .g))
  have hmeas_eq : μEp ((A0 ∩ A1) ∩ A2) = μEp A0 * μEp A1 * μEp A2 := by
    have h1 : μEp ((A0 ∩ A1) ∩ A2) = μEp (A0 ∩ A1) * μEp A2 := by
      refine μEp_inter_of_split (fun s : Slot => s = none ∨ s = some (0, 0) ∨ s = some (0, 1))
        (hmA0.inter hmA1) hmA2 ?_ ?_
      · intro e₁ e₂ h
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, A0, A1,
          h none (Or.inl rfl), h (some (0, 0)) (Or.inr (Or.inl rfl)),
          h (some (0, 1)) (Or.inr (Or.inr rfl))]
      · intro e₁ e₂ h
        simp only [Set.mem_setOf_eq, A2,
          h (some (1, 0)) (by decide), h (some (1, 1)) (by decide)]
    have h2 : μEp (A0 ∩ A1) = μEp A0 * μEp A1 := by
      refine μEp_inter_of_split (fun s : Slot => s = none) hmA0 hmA1 ?_ ?_
      · intro e₁ e₂ h; simp only [Set.mem_setOf_eq, A0, h none rfl]
      · intro e₁ e₂ h; simp only [Set.mem_setOf_eq, A1, h (some (0, 0)) (by decide), h (some (0, 1)) (by decide)]
    rw [h1, h2]
  have hm0 : μEp A0 = ENNReal.ofReal mu_s := μEp_initState .s
  have hm1 : μEp A1 = ENNReal.ofReal (policyOf θ .s 0) := μEp_stepAction θ .s 0 0
  have hm2 : μEp A2 = ENNReal.ofReal (policyOf θ .g 0) := μEp_stepAction θ .g 1 0
  change (μEp {e : EpSpace | rolloutSA θ e 0 = ⟨.s, 0⟩ ∧ rolloutSA θ e 1 = ⟨.g, 0⟩}).toReal = _
  rw [hset, hmeas_eq, hm0, hm1, hm2,
    ← ENNReal.ofReal_mul (by norm_num [mu_s]),
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num [mu_s]) ((isStochasticPolicy_policyOf θ).1 .s 0)),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num [mu_s]) ((isStochasticPolicy_policyOf θ).1 .s 0))
      ((isStochasticPolicy_policyOf θ).1 .g 0))]

lemma stepExp_J_X_ind_wait {t : ℕ} {ω : Ω} (ht0 : k0 ≤ t) (h1 : Inv1 t ω) (hwait : IsWait t ω) :
    stepExp t (J_X_ind t) ω ≤ c_X_wait * (t : ℝ) ^ (-theta) := by
  rw [stepExp_J_X_ind]
  have hps : policyOf (param_alg t ω) .s 0 ≤ 1 := by
    rw [policyOf_singleton_s hwait.1 0, if_pos rfl]
    linarith [d_s_of_pos (param_alg t ω)]
  have hpg : policyOf (param_alg t ω) .g 0 = d_g_of (param_alg t ω) := by
    rw [policyOf_singleton_g hwait.2 0]; simp
  have heps := (eps_bounds_of_Inv1 ht0 h1).2.1
  rw [hpg]
  unfold d_g_of c_X_wait
  have hms : 0 ≤ mu_s := by norm_num [mu_s]
  have hdg : 0 ≤ paramEps (param_alg t ω) .g / 2 := by linarith [paramEps_pos (param_alg t ω) .g]
  have hmul1 : mu_s * policyOf (param_alg t ω) .s 0 ≤ mu_s := by nlinarith
  have hmul2 : paramEps (param_alg t ω) .g / 2 ≤ c_eps_g / 2 * (t : ℝ) ^ (-theta) := by linarith
  calc
    mu_s * policyOf (param_alg t ω) .s 0 * (paramEps (param_alg t ω) .g / 2)
        ≤ mu_s * (c_eps_g / 2 * (t : ℝ) ^ (-theta)) := mul_le_mul hmul1 hmul2 hdg hms
    _ = mu_s / 2 * c_eps_g * (t : ℝ) ^ (-theta) := by ring

-- Section 7.3: Lemma 7 (Conditional Drift of H_k on Regimes 1-3)

lemma eps_tiny_at_k0 {t : ℕ} {ω : Ω} (ht0 : k0 ≤ t) (h1 : Inv1 t ω) :
    (t : ℝ) ^ (-theta) ≤ 1 / (10 : ℝ) ^ 33 ∧
    d_s_of (param_alg t ω) ≤ 1 / (10 : ℝ) ^ 30 ∧
    d_g_of (param_alg t ω) ≤ 1 / (10 : ℝ) ^ 30 ∧
    C_sim * (c_eps * (t : ℝ) ^ (-theta)) ≤ 1 / (10 : ℝ) ^ 20 := by
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le k0_pos ht0)
  have hk0pos : (0 : ℝ) < (k0 : ℝ) := Nat.cast_pos.mpr k0_pos
  have ht_ge : (k0 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht0
  have ht_pow : (t : ℝ) ^ (-theta) ≤ 1 / (10 : ℝ) ^ 33 := by
    rw [← k0_rpow_neg_three_fifths, Real.rpow_neg (le_of_lt htpos), Real.rpow_neg (le_of_lt hk0pos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hk0pos _)
      (Real.rpow_le_rpow (le_of_lt hk0pos) ht_ge (by norm_num [theta]))
  have ⟨hes, heg, _⟩ := eps_bounds_of_Inv1 ht0 h1
  have hds : d_s_of (param_alg t ω) ≤ 1 / (10 : ℝ) ^ 30 := by
    unfold d_s_of
    have h1 : paramEps (param_alg t ω) .s ≤ c_eps_s * (1 / (10 : ℝ) ^ 33) :=
      le_trans hes (mul_le_mul_of_nonneg_left ht_pow (by norm_num [c_eps_s]))
    have h2 : c_eps_s * (1 / (10 : ℝ) ^ 33) / 21 ≤ 1 / (10 : ℝ) ^ 30 := by norm_num [c_eps_s]
    linarith
  have hdg : d_g_of (param_alg t ω) ≤ 1 / (10 : ℝ) ^ 30 := by
    unfold d_g_of
    have h1 : paramEps (param_alg t ω) .g ≤ c_eps_g * (1 / (10 : ℝ) ^ 33) :=
      le_trans heg (mul_le_mul_of_nonneg_left ht_pow (by norm_num [c_eps_g]))
    have h2 : c_eps_g * (1 / (10 : ℝ) ^ 33) / 2 ≤ 1 / (10 : ℝ) ^ 30 := by norm_num [c_eps_g]
    linarith
  have hsim : C_sim * (c_eps * (t : ℝ) ^ (-theta)) ≤ 1 / (10 : ℝ) ^ 20 := by
    have hCs : C_sim = 6930198 / 10 := by
      unfold C_sim; rw [B_max_val]; norm_num [gamma]
    rw [hCs]
    have h1 : (6930198 / 10 : ℝ) * (c_eps * (t : ℝ) ^ (-theta)) ≤
        (6930198 / 10 : ℝ) * (c_eps * (1 / (10 : ℝ) ^ 33)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht_pow (by norm_num [c_eps, c_eps_s]))
        (by norm_num)
    have h2 : (6930198 / 10 : ℝ) * (c_eps * (1 / (10 : ℝ) ^ 33)) ≤ 1 / (10 : ℝ) ^ 20 := by
      norm_num [c_eps, c_eps_s]
    linarith
  exact ⟨ht_pow, hds, hdg, hsim⟩

lemma sim_Q_singleton {t : ℕ} {ω : Ω} {a_s : Action .s} {a_g : Action .g}
    (ht0 : k0 ≤ t) (h1 : Inv1 t ω)
    (hMs : (param_alg t ω).Ms.1 = {a_s}) (hMg : (param_alg t ω).Mg.1 = {a_g}) (p : SA) :
    |Q_bellman (pi_alg t ω) p - Q_bellman (detPolicy a_s a_g) p| ≤ 1 / (10 : ℝ) ^ 20 := by
  have ⟨hes, heg, _⟩ := eps_bounds_of_Inv1 ht0 h1
  have ⟨_, _, _, hsim⟩ := eps_tiny_at_k0 ht0 h1
  have hπ := isStochasticPolicy_policyOf (param_alg t ω)
  have hs : 1 - pi_alg t ω .s a_s ≤ c_eps * (t : ℝ) ^ (-theta) := by
    change 1 - policyOf (param_alg t ω) .s a_s ≤ _
    rw [policyOf_singleton_s hMs a_s, if_pos rfl]
    unfold d_s_of c_eps
    have := paramEps_pos (param_alg t ω) .s
    linarith
  have hg : 1 - pi_alg t ω .g a_g ≤ c_eps * (t : ℝ) ^ (-theta) := by
    change 1 - policyOf (param_alg t ω) .g a_g ≤ _
    rw [policyOf_singleton_g hMg a_g, if_pos rfl]
    unfold d_g_of c_eps
    have hcg : c_eps_g ≤ c_eps_s := by norm_num [c_eps_g, c_eps_s]
    have hnn : 0 ≤ (t : ℝ) ^ (-theta) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have := paramEps_pos (param_alg t ω) .g
    nlinarith
  exact le_trans (simulation_lemma_Q hπ a_s a_g hs hg p) hsim

lemma lemma7_wait {t : ℕ} {ω : Ω} (ht0 : k0 ≤ t) (h1 : Inv1 t ω) (hwait : IsWait t ω) :
    stepExp t (fun ω' => H_pot (t + 1) ω' - H_pot t ω') ω ≤
      (11 / 10 : ℝ) * (1 - theta) * C_wait * (t : ℝ) ^ (-theta) := by
  rw [stepExp_delta_H]
  let θ := param_alg t ω
  have ⟨hes, heg, _⟩ := eps_bounds_of_Inv1 ht0 h1
  have ⟨ht_pow, hds_tiny, hdg_tiny, _⟩ := eps_tiny_at_k0 ht0 h1
  have h5 := lemma5_wait hwait.1 hwait.2
  have hQ_g0 : Q_bellman (pi_alg t ω) ⟨.g, 0⟩ - r_e ≤ (11 / 10 : ℝ) * (Q_wait_g0 - r_e) := by
    have hs := (abs_le.mp (sim_Q_singleton ht0 h1 hwait.1 hwait.2 ⟨.g, 0⟩)).2
    have hq : Q_bellman (detPolicy 0 1) ⟨.g, 0⟩ = Q_wait_g0 := Q_wait_g0_eq
    rw [hq] at hs
    have hnum : (1 : ℝ) / (10 : ℝ) ^ 20 ≤ (1 / 10 : ℝ) * (Q_wait_g0 - r_e) := by
      unfold Q_wait_g0 r_g gamma r_e; norm_num
    linarith
  have hp_g0 : pHit θ ⟨.g, 0⟩ ≤ c_cyc_max * (t : ℝ) ^ (-theta) := by
    have h1 := h5.2.2.1.2
    unfold d_g_of at h1
    unfold c_cyc_max
    have hh : 0 ≤ h_sg := by unfold h_sg mu_s mu_g; norm_num
    nlinarith
  have htermW : pHit θ ⟨.g, 0⟩ * (Q_bellman (pi_alg t ω) ⟨.g, 0⟩ - r_e) ≤
      (11 / 10 : ℝ) * b1_max * (t : ℝ) ^ (-theta) := by
    have hpnn : 0 ≤ pHit θ ⟨.g, 0⟩ := pHit_nonneg θ ⟨.g, 0⟩
    have hQpos : 0 ≤ (11 / 10 : ℝ) * (Q_wait_g0 - r_e) := by
      unfold Q_wait_g0 r_g gamma r_e; norm_num
    calc
      pHit θ ⟨.g, 0⟩ * (Q_bellman (pi_alg t ω) ⟨.g, 0⟩ - r_e)
          ≤ pHit θ ⟨.g, 0⟩ * ((11 / 10 : ℝ) * (Q_wait_g0 - r_e)) := mul_le_mul_of_nonneg_left hQ_g0 hpnn
      _ ≤ (c_cyc_max * (t : ℝ) ^ (-theta)) * ((11 / 10 : ℝ) * (Q_wait_g0 - r_e)) :=
            mul_le_mul_of_nonneg_right hp_g0 hQpos
      _ = (11 / 10 : ℝ) * b1_max * (t : ℝ) ^ (-theta) := by unfold b1_max; ring
  have htermY : ∀ j ∈ subActions,
      -(pHit θ ⟨.s, j⟩ * (Q_bellman (pi_alg t ω) ⟨.s, j⟩ - q_s_star)) ≤
        (11 / 10 : ℝ) * b2_max * (t : ℝ) ^ (-theta) := by
    intro j hj
    have hjne : j ≠ 0 := (mem_subActions_iff j).mp hj
    have hs := (abs_le.mp (sim_Q_singleton ht0 h1 hwait.1 hwait.2 ⟨.s, j⟩)).1
    have hq : Q_bellman (detPolicy 0 1) ⟨.s, j⟩ = Q_wait_sub := Q_wait_sub_eq hjne
    rw [hq] at hs
    have hQ_ub : q_s_star - Q_bellman (pi_alg t ω) ⟨.s, j⟩ ≤ (104 / 100 : ℝ) * (q_s_star - Q_wait_sub) := by
      have hnum : (1 : ℝ) / (10 : ℝ) ^ 20 ≤ (4 / 100 : ℝ) * (q_s_star - Q_wait_sub) := by
        rw [q_s_star_val]; unfold Q_wait_sub r_0 gamma qProb r_e; norm_num
      linarith
    have hp_ub : pHit θ ⟨.s, j⟩ ≤ (105 / 100 : ℝ) * c_sub_max * (t : ℝ) ^ (-theta) := by
      have h5j := (h5.2.2.2 j hjne).2
      have hds_le : d_s_of θ ≤ (c_eps_s / 21) * (t : ℝ) ^ (-theta) := by
        unfold d_s_of; linarith
      have hratio : (mu_s + mu_g * d_g_of θ) / (1 - d_g_of θ) ≤ (105 / 100 : ℝ) * mu_s := by
        have hden : 0 < 1 - d_g_of θ := by linarith [d_g_of_le θ]
        rw [div_le_iff₀ hden]
        unfold mu_s mu_g at *; linarith
      have hds_nn : 0 ≤ d_s_of θ := le_of_lt (d_s_of_pos θ)
      calc
        pHit θ ⟨.s, j⟩ ≤ ((mu_s + mu_g * d_g_of θ) / (1 - d_g_of θ)) * d_s_of θ := by
              simpa [mul_div_assoc, div_mul_eq_mul_div] using h5j
        _ ≤ ((105 / 100 : ℝ) * mu_s) * d_s_of θ := mul_le_mul_of_nonneg_right hratio hds_nn
        _ ≤ ((105 / 100 : ℝ) * mu_s) * ((c_eps_s / 21) * (t : ℝ) ^ (-theta)) :=
              mul_le_mul_of_nonneg_left hds_le (by norm_num [mu_s])
        _ = (105 / 100 : ℝ) * c_sub_max * (t : ℝ) ^ (-theta) := by
              unfold c_sub_max K_sub; norm_num; ring
    have hpnn : 0 ≤ pHit θ ⟨.s, j⟩ := pHit_nonneg θ ⟨.s, j⟩
    have hQpos : 0 ≤ (104 / 100 : ℝ) * (q_s_star - Q_wait_sub) := by
      rw [q_s_star_val]; unfold Q_wait_sub r_0 gamma qProb r_e; norm_num
    have hneg_eq : -(pHit θ ⟨.s, j⟩ * (Q_bellman (pi_alg t ω) ⟨.s, j⟩ - q_s_star)) =
        pHit θ ⟨.s, j⟩ * (q_s_star - Q_bellman (pi_alg t ω) ⟨.s, j⟩) := by ring
    rw [hneg_eq]
    calc
      pHit θ ⟨.s, j⟩ * (q_s_star - Q_bellman (pi_alg t ω) ⟨.s, j⟩)
          ≤ pHit θ ⟨.s, j⟩ * ((104 / 100 : ℝ) * (q_s_star - Q_wait_sub)) :=
            mul_le_mul_of_nonneg_left hQ_ub hpnn
      _ ≤ ((105 / 100 : ℝ) * c_sub_max * (t : ℝ) ^ (-theta)) *
            ((104 / 100 : ℝ) * (q_s_star - Q_wait_sub)) :=
            mul_le_mul_of_nonneg_right hp_ub hQpos
      _ = ((105 / 100 : ℝ) * (104 / 100 : ℝ)) * (b2_max * (t : ℝ) ^ (-theta)) := by
            unfold b2_max; ring
      _ ≤ (11 / 10 : ℝ) * (b2_max * (t : ℝ) ^ (-theta)) := by
            refine mul_le_mul_of_nonneg_right (by norm_num) ?_
            have hb2 : 0 ≤ b2_max := by linarith [b2_max_bounds]
            exact mul_nonneg hb2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (11 / 10 : ℝ) * b2_max * (t : ℝ) ^ (-theta) := by ring
  have hsumY : -(∑ j ∈ subActions, pHit θ ⟨.s, j⟩ * (Q_bellman (pi_alg t ω) ⟨.s, j⟩ - q_s_star)) ≤
      (K_sub : ℝ) * ((11 / 10 : ℝ) * b2_max * (t : ℝ) ^ (-theta)) := by
    rw [← Finset.sum_neg_distrib]
    calc
      ∑ j ∈ subActions, -(pHit θ ⟨.s, j⟩ * (Q_bellman (pi_alg t ω) ⟨.s, j⟩ - q_s_star))
          ≤ ∑ _j ∈ subActions, ((11 / 10 : ℝ) * b2_max * (t : ℝ) ^ (-theta)) :=
            Finset.sum_le_sum htermY
      _ = (K_sub : ℝ) * ((11 / 10 : ℝ) * b2_max * (t : ℝ) ^ (-theta)) := by
            rw [Finset.sum_const, nsmul_eq_mul, card_subActions]
  have hCeq : (11 / 10 : ℝ) * (1 - theta) * C_wait * (t : ℝ) ^ (-theta) =
      alphaW * ((11 / 10 : ℝ) * b1_max * (t : ℝ) ^ (-theta)) +
      betaY * ((K_sub : ℝ) * ((11 / 10 : ℝ) * b2_max * (t : ℝ) ^ (-theta))) := by
    unfold C_wait
    have hne : (1 : ℝ) - theta ≠ 0 := by norm_num [theta]
    field_simp [hne]
  rw [hCeq]
  unfold alphaW betaY at *
  linarith

lemma lemma7_opt {t : ℕ} {ω : Ω} (ht0 : k0 ≤ t) (h1 : Inv1 t ω) (hopt : IsOpt t ω) :
    stepExp t (fun ω' => H_pot (t + 1) ω' - H_pot t ω') ω ≤ -(delta_opt / 2) := by
  rw [stepExp_delta_H]
  let θ := param_alg t ω
  have ⟨_, _, hkap⟩ := eps_bounds_of_Inv1 ht0 h1
  have ⟨_, _, hdg_tiny, _⟩ := eps_tiny_at_k0 ht0 h1
  have h5 := lemma5_opt hopt.1 hopt.2
  have htermW : pHit θ ⟨.g, 0⟩ * (Q_bellman (pi_alg t ω) ⟨.g, 0⟩ - r_e) ≤ a11 + 1 / (10 : ℝ) ^ 19 := by
    have hs := (abs_le.mp (sim_Q_singleton ht0 h1 hopt.1 hopt.2 ⟨.g, 0⟩)).2
    have hq : Q_bellman (detPolicy 0 0) ⟨.g, 0⟩ = V_star .g := Q_star_g0_eq
    rw [hq] at hs
    have hp_le := h5.1.2
    have hpnn := pHit_nonneg θ ⟨.g, 0⟩
    have hQnn : 0 ≤ V_star .g - r_e + 1 / (10 : ℝ) ^ 20 := by rw [V_star_g_eq]; norm_num [r_e]
    calc
      pHit θ ⟨.g, 0⟩ * (Q_bellman (pi_alg t ω) ⟨.g, 0⟩ - r_e)
          ≤ pHit θ ⟨.g, 0⟩ * (V_star .g - r_e + 1 / (10 : ℝ) ^ 20) :=
            mul_le_mul_of_nonneg_left (by linarith) hpnn
      _ ≤ h_sg * (V_star .g - r_e + 1 / (10 : ℝ) ^ 20) := mul_le_mul_of_nonneg_right hp_le hQnn
      _ = a11 + h_sg / (10 : ℝ) ^ 20 := by unfold a11; ring
      _ ≤ a11 + 1 / (10 : ℝ) ^ 19 := by unfold h_sg mu_s mu_g; norm_num
  have htermY : ∀ j ∈ subActions,
      a21_min - 1 / (10 : ℝ) ^ 15 ≤ pHit θ ⟨.s, j⟩ * (Q_bellman (pi_alg t ω) ⟨.s, j⟩ - q_s_star) := by
    intro j hj
    have hjne : j ≠ 0 := (mem_subActions_iff j).mp hj
    have hs := (abs_le.mp (sim_Q_singleton ht0 h1 hopt.1 hopt.2 ⟨.s, j⟩)).1
    have hq : Q_bellman (detPolicy 0 0) ⟨.s, j⟩ = Q_star_sub := Q_star_sub_eq hjne
    rw [hq] at hs
    -- Lower bound pHit (s, j) >= p_sub_min - 1 / 10^29
    have hratio : d_g_of θ / d_s_of θ ≤ (K_sub + 1 : ℝ) / (2 * kappa_min) := by
      have heq : d_g_of θ / d_s_of θ = ((K_sub + 1 : ℝ) / 2) / (paramEps θ .s / paramEps θ .g) := by
        unfold d_g_of d_s_of K_sub
        have hs_ne : paramEps θ .s ≠ 0 := ne_of_gt (paramEps_pos θ .s)
        have hg_ne : paramEps θ .g ≠ 0 := ne_of_gt (paramEps_pos θ .g)
        norm_num; field_simp [hs_ne, hg_ne]
      rw [heq, div_mul_eq_div_div]
      exact div_le_div_of_nonneg_left (by unfold K_sub; norm_num) (by norm_num [kappa_min]) hkap
    have hp_lb : p_sub_min - 1 / (10 : ℝ) ^ 29 ≤ pHit θ ⟨.s, j⟩ := by
      have h5j := (h5.2 j hjne).1
      have hden_pos : 0 < lam_hit + d_g_of θ / d_s_of θ :=
        add_pos (by unfold lam_hit qProb; norm_num) (div_pos (d_g_of_pos θ) (d_s_of_pos θ))
      have hden2_pos : 0 < lam_hit + (K_sub + 1 : ℝ) / (2 * kappa_min) := by
        unfold lam_hit qProb K_sub kappa_min; norm_num
      have h1 : (h_sg - mu_g * d_g_of θ) / (lam_hit + (K_sub + 1 : ℝ) / (2 * kappa_min)) ≤
          (h_sg - mu_g * d_g_of θ) / (lam_hit + d_g_of θ / d_s_of θ) :=
        div_le_div_of_nonneg_left (by unfold h_sg mu_s mu_g at *; linarith) hden_pos (by linarith)
      have h2 : p_sub_min - 1 / (10 : ℝ) ^ 29 ≤
          (h_sg - mu_g * d_g_of θ) / (lam_hit + (K_sub + 1 : ℝ) / (2 * kappa_min)) := by
        unfold p_sub_min
        rw [sub_div]
        have hmu : mu_g * d_g_of θ / (lam_hit + (K_sub + 1 : ℝ) / (2 * kappa_min)) ≤ 1 / (10 : ℝ) ^ 29 := by
          have hden1 : (1 : ℝ) ≤ lam_hit + (K_sub + 1 : ℝ) / (2 * kappa_min) := by
            unfold lam_hit qProb K_sub kappa_min; norm_num
          have hnum : mu_g * d_g_of θ ≤ 1 / (10 : ℝ) ^ 29 := by unfold mu_g at *; linarith
          calc mu_g * d_g_of θ / (lam_hit + (K_sub + 1 : ℝ) / (2 * kappa_min))
              ≤ mu_g * d_g_of θ / 1 := div_le_div_of_nonneg_left
                (mul_nonneg (by norm_num [mu_g]) (le_of_lt (d_g_of_pos θ))) zero_lt_one hden1
            _ ≤ 1 / (10 : ℝ) ^ 29 := by simpa using hnum
        linarith
      exact le_trans h2 (le_trans h1 h5j)
    have hQ_lb : (Q_star_sub - q_s_star) - 1 / (10 : ℝ) ^ 20 ≤ Q_bellman (pi_alg t ω) ⟨.s, j⟩ - q_s_star := by
      linarith
    have hQ_nn : 0 ≤ (Q_star_sub - q_s_star) - 1 / (10 : ℝ) ^ 20 := by
      unfold Q_star_sub r_0 gamma qProb; rw [V_star_g_eq, q_s_star_val]; norm_num
    have hp_nn : 0 ≤ p_sub_min - 1 / (10 : ℝ) ^ 29 := by linarith [p_sub_min_bounds]
    have hmul : (p_sub_min - 1 / (10 : ℝ) ^ 29) * ((Q_star_sub - q_s_star) - 1 / (10 : ℝ) ^ 20) ≤
        pHit θ ⟨.s, j⟩ * (Q_bellman (pi_alg t ω) ⟨.s, j⟩ - q_s_star) :=
      mul_le_mul hp_lb hQ_lb hQ_nn (pHit_nonneg θ ⟨.s, j⟩)
    have herr : a21_min - 1 / (10 : ℝ) ^ 15 ≤
        (p_sub_min - 1 / (10 : ℝ) ^ 29) * ((Q_star_sub - q_s_star) - 1 / (10 : ℝ) ^ 20) := by
      unfold a21_min
      have hq : Q_star_sub - q_s_star = 38801 / 3980 := by
        unfold Q_star_sub r_0 gamma qProb; rw [V_star_g_eq, q_s_star_val]; norm_num
      have hp := p_sub_min_bounds
      rw [hq]; nlinarith
    exact le_trans herr hmul
  have hsumY : (K_sub : ℝ) * (a21_min - 1 / (10 : ℝ) ^ 15) ≤
      ∑ j ∈ subActions, pHit θ ⟨.s, j⟩ * (Q_bellman (pi_alg t ω) ⟨.s, j⟩ - q_s_star) := by
    calc
      (K_sub : ℝ) * (a21_min - 1 / (10 : ℝ) ^ 15)
          = ∑ _j ∈ subActions, (a21_min - 1 / (10 : ℝ) ^ 15) := by
              rw [Finset.sum_const, nsmul_eq_mul, card_subActions]
      _ ≤ ∑ j ∈ subActions, pHit θ ⟨.s, j⟩ * (Q_bellman (pi_alg t ω) ⟨.s, j⟩ - q_s_star) :=
            Finset.sum_le_sum htermY
  have hd := delta_opt_bounds
  unfold delta_opt alphaW betaY K_sub at *
  norm_num at *
  linarith

lemma lemma7_crash {t : ℕ} {ω : Ω} (ht0 : k0 ≤ t) (h1 : Inv1 t ω) (hcr : IsCrash t ω) :
    stepExp t (fun ω' => H_pot (t + 1) ω' - H_pot t ω') ω ≤ -delta_cr + delta_cr_tilde / 2 := by
  rw [stepExp_delta_H]
  let θ := param_alg t ω
  obtain ⟨⟨j₀, hj₀, hMs⟩, hMg⟩ := hcr
  have hj0_mem : j₀ ∈ subActions := (mem_subActions_iff j₀).mpr hj₀
  have ⟨_, hds_tiny, hdg_tiny, _⟩ := eps_tiny_at_k0 ht0 h1
  have h5 := lemma5_crash hj₀ hMs hMg
  have htermW : pHit θ ⟨.g, 0⟩ * (Q_bellman (pi_alg t ω) ⟨.g, 0⟩ - r_e) ≤ -a12 + 1 / (10 : ℝ) ^ 15 := by
    have hs := (abs_le.mp (sim_Q_singleton ht0 h1 hMs hMg ⟨.g, 0⟩)).2
    have hq : Q_bellman (detPolicy j₀ 0) ⟨.g, 0⟩ = V_cr_g := by
      have h2 : Q_bellman (detPolicy j₀ 0) ⟨.g, 0⟩ = V_bellman (detPolicy j₀ 0) .g := by
        rw [← bellmanOp_V_bellman (isStochasticPolicy_detPolicy j₀ 0)]
        unfold bellmanOp Q_bellman detPolicy
        simp
      rw [h2]
      exact V_crash_g_eq hj₀
    rw [hq] at hs
    have hneg_ub : (r_e - V_cr_g) - 1 / (10 : ℝ) ^ 20 ≤ r_e - Q_bellman (pi_alg t ω) ⟨.g, 0⟩ := by linarith
    have hpos_rhs : 0 ≤ (r_e - V_cr_g) - 1 / (10 : ℝ) ^ 20 := by
      unfold V_cr_g r_g gamma r_0 qProb r_e; norm_num
    have hp_lb : h_g_cr * (1 - 1 / (10 : ℝ) ^ 30) ≤ pHit θ ⟨.g, 0⟩ := by
      have h1 := h5.1.1
      have hhg : 0 ≤ h_g_cr := by unfold h_g_cr mu_g qProb mu_s; norm_num
      nlinarith
    have hmul : (h_g_cr * (1 - 1 / (10 : ℝ) ^ 30)) * ((r_e - V_cr_g) - 1 / (10 : ℝ) ^ 20) ≤
        pHit θ ⟨.g, 0⟩ * (r_e - Q_bellman (pi_alg t ω) ⟨.g, 0⟩) :=
      mul_le_mul hp_lb hneg_ub hpos_rhs (pHit_nonneg θ ⟨.g, 0⟩)
    have herr : a12 - 1 / (10 : ℝ) ^ 15 ≤
        (h_g_cr * (1 - 1 / (10 : ℝ) ^ 30)) * ((r_e - V_cr_g) - 1 / (10 : ℝ) ^ 20) := by
      have ha12 := a12_bounds
      have hhg : h_g_cr ≤ 1 := by unfold h_g_cr mu_g qProb mu_s; norm_num
      unfold a12 at *
      nlinarith
    linarith
  have htermY_j0 : -(pHit θ ⟨.s, j₀⟩ * (Q_bellman (pi_alg t ω) ⟨.s, j₀⟩ - q_s_star)) ≤
      a22 + 1 / (10 : ℝ) ^ 15 := by
    have hsim_j0 := abs_le.mp (sim_Q_singleton ht0 h1 hMs hMg ⟨.s, j₀⟩)
    have hq : Q_bellman (detPolicy j₀ 0) ⟨.s, j₀⟩ = V_cr_s := by
      have h2 : Q_bellman (detPolicy j₀ 0) ⟨.s, j₀⟩ = V_bellman (detPolicy j₀ 0) .s := by
        rw [← bellmanOp_V_bellman (isStochasticPolicy_detPolicy j₀ 0)]
        unfold bellmanOp Q_bellman detPolicy
        simp
      rw [h2]
      exact V_crash_s_eq hj₀
    rw [hq] at hsim_j0
    have hQ_ub : q_s_star - Q_bellman (pi_alg t ω) ⟨.s, j₀⟩ ≤ (q_s_star - V_cr_s) + 1 / (10 : ℝ) ^ 20 := by
      linarith [hsim_j0.1]
    have hQ_nonneg : 0 ≤ q_s_star - Q_bellman (pi_alg t ω) ⟨.s, j₀⟩ := by
      have hpos : (1000 : ℝ) < q_s_star - V_cr_s := by
        rw [q_s_star_val]; unfold V_cr_s r_0 gamma qProb r_g; norm_num
      linarith [hsim_j0.2]
    have hp_le := h5.2.1
    have hmul : pHit θ ⟨.s, j₀⟩ * (q_s_star - Q_bellman (pi_alg t ω) ⟨.s, j₀⟩) ≤
        h_sg * ((q_s_star - V_cr_s) + 1 / (10 : ℝ) ^ 20) :=
      mul_le_mul hp_le hQ_ub hQ_nonneg (by unfold h_sg mu_s mu_g; norm_num)
    have herr : h_sg * ((q_s_star - V_cr_s) + 1 / (10 : ℝ) ^ 20) ≤ a22 + 1 / (10 : ℝ) ^ 15 := by
      unfold a22 h_sg mu_s mu_g; norm_num; linarith
    linarith
  have htermY_other : ∀ j ∈ subActions.erase j₀,
      -(pHit θ ⟨.s, j⟩ * (Q_bellman (pi_alg t ω) ⟨.s, j⟩ - q_s_star)) ≤ 1 / (10 : ℝ) ^ 15 := by
    intro j hj
    have hjne0 : j ≠ 0 := (mem_subActions_iff j).mp (Finset.mem_erase.mp hj).2
    have hjnej0 : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    have hp_le := h5.2.2 j hjne0 hjnej0
    have hp_tiny : pHit θ ⟨.s, j⟩ ≤ 1 / (10 : ℝ) ^ 26 := by
      have h1 : h_sg * d_s_of θ / (1 - qProb) ≤ 1 / (10 : ℝ) ^ 26 := by
        have hconst : h_sg / (1 - qProb) = 9999 / 10 := by norm_num [h_sg, mu_s, mu_g, qProb]
        have heq : h_sg * d_s_of θ / (1 - qProb) = (h_sg / (1 - qProb)) * d_s_of θ := by ring
        rw [heq, hconst]
        linarith
      linarith
    have hQ_bd : |Q_bellman (pi_alg t ω) ⟨.s, j⟩| ≤ B_max :=
      abs_Q_bellman_le_B_max (isStochasticPolicy_policyOf θ) ⟨.s, j⟩
    have hdiff_le : q_s_star - Q_bellman (pi_alg t ω) ⟨.s, j⟩ ≤ 4000 := by
      rw [q_s_star_val]; rw [B_max_val] at hQ_bd; linarith [(abs_le.mp hQ_bd).1]
    have hmul : pHit θ ⟨.s, j⟩ * (q_s_star - Q_bellman (pi_alg t ω) ⟨.s, j⟩) ≤ 1 / (10 : ℝ) ^ 15 := by
      calc pHit θ ⟨.s, j⟩ * (q_s_star - Q_bellman (pi_alg t ω) ⟨.s, j⟩)
          ≤ pHit θ ⟨.s, j⟩ * 4000 := mul_le_mul_of_nonneg_left hdiff_le (pHit_nonneg θ ⟨.s, j⟩)
        _ ≤ (1 / (10 : ℝ) ^ 26) * 4000 := mul_le_mul_of_nonneg_right hp_tiny (by norm_num)
        _ ≤ 1 / (10 : ℝ) ^ 15 := by norm_num
    linarith
  have hsumY : -(∑ j ∈ subActions, pHit θ ⟨.s, j⟩ * (Q_bellman (pi_alg t ω) ⟨.s, j⟩ - q_s_star)) ≤
      a22 + 20 / (10 : ℝ) ^ 15 := by
    rw [← Finset.sum_neg_distrib, ← Finset.add_sum_erase _ _ hj0_mem]
    have hrest : ∑ j ∈ subActions.erase j₀,
        -(pHit θ ⟨.s, j⟩ * (Q_bellman (pi_alg t ω) ⟨.s, j⟩ - q_s_star)) ≤
        19 * (1 / (10 : ℝ) ^ 15) := by
      calc _ ≤ ∑ _j ∈ subActions.erase j₀, (1 / (10 : ℝ) ^ 15) := Finset.sum_le_sum htermY_other
        _ = ((subActions.erase j₀).card : ℝ) * (1 / (10 : ℝ) ^ 15) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = 19 * (1 / (10 : ℝ) ^ 15) := by
              rw [Finset.card_erase_of_mem hj0_mem, card_subActions]; unfold K_sub; norm_num
    linarith
  have hdt := delta_cr_tilde_bounds
  unfold delta_cr alphaW betaY at *
  linarith

-- Section 7.4: Single-episode bad-exploration measure bounds (Lemma 8, Part 1)

def eMax (θ : PolicyParam) : ℝ := max (paramEps θ .s) (paramEps θ .g)

lemma eMax_pos (θ : PolicyParam) : 0 < eMax θ :=
  lt_of_lt_of_le (paramEps_pos θ .s) (le_max_left _ _)

lemma eMax_le_one (θ : PolicyParam) : eMax θ ≤ 1 :=
  max_le (paramEps_le_one θ .s) (paramEps_le_one θ .g)

lemma explore_slot_lt_eMax {θ : PolicyParam} {e : EpSpace} {m : ℕ}
    (hnp : rolloutState θ e m ≠ .perp) (hexp : rolloutExplore θ e m = true) :
    (e (some (m, 0)) : ℝ) < eMax θ := by
  cases hs : rolloutState θ e m with
  | perp => exact absurd hs hnp
  | s =>
    rw [rolloutExplore_of_state θ e hs] at hexp
    have hlt : (e (some (m, 0)) : ℝ) < paramEps θ .s := by simpa [stepExplore] using hexp
    exact lt_of_lt_of_le hlt (le_max_left _ _)
  | g =>
    rw [rolloutExplore_of_state θ e hs] at hexp
    have hlt : (e (some (m, 0)) : ℝ) < paramEps θ .g := by simpa [stepExplore] using hexp
    exact lt_of_lt_of_le hlt (le_max_right _ _)

lemma μEp_explore_slot (θ : PolicyParam) (m : ℕ) :
    μEp {e : EpSpace | (e (some (m, 0)) : ℝ) < eMax θ} = ENNReal.ofReal (eMax θ) := by
  have hm : MeasurableSet {u : unitInterval | (u : ℝ) < eMax θ} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  change μEp {e : EpSpace | e (some (m, 0)) ∈ {u : unitInterval | (u : ℝ) < eMax θ}} = _
  rw [μEp_eval_eq (some (m, 0)) hm, μUnit_Iio (eMax_le_one θ)]

lemma μEp_explore_pair (θ : PolicyParam) {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    μEp ({e : EpSpace | (e (some (m₁, 0)) : ℝ) < eMax θ} ∩
      {e : EpSpace | (e (some (m₂, 0)) : ℝ) < eMax θ}) =
      ENNReal.ofReal ((eMax θ) ^ 2) := by
  have hm1 : MeasurableSet {e : EpSpace | (e (some (m₁, 0)) : ℝ) < eMax θ} :=
    measurableSet_lt (measurable_subtype_coe.comp (measurable_pi_apply (some (m₁, 0) : Slot))) measurable_const
  have hm2 : MeasurableSet {e : EpSpace | (e (some (m₂, 0)) : ℝ) < eMax θ} :=
    measurableSet_lt (measurable_subtype_coe.comp (measurable_pi_apply (some (m₂, 0) : Slot))) measurable_const
  have hsp := μEp_inter_of_split (fun s : Slot => s = some (m₁, 0)) hm1 hm2
    (fun e₁ e₂ h => by simp only [Set.mem_setOf_eq, h (some (m₁, 0)) rfl])
    (fun e₁ e₂ h => by
      have hne' : (some (m₂, (0 : Fin 4)) : Slot) ≠ some (m₁, 0) := by
        intro heq; simp only [Option.some.injEq, Prod.mk.injEq] at heq; exact hne heq.1.symm
      simp only [Set.mem_setOf_eq, h (some (m₂, 0)) hne'])
  rw [hsp, μEp_explore_slot, μEp_explore_slot, ← ENNReal.ofReal_mul (le_of_lt (eMax_pos θ)), sq]

-- Greedy 2-step absorption in wait or Case 4 (Mg = {1}, any singleton Ms = {a_s})
lemma greedy_two_step_perp {θ : PolicyParam} {a_s : Action .s}
    (hMs : θ.Ms.1 = {a_s}) (hMg : θ.Mg.1 = {1}) (e : EpSpace) (m : ℕ)
    (h0 : rolloutState θ e m ≠ .perp → rolloutExplore θ e m = false)
    (h1 : rolloutState θ e (m + 1) ≠ .perp → rolloutExplore θ e (m + 1) = false) :
    rolloutState θ e (m + 2) = .perp := by
  cases hm : rolloutState θ e m with
  | perp => exact rolloutState_perp_of_ge θ e hm (by omega)
  | g =>
    have hSA := rolloutSA_of_state_not_explore_g θ e hMg hm (h0 (by rw [hm]; decide))
    have hnext : rolloutState θ e (m + 1) = .perp := by rw [rolloutState_succ_of_SA θ e hSA]; rfl
    exact rolloutState_perp_of_ge θ e hnext (by omega)
  | s =>
    have hSA := rolloutSA_of_state_not_explore_s θ e hMs hm (h0 (by rw [hm]; decide))
    have hnext : rolloutState θ e (m + 1) = .g ∨ rolloutState θ e (m + 1) = .perp := by
      rw [rolloutState_succ_of_SA θ e hSA]
      simp only [stepNext]
      by_cases ha : a_s = 0
      · simp [ha]
      · simp only [ha, ↓reduceIte]; split_ifs <;> simp
    rcases hnext with hg | hp
    · have hSA1 := rolloutSA_of_state_not_explore_g θ e hMg hg (h1 (by rw [hg]; decide))
      rw [show m + 2 = (m + 1) + 1 by omega, rolloutState_succ_of_SA θ e hSA1]; rfl
    · exact rolloutState_perp_of_ge θ e hp (by omega)

-- Wait regime: μEp(HasDoubleExplore) <= 4 * (eMax θ)^2
lemma μEp_HasDoubleExplore_wait {θ : PolicyParam} (hMs : θ.Ms.1 = {0}) (hMg : θ.Mg.1 = {1}) :
    μEp {e : EpSpace | HasDoubleExplore θ e} ≤ ENNReal.ofReal (4 * (eMax θ) ^ 2) := by
  let E (m₁ m₂ : ℕ) : Set EpSpace :=
    {e | (e (some (m₁, 0)) : ℝ) < eMax θ} ∩ {e | (e (some (m₂, 0)) : ℝ) < eMax θ}
  have hsub : {e : EpSpace | HasDoubleExplore θ e} ⊆
      E 0 1 ∪ (E 0 2 ∪ (E 1 2 ∪ E 1 3)) := by
    rintro e ⟨m₁, m₂, hlt, hnp1, hex1, hnp2, hex2⟩
    have hex_first : ∃ m : ℕ, rolloutState θ e m ≠ .perp ∧ rolloutExplore θ e m = true :=
      ⟨m₁, hnp1, hex1⟩
    set k₁ := Nat.find hex_first with hk1_def
    have hk1_spec : rolloutState θ e k₁ ≠ .perp ∧ rolloutExplore θ e k₁ = true := Nat.find_spec hex_first
    have hk1_le_m1 : k₁ ≤ m₁ := Nat.find_min' hex_first ⟨hnp1, hex1⟩
    have hk1_le1 : k₁ ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ k₁ := by omega
      have h0 : rolloutState θ e 0 ≠ .perp → rolloutExplore θ e 0 = false := fun hnp => by
        cases hx : rolloutExplore θ e 0 with
        | false => rfl
        | true => exact absurd ⟨hnp, hx⟩ (Nat.find_min hex_first (by omega : 0 < k₁))
      have h1 : rolloutState θ e 1 ≠ .perp → rolloutExplore θ e 1 = false := fun hnp => by
        cases hx : rolloutExplore θ e 1 with
        | false => rfl
        | true => exact absurd ⟨hnp, hx⟩ (Nat.find_min hex_first (by omega : 1 < k₁))
      have hp2 := greedy_two_step_perp hMs hMg e 0 h0 h1
      exact hk1_spec.1 (rolloutState_perp_of_ge θ e hp2 hge2)
    have hex_second : ∃ d : ℕ, 1 ≤ d ∧ rolloutState θ e (k₁ + d) ≠ .perp ∧
        rolloutExplore θ e (k₁ + d) = true :=
      ⟨m₂ - k₁, by omega, by rwa [Nat.add_sub_of_le (by omega)], by rwa [Nat.add_sub_of_le (by omega)]⟩
    set d := Nat.find hex_second with hd_def
    have hd_spec : 1 ≤ d ∧ rolloutState θ e (k₁ + d) ≠ .perp ∧ rolloutExplore θ e (k₁ + d) = true :=
      Nat.find_spec hex_second
    have hd_le2 : d ≤ 2 := by
      by_contra hgt
      have hge3 : 3 ≤ d := by omega
      have h0 : rolloutState θ e (k₁ + 1) ≠ .perp → rolloutExplore θ e (k₁ + 1) = false := fun hnp => by
        cases hx : rolloutExplore θ e (k₁ + 1) with
        | false => rfl
        | true => exact absurd ⟨le_rfl, hnp, hx⟩ (Nat.find_min hex_second (by omega : 1 < d))
      have h1 : rolloutState θ e (k₁ + 1 + 1) ≠ .perp → rolloutExplore θ e (k₁ + 1 + 1) = false := fun hnp => by
        cases hx : rolloutExplore θ e (k₁ + 1 + 1) with
        | false => rfl
        | true => exact absurd ⟨by omega, hnp, hx⟩ (Nat.find_min hex_second (by omega : 2 < d))
      have hp3 := greedy_two_step_perp hMs hMg e (k₁ + 1) h0 h1
      exact hd_spec.2.1 (rolloutState_perp_of_ge θ e hp3 (by omega))
    have hu1 := explore_slot_lt_eMax hk1_spec.1 hk1_spec.2
    have hu2 := explore_slot_lt_eMax hd_spec.2.1 hd_spec.2.2
    have hd1 : 1 ≤ d := hd_spec.1
    rcases (by omega : k₁ = 0 ∨ k₁ = 1) with hk1 | hk1 <;> rcases (by omega : d = 1 ∨ d = 2) with hd | hd
    · rw [hk1] at hu1 hu2; rw [hd] at hu2; exact Or.inl ⟨hu1, hu2⟩
    · rw [hk1] at hu1 hu2; rw [hd] at hu2; exact Or.inr (Or.inl ⟨hu1, hu2⟩)
    · rw [hk1] at hu1 hu2; rw [hd] at hu2; exact Or.inr (Or.inr (Or.inl ⟨hu1, hu2⟩))
    · rw [hk1] at hu1 hu2; rw [hd] at hu2; exact Or.inr (Or.inr (Or.inr ⟨hu1, hu2⟩))
  have h1 := μEp_explore_pair θ (m₁ := 0) (m₂ := 1) (by decide)
  have h2 := μEp_explore_pair θ (m₁ := 0) (m₂ := 2) (by decide)
  have h3 := μEp_explore_pair θ (m₁ := 1) (m₂ := 2) (by decide)
  have h4 := μEp_explore_pair θ (m₁ := 1) (m₂ := 3) (by decide)
  calc
    μEp {e : EpSpace | HasDoubleExplore θ e}
        ≤ μEp (E 0 1 ∪ (E 0 2 ∪ (E 1 2 ∪ E 1 3))) := measure_mono hsub
    _ ≤ μEp (E 0 1) + (μEp (E 0 2) + (μEp (E 1 2) + μEp (E 1 3))) :=
          le_trans (measure_union_le _ _) (add_le_add le_rfl
            (le_trans (measure_union_le _ _) (add_le_add le_rfl (measure_union_le _ _))))
    _ = ENNReal.ofReal ((eMax θ) ^ 2) + (ENNReal.ofReal ((eMax θ) ^ 2) +
          (ENNReal.ofReal ((eMax θ) ^ 2) + ENNReal.ofReal ((eMax θ) ^ 2))) := by
          rw [h1, h2, h3, h4]
    _ = ENNReal.ofReal (4 * (eMax θ) ^ 2) := by
          have hnn : 0 ≤ (eMax θ) ^ 2 := sq_nonneg _
          rw [← ENNReal.ofReal_add hnn hnn, ← ENNReal.ofReal_add hnn (by linarith),
            ← ENNReal.ofReal_add hnn (by linarith)]
          congr 1; ring

-- Opt regime: μEp(HasExploreBefore L_prefix) <= L_prefix * eMax θ
lemma μEp_HasExploreBefore_opt (θ : PolicyParam) :
    μEp {e : EpSpace | HasExploreBefore θ e L_prefix} ≤ ENNReal.ofReal ((L_prefix : ℝ) * eMax θ) := by
  have hsub : {e : EpSpace | HasExploreBefore θ e L_prefix} ⊆
      ⋃ m ∈ Finset.range L_prefix, {e | (e (some (m, 0)) : ℝ) < eMax θ} := by
    rintro e ⟨m, hm, hnp, hex⟩
    exact Set.mem_biUnion (Finset.mem_range.mpr hm) (explore_slot_lt_eMax hnp hex)
  calc
    μEp {e : EpSpace | HasExploreBefore θ e L_prefix}
        ≤ μEp (⋃ m ∈ Finset.range L_prefix, {e | (e (some (m, 0)) : ℝ) < eMax θ}) := measure_mono hsub
    _ ≤ ∑ m ∈ Finset.range L_prefix, μEp {e | (e (some (m, 0)) : ℝ) < eMax θ} :=
          measure_biUnion_finset_le _ _
    _ = ∑ _m ∈ Finset.range L_prefix, ENNReal.ofReal (eMax θ) :=
          Finset.sum_congr rfl fun m _ => μEp_explore_slot θ m
    _ = ENNReal.ofReal ((L_prefix : ℝ) * eMax θ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

-- Case 4 regime: μEp(HasAnyExplore) <= 2 * eMax θ
lemma μEp_HasAnyExplore_case4 {θ : PolicyParam} {j₀ : Action .s}
    (hMs : θ.Ms.1 = {j₀}) (hMg : θ.Mg.1 = {1}) :
    μEp {e : EpSpace | HasAnyExplore θ e} ≤ ENNReal.ofReal (2 * eMax θ) := by
  have hsub : {e : EpSpace | HasAnyExplore θ e} ⊆
      {e | (e (some (0, 0)) : ℝ) < eMax θ} ∪ {e | (e (some (1, 0)) : ℝ) < eMax θ} := by
    rintro e ⟨m, hnp, hex⟩
    have hex_any : ∃ k : ℕ, rolloutState θ e k ≠ .perp ∧ rolloutExplore θ e k = true := ⟨m, hnp, hex⟩
    set k₁ := Nat.find hex_any with hk1_def
    have hk1_spec : rolloutState θ e k₁ ≠ .perp ∧ rolloutExplore θ e k₁ = true := Nat.find_spec hex_any
    have hk1_le1 : k₁ ≤ 1 := by
      by_contra hgt
      have h0 : rolloutState θ e 0 ≠ .perp → rolloutExplore θ e 0 = false := fun h => by
        cases hx : rolloutExplore θ e 0 with
        | false => rfl
        | true => exact absurd ⟨h, hx⟩ (Nat.find_min hex_any (by omega : 0 < k₁))
      have h1 : rolloutState θ e 1 ≠ .perp → rolloutExplore θ e 1 = false := fun h => by
        cases hx : rolloutExplore θ e 1 with
        | false => rfl
        | true => exact absurd ⟨h, hx⟩ (Nat.find_min hex_any (by omega : 1 < k₁))
      exact hk1_spec.1 (rolloutState_perp_of_ge θ e (greedy_two_step_perp hMs hMg e 0 h0 h1) (by omega))
    have hu := explore_slot_lt_eMax hk1_spec.1 hk1_spec.2
    rcases (by omega : k₁ = 0 ∨ k₁ = 1) with hk1 | hk1
    · rw [hk1] at hu; exact Or.inl hu
    · rw [hk1] at hu; exact Or.inr hu
  calc
    μEp {e : EpSpace | HasAnyExplore θ e}
        ≤ μEp {e | (e (some (0, 0)) : ℝ) < eMax θ} + μEp {e | (e (some (1, 0)) : ℝ) < eMax θ} :=
          le_trans (measure_mono hsub) (measure_union_le _ _)
    _ = ENNReal.ofReal (eMax θ) + ENNReal.ofReal (eMax θ) := by
          rw [μEp_explore_slot, μEp_explore_slot]
    _ = ENNReal.ofReal (2 * eMax θ) := by
          rw [← ENNReal.ofReal_add (le_of_lt (eMax_pos θ)) (le_of_lt (eMax_pos θ)), two_mul]

-- Crash regime: pure-greedy crash trajectory coupling
def grCrashState (j₀ : Action .s) (e : EpSpace) : ℕ → State
  | 0 => initState (e none)
  | m + 1 =>
      match grCrashState j₀ e m with
      | .s => stepNext .s j₀ (e (some (m, 2)))
      | .g => .s
      | .perp => .perp

lemma grCrashState_dep (j₀ : Action .s) (m : ℕ) (e₁ e₂ : EpSpace)
    (hnone : e₁ none = e₂ none)
    (h2 : ∀ k < m, e₁ (some (k, 2)) = e₂ (some (k, 2))) :
    grCrashState j₀ e₁ m = grCrashState j₀ e₂ m := by
  induction m with
  | zero => simp [grCrashState, hnone]
  | succ r ih =>
    have hprev := ih (fun k hk => h2 k (Nat.lt_succ_of_lt hk))
    simp only [grCrashState, hprev, h2 r (Nat.lt_succ_self r)]

lemma measurable_grCrashState (j₀ : Action .s) (m : ℕ) :
    Measurable (fun e : EpSpace => grCrashState j₀ e m) := by
  induction m with
  | zero => exact measurable_initState.comp (measurable_pi_apply (none : Slot))
  | succ r ih =>
    have hstep : Measurable (fun z : State × unitInterval =>
        match z.1 with
        | .s => stepNext .s j₀ z.2
        | .g => .s
        | .perp => .perp) := by
      refine measurable_prod_of_countable_left fun x => ?_
      cases x with
      | s =>
        refine measurable_to_discrete fun y => ?_
        have hq : MeasurableSet {u : unitInterval | (u : ℝ) < qProb} :=
          measurableSet_lt measurable_subtype_coe measurable_const
        by_cases hj : j₀ = 0
        · cases y <;> simp [stepNext, hj]
        · cases y with
          | s =>
            have heq : (fun u : unitInterval => stepNext .s j₀ u) ⁻¹' {.s} = ∅ := by
              ext u; simp [stepNext, hj]; split_ifs <;> decide
            rw [heq]; exact MeasurableSet.empty
          | g =>
            have heq : (fun u : unitInterval => stepNext .s j₀ u) ⁻¹' {.g} =
                {u : unitInterval | (u : ℝ) < qProb} := by
              ext u; simp [stepNext, hj]
            rw [heq]; exact hq
          | perp =>
            have heq : (fun u : unitInterval => stepNext .s j₀ u) ⁻¹' {.perp} =
                {u : unitInterval | (u : ℝ) < qProb}ᶜ := by
              ext u; simp [stepNext, hj]
            rw [heq]; exact hq.compl
      | g => exact measurable_const
      | perp => exact measurable_const
    exact hstep.comp (ih.prodMk (measurable_pi_apply (some (r, 2) : Slot)))

lemma μEp_grCrash_nonperp_le {j₀ : Action .s} (hj₀ : j₀ ≠ 0) (i : ℕ) :
    μEp {e : EpSpace | grCrashState j₀ e (2 * i) ≠ .perp} ≤ (ENNReal.ofReal qProb) ^ i ∧
    μEp {e : EpSpace | grCrashState j₀ e (2 * i + 1) ≠ .perp} ≤ (ENNReal.ofReal qProb) ^ i := by
  let ps (m : ℕ) : ℝ≥0∞ := μEp {e | grCrashState j₀ e m = .s}
  let pg (m : ℕ) : ℝ≥0∞ := μEp {e | grCrashState j₀ e m = .g}
  have hnonperp : ∀ m, μEp {e : EpSpace | grCrashState j₀ e m ≠ .perp} = ps m + pg m := fun m => by
    have heq : {e : EpSpace | grCrashState j₀ e m ≠ .perp} =
        {e | grCrashState j₀ e m = .s} ∪ {e | grCrashState j₀ e m = .g} := by
      ext e; simp only [Set.mem_setOf_eq, Set.mem_union]; cases grCrashState j₀ e m <;> simp
    have hdisj : Disjoint {e : EpSpace | grCrashState j₀ e m = .s} {e | grCrashState j₀ e m = .g} := by
      rw [Set.disjoint_left]; intro e h1 h2
      rw [Set.mem_setOf_eq] at h1 h2; rw [h1] at h2; cases h2
    have hmg : MeasurableSet {e : EpSpace | grCrashState j₀ e m = .g} := by
      change MeasurableSet ((fun e => grCrashState j₀ e m) ⁻¹' {State.g})
      exact measurable_grCrashState j₀ m (MeasurableSet.singleton State.g)
    rw [heq, measure_union hdisj hmg]
  have hps_succ : ∀ m, ps (m + 1) = pg m := fun m => by
    have heq : {e : EpSpace | grCrashState j₀ e (m + 1) = .s} =
        {e | grCrashState j₀ e m = .g} := by
      ext e; simp only [Set.mem_setOf_eq, grCrashState]
      cases grCrashState j₀ e m with
      | s => simp [stepNext, hj₀]; split_ifs <;> decide
      | g => simp
      | perp => simp
    dsimp only [ps, pg]; rw [heq]
  have hpg_succ : ∀ m, pg (m + 1) = ENNReal.ofReal qProb * ps m := fun m => by
    have heq : {e : EpSpace | grCrashState j₀ e (m + 1) = .g} =
        {e | grCrashState j₀ e m = .s} ∩ {e | (e (some (m, 2)) : ℝ) < qProb} := by
      ext e; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, grCrashState]
      cases grCrashState j₀ e m with
      | s => simp [stepNext, hj₀]
      | g => simp
      | perp => simp
    dsimp only [ps, pg]
    rw [heq]
    have hms : MeasurableSet {e : EpSpace | grCrashState j₀ e m = .s} := by
      change MeasurableSet ((fun e => grCrashState j₀ e m) ⁻¹' {State.s})
      exact measurable_grCrashState j₀ m (MeasurableSet.singleton State.s)
    have hmq : MeasurableSet {e : EpSpace | (e (some (m, 2)) : ℝ) < qProb} :=
      measurableSet_lt (measurable_subtype_coe.comp (measurable_pi_apply (some (m, 2) : Slot))) measurable_const
    have hsp := μEp_inter_of_split (fun s : Slot => s ≠ some (m, 2)) hms hmq
      (fun e₁ e₂ h => by
        simp only [Set.mem_setOf_eq]
        rw [grCrashState_dep j₀ m e₁ e₂ (h none (by simp))
          (fun k hk => h (some (k, 2)) (by intro heq; simp only [Option.some.injEq, Prod.mk.injEq] at heq; omega))])
      (fun e₁ e₂ h => by
        have heq2 : e₁ (some (m, 2)) = e₂ (some (m, 2)) := h (some (m, 2)) (by simp)
        simp only [Set.mem_setOf_eq, heq2])
    rw [hsp, mul_comm]
    congr 1
    have hmq0 : MeasurableSet {u : unitInterval | (u : ℝ) < qProb} :=
      measurableSet_lt measurable_subtype_coe measurable_const
    change μEp {e : EpSpace | e (some (m, 2)) ∈ {u : unitInterval | (u : ℝ) < qProb}} = _
    rw [μEp_eval_eq (some (m, 2)) hmq0, μUnit_Iio (by norm_num [qProb])]
  have hsum_even : ∀ k : ℕ, ps (2 * k) + pg (2 * k) ≤ (ENNReal.ofReal qProb) ^ k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, ← hnonperp 0]
      calc μEp {e | grCrashState j₀ e 0 ≠ .perp} ≤ μEp Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    | succ r ih =>
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, hps_succ, hpg_succ, hpg_succ, hps_succ,
        ← mul_add, pow_succ']
      exact mul_le_mul_left' ih _
  have hsum_odd : ps (2 * i + 1) + pg (2 * i + 1) ≤ (ENNReal.ofReal qProb) ^ i := by
    rw [hps_succ, hpg_succ]
    have hq1 : ENNReal.ofReal qProb ≤ 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num [qProb])
    calc pg (2 * i) + ENNReal.ofReal qProb * ps (2 * i)
        ≤ pg (2 * i) + 1 * ps (2 * i) := add_le_add le_rfl (mul_le_mul_right' hq1 _)
      _ = ps (2 * i) + pg (2 * i) := by rw [one_mul, add_comm]
      _ ≤ (ENNReal.ofReal qProb) ^ i := hsum_even i
  rw [hnonperp, hnonperp]
  exact ⟨hsum_even i, hsum_odd⟩

lemma μEp_HasAnyExplore_crash {θ : PolicyParam} {j₀ : Action .s}
    (hj₀ : j₀ ≠ 0) (hMs : θ.Ms.1 = {j₀}) (hMg : θ.Mg.1 = {0}) :
    μEp {e : EpSpace | HasAnyExplore θ e} ≤ ENNReal.ofReal ((2 / (1 - qProb)) * eMax θ) := by
  have hsub : {e : EpSpace | HasAnyExplore θ e} ⊆
      ⋃ m : ℕ, ({e | grCrashState j₀ e m ≠ .perp} ∩ {e | (e (some (m, 0)) : ℝ) < eMax θ}) := by
    rintro e ⟨m₀, hnp0, hex0⟩
    have hex : ∃ m : ℕ, rolloutState θ e m ≠ .perp ∧ rolloutExplore θ e m = true := ⟨m₀, hnp0, hex0⟩
    let m := Nat.find hex
    have hm_spec := Nat.find_spec hex
    have hcouple : ∀ k ≤ m, rolloutState θ e k = grCrashState j₀ e k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr1
        have hprev := ih (by omega)
        have hno_r : rolloutState θ e r ≠ .perp → rolloutExplore θ e r = false := fun hnp => by
          cases hx : rolloutExplore θ e r with
          | false => rfl
          | true => exact absurd ⟨hnp, hx⟩ (Nat.find_min hex (by omega : r < m))
        cases hrs : rolloutState θ e r with
        | perp =>
          have hp1 : rolloutState θ e (r + 1) = .perp := rolloutState_perp_of_ge θ e hrs (by omega)
          rw [hp1]; simp [grCrashState, ← hprev, hrs]
        | s =>
          have hSA := rolloutSA_of_state_not_explore_s θ e hMs hrs (hno_r (by rw [hrs]; decide))
          rw [rolloutState_succ_of_SA θ e hSA]
          simp [grCrashState, ← hprev, hrs]
        | g =>
          have hSA := rolloutSA_of_state_not_explore_g θ e hMg hrs (hno_r (by rw [hrs]; decide))
          rw [rolloutState_succ_of_SA θ e hSA]
          simp [grCrashState, ← hprev, hrs, stepNext]
    refine Set.mem_iUnion.mpr ⟨m, ?_, explore_slot_lt_eMax hm_spec.1 hm_spec.2⟩
    show grCrashState j₀ e m ≠ .perp
    rw [← hcouple m le_rfl]
    exact hm_spec.1
  have hindep : ∀ m : ℕ,
      μEp ({e | grCrashState j₀ e m ≠ .perp} ∩ {e | (e (some (m, 0)) : ℝ) < eMax θ}) =
      μEp {e | grCrashState j₀ e m ≠ .perp} * ENNReal.ofReal (eMax θ) := fun m => by
    have hm1 : MeasurableSet {e : EpSpace | grCrashState j₀ e m ≠ .perp} := by
      change MeasurableSet (((fun e => grCrashState j₀ e m) ⁻¹' {State.perp})ᶜ)
      exact (measurable_grCrashState j₀ m (MeasurableSet.singleton State.perp)).compl
    have hm2 : MeasurableSet {e : EpSpace | (e (some (m, 0)) : ℝ) < eMax θ} :=
      measurableSet_lt (measurable_subtype_coe.comp (measurable_pi_apply (some (m, 0) : Slot))) measurable_const
    have hsp := μEp_inter_of_split (fun s : Slot => s ≠ some (m, 0)) hm1 hm2
      (fun e₁ e₂ h => by
        simp only [Set.mem_setOf_eq]
        rw [grCrashState_dep j₀ m e₁ e₂ (h none (by simp))
          (fun k _ => h (some (k, 2)) (by intro heq; simp only [Option.some.injEq, Prod.mk.injEq] at heq; exact (by decide : (2 : Fin 4) ≠ 0) heq.2))])
      (fun e₁ e₂ h => by
        have heq0 : e₁ (some (m, 0)) = e₂ (some (m, 0)) := h (some (m, 0)) (by simp)
        simp only [Set.mem_setOf_eq, heq0])
    rw [hsp, μEp_explore_slot]
  have htsum_gr : ∑' m : ℕ, μEp {e | grCrashState j₀ e m ≠ .perp} ≤
      ENNReal.ofReal (2 / (1 - qProb)) := by
    rw [← tsum_even_add_odd ENNReal.summable ENNReal.summable]
    calc
      (∑' i : ℕ, μEp {e | grCrashState j₀ e (2 * i) ≠ .perp}) +
          (∑' i : ℕ, μEp {e | grCrashState j₀ e (2 * i + 1) ≠ .perp})
          ≤ (∑' i : ℕ, (ENNReal.ofReal qProb) ^ i) + (∑' i : ℕ, (ENNReal.ofReal qProb) ^ i) :=
            add_le_add (ENNReal.tsum_le_tsum fun i => (μEp_grCrash_nonperp_le hj₀ i).1)
              (ENNReal.tsum_le_tsum fun i => (μEp_grCrash_nonperp_le hj₀ i).2)
      _ = ENNReal.ofReal (1 / (1 - qProb)) + ENNReal.ofReal (1 / (1 - qProb)) := by
            have hgeo : ∑' i : ℕ, (ENNReal.ofReal qProb) ^ i = ENNReal.ofReal (1 / (1 - qProb)) := by
              have heq : (fun i : ℕ => (ENNReal.ofReal qProb) ^ i) = fun i => ENNReal.ofReal (qProb ^ i) := by
                funext i; exact (ENNReal.ofReal_pow (by norm_num [qProb]) i).symm
              rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun i => pow_nonneg (by norm_num [qProb]) i)
                (summable_geometric_of_lt_one (by norm_num [qProb]) (by norm_num [qProb])),
                tsum_geometric_of_lt_one (by norm_num [qProb]) (by norm_num [qProb]), one_div]
            rw [hgeo]
      _ = ENNReal.ofReal (2 / (1 - qProb)) := by
            rw [← ENNReal.ofReal_add (by norm_num [qProb]) (by norm_num [qProb])]; congr 1; ring
  calc
    μEp {e : EpSpace | HasAnyExplore θ e}
        ≤ ∑' m : ℕ, μEp ({e | grCrashState j₀ e m ≠ .perp} ∩ {e | (e (some (m, 0)) : ℝ) < eMax θ}) :=
          le_trans (measure_mono hsub) (measure_iUnion_le _)
    _ = ∑' m : ℕ, μEp {e | grCrashState j₀ e m ≠ .perp} * ENNReal.ofReal (eMax θ) := by
          simp_rw [hindep]
    _ = (∑' m : ℕ, μEp {e | grCrashState j₀ e m ≠ .perp}) * ENNReal.ofReal (eMax θ) :=
          ENNReal.tsum_mul_right
    _ ≤ ENNReal.ofReal (2 / (1 - qProb)) * ENNReal.ofReal (eMax θ) :=
          mul_le_mul_right' htsum_gr _
    _ = ENNReal.ofReal ((2 / (1 - qProb)) * eMax θ) :=
          (ENNReal.ofReal_mul (by norm_num [qProb])).symm

-- Section 7.5: Lemma 8 — Global bad-exploration probability via Abel summation

def G_clean : Set Ω :=
  {ω : Ω | ∀ t : ℕ, k0 ≤ t → (t : ℕ∞) < tau ω → B_bad t ω = 0 ∧ D_dbl t ω = 0}

lemma measurableSet_G_clean : MeasurableSet G_clean := by
  have heq : G_clean = ⋂ t : ℕ, ⋂ _ : k0 ≤ t,
      ({ω | (t : ℕ∞) < tau ω}ᶜ ∪ ((B_bad t ⁻¹' {0}) ∩ (D_dbl t ⁻¹' {0}))) := by
    ext ω
    simp only [G_clean, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact forall_congr' fun t => forall_congr' fun _ => imp_iff_not_or
  rw [heq]
  exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
    (measurableSet_lt_tau t).compl.union
      ((measurable_B_bad t (MeasurableSet.singleton 0)).inter
        (measurable_D_dbl t (MeasurableSet.singleton 0)))

-- Pathwise Abel summation bound on sum_{t=k0}^{N-1} 1{t < tau ∧ ¬IsWait t} t^(-theta)
lemma abel_nonwait_sum_le {N : ℕ} (hN : k0 < N) (ω : Ω) :
    (∑ t ∈ Finset.Ico k0 N,
        if (t : ℕ∞) < tau ω ∧ ¬ IsWait t ω then (t : ℝ) ^ (-theta) else 0) ≤
      (C_T + 1) * ((N : ℝ) ^ (1 - theta) * ((N - 1 : ℕ) : ℝ) ^ (-theta)) +
      2 * theta * (C_T + 1) * (((k0 - 1 : ℕ) : ℝ) ^ (1 - 2 * theta) / (2 * theta - 1)) := by
  let a : ℕ → ℝ := fun t => if (t : ℕ∞) < tau ω ∧ ¬ IsWait t ω then 1 else 0
  let A : ℕ → ℝ := fun k => ∑ t ∈ Finset.Ico k0 (k + 1), a t
  -- Bound A k <= (C_T + 1) * (k + 1)^(1 - theta) for all k >= k0!
  have hA_bound : ∀ k : ℕ, k0 ≤ k → A k ≤ (C_T + 1) * ((k + 1 : ℕ) : ℝ) ^ (1 - theta) := by
    intro k hk
    by_cases hex : ∃ t ∈ Finset.Ico k0 (k + 1), (t : ℕ∞) < tau ω
    · let S : Finset ℕ := (Finset.Ico k0 (k + 1)).filter fun t : ℕ => (t : ℕ∞) < tau ω
      have hSne : S.Nonempty := by rcases hex with ⟨t, ht, hlt⟩; exact ⟨t, Finset.mem_filter.mpr ⟨ht, hlt⟩⟩
      let m := S.max' hSne
      have hm_mem := Finset.max'_mem S hSne
      have hm_Ico := (Finset.mem_filter.mp hm_mem).1
      have hm_lt : (m : ℕ∞) < tau ω := (Finset.mem_filter.mp hm_mem).2
      have hm0 : k0 ≤ m := (Finset.mem_Ico.mp hm_Ico).1
      have hmk : m ≤ k := by have := (Finset.mem_Ico.mp hm_Ico).2; omega
      have hInv_m : AllInv m ω := allInv_of_lt_tau hm0 hm_lt
      -- Every t in [k0, k+1) with t < tau has t <= m; for t < m, t in [k0, m) has AllInv t!
      have hsum_le : A k ≤ (T_nw m ω : ℝ) + 1 := by
        have hsplit : A k = ∑ t ∈ Finset.Ico k0 m, a t + ∑ t ∈ Finset.Ico m (k + 1), a t := by
          unfold A; exact (Finset.sum_Ico_consecutive a hm0 (by omega)).symm
        rw [hsplit]
        have hleft : ∑ t ∈ Finset.Ico k0 m, a t ≤ (T_nw m ω : ℝ) := by
          unfold T_nw T_opt T_cr T_se
          push_cast
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun t ht => ?_
          dsimp only [a]
          by_cases hcond : (t : ℕ∞) < tau ω ∧ ¬ IsWait t ω
          · rw [if_pos hcond]
            have hInv_t := allInv_of_lt_tau (Finset.mem_Ico.mp ht).1 hcond.1
            rcases regimes_exhaustive hInv_t.2.2.2.2.1 hInv_t.2.2.2.2.2.1 with hw | ho | hc | h4
            · exact absurd hw hcond.2
            · simp only [ho, ↓reduceIte]; split_ifs <;> norm_num
            · simp only [hc, ↓reduceIte]; split_ifs <;> norm_num
            · simp only [h4, ↓reduceIte]; split_ifs <;> norm_num
          · rw [if_neg hcond]; split_ifs <;> norm_num
        have hright : ∑ t ∈ Finset.Ico m (k + 1), a t ≤ 1 := by
          rw [Finset.sum_eq_single m]
          · dsimp only [a]; split_ifs <;> norm_num
          · intro t ht hne
            have hgt : m < t := by have := (Finset.mem_Ico.mp ht).1; omega
            have hnotlt : ¬ ((t : ℕ∞) < tau ω) := by
              intro hlt
              have hmemS : t ∈ S := Finset.mem_filter.mpr
                ⟨Finset.mem_Ico.mpr ⟨by omega, (Finset.mem_Ico.mp ht).2⟩, hlt⟩
              have := Finset.le_max' S t hmemS
              omega
            dsimp only [a]; rw [if_neg (fun h => hnotlt h.1)]
          · intro h; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) h
        linarith
      have hTnw_le : (T_nw m ω : ℝ) ≤ C_T * (m : ℝ) ^ (1 - theta) := by
        unfold T_nw C_T; push_cast
        linarith [hInv_m.2.2.1.1, hInv_m.2.2.1.2.1, hInv_m.2.2.1.2.2]
      have hpow_m : (m : ℝ) ^ (1 - theta) ≤ ((k + 1 : ℕ) : ℝ) ^ (1 - theta) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) (by norm_num [theta])
      have h1_le : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (1 - theta) :=
        Real.one_le_rpow (by have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega); exact this)
          (by norm_num [theta])
      have hCT_nn : 0 ≤ C_T := by linarith [C_T_bounds]
      have hmul := mul_le_mul_of_nonneg_left hpow_m hCT_nn
      linarith
    · have hzero : A k = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        push_neg at hex
        have hnotlt : ¬ ((t : ℕ∞) < tau ω) := not_lt.mpr (hex t ht)
        dsimp only [a]; rw [if_neg (fun h => hnotlt h.1)]
      rw [hzero]
      have hCT_nn : 0 ≤ C_T + 1 := by linarith [C_T_bounds]
      exact mul_nonneg hCT_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  -- Exact Abel summation by parts on Finset.Ico k0 N
  have habel : (∑ t ∈ Finset.Ico k0 N, a t * (t : ℝ) ^ (-theta)) =
      A (N - 1) * ((N - 1 : ℕ) : ℝ) ^ (-theta) +
      ∑ t ∈ Finset.Ico k0 (N - 1), A t * ((t : ℝ) ^ (-theta) - ((t + 1 : ℕ) : ℝ) ^ (-theta)) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show k0 + 1 ≤ N by omega)
    subst hd
    induction d with
    | zero =>
      simp only [add_zero, Nat.add_sub_cancel, Finset.Ico_self, Finset.sum_empty, add_zero]
      have h1 : Finset.Ico k0 (k0 + 1) = {k0} := Nat.Ico_succ_singleton k0
      simp [A, h1]
    | succ r ih =>
      have hN1 : k0 + 1 + r + 1 - 1 = k0 + r + 1 := by omega
      have hN0 : k0 + 1 + r - 1 = k0 + r := by omega
      have hih := ih (by omega)
      rw [hN0] at hih
      rw [show k0 + 1 + (r + 1) = (k0 + 1 + r) + 1 by omega, Finset.sum_Ico_succ_top (by omega), hih]
      rw [hN1, Finset.sum_Ico_succ_top (by omega)]
      have hA_succ : A (k0 + r + 1) = A (k0 + r) + a (k0 + r + 1) := by
        dsimp only [A]
        rw [show k0 + r + 1 + 1 = (k0 + r + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      rw [show k0 + 1 + r = k0 + r + 1 by omega, hA_succ]
      ring
  have hlhs_eq : (∑ t ∈ Finset.Ico k0 N,
      if (t : ℕ∞) < tau ω ∧ ¬ IsWait t ω then (t : ℝ) ^ (-theta) else 0) =
      ∑ t ∈ Finset.Ico k0 N, a t * (t : ℝ) ^ (-theta) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [a]; split_ifs <;> simp
  rw [hlhs_eq, habel]
  have hterm1 : A (N - 1) * ((N - 1 : ℕ) : ℝ) ^ (-theta) ≤
      (C_T + 1) * ((N : ℝ) ^ (1 - theta) * ((N - 1 : ℕ) : ℝ) ^ (-theta)) := by
    have h1 := hA_bound (N - 1) (by omega)
    rw [show N - 1 + 1 = N by omega] at h1
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hterm2 : ∑ t ∈ Finset.Ico k0 (N - 1), A t * ((t : ℝ) ^ (-theta) - ((t + 1 : ℕ) : ℝ) ^ (-theta)) ≤
      2 * theta * (C_T + 1) * (((k0 - 1 : ℕ) : ℝ) ^ (1 - 2 * theta) / (2 * theta - 1)) := by
    have h2 : ∑ t ∈ Finset.Ico k0 (N - 1), A t * ((t : ℝ) ^ (-theta) - ((t + 1 : ℕ) : ℝ) ^ (-theta)) ≤
        ∑ t ∈ Finset.Ico k0 (N - 1), (2 * theta * (C_T + 1)) * (t : ℝ) ^ (-(2 * theta)) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have ht0 : k0 ≤ t := (Finset.mem_Ico.mp ht).1
      have ht1 : 1 ≤ t := le_trans k0_pos ht0
      have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
      have hA_le := hA_bound t ht0
      have hd_le := rpow_neg_theta_sub_succ_le ht1
      have hd_nn : 0 ≤ (t : ℝ) ^ (-theta) - ((t + 1 : ℕ) : ℝ) ^ (-theta) := by
        rw [sub_nonneg, Real.rpow_neg (le_of_lt htpos), Real.rpow_neg (Nat.cast_nonneg _)]
        exact inv_anti₀ (Real.rpow_pos_of_pos htpos _)
          (Real.rpow_le_rpow (le_of_lt htpos) (Nat.cast_le.mpr (Nat.le_succ t)) (by norm_num [theta]))
      have ht1_le : ((t + 1 : ℕ) : ℝ) ^ (1 - theta) ≤ 2 * (t : ℝ) ^ (1 - theta) := by
        have hle2 : ((t + 1 : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by
          have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht1
          push_cast; linarith
        calc ((t + 1 : ℕ) : ℝ) ^ (1 - theta)
            ≤ (2 * (t : ℝ)) ^ (1 - theta) := Real.rpow_le_rpow (Nat.cast_nonneg _) hle2 (by norm_num [theta])
          _ = (2 : ℝ) ^ (1 - theta) * (t : ℝ) ^ (1 - theta) := Real.mul_rpow (by norm_num) (le_of_lt htpos)
          _ ≤ 2 * (t : ℝ) ^ (1 - theta) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt htpos) _)
              calc (2 : ℝ) ^ (1 - theta) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [theta])
                _ = 2 := Real.rpow_one 2
      have hpow_comb : (t : ℝ) ^ (1 - theta) * (t : ℝ) ^ (-theta - 1) = (t : ℝ) ^ (-(2 * theta)) := by
        rw [← Real.rpow_add htpos, show (1 - theta) + (-theta - 1) = -(2 * theta) by ring]
      have hCT_nn : 0 ≤ C_T + 1 := by linarith [C_T_bounds]
      calc A t * ((t : ℝ) ^ (-theta) - ((t + 1 : ℕ) : ℝ) ^ (-theta))
          ≤ ((C_T + 1) * ((t + 1 : ℕ) : ℝ) ^ (1 - theta)) * (theta * (t : ℝ) ^ (-theta - 1)) :=
            mul_le_mul hA_le hd_le hd_nn (mul_nonneg hCT_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        _ ≤ ((C_T + 1) * (2 * (t : ℝ) ^ (1 - theta))) * (theta * (t : ℝ) ^ (-theta - 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht1_le hCT_nn)
              (mul_nonneg (by norm_num [theta]) (Real.rpow_nonneg (le_of_lt htpos) _))
        _ = (2 * theta * (C_T + 1)) * ((t : ℝ) ^ (1 - theta) * (t : ℝ) ^ (-theta - 1)) := by ring
        _ = (2 * theta * (C_T + 1)) * (t : ℝ) ^ (-(2 * theta)) := by rw [hpow_comb]
    have hk2 : 2 ≤ k0 := by
      have : (2 : ℝ) ≤ (k0 : ℝ) := by
        rw [k0_cast_pow]
        calc (2 : ℝ) ≤ 10 := by norm_num
          _ ≤ (10 : ℝ) ^ 55 := le_self_pow₀ (by norm_num) (by norm_num)
      exact_mod_cast this
    calc
      ∑ t ∈ Finset.Ico k0 (N - 1), A t * ((t : ℝ) ^ (-theta) - ((t + 1 : ℕ) : ℝ) ^ (-theta))
          ≤ (2 * theta * (C_T + 1)) * ∑ t ∈ Finset.Ico k0 (N - 1), (t : ℝ) ^ (-(2 * theta)) := by
            rw [Finset.mul_sum]; exact h2
      _ ≤ (2 * theta * (C_T + 1)) * (((k0 - 1 : ℕ) : ℝ) ^ (1 - 2 * theta) / (2 * theta - 1)) :=
            mul_le_mul_of_nonneg_left (sum_rpow_neg_two_theta_le hk2)
              (mul_nonneg (by norm_num [theta]) (by linarith [C_T_bounds]))
  linarith

-- Helper lemmas for Lemma 8 (split to keep kernel check shallow and fast)
private lemma lemma8_stepD {t : ℕ} (ht0 : k0 ≤ t) :
    ∫⁻ ω, E_init.indicator 1 ω *
      ({ω' | (t : ℕ∞) < tau ω' ∧ D_dbl t ω' = 1}).indicator 1 ω ∂μ ≤
    ENNReal.ofReal (4 * c_eps ^ 2 * (t : ℝ) ^ (-(2 * theta))) * μ E_init := by
  have hm_lt := measurableSet_lt_tau t
  have hm_D1 : MeasurableSet {ω' | D_dbl t ω' = 1} := measurable_D_dbl t (MeasurableSet.singleton 1)
  have hrewrite : (fun ω => E_init.indicator (1 : Ω → ℝ≥0∞) ω *
      ({ω' | (t : ℕ∞) < tau ω' ∧ D_dbl t ω' = 1}).indicator 1 ω) =
      fun ω => (E_init ∩ {ω' | (t : ℕ∞) < tau ω'}).indicator 1 ω *
        ({ω' | D_dbl t ω' = 1}).indicator 1 ω := by
    funext ω
    by_cases hE : ω ∈ E_init <;> by_cases hlt : (t : ℕ∞) < tau ω <;> by_cases hD : D_dbl t ω = 1 <;>
      simp [hE, hlt, hD]
  rw [hrewrite]
  have hg_dep : DependsOnPrefix t ((E_init ∩ {ω' | (t : ℕ∞) < tau ω'}).indicator (1 : Ω → ℝ≥0∞)) := by
    intro ω₁ ω₂ heq
    have h1 : ω₁ ∈ E_init ↔ ω₂ ∈ E_init :=
      dependsOnPrefix_E_init ω₁ ω₂ fun s hs => heq s (lt_of_lt_of_le hs ht0)
    have h2 : (t : ℕ∞) < tau ω₁ ↔ (t : ℕ∞) < tau ω₂ := dependsOnPrefix_lt_tau t ω₁ ω₂ heq
    by_cases h : ω₁ ∈ E_init ∧ (t : ℕ∞) < tau ω₁
    · rw [Set.indicator_of_mem (show ω₁ ∈ E_init ∩ {ω' | (t : ℕ∞) < tau ω'} from h),
        Set.indicator_of_mem (show ω₂ ∈ E_init ∩ {ω' | (t : ℕ∞) < tau ω'} from ⟨h1.mp h.1, h2.mp h.2⟩)]
      rfl
    · rw [Set.indicator_of_notMem (show ω₁ ∉ E_init ∩ {ω' | (t : ℕ∞) < tau ω'} from h),
        Set.indicator_of_notMem (show ω₂ ∉ E_init ∩ {ω' | (t : ℕ∞) < tau ω'} from fun h' => h ⟨h1.mpr h'.1, h2.mpr h'.2⟩)]
  have hm_one : Measurable (1 : Ω → ℝ≥0∞) := measurable_const
  rw [lintegral_mul_stepLInt hg_dep (hm_one.indicator (measurableSet_E_init.inter hm_lt))
    (hm_one.indicator hm_D1)]
  have hpw : ∀ ω : Ω,
      (E_init ∩ {ω' | (t : ℕ∞) < tau ω'}).indicator (1 : Ω → ℝ≥0∞) ω *
        stepLInt t (({ω' | D_dbl t ω' = 1}).indicator 1) ω ≤
      ENNReal.ofReal (4 * c_eps ^ 2 * (t : ℝ) ^ (-(2 * theta))) * E_init.indicator 1 ω := by
    intro ω
    by_cases hmem : ω ∈ E_init ∩ {ω' | (t : ℕ∞) < tau ω'}
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem.1, Pi.one_apply, one_mul, mul_one]
      have hInv := allInv_of_lt_tau ht0 hmem.2
      by_cases hw : IsWait t ω
      · have hupd : (fun e : EpSpace => ({ω' | D_dbl t ω' = 1}).indicator (1 : Ω → ℝ≥0∞)
            (Function.update ω t e)) =
            ({e : EpSpace | HasDoubleExplore (param_alg t ω) e}).indicator 1 := by
          funext e
          have hp := dependsOnPrefix_update_self (dependsOnPrefix_param_alg t) ω e
          have hw' : IsWait t (Function.update ω t e) := by unfold IsWait; rw [hp]; exact hw
          by_cases hd : HasDoubleExplore (param_alg t ω) e
          · have hD1 : Function.update ω t e ∈ {ω' | D_dbl t ω' = 1} := by
              show D_dbl t (Function.update ω t e) = 1
              unfold D_dbl; rw [if_pos ⟨hw', by rw [hp, Function.update_self]; exact hd⟩]
            rw [Set.indicator_of_mem hD1, Set.indicator_of_mem (show e ∈ {e | HasDoubleExplore (param_alg t ω) e} from hd)]
            rfl
          · have hD0 : Function.update ω t e ∉ {ω' | D_dbl t ω' = 1} := by
              show D_dbl t (Function.update ω t e) ≠ 1
              unfold D_dbl; rw [if_neg (by rintro ⟨_, h⟩; rw [hp, Function.update_self] at h; exact hd h)]; decide
            rw [Set.indicator_of_notMem hD0, Set.indicator_of_notMem (show e ∉ {e | HasDoubleExplore (param_alg t ω) e} from hd)]
        unfold stepLInt
        rw [hupd, lintegral_indicator_one (measurableSet_HasDoubleExplore _)]
        have hbound := μEp_HasDoubleExplore_wait hw.1 hw.2
        have hemax_le : eMax (param_alg t ω) ≤ c_eps * (t : ℝ) ^ (-theta) := by
          have ⟨hes, heg, _⟩ := eps_bounds_of_Inv1 ht0 hInv.1
          have hcg : c_eps_g ≤ c_eps := by norm_num [c_eps, c_eps_g, c_eps_s]
          have hnn : 0 ≤ (t : ℝ) ^ (-theta) := Real.rpow_nonneg (Nat.cast_nonneg _) _
          exact max_le hes (le_trans heg (mul_le_mul_of_nonneg_right hcg hnn))
        have hsq : 4 * (eMax (param_alg t ω)) ^ 2 ≤ 4 * c_eps ^ 2 * (t : ℝ) ^ (-(2 * theta)) := by
          have h1 : (eMax (param_alg t ω)) ^ 2 ≤ (c_eps * (t : ℝ) ^ (-theta)) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt (eMax_pos _)) hemax_le 2
          have h2 : (c_eps * (t : ℝ) ^ (-theta)) ^ 2 = c_eps ^ 2 * (t : ℝ) ^ (-(2 * theta)) := by
            rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ (-theta)) 2,
              ← Real.rpow_mul (Nat.cast_nonneg _)]
            congr 2; ring
          linarith
        exact le_trans hbound (ENNReal.ofReal_le_ofReal hsq)
      · have hupd : (fun e : EpSpace => ({ω' | D_dbl t ω' = 1}).indicator (1 : Ω → ℝ≥0∞)
            (Function.update ω t e)) = fun _ => 0 := by
          funext e
          have hp := dependsOnPrefix_update_self (dependsOnPrefix_param_alg t) ω e
          have hnw' : ¬ IsWait t (Function.update ω t e) := by unfold IsWait; rw [hp]; exact hw
          have hD0 : Function.update ω t e ∉ {ω' | D_dbl t ω' = 1} := by
            show D_dbl t (Function.update ω t e) ≠ 1
            unfold D_dbl; rw [if_neg (fun h => hnw' h.1)]; decide
          rw [Set.indicator_of_notMem hD0]
        unfold stepLInt; rw [hupd, lintegral_zero]; exact zero_le _
    · rw [Set.indicator_of_notMem hmem, zero_mul]; exact zero_le _
  calc
    ∫⁻ ω, (E_init ∩ {ω' | (t : ℕ∞) < tau ω'}).indicator 1 ω *
        stepLInt t (({ω' | D_dbl t ω' = 1}).indicator 1) ω ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal (4 * c_eps ^ 2 * (t : ℝ) ^ (-(2 * theta))) *
            E_init.indicator 1 ω ∂μ := lintegral_mono hpw
    _ = ENNReal.ofReal (4 * c_eps ^ 2 * (t : ℝ) ^ (-(2 * theta))) * μ E_init := by
        rw [lintegral_const_mul _ (hm_one.indicator measurableSet_E_init),
          lintegral_indicator_one measurableSet_E_init]

private lemma lemma8_stepB {t : ℕ} (ht0 : k0 ≤ t) :
    ∫⁻ ω, E_init.indicator 1 ω *
      ({ω' | (t : ℕ∞) < tau ω' ∧ B_bad t ω' = 1}).indicator 1 ω ∂μ ≤
    ∫⁻ ω, E_init.indicator 1 ω *
      ENNReal.ofReal (C_B * if (t : ℕ∞) < tau ω ∧ ¬ IsWait t ω then (t : ℝ) ^ (-theta) else 0) ∂μ := by
  have hm_lt := measurableSet_lt_tau t
  have hm_B1 : MeasurableSet {ω' | B_bad t ω' = 1} := measurable_B_bad t (MeasurableSet.singleton 1)
  have hrewrite : (fun ω => E_init.indicator (1 : Ω → ℝ≥0∞) ω *
      ({ω' | (t : ℕ∞) < tau ω' ∧ B_bad t ω' = 1}).indicator 1 ω) =
      fun ω => (E_init ∩ {ω' | (t : ℕ∞) < tau ω'}).indicator 1 ω *
        ({ω' | B_bad t ω' = 1}).indicator 1 ω := by
    funext ω
    by_cases hE : ω ∈ E_init <;> by_cases hlt : (t : ℕ∞) < tau ω <;> by_cases hB : B_bad t ω = 1 <;>
      simp [hE, hlt, hB]
  rw [hrewrite]
  have hg_dep : DependsOnPrefix t ((E_init ∩ {ω' | (t : ℕ∞) < tau ω'}).indicator (1 : Ω → ℝ≥0∞)) := by
    intro ω₁ ω₂ heq
    have h1 : ω₁ ∈ E_init ↔ ω₂ ∈ E_init :=
      dependsOnPrefix_E_init ω₁ ω₂ fun s hs => heq s (lt_of_lt_of_le hs ht0)
    have h2 : (t : ℕ∞) < tau ω₁ ↔ (t : ℕ∞) < tau ω₂ := dependsOnPrefix_lt_tau t ω₁ ω₂ heq
    by_cases h : ω₁ ∈ E_init ∧ (t : ℕ∞) < tau ω₁
    · rw [Set.indicator_of_mem (show ω₁ ∈ E_init ∩ {ω' | (t : ℕ∞) < tau ω'} from h),
        Set.indicator_of_mem (show ω₂ ∈ E_init ∩ {ω' | (t : ℕ∞) < tau ω'} from ⟨h1.mp h.1, h2.mp h.2⟩)]
      rfl
    · rw [Set.indicator_of_notMem (show ω₁ ∉ E_init ∩ {ω' | (t : ℕ∞) < tau ω'} from h),
        Set.indicator_of_notMem (show ω₂ ∉ E_init ∩ {ω' | (t : ℕ∞) < tau ω'} from fun h' => h ⟨h1.mpr h'.1, h2.mpr h'.2⟩)]
  have hm_one : Measurable (1 : Ω → ℝ≥0∞) := measurable_const
  rw [lintegral_mul_stepLInt hg_dep (hm_one.indicator (measurableSet_E_init.inter hm_lt))
    (hm_one.indicator hm_B1)]
  refine lintegral_mono fun ω => ?_
  by_cases hmem : ω ∈ E_init ∩ {ω' | (t : ℕ∞) < tau ω'}
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem.1, Pi.one_apply, one_mul, one_mul]
    have hInv := allInv_of_lt_tau ht0 hmem.2
    have hemax_le : eMax (param_alg t ω) ≤ c_eps * (t : ℝ) ^ (-theta) := by
      have ⟨hes, heg, _⟩ := eps_bounds_of_Inv1 ht0 hInv.1
      have hcg : c_eps_g ≤ c_eps := by norm_num [c_eps, c_eps_g, c_eps_s]
      exact max_le hes (le_trans heg (mul_le_mul_of_nonneg_right hcg (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    rcases regimes_exhaustive hInv.2.2.2.2.1 hInv.2.2.2.2.2.1 with hw | ho | hc | h4
    · have hupd : (fun e : EpSpace => ({ω' | B_bad t ω' = 1}).indicator (1 : Ω → ℝ≥0∞)
          (Function.update ω t e)) = fun _ => 0 := by
        funext e
        have hp := dependsOnPrefix_update_self (dependsOnPrefix_param_alg t) ω e
        have hw' : IsWait t (Function.update ω t e) := by unfold IsWait; rw [hp]; exact hw
        have hdisj := (regimes_disjoint t (Function.update ω t e)).1 hw'
        have hB0 : Function.update ω t e ∉ {ω' | B_bad t ω' = 1} := by
          show B_bad t (Function.update ω t e) ≠ 1
          unfold B_bad
          rw [if_neg (by rintro (⟨h, _⟩ | ⟨h | h, _⟩); exact hdisj.1 h; exact hdisj.2.1 h; exact hdisj.2.2 h)]
          decide
        rw [Set.indicator_of_notMem hB0]
      unfold stepLInt; rw [hupd, lintegral_zero]; exact zero_le _
    · have hnw : ¬ IsWait t ω := fun hw => (regimes_disjoint t ω).1 hw |>.1 ho
      rw [if_pos ⟨hmem.2, hnw⟩]
      have hupd : (fun e : EpSpace => ({ω' | B_bad t ω' = 1}).indicator (1 : Ω → ℝ≥0∞)
          (Function.update ω t e)) =
          ({e : EpSpace | HasExploreBefore (param_alg t ω) e L_prefix}).indicator 1 := by
        funext e
        have hp := dependsOnPrefix_update_self (dependsOnPrefix_param_alg t) ω e
        have ho' : IsOpt t (Function.update ω t e) := by unfold IsOpt; rw [hp]; exact ho
        have hdisj := (regimes_disjoint t (Function.update ω t e)).2.1 ho'
        by_cases hb : HasExploreBefore (param_alg t ω) e L_prefix
        · have hB1 : Function.update ω t e ∈ {ω' | B_bad t ω' = 1} := by
            show B_bad t (Function.update ω t e) = 1
            unfold B_bad; rw [if_pos (Or.inl ⟨ho', by rw [hp, Function.update_self]; exact hb⟩)]
          rw [Set.indicator_of_mem hB1, Set.indicator_of_mem (show e ∈ {e | HasExploreBefore (param_alg t ω) e L_prefix} from hb)]
          rfl
        · have hB0 : Function.update ω t e ∉ {ω' | B_bad t ω' = 1} := by
            show B_bad t (Function.update ω t e) ≠ 1
            unfold B_bad
            rw [if_neg (by
              rintro (⟨_, h⟩ | ⟨h | h, _⟩)
              · rw [hp, Function.update_self] at h; exact hb h
              · exact hdisj.1 h
              · exact hdisj.2 h)]
            decide
          rw [Set.indicator_of_notMem hB0, Set.indicator_of_notMem (show e ∉ {e | HasExploreBefore (param_alg t ω) e L_prefix} from hb)]
      unfold stepLInt
      rw [hupd, lintegral_indicator_one (measurableSet_HasExploreBefore _ _)]
      refine le_trans (μEp_HasExploreBefore_opt _) (ENNReal.ofReal_le_ofReal ?_)
      have hL : (L_prefix : ℝ) ≤ 2000 := by unfold L_prefix; norm_num
      unfold C_B
      have h1 : (L_prefix : ℝ) * eMax (param_alg t ω) ≤ 2000 * (c_eps * (t : ℝ) ^ (-theta)) :=
        mul_le_mul hL hemax_le (le_of_lt (eMax_pos _)) (by norm_num)
      linarith
    · have hnw : ¬ IsWait t ω := fun hw => (regimes_disjoint t ω).1 hw |>.2.1 hc
      rw [if_pos ⟨hmem.2, hnw⟩]
      have hupd : (fun e : EpSpace => ({ω' | B_bad t ω' = 1}).indicator (1 : Ω → ℝ≥0∞)
          (Function.update ω t e)) =
          ({e : EpSpace | HasAnyExplore (param_alg t ω) e}).indicator 1 := by
        funext e
        have hp := dependsOnPrefix_update_self (dependsOnPrefix_param_alg t) ω e
        have hc' : IsCrash t (Function.update ω t e) := by unfold IsCrash; rw [hp]; exact hc
        have hno_opt : ¬ IsOpt t (Function.update ω t e) := fun ho =>
          (regimes_disjoint t (Function.update ω t e)).2.1 ho |>.1 hc'
        by_cases hb : HasAnyExplore (param_alg t ω) e
        · have hB1 : Function.update ω t e ∈ {ω' | B_bad t ω' = 1} := by
            show B_bad t (Function.update ω t e) = 1
            unfold B_bad; rw [if_pos (Or.inr ⟨Or.inl hc', by rw [hp, Function.update_self]; exact hb⟩)]
          rw [Set.indicator_of_mem hB1, Set.indicator_of_mem (show e ∈ {e | HasAnyExplore (param_alg t ω) e} from hb)]
          rfl
        · have hB0 : Function.update ω t e ∉ {ω' | B_bad t ω' = 1} := by
            show B_bad t (Function.update ω t e) ≠ 1
            unfold B_bad
            rw [if_neg (by
              rintro (⟨h, _⟩ | ⟨_, h⟩)
              · exact hno_opt h
              · rw [hp, Function.update_self] at h; exact hb h)]
            decide
          rw [Set.indicator_of_notMem hB0, Set.indicator_of_notMem (show e ∉ {e | HasAnyExplore (param_alg t ω) e} from hb)]
      unfold stepLInt
      rw [hupd, lintegral_indicator_one (measurableSet_HasAnyExplore _)]
      obtain ⟨⟨j₀, hj₀, hMs⟩, hMg⟩ := hc
      refine le_trans (μEp_HasAnyExplore_crash hj₀ hMs hMg) (ENNReal.ofReal_le_ofReal ?_)
      have h2q : 2 / (1 - qProb) = 2000 := by norm_num [qProb]
      rw [h2q]; unfold C_B
      have := mul_le_mul_of_nonneg_left hemax_le (by norm_num : (0 : ℝ) ≤ 2000)
      linarith
    · have hnw : ¬ IsWait t ω := fun hw => (regimes_disjoint t ω).1 hw |>.2.2 h4
      rw [if_pos ⟨hmem.2, hnw⟩]
      have hupd : (fun e : EpSpace => ({ω' | B_bad t ω' = 1}).indicator (1 : Ω → ℝ≥0∞)
          (Function.update ω t e)) =
          ({e : EpSpace | HasAnyExplore (param_alg t ω) e}).indicator 1 := by
        funext e
        have hp := dependsOnPrefix_update_self (dependsOnPrefix_param_alg t) ω e
        have h4' : IsCase4 t (Function.update ω t e) := by unfold IsCase4; rw [hp]; exact h4
        have hno_opt : ¬ IsOpt t (Function.update ω t e) := fun ho =>
          (regimes_disjoint t (Function.update ω t e)).2.1 ho |>.2 h4'
        by_cases hb : HasAnyExplore (param_alg t ω) e
        · have hB1 : Function.update ω t e ∈ {ω' | B_bad t ω' = 1} := by
            show B_bad t (Function.update ω t e) = 1
            unfold B_bad; rw [if_pos (Or.inr ⟨Or.inr h4', by rw [hp, Function.update_self]; exact hb⟩)]
          rw [Set.indicator_of_mem hB1, Set.indicator_of_mem (show e ∈ {e | HasAnyExplore (param_alg t ω) e} from hb)]
          rfl
        · have hB0 : Function.update ω t e ∉ {ω' | B_bad t ω' = 1} := by
            show B_bad t (Function.update ω t e) ≠ 1
            unfold B_bad
            rw [if_neg (by
              rintro (⟨h, _⟩ | ⟨_, h⟩)
              · exact hno_opt h
              · rw [hp, Function.update_self] at h; exact hb h)]
            decide
          rw [Set.indicator_of_notMem hB0, Set.indicator_of_notMem (show e ∉ {e | HasAnyExplore (param_alg t ω) e} from hb)]
      unfold stepLInt
      rw [hupd, lintegral_indicator_one (measurableSet_HasAnyExplore _)]
      obtain ⟨⟨j₀, _, hMs⟩, hMg⟩ := h4
      refine le_trans (μEp_HasAnyExplore_case4 hMs hMg) (ENNReal.ofReal_le_ofReal ?_)
      unfold C_B
      have h1 : 2 * eMax (param_alg t ω) ≤ 2000 * (c_eps * (t : ℝ) ^ (-theta)) :=
        mul_le_mul (by norm_num) hemax_le (le_of_lt (eMax_pos _)) (by norm_num)
      linarith
  · rw [Set.indicator_of_notMem hmem, zero_mul]; exact zero_le _

private lemma lemma8_two_le_k0 : 2 ≤ k0 := by
  have h2 : (2 : ℝ) ≤ (k0 : ℝ) := by
    rw [k0_cast_pow]
    exact le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))
  exact_mod_cast h2

private lemma lemma8_k0m1_bound :
    ((k0 - 1 : ℕ) : ℝ) ^ (1 - 2 * theta) ≤ (101 / 100 : ℝ) / (10 : ℝ) ^ 11 := by
  have hk0pos : (0 : ℝ) < (k0 : ℝ) := Nat.cast_pos.mpr k0_pos
  have hk2 : 2 ≤ k0 := lemma8_two_le_k0
  have hk0m1_pos : (0 : ℝ) < ((k0 - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h101 : (100 / 101 : ℝ) * (k0 : ℝ) ≤ ((k0 - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub k0_pos, Nat.cast_one]
    have h1000 : (1000 : ℝ) ≤ (k0 : ℝ) := by
      rw [k0_cast_pow]
      calc (1000 : ℝ) = (10 : ℝ) ^ 3 := by norm_num
        _ ≤ (10 : ℝ) ^ 55 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith
  have hexp : 1 - 2 * theta = -((1 : ℝ) / 5) := by norm_num [theta]
  rw [hexp, Real.rpow_neg (le_of_lt hk0m1_pos)]
  have hpow_ge : ((100 / 101 : ℝ) * (k0 : ℝ)) ^ ((1 : ℝ) / 5) ≤ ((k0 - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 5) :=
    Real.rpow_le_rpow (by positivity) h101 (by norm_num)
  have h100_101 : (100 / 101 : ℝ) ≤ (100 / 101 : ℝ) ^ ((1 : ℝ) / 5) := by
    have h1 : (100 / 101 : ℝ) ^ (1 : ℝ) ≤ (100 / 101 : ℝ) ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    simpa using h1
  have hlb : (100 / 101 : ℝ) * (10 : ℝ) ^ 11 ≤ ((k0 - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 5) := by
    calc (100 / 101 : ℝ) * (10 : ℝ) ^ 11
        ≤ (100 / 101 : ℝ) ^ ((1 : ℝ) / 5) * (k0 : ℝ) ^ ((1 : ℝ) / 5) := by
          rw [k0_rpow_one_fifth]; exact mul_le_mul_of_nonneg_right h100_101 (by positivity)
      _ = ((100 / 101 : ℝ) * (k0 : ℝ)) ^ ((1 : ℝ) / 5) := (Real.mul_rpow (by norm_num) (le_of_lt hk0pos)).symm
      _ ≤ ((k0 - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 5) := hpow_ge
  have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (100 / 101 : ℝ) * (10 : ℝ) ^ 11) hlb
  have heq_inv : ((100 / 101 : ℝ) * (10 : ℝ) ^ 11)⁻¹ = (101 / 100 : ℝ) / (10 : ℝ) ^ 11 := by ring
  linarith

private lemma lemma8_tail_small (p_const : ℝ) (hlt_third : p_const < 1 / 3) :
    ∃ N₀ : ℕ, k0 < N₀ ∧ ∀ N ≥ N₀,
      C_B * (C_T + 1) * ((N : ℝ) ^ (1 - theta) * ((N - 1 : ℕ) : ℝ) ^ (-theta)) ≤ 1 / 3 - p_const := by
  have hmargin : 0 < 1 / 3 - p_const := sub_pos.mpr hlt_third
  let K_big : ℝ := 2 * C_B * (C_T + 1) / (1 / 3 - p_const)
  obtain ⟨M, hM⟩ := exists_nat_gt (max K_big 1)
  let N₀ := max (k0 + 2) (M ^ 5 + 1)
  refine ⟨N₀, by omega, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := by
    have : 1 ≤ k0 := k0_pos; omega
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_le : (N : ℝ) ≤ 2 * ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN2
    linarith
  have hpow_le : (N : ℝ) ^ (1 - theta) * ((N - 1 : ℕ) : ℝ) ^ (-theta) ≤
      2 * ((N - 1 : ℕ) : ℝ) ^ (-((1 : ℝ) / 5)) := by
    have h1 : (N : ℝ) ^ (1 - theta) ≤ 2 * ((N - 1 : ℕ) : ℝ) ^ (1 - theta) := by
      calc (N : ℝ) ^ (1 - theta)
          ≤ (2 * ((N - 1 : ℕ) : ℝ)) ^ (1 - theta) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by norm_num [theta])
        _ = (2 : ℝ) ^ (1 - theta) * ((N - 1 : ℕ) : ℝ) ^ (1 - theta) :=
            Real.mul_rpow (by norm_num) (le_of_lt hNm1_pos)
        _ ≤ 2 * ((N - 1 : ℕ) : ℝ) ^ (1 - theta) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hNm1_pos) _)
            calc (2 : ℝ) ^ (1 - theta) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [theta])
              _ = 2 := Real.rpow_one 2
    have h2 : ((N - 1 : ℕ) : ℝ) ^ (1 - theta) * ((N - 1 : ℕ) : ℝ) ^ (-theta) =
        ((N - 1 : ℕ) : ℝ) ^ (-((1 : ℝ) / 5)) := by
      rw [← Real.rpow_add hNm1_pos]; congr 1; norm_num [theta]
    calc (N : ℝ) ^ (1 - theta) * ((N - 1 : ℕ) : ℝ) ^ (-theta)
        ≤ (2 * ((N - 1 : ℕ) : ℝ) ^ (1 - theta)) * ((N - 1 : ℕ) : ℝ) ^ (-theta) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt hNm1_pos) _)
      _ = 2 * (((N - 1 : ℕ) : ℝ) ^ (1 - theta) * ((N - 1 : ℕ) : ℝ) ^ (-theta)) := by ring
      _ = 2 * ((N - 1 : ℕ) : ℝ) ^ (-((1 : ℝ) / 5)) := by rw [h2]
  have hM_le_Nm1 : (M : ℝ) ≤ ((N - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 5) := by
    have hM5 : (M : ℝ) ^ (5 : ℕ) ≤ ((N - 1 : ℕ) : ℝ) := by
      have : M ^ 5 ≤ N - 1 := by omega
      exact_mod_cast this
    have hpow5 := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg M) 5) hM5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast (M : ℝ) 5, ← Real.rpow_mul (Nat.cast_nonneg M)] at hpow5
    simpa using hpow5
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) (le_trans (le_max_right K_big 1) (le_of_lt hM))
  have hinv_le : ((N - 1 : ℕ) : ℝ) ^ (-((1 : ℝ) / 5)) ≤ (M : ℝ)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hNm1_pos)]
    exact inv_anti₀ hM_pos hM_le_Nm1
  have hK_le : K_big ≤ (M : ℝ) := le_trans (le_max_left K_big 1) (le_of_lt hM)
  have hcoef_nn : 0 ≤ C_B * (C_T + 1) := by have := C_T_bounds; rw [C_B_val]; linarith
  calc C_B * (C_T + 1) * ((N : ℝ) ^ (1 - theta) * ((N - 1 : ℕ) : ℝ) ^ (-theta))
      ≤ C_B * (C_T + 1) * (2 * ((N - 1 : ℕ) : ℝ) ^ (-((1 : ℝ) / 5))) :=
        mul_le_mul_of_nonneg_left hpow_le hcoef_nn
    _ ≤ C_B * (C_T + 1) * (2 * (M : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le (by norm_num)) hcoef_nn
    _ = (2 * C_B * (C_T + 1)) / (M : ℝ) := by ring
    _ ≤ 1 / 3 - p_const := by
        rw [div_le_iff₀ hM_pos]
        have := (div_le_iff₀ hmargin).mp hK_le
        linarith

private def lemma8_F (N : ℕ) : Set Ω :=
  E_init ∩ ⋃ t ∈ Finset.Ico k0 N,
    {ω | (t : ℕ∞) < tau ω ∧ (B_bad t ω = 1 ∨ D_dbl t ω = 1)}

private def lemma8_p_const : ℝ :=
  (4 * c_eps ^ 2 + 2 * theta * C_B * (C_T + 1)) / (2 * theta - 1) *
    ((101 / 100 : ℝ) / (10 : ℝ) ^ 11)

private lemma lemma8_F_union : E_init ∩ G_cleanᶜ = ⋃ N : ℕ, lemma8_F N := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, G_clean, Set.mem_setOf_eq, not_forall,
    Set.mem_iUnion, lemma8_F, Finset.mem_Ico]
  constructor
  · rintro ⟨hE, t, ht0, hlt, hnot⟩
    refine ⟨t + 1, hE, t, ⟨ht0, Nat.lt_succ_self t⟩, hlt, ?_⟩
    by_cases hB : B_bad t ω = 0
    · right
      have hDne : D_dbl t ω ≠ 0 := fun hD => hnot ⟨hB, hD⟩
      unfold D_dbl at hDne ⊢; split_ifs at hDne ⊢ <;> simp_all
    · left
      unfold B_bad at hB ⊢; split_ifs at hB ⊢ <;> simp_all
  · rintro ⟨N, hE, t, ⟨ht0, _⟩, hlt, hBD⟩
    refine ⟨hE, t, ht0, hlt, ?_⟩
    rintro ⟨hB0, hD0⟩
    rcases hBD with hB1 | hD1 <;> omega

private lemma lemma8_hsumD_real (N : ℕ) :
    ∑ t ∈ Finset.Ico k0 N, 4 * c_eps ^ 2 * (t : ℝ) ^ (-(2 * theta)) ≤
      4 * c_eps ^ 2 / (2 * theta - 1) * ((101 / 100 : ℝ) / (10 : ℝ) ^ 11) := by
  have h4c : (0 : ℝ) ≤ 4 * c_eps ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  rw [← Finset.mul_sum]
  have h1 := sum_rpow_neg_two_theta_le (N := N) lemma8_two_le_k0
  have hdiv : ((k0 - 1 : ℕ) : ℝ) ^ (1 - 2 * theta) / (2 * theta - 1) ≤
      ((101 / 100 : ℝ) / (10 : ℝ) ^ 11) / (2 * theta - 1) :=
    div_le_div_of_nonneg_right lemma8_k0m1_bound (by norm_num [theta])
  calc
    4 * c_eps ^ 2 * ∑ t ∈ Finset.Ico k0 N, (t : ℝ) ^ (-(2 * theta))
        ≤ 4 * c_eps ^ 2 * (((k0 - 1 : ℕ) : ℝ) ^ (1 - 2 * theta) / (2 * theta - 1)) :=
          mul_le_mul_of_nonneg_left h1 h4c
    _ ≤ 4 * c_eps ^ 2 * (((101 / 100 : ℝ) / (10 : ℝ) ^ 11) / (2 * theta - 1)) :=
          mul_le_mul_of_nonneg_left hdiv h4c
    _ = 4 * c_eps ^ 2 / (2 * theta - 1) * ((101 / 100 : ℝ) / (10 : ℝ) ^ 11) := by
          rw [← mul_div_assoc, mul_div_right_comm]

private lemma ofReal_sum_eq_sum_ofReal (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ t ∈ s, 0 ≤ f t) :
    (∑ t ∈ s, ENNReal.ofReal (f t)) = ENNReal.ofReal (∑ t ∈ s, f t) :=
  (ENNReal.ofReal_sum_of_nonneg hf).symm

private lemma ennreal_sum_mul (s : Finset ℕ) (f : ℕ → ℝ≥0∞) (c : ℝ≥0∞) :
    (∑ t ∈ s, f t * c) = (∑ t ∈ s, f t) * c :=
  (Finset.sum_mul s f c).symm

private lemma ennreal_mul_sum (s : Finset ℕ) (c : ℝ≥0∞) (f : ℕ → ℝ≥0∞) :
    (∑ t ∈ s, c * f t) = c * (∑ t ∈ s, f t) :=
  (Finset.mul_sum s f c).symm

private lemma lemma8_hsumD_gen (s : Finset ℕ) (B : ℝ)
    (hstep : ∀ t ∈ s,
      ∫⁻ ω, E_init.indicator 1 ω * ({ω' | (t : ℕ∞) < tau ω' ∧ D_dbl t ω' = 1}).indicator 1 ω ∂μ ≤
      ENNReal.ofReal (4 * c_eps ^ 2 * (t : ℝ) ^ (-(2 * theta))) * μ E_init)
    (hreal : ∑ t ∈ s, 4 * c_eps ^ 2 * (t : ℝ) ^ (-(2 * theta)) ≤ B) :
    ∑ t ∈ s,
      ∫⁻ ω, E_init.indicator 1 ω * ({ω' | (t : ℕ∞) < tau ω' ∧ D_dbl t ω' = 1}).indicator 1 ω ∂μ ≤
    ENNReal.ofReal B * μ E_init := by
  have h4c : (0 : ℝ) ≤ 4 * c_eps ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hsum_eq := ofReal_sum_eq_sum_ofReal s (fun t => 4 * c_eps ^ 2 * (t : ℝ) ^ (-(2 * theta)))
    (fun t _ => mul_nonneg h4c (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  calc
    _ ≤ ∑ t ∈ s, ENNReal.ofReal (4 * c_eps ^ 2 * (t : ℝ) ^ (-(2 * theta))) * μ E_init :=
          Finset.sum_le_sum hstep
    _ = (∑ t ∈ s, ENNReal.ofReal (4 * c_eps ^ 2 * (t : ℝ) ^ (-(2 * theta)))) * μ E_init :=
          ennreal_sum_mul s _ _
    _ = ENNReal.ofReal (∑ t ∈ s, 4 * c_eps ^ 2 * (t : ℝ) ^ (-(2 * theta))) * μ E_init :=
          congrArg (· * μ E_init) hsum_eq
    _ ≤ ENNReal.ofReal B * μ E_init :=
          mul_le_mul_right' (ENNReal.ofReal_le_ofReal hreal) _

private lemma lemma8_hsumD (N : ℕ) :
    ∑ t ∈ Finset.Ico k0 N,
      ∫⁻ ω, E_init.indicator 1 ω * ({ω' | (t : ℕ∞) < tau ω' ∧ D_dbl t ω' = 1}).indicator 1 ω ∂μ ≤
    ENNReal.ofReal (4 * c_eps ^ 2 / (2 * theta - 1) * ((101 / 100 : ℝ) / (10 : ℝ) ^ 11)) * μ E_init :=
  lemma8_hsumD_gen (Finset.Ico k0 N) _
    (fun _ ht => lemma8_stepD (Finset.mem_Ico.mp ht).1)
    (lemma8_hsumD_real N)

private lemma lemma8_hsumB_real {N : ℕ} (hN : k0 < N) (ω : Ω) :
    ∑ t ∈ Finset.Ico k0 N, (C_B * if (t : ℕ∞) < tau ω ∧ ¬ IsWait t ω then (t : ℝ) ^ (-theta) else 0) ≤
      2 * theta * C_B * (C_T + 1) / (2 * theta - 1) * ((101 / 100 : ℝ) / (10 : ℝ) ^ 11) +
      C_B * (C_T + 1) * ((N : ℝ) ^ (1 - theta) * ((N - 1 : ℕ) : ℝ) ^ (-theta)) := by
  rw [← Finset.mul_sum]
  have hab := abel_nonwait_sum_le hN ω
  have hCB_nn : 0 ≤ C_B := by rw [C_B_val]; norm_num
  have hdiv : ((k0 - 1 : ℕ) : ℝ) ^ (1 - 2 * theta) / (2 * theta - 1) ≤
      ((101 / 100 : ℝ) / (10 : ℝ) ^ 11) / (2 * theta - 1) :=
    div_le_div_of_nonneg_right lemma8_k0m1_bound (by norm_num [theta])
  have hcoef : 0 ≤ 2 * theta * C_B * (C_T + 1) :=
    mul_nonneg (mul_nonneg (by norm_num [theta]) hCB_nn) (by linarith [C_T_bounds])
  have h3 : 2 * theta * C_B * (C_T + 1) * (((k0 - 1 : ℕ) : ℝ) ^ (1 - 2 * theta) / (2 * theta - 1)) ≤
      2 * theta * C_B * (C_T + 1) / (2 * theta - 1) * ((101 / 100 : ℝ) / (10 : ℝ) ^ 11) := by
    calc
      2 * theta * C_B * (C_T + 1) * (((k0 - 1 : ℕ) : ℝ) ^ (1 - 2 * theta) / (2 * theta - 1))
          ≤ 2 * theta * C_B * (C_T + 1) * (((101 / 100 : ℝ) / (10 : ℝ) ^ 11) / (2 * theta - 1)) :=
            mul_le_mul_of_nonneg_left hdiv hcoef
      _ = 2 * theta * C_B * (C_T + 1) / (2 * theta - 1) * ((101 / 100 : ℝ) / (10 : ℝ) ^ 11) := by
            rw [← mul_div_assoc, mul_div_right_comm]
  have hmul := mul_le_mul_of_nonneg_left hab hCB_nn
  have heq_l : C_B * (2 * theta * (C_T + 1)) = 2 * theta * C_B * (C_T + 1) := by ring
  rw [mul_add, ← mul_assoc C_B (C_T + 1), ← mul_assoc C_B (2 * theta * (C_T + 1)), heq_l] at hmul
  linarith

private lemma lemma8_hsumB_gen (s : Finset ℕ) (B : ℝ)
    (hstep : ∀ t ∈ s,
      ∫⁻ ω, E_init.indicator 1 ω * ({ω' | (t : ℕ∞) < tau ω' ∧ B_bad t ω' = 1}).indicator 1 ω ∂μ ≤
      ∫⁻ ω, E_init.indicator 1 ω *
        ENNReal.ofReal (C_B * if (t : ℕ∞) < tau ω ∧ ¬ IsWait t ω then (t : ℝ) ^ (-theta) else 0) ∂μ)
    (hreal : ∀ ω : Ω,
      ∑ t ∈ s, (C_B * if (t : ℕ∞) < tau ω ∧ ¬ IsWait t ω then (t : ℝ) ^ (-theta) else 0) ≤ B) :
    ∑ t ∈ s,
      ∫⁻ ω, E_init.indicator 1 ω * ({ω' | (t : ℕ∞) < tau ω' ∧ B_bad t ω' = 1}).indicator 1 ω ∂μ ≤
    ENNReal.ofReal B * μ E_init := by
  have hm_term : ∀ t : ℕ, Measurable (fun ω : Ω =>
      E_init.indicator (1 : Ω → ℝ≥0∞) ω *
        ENNReal.ofReal (C_B * if (t : ℕ∞) < tau ω ∧ ¬ IsWait t ω then (t : ℝ) ^ (-theta) else 0)) := fun t =>
    (measurable_const.indicator measurableSet_E_init).mul
      (ENNReal.measurable_ofReal.comp (measurable_const.mul
        (measurable_ite_prop ((measurableSet_lt_tau t).inter (measurableSet_IsWait t).compl)
          measurable_const measurable_const)))
  calc
    _ ≤ ∑ t ∈ s, ∫⁻ ω, E_init.indicator 1 ω *
          ENNReal.ofReal (C_B * if (t : ℕ∞) < tau ω ∧ ¬ IsWait t ω then (t : ℝ) ^ (-theta) else 0) ∂μ :=
          Finset.sum_le_sum hstep
    _ = ∫⁻ ω, ∑ t ∈ s, E_init.indicator 1 ω *
          ENNReal.ofReal (C_B * if (t : ℕ∞) < tau ω ∧ ¬ IsWait t ω then (t : ℝ) ^ (-theta) else 0) ∂μ :=
          (lintegral_finset_sum _ fun t _ => hm_term t).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal B * E_init.indicator 1 ω ∂μ := by
          refine lintegral_mono fun ω => ?_
          rw [ennreal_mul_sum s, mul_comm (E_init.indicator 1 ω)]
          refine mul_le_mul_right' ?_ _
          have hsum_eq := ofReal_sum_eq_sum_ofReal s
            (fun t => C_B * if (t : ℕ∞) < tau ω ∧ ¬ IsWait t ω then (t : ℝ) ^ (-theta) else 0)
            (fun t _ => by
              dsimp only; rw [C_B_val]; split_ifs
              · exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              · simp)
          exact le_trans (le_of_eq hsum_eq) (ENNReal.ofReal_le_ofReal (hreal ω))
    _ = ENNReal.ofReal B * μ E_init := by
          have hm_one : Measurable (1 : Ω → ℝ≥0∞) := measurable_const
          rw [lintegral_const_mul _ (hm_one.indicator measurableSet_E_init),
            lintegral_indicator_one measurableSet_E_init]

private lemma lemma8_hsumB {N : ℕ} (hN : k0 < N) :
    ∑ t ∈ Finset.Ico k0 N,
      ∫⁻ ω, E_init.indicator 1 ω * ({ω' | (t : ℕ∞) < tau ω' ∧ B_bad t ω' = 1}).indicator 1 ω ∂μ ≤
    ENNReal.ofReal (2 * theta * C_B * (C_T + 1) / (2 * theta - 1) * ((101 / 100 : ℝ) / (10 : ℝ) ^ 11) +
      C_B * (C_T + 1) * ((N : ℝ) ^ (1 - theta) * ((N - 1 : ℕ) : ℝ) ^ (-theta))) * μ E_init :=
  lemma8_hsumB_gen (Finset.Ico k0 N) _
    (fun _ ht => lemma8_stepB (Finset.mem_Ico.mp ht).1)
    (fun ω => lemma8_hsumB_real hN ω)

private lemma lemma8_FN_bound {N : ℕ} (hN : k0 < N) :
    μ (lemma8_F N) ≤ ENNReal.ofReal (lemma8_p_const +
      C_B * (C_T + 1) * ((N : ℝ) ^ (1 - theta) * ((N - 1 : ℕ) : ℝ) ^ (-theta))) * μ E_init := by
  have hFN_le : μ (lemma8_F N) ≤
      (∑ t ∈ Finset.Ico k0 N,
        ∫⁻ ω, E_init.indicator 1 ω * ({ω' | (t : ℕ∞) < tau ω' ∧ D_dbl t ω' = 1}).indicator 1 ω ∂μ) +
      (∑ t ∈ Finset.Ico k0 N,
        ∫⁻ ω, E_init.indicator 1 ω * ({ω' | (t : ℕ∞) < tau ω' ∧ B_bad t ω' = 1}).indicator 1 ω ∂μ) := by
    have hsub : lemma8_F N ⊆ (⋃ t ∈ Finset.Ico k0 N, E_init ∩ {ω | (t : ℕ∞) < tau ω ∧ D_dbl t ω = 1}) ∪
        (⋃ t ∈ Finset.Ico k0 N, E_init ∩ {ω | (t : ℕ∞) < tau ω ∧ B_bad t ω = 1}) := by
      rintro ω ⟨hE, hU⟩
      rcases Set.mem_iUnion₂.mp hU with ⟨t, ht, hlt, hB | hD⟩
      · exact Or.inr (Set.mem_biUnion ht ⟨hE, hlt, hB⟩)
      · exact Or.inl (Set.mem_biUnion ht ⟨hE, hlt, hD⟩)
    calc
      μ (lemma8_F N) ≤ μ (⋃ t ∈ Finset.Ico k0 N, E_init ∩ {ω | (t : ℕ∞) < tau ω ∧ D_dbl t ω = 1}) +
          μ (⋃ t ∈ Finset.Ico k0 N, E_init ∩ {ω | (t : ℕ∞) < tau ω ∧ B_bad t ω = 1}) :=
        le_trans (measure_mono hsub) (measure_union_le _ _)
      _ ≤ (∑ t ∈ Finset.Ico k0 N, μ (E_init ∩ {ω | (t : ℕ∞) < tau ω ∧ D_dbl t ω = 1})) +
          (∑ t ∈ Finset.Ico k0 N, μ (E_init ∩ {ω | (t : ℕ∞) < tau ω ∧ B_bad t ω = 1})) :=
        add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)
      _ = _ := by
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun t _ => ?_
          have hm1 : MeasurableSet (E_init ∩ {ω | (t : ℕ∞) < tau ω ∧ D_dbl t ω = 1}) :=
            measurableSet_E_init.inter ((measurableSet_lt_tau t).inter (measurable_D_dbl t (MeasurableSet.singleton 1)))
          rw [← lintegral_indicator_one hm1]
          refine lintegral_congr fun ω => ?_
          by_cases hE : ω ∈ E_init <;> by_cases h2 : (t : ℕ∞) < tau ω ∧ D_dbl t ω = 1 <;> simp [hE, h2]
        · refine Finset.sum_congr rfl fun t _ => ?_
          have hm1 : MeasurableSet (E_init ∩ {ω | (t : ℕ∞) < tau ω ∧ B_bad t ω = 1}) :=
            measurableSet_E_init.inter ((measurableSet_lt_tau t).inter (measurable_B_bad t (MeasurableSet.singleton 1)))
          rw [← lintegral_indicator_one hm1]
          refine lintegral_congr fun ω => ?_
          by_cases hE : ω ∈ E_init <;> by_cases h2 : (t : ℕ∞) < tau ω ∧ B_bad t ω = 1 <;> simp [hE, h2]
  calc
    μ (lemma8_F N) ≤ _ := le_trans hFN_le (add_le_add (lemma8_hsumD N) (lemma8_hsumB hN))
    _ = ENNReal.ofReal (lemma8_p_const +
          C_B * (C_T + 1) * ((N : ℝ) ^ (1 - theta) * ((N - 1 : ℕ) : ℝ) ^ (-theta))) * μ E_init := by
        rw [← add_mul, ← ENNReal.ofReal_add]
        · congr 2; unfold lemma8_p_const; ring
        · exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num [theta])) (by norm_num)
        · have hCT : 0 ≤ C_T + 1 := by linarith [C_T_bounds]
          have hCB : 0 ≤ C_B := by rw [C_B_val]; norm_num
          have hth0 : (0 : ℝ) ≤ theta := by norm_num [theta]
          have hth1 : (0 : ℝ) < 2 * theta - 1 := by norm_num [theta]
          have h1 : 0 ≤ (N : ℝ) ^ (1 - theta) * ((N - 1 : ℕ) : ℝ) ^ (-theta) :=
            mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          exact add_nonneg
            (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hth0) hCB) hCT) (le_of_lt hth1)) (by norm_num))
            (mul_nonneg (mul_nonneg hCB hCT) h1)

-- Lemma 8: Global bad-exploration probability bound
lemma lemma8_bad_explore :
    μ (E_init ∩ G_cleanᶜ) ≤ ENNReal.ofReal (1 / 3) * μ E_init := by
  have hF_mono : Monotone lemma8_F := by
    intro N₁ N₂ hle ω ⟨hE, hU⟩
    refine ⟨hE, ?_⟩
    rcases Set.mem_iUnion₂.mp hU with ⟨t, ht, hcond⟩
    exact Set.mem_iUnion₂.mpr ⟨t, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ht).1, lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hle⟩, hcond⟩
  rw [lemma8_F_union]
  obtain ⟨N₀, hN₀_gt, hN₀⟩ := lemma8_tail_small lemma8_p_const p_bad_ub_lt_third
  have hlim : Filter.Tendsto (fun N => μ (lemma8_F N)) Filter.atTop (nhds (μ (⋃ N, lemma8_F N))) :=
    tendsto_measure_iUnion_atTop hF_mono
  refine le_of_tendsto hlim ?_
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun N hN => ?_⟩
  refine le_trans (lemma8_FN_bound (lt_of_lt_of_le hN₀_gt hN)) ?_
  refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _
  linarith [hN₀ N hN]

end DriftsAndBadExp

end Stage_S07_DriftsAndBadExp

-- ============================================================================
-- Stage S08_MartingalesAndReach
-- ============================================================================
section Stage_S08_MartingalesAndReach
open MeasureTheory Function
open scoped ENNReal

section MartingalesAndReach
open Classical

-- Section 8.1: Dyadic scale, generic Freedman dyadic tail, and variance helpers

def kn (n : ℕ) : ℕ := 2 ^ n * k0

lemma kn_ge_k0 (n : ℕ) : k0 ≤ kn n := by
  unfold kn
  exact Nat.le_mul_of_pos_left k0 (pow_pos (by decide : 0 < 2) n)

lemma kn_pos (n : ℕ) : 0 < kn n :=
  lt_of_lt_of_le k0_pos (kn_ge_k0 n)

lemma kn_le_two_kn (n : ℕ) : k0 ≤ 2 * kn n :=
  le_trans (kn_ge_k0 n) (Nat.le_mul_of_pos_left (kn n) (by decide : 0 < 2))

lemma two_kn_rpow_le (n : ℕ) :
    ((2 * kn n : ℕ) : ℝ) ^ (1 - theta) ≤ (4 / 3 : ℝ) * ((kn n : ℝ) ^ (1 - theta)) := by
  have h1 : 1 - theta = (2 : ℝ) / 5 := by norm_num [theta]
  rw [h1, Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right rpow_two_two_fifths_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma stepExp_update_self (t : ℕ) (f : Ω → ℝ) (ω : Ω) (e : EpSpace) :
    stepExp t f (Function.update ω t e) = stepExp t f ω := by
  unfold stepExp
  congr 1; funext e'
  rw [Function.update_idem]

lemma stepExp_sub_self_eq_zero (t : ℕ) {f : Ω → ℝ} {C : ℝ}
    (hfm : Measurable f) (hfb : ∀ ω, |f ω| ≤ C) (ω : Ω) :
    stepExp t (fun ω' => f ω' - stepExp t f ω') ω = 0 := by
  have hupd : (fun e : EpSpace => f (Function.update ω t e) - stepExp t f (Function.update ω t e)) =
      fun e => f (Function.update ω t e) - stepExp t f ω := by
    funext e; rw [stepExp_update_self]
  have hf_int : Integrable (fun e : EpSpace => f (Function.update ω t e)) μEp :=
    integrable_of_bounded_measurable (hfm.comp (measurable_update_ep t ω)) (fun e => hfb _)
  change (∫ e : EpSpace, (f (Function.update ω t e) - stepExp t f (Function.update ω t e)) ∂μEp) = 0
  rw [hupd, integral_sub hf_int (integrable_const _)]
  simp only [integral_const, smul_eq_mul, measureReal_univ_eq_one, one_mul, stepExp, sub_self]

lemma stepExp_sub_self_sq_le (t : ℕ) {f : Ω → ℝ} {C : ℝ}
    (hfm : Measurable f) (hfb : ∀ ω, |f ω| ≤ C) (ω : Ω) :
    stepExp t (fun ω' => (f ω' - stepExp t f ω') ^ 2) ω ≤
      stepExp t (fun ω' => (f ω') ^ 2) ω := by
  let m := stepExp t f ω
  have hupd : (fun e : EpSpace => (f (Function.update ω t e) - stepExp t f (Function.update ω t e)) ^ 2) =
      fun e => ((f (Function.update ω t e)) ^ 2 + (-2 * m) * f (Function.update ω t e)) + m ^ 2 := by
    funext e; rw [stepExp_update_self]; dsimp only [m]; ring
  have hf_int : Integrable (fun e : EpSpace => f (Function.update ω t e)) μEp :=
    integrable_of_bounded_measurable (hfm.comp (measurable_update_ep t ω)) (fun e => hfb _)
  have hfsq_int : Integrable (fun e : EpSpace => (f (Function.update ω t e)) ^ 2) μEp :=
    integrable_of_bounded_measurable ((hfm.pow_const 2).comp (measurable_update_ep t ω))
      (fun e => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfb _) 2)
  have hcm_int : Integrable (fun e : EpSpace => (-2 * m) * f (Function.update ω t e)) μEp :=
    hf_int.const_mul (-2 * m)
  have hsum_int : Integrable (fun e : EpSpace => (f (Function.update ω t e)) ^ 2 + (-2 * m) * f (Function.update ω t e)) μEp :=
    hfsq_int.add hcm_int
  change (∫ e : EpSpace, (f (Function.update ω t e) - stepExp t f (Function.update ω t e)) ^ 2 ∂μEp) ≤
    ∫ e : EpSpace, (f (Function.update ω t e)) ^ 2 ∂μEp
  rw [hupd, integral_add hsum_int (integrable_const (m ^ 2)),
    integral_add hfsq_int hcm_int, integral_const_mul,
    integral_const, smul_eq_mul, measureReal_univ_eq_one, one_mul]
  change (∫ e, (f (Function.update ω t e)) ^ 2 ∂μEp) + (-2 * m) * m + m ^ 2 ≤
    ∫ e, (f (Function.update ω t e)) ^ 2 ∂μEp
  nlinarith [sq_nonneg m]

lemma stepExp_gated_eq {t : ℕ} {P : Ω → Prop} [DecidablePred P] {g : Ω → ℝ}
    (hP_dep : ∀ ω₁ ω₂ : Ω, (∀ s < t, ω₁ s = ω₂ s) → (P ω₁ ↔ P ω₂)) (ω : Ω) :
    stepExp t (fun ω' => if P ω' then g ω' else 0) ω =
      if P ω then stepExp t g ω else 0 := by
  by_cases hP : P ω
  · rw [if_pos hP]
    unfold stepExp; congr 1; funext e; dsimp only
    have hP' : P (Function.update ω t e) :=
      (hP_dep _ _ fun s hs => Function.update_of_ne (ne_of_lt hs) e ω).mpr hP
    rw [if_pos hP']
  · rw [if_neg hP]
    have hz : (fun e : EpSpace => if P (Function.update ω t e) then g (Function.update ω t e) else (0 : ℝ)) =
        fun _ => 0 := by
      funext e
      have hP' : ¬ P (Function.update ω t e) := fun h =>
        hP ((hP_dep _ _ fun s hs => Function.update_of_ne (ne_of_lt hs) e ω).mp h)
      rw [if_neg hP']
    change (∫ e : EpSpace, (if P (Function.update ω t e) then g (Function.update ω t e) else (0 : ℝ)) ∂μEp) = 0
    rw [hz, integral_zero]

lemma dyadic_martingale_tail
    {D : ℕ → Ω → ℝ} {R p u_c v_c : ℝ}
    (hR : 0 < R) (hp : (2 : ℝ) / 5 ≤ p) (hu_c : 0 < u_c) (hv_c : 0 < v_c)
    (hDm : ∀ t, Measurable (D t))
    (hD_dep : ∀ t, DependsOnPrefix (t + 1) (D t))
    (hDb : ∀ t ω, |D t ω| ≤ R)
    (hD0 : ∀ t ω, stepExp t (D t) ω = 0)
    (hV : ∀ n ω, ∑ t ∈ Finset.Ico k0 (2 * kn n), stepExp t (fun ω' => (D t ω') ^ 2) ω ≤
        v_c * ((kn n : ℝ) ^ p))
    (h1000 : 1000 ≤ (u_c ^ 2 / (2 * (v_c + R * u_c / 3))) * (k0 : ℝ) ^ p) :
    μ (E_init ∩ {ω : Ω | ∃ n : ℕ, ∃ k ∈ Finset.Icc (kn n) (2 * kn n),
        u_c * ((kn n : ℝ) ^ p) < |∑ t ∈ Finset.Ico k0 k, D t ω|}) ≤
      ENNReal.ofReal (1 / (10 : ℝ) ^ 110) * μ E_init := by
  let c : ℝ := u_c ^ 2 / (2 * (v_c + R * u_c / 3))
  have hc_pos : 0 < c := by
    dsimp only [c]
    have hden : 0 < 2 * (v_c + R * u_c / 3) := by positivity
    exact div_pos (sq_pos_of_pos hu_c) hden
  let Bn : ℕ → Set Ω := fun n =>
    E_init ∩ {ω : Ω |
      (∃ k ∈ Finset.Icc k0 (2 * kn n), u_c * ((kn n : ℝ) ^ p) ≤ |∑ t ∈ Finset.Ico k0 k, D t ω|) ∧
      (∑ t ∈ Finset.Ico k0 (2 * kn n), stepExp t (fun ω' => (D t ω') ^ 2) ω) ≤
        v_c * ((kn n : ℝ) ^ p)}
  have hsub : E_init ∩ {ω : Ω | ∃ n : ℕ, ∃ k ∈ Finset.Icc (kn n) (2 * kn n),
      u_c * ((kn n : ℝ) ^ p) < |∑ t ∈ Finset.Ico k0 k, D t ω|} ⊆ ⋃ n : ℕ, Bn n := by
    rintro ω ⟨hE, n, k, hk, hlt⟩
    refine Set.mem_iUnion.mpr ⟨n, hE, ⟨k, ?_, le_of_lt hlt⟩, hV n ω⟩
    exact Finset.mem_Icc.mpr ⟨le_trans (kn_ge_k0 n) (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩
  have hBn : ∀ n : ℕ,
      μ (Bn n) ≤ ENNReal.ofReal (2 * Real.exp (-(c * ((kn n : ℝ) ^ p)))) * μ E_init := by
    intro n
    have hKpos : 0 < ((kn n : ℝ) ^ p) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (kn_pos n)) p
    have hu : 0 < u_c * ((kn n : ℝ) ^ p) := mul_pos hu_c hKpos
    have hv : 0 < v_c * ((kn n : ℝ) ^ p) := mul_pos hv_c hKpos
    have hfr := freedman_ineq (kn_le_two_kn n) measurableSet_E_init dependsOnPrefix_E_init
      hR hDm hD_dep hDb hD0 hu hv
    have hexp_eq : (u_c * ((kn n : ℝ) ^ p)) ^ 2 /
        (2 * (v_c * ((kn n : ℝ) ^ p) + R * (u_c * ((kn n : ℝ) ^ p)) / 3)) =
        c * ((kn n : ℝ) ^ p) := by
      dsimp only [c]
      have hKne : ((kn n : ℝ) ^ p) ≠ 0 := ne_of_gt hKpos
      have hden : v_c + R * u_c / 3 ≠ 0 := ne_of_gt (by positivity)
      field_simp [hKne, hden]
    simpa [Bn, hexp_eq] using hfr
  calc
    μ (E_init ∩ _) ≤ μ (⋃ n : ℕ, Bn n) := measure_mono hsub
    _ ≤ ∑' n : ℕ, μ (Bn n) := measure_iUnion_le Bn
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (2 * Real.exp (-(c * ((kn n : ℝ) ^ p)))) * μ E_init :=
          ENNReal.tsum_le_tsum hBn
    _ = (∑' n : ℕ, ENNReal.ofReal (2 * Real.exp (-(c * ((2 ^ n * k0 : ℕ) : ℝ) ^ p)))) * μ E_init := by
          rw [ENNReal.tsum_mul_right]; rfl
    _ ≤ ENNReal.ofReal (1 / (10 : ℝ) ^ 110) * μ E_init :=
          mul_le_mul_right' (dyadic_exp_tail_le hc_pos hp k0_pos h1000) _

-- Stopped regime-count bounds on [k0, N) using Inv3 at max {t < N : t < tau}
lemma stopped_opt_cr_sum_le {N : ℕ} (hN : k0 ≤ N) (ω : Ω) :
    ∑ t ∈ Finset.Ico k0 N,
      (if (t : ℕ∞) < tau ω ∧ (IsOpt t ω ∨ IsCrash t ω) then (1 : ℝ) else 0) ≤
    (C_opt + C_cr + 1) * (N : ℝ) ^ (1 - theta) := by
  have h1_le_N : (1 : ℝ) ≤ (N : ℝ) ^ (1 - theta) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (le_trans k0_pos hN)) (by norm_num [theta])
  have hCnn : 0 ≤ C_opt + C_cr := by linarith [C_opt_bounds, C_cr_bounds]
  by_cases hex : ∃ t ∈ Finset.Ico k0 N, (t : ℕ∞) < tau ω
  · let S : Finset ℕ := (Finset.Ico k0 N).filter (fun t => (t : ℕ∞) < tau ω)
    have hSne : S.Nonempty := by
      rcases hex with ⟨t, ht, hlt⟩; exact ⟨t, Finset.mem_filter.mpr ⟨ht, hlt⟩⟩
    let m := S.max' hSne
    have hmS : m ∈ S := Finset.max'_mem S hSne
    have hm_ico : m ∈ Finset.Ico k0 N := (Finset.mem_filter.mp hmS).1
    have hm_lt : (m : ℕ∞) < tau ω := (Finset.mem_filter.mp hmS).2
    have hInv_m := allInv_of_lt_tau (Finset.mem_Ico.mp hm_ico).1 hm_lt
    have hsum_le : ∑ t ∈ Finset.Ico k0 N,
        (if (t : ℕ∞) < tau ω ∧ (IsOpt t ω ∨ IsCrash t ω) then (1 : ℝ) else 0) ≤
        (T_opt m ω : ℝ) + (T_cr m ω : ℝ) + 1 := by
      have hsplit : Finset.Ico k0 N = Finset.Ico k0 (m + 1) ∪ Finset.Ico (m + 1) N :=
        (Finset.Ico_union_Ico_eq_Ico (by have := (Finset.mem_Ico.mp hm_ico).1; omega)
          (by have := (Finset.mem_Ico.mp hm_ico).2; omega)).symm
      rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive k0 (m + 1) N)]
      have hright : ∑ t ∈ Finset.Ico (m + 1) N,
          (if (t : ℕ∞) < tau ω ∧ (IsOpt t ω ∨ IsCrash t ω) then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hnotlt : ¬ ((t : ℕ∞) < tau ω) := by
          intro hlt
          have hmemS : t ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hm_ico).1; have := (Finset.mem_Ico.mp ht).1; omega,
              (Finset.mem_Ico.mp ht).2⟩, hlt⟩
          have := Finset.le_max' S t hmemS
          have := (Finset.mem_Ico.mp ht).1; omega
        rw [if_neg (fun h => hnotlt h.1)]
      rw [hright, add_zero, Finset.sum_Ico_succ_top (Finset.mem_Ico.mp hm_ico).1]
      have hm_le1 : (if (m : ℕ∞) < tau ω ∧ (IsOpt m ω ∨ IsCrash m ω) then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      have hleft : ∑ t ∈ Finset.Ico k0 m,
          (if (t : ℕ∞) < tau ω ∧ (IsOpt t ω ∨ IsCrash t ω) then (1 : ℝ) else 0) ≤
          (T_opt m ω : ℝ) + (T_cr m ω : ℝ) := by
        unfold T_opt T_cr; push_cast; rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun t _ => ?_
        by_cases ho : IsOpt t ω <;> by_cases hc : IsCrash t ω <;> by_cases hlt : (t : ℕ∞) < tau ω <;>
          simp [ho, hc, hlt]
      linarith
    have hpow_m : (m : ℝ) ^ (1 - theta) ≤ (N : ℝ) ^ (1 - theta) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (le_of_lt (Finset.mem_Ico.mp hm_ico).2))
        (by norm_num [theta])
    have h3 := hInv_m.2.2.1
    nlinarith [h3.1, h3.2.1]
  · have hz : ∑ t ∈ Finset.Ico k0 N,
        (if (t : ℕ∞) < tau ω ∧ (IsOpt t ω ∨ IsCrash t ω) then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      push_neg at hex
      rw [if_neg (fun h => (not_lt.mpr (hex t ht)) h.1)]
    rw [hz]; nlinarith

lemma stopped_se_sum_le {N : ℕ} (hN : k0 ≤ N) (ω : Ω) :
    ∑ t ∈ Finset.Ico k0 N,
      (if (t : ℕ∞) < tau ω ∧ IsCase4 t ω then (1 : ℝ) else 0) ≤
    (C_se + 1) * (N : ℝ) ^ (1 - theta) := by
  have h1_le_N : (1 : ℝ) ≤ (N : ℝ) ^ (1 - theta) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (le_trans k0_pos hN)) (by norm_num [theta])
  have hCnn : 0 ≤ C_se := by linarith [C_se_bounds]
  by_cases hex : ∃ t ∈ Finset.Ico k0 N, (t : ℕ∞) < tau ω
  · let S : Finset ℕ := (Finset.Ico k0 N).filter (fun t => (t : ℕ∞) < tau ω)
    have hSne : S.Nonempty := by
      rcases hex with ⟨t, ht, hlt⟩; exact ⟨t, Finset.mem_filter.mpr ⟨ht, hlt⟩⟩
    let m := S.max' hSne
    have hmS : m ∈ S := Finset.max'_mem S hSne
    have hm_ico : m ∈ Finset.Ico k0 N := (Finset.mem_filter.mp hmS).1
    have hm_lt : (m : ℕ∞) < tau ω := (Finset.mem_filter.mp hmS).2
    have hInv_m := allInv_of_lt_tau (Finset.mem_Ico.mp hm_ico).1 hm_lt
    have hsum_le : ∑ t ∈ Finset.Ico k0 N,
        (if (t : ℕ∞) < tau ω ∧ IsCase4 t ω then (1 : ℝ) else 0) ≤
        (T_se m ω : ℝ) + 1 := by
      have hsplit : Finset.Ico k0 N = Finset.Ico k0 (m + 1) ∪ Finset.Ico (m + 1) N :=
        (Finset.Ico_union_Ico_eq_Ico (by have := (Finset.mem_Ico.mp hm_ico).1; omega)
          (by have := (Finset.mem_Ico.mp hm_ico).2; omega)).symm
      rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive k0 (m + 1) N)]
      have hright : ∑ t ∈ Finset.Ico (m + 1) N,
          (if (t : ℕ∞) < tau ω ∧ IsCase4 t ω then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hnotlt : ¬ ((t : ℕ∞) < tau ω) := by
          intro hlt
          have hmemS : t ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hm_ico).1; have := (Finset.mem_Ico.mp ht).1; omega,
              (Finset.mem_Ico.mp ht).2⟩, hlt⟩
          have := Finset.le_max' S t hmemS
          have := (Finset.mem_Ico.mp ht).1; omega
        rw [if_neg (fun h => hnotlt h.1)]
      rw [hright, add_zero, Finset.sum_Ico_succ_top (Finset.mem_Ico.mp hm_ico).1]
      have hm_le1 : (if (m : ℕ∞) < tau ω ∧ IsCase4 m ω then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      have hleft : ∑ t ∈ Finset.Ico k0 m,
          (if (t : ℕ∞) < tau ω ∧ IsCase4 t ω then (1 : ℝ) else 0) ≤ (T_se m ω : ℝ) := by
        unfold T_se; push_cast
        refine Finset.sum_le_sum fun t _ => ?_
        by_cases h4 : IsCase4 t ω <;> by_cases hlt : (t : ℕ∞) < tau ω <;> simp [h4, hlt]
      linarith
    have hpow_m : (m : ℝ) ^ (1 - theta) ≤ (N : ℝ) ^ (1 - theta) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (le_of_lt (Finset.mem_Ico.mp hm_ico).2))
        (by norm_num [theta])
    nlinarith [hInv_m.2.2.1.2.2]
  · have hz : ∑ t ∈ Finset.Ico k0 N,
        (if (t : ℕ∞) < tau ω ∧ IsCase4 t ω then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      push_neg at hex
      rw [if_neg (fun h => (not_lt.mpr (hex t ht)) h.1)]
    rw [hz]; nlinarith

-- Wait hitting-probability upper bounds on {t < tau}
lemma wait_pHit_bounds {t : ℕ} {ω : Ω} (ht0 : k0 ≤ t) (h1 : Inv1 t ω) (hw : IsWait t ω) :
    pHit (param_alg t ω) ⟨.g, 0⟩ ≤ c_cyc_max * (t : ℝ) ^ (-theta) ∧
    (∀ j ∈ subActions, pHit (param_alg t ω) ⟨.s, j⟩ ≤ 2 * c_sub_max * (t : ℝ) ^ (-theta)) ∧
    pHit (param_alg t ω) ⟨.g, 0⟩ + ∑ j ∈ subActions, pHit (param_alg t ω) ⟨.s, j⟩ ≤
      C_p_wait * (t : ℝ) ^ (-theta) := by
  have ⟨hes, heg, _⟩ := eps_bounds_of_Inv1 ht0 h1
  have hl5 := lemma5_wait hw.1 hw.2
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le k0_pos ht0)
  have ht_rpow_nn : 0 ≤ (t : ℝ) ^ (-theta) := Real.rpow_nonneg (le_of_lt ht_pos) _
  have ht_neg_le : (t : ℝ) ^ (-theta) ≤ 1 / (10 : ℝ) ^ 33 := by
    rw [← k0_rpow_neg_three_fifths, Real.rpow_neg (le_of_lt ht_pos), Real.rpow_neg (Nat.cast_nonneg k0)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr k0_pos) _)
      (Real.rpow_le_rpow (Nat.cast_nonneg k0) (Nat.cast_le.mpr ht0) (by norm_num [theta]))
  let dg := d_g_of (param_alg t ω)
  let ds := d_s_of (param_alg t ω)
  have hdg_le : dg ≤ (c_eps_g / 2) * (t : ℝ) ^ (-theta) := by
    change paramEps (param_alg t ω) .g / 2 ≤ _; linarith
  have hds_le : ds ≤ (c_eps_s / (K_sub + 1 : ℝ)) * (t : ℝ) ^ (-theta) := by
    change paramEps (param_alg t ω) .s / (21 : ℝ) ≤ _
    have hK : (K_sub + 1 : ℝ) = 21 := by norm_num [K_sub]
    rw [hK]; linarith
  have hdg_tiny : dg ≤ 1 / (10 : ℝ) ^ 30 := by
    have h1 : (c_eps_g / 2) * (1 / (10 : ℝ) ^ 33) ≤ 1 / (10 : ℝ) ^ 30 := by norm_num [c_eps_g]
    have h2 : (c_eps_g / 2) * (t : ℝ) ^ (-theta) ≤ (c_eps_g / 2) * (1 / (10 : ℝ) ^ 33) :=
      mul_le_mul_of_nonneg_left ht_neg_le (by norm_num [c_eps_g])
    linarith
  have hg0 : pHit (param_alg t ω) ⟨.g, 0⟩ ≤ c_cyc_max * (t : ℝ) ^ (-theta) := by
    have h1 := hl5.2.2.1.2
    have hsg_nn : 0 ≤ h_sg := by norm_num [h_sg, mu_s, mu_g]
    have hmul := mul_le_mul_of_nonneg_left hdg_le hsg_nn
    have heq : h_sg * ((c_eps_g / 2) * (t : ℝ) ^ (-theta)) = c_cyc_max * (t : ℝ) ^ (-theta) := by
      unfold c_cyc_max; ring
    linarith
  have hsj : ∀ j ∈ subActions, pHit (param_alg t ω) ⟨.s, j⟩ ≤ 2 * c_sub_max * (t : ℝ) ^ (-theta) := by
    intro j hj
    have h1 := (hl5.2.2.2 j ((mem_subActions_iff j).mp hj)).2
    have hden_pos : 0 < 1 - dg := by linarith
    have hratio : (1 + mu_g * dg / mu_s) / (1 - dg) ≤ 2 := by
      rw [div_le_iff₀ hden_pos]
      have hmg : mu_g / mu_s = 9998 := by norm_num [mu_g, mu_s]
      have hterm : mu_g * dg / mu_s ≤ 1 / 4 := by
        rw [mul_div_right_comm, hmg]
        have : (9998 : ℝ) * (1 / (10 : ℝ) ^ 30) ≤ 1 / 4 := by norm_num
        linarith
      linarith
    have hms_ds : mu_s * ds ≤ c_sub_max * (t : ℝ) ^ (-theta) := by
      have hmul := mul_le_mul_of_nonneg_left hds_le (by norm_num [mu_s] : (0 : ℝ) ≤ mu_s)
      have heq : mu_s * (c_eps_s / (K_sub + 1 : ℝ) * (t : ℝ) ^ (-theta)) =
          c_sub_max * (t : ℝ) ^ (-theta) := by unfold c_sub_max; ring
      linarith
    have hms_ds_nn : 0 ≤ mu_s * ds :=
      mul_nonneg (by norm_num [mu_s]) (div_nonneg (le_of_lt (paramEps_pos _ _)) (by norm_num [K_sub]))
    have hprod : (mu_s + mu_g * dg) * ds / (1 - dg) =
        ((1 + mu_g * dg / mu_s) / (1 - dg)) * (mu_s * ds) := by
      have hms_ne : mu_s ≠ 0 := by norm_num [mu_s]
      have hdn : 1 - dg ≠ 0 := ne_of_gt hden_pos
      field_simp [hms_ne, hdn]
    calc
      pHit (param_alg t ω) ⟨.s, j⟩
          ≤ (mu_s + mu_g * dg) * ds / (1 - dg) := h1
      _ = ((1 + mu_g * dg / mu_s) / (1 - dg)) * (mu_s * ds) := hprod
      _ ≤ 2 * (c_sub_max * (t : ℝ) ^ (-theta)) :=
            mul_le_mul hratio hms_ds hms_ds_nn (by norm_num)
      _ = 2 * c_sub_max * (t : ℝ) ^ (-theta) := by ring
  have hsum : pHit (param_alg t ω) ⟨.g, 0⟩ + ∑ j ∈ subActions, pHit (param_alg t ω) ⟨.s, j⟩ ≤
      C_p_wait * (t : ℝ) ^ (-theta) := by
    have hsub_sum : ∑ j ∈ subActions, pHit (param_alg t ω) ⟨.s, j⟩ ≤
        (K_sub : ℝ) * (2 * c_sub_max * (t : ℝ) ^ (-theta)) := by
      calc ∑ j ∈ subActions, pHit (param_alg t ω) ⟨.s, j⟩
          ≤ ∑ _j ∈ subActions, (2 * c_sub_max * (t : ℝ) ^ (-theta)) := Finset.sum_le_sum hsj
        _ = (K_sub : ℝ) * (2 * c_sub_max * (t : ℝ) ^ (-theta)) := by
            rw [Finset.sum_const, nsmul_eq_mul, card_subActions]
    unfold C_p_wait; linarith
  exact ⟨hg0, hsj, hsum⟩

-- Section 8.2: The 26 stopped martingales, G_mart, and Lemma 9

def D_H (t : ℕ) (ω : Ω) : ℝ :=
  if (t : ℕ∞) < tau ω ∧ ¬ IsCase4 t ω then
    (H_pot (t + 1) ω - H_pot t ω) - stepExp t (fun ω' => H_pot (t + 1) ω' - H_pot t ω') ω
  else 0

def D_se (t : ℕ) (ω : Ω) : ℝ :=
  if (t : ℕ∞) < tau ω ∧ IsCase4 t ω then
    (if initState (ω t none) = .s then (1 : ℝ) else 0) - mu_s
  else 0

def D_X (t : ℕ) (ω : Ω) : ℝ :=
  if (t : ℕ∞) < tau ω ∧ IsWait t ω then
    J_X_ind t ω - stepExp t (J_X_ind t) ω
  else 0

def D_sa (p : SA) (t : ℕ) (ω : Ω) : ℝ :=
  if (t : ℕ∞) < tau ω ∧ IsWait t ω then
    firstVisitInd (param_alg t ω) (ω t) p - pHit (param_alg t ω) p
  else 0

lemma stepExp_initS (t : ℕ) (ω : Ω) :
    stepExp t (fun ω' => if initState (ω' t none) = .s then (1 : ℝ) else 0) ω = mu_s := by
  have hupd : (fun e : EpSpace => if initState (Function.update ω t e t none) = .s then (1 : ℝ) else (0 : ℝ)) =
      ({e : EpSpace | initState (e none) = .s}).indicator (fun _ => (1 : ℝ)) := by
    funext e; rw [Function.update_self]
    by_cases h : initState (e none) = .s
    · rw [if_pos h, Set.indicator_of_mem (show e ∈ {e | initState (e none) = .s} from h)]
    · rw [if_neg h, Set.indicator_of_notMem (show e ∉ {e | initState (e none) = .s} from h)]
  have hm : MeasurableSet {e : EpSpace | initState (e none) = .s} := by
    change MeasurableSet ((initState ∘ fun e : EpSpace => e none) ⁻¹' {State.s})
    exact (measurable_initState.comp (measurable_pi_apply none)) (MeasurableSet.singleton State.s)
  unfold stepExp
  rw [hupd, integral_indicator_const _ hm, smul_eq_mul, mul_one]
  change (μEp {e : EpSpace | e none ∈ {u : unitInterval | initState u = .s}}).toReal = mu_s
  have hms : MeasurableSet {u : unitInterval | initState u = .s} :=
    measurable_initState (MeasurableSet.singleton State.s)
  rw [μEp_eval_eq none hms, μUnit_initState .s]
  rw [ENNReal.toReal_ofReal (by norm_num [mu0, mu_s])]; rfl

private lemma measurable_firstVisitInd_alg (t : ℕ) (p : SA) :
    Measurable (fun ω : Ω => firstVisitInd (param_alg t ω) (ω t) p) := by
  have hm : MeasurableSet {ω : Ω | visited (param_alg t ω) (ω t) p} :=
    measurableSet_ep_pred t fun θ => measurableSet_visited θ p
  exact measurable_ite_prop hm measurable_const measurable_const

-- Helper: dependsOnPrefix for the 3 regime predicates
private lemma dependsOnPrefix_IsWait (t : ℕ) (ω₁ ω₂ : Ω) (heq : ∀ s < t, ω₁ s = ω₂ s) :
    IsWait t ω₁ ↔ IsWait t ω₂ := by
  have hp := dependsOnPrefix_param_alg t ω₁ ω₂ heq
  unfold IsWait; rw [hp]

private lemma dependsOnPrefix_IsCase4 (t : ℕ) (ω₁ ω₂ : Ω) (heq : ∀ s < t, ω₁ s = ω₂ s) :
    IsCase4 t ω₁ ↔ IsCase4 t ω₂ := by
  have hp := dependsOnPrefix_param_alg t ω₁ ω₂ heq
  unfold IsCase4; rw [hp]

-- Tail bound for D_H
lemma tail_D_H :
    μ (E_init ∩ {ω : Ω | ∃ n : ℕ, ∃ k ∈ Finset.Icc (kn n) (2 * kn n),
        (3 / 10 : ℝ) * C_wait * ((kn n : ℝ) ^ (1 - theta)) < |∑ t ∈ Finset.Ico k0 k, D_H t ω|}) ≤
      ENNReal.ofReal (1 / (10 : ℝ) ^ 110) * μ E_init := by
  have hMH_pos : 0 < M_H := by rw [M_H_val]; norm_num
  have hR : 0 < 2 * M_H := by linarith
  have hmΔ : ∀ t, Measurable (fun ω => H_pot (t + 1) ω - H_pot t ω) := fun t =>
    (measurable_H_pot (t + 1)).sub (measurable_H_pot t)
  have hdepΔ : ∀ t, DependsOnPrefix (t + 1) (fun ω => H_pot (t + 1) ω - H_pot t ω) := fun t ω₁ ω₂ heq => by
    have h1 := (algState_dependsOnPrefix_and_measurable (t + 1)).1 ω₁ ω₂ heq
    have h0 := (algState_dependsOnPrefix_and_measurable t).1 ω₁ ω₂ (fun s hs => heq s (Nat.lt_succ_of_lt hs))
    have hN1 : ∀ p, N_alg (t + 1) ω₁ p = N_alg (t + 1) ω₂ p := fun p => congrArg (fun z => z.1 p) h1
    have hQ1 : ∀ p, Q_alg (t + 1) ω₁ p = Q_alg (t + 1) ω₂ p := fun p => congrArg (fun z => z.2 p) h1
    have hN0 : ∀ p, N_alg t ω₁ p = N_alg t ω₂ p := fun p => congrArg (fun z => z.1 p) h0
    have hQ0 : ∀ p, Q_alg t ω₁ p = Q_alg t ω₂ p := fun p => congrArg (fun z => z.2 p) h0
    unfold H_pot W_coord Y_sum Y_coord
    simp only [hN1, hQ1, hN0, hQ0]
  have hgate_dep : ∀ (t : ℕ) ω₁ ω₂, (∀ s < t, ω₁ s = ω₂ s) →
      (((t : ℕ∞) < tau ω₁ ∧ ¬ IsCase4 t ω₁) ↔ ((t : ℕ∞) < tau ω₂ ∧ ¬ IsCase4 t ω₂)) := fun t ω₁ ω₂ heq =>
    and_congr (dependsOnPrefix_lt_tau t ω₁ ω₂ heq) (not_congr (dependsOnPrefix_IsCase4 t ω₁ ω₂ heq))
  have hDm : ∀ t, Measurable (D_H t) := fun t =>
    measurable_ite_prop ((measurableSet_lt_tau t).inter (measurableSet_IsCase4 t).compl)
      ((hmΔ t).sub (measurable_stepExp t (hmΔ t))) measurable_const
  have hD_dep : ∀ t, DependsOnPrefix (t + 1) (D_H t) := fun t ω₁ ω₂ heq => by
    have hlt := hgate_dep t ω₁ ω₂ (fun s hs => heq s (Nat.lt_succ_of_lt hs))
    have h1 := hdepΔ t ω₁ ω₂ heq
    have h2 := dependsOnPrefix_stepExp (hdepΔ t) ω₁ ω₂ (fun s hs => heq s (Nat.lt_succ_of_lt hs))
    dsimp only at h1
    unfold D_H; exact if_congr hlt (by rw [h1, h2]) rfl
  have hDb : ∀ t ω, |D_H t ω| ≤ 2 * M_H := fun t ω => by
    unfold D_H; split_ifs
    · have h1 := abs_delta_H_le t ω
      have h2 := abs_stepExp_le t (abs_delta_H_le t) ω
      have htri := abs_sub (H_pot (t + 1) ω - H_pot t ω)
        (stepExp t (fun ω' => H_pot (t + 1) ω' - H_pot t ω') ω)
      linarith
    · rw [abs_zero]; linarith
  have hD0 : ∀ t ω, stepExp t (D_H t) ω = 0 := fun t ω => by
    unfold D_H
    rw [stepExp_gated_eq (hgate_dep t)]
    split_ifs
    · exact stepExp_sub_self_eq_zero t (hmΔ t) (abs_delta_H_le t) ω
    · rfl
  have hV : ∀ n ω, ∑ t ∈ Finset.Ico k0 (2 * kn n), stepExp t (fun ω' => (D_H t ω') ^ 2) ω ≤
      ((4 / 3 : ℝ) * V_H_const) * ((kn n : ℝ) ^ (1 - theta)) := by
    intro n ω
    have hpw : ∀ t ∈ Finset.Ico k0 (2 * kn n),
        stepExp t (fun ω' => (D_H t ω') ^ 2) ω ≤
        M_H ^ 2 * (if (t : ℕ∞) < tau ω ∧ (IsOpt t ω ∨ IsCrash t ω) then (1 : ℝ) else 0) +
        M_H ^ 2 * C_p_wait * (t : ℝ) ^ (-theta) := by
      intro t ht
      have ht0 : k0 ≤ t := (Finset.mem_Ico.mp ht).1
      have hsq_eq : (fun ω' => (D_H t ω') ^ 2) = fun ω' =>
          if (t : ℕ∞) < tau ω' ∧ ¬ IsCase4 t ω' then
            ((H_pot (t + 1) ω' - H_pot t ω') -
              stepExp t (fun ω'' => H_pot (t + 1) ω'' - H_pot t ω'') ω') ^ 2
          else 0 := by
        funext ω'; unfold D_H; split_ifs <;> simp
      rw [hsq_eq, stepExp_gated_eq (hgate_dep t)]
      have hterm2_nn : 0 ≤ M_H ^ 2 * C_p_wait * (t : ℝ) ^ (-theta) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [C_p_wait_bounds]))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      by_cases hcond : (t : ℕ∞) < tau ω ∧ ¬ IsCase4 t ω
      · rw [if_pos hcond]
        have hle_sq := stepExp_sub_self_sq_le t (hmΔ t) (abs_delta_H_le t) ω
        have hInv := allInv_of_lt_tau ht0 hcond.1
        rcases regimes_exhaustive hInv.2.2.2.2.1 hInv.2.2.2.2.2.1 with hw | ho | hc | h4
        · -- Wait: ΔH = 0 unless (g, 0) or some (s, j) visited!
          have hpw_wait : ∀ ω' : Ω,
              (H_pot (t + 1) ω' - H_pot t ω') ^ 2 ≤
              M_H ^ 2 * (firstVisitInd (param_alg t ω') (ω' t) ⟨.g, 0⟩ +
                ∑ j ∈ subActions, firstVisitInd (param_alg t ω') (ω' t) ⟨.s, j⟩) := by
            intro ω'
            have hI_nn : ∀ p, 0 ≤ firstVisitInd (param_alg t ω') (ω' t) p := fun p => by
              unfold firstVisitInd; split_ifs <;> norm_num
            by_cases hvis : visited (param_alg t ω') (ω' t) ⟨.g, 0⟩ ∨
                ∃ j ∈ subActions, visited (param_alg t ω') (ω' t) ⟨.s, j⟩
            · have hsum_ge1 : 1 ≤ firstVisitInd (param_alg t ω') (ω' t) ⟨.g, 0⟩ +
                  ∑ j ∈ subActions, firstVisitInd (param_alg t ω') (ω' t) ⟨.s, j⟩ := by
                rcases hvis with hg0 | ⟨j₀, hj₀, hsj0⟩
                · have h1 : firstVisitInd (param_alg t ω') (ω' t) ⟨.g, 0⟩ = 1 :=
                    firstVisitInd_of_visited _ _ _ hg0
                  have h2 : 0 ≤ ∑ j ∈ subActions, firstVisitInd (param_alg t ω') (ω' t) ⟨.s, j⟩ :=
                    Finset.sum_nonneg fun j _ => hI_nn _
                  linarith
                · have h1 : firstVisitInd (param_alg t ω') (ω' t) ⟨.s, j₀⟩ = 1 :=
                    firstVisitInd_of_visited _ _ _ hsj0
                  have h2 : firstVisitInd (param_alg t ω') (ω' t) ⟨.s, j₀⟩ ≤
                      ∑ j ∈ subActions, firstVisitInd (param_alg t ω') (ω' t) ⟨.s, j⟩ :=
                    Finset.single_le_sum (fun j _ => hI_nn _) hj₀
                  linarith [hI_nn ⟨.g, 0⟩]
              have hsq_le : (H_pot (t + 1) ω' - H_pot t ω') ^ 2 ≤ M_H ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_delta_H_le t ω') 2
              nlinarith [sq_nonneg M_H]
            · push_neg at hvis
              have hΔ0 : H_pot (t + 1) ω' - H_pot t ω' = 0 := by
                rw [delta_H_eq, delta_W_eq, firstVisitInd_of_not_visited _ _ _ hvis.1, zero_mul, mul_zero, zero_sub]
                have hz : ∑ j ∈ subActions, (Y_coord (t + 1) ω' j - Y_coord t ω' j) = 0 :=
                  Finset.sum_eq_zero fun j hj => by
                    rw [delta_Y_eq, firstVisitInd_of_not_visited _ _ _ (hvis.2 j hj), zero_mul]
                rw [hz, mul_zero, neg_zero]
              rw [hΔ0, zero_pow (by decide : 2 ≠ 0)]
              exact mul_nonneg (sq_nonneg _) (add_nonneg (hI_nn _) (Finset.sum_nonneg fun j _ => hI_nn _))
          have hm_rhs : Measurable (fun ω' : Ω =>
              M_H ^ 2 * (firstVisitInd (param_alg t ω') (ω' t) ⟨.g, 0⟩ +
                ∑ j ∈ subActions, firstVisitInd (param_alg t ω') (ω' t) ⟨.s, j⟩)) :=
            measurable_const.mul ((measurable_firstVisitInd_alg t ⟨.g, 0⟩).add
              (Finset.measurable_sum _ fun j _ => measurable_firstVisitInd_alg t ⟨.s, j⟩))
          have hstep_le : stepExp t (fun ω' => (H_pot (t + 1) ω' - H_pot t ω') ^ 2) ω ≤
              M_H ^ 2 * (pHit (param_alg t ω) ⟨.g, 0⟩ +
                ∑ j ∈ subActions, pHit (param_alg t ω) ⟨.s, j⟩) := by
            have hm1 := stepExp_mono t ((hmΔ t).pow_const 2) hm_rhs
              (Cf := M_H ^ 2) (Cg := M_H ^ 2 * (1 + (K_sub : ℝ)))
              (fun ω' => by
                rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (abs_delta_H_le t ω') 2)
              (fun ω' => by
                have hI : ∀ p, 0 ≤ firstVisitInd (param_alg t ω') (ω' t) p ∧
                    firstVisitInd (param_alg t ω') (ω' t) p ≤ 1 := fun p => by
                  unfold firstVisitInd; split_ifs <;> norm_num
                have hnn : 0 ≤ M_H ^ 2 * (firstVisitInd (param_alg t ω') (ω' t) ⟨.g, 0⟩ +
                    ∑ j ∈ subActions, firstVisitInd (param_alg t ω') (ω' t) ⟨.s, j⟩) :=
                  mul_nonneg (sq_nonneg _) (add_nonneg (hI _).1 (Finset.sum_nonneg fun j _ => (hI _).1))
                rw [abs_of_nonneg hnn]
                refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                have hs : ∑ j ∈ subActions, firstVisitInd (param_alg t ω') (ω' t) ⟨.s, j⟩ ≤ (K_sub : ℝ) := by
                  calc _ ≤ ∑ _j ∈ subActions, (1 : ℝ) := Finset.sum_le_sum fun j _ => (hI _).2
                    _ = (K_sub : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_subActions]
                linarith [(hI ⟨.g, 0⟩).2])
              hpw_wait ω
            have hrhs_eq : stepExp t (fun ω' => M_H ^ 2 * (firstVisitInd (param_alg t ω') (ω' t) ⟨.g, 0⟩ +
                ∑ j ∈ subActions, firstVisitInd (param_alg t ω') (ω' t) ⟨.s, j⟩)) ω =
                M_H ^ 2 * (pHit (param_alg t ω) ⟨.g, 0⟩ +
                  ∑ j ∈ subActions, pHit (param_alg t ω) ⟨.s, j⟩) := by
              rw [stepExp_const_mul]
              congr 1
              rw [stepExp_add t (measurable_firstVisitInd_alg t ⟨.g, 0⟩)
                (Finset.measurable_sum _ fun j _ => measurable_firstVisitInd_alg t ⟨.s, j⟩)
                (Cf := 1) (Cg := (K_sub : ℝ))
                (fun ω' => by unfold firstVisitInd; split_ifs <;> norm_num)
                (fun ω' => by
                  calc |∑ j ∈ subActions, firstVisitInd (param_alg t ω') (ω' t) ⟨.s, j⟩|
                      ≤ ∑ j ∈ subActions, |firstVisitInd (param_alg t ω') (ω' t) ⟨.s, j⟩| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ _j ∈ subActions, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
                        unfold firstVisitInd; split_ifs <;> norm_num
                    _ = (K_sub : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_subActions]),
                stepExp_firstVisitInd]
              congr 1
              unfold stepExp
              rw [integral_finset_sum]
              · exact Finset.sum_congr rfl fun j _ => stepExp_firstVisitInd t ⟨.s, j⟩ ω
              · intro j _
                exact integrable_of_bounded_measurable
                  ((measurable_firstVisitInd_alg t ⟨.s, j⟩).comp (measurable_update_ep t ω))
                  (C := 1) (fun e => by unfold firstVisitInd; split_ifs <;> norm_num)
            linarith
          have hp_le := (wait_pHit_bounds ht0 hInv.1 hw).2.2
          have h1_nn : 0 ≤ M_H ^ 2 * (if (t : ℕ∞) < tau ω ∧ (IsOpt t ω ∨ IsCrash t ω) then (1 : ℝ) else 0) :=
            mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)
          have hmul := mul_le_mul_of_nonneg_left hp_le (sq_nonneg M_H)
          linarith [show M_H ^ 2 * (C_p_wait * (t : ℝ) ^ (-theta)) = M_H ^ 2 * C_p_wait * (t : ℝ) ^ (-theta) by ring]
        · -- Opt
          have hsq_le : stepExp t (fun ω' => (H_pot (t + 1) ω' - H_pot t ω') ^ 2) ω ≤ M_H ^ 2 := by
            have h1 := abs_stepExp_le t (f := fun ω' => (H_pot (t + 1) ω' - H_pot t ω') ^ 2)
              (C := M_H ^ 2) (fun ω' => by
                dsimp only
                rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (H_pot (t + 1) ω' - H_pot t ω')]
                exact pow_le_pow_left₀ (abs_nonneg _) (abs_delta_H_le t ω') 2) ω
            exact le_trans (le_abs_self _) h1
          rw [if_pos ⟨hcond.1, Or.inl ho⟩, mul_one]; linarith
        · -- Crash
          have hsq_le : stepExp t (fun ω' => (H_pot (t + 1) ω' - H_pot t ω') ^ 2) ω ≤ M_H ^ 2 := by
            have h1 := abs_stepExp_le t (f := fun ω' => (H_pot (t + 1) ω' - H_pot t ω') ^ 2)
              (C := M_H ^ 2) (fun ω' => by
                dsimp only
                rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (H_pot (t + 1) ω' - H_pot t ω')]
                exact pow_le_pow_left₀ (abs_nonneg _) (abs_delta_H_le t ω') 2) ω
            exact le_trans (le_abs_self _) h1
          rw [if_pos ⟨hcond.1, Or.inr hc⟩, mul_one]; linarith
        · exact absurd h4 hcond.2
      · rw [if_neg hcond]
        have h1_nn : 0 ≤ M_H ^ 2 * (if (t : ℕ∞) < tau ω ∧ (IsOpt t ω ∨ IsCrash t ω) then (1 : ℝ) else 0) :=
          mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)
        linarith
    calc
      ∑ t ∈ Finset.Ico k0 (2 * kn n), stepExp t (fun ω' => (D_H t ω') ^ 2) ω
          ≤ ∑ t ∈ Finset.Ico k0 (2 * kn n),
              (M_H ^ 2 * (if (t : ℕ∞) < tau ω ∧ (IsOpt t ω ∨ IsCrash t ω) then (1 : ℝ) else 0) +
                M_H ^ 2 * C_p_wait * (t : ℝ) ^ (-theta)) := Finset.sum_le_sum hpw
      _ = M_H ^ 2 * (∑ t ∈ Finset.Ico k0 (2 * kn n),
              (if (t : ℕ∞) < tau ω ∧ (IsOpt t ω ∨ IsCrash t ω) then (1 : ℝ) else 0)) +
            (M_H ^ 2 * C_p_wait) * (∑ t ∈ Finset.Ico k0 (2 * kn n), (t : ℝ) ^ (-theta)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ M_H ^ 2 * ((C_opt + C_cr + 1) * ((2 * kn n : ℕ) : ℝ) ^ (1 - theta)) +
            (M_H ^ 2 * C_p_wait) * (((2 * kn n : ℕ) : ℝ) ^ (1 - theta) / (1 - theta)) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (stopped_opt_cr_sum_le (kn_le_two_kn n) ω) (sq_nonneg _))
              (mul_le_mul_of_nonneg_left (sum_rpow_neg_theta_le k0_pos)
                (mul_nonneg (sq_nonneg _) (by linarith [C_p_wait_bounds])))
      _ = V_H_const * ((2 * kn n : ℕ) : ℝ) ^ (1 - theta) := by unfold V_H_const; ring
      _ ≤ V_H_const * ((4 / 3 : ℝ) * ((kn n : ℝ) ^ (1 - theta))) :=
            mul_le_mul_of_nonneg_left (two_kn_rpow_le n) (le_of_lt V_H_const_bounds.1)
      _ = ((4 / 3 : ℝ) * V_H_const) * ((kn n : ℝ) ^ (1 - theta)) := by ring
  have h1000 : 1000 ≤ (((3 / 10 : ℝ) * C_wait) ^ 2 /
      (2 * ((4 / 3 : ℝ) * V_H_const + (2 * M_H) * ((3 / 10 : ℝ) * C_wait) / 3))) *
      (k0 : ℝ) ^ (1 - theta) := by
    rw [k0_rpow_one_sub_theta]
    have hW := C_wait_bounds; have hVH := V_H_const_bounds
    have hnum : (1 : ℝ) ≤ ((3 / 10 : ℝ) * C_wait) ^ 2 := by nlinarith
    have hden_pos : 0 < 2 * ((4 / 3 : ℝ) * V_H_const + (2 * M_H) * ((3 / 10 : ℝ) * C_wait) / 3) := by
      have := hVH.1; linarith [mul_pos hR (by linarith : 0 < (3 / 10 : ℝ) * C_wait)]
    have hden_le : 2 * ((4 / 3 : ℝ) * V_H_const + (2 * M_H) * ((3 / 10 : ℝ) * C_wait) / 3) ≤
        6 * (10 : ℝ) ^ 10 := by rw [M_H_val]; linarith
    have hdiv : (1 : ℝ) / (6 * (10 : ℝ) ^ 10) ≤
        ((3 / 10 : ℝ) * C_wait) ^ 2 /
          (2 * ((4 / 3 : ℝ) * V_H_const + (2 * M_H) * ((3 / 10 : ℝ) * C_wait) / 3)) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]; nlinarith
    have hbig : (1000 : ℝ) ≤ (1 / (6 * (10 : ℝ) ^ 10)) * (10 : ℝ) ^ 22 := by norm_num
    nlinarith
  exact dyadic_martingale_tail hR (by norm_num [theta])
    (by linarith [C_wait_bounds]) (mul_pos (by norm_num) V_H_const_bounds.1)
    hDm hD_dep hDb hD0 hV h1000

-- Tail bound for D_se
lemma tail_D_se :
    μ (E_init ∩ {ω : Ω | ∃ n : ℕ, ∃ k ∈ Finset.Icc (kn n) (2 * kn n),
        (4 / 10 : ℝ) * (K_sub : ℝ) * C_cr * ((kn n : ℝ) ^ (1 - theta)) < |∑ t ∈ Finset.Ico k0 k, D_se t ω|}) ≤
      ENNReal.ofReal (1 / (10 : ℝ) ^ 110) * μ E_init := by
  have hmI : ∀ t, Measurable (fun ω : Ω => if initState (ω t none) = .s then (1 : ℝ) else 0) := fun t => by
    have hmS : MeasurableSet {ω : Ω | initState (ω t none) = .s} := by
      change MeasurableSet ((initState ∘ (fun e : EpSpace => e none) ∘ fun ω : Ω => ω t) ⁻¹' {State.s})
      exact (measurable_initState.comp ((measurable_pi_apply none).comp (measurable_pi_apply t)))
        (MeasurableSet.singleton State.s)
    exact measurable_ite_prop hmS measurable_const measurable_const
  have hgate_dep : ∀ (t : ℕ) ω₁ ω₂, (∀ s < t, ω₁ s = ω₂ s) →
      (((t : ℕ∞) < tau ω₁ ∧ IsCase4 t ω₁) ↔ ((t : ℕ∞) < tau ω₂ ∧ IsCase4 t ω₂)) := fun t ω₁ ω₂ heq =>
    and_congr (dependsOnPrefix_lt_tau t ω₁ ω₂ heq) (dependsOnPrefix_IsCase4 t ω₁ ω₂ heq)
  have hDm : ∀ t, Measurable (D_se t) := fun t =>
    measurable_ite_prop ((measurableSet_lt_tau t).inter (measurableSet_IsCase4 t))
      ((hmI t).sub measurable_const) measurable_const
  have hD_dep : ∀ t, DependsOnPrefix (t + 1) (D_se t) := fun t ω₁ ω₂ heq => by
    have hlt := hgate_dep t ω₁ ω₂ (fun s hs => heq s (Nat.lt_succ_of_lt hs))
    have ht : ω₁ t = ω₂ t := heq t (Nat.lt_succ_self t)
    unfold D_se; exact if_congr hlt (by rw [ht]) rfl
  have hDb : ∀ t ω, |D_se t ω| ≤ 1 := fun t ω => by
    unfold D_se; split_ifs <;> norm_num [mu_s]
  have hD0 : ∀ t ω, stepExp t (D_se t) ω = 0 := fun t ω => by
    unfold D_se; rw [stepExp_gated_eq (hgate_dep t)]
    split_ifs
    · have h1 := stepExp_sub_self_eq_zero t (hmI t) (C := 1) (fun ω' => by split_ifs <;> norm_num) ω
      simpa only [stepExp_initS] using h1
    · rfl
  have hV : ∀ n ω, ∑ t ∈ Finset.Ico k0 (2 * kn n), stepExp t (fun ω' => (D_se t ω') ^ 2) ω ≤
      ((4 / 3 : ℝ) * mu_s * (C_se + 1)) * ((kn n : ℝ) ^ (1 - theta)) := by
    intro n ω
    have hpw : ∀ t ∈ Finset.Ico k0 (2 * kn n),
        stepExp t (fun ω' => (D_se t ω') ^ 2) ω ≤
        mu_s * (if (t : ℕ∞) < tau ω ∧ IsCase4 t ω then (1 : ℝ) else 0) := by
      intro t _
      have hsq : (fun ω' => (D_se t ω') ^ 2) = fun ω' =>
          if (t : ℕ∞) < tau ω' ∧ IsCase4 t ω' then
            ((if initState (ω' t none) = .s then (1 : ℝ) else 0) - mu_s) ^ 2
          else 0 := by funext ω'; unfold D_se; split_ifs <;> simp
      rw [hsq, stepExp_gated_eq (hgate_dep t)]
      split_ifs
      · have hle := stepExp_sub_self_sq_le t (hmI t) (C := 1) (fun ω' => by split_ifs <;> norm_num) ω
        have hsqI : (fun ω' : Ω => (if initState (ω' t none) = .s then (1 : ℝ) else 0) ^ 2) =
            fun ω' => if initState (ω' t none) = .s then (1 : ℝ) else 0 := by
          funext ω'; split_ifs <;> norm_num
        simp_rw [stepExp_initS] at hle
        rw [hsqI, stepExp_initS] at hle
        linarith
      · simp
    calc
      _ ≤ ∑ t ∈ Finset.Ico k0 (2 * kn n),
            mu_s * (if (t : ℕ∞) < tau ω ∧ IsCase4 t ω then (1 : ℝ) else 0) := Finset.sum_le_sum hpw
      _ = mu_s * ∑ t ∈ Finset.Ico k0 (2 * kn n),
            (if (t : ℕ∞) < tau ω ∧ IsCase4 t ω then (1 : ℝ) else 0) := (Finset.mul_sum _ _ _).symm
      _ ≤ mu_s * ((C_se + 1) * ((2 * kn n : ℕ) : ℝ) ^ (1 - theta)) :=
            mul_le_mul_of_nonneg_left (stopped_se_sum_le (kn_le_two_kn n) ω) (by norm_num [mu_s])
      _ ≤ mu_s * ((C_se + 1) * ((4 / 3 : ℝ) * ((kn n : ℝ) ^ (1 - theta)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (two_kn_rpow_le n) (by linarith [C_se_bounds]))
              (by norm_num [mu_s])
      _ = ((4 / 3 : ℝ) * mu_s * (C_se + 1)) * ((kn n : ℝ) ^ (1 - theta)) := by ring
  have hu_pos : 0 < (4 / 10 : ℝ) * (K_sub : ℝ) * C_cr := by
    have := C_cr_bounds; unfold K_sub; norm_num at *; linarith
  have hv_pos : 0 < (4 / 3 : ℝ) * mu_s * (C_se + 1) := by
    have := C_se_bounds; unfold mu_s; linarith
  have h1000 : 1000 ≤ (((4 / 10 : ℝ) * (K_sub : ℝ) * C_cr) ^ 2 /
      (2 * ((4 / 3 : ℝ) * mu_s * (C_se + 1) + 1 * ((4 / 10 : ℝ) * (K_sub : ℝ) * C_cr) / 3))) *
      (k0 : ℝ) ^ (1 - theta) := by
    rw [k0_rpow_one_sub_theta]
    have hcr := C_cr_bounds; have hse := C_se_bounds
    have hu_lb : (17 / 100 : ℝ) ≤ (4 / 10 : ℝ) * (K_sub : ℝ) * C_cr := by unfold K_sub; norm_num; linarith
    have hu_ub : (4 / 10 : ℝ) * (K_sub : ℝ) * C_cr ≤ 2 / 10 := by unfold K_sub; norm_num; linarith
    have hden_pos : 0 < 2 * ((4 / 3 : ℝ) * mu_s * (C_se + 1) + 1 * ((4 / 10 : ℝ) * (K_sub : ℝ) * C_cr) / 3) := by
      linarith
    have hden_le : 2 * ((4 / 3 : ℝ) * mu_s * (C_se + 1) + 1 * ((4 / 10 : ℝ) * (K_sub : ℝ) * C_cr) / 3) ≤ 4 := by
      unfold mu_s; linarith
    have hdiv : (1 / 1000 : ℝ) ≤ ((4 / 10 : ℝ) * (K_sub : ℝ) * C_cr) ^ 2 /
        (2 * ((4 / 3 : ℝ) * mu_s * (C_se + 1) + 1 * ((4 / 10 : ℝ) * (K_sub : ℝ) * C_cr) / 3)) := by
      rw [div_le_div_iff₀ (by norm_num) hden_pos]; nlinarith
    have hbig : (1000 : ℝ) ≤ (1 / 1000 : ℝ) * (10 : ℝ) ^ 22 := by norm_num
    nlinarith
  exact dyadic_martingale_tail (by norm_num) (by norm_num [theta]) hu_pos hv_pos
    hDm hD_dep hDb hD0 hV h1000

-- Tail bound for D_X
lemma tail_D_X :
    μ (E_init ∩ {ω : Ω | ∃ n : ℕ, ∃ k ∈ Finset.Icc (kn n) (2 * kn n),
        (1 / 10 : ℝ) * C_X * ((kn n : ℝ) ^ (1 - theta)) < |∑ t ∈ Finset.Ico k0 k, D_X t ω|}) ≤
      ENNReal.ofReal (1 / (10 : ℝ) ^ 110) * μ E_init := by
  have hgate_dep : ∀ (t : ℕ) ω₁ ω₂, (∀ s < t, ω₁ s = ω₂ s) →
      (((t : ℕ∞) < tau ω₁ ∧ IsWait t ω₁) ↔ ((t : ℕ∞) < tau ω₂ ∧ IsWait t ω₂)) := fun t ω₁ ω₂ heq =>
    and_congr (dependsOnPrefix_lt_tau t ω₁ ω₂ heq) (dependsOnPrefix_IsWait t ω₁ ω₂ heq)
  have hDm : ∀ t, Measurable (D_X t) := fun t =>
    measurable_ite_prop ((measurableSet_lt_tau t).inter (measurableSet_IsWait t))
      ((measurable_J_X_ind t).sub (measurable_stepExp t (measurable_J_X_ind t))) measurable_const
  have hD_dep : ∀ t, DependsOnPrefix (t + 1) (D_X t) := fun t ω₁ ω₂ heq => by
    have hlt := hgate_dep t ω₁ ω₂ (fun s hs => heq s (Nat.lt_succ_of_lt hs))
    have h1 := dependsOnPrefix_J_X_ind t ω₁ ω₂ heq
    have h2 := dependsOnPrefix_stepExp (dependsOnPrefix_J_X_ind t) ω₁ ω₂ (fun s hs => heq s (Nat.lt_succ_of_lt hs))
    unfold D_X; exact if_congr hlt (by rw [h1, h2]) rfl
  have hJb : ∀ t ω, |J_X_ind t ω| ≤ 1 := fun t ω => by unfold J_X_ind; split_ifs <;> norm_num
  have hDb : ∀ t ω, |D_X t ω| ≤ 1 := fun t ω => by
    unfold D_X; split_ifs
    · have h0 : 0 ≤ J_X_ind t ω ∧ J_X_ind t ω ≤ 1 := by unfold J_X_ind; split_ifs <;> norm_num
      have hE0 : 0 ≤ stepExp t (J_X_ind t) ω := by
        rw [stepExp_J_X_ind]
        exact mul_nonneg (mul_nonneg (by norm_num [mu_s]) ((isStochasticPolicy_policyOf _).1 _ _))
          ((isStochasticPolicy_policyOf _).1 _ _)
      have hE1 : stepExp t (J_X_ind t) ω ≤ 1 := le_trans (le_abs_self _) (abs_stepExp_le t (hJb t) ω)
      rw [abs_le]; constructor <;> linarith
    · norm_num
  have hD0 : ∀ t ω, stepExp t (D_X t) ω = 0 := fun t ω => by
    unfold D_X; rw [stepExp_gated_eq (hgate_dep t)]
    split_ifs
    · exact stepExp_sub_self_eq_zero t (measurable_J_X_ind t) (hJb t) ω
    · rfl
  have hV : ∀ n ω, ∑ t ∈ Finset.Ico k0 (2 * kn n), stepExp t (fun ω' => (D_X t ω') ^ 2) ω ≤
      ((4 / 3 : ℝ) * (c_X_wait / (1 - theta))) * ((kn n : ℝ) ^ (1 - theta)) := by
    intro n ω
    have hpw : ∀ t ∈ Finset.Ico k0 (2 * kn n),
        stepExp t (fun ω' => (D_X t ω') ^ 2) ω ≤ c_X_wait * (t : ℝ) ^ (-theta) := by
      intro t ht
      have ht0 : k0 ≤ t := (Finset.mem_Ico.mp ht).1
      have hsq : (fun ω' => (D_X t ω') ^ 2) = fun ω' =>
          if (t : ℕ∞) < tau ω' ∧ IsWait t ω' then
            (J_X_ind t ω' - stepExp t (J_X_ind t) ω') ^ 2
          else 0 := by funext ω'; unfold D_X; split_ifs <;> simp
      rw [hsq, stepExp_gated_eq (hgate_dep t)]
      split_ifs with hcond
      · have hle := stepExp_sub_self_sq_le t (measurable_J_X_ind t) (hJb t) ω
        have hsqJ : (fun ω' => (J_X_ind t ω') ^ 2) = J_X_ind t := by
          funext ω'; unfold J_X_ind; split_ifs <;> norm_num
        rw [hsqJ] at hle
        exact le_trans hle (stepExp_J_X_ind_wait ht0 (allInv_of_lt_tau ht0 hcond.1).1 hcond.2)
      · exact mul_nonneg (by linarith [c_X_wait_bounds]) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    calc
      _ ≤ ∑ t ∈ Finset.Ico k0 (2 * kn n), c_X_wait * (t : ℝ) ^ (-theta) := Finset.sum_le_sum hpw
      _ = c_X_wait * ∑ t ∈ Finset.Ico k0 (2 * kn n), (t : ℝ) ^ (-theta) := (Finset.mul_sum _ _ _).symm
      _ ≤ c_X_wait * (((2 * kn n : ℕ) : ℝ) ^ (1 - theta) / (1 - theta)) :=
            mul_le_mul_of_nonneg_left (sum_rpow_neg_theta_le k0_pos) (by linarith [c_X_wait_bounds])
      _ = (c_X_wait / (1 - theta)) * ((2 * kn n : ℕ) : ℝ) ^ (1 - theta) := by ring
      _ ≤ (c_X_wait / (1 - theta)) * ((4 / 3 : ℝ) * ((kn n : ℝ) ^ (1 - theta))) :=
            mul_le_mul_of_nonneg_left (two_kn_rpow_le n)
              (div_nonneg (by linarith [c_X_wait_bounds]) (by norm_num [theta]))
      _ = ((4 / 3 : ℝ) * (c_X_wait / (1 - theta))) * ((kn n : ℝ) ^ (1 - theta)) := by ring
  have hu_pos : 0 < (1 / 10 : ℝ) * C_X := by linarith [C_X_bounds]
  have hv_pos : 0 < (4 / 3 : ℝ) * (c_X_wait / (1 - theta)) :=
    mul_pos (by norm_num) (div_pos (by linarith [c_X_wait_bounds]) (by norm_num [theta]))
  have h1000 : 1000 ≤ (((1 / 10 : ℝ) * C_X) ^ 2 /
      (2 * ((4 / 3 : ℝ) * (c_X_wait / (1 - theta)) + 1 * ((1 / 10 : ℝ) * C_X) / 3))) *
      (k0 : ℝ) ^ (1 - theta) := by
    rw [k0_rpow_one_sub_theta]
    have hX := C_X_bounds; have hcX := c_X_wait_bounds
    have hth : 1 - theta = 2 / 5 := by norm_num [theta]
    rw [hth]
    have hden_pos : 0 < 2 * ((4 / 3 : ℝ) * (c_X_wait / (2 / 5)) + 1 * ((1 / 10 : ℝ) * C_X) / 3) := by linarith
    have hden_le : 2 * ((4 / 3 : ℝ) * (c_X_wait / (2 / 5)) + 1 * ((1 / 10 : ℝ) * C_X) / 3) ≤ 2 := by linarith
    have hdiv : (1 : ℝ) ≤ ((1 / 10 : ℝ) * C_X) ^ 2 /
        (2 * ((4 / 3 : ℝ) * (c_X_wait / (2 / 5)) + 1 * ((1 / 10 : ℝ) * C_X) / 3)) := by
      rw [le_div_iff₀ hden_pos]; nlinarith
    have hbig : (1000 : ℝ) ≤ (10 : ℝ) ^ 22 := by norm_num
    nlinarith
  exact dyadic_martingale_tail (by norm_num) (by norm_num [theta]) hu_pos hv_pos
    hDm hD_dep hDb hD0 hV h1000

-- Common martingale properties for D_sa p
private lemma D_sa_props (p : SA) :
    (∀ t, Measurable (D_sa p t)) ∧
    (∀ t, DependsOnPrefix (t + 1) (D_sa p t)) ∧
    (∀ t ω, |D_sa p t ω| ≤ 1) ∧
    (∀ t ω, stepExp t (D_sa p t) ω = 0) ∧
    (∀ t ω, stepExp t (fun ω' => (D_sa p t ω') ^ 2) ω ≤
      if (t : ℕ∞) < tau ω ∧ IsWait t ω then pHit (param_alg t ω) p else 0) := by
  have hgate_dep : ∀ (t : ℕ) ω₁ ω₂, (∀ s < t, ω₁ s = ω₂ s) →
      (((t : ℕ∞) < tau ω₁ ∧ IsWait t ω₁) ↔ ((t : ℕ∞) < tau ω₂ ∧ IsWait t ω₂)) := fun t ω₁ ω₂ heq =>
    and_congr (dependsOnPrefix_lt_tau t ω₁ ω₂ heq) (dependsOnPrefix_IsWait t ω₁ ω₂ heq)
  have hmI : ∀ t, Measurable (fun ω => firstVisitInd (param_alg t ω) (ω t) p) :=
    fun t => measurable_firstVisitInd_alg t p
  have hIb : ∀ t ω, |firstVisitInd (param_alg t ω) (ω t) p| ≤ 1 := fun t ω => by
    unfold firstVisitInd; split_ifs <;> norm_num
  have hmp : ∀ t, Measurable (fun ω => pHit (param_alg t ω) p) := fun t =>
    (measurable_from_top (f := fun θ : PolicyParam => pHit θ p)).comp (measurable_param_alg t)
  refine ⟨fun t => measurable_ite_prop ((measurableSet_lt_tau t).inter (measurableSet_IsWait t))
      ((hmI t).sub (hmp t)) measurable_const,
    fun t ω₁ ω₂ heq => by
      have hlt := hgate_dep t ω₁ ω₂ (fun s hs => heq s (Nat.lt_succ_of_lt hs))
      have hp := dependsOnPrefix_param_alg t ω₁ ω₂ (fun s hs => heq s (Nat.lt_succ_of_lt hs))
      have ht := heq t (Nat.lt_succ_self t)
      unfold D_sa; exact if_congr hlt (by rw [hp, ht]) rfl,
    fun t ω => by
      unfold D_sa; split_ifs
      · have hI0 : 0 ≤ firstVisitInd (param_alg t ω) (ω t) p ∧
            firstVisitInd (param_alg t ω) (ω t) p ≤ 1 := by unfold firstVisitInd; split_ifs <;> norm_num
        have hp0 : 0 ≤ pHit (param_alg t ω) p := ENNReal.toReal_nonneg
        have hp1 : pHit (param_alg t ω) p ≤ 1 := by
          unfold pHit
          calc (μEp {e | visited (param_alg t ω) e p}).toReal
              ≤ (μEp Set.univ).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
            _ = 1 := by simp
        rw [abs_le]; constructor <;> linarith
      · norm_num,
    fun t ω => by
      unfold D_sa; rw [stepExp_gated_eq (hgate_dep t)]
      split_ifs
      · have h1 := stepExp_sub_self_eq_zero t (hmI t) (hIb t) ω
        simpa only [stepExp_firstVisitInd] using h1
      · rfl,
    fun t ω => by
      have hsq : (fun ω' => (D_sa p t ω') ^ 2) = fun ω' =>
          if (t : ℕ∞) < tau ω' ∧ IsWait t ω' then
            (firstVisitInd (param_alg t ω') (ω' t) p - pHit (param_alg t ω') p) ^ 2
          else 0 := by funext ω'; unfold D_sa; split_ifs <;> simp
      rw [hsq, stepExp_gated_eq (hgate_dep t)]
      split_ifs
      · have hle := stepExp_sub_self_sq_le t (hmI t) (hIb t) ω
        have hsqI : (fun ω' => (firstVisitInd (param_alg t ω') (ω' t) p) ^ 2) =
            fun ω' => firstVisitInd (param_alg t ω') (ω' t) p := by
          funext ω'; unfold firstVisitInd; split_ifs <;> norm_num
        simp_rw [stepExp_firstVisitInd] at hle
        rw [hsqI, stepExp_firstVisitInd] at hle
        exact hle
      · exact le_rfl⟩

-- Tail bounds for linear counts D_sa ⟨.s, 0⟩ and D_sa ⟨.g, 1⟩
lemma tail_D_linear (p : SA) (c_lin : ℝ) (hc_lb : (1 / 10000 : ℝ) ≤ c_lin) (hc_ub : c_lin ≤ 1) :
    μ (E_init ∩ {ω : Ω | ∃ n : ℕ, ∃ k ∈ Finset.Icc (kn n) (2 * kn n),
        (2 / 100 : ℝ) * c_lin * ((kn n : ℝ) ^ (1 : ℝ)) < |∑ t ∈ Finset.Ico k0 k, D_sa p t ω|}) ≤
      ENNReal.ofReal (1 / (10 : ℝ) ^ 110) * μ E_init := by
  obtain ⟨hDm, hD_dep, hDb, hD0, hDsq⟩ := D_sa_props p
  have hV : ∀ n ω, ∑ t ∈ Finset.Ico k0 (2 * kn n), stepExp t (fun ω' => (D_sa p t ω') ^ 2) ω ≤
      (2 : ℝ) * ((kn n : ℝ) ^ (1 : ℝ)) := by
    intro n ω
    rw [Real.rpow_one]
    calc
      ∑ t ∈ Finset.Ico k0 (2 * kn n), stepExp t (fun ω' => (D_sa p t ω') ^ 2) ω
          ≤ ∑ _t ∈ Finset.Ico k0 (2 * kn n), (1 : ℝ) := Finset.sum_le_sum fun t _ => by
            refine le_trans (hDsq t ω) ?_
            split_ifs
            · unfold pHit
              calc (μEp {e | visited (param_alg t ω) e p}).toReal
                  ≤ (μEp Set.univ).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
                _ = 1 := by rw [measure_univ, ENNReal.toReal_one]
            · norm_num
      _ = ((Finset.Ico k0 (2 * kn n)).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 2 * (kn n : ℝ) := by
            rw [Nat.card_Ico]
            have hle : 2 * kn n - k0 ≤ 2 * kn n := Nat.sub_le _ _
            have hcast : ((2 * kn n - k0 : ℕ) : ℝ) ≤ ((2 * kn n : ℕ) : ℝ) := Nat.cast_le.mpr hle
            rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
            exact hcast
  have h1000 : 1000 ≤ (((2 / 100 : ℝ) * c_lin) ^ 2 /
      (2 * (2 + 1 * ((2 / 100 : ℝ) * c_lin) / 3))) * (k0 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one, k0_cast_pow]
    have hden_pos : 0 < 2 * (2 + 1 * ((2 / 100 : ℝ) * c_lin) / 3) := by linarith
    have hden_le : 2 * (2 + 1 * ((2 / 100 : ℝ) * c_lin) / 3) ≤ 5 := by linarith
    have hnum : (4 / (10 : ℝ) ^ 12 : ℝ) ≤ ((2 / 100 : ℝ) * c_lin) ^ 2 := by nlinarith
    have hdiv : (4 / (10 : ℝ) ^ 12) / 5 ≤ ((2 / 100 : ℝ) * c_lin) ^ 2 /
        (2 * (2 + 1 * ((2 / 100 : ℝ) * c_lin) / 3)) := by
      rw [div_le_div_iff₀ (by norm_num) hden_pos]; nlinarith
    have hbig : (1000 : ℝ) ≤ ((4 / (10 : ℝ) ^ 12) / 5) * (10 : ℝ) ^ 55 := by norm_num
    nlinarith
  exact dyadic_martingale_tail (by norm_num) (by norm_num) (by linarith) (by norm_num)
    hDm hD_dep hDb hD0 hV h1000

-- Tail bound for D_sa ⟨.g, 0⟩
lemma tail_D_g0 :
    μ (E_init ∩ {ω : Ω | ∃ n : ℕ, ∃ k ∈ Finset.Icc (kn n) (2 * kn n),
        (1 / 10 : ℝ) * c_cyc_plus * ((kn n : ℝ) ^ (1 - theta)) < |∑ t ∈ Finset.Ico k0 k, D_sa ⟨.g, 0⟩ t ω|}) ≤
      ENNReal.ofReal (1 / (10 : ℝ) ^ 110) * μ E_init := by
  obtain ⟨hDm, hD_dep, hDb, hD0, hDsq⟩ := D_sa_props ⟨.g, 0⟩
  have hV : ∀ n ω, ∑ t ∈ Finset.Ico k0 (2 * kn n), stepExp t (fun ω' => (D_sa ⟨.g, 0⟩ t ω') ^ 2) ω ≤
      ((4 / 3 : ℝ) * (c_cyc_max / (1 - theta))) * ((kn n : ℝ) ^ (1 - theta)) := by
    intro n ω
    have hpw : ∀ t ∈ Finset.Ico k0 (2 * kn n),
        stepExp t (fun ω' => (D_sa ⟨.g, 0⟩ t ω') ^ 2) ω ≤ c_cyc_max * (t : ℝ) ^ (-theta) := by
      intro t ht
      refine le_trans (hDsq t ω) ?_
      split_ifs with hcond
      · exact (wait_pHit_bounds (Finset.mem_Ico.mp ht).1 (allInv_of_lt_tau (Finset.mem_Ico.mp ht).1 hcond.1).1 hcond.2).1
      · exact mul_nonneg (by linarith [c_cyc_max_bounds]) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    calc
      _ ≤ ∑ t ∈ Finset.Ico k0 (2 * kn n), c_cyc_max * (t : ℝ) ^ (-theta) := Finset.sum_le_sum hpw
      _ = c_cyc_max * ∑ t ∈ Finset.Ico k0 (2 * kn n), (t : ℝ) ^ (-theta) := (Finset.mul_sum _ _ _).symm
      _ ≤ c_cyc_max * (((2 * kn n : ℕ) : ℝ) ^ (1 - theta) / (1 - theta)) :=
            mul_le_mul_of_nonneg_left (sum_rpow_neg_theta_le k0_pos) (by linarith [c_cyc_max_bounds])
      _ = (c_cyc_max / (1 - theta)) * ((2 * kn n : ℕ) : ℝ) ^ (1 - theta) := by ring
      _ ≤ (c_cyc_max / (1 - theta)) * ((4 / 3 : ℝ) * ((kn n : ℝ) ^ (1 - theta))) :=
            mul_le_mul_of_nonneg_left (two_kn_rpow_le n)
              (div_nonneg (by linarith [c_cyc_max_bounds]) (by norm_num [theta]))
      _ = ((4 / 3 : ℝ) * (c_cyc_max / (1 - theta))) * ((kn n : ℝ) ^ (1 - theta)) := by ring
  have hu_pos : 0 < (1 / 10 : ℝ) * c_cyc_plus := by linarith [c_cyc_plus_bounds]
  have hv_pos : 0 < (4 / 3 : ℝ) * (c_cyc_max / (1 - theta)) :=
    mul_pos (by norm_num) (div_pos (by linarith [c_cyc_max_bounds]) (by norm_num [theta]))
  have h1000 : 1000 ≤ (((1 / 10 : ℝ) * c_cyc_plus) ^ 2 /
      (2 * ((4 / 3 : ℝ) * (c_cyc_max / (1 - theta)) + 1 * ((1 / 10 : ℝ) * c_cyc_plus) / 3))) *
      (k0 : ℝ) ^ (1 - theta) := by
    rw [k0_rpow_one_sub_theta]
    have hcp := c_cyc_plus_bounds; have hcm := c_cyc_max_bounds
    have hth : 1 - theta = 2 / 5 := by norm_num [theta]
    rw [hth]
    have hden_pos : 0 < 2 * ((4 / 3 : ℝ) * (c_cyc_max / (2 / 5)) + 1 * ((1 / 10 : ℝ) * c_cyc_plus) / 3) := by linarith
    have hden_le : 2 * ((4 / 3 : ℝ) * (c_cyc_max / (2 / 5)) + 1 * ((1 / 10 : ℝ) * c_cyc_plus) / 3) ≤ 5 := by linarith
    have hdiv : (1 / 100 : ℝ) ≤ ((1 / 10 : ℝ) * c_cyc_plus) ^ 2 /
        (2 * ((4 / 3 : ℝ) * (c_cyc_max / (2 / 5)) + 1 * ((1 / 10 : ℝ) * c_cyc_plus) / 3)) := by
      rw [div_le_div_iff₀ (by norm_num) hden_pos]; nlinarith
    have hbig : (1000 : ℝ) ≤ (1 / 100 : ℝ) * (10 : ℝ) ^ 22 := by norm_num
    nlinarith
  exact dyadic_martingale_tail (by norm_num) (by norm_num [theta]) hu_pos hv_pos
    hDm hD_dep hDb hD0 hV h1000

-- Tail bound for D_sa ⟨.s, j⟩ (j ∈ subActions)
lemma tail_D_sj {j : Action .s} (hj : j ∈ subActions) :
    μ (E_init ∩ {ω : Ω | ∃ n : ℕ, ∃ k ∈ Finset.Icc (kn n) (2 * kn n),
        (1 / 10 : ℝ) * c_sub_plus * ((kn n : ℝ) ^ (1 - theta)) < |∑ t ∈ Finset.Ico k0 k, D_sa ⟨.s, j⟩ t ω|}) ≤
      ENNReal.ofReal (1 / (10 : ℝ) ^ 110) * μ E_init := by
  obtain ⟨hDm, hD_dep, hDb, hD0, hDsq⟩ := D_sa_props ⟨.s, j⟩
  have hV : ∀ n ω, ∑ t ∈ Finset.Ico k0 (2 * kn n), stepExp t (fun ω' => (D_sa ⟨.s, j⟩ t ω') ^ 2) ω ≤
      ((4 / 3 : ℝ) * (2 * c_sub_max / (1 - theta))) * ((kn n : ℝ) ^ (1 - theta)) := by
    intro n ω
    have hpw : ∀ t ∈ Finset.Ico k0 (2 * kn n),
        stepExp t (fun ω' => (D_sa ⟨.s, j⟩ t ω') ^ 2) ω ≤ (2 * c_sub_max) * (t : ℝ) ^ (-theta) := by
      intro t ht
      refine le_trans (hDsq t ω) ?_
      split_ifs with hcond
      · exact (wait_pHit_bounds (Finset.mem_Ico.mp ht).1 (allInv_of_lt_tau (Finset.mem_Ico.mp ht).1 hcond.1).1 hcond.2).2.1 j hj
      · exact mul_nonneg (by linarith [c_sub_max_bounds]) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    calc
      _ ≤ ∑ t ∈ Finset.Ico k0 (2 * kn n), (2 * c_sub_max) * (t : ℝ) ^ (-theta) := Finset.sum_le_sum hpw
      _ = (2 * c_sub_max) * ∑ t ∈ Finset.Ico k0 (2 * kn n), (t : ℝ) ^ (-theta) := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * c_sub_max) * (((2 * kn n : ℕ) : ℝ) ^ (1 - theta) / (1 - theta)) :=
            mul_le_mul_of_nonneg_left (sum_rpow_neg_theta_le k0_pos) (by linarith [c_sub_max_bounds])
      _ = (2 * c_sub_max / (1 - theta)) * ((2 * kn n : ℕ) : ℝ) ^ (1 - theta) := by ring
      _ ≤ (2 * c_sub_max / (1 - theta)) * ((4 / 3 : ℝ) * ((kn n : ℝ) ^ (1 - theta))) :=
            mul_le_mul_of_nonneg_left (two_kn_rpow_le n)
              (div_nonneg (by linarith [c_sub_max_bounds]) (by norm_num [theta]))
      _ = ((4 / 3 : ℝ) * (2 * c_sub_max / (1 - theta))) * ((kn n : ℝ) ^ (1 - theta)) := by ring
  have hu_pos : 0 < (1 / 10 : ℝ) * c_sub_plus := by linarith [c_sub_plus_bounds]
  have hv_pos : 0 < (4 / 3 : ℝ) * (2 * c_sub_max / (1 - theta)) :=
    mul_pos (by norm_num) (div_pos (by linarith [c_sub_max_bounds]) (by norm_num [theta]))
  have h1000 : 1000 ≤ (((1 / 10 : ℝ) * c_sub_plus) ^ 2 /
      (2 * ((4 / 3 : ℝ) * (2 * c_sub_max / (1 - theta)) + 1 * ((1 / 10 : ℝ) * c_sub_plus) / 3))) *
      (k0 : ℝ) ^ (1 - theta) := by
    rw [k0_rpow_one_sub_theta]
    have hsp := c_sub_plus_bounds; have hsm := c_sub_max_bounds
    have hth : 1 - theta = 2 / 5 := by norm_num [theta]
    rw [hth]
    have hden_pos : 0 < 2 * ((4 / 3 : ℝ) * (2 * c_sub_max / (2 / 5)) + 1 * ((1 / 10 : ℝ) * c_sub_plus) / 3) := by linarith
    have hden_le : 2 * ((4 / 3 : ℝ) * (2 * c_sub_max / (2 / 5)) + 1 * ((1 / 10 : ℝ) * c_sub_plus) / 3) ≤ 1 := by linarith
    have hdiv : (1 / 100 : ℝ) ≤ ((1 / 10 : ℝ) * c_sub_plus) ^ 2 /
        (2 * ((4 / 3 : ℝ) * (2 * c_sub_max / (2 / 5)) + 1 * ((1 / 10 : ℝ) * c_sub_plus) / 3)) := by
      rw [div_le_div_iff₀ (by norm_num) hden_pos]; nlinarith
    have hbig : (1000 : ℝ) ≤ (1 / 100 : ℝ) * (10 : ℝ) ^ 22 := by norm_num
    nlinarith
  exact dyadic_martingale_tail (by norm_num) (by norm_num [theta]) hu_pos hv_pos
    hDm hD_dep hDb hD0 hV h1000

-- Good dyadic martingale event G_mart
def G_mart : Set Ω :=
  {ω : Ω | ∀ n : ℕ, ∀ k ∈ Finset.Icc (kn n) (2 * kn n),
    |∑ t ∈ Finset.Ico k0 k, D_H t ω| ≤ (3 / 10 : ℝ) * C_wait * ((kn n : ℝ) ^ (1 - theta)) ∧
    |∑ t ∈ Finset.Ico k0 k, D_se t ω| ≤ (4 / 10 : ℝ) * (K_sub : ℝ) * C_cr * ((kn n : ℝ) ^ (1 - theta)) ∧
    |∑ t ∈ Finset.Ico k0 k, D_X t ω| ≤ (1 / 10 : ℝ) * C_X * ((kn n : ℝ) ^ (1 - theta)) ∧
    |∑ t ∈ Finset.Ico k0 k, D_sa ⟨.s, 0⟩ t ω| ≤ (2 / 100 : ℝ) * mu_s * (kn n : ℝ) ∧
    |∑ t ∈ Finset.Ico k0 k, D_sa ⟨.g, 1⟩ t ω| ≤ (2 / 100 : ℝ) * h_sg * (kn n : ℝ) ∧
    |∑ t ∈ Finset.Ico k0 k, D_sa ⟨.g, 0⟩ t ω| ≤ (1 / 10 : ℝ) * c_cyc_plus * ((kn n : ℝ) ^ (1 - theta)) ∧
    (∀ j ∈ subActions, |∑ t ∈ Finset.Ico k0 k, D_sa ⟨.s, j⟩ t ω| ≤
      (1 / 10 : ℝ) * c_sub_plus * ((kn n : ℝ) ^ (1 - theta)))}

-- Lemma 9: Union bound over all 26 stopped martingales
lemma lemma9_martingales :
    μ (E_init ∩ G_martᶜ) ≤ ENNReal.ofReal (1 / (10 : ℝ) ^ 100) * μ E_init := by
  let B_H := E_init ∩ {ω | ∃ n : ℕ, ∃ k ∈ Finset.Icc (kn n) (2 * kn n),
    (3 / 10 : ℝ) * C_wait * ((kn n : ℝ) ^ (1 - theta)) < |∑ t ∈ Finset.Ico k0 k, D_H t ω|}
  let B_se := E_init ∩ {ω | ∃ n : ℕ, ∃ k ∈ Finset.Icc (kn n) (2 * kn n),
    (4 / 10 : ℝ) * (K_sub : ℝ) * C_cr * ((kn n : ℝ) ^ (1 - theta)) < |∑ t ∈ Finset.Ico k0 k, D_se t ω|}
  let B_X := E_init ∩ {ω | ∃ n : ℕ, ∃ k ∈ Finset.Icc (kn n) (2 * kn n),
    (1 / 10 : ℝ) * C_X * ((kn n : ℝ) ^ (1 - theta)) < |∑ t ∈ Finset.Ico k0 k, D_X t ω|}
  let B_s0 := E_init ∩ {ω | ∃ n : ℕ, ∃ k ∈ Finset.Icc (kn n) (2 * kn n),
    (2 / 100 : ℝ) * mu_s * ((kn n : ℝ) ^ (1 : ℝ)) < |∑ t ∈ Finset.Ico k0 k, D_sa ⟨.s, 0⟩ t ω|}
  let B_g1 := E_init ∩ {ω | ∃ n : ℕ, ∃ k ∈ Finset.Icc (kn n) (2 * kn n),
    (2 / 100 : ℝ) * h_sg * ((kn n : ℝ) ^ (1 : ℝ)) < |∑ t ∈ Finset.Ico k0 k, D_sa ⟨.g, 1⟩ t ω|}
  let B_g0 := E_init ∩ {ω | ∃ n : ℕ, ∃ k ∈ Finset.Icc (kn n) (2 * kn n),
    (1 / 10 : ℝ) * c_cyc_plus * ((kn n : ℝ) ^ (1 - theta)) < |∑ t ∈ Finset.Ico k0 k, D_sa ⟨.g, 0⟩ t ω|}
  let B_sj : Action .s → Set Ω := fun j => E_init ∩ {ω | ∃ n : ℕ, ∃ k ∈ Finset.Icc (kn n) (2 * kn n),
    (1 / 10 : ℝ) * c_sub_plus * ((kn n : ℝ) ^ (1 - theta)) < |∑ t ∈ Finset.Ico k0 k, D_sa ⟨.s, j⟩ t ω|}
  have hsub : E_init ∩ G_martᶜ ⊆
      B_H ∪ (B_se ∪ (B_X ∪ (B_s0 ∪ (B_g1 ∪ (B_g0 ∪ ⋃ j ∈ subActions, B_sj j))))) := by
    rintro ω ⟨hE, hnot⟩
    simp only [Set.mem_compl_iff, G_mart, Set.mem_setOf_eq, not_forall, not_and] at hnot
    rcases hnot with ⟨n, k, hk, hfail⟩
    by_cases h1 : |∑ t ∈ Finset.Ico k0 k, D_H t ω| ≤ (3 / 10 : ℝ) * C_wait * ((kn n : ℝ) ^ (1 - theta))
    · by_cases h2 : |∑ t ∈ Finset.Ico k0 k, D_se t ω| ≤ (4 / 10 : ℝ) * (K_sub : ℝ) * C_cr * ((kn n : ℝ) ^ (1 - theta))
      · by_cases h3 : |∑ t ∈ Finset.Ico k0 k, D_X t ω| ≤ (1 / 10 : ℝ) * C_X * ((kn n : ℝ) ^ (1 - theta))
        · by_cases h4 : |∑ t ∈ Finset.Ico k0 k, D_sa ⟨.s, 0⟩ t ω| ≤ (2 / 100 : ℝ) * mu_s * (kn n : ℝ)
          · by_cases h5 : |∑ t ∈ Finset.Ico k0 k, D_sa ⟨.g, 1⟩ t ω| ≤ (2 / 100 : ℝ) * h_sg * (kn n : ℝ)
            · by_cases h6 : |∑ t ∈ Finset.Ico k0 k, D_sa ⟨.g, 0⟩ t ω| ≤ (1 / 10 : ℝ) * c_cyc_plus * ((kn n : ℝ) ^ (1 - theta))
              · right; right; right; right; right; right
                have h7 := hfail h1 h2 h3 h4 h5 h6
                push_neg at h7
                rcases h7 with ⟨j, hj, hlt⟩
                exact Set.mem_biUnion hj ⟨hE, n, k, hk, hlt⟩
              · right; right; right; right; right; left; exact ⟨hE, n, k, hk, lt_of_not_ge h6⟩
            · right; right; right; right; left; exact ⟨hE, n, k, hk, by simpa [Real.rpow_one] using lt_of_not_ge h5⟩
          · right; right; right; left; exact ⟨hE, n, k, hk, by simpa [Real.rpow_one] using lt_of_not_ge h4⟩
        · right; right; left; exact ⟨hE, n, k, hk, lt_of_not_ge h3⟩
      · right; left; exact ⟨hE, n, k, hk, lt_of_not_ge h2⟩
    · left; exact ⟨hE, n, k, hk, lt_of_not_ge h1⟩
  let eps110 := ENNReal.ofReal (1 / (10 : ℝ) ^ 110) * μ E_init
  have hB1 : μ B_H ≤ eps110 := tail_D_H
  have hB2 : μ B_se ≤ eps110 := tail_D_se
  have hB3 : μ B_X ≤ eps110 := tail_D_X
  have hB4 : μ B_s0 ≤ eps110 := tail_D_linear ⟨.s, 0⟩ mu_s (by norm_num [mu_s]) (by norm_num [mu_s])
  have hB5 : μ B_g1 ≤ eps110 := tail_D_linear ⟨.g, 1⟩ h_sg (by norm_num [h_sg, mu_s, mu_g]) (by norm_num [h_sg, mu_s, mu_g])
  have hB6 : μ B_g0 ≤ eps110 := tail_D_g0
  have hB7 : μ (⋃ j ∈ subActions, B_sj j) ≤ (20 : ℝ≥0∞) * eps110 := by
    calc μ (⋃ j ∈ subActions, B_sj j)
        ≤ ∑ j ∈ subActions, μ (B_sj j) := measure_biUnion_finset_le (μ := μ) _ _
      _ ≤ ∑ _j ∈ subActions, eps110 := Finset.sum_le_sum fun j hj => tail_D_sj hj
      _ = (20 : ℝ≥0∞) * eps110 := by rw [Finset.sum_const, card_subActions, K_sub, nsmul_eq_mul]; norm_num
  have hsum26 : μ (E_init ∩ G_martᶜ) ≤ (26 : ℝ≥0∞) * eps110 := by
    have hu := le_trans (measure_mono hsub) (measure_union_le (μ := μ) _ _)
    have hu2 := measure_union_le (μ := μ) B_se (B_X ∪ (B_s0 ∪ (B_g1 ∪ (B_g0 ∪ ⋃ j ∈ subActions, B_sj j))))
    have hu3 := measure_union_le (μ := μ) B_X (B_s0 ∪ (B_g1 ∪ (B_g0 ∪ ⋃ j ∈ subActions, B_sj j)))
    have hu4 := measure_union_le (μ := μ) B_s0 (B_g1 ∪ (B_g0 ∪ ⋃ j ∈ subActions, B_sj j))
    have hu5 := measure_union_le (μ := μ) B_g1 (B_g0 ∪ ⋃ j ∈ subActions, B_sj j)
    have hu6 := measure_union_le (μ := μ) B_g0 (⋃ j ∈ subActions, B_sj j)
    have hcomb : μ (E_init ∩ G_martᶜ) ≤
        eps110 + (eps110 + (eps110 + (eps110 + (eps110 + (eps110 + (20 : ℝ≥0∞) * eps110))))) :=
      le_trans hu (add_le_add hB1 (le_trans hu2 (add_le_add hB2 (le_trans hu3 (add_le_add hB3
        (le_trans hu4 (add_le_add hB4 (le_trans hu5 (add_le_add hB5 (le_trans hu6 (add_le_add hB6 hB7)))))))))))
    have heq26 : eps110 + (eps110 + (eps110 + (eps110 + (eps110 + (eps110 + (20 : ℝ≥0∞) * eps110))))) =
        (26 : ℝ≥0∞) * eps110 := by
      have h26 : (26 : ℝ≥0∞) = 1 + (1 + (1 + (1 + (1 + (1 + 20))))) := by norm_num
      rw [h26]; ring
    rwa [heq26] at hcomb
  refine le_trans hsum26 ?_
  dsimp only [eps110]
  rw [← mul_assoc]
  refine mul_le_mul_right' ?_ _
  rw [show (26 : ℝ≥0∞) = ENNReal.ofReal (26 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

-- Section 8.3: Lemma 10 (Positive-Probability Reachability: 0 < μ E_init)

def m_s_init : ℕ := 10 ^ 51
def m_g_init : ℕ := 9999 * m_s_init

lemma k0_eq_10000_ms : k0 = 10000 * m_s_init := by
  unfold k0 m_s_init
  rw [show (55 : ℕ) = 4 + 51 by rfl, pow_add]
  rfl

lemma ms_init_ge_100 : 100 ≤ m_s_init := by
  unfold m_s_init
  calc (100 : ℕ) = 10 ^ 2 := by rfl
    _ ≤ 10 ^ 51 := Nat.pow_le_pow_right (by decide) (by decide)

lemma ms_init_cast : (m_s_init : ℝ) = mu_s * (k0 : ℝ) := by
  rw [k0_eq_10000_ms]; push_cast; unfold mu_s; ring

lemma mg_init_cast : (m_g_init : ℝ) = h_sg * (k0 : ℝ) := by
  rw [k0_eq_10000_ms]; unfold m_g_init; push_cast; unfold h_sg mu_s mu_g; ring

-- Unconditional lower bound on exploration rate for all t < k0
lemma N_alg_le_step (t : ℕ) (ω : Ω) (p : SA) : N_alg t ω p ≤ t := by
  induction t with
  | zero => simp [N_alg, algState]
  | succ k ih =>
    have hstep := N_alg_succ k ω p
    have hle1 : (if visited (param_alg k ω) (ω k) p then 1 else 0) ≤ 1 := by
      split_ifs <;> decide
    omega

lemma N_state_le_21_mul (t : ℕ) (ω : Ω) (x : State) : N_state t ω x ≤ 21 * t := by
  unfold N_state stateCount
  calc ∑ a : Action x, N_alg t ω ⟨x, a⟩
      ≤ ∑ _a : Action x, t := Finset.sum_le_sum fun a _ => N_alg_le_step t ω ⟨x, a⟩
    _ = Fintype.card (Action x) * t := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ 21 * t := Nat.mul_le_mul_right t (by cases x <;> decide)

def eps_floor : ℝ := (1 + (21 * k0 : ℝ)) ^ (-theta)

lemma eps_floor_pos : 0 < eps_floor := by
  unfold eps_floor
  exact Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (by positivity)) _

lemma eps_floor_le_one : eps_floor ≤ 1 := by
  unfold eps_floor
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [show (0 : ℝ) ≤ 21 * (k0 : ℝ) by positivity]) (by norm_num [theta])

lemma eps_floor_le_paramEps {t : ℕ} (ht : t ≤ k0) (ω : Ω) (x : State) :
    eps_floor ≤ paramEps (param_alg t ω) x := by
  cases x with
  | perp => simpa [paramEps] using eps_floor_le_one
  | s =>
    change eps_floor ≤ epsOfCount (N_state t ω .s)
    unfold eps_floor epsOfCount
    have hle : N_state t ω .s ≤ 21 * k0 := le_trans (N_state_le_21_mul t ω .s) (Nat.mul_le_mul_left 21 ht)
    have hleR : 1 + (N_state t ω .s : ℝ) ≤ 1 + (21 * k0 : ℝ) := by
      have : (N_state t ω .s : ℝ) ≤ (21 * k0 : ℝ) := by exact_mod_cast hle
      linarith
    have hpos1 : (0 : ℝ) < 1 + (N_state t ω .s : ℝ) := add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg _)
    have hpos2 : (0 : ℝ) < 1 + (21 * k0 : ℝ) := add_pos_of_pos_of_nonneg zero_lt_one (by positivity)
    rw [Real.rpow_neg (le_of_lt hpos2), Real.rpow_neg (le_of_lt hpos1)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hpos1 _)
      (Real.rpow_le_rpow (le_of_lt hpos1) hleR (by norm_num [theta]))
  | g =>
    change eps_floor ≤ epsOfCount (N_state t ω .g)
    unfold eps_floor epsOfCount
    have hle : N_state t ω .g ≤ 21 * k0 := le_trans (N_state_le_21_mul t ω .g) (Nat.mul_le_mul_left 21 ht)
    have hleR : 1 + (N_state t ω .g : ℝ) ≤ 1 + (21 * k0 : ℝ) := by
      have : (N_state t ω .g : ℝ) ≤ (21 * k0 : ℝ) := by exact_mod_cast hle
      linarith
    have hpos1 : (0 : ℝ) < 1 + (N_state t ω .g : ℝ) := add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg _)
    have hpos2 : (0 : ℝ) < 1 + (21 * k0 : ℝ) := add_pos_of_pos_of_nonneg zero_lt_one (by positivity)
    rw [Real.rpow_neg (le_of_lt hpos2), Real.rpow_neg (le_of_lt hpos1)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hpos1 _)
      (Real.rpow_le_rpow (le_of_lt hpos1) hleR (by norm_num [theta]))

-- Helper: cylinder event on EpSpace from a finite list of (slot, set) constraints
private def slotEvent (S : Finset Slot) (F : Slot → Set unitInterval) : Set EpSpace :=
  (S : Set Slot).pi F

private lemma measurableSet_slotEvent {S : Finset Slot} {F : Slot → Set unitInterval}
    (hF : ∀ s ∈ S, MeasurableSet (F s)) : MeasurableSet (slotEvent S F) :=
  MeasurableSet.pi (Finset.countable_toSet S) hF

private lemma μEp_slotEvent_pos {S : Finset Slot} {F : Slot → Set unitInterval}
    (hFm : ∀ s ∈ S, MeasurableSet (F s)) (hFp : ∀ s ∈ S, 0 < μUnit (F s)) :
    0 < μEp (slotEvent S F) := by
  unfold μEp slotEvent
  rw [Measure.infinitePi_pi _ hFm, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro s hs
  exact (pos_iff_ne_zero.mp (hFp s hs))

-- Unit-interval primitive events with strictly positive μUnit measure
private def U_init (x : State) : Set unitInterval := {u | initState u = x}
private def U_exp : Set unitInterval := {u | (u : ℝ) < eps_floor}
private def U_act : (x : State) → Action x → Set unitInterval
  | .s, a => {u | pickUnif Finset.univ Finset.univ_nonempty u = a}
  | .g, a => {u | pickUnif Finset.univ Finset.univ_nonempty u = a}
  | .perp, _ => Set.univ
private def U_crash : Set unitInterval := {u | qProb ≤ (u : ℝ)}

private lemma U_init_meas_pos (x : State) : MeasurableSet (U_init x) ∧ 0 < μUnit (U_init x) := by
  refine ⟨measurable_initState (MeasurableSet.singleton x), ?_⟩
  unfold U_init; rw [μUnit_initState]
  exact ENNReal.ofReal_pos.mpr (by cases x <;> norm_num [mu0, mu_s, mu_g, mu_perp])

private lemma U_exp_meas_pos : MeasurableSet U_exp ∧ 0 < μUnit U_exp := by
  refine ⟨measurableSet_lt measurable_subtype_coe measurable_const, ?_⟩
  unfold U_exp
  rw [μUnit_Iio eps_floor_le_one]
  exact ENNReal.ofReal_pos.mpr eps_floor_pos

private lemma U_act_meas_pos (x : State) (a : Action x) :
    MeasurableSet (U_act x a) ∧ 0 < μUnit (U_act x a) := by
  cases x with
  | s =>
    refine ⟨measurable_pickUnif Finset.univ Finset.univ_nonempty (MeasurableSet.singleton a), ?_⟩
    unfold U_act; rw [μUnit_pickUnif, if_pos (Finset.mem_univ a)]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  | g =>
    refine ⟨measurable_pickUnif Finset.univ Finset.univ_nonempty (MeasurableSet.singleton a), ?_⟩
    unfold U_act; rw [μUnit_pickUnif, if_pos (Finset.mem_univ a)]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  | perp =>
    refine ⟨MeasurableSet.univ, ?_⟩
    unfold U_act; rw [measure_univ]; exact zero_lt_one

private lemma U_crash_meas_pos : MeasurableSet U_crash ∧ 0 < μUnit U_crash := by
  refine ⟨measurableSet_le measurable_const measurable_subtype_coe, ?_⟩
  unfold U_crash; rw [μUnit_Ici (by norm_num [qProb])]
  exact ENNReal.ofReal_pos.mpr (by norm_num [qProb])

private lemma stepAction_of_U_exp_act {θ : PolicyParam} {x : State} {a : Action x}
    (heps : eps_floor ≤ paramEps θ x) {u0 u1 : unitInterval}
    (h0 : u0 ∈ U_exp) (h1 : u1 ∈ U_act x a) :
    stepAction θ x u0 u1 = a := by
  have hlt : (u0 : ℝ) < paramEps θ x := lt_of_lt_of_le h0 heps
  have hexp : stepExplore θ x u0 = true := by unfold stepExplore; exact decide_eq_true hlt
  cases x with
  | s => simp only [stepAction, hexp, ↓reduceIte]; exact h1
  | g => simp only [stepAction, hexp, ↓reduceIte]; exact h1
  | perp => fin_cases a; rfl

-- The 6 forced-rollout episode cylinders
private def cyl_g1 : Set EpSpace :=
  slotEvent {none, some (0, 0), some (0, 1)} (fun s =>
    if s = none then U_init .g
    else if s = some (0, 0) then U_exp
    else if s = some (0, 1) then U_act .g 1
    else Set.univ)

private def cyl_g0_s1 : Set EpSpace :=
  slotEvent {none, some (0, 0), some (0, 1), some (1, 0), some (1, 1), some (1, 2)} (fun s =>
    if s = none then U_init .g
    else if s = some (0, 0) then U_exp
    else if s = some (0, 1) then U_act .g 0
    else if s = some (1, 0) then U_exp
    else if s = some (1, 1) then U_act .s 1
    else if s = some (1, 2) then U_crash
    else Set.univ)

private def cyl_sj (j : Action .s) : Set EpSpace :=
  slotEvent {none, some (0, 0), some (0, 1), some (0, 2)} (fun s =>
    if s = none then U_init .s
    else if s = some (0, 0) then U_exp
    else if s = some (0, 1) then U_act .s j
    else if s = some (0, 2) then U_crash
    else Set.univ)

private def cyl_s0_g0_s0_g1 : Set EpSpace :=
  slotEvent {none, some (0, 0), some (0, 1), some (1, 0), some (1, 1),
      some (2, 0), some (2, 1), some (3, 0), some (3, 1)} (fun s =>
    if s = none then U_init .s
    else if s = some (0, 0) then U_exp
    else if s = some (0, 1) then U_act .s 0
    else if s = some (1, 0) then U_exp
    else if s = some (1, 1) then U_act .g 0
    else if s = some (2, 0) then U_exp
    else if s = some (2, 1) then U_act .s 0
    else if s = some (3, 0) then U_exp
    else if s = some (3, 1) then U_act .g 1
    else Set.univ)

private def cyl_s0_g1 : Set EpSpace :=
  slotEvent {none, some (0, 0), some (0, 1), some (1, 0), some (1, 1)} (fun s =>
    if s = none then U_init .s
    else if s = some (0, 0) then U_exp
    else if s = some (0, 1) then U_act .s 0
    else if s = some (1, 0) then U_exp
    else if s = some (1, 1) then U_act .g 1
    else Set.univ)

private def cyl_perp : Set EpSpace :=
  slotEvent {none} (fun s => if s = none then U_init .perp else Set.univ)

-- Measurability and positive μEp-measure of all 6 cylinders
private lemma slotEvent_meas_pos {S : Finset Slot} {F : Slot → Set unitInterval}
    (hF : ∀ s ∈ S, MeasurableSet (F s) ∧ 0 < μUnit (F s)) :
    MeasurableSet (slotEvent S F) ∧ 0 < μEp (slotEvent S F) :=
  ⟨measurableSet_slotEvent fun s hs => (hF s hs).1,
    μEp_slotEvent_pos (fun s hs => (hF s hs).1) (fun s hs => (hF s hs).2)⟩

private lemma cyl_g1_meas_pos : MeasurableSet cyl_g1 ∧ 0 < μEp cyl_g1 := by
  refine slotEvent_meas_pos fun s hs => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · simpa using U_init_meas_pos .g
  · simpa using U_exp_meas_pos
  · simpa using U_act_meas_pos .g 1

private lemma cyl_g0_s1_meas_pos : MeasurableSet cyl_g0_s1 ∧ 0 < μEp cyl_g0_s1 := by
  refine slotEvent_meas_pos fun s hs => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using U_init_meas_pos .g
  · simpa using U_exp_meas_pos
  · simpa using U_act_meas_pos .g 0
  · simpa using U_exp_meas_pos
  · simpa using U_act_meas_pos .s 1
  · simpa using U_crash_meas_pos

private lemma cyl_sj_meas_pos (j : Action .s) : MeasurableSet (cyl_sj j) ∧ 0 < μEp (cyl_sj j) := by
  refine slotEvent_meas_pos fun s hs => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · simpa using U_init_meas_pos .s
  · simpa using U_exp_meas_pos
  · simpa using U_act_meas_pos .s j
  · simpa using U_crash_meas_pos

private lemma cyl_s0_g0_s0_g1_meas_pos :
    MeasurableSet cyl_s0_g0_s0_g1 ∧ 0 < μEp cyl_s0_g0_s0_g1 := by
  refine slotEvent_meas_pos fun s hs => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using U_init_meas_pos .s
  · simpa using U_exp_meas_pos
  · simpa using U_act_meas_pos .s 0
  · simpa using U_exp_meas_pos
  · simpa using U_act_meas_pos .g 0
  · simpa using U_exp_meas_pos
  · simpa using U_act_meas_pos .s 0
  · simpa using U_exp_meas_pos
  · simpa using U_act_meas_pos .g 1

private lemma cyl_s0_g1_meas_pos : MeasurableSet cyl_s0_g1 ∧ 0 < μEp cyl_s0_g1 := by
  refine slotEvent_meas_pos fun s hs => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · simpa using U_init_meas_pos .s
  · simpa using U_exp_meas_pos
  · simpa using U_act_meas_pos .s 0
  · simpa using U_exp_meas_pos
  · simpa using U_act_meas_pos .g 1

private lemma cyl_perp_meas_pos : MeasurableSet cyl_perp ∧ 0 < μEp cyl_perp := by
  refine slotEvent_meas_pos fun s hs => ?_
  rw [Finset.mem_singleton.mp hs]; simpa using U_init_meas_pos .perp

-- Exact rollout trajectories & first-visit returns on the 6 cylinders
private lemma rollout_of_cyl_g1 {θ : PolicyParam} {e : EpSpace}
    (hg : eps_floor ≤ paramEps θ .g) (he : e ∈ cyl_g1) :
    rolloutSA θ e 0 = ⟨.g, 1⟩ ∧ (∀ m ≥ 1, rolloutState θ e m = .perp) := by
  have h0 : initState (e none) = .g := by simpa using he none (by simp)
  have h00 : e (some (0, 0)) ∈ U_exp := by simpa using he (some (0, 0)) (by simp)
  have h01 : e (some (0, 1)) ∈ U_act .g 1 := by simpa using he (some (0, 1)) (by simp)
  have hSA0 : rolloutSA θ e 0 = ⟨.g, 1⟩ := by
    rw [rolloutSA_eq_mk]
    have hgen : ∀ (x : State), x = .g →
        (⟨x, stepAction θ x (e (some (0, 0))) (e (some (0, 1)))⟩ : SA) = ⟨.g, 1⟩ := by
      rintro _ rfl; exact congrArg (Sigma.mk State.g) (stepAction_of_U_exp_act hg h00 h01)
    exact hgen (rolloutState θ e 0) h0
  have hS1 : rolloutState θ e 1 = .perp := by rw [rolloutState_succ_of_SA θ e hSA0]; rfl
  exact ⟨hSA0, fun m hm => rolloutState_perp_of_ge θ e hS1 hm⟩

private lemma rollout_of_cyl_g0_s1 {θ : PolicyParam} {e : EpSpace}
    (hs : eps_floor ≤ paramEps θ .s) (hg : eps_floor ≤ paramEps θ .g) (he : e ∈ cyl_g0_s1) :
    rolloutSA θ e 0 = ⟨.g, 0⟩ ∧ rolloutSA θ e 1 = ⟨.s, 1⟩ ∧
    (∀ m ≥ 2, rolloutState θ e m = .perp) ∧
    (firstVisitReturn θ e ⟨.g, 0⟩ - r_e ∈ Set.Icc (-387 / 10 : ℝ) (-386 / 10)) ∧
    (firstVisitReturn θ e ⟨.s, 1⟩ - q_s_star ∈ Set.Icc (-40 : ℝ) (-39)) := by
  have h0 : initState (e none) = .g := by simpa using he none (by simp)
  have h00 : e (some (0, 0)) ∈ U_exp := by simpa using he (some (0, 0)) (by simp)
  have h01 : e (some (0, 1)) ∈ U_act .g 0 := by simpa using he (some (0, 1)) (by simp)
  have h10 : e (some (1, 0)) ∈ U_exp := by simpa using he (some (1, 0)) (by simp)
  have h11 : e (some (1, 1)) ∈ U_act .s 1 := by simpa using he (some (1, 1)) (by simp)
  have h12 : qProb ≤ (e (some (1, 2)) : ℝ) := by simpa [U_crash] using he (some (1, 2)) (by simp)
  have hSA0 : rolloutSA θ e 0 = ⟨.g, 0⟩ := by
    rw [rolloutSA_eq_mk]
    have hgen : ∀ (x : State), x = .g →
        (⟨x, stepAction θ x (e (some (0, 0))) (e (some (0, 1)))⟩ : SA) = ⟨.g, 0⟩ := by
      rintro _ rfl; exact congrArg (Sigma.mk State.g) (stepAction_of_U_exp_act hg h00 h01)
    exact hgen (rolloutState θ e 0) h0
  have hS1 : rolloutState θ e 1 = .s := by rw [rolloutState_succ_of_SA θ e hSA0]; rfl
  have hSA1 : rolloutSA θ e 1 = ⟨.s, 1⟩ := by
    rw [rolloutSA_eq_mk]
    have hgen : ∀ (x : State), x = .s →
        (⟨x, stepAction θ x (e (some (1, 0))) (e (some (1, 1)))⟩ : SA) = ⟨.s, 1⟩ := by
      rintro _ rfl; exact congrArg (Sigma.mk State.s) (stepAction_of_U_exp_act hs h10 h11)
    exact hgen (rolloutState θ e 1) hS1
  have hS2 : rolloutState θ e 2 = .perp := by
    rw [rolloutState_succ_of_SA θ e hSA1]
    simp [stepNext, not_lt_of_ge h12]
  have hR2 : rolloutReturn θ e 2 = 0 := rolloutReturn_of_perp θ e hS2
  have hR1 : rolloutReturn θ e 1 = r_0 + unitNoise (e (some (1, 3))) := by
    rw [rolloutReturn_step_eq, hR2, mul_zero, add_zero, rolloutReward_of_SA θ e hSA1]
    simp [realizedReward]
  have hR0 : rolloutReturn θ e 0 = r_g + unitNoise (e (some (0, 3))) + gamma * (r_0 + unitNoise (e (some (1, 3)))) := by
    rw [rolloutReturn_step_eq, hR1, rolloutReward_of_SA θ e hSA0]
    simp [realizedReward]
  have hG0 : firstVisitReturn θ e ⟨.g, 0⟩ = rolloutReturn θ e 0 :=
    firstVisitReturn_of_first θ e ⟨.g, 0⟩ 0 hSA0 (fun k hk => by omega)
  have hG1 : firstVisitReturn θ e ⟨.s, 1⟩ = rolloutReturn θ e 1 :=
    firstVisitReturn_of_first θ e ⟨.s, 1⟩ 1 hSA1 (fun k hk => by
      have : k = 0 := by omega
      subst this; rw [hSA0]; decide)
  have hn0 := abs_le.mp (abs_unitNoise_le_eta (e (some (0, 3))))
  have hn1 := abs_le.mp (abs_unitNoise_le_eta (e (some (1, 3))))
  refine ⟨hSA0, hSA1, fun m hm => rolloutState_perp_of_ge θ e hS2 hm, ?_, ?_⟩
  · rw [hG0, hR0]
    constructor <;> (unfold r_g r_0 r_e gamma eta at *; linarith)
  · rw [hG1, hR1, q_s_star_val]
    constructor <;> (unfold r_0 eta at *; linarith)

private lemma rollout_of_cyl_sj {θ : PolicyParam} {e : EpSpace} {j : Action .s} (hj : j ≠ 0)
    (hs : eps_floor ≤ paramEps θ .s) (he : e ∈ cyl_sj j) :
    rolloutSA θ e 0 = ⟨.s, j⟩ ∧ (∀ m ≥ 1, rolloutState θ e m = .perp) ∧
    (firstVisitReturn θ e ⟨.s, j⟩ - q_s_star ∈ Set.Icc (-40 : ℝ) (-39)) := by
  have h0 : initState (e none) = .s := by simpa using he none (by simp)
  have h00 : e (some (0, 0)) ∈ U_exp := by simpa using he (some (0, 0)) (by simp)
  have h01 : e (some (0, 1)) ∈ U_act .s j := by simpa using he (some (0, 1)) (by simp)
  have h02 : qProb ≤ (e (some (0, 2)) : ℝ) := by simpa [U_crash] using he (some (0, 2)) (by simp)
  have hSA0 : rolloutSA θ e 0 = ⟨.s, j⟩ := by
    rw [rolloutSA_eq_mk]
    have hgen : ∀ (x : State), x = .s →
        (⟨x, stepAction θ x (e (some (0, 0))) (e (some (0, 1)))⟩ : SA) = ⟨.s, j⟩ := by
      rintro _ rfl; exact congrArg (Sigma.mk State.s) (stepAction_of_U_exp_act hs h00 h01)
    exact hgen (rolloutState θ e 0) h0
  have hS1 : rolloutState θ e 1 = .perp := by
    rw [rolloutState_succ_of_SA θ e hSA0]
    simp [stepNext, hj, not_lt_of_ge h02]
  have hR1 : rolloutReturn θ e 1 = 0 := rolloutReturn_of_perp θ e hS1
  have hR0 : rolloutReturn θ e 0 = r_0 + unitNoise (e (some (0, 3))) := by
    rw [rolloutReturn_step_eq, hR1, mul_zero, add_zero, rolloutReward_of_SA θ e hSA0]
    simp [realizedReward, hj]
  have hGj : firstVisitReturn θ e ⟨.s, j⟩ = rolloutReturn θ e 0 :=
    firstVisitReturn_of_first θ e ⟨.s, j⟩ 0 hSA0 (fun k hk => by omega)
  have hn0 := abs_le.mp (abs_unitNoise_le_eta (e (some (0, 3))))
  refine ⟨hSA0, fun m hm => rolloutState_perp_of_ge θ e hS1 hm, ?_⟩
  rw [hGj, hR0, q_s_star_val]
  constructor <;> (unfold r_0 eta at *; linarith)

private lemma rollout_of_cyl_s0_g0_s0_g1 {θ : PolicyParam} {e : EpSpace}
    (hs : eps_floor ≤ paramEps θ .s) (hg : eps_floor ≤ paramEps θ .g) (he : e ∈ cyl_s0_g0_s0_g1) :
    rolloutSA θ e 0 = ⟨.s, 0⟩ ∧ rolloutSA θ e 1 = ⟨.g, 0⟩ ∧
    rolloutSA θ e 2 = ⟨.s, 0⟩ ∧ rolloutSA θ e 3 = ⟨.g, 1⟩ ∧
    (∀ m ≥ 4, rolloutState θ e m = .perp) ∧
    (0 < firstVisitReturn θ e ⟨.s, 0⟩ - q_s_star ∧ firstVisitReturn θ e ⟨.s, 0⟩ - q_s_star ≤ 1) ∧
    (firstVisitReturn θ e ⟨.g, 0⟩ - r_e ∈ Set.Icc (8 / 10 : ℝ) (95 / 100)) := by
  have h0 : initState (e none) = .s := by simpa using he none (by simp)
  have h00 : e (some (0, 0)) ∈ U_exp := by simpa using he (some (0, 0)) (by simp)
  have h01 : e (some (0, 1)) ∈ U_act .s 0 := by simpa using he (some (0, 1)) (by simp)
  have h10 : e (some (1, 0)) ∈ U_exp := by simpa using he (some (1, 0)) (by simp)
  have h11 : e (some (1, 1)) ∈ U_act .g 0 := by simpa using he (some (1, 1)) (by simp)
  have h20 : e (some (2, 0)) ∈ U_exp := by simpa using he (some (2, 0)) (by simp)
  have h21 : e (some (2, 1)) ∈ U_act .s 0 := by simpa using he (some (2, 1)) (by simp)
  have h30 : e (some (3, 0)) ∈ U_exp := by simpa using he (some (3, 0)) (by simp)
  have h31 : e (some (3, 1)) ∈ U_act .g 1 := by simpa using he (some (3, 1)) (by simp)
  have hSA0 : rolloutSA θ e 0 = ⟨.s, 0⟩ := by
    rw [rolloutSA_eq_mk]
    have hgen : ∀ (x : State), x = .s →
        (⟨x, stepAction θ x (e (some (0, 0))) (e (some (0, 1)))⟩ : SA) = ⟨.s, 0⟩ := by
      rintro _ rfl; exact congrArg (Sigma.mk State.s) (stepAction_of_U_exp_act hs h00 h01)
    exact hgen (rolloutState θ e 0) h0
  have hS1 : rolloutState θ e 1 = .g := by rw [rolloutState_succ_of_SA θ e hSA0]; rfl
  have hSA1 : rolloutSA θ e 1 = ⟨.g, 0⟩ := by
    rw [rolloutSA_eq_mk]
    have hgen : ∀ (x : State), x = .g →
        (⟨x, stepAction θ x (e (some (1, 0))) (e (some (1, 1)))⟩ : SA) = ⟨.g, 0⟩ := by
      rintro _ rfl; exact congrArg (Sigma.mk State.g) (stepAction_of_U_exp_act hg h10 h11)
    exact hgen (rolloutState θ e 1) hS1
  have hS2 : rolloutState θ e 2 = .s := by rw [rolloutState_succ_of_SA θ e hSA1]; rfl
  have hSA2 : rolloutSA θ e 2 = ⟨.s, 0⟩ := by
    rw [rolloutSA_eq_mk]
    have hgen : ∀ (x : State), x = .s →
        (⟨x, stepAction θ x (e (some (2, 0))) (e (some (2, 1)))⟩ : SA) = ⟨.s, 0⟩ := by
      rintro _ rfl; exact congrArg (Sigma.mk State.s) (stepAction_of_U_exp_act hs h20 h21)
    exact hgen (rolloutState θ e 2) hS2
  have hS3 : rolloutState θ e 3 = .g := by rw [rolloutState_succ_of_SA θ e hSA2]; rfl
  have hSA3 : rolloutSA θ e 3 = ⟨.g, 1⟩ := by
    rw [rolloutSA_eq_mk]
    have hgen : ∀ (x : State), x = .g →
        (⟨x, stepAction θ x (e (some (3, 0))) (e (some (3, 1)))⟩ : SA) = ⟨.g, 1⟩ := by
      rintro _ rfl; exact congrArg (Sigma.mk State.g) (stepAction_of_U_exp_act hg h30 h31)
    exact hgen (rolloutState θ e 3) hS3
  have hS4 : rolloutState θ e 4 = .perp := by rw [rolloutState_succ_of_SA θ e hSA3]; rfl
  have hR4 : rolloutReturn θ e 4 = 0 := rolloutReturn_of_perp θ e hS4
  have hR3 : rolloutReturn θ e 3 = r_e := by
    rw [rolloutReturn_step_eq, hR4, mul_zero, add_zero, rolloutReward_of_SA θ e hSA3]; simp [realizedReward]
  have hR2 : rolloutReturn θ e 2 = gamma * r_e := by
    rw [rolloutReturn_step_eq, hR3, rolloutReward_of_SA θ e hSA2]; simp [realizedReward]
  have hR1 : rolloutReturn θ e 1 = r_g + unitNoise (e (some (1, 3))) + gamma * (gamma * r_e) := by
    rw [rolloutReturn_step_eq, hR2, rolloutReward_of_SA θ e hSA1]; simp [realizedReward]
  have hR0 : rolloutReturn θ e 0 = gamma * (r_g + unitNoise (e (some (1, 3))) + gamma * (gamma * r_e)) := by
    rw [rolloutReturn_step_eq, hR1, rolloutReward_of_SA θ e hSA0]; simp [realizedReward]
  have hGs0 : firstVisitReturn θ e ⟨.s, 0⟩ = rolloutReturn θ e 0 :=
    firstVisitReturn_of_first θ e ⟨.s, 0⟩ 0 hSA0 (fun k hk => by omega)
  have hGg0 : firstVisitReturn θ e ⟨.g, 0⟩ = rolloutReturn θ e 1 :=
    firstVisitReturn_of_first θ e ⟨.g, 0⟩ 1 hSA1 (fun k hk => by
      obtain rfl : k = 0 := by omega
      rw [hSA0]; decide)
  have hn1 := abs_le.mp (abs_unitNoise_le_eta (e (some (1, 3))))
  refine ⟨hSA0, hSA1, hSA2, hSA3, fun m hm => rolloutState_perp_of_ge θ e hS4 hm, ?_, ?_⟩
  · rw [hGs0, hR0, q_s_star_val]
    constructor <;> (unfold r_g r_e gamma eta at *; linarith)
  · rw [hGg0, hR1]
    constructor <;> (unfold r_g r_e gamma eta at *; linarith)

private lemma rollout_of_cyl_s0_g1 {θ : PolicyParam} {e : EpSpace}
    (hs : eps_floor ≤ paramEps θ .s) (hg : eps_floor ≤ paramEps θ .g) (he : e ∈ cyl_s0_g1) :
    rolloutSA θ e 0 = ⟨.s, 0⟩ ∧ rolloutSA θ e 1 = ⟨.g, 1⟩ ∧
    (∀ m ≥ 2, rolloutState θ e m = .perp) ∧
    firstVisitReturn θ e ⟨.s, 0⟩ = q_s_star := by
  have h0 : initState (e none) = .s := by simpa using he none (by simp)
  have h00 : e (some (0, 0)) ∈ U_exp := by simpa using he (some (0, 0)) (by simp)
  have h01 : e (some (0, 1)) ∈ U_act .s 0 := by simpa using he (some (0, 1)) (by simp)
  have h10 : e (some (1, 0)) ∈ U_exp := by simpa using he (some (1, 0)) (by simp)
  have h11 : e (some (1, 1)) ∈ U_act .g 1 := by simpa using he (some (1, 1)) (by simp)
  have hSA0 : rolloutSA θ e 0 = ⟨.s, 0⟩ := by
    rw [rolloutSA_eq_mk]
    have hgen : ∀ (x : State), x = .s →
        (⟨x, stepAction θ x (e (some (0, 0))) (e (some (0, 1)))⟩ : SA) = ⟨.s, 0⟩ := by
      rintro _ rfl; exact congrArg (Sigma.mk State.s) (stepAction_of_U_exp_act hs h00 h01)
    exact hgen (rolloutState θ e 0) h0
  have hS1 : rolloutState θ e 1 = .g := by rw [rolloutState_succ_of_SA θ e hSA0]; rfl
  have hSA1 : rolloutSA θ e 1 = ⟨.g, 1⟩ := by
    rw [rolloutSA_eq_mk]
    have hgen : ∀ (x : State), x = .g →
        (⟨x, stepAction θ x (e (some (1, 0))) (e (some (1, 1)))⟩ : SA) = ⟨.g, 1⟩ := by
      rintro _ rfl; exact congrArg (Sigma.mk State.g) (stepAction_of_U_exp_act hg h10 h11)
    exact hgen (rolloutState θ e 1) hS1
  have hS2 : rolloutState θ e 2 = .perp := by rw [rolloutState_succ_of_SA θ e hSA1]; rfl
  have hR2 : rolloutReturn θ e 2 = 0 := rolloutReturn_of_perp θ e hS2
  have hR1 : rolloutReturn θ e 1 = r_e := by
    rw [rolloutReturn_step_eq, hR2, mul_zero, add_zero, rolloutReward_of_SA θ e hSA1]; simp [realizedReward]
  have hR0 : rolloutReturn θ e 0 = q_s_star := by
    rw [rolloutReturn_step_eq, hR1, rolloutReward_of_SA θ e hSA0]
    simp [realizedReward, q_s_star]
  have hGs0 : firstVisitReturn θ e ⟨.s, 0⟩ = rolloutReturn θ e 0 :=
    firstVisitReturn_of_first θ e ⟨.s, 0⟩ 0 hSA0 (fun k hk => by omega)
  exact ⟨hSA0, hSA1, fun m hm => rolloutState_perp_of_ge θ e hS2 hm, by rw [hGs0, hR0]⟩

private lemma rollout_of_cyl_perp {θ : PolicyParam} {e : EpSpace} (he : e ∈ cyl_perp) :
    ∀ m : ℕ, rolloutState θ e m = .perp := by
  have h0 : rolloutState θ e 0 = .perp := by simpa using he none (by simp)
  exact fun m => rolloutState_perp_of_ge θ e h0 (Nat.zero_le m)

-- Schedule of episodes 0 .. k0 - 1
private def epCyl (t : ℕ) : Set EpSpace :=
  if t = 0 then cyl_g1
  else if t = 1 then cyl_g0_s1
  else if h : t ≤ 20 then cyl_sj ⟨t, by omega⟩
  else if t = 21 then cyl_s0_g0_s0_g1
  else if t < 21 + m_s_init then cyl_s0_g1
  else if t < 20 + m_g_init then cyl_g1
  else cyl_perp

private def PrefixEvent : Set Ω := (Finset.range k0 : Set ℕ).pi epCyl

private lemma μ_PrefixEvent_pos : 0 < μ PrefixEvent := by
  have hm_pos : ∀ t : ℕ, MeasurableSet (epCyl t) ∧ 0 < μEp (epCyl t) := fun t => by
    unfold epCyl
    split_ifs
    · exact cyl_g1_meas_pos
    · exact cyl_g0_s1_meas_pos
    · exact cyl_sj_meas_pos _
    · exact cyl_s0_g0_s0_g1_meas_pos
    · exact cyl_s0_g1_meas_pos
    · exact cyl_g1_meas_pos
    · exact cyl_perp_meas_pos
  unfold μ PrefixEvent
  rw [Measure.infinitePi_pi _ (fun t _ => (hm_pos t).1), pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro t _
  exact pos_iff_ne_zero.mp (hm_pos t).2

-- Helper: telescoping sums from 0 to k
private lemma N_alg_eq_sum (k : ℕ) (ω : Ω) (p : SA) :
    N_alg k ω p = ∑ t ∈ Finset.range k, if firstVisitInd (param_alg t ω) (ω t) p = 1 then 1 else 0 := by
  induction k with
  | zero => simp [N_alg, algState]
  | succ m ih =>
    rw [N_alg_succ, Finset.sum_range_succ, ih]
    congr 1
    unfold firstVisitInd
    split_ifs <;> simp_all

private lemma X_coord_eq_sum (k : ℕ) (ω : Ω) :
    X_coord k ω = ∑ t ∈ Finset.range k, (X_coord (t + 1) ω - X_coord t ω) := by
  induction k with
  | zero => simp [X_coord, N_alg, algState]
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring

private lemma W_coord_eq_sum (k : ℕ) (ω : Ω) :
    W_coord k ω = ∑ t ∈ Finset.range k, (W_coord (t + 1) ω - W_coord t ω) := by
  induction k with
  | zero => simp [W_coord, N_alg, algState]
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring

private lemma Y_coord_eq_sum (k : ℕ) (ω : Ω) (j : Action .s) :
    Y_coord k ω j = ∑ t ∈ Finset.range k, (Y_coord (t + 1) ω j - Y_coord t ω j) := by
  induction k with
  | zero => simp [Y_coord, N_alg, algState]
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring

-- Helper: visiting a non-perp pair implies rolloutSA = p at some step < L
private lemma not_visited_of_perp_after {θ : PolicyParam} {e : EpSpace} {p : SA} {L : ℕ}
    (hp : p.1 ≠ .perp) (hperp : ∀ m ≥ L, rolloutState θ e m = .perp)
    (hne : ∀ m < L, rolloutSA θ e m ≠ p) : ¬ visited θ e p := by
  rintro ⟨m, hm⟩
  by_cases hlt : m < L
  · exact hne m hlt hm
  · have hst : rolloutState θ e m = p.1 := congrArg Sigma.fst hm
    exact hp (hst.symm.trans (hperp m (le_of_not_gt hlt)))

-- Helper: sum of indicator of a predicate on Finset.range k0 using explicit interval splitting
private lemma range_k0_split_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ t ∈ Finset.range k0, f t =
      f 0 + f 1 + (∑ t ∈ Finset.Ico 2 21, f t) + f 21 +
      (∑ t ∈ Finset.Ico 22 (21 + m_s_init), f t) +
      (∑ t ∈ Finset.Ico (21 + m_s_init) (20 + m_g_init), f t) +
      (∑ t ∈ Finset.Ico (20 + m_g_init) k0, f t) := by
  have hms := ms_init_ge_100
  have hmg : m_g_init = 9999 * m_s_init := rfl
  have hk : k0 = 10000 * m_s_init := k0_eq_10000_ms
  have hsplit : ∀ a b c : ℕ, a ≤ b → b ≤ c →
      ∑ t ∈ Finset.Ico a c, f t = (∑ t ∈ Finset.Ico a b, f t) + (∑ t ∈ Finset.Ico b c, f t) :=
    fun a b c hab hbc => (Finset.sum_Ico_consecutive f hab hbc).symm
  rw [← Nat.Ico_zero_eq_range]
  rw [hsplit 0 1 k0 (by omega) (by omega),
      hsplit 1 2 k0 (by omega) (by omega),
      hsplit 2 21 k0 (by omega) (by omega),
      hsplit 21 22 k0 (by omega) (by omega),
      hsplit 22 (21 + m_s_init) k0 (by omega) (by omega),
      hsplit (21 + m_s_init) (20 + m_g_init) k0 (by omega) (by omega)]
  simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, add_assoc]

private lemma PrefixEvent_subset_E_init : PrefixEvent ⊆ E_init := by
  intro ω hP
  have hms := ms_init_ge_100
  have hmg : m_g_init = 9999 * m_s_init := rfl
  have hk : k0 = 10000 * m_s_init := k0_eq_10000_ms
  have hcyl : ∀ t < k0, ω t ∈ epCyl t := fun t ht => hP t (Finset.mem_range.mpr ht)
  have heps : ∀ t < k0, ∀ x : State, eps_floor ≤ paramEps (param_alg t ω) x :=
    fun t ht x => eps_floor_le_paramEps (le_of_lt ht) ω x
  -- Extract rollout properties at each t < k0
  have h0 := rollout_of_cyl_g1 (heps 0 (by omega) .g) (by simpa [epCyl] using hcyl 0 (by omega))
  have h1 := rollout_of_cyl_g0_s1 (heps 1 (by omega) .s) (heps 1 (by omega) .g)
    (by simpa [epCyl] using hcyl 1 (by omega))
  -- Extract for each t ∈ Ico 2 21
  have hsub_t : ∀ (t : ℕ) (ht2 : 2 ≤ t) (ht21 : t < 21),
      rolloutSA (param_alg t ω) (ω t) 0 = ⟨.s, ⟨t, by omega⟩⟩ ∧
      (∀ m ≥ 1, rolloutState (param_alg t ω) (ω t) m = .perp) ∧
      (firstVisitReturn (param_alg t ω) (ω t) ⟨.s, ⟨t, by omega⟩⟩ - q_s_star ∈ Set.Icc (-40 : ℝ) (-39)) := by
    intro t ht2 ht21
    have hmem : ω t ∈ cyl_sj ⟨t, by omega⟩ := by
      have hc := hcyl t (by omega)
      unfold epCyl at hc
      rw [if_neg (by omega), if_neg (by omega), dif_pos (by omega)] at hc
      exact hc
    exact rollout_of_cyl_sj (by intro h; have hv : t = 0 := congrArg Fin.val h; omega)
      (heps t (by omega) .s) hmem
  have h21 := rollout_of_cyl_s0_g0_s0_g1 (heps 21 (by omega) .s) (heps 21 (by omega) .g) (by
    have hc := hcyl 21 (by omega); unfold epCyl at hc
    rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_pos rfl] at hc; exact hc)
  have h22_ms : ∀ t ∈ Finset.Ico 22 (21 + m_s_init),
      rolloutSA (param_alg t ω) (ω t) 0 = ⟨.s, 0⟩ ∧ rolloutSA (param_alg t ω) (ω t) 1 = ⟨.g, 1⟩ ∧
      (∀ m ≥ 2, rolloutState (param_alg t ω) (ω t) m = .perp) ∧
      firstVisitReturn (param_alg t ω) (ω t) ⟨.s, 0⟩ = q_s_star := by
    intro t ht
    have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
    have hmem : ω t ∈ cyl_s0_g1 := by
      have hc := hcyl t (by omega); unfold epCyl at hc
      rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega), if_pos (by omega)] at hc
      exact hc
    exact rollout_of_cyl_s0_g1 (heps t (by omega) .s) (heps t (by omega) .g) hmem
  have hms_mg : ∀ t ∈ Finset.Ico (21 + m_s_init) (20 + m_g_init),
      rolloutSA (param_alg t ω) (ω t) 0 = ⟨.g, 1⟩ ∧
      (∀ m ≥ 1, rolloutState (param_alg t ω) (ω t) m = .perp) := by
    intro t ht
    have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
    have hmem : ω t ∈ cyl_g1 := by
      have hc := hcyl t (by omega); unfold epCyl at hc
      rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos (by omega)] at hc
      exact hc
    exact rollout_of_cyl_g1 (heps t (by omega) .g) hmem
  have hmg_k0 : ∀ t ∈ Finset.Ico (20 + m_g_init) k0,
      ∀ m : ℕ, rolloutState (param_alg t ω) (ω t) m = .perp := by
    intro t ht
    have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
    have hmem : ω t ∈ cyl_perp := by
      have hc := hcyl t (by omega); unfold epCyl at hc
      rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega)] at hc
      exact hc
    exact rollout_of_cyl_perp hmem
  -- Indicator evaluation helper for each of the 7 blocks
  have hind0 : ∀ p : SA, p.1 ≠ .perp →
      firstVisitInd (param_alg 0 ω) (ω 0) p = if p = ⟨.g, 1⟩ then 1 else 0 := fun p hp => by
    split_ifs with heq
    · subst heq; exact firstVisitInd_of_visited _ _ _ ⟨0, h0.1⟩
    · exact firstVisitInd_of_not_visited _ _ _
        (not_visited_of_perp_after hp h0.2 fun m hm => by
          obtain rfl : m = 0 := by omega
          rw [h0.1]; exact Ne.symm heq)
  have hind1 : ∀ p : SA, p.1 ≠ .perp →
      firstVisitInd (param_alg 1 ω) (ω 1) p = if p = ⟨.g, 0⟩ ∨ p = ⟨.s, 1⟩ then 1 else 0 := fun p hp => by
    split_ifs with heq
    · rcases heq with rfl | rfl
      · exact firstVisitInd_of_visited _ _ _ ⟨0, h1.1⟩
      · exact firstVisitInd_of_visited _ _ _ ⟨1, h1.2.1⟩
    · push_neg at heq
      exact firstVisitInd_of_not_visited _ _ _
        (not_visited_of_perp_after hp h1.2.2.1 fun m hm => by
          rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
          · rw [h1.1]; exact Ne.symm heq.1
          · rw [h1.2.1]; exact Ne.symm heq.2)
  have hind21 : ∀ p : SA, p.1 ≠ .perp →
      firstVisitInd (param_alg 21 ω) (ω 21) p =
        if p = ⟨.s, 0⟩ ∨ p = ⟨.g, 0⟩ ∨ p = ⟨.g, 1⟩ then 1 else 0 := fun p hp => by
    split_ifs with heq
    · rcases heq with rfl | rfl | rfl
      · exact firstVisitInd_of_visited _ _ _ ⟨0, h21.1⟩
      · exact firstVisitInd_of_visited _ _ _ ⟨1, h21.2.1⟩
      · exact firstVisitInd_of_visited _ _ _ ⟨3, h21.2.2.2.1⟩
    · push_neg at heq
      exact firstVisitInd_of_not_visited _ _ _
        (not_visited_of_perp_after hp h21.2.2.2.2.1 fun m hm => by
          rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
          · rw [h21.1]; exact Ne.symm heq.1
          · rw [h21.2.1]; exact Ne.symm heq.2.1
          · rw [h21.2.2.1]; exact Ne.symm heq.1
          · rw [h21.2.2.2.1]; exact Ne.symm heq.2.2)
  have hind22 : ∀ t ∈ Finset.Ico 22 (21 + m_s_init), ∀ p : SA, p.1 ≠ .perp →
      firstVisitInd (param_alg t ω) (ω t) p = if p = ⟨.s, 0⟩ ∨ p = ⟨.g, 1⟩ then 1 else 0 := by
    intro t ht p hp
    have hst := h22_ms t ht
    split_ifs with heq
    · rcases heq with rfl | rfl
      · exact firstVisitInd_of_visited _ _ _ ⟨0, hst.1⟩
      · exact firstVisitInd_of_visited _ _ _ ⟨1, hst.2.1⟩
    · push_neg at heq
      exact firstVisitInd_of_not_visited _ _ _
        (not_visited_of_perp_after hp hst.2.2.1 fun m hm => by
          rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
          · rw [hst.1]; exact Ne.symm heq.1
          · rw [hst.2.1]; exact Ne.symm heq.2)
  have hind_mg : ∀ t ∈ Finset.Ico (21 + m_s_init) (20 + m_g_init), ∀ p : SA, p.1 ≠ .perp →
      firstVisitInd (param_alg t ω) (ω t) p = if p = ⟨.g, 1⟩ then 1 else 0 := by
    intro t ht p hp
    have hst := hms_mg t ht
    split_ifs with heq
    · subst heq; exact firstVisitInd_of_visited _ _ _ ⟨0, hst.1⟩
    · exact firstVisitInd_of_not_visited _ _ _
        (not_visited_of_perp_after hp hst.2 fun m hm => by
          obtain rfl : m = 0 := by omega
          rw [hst.1]; exact Ne.symm heq)
  have hind_k0 : ∀ t ∈ Finset.Ico (20 + m_g_init) k0, ∀ p : SA, p.1 ≠ .perp →
      firstVisitInd (param_alg t ω) (ω t) p = 0 := fun t ht p hp =>
    firstVisitInd_of_not_visited _ _ _
      (not_visited_of_perp_after (L := 0) hp (fun m _ => hmg_k0 t ht m) fun _ hm => by omega)
  -- Exact counts at k0
  have hNs0 : N_alg k0 ω ⟨.s, 0⟩ = m_s_init := by
    rw [N_alg_eq_sum, range_k0_split_sum]
    have hI0 : firstVisitInd (param_alg 0 ω) (ω 0) ⟨.s, 0⟩ = 0 := by rw [hind0 ⟨.s, 0⟩ (by decide)]; simp
    have hI1 : firstVisitInd (param_alg 1 ω) (ω 1) ⟨.s, 0⟩ = 0 := by rw [hind1 ⟨.s, 0⟩ (by decide)]; simp
    have hI21 : firstVisitInd (param_alg 21 ω) (ω 21) ⟨.s, 0⟩ = 1 := by rw [hind21 ⟨.s, 0⟩ (by decide)]; simp
    have hS1 : ∑ t ∈ Finset.Ico 2 21, (if firstVisitInd (param_alg t ω) (ω t) ⟨.s, 0⟩ = 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
        have hst := hsub_t t ht1 ht2
        have hnv : ¬ visited (param_alg t ω) (ω t) ⟨.s, 0⟩ :=
          not_visited_of_perp_after (by decide) hst.2.1 fun m hm => by
            obtain rfl : m = 0 := by omega
            rw [hst.1]; intro heq
            have hval := congrArg (fun q : SA => match q with | ⟨.s, a⟩ => a.val | _ => 99) heq
            dsimp only at hval; omega
        rw [firstVisitInd_of_not_visited _ _ _ hnv]; norm_num
    have hS2 : ∑ t ∈ Finset.Ico 22 (21 + m_s_init),
        (if firstVisitInd (param_alg t ω) (ω t) ⟨.s, 0⟩ = 1 then 1 else 0) = m_s_init - 1 := by
      calc _ = ∑ _t ∈ Finset.Ico 22 (21 + m_s_init), 1 := Finset.sum_congr rfl fun t ht => by
            rw [hind22 t ht ⟨.s, 0⟩ (by decide)]; simp
        _ = (21 + m_s_init) - 22 := by simp
        _ = m_s_init - 1 := by omega
    have hS3 : ∑ t ∈ Finset.Ico (21 + m_s_init) (20 + m_g_init),
        (if firstVisitInd (param_alg t ω) (ω t) ⟨.s, 0⟩ = 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [hind_mg t ht ⟨.s, 0⟩ (by decide)]; simp
    have hS4 : ∑ t ∈ Finset.Ico (20 + m_g_init) k0,
        (if firstVisitInd (param_alg t ω) (ω t) ⟨.s, 0⟩ = 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [hind_k0 t ht ⟨.s, 0⟩ (by decide)]; simp
    rw [hI0, hI1, hI21, hS1, hS2, hS3, hS4]; simp only [zero_ne_one, ↓reduceIte]; omega
  have hNg1 : N_alg k0 ω ⟨.g, 1⟩ = m_g_init := by
    rw [N_alg_eq_sum, range_k0_split_sum]
    have hI0 : firstVisitInd (param_alg 0 ω) (ω 0) ⟨.g, 1⟩ = 1 := by rw [hind0 ⟨.g, 1⟩ (by decide)]; simp
    have hI1 : firstVisitInd (param_alg 1 ω) (ω 1) ⟨.g, 1⟩ = 0 := by rw [hind1 ⟨.g, 1⟩ (by decide)]; simp
    have hI21 : firstVisitInd (param_alg 21 ω) (ω 21) ⟨.g, 1⟩ = 1 := by rw [hind21 ⟨.g, 1⟩ (by decide)]; simp
    have hS1 : ∑ t ∈ Finset.Ico 2 21, (if firstVisitInd (param_alg t ω) (ω t) ⟨.g, 1⟩ = 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
        have hst := hsub_t t ht1 ht2
        have hnv : ¬ visited (param_alg t ω) (ω t) ⟨.g, 1⟩ :=
          not_visited_of_perp_after (by decide) hst.2.1 fun m hm => by
            obtain rfl : m = 0 := by omega
            rw [hst.1]; intro heq
            exact absurd (congrArg Sigma.fst heq) (by simp)
        rw [firstVisitInd_of_not_visited _ _ _ hnv]; norm_num
    have hS2 : ∑ t ∈ Finset.Ico 22 (21 + m_s_init),
        (if firstVisitInd (param_alg t ω) (ω t) ⟨.g, 1⟩ = 1 then 1 else 0) = m_s_init - 1 := by
      calc _ = ∑ _t ∈ Finset.Ico 22 (21 + m_s_init), 1 := Finset.sum_congr rfl fun t ht => by
            rw [hind22 t ht ⟨.g, 1⟩ (by decide)]; simp
        _ = (21 + m_s_init) - 22 := by simp
        _ = m_s_init - 1 := by omega
    have hS3 : ∑ t ∈ Finset.Ico (21 + m_s_init) (20 + m_g_init),
        (if firstVisitInd (param_alg t ω) (ω t) ⟨.g, 1⟩ = 1 then 1 else 0) = m_g_init - m_s_init - 1 := by
      calc _ = ∑ _t ∈ Finset.Ico (21 + m_s_init) (20 + m_g_init), 1 := Finset.sum_congr rfl fun t ht => by
            rw [hind_mg t ht ⟨.g, 1⟩ (by decide)]; simp
        _ = (20 + m_g_init) - (21 + m_s_init) := by simp
        _ = m_g_init - m_s_init - 1 := by omega
    have hS4 : ∑ t ∈ Finset.Ico (20 + m_g_init) k0,
        (if firstVisitInd (param_alg t ω) (ω t) ⟨.g, 1⟩ = 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [hind_k0 t ht ⟨.g, 1⟩ (by decide)]; simp
    rw [hI0, hI1, hI21, hS1, hS2, hS3, hS4]; simp only [zero_ne_one, ↓reduceIte]; omega
  have hNg0 : N_alg k0 ω ⟨.g, 0⟩ = 2 := by
    rw [N_alg_eq_sum, range_k0_split_sum]
    have hI0 : firstVisitInd (param_alg 0 ω) (ω 0) ⟨.g, 0⟩ = 0 := by rw [hind0 ⟨.g, 0⟩ (by decide)]; simp
    have hI1 : firstVisitInd (param_alg 1 ω) (ω 1) ⟨.g, 0⟩ = 1 := by rw [hind1 ⟨.g, 0⟩ (by decide)]; simp
    have hI21 : firstVisitInd (param_alg 21 ω) (ω 21) ⟨.g, 0⟩ = 1 := by rw [hind21 ⟨.g, 0⟩ (by decide)]; simp
    have hS1 : ∑ t ∈ Finset.Ico 2 21, (if firstVisitInd (param_alg t ω) (ω t) ⟨.g, 0⟩ = 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
        have hst := hsub_t t ht1 ht2
        have hnv : ¬ visited (param_alg t ω) (ω t) ⟨.g, 0⟩ :=
          not_visited_of_perp_after (by decide) hst.2.1 fun m hm => by
            obtain rfl : m = 0 := by omega
            rw [hst.1]; intro heq
            exact absurd (congrArg Sigma.fst heq) (by simp)
        rw [firstVisitInd_of_not_visited _ _ _ hnv]; norm_num
    have hS2 : ∑ t ∈ Finset.Ico 22 (21 + m_s_init),
        (if firstVisitInd (param_alg t ω) (ω t) ⟨.g, 0⟩ = 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [hind22 t ht ⟨.g, 0⟩ (by decide)]; simp
    have hS3 : ∑ t ∈ Finset.Ico (21 + m_s_init) (20 + m_g_init),
        (if firstVisitInd (param_alg t ω) (ω t) ⟨.g, 0⟩ = 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [hind_mg t ht ⟨.g, 0⟩ (by decide)]; simp
    have hS4 : ∑ t ∈ Finset.Ico (20 + m_g_init) k0,
        (if firstVisitInd (param_alg t ω) (ω t) ⟨.g, 0⟩ = 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [hind_k0 t ht ⟨.g, 0⟩ (by decide)]; simp
    rw [hI0, hI1, hI21, hS1, hS2, hS3, hS4]; simp only [zero_ne_one, ↓reduceIte]
  have hNsj_and_Y : ∀ j ∈ subActions, N_alg k0 ω ⟨.s, j⟩ = 1 ∧ Y_coord k0 ω j ∈ Set.Icc (-40 : ℝ) (-39) := by
    intro j hj
    have hj0 : j ≠ 0 := (mem_subActions_iff j).mp hj
    have hI0 : firstVisitInd (param_alg 0 ω) (ω 0) ⟨.s, j⟩ = 0 := by
      rw [hind0 ⟨.s, j⟩ (by simp)]; rw [if_neg (fun heq => absurd (congrArg Sigma.fst heq) (by simp))]
    have hI21 : firstVisitInd (param_alg 21 ω) (ω 21) ⟨.s, j⟩ = 0 := by
      rw [hind21 ⟨.s, j⟩ (by simp)]
      rw [if_neg (by
        rintro (heq | heq | heq)
        · have hval := congrArg (fun q : SA => match q with | ⟨.s, a⟩ => a.val | _ => 99) heq
          exact hj0 (Fin.ext (by simpa using hval))
        · exact absurd (congrArg Sigma.fst heq) (by simp)
        · exact absurd (congrArg Sigma.fst heq) (by simp))]
    have hI22 : ∀ t ∈ Finset.Ico 22 (21 + m_s_init), firstVisitInd (param_alg t ω) (ω t) ⟨.s, j⟩ = 0 := by
      intro t ht; rw [hind22 t ht ⟨.s, j⟩ (by simp)]
      rw [if_neg (by
        rintro (heq | heq)
        · have hval := congrArg (fun q : SA => match q with | ⟨.s, a⟩ => a.val | _ => 99) heq
          exact hj0 (Fin.ext (by simpa using hval))
        · exact absurd (congrArg Sigma.fst heq) (by simp))]
    have hImg : ∀ t ∈ Finset.Ico (21 + m_s_init) (20 + m_g_init), firstVisitInd (param_alg t ω) (ω t) ⟨.s, j⟩ = 0 := by
      intro t ht; rw [hind_mg t ht ⟨.s, j⟩ (by simp)]
      rw [if_neg (fun heq => absurd (congrArg Sigma.fst heq) (by simp))]
    have hIk0 : ∀ t ∈ Finset.Ico (20 + m_g_init) k0, firstVisitInd (param_alg t ω) (ω t) ⟨.s, j⟩ = 0 :=
      fun t ht => hind_k0 t ht ⟨.s, j⟩ (by simp)
    by_cases hj1 : j = 1
    · subst hj1
      have hI1 : firstVisitInd (param_alg 1 ω) (ω 1) ⟨.s, 1⟩ = 1 := by rw [hind1 ⟨.s, 1⟩ (by decide)]; simp
      have hIsub : ∀ t ∈ Finset.Ico 2 21, firstVisitInd (param_alg t ω) (ω t) ⟨.s, 1⟩ = 0 := by
        intro t ht
        have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
        have hst := hsub_t t ht1 ht2
        exact firstVisitInd_of_not_visited _ _ _
          (not_visited_of_perp_after (by decide) hst.2.1 fun m hm => by
            obtain rfl : m = 0 := by omega
            rw [hst.1]; intro heq
            have hval := congrArg (fun q : SA => match q with | ⟨.s, a⟩ => a.val | _ => 99) heq
            dsimp only at hval; omega)
      constructor
      · rw [N_alg_eq_sum, range_k0_split_sum, hI0, hI1, hI21]
        have hS1 : ∑ t ∈ Finset.Ico 2 21, (if firstVisitInd (param_alg t ω) (ω t) ⟨.s, 1⟩ = 1 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by rw [hIsub t ht]; norm_num
        have hS2 : ∑ t ∈ Finset.Ico 22 (21 + m_s_init), (if firstVisitInd (param_alg t ω) (ω t) ⟨.s, 1⟩ = 1 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by rw [hI22 t ht]; norm_num
        have hS3 : ∑ t ∈ Finset.Ico (21 + m_s_init) (20 + m_g_init), (if firstVisitInd (param_alg t ω) (ω t) ⟨.s, 1⟩ = 1 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by rw [hImg t ht]; norm_num
        have hS4 : ∑ t ∈ Finset.Ico (20 + m_g_init) k0, (if firstVisitInd (param_alg t ω) (ω t) ⟨.s, 1⟩ = 1 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by rw [hIk0 t ht]; norm_num
        rw [hS1, hS2, hS3, hS4]; simp only [zero_ne_one, ↓reduceIte]
      · rw [Y_coord_eq_sum, range_k0_split_sum]
        have hd0 : Y_coord 1 ω 1 - Y_coord 0 ω 1 = 0 := by rw [delta_Y_eq, hI0, zero_mul]
        have hd1 : Y_coord 2 ω 1 - Y_coord 1 ω 1 = firstVisitReturn (param_alg 1 ω) (ω 1) ⟨.s, 1⟩ - q_s_star := by
          rw [delta_Y_eq, hI1, one_mul]
        have hd21 : Y_coord 22 ω 1 - Y_coord 21 ω 1 = 0 := by rw [delta_Y_eq, hI21, zero_mul]
        have hS1 : ∑ t ∈ Finset.Ico 2 21, (Y_coord (t + 1) ω 1 - Y_coord t ω 1) = 0 :=
          Finset.sum_eq_zero fun t ht => by rw [delta_Y_eq, hIsub t ht, zero_mul]
        have hS2 : ∑ t ∈ Finset.Ico 22 (21 + m_s_init), (Y_coord (t + 1) ω 1 - Y_coord t ω 1) = 0 :=
          Finset.sum_eq_zero fun t ht => by rw [delta_Y_eq, hI22 t ht, zero_mul]
        have hS3 : ∑ t ∈ Finset.Ico (21 + m_s_init) (20 + m_g_init), (Y_coord (t + 1) ω 1 - Y_coord t ω 1) = 0 :=
          Finset.sum_eq_zero fun t ht => by rw [delta_Y_eq, hImg t ht, zero_mul]
        have hS4 : ∑ t ∈ Finset.Ico (20 + m_g_init) k0, (Y_coord (t + 1) ω 1 - Y_coord t ω 1) = 0 :=
          Finset.sum_eq_zero fun t ht => by rw [delta_Y_eq, hIk0 t ht, zero_mul]
        rw [hd0, hd1, hd21, hS1, hS2, hS3, hS4]; simp only [zero_add, add_zero]
        exact h1.2.2.2.2
    · -- j >= 2: visited ONLY at t = j.val ∈ Ico 2 21!
      have hjv : 2 ≤ j.val ∧ j.val < 21 := by
        have hlt := j.isLt
        have hne0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        have hne1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
        omega
      have hj_mem : j.val ∈ Finset.Ico 2 21 := Finset.mem_Ico.mpr hjv
      have hI1 : firstVisitInd (param_alg 1 ω) (ω 1) ⟨.s, j⟩ = 0 := by
        rw [hind1 ⟨.s, j⟩ (by simp)]
        rw [if_neg (by
          rintro (heq | heq)
          · exact absurd (congrArg Sigma.fst heq) (by simp)
          · have hval := congrArg (fun q : SA => match q with | ⟨.s, a⟩ => a.val | _ => 99) heq
            exact hj1 (Fin.ext (by simpa using hval)))]
      have hIj_self : firstVisitInd (param_alg j.val ω) (ω j.val) ⟨.s, j⟩ = 1 := by
        have hst := hsub_t j.val hjv.1 hjv.2
        have hfin : (⟨j.val, j.isLt⟩ : Action .s) = j := Fin.eta j _
        exact firstVisitInd_of_visited _ _ _ ⟨0, by simpa [hfin] using hst.1⟩
      have hIj_ne : ∀ t ∈ Finset.Ico 2 21, t ≠ j.val →
          firstVisitInd (param_alg t ω) (ω t) ⟨.s, j⟩ = 0 := by
        intro t ht hne
        have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
        have hst := hsub_t t ht1 ht2
        exact firstVisitInd_of_not_visited _ _ _
          (not_visited_of_perp_after (by simp) hst.2.1 fun m hm => by
            obtain rfl : m = 0 := by omega
            rw [hst.1]; intro heq
            have hval := congrArg (fun q : SA => match q with | ⟨.s, a⟩ => a.val | _ => 99) heq
            exact hne (by simpa using hval))
      constructor
      · rw [N_alg_eq_sum, range_k0_split_sum, hI0, hI1, hI21]
        have hS1 : ∑ t ∈ Finset.Ico 2 21, (if firstVisitInd (param_alg t ω) (ω t) ⟨.s, j⟩ = 1 then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single j.val (fun t ht hne => by rw [hIj_ne t ht hne]; norm_num)
            (fun h => absurd hj_mem h), hIj_self]; simp
        have hS2 : ∑ t ∈ Finset.Ico 22 (21 + m_s_init), (if firstVisitInd (param_alg t ω) (ω t) ⟨.s, j⟩ = 1 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by rw [hI22 t ht]; norm_num
        have hS3 : ∑ t ∈ Finset.Ico (21 + m_s_init) (20 + m_g_init), (if firstVisitInd (param_alg t ω) (ω t) ⟨.s, j⟩ = 1 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by rw [hImg t ht]; norm_num
        have hS4 : ∑ t ∈ Finset.Ico (20 + m_g_init) k0, (if firstVisitInd (param_alg t ω) (ω t) ⟨.s, j⟩ = 1 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by rw [hIk0 t ht]; norm_num
        rw [hS1, hS2, hS3, hS4]; simp only [zero_ne_one, ↓reduceIte]
      · rw [Y_coord_eq_sum, range_k0_split_sum]
        have hd0 : Y_coord 1 ω j - Y_coord 0 ω j = 0 := by rw [delta_Y_eq, hI0, zero_mul]
        have hd1 : Y_coord 2 ω j - Y_coord 1 ω j = 0 := by rw [delta_Y_eq, hI1, zero_mul]
        have hd21 : Y_coord 22 ω j - Y_coord 21 ω j = 0 := by rw [delta_Y_eq, hI21, zero_mul]
        have hS1 : ∑ t ∈ Finset.Ico 2 21, (Y_coord (t + 1) ω j - Y_coord t ω j) =
            firstVisitReturn (param_alg j.val ω) (ω j.val) ⟨.s, j⟩ - q_s_star := by
          rw [Finset.sum_eq_single j.val (fun t ht hne => by rw [delta_Y_eq, hIj_ne t ht hne, zero_mul])
            (fun h => absurd hj_mem h), delta_Y_eq, hIj_self, one_mul]
        have hS2 : ∑ t ∈ Finset.Ico 22 (21 + m_s_init), (Y_coord (t + 1) ω j - Y_coord t ω j) = 0 :=
          Finset.sum_eq_zero fun t ht => by rw [delta_Y_eq, hI22 t ht, zero_mul]
        have hS3 : ∑ t ∈ Finset.Ico (21 + m_s_init) (20 + m_g_init), (Y_coord (t + 1) ω j - Y_coord t ω j) = 0 :=
          Finset.sum_eq_zero fun t ht => by rw [delta_Y_eq, hImg t ht, zero_mul]
        have hS4 : ∑ t ∈ Finset.Ico (20 + m_g_init) k0, (Y_coord (t + 1) ω j - Y_coord t ω j) = 0 :=
          Finset.sum_eq_zero fun t ht => by rw [delta_Y_eq, hIk0 t ht, zero_mul]
        rw [hd0, hd1, hd21, hS1, hS2, hS3, hS4]; simp only [zero_add, add_zero]
        have hst := hsub_t j.val hjv.1 hjv.2
        have hfin : (⟨j.val, j.isLt⟩ : Action .s) = j := Fin.eta j _
        simpa [hfin] using hst.2.2
  -- X_coord and W_coord at k0
  have hX_k0 : 0 < X_coord k0 ω ∧ X_coord k0 ω ≤ 1 := by
    rw [X_coord_eq_sum, range_k0_split_sum]
    have hI0 : firstVisitInd (param_alg 0 ω) (ω 0) ⟨.s, 0⟩ = 0 := by rw [hind0 ⟨.s, 0⟩ (by decide)]; simp
    have hI1 : firstVisitInd (param_alg 1 ω) (ω 1) ⟨.s, 0⟩ = 0 := by rw [hind1 ⟨.s, 0⟩ (by decide)]; simp
    have hI21 : firstVisitInd (param_alg 21 ω) (ω 21) ⟨.s, 0⟩ = 1 := by rw [hind21 ⟨.s, 0⟩ (by decide)]; simp
    have hd0 : X_coord 1 ω - X_coord 0 ω = 0 := by rw [delta_X_eq, hI0, zero_mul]
    have hd1 : X_coord 2 ω - X_coord 1 ω = 0 := by rw [delta_X_eq, hI1, zero_mul]
    have hS1 : ∑ t ∈ Finset.Ico 2 21, (X_coord (t + 1) ω - X_coord t ω) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
        have hst := hsub_t t ht1 ht2
        have hnv : ¬ visited (param_alg t ω) (ω t) ⟨.s, 0⟩ :=
          not_visited_of_perp_after (by decide) hst.2.1 fun m hm => by
            obtain rfl : m = 0 := by omega
            rw [hst.1]; intro heq
            have hval := congrArg (fun q : SA => match q with | ⟨.s, a⟩ => a.val | _ => 99) heq
            dsimp only at hval; omega
        rw [delta_X_eq, firstVisitInd_of_not_visited _ _ _ hnv, zero_mul]
    have hS2 : ∑ t ∈ Finset.Ico 22 (21 + m_s_init), (X_coord (t + 1) ω - X_coord t ω) = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [delta_X_eq, (h22_ms t ht).2.2.2, sub_self, mul_zero]
    have hS3 : ∑ t ∈ Finset.Ico (21 + m_s_init) (20 + m_g_init), (X_coord (t + 1) ω - X_coord t ω) = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [delta_X_eq, hind_mg t ht ⟨.s, 0⟩ (by decide)]; simp
    have hS4 : ∑ t ∈ Finset.Ico (20 + m_g_init) k0, (X_coord (t + 1) ω - X_coord t ω) = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [delta_X_eq, hind_k0 t ht ⟨.s, 0⟩ (by decide), zero_mul]
    rw [hd0, hd1, hS1, hS2, hS3, hS4]; simp only [zero_add, add_zero]
    rw [delta_X_eq, hI21, one_mul]
    exact h21.2.2.2.2.2.1
  have hW_k0 : W_coord k0 ω ∈ Set.Icc (-38 : ℝ) (-37) := by
    rw [W_coord_eq_sum, range_k0_split_sum]
    have hI0 : firstVisitInd (param_alg 0 ω) (ω 0) ⟨.g, 0⟩ = 0 := by rw [hind0 ⟨.g, 0⟩ (by decide)]; simp
    have hI1 : firstVisitInd (param_alg 1 ω) (ω 1) ⟨.g, 0⟩ = 1 := by rw [hind1 ⟨.g, 0⟩ (by decide)]; simp
    have hI21 : firstVisitInd (param_alg 21 ω) (ω 21) ⟨.g, 0⟩ = 1 := by rw [hind21 ⟨.g, 0⟩ (by decide)]; simp
    have hd0 : W_coord 1 ω - W_coord 0 ω = 0 := by rw [delta_W_eq, hI0, zero_mul]
    have hS1 : ∑ t ∈ Finset.Ico 2 21, (W_coord (t + 1) ω - W_coord t ω) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
        have hst := hsub_t t ht1 ht2
        have hnv : ¬ visited (param_alg t ω) (ω t) ⟨.g, 0⟩ :=
          not_visited_of_perp_after (by decide) hst.2.1 fun m hm => by
            obtain rfl : m = 0 := by omega
            rw [hst.1]; intro heq
            exact absurd (congrArg Sigma.fst heq) (by simp)
        rw [delta_W_eq, firstVisitInd_of_not_visited _ _ _ hnv, zero_mul]
    have hS2 : ∑ t ∈ Finset.Ico 22 (21 + m_s_init), (W_coord (t + 1) ω - W_coord t ω) = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [delta_W_eq, hind22 t ht ⟨.g, 0⟩ (by decide)]; simp
    have hS3 : ∑ t ∈ Finset.Ico (21 + m_s_init) (20 + m_g_init), (W_coord (t + 1) ω - W_coord t ω) = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [delta_W_eq, hind_mg t ht ⟨.g, 0⟩ (by decide)]; simp
    have hS4 : ∑ t ∈ Finset.Ico (20 + m_g_init) k0, (W_coord (t + 1) ω - W_coord t ω) = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [delta_W_eq, hind_k0 t ht ⟨.g, 0⟩ (by decide), zero_mul]
    rw [hd0, hS1, hS2, hS3, hS4]; simp only [zero_add, add_zero]
    rw [delta_W_eq, hI1, one_mul, delta_W_eq, hI21, one_mul]
    have hw1 := h1.2.2.2.1
    have hw21 := h21.2.2.2.2.2.2
    constructor <;> linarith [hw1.1, hw1.2, hw21.1, hw21.2]
  -- Assemble all conditions of E_init!
  have hk25 : ((k0 : ℝ) ^ (1 - theta)) = (10 : ℝ) ^ 22 := k0_rpow_one_sub_theta
  have hNs0_cast : (N_alg k0 ω ⟨.s, 0⟩ : ℝ) = mu_s * (k0 : ℝ) := by rw [hNs0, ms_init_cast]
  have hNg1_cast : (N_alg k0 ω ⟨.g, 1⟩ : ℝ) = h_sg * (k0 : ℝ) := by rw [hNg1, mg_init_cast]
  have hmu_k0 : 0 ≤ mu_s * (k0 : ℝ) := mul_nonneg (by norm_num [mu_s]) (Nat.cast_nonneg _)
  have hsg_k0 : 0 ≤ h_sg * (k0 : ℝ) := mul_nonneg (by norm_num [h_sg, mu_s, mu_g]) (Nat.cast_nonneg _)
  have hH_le : H_pot k0 ω ≤ 726 := by
    unfold H_pot Y_sum alphaW betaY
    have hYsum : (-800 : ℝ) ≤ ∑ j ∈ subActions, Y_coord k0 ω j := by
      calc (-800 : ℝ) = ∑ _j ∈ subActions, (-40 : ℝ) := by
            rw [Finset.sum_const, card_subActions, K_sub, nsmul_eq_mul]; norm_num
        _ ≤ ∑ j ∈ subActions, Y_coord k0 ω j := Finset.sum_le_sum fun j hj => (hNsj_and_Y j hj).2.1
    linarith [hW_k0.2]
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by omega, ?_, ?_, hX_k0.1, hX_k0.2, ?_, by linarith [hW_k0.2],
    fun j hj => by linarith [(hNsj_and_Y j hj).2.2], hH_le⟩
  · rw [hNg0, Nat.cast_ofNat, hk25]
    have := c_cyc_plus_bounds
    have h10 : (10 : ℝ) ≤ (10 : ℝ) ^ 22 := le_self_pow₀ (by norm_num) (by norm_num)
    nlinarith
  · intro j hj
    refine ⟨by rw [(hNsj_and_Y j hj).1], ?_⟩
    rw [(hNsj_and_Y j hj).1, Nat.cast_one, hk25]
    have := c_sub_plus_bounds
    have h10 : (10 : ℝ) ≤ (10 : ℝ) ^ 22 := le_self_pow₀ (by norm_num) (by norm_num)
    nlinarith
  · rw [B_max_val]; unfold r_e; linarith [hW_k0.1]

-- Lemma 10: Strictly positive reachability probability of E_init from Q_0 = 0
lemma lemma10_reachability : 0 < μ E_init :=
  lt_of_lt_of_le μ_PrefixEvent_pos (measure_mono PrefixEvent_subset_E_init)

end MartingalesAndReach

end Stage_S08_MartingalesAndReach

-- ============================================================================
-- Stage S09_MainTheorem
-- ============================================================================
section Stage_S09_MainTheorem
open MeasureTheory Function
open scoped ENNReal

section MainTheoremSection
open Classical

-- Section 9.1: Helper lemmas for the deterministic bootstrap closure

private lemma case4_not_visited {t : ℕ} {ω : Ω} {j₀ : Action .s}
    (hj₀ : j₀ ∈ subActions) (hMs : (param_alg t ω).Ms.1 = {j₀}) (hMg : (param_alg t ω).Mg.1 = {1})
    (hB0 : B_bad t ω = 0) :
    firstVisitInd (param_alg t ω) (ω t) ⟨.g, 0⟩ = 0 ∧
    (∀ j ∈ subActions, firstVisitInd (param_alg t ω) (ω t) ⟨.s, j⟩ ≤
      if (param_alg t ω).Ms.1 = {j} ∧ initState (ω t none) = .s then 1 else 0) := by
  let θ := param_alg t ω
  let e := ω t
  have hj0_ne : j₀ ≠ 0 := (mem_subActions_iff j₀).mp hj₀
  have h4 : IsCase4 t ω := ⟨⟨j₀, hj0_ne, hMs⟩, hMg⟩
  have hno_exp : ¬ HasAnyExplore θ e := by
    intro hexp
    have h1 : B_bad t ω = 1 := by unfold B_bad; rw [if_pos (Or.inr ⟨Or.inr h4, hexp⟩)]
    omega
  have hSA_det : ∀ m,
      (rolloutState θ e m = .s → rolloutSA θ e m = ⟨.s, j₀⟩) ∧
      (rolloutState θ e m = .g → rolloutSA θ e m = ⟨.g, 1⟩) := fun m => by
    have hne : ∀ x : State, rolloutState θ e m = x → x ≠ .perp → rolloutExplore θ e m = false := by
      intro x hx hxp
      by_contra htr
      have htrue : rolloutExplore θ e m = true := Bool.eq_true_of_not_eq_false htr
      exact hno_exp ⟨m, by rw [hx]; exact hxp, htrue⟩
    exact ⟨fun hs => rolloutSA_of_state_not_explore_s θ e hMs hs (hne .s hs (by decide)),
      fun hg => rolloutSA_of_state_not_explore_g θ e hMg hg (hne .g hg (by decide))⟩
  have hnv_g0 : ¬ visited θ e ⟨.g, 0⟩ := by
    rintro ⟨m, hm⟩
    change rolloutSA θ e m = ⟨.g, 0⟩ at hm
    have h1 := (hSA_det m).2 (congrArg Sigma.fst hm)
    rw [hm] at h1; simp at h1
  refine ⟨firstVisitInd_of_not_visited θ e ⟨.g, 0⟩ hnv_g0, fun j _ => ?_⟩
  by_cases hcond : (param_alg t ω).Ms.1 = {j} ∧ initState (ω t none) = .s
  · rw [if_pos hcond]; unfold firstVisitInd; split_ifs <;> norm_num
  · rw [if_neg hcond]
    have hnv : ¬ visited θ e ⟨.s, j⟩ := by
      by_cases hj_eq : j = j₀
      · subst hj_eq
        have hnes : initState (e none) ≠ .s := fun hs => hcond ⟨hMs, hs⟩
        rintro ⟨m, hm⟩
        change rolloutSA θ e m = ⟨.s, j⟩ at hm
        cases hS0 : initState (e none) with
        | s => exact hnes hS0
        | perp =>
          have hS0' : rolloutState θ e 0 = .perp := hS0
          have hp := rolloutState_perp_of_ge θ e hS0' (Nat.zero_le m)
          have hst : rolloutState θ e m = .s := congrArg Sigma.fst hm
          rw [hp] at hst; cases hst
        | g =>
          have hSA0 := (hSA_det 0).2 hS0
          have hS1 : rolloutState θ e 1 = .perp := by rw [rolloutState_succ_of_SA θ e hSA0]; rfl
          rcases Nat.eq_zero_or_pos m with rfl | hmpos
          · rw [hSA0] at hm; simp at hm
          · have hp := rolloutState_perp_of_ge θ e hS1 hmpos
            have hst : rolloutState θ e m = .s := congrArg Sigma.fst hm
            rw [hp] at hst; cases hst
      · rintro ⟨m, hm⟩
        change rolloutSA θ e m = ⟨.s, j⟩ at hm
        have h1 := (hSA_det m).1 (congrArg Sigma.fst hm)
        rw [hm] at h1; simp at h1; exact hj_eq h1
    rw [firstVisitInd_of_not_visited θ e ⟨.s, j⟩ hnv]

private lemma N_alg_sub_k0_eq_sum {n : ℕ} (hn : k0 ≤ n) (ω : Ω) (p : SA) :
    (N_alg n ω p : ℝ) - (N_alg k0 ω p : ℝ) =
      ∑ t ∈ Finset.Ico k0 n, firstVisitInd (param_alg t ω) (ω t) p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction d with
  | zero => simp
  | succ r ih =>
    rw [show k0 + (r + 1) = (k0 + r) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ← ih]
    rw [N_alg_succ, Nat.cast_add]
    have hI : ((if visited (param_alg (k0 + r) ω) (ω (k0 + r)) p then 1 else 0 : ℕ) : ℝ) =
        firstVisitInd (param_alg (k0 + r) ω) (ω (k0 + r)) p := by
      unfold firstVisitInd; split_ifs <;> norm_num
    rw [hI]; ring

private lemma H_pot_sub_k0_eq_sum {n : ℕ} (hn : k0 ≤ n) (ω : Ω) :
    H_pot n ω - H_pot k0 ω = ∑ t ∈ Finset.Ico k0 n, (H_pot (t + 1) ω - H_pot t ω) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction d with
  | zero => simp
  | succ r ih =>
    rw [show k0 + (r + 1) = (k0 + r) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ← ih]; ring

private lemma X_coord_sub_k0_eq_sum {n : ℕ} (hn : k0 ≤ n) (ω : Ω) :
    X_coord n ω - X_coord k0 ω = ∑ t ∈ Finset.Ico k0 n, (X_coord (t + 1) ω - X_coord t ω) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction d with
  | zero => simp
  | succ r ih =>
    rw [show k0 + (r + 1) = (k0 + r) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ← ih]; ring

private lemma exists_dyadic_bracket {n : ℕ} (hn : k0 ≤ n) :
    ∃ m : ℕ, kn m ≤ n ∧ n ≤ 2 * kn m := by
  let q := n / k0
  have hq_pos : 0 < q := Nat.div_pos hn k0_pos
  let m := Nat.log 2 q
  refine ⟨m, ?_, ?_⟩
  · have h1 : 2 ^ m ≤ q := Nat.pow_log_le_self 2 (Nat.ne_of_gt hq_pos)
    calc kn m = 2 ^ m * k0 := rfl
      _ ≤ q * k0 := Nat.mul_le_mul_right k0 h1
      _ ≤ n := Nat.div_mul_le_self n k0
  · have h2 : q < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) q
    have h3 : n < (q + 1) * k0 := by
      have hdiv := Nat.div_add_mod n k0
      have hmod := Nat.mod_lt n k0_pos
      have hmul : (q + 1) * k0 = k0 * q + k0 := by ring
      dsimp only [q] at hmul ⊢
      omega
    have h4 : (q + 1) * k0 ≤ 2 ^ (m + 1) * k0 := Nat.mul_le_mul_right k0 h2
    have h5 : 2 ^ (m + 1) * k0 = 2 * kn m := by unfold kn; rw [pow_succ]; ring
    omega

private lemma wait_pHit_s0_g1_close {t : ℕ} {ω : Ω} (ht0 : k0 ≤ t) (h1 : Inv1 t ω) (hw : IsWait t ω) :
    |pHit (param_alg t ω) ⟨.s, 0⟩ - mu_s| ≤ (1 / 1000 : ℝ) * mu_s ∧
    |pHit (param_alg t ω) ⟨.g, 1⟩ - h_sg| ≤ (1 / 1000 : ℝ) * h_sg := by
  have ⟨hes, heg, _⟩ := eps_bounds_of_Inv1 ht0 h1
  have hl5 := lemma5_wait hw.1 hw.2
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le k0_pos ht0)
  have ht_neg_le : (t : ℝ) ^ (-theta) ≤ 1 / (10 : ℝ) ^ 33 := by
    rw [← k0_rpow_neg_three_fifths, Real.rpow_neg (le_of_lt ht_pos), Real.rpow_neg (Nat.cast_nonneg k0)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr k0_pos) _)
      (Real.rpow_le_rpow (Nat.cast_nonneg k0) (Nat.cast_le.mpr ht0) (by norm_num [theta]))
  have hds_le : d_s_of (param_alg t ω) ≤ 1 / (10 : ℝ) ^ 30 := by
    change paramEps (param_alg t ω) .s / (21 : ℝ) ≤ _
    have h1' : c_eps_s * (t : ℝ) ^ (-theta) ≤ c_eps_s * (1 / (10 : ℝ) ^ 33) :=
      mul_le_mul_of_nonneg_left ht_neg_le (by norm_num [c_eps_s])
    have h2' : c_eps_s * (1 / (10 : ℝ) ^ 33) / 21 ≤ 1 / (10 : ℝ) ^ 30 := by norm_num [c_eps_s]
    linarith
  have hdg_le : d_g_of (param_alg t ω) ≤ 1 / (10 : ℝ) ^ 30 := by
    change paramEps (param_alg t ω) .g / 2 ≤ _
    have h1' : c_eps_g * (t : ℝ) ^ (-theta) ≤ c_eps_g * (1 / (10 : ℝ) ^ 33) :=
      mul_le_mul_of_nonneg_left ht_neg_le (by norm_num [c_eps_g])
    have h2' : c_eps_g * (1 / (10 : ℝ) ^ 33) / 2 ≤ 1 / (10 : ℝ) ^ 30 := by norm_num [c_eps_g]
    linarith
  have hds_nn : 0 ≤ d_s_of (param_alg t ω) := div_nonneg (le_of_lt (paramEps_pos _ _)) (by norm_num)
  have hdg_nn : 0 ≤ d_g_of (param_alg t ω) := div_nonneg (le_of_lt (paramEps_pos _ _)) (by norm_num)
  constructor
  · rw [abs_le]
    have hlo := hl5.1.1
    have hhi := hl5.1.2
    have hms : mu_s = 1 / 10000 := rfl
    have hmg : mu_g = 9998 / 10000 := rfl
    have h1 : mu_s * (20 * d_s_of (param_alg t ω)) ≤ (1 / 1000 : ℝ) * mu_s := by
      rw [hms]; linarith
    have h2 : mu_g * d_g_of (param_alg t ω) ≤ (1 / 1000 : ℝ) * mu_s := by
      rw [hms, hmg]; linarith
    constructor <;> linarith
  · rw [abs_le]
    have hlo := hl5.2.1.1
    have hhi := hl5.2.1.2
    have h1 : 1 - 1 / 1000 ≤ (1 - 20 * (1 - qProb) * d_s_of (param_alg t ω)) * (1 - d_g_of (param_alg t ω)) := by
      have ha : 1 - 1 / 4000 ≤ 1 - 20 * (1 - qProb) * d_s_of (param_alg t ω) := by
        unfold qProb; linarith
      have hb : 1 - 1 / 4000 ≤ 1 - d_g_of (param_alg t ω) := by linarith
      nlinarith
    have hsg_nn : 0 ≤ h_sg := by norm_num [h_sg, mu_s, mu_g]
    have hprod : h_sg * (1 - 1 / 1000) ≤
        h_sg * (1 - 20 * (1 - qProb) * d_s_of (param_alg t ω)) * (1 - d_g_of (param_alg t ω)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 hsg_nn
    constructor <;> linarith

private lemma greedySet_card_one_of_inj {n : ℕ} [NeZero n] {f : Fin n → ℝ}
    (hinj : ∀ a b : Fin n, a ≠ b → f a ≠ f b) : (greedySet f).1.card = 1 := by
  obtain ⟨a, ha⟩ := (greedySet f).2
  have heq : (greedySet f).1 = {a} := by
    ext b
    simp only [Finset.mem_singleton]
    constructor
    · intro hb
      by_contra hne
      have h1 : f b ≤ f a := (mem_greedySet_iff f a).mp ha b
      have h2 : f a ≤ f b := (mem_greedySet_iff f b).mp hb a
      exact hinj b a hne (le_antisymm h1 h2)
    · rintro rfl; exact ha
  rw [heq, Finset.card_singleton]

private lemma case4_nonempty_sum_eq_gen (s : Finset ℕ) (ω : Ω) :
    ∑ t ∈ s, (if IsCase4 t ω ∧ initState (ω t none) = .s then (1 : ℝ) else 0) =
      ∑ j ∈ subActions, ∑ t ∈ s,
        if IsCase4 t ω ∧ (param_alg t ω).Ms.1 = {j} ∧ initState (ω t none) = .s then (1 : ℝ) else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h4 : IsCase4 t ω
  · obtain ⟨⟨j₀, hj₀, hMs⟩, hMg⟩ := h4
    have hj0_mem : j₀ ∈ subActions := (mem_subActions_iff j₀).mpr hj₀
    have h4' : IsCase4 t ω := ⟨⟨j₀, hj₀, hMs⟩, hMg⟩
    rw [Finset.sum_eq_single j₀]
    · exact if_congr (by simp only [h4', hMs, true_and]) rfl rfl
    · intro j _ hne
      rw [if_neg]; rintro ⟨_, heq, _⟩
      have : j₀ ∈ ({j} : Finset (Action .s)) := (hMs.symm.trans heq) ▸ Finset.mem_singleton_self j₀
      exact hne (Finset.mem_singleton.mp this).symm
    · intro h; exact absurd hj0_mem h
  · rw [if_neg (fun h => h4 h.1)]
    exact (Finset.sum_eq_zero fun j _ => if_neg (fun h => h4 h.1)).symm

private lemma case4_nonempty_sum_eq {n : ℕ} (ω : Ω) :
    ∑ t ∈ Finset.Ico k0 n, (if IsCase4 t ω ∧ initState (ω t none) = .s then (1 : ℝ) else 0) =
      ∑ j ∈ subActions, (case4NonEmptyCount n ω j : ℝ) := by
  rw [case4_nonempty_sum_eq_gen (Finset.Ico k0 n) ω]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold case4NonEmptyCount; rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp

-- Section 9.2: Step 1 — Deterministic Bootstrap Closure (I3 -> I4 -> I2 -> I1 -> I5)

def G_good : Set Ω := G_notie ∩ G_clean ∩ G_mart

private lemma close_Inv3_opt_cr {n : ℕ} {ω : Ω} (hE : ω ∈ E_init) (hG : ω ∈ G_good)
    (hn0 : k0 < n) (hnt : (n : ℕ∞) ≤ tau ω) :
    (T_opt n ω : ℝ) ≤ (3 / 4 : ℝ) * C_opt * (n : ℝ) ^ (1 - theta) ∧
    (T_cr n ω : ℝ) ≤ (3 / 4 : ℝ) * C_cr * (n : ℝ) ^ (1 - theta) := by
  have hn_ge : k0 ≤ n := le_of_lt hn0
  have hclean : ∀ t ∈ Finset.Ico k0 n, B_bad t ω = 0 ∧ D_dbl t ω = 0 := fun t ht =>
    hG.1.2 t (Finset.mem_Ico.mp ht).1 (lt_of_lt_of_le (Nat.cast_lt.mpr (Finset.mem_Ico.mp ht).2) hnt)
  obtain ⟨m, hm_lo, hm_hi⟩ := exists_dyadic_bracket hn_ge
  have hmart := hG.2 m n (Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩)
  have hm_pow : ((kn m : ℝ) ^ (1 - theta)) ≤ (n : ℝ) ^ (1 - theta) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hm_lo) (by norm_num [theta])
  have hk0_pow : (k0 : ℝ) ^ (1 - theta) ≤ (n : ℝ) ^ (1 - theta) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hn_ge) (by norm_num [theta])
  -- Potential decomposition
  have hdecomp : H_pot n ω - H_pot k0 ω =
      (∑ t ∈ Finset.Ico k0 n, if IsCase4 t ω then H_pot (t + 1) ω - H_pot t ω else 0) +
      (∑ t ∈ Finset.Ico k0 n, if ¬ IsCase4 t ω then stepExp t (fun ω' => H_pot (t + 1) ω' - H_pot t ω') ω else 0) +
      ∑ t ∈ Finset.Ico k0 n, D_H t ω := by
    rw [H_pot_sub_k0_eq_sum hn_ge, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hlt : (t : ℕ∞) < tau ω := lt_of_lt_of_le (Nat.cast_lt.mpr (Finset.mem_Ico.mp ht).2) hnt
    unfold D_H
    by_cases h4 : IsCase4 t ω
    · simp [h4]
    · simp [h4, hlt]
  have hp2 := lemma6_part2 hE hnt hclean n (Finset.mem_Icc.mpr ⟨hn_ge, le_rfl⟩)
  have hp3 := lemma6_part3 hE hnt hclean
  -- Bound the non-Case-4 conditional drift sum using Lemma 7
  have hdrift_le : ∑ t ∈ Finset.Ico k0 n,
        (if ¬ IsCase4 t ω then stepExp t (fun ω' => H_pot (t + 1) ω' - H_pot t ω') ω else 0) ≤
      (11 / 10 : ℝ) * C_wait * (n : ℝ) ^ (1 - theta) -
      (1 / 2 : ℝ) * delta_opt * (T_opt n ω : ℝ) -
      (delta_cr - (1 / 2 : ℝ) * delta_cr_tilde) * (T_cr n ω : ℝ) := by
    have hcoef_nn : 0 ≤ (11 / 10 : ℝ) * (1 - theta) * C_wait := by
      have hC := C_wait_bounds; unfold theta; norm_num; linarith
    have hpw : ∀ t ∈ Finset.Ico k0 n,
        (if ¬ IsCase4 t ω then stepExp t (fun ω' => H_pot (t + 1) ω' - H_pot t ω') ω else 0) ≤
        ((11 / 10 : ℝ) * (1 - theta) * C_wait) * (t : ℝ) ^ (-theta) -
        ((1 / 2 : ℝ) * delta_opt) * (if IsOpt t ω then (1 : ℝ) else 0) -
        (delta_cr - (1 / 2 : ℝ) * delta_cr_tilde) * (if IsCrash t ω then (1 : ℝ) else 0) := by
      intro t ht
      have ht0 : k0 ≤ t := (Finset.mem_Ico.mp ht).1
      have hInv := (le_tau_iff n ω).mp hnt t ht
      have hw_nn : 0 ≤ ((11 / 10 : ℝ) * (1 - theta) * C_wait) * (t : ℝ) ^ (-theta) :=
        mul_nonneg hcoef_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      rcases regimes_exhaustive hInv.2.2.2.2.1 hInv.2.2.2.2.2.1 with hw | ho | hc | h4
      · have hdisj := (regimes_disjoint t ω).1 hw
        rw [if_pos hdisj.2.2, if_neg hdisj.1, if_neg hdisj.2.1, mul_zero, mul_zero, sub_zero, sub_zero]
        exact lemma7_wait ht0 hInv.1 hw
      · have hdisj := (regimes_disjoint t ω).2.1 ho
        rw [if_pos hdisj.2, if_pos ho, if_neg hdisj.1, mul_one, mul_zero, sub_zero]
        have hl7 := lemma7_opt ht0 hInv.1 ho
        linarith
      · have hdisj := (regimes_disjoint t ω).2.2 hc
        have hno_opt : ¬ IsOpt t ω := fun ho => (regimes_disjoint t ω).2.1 ho |>.1 hc
        rw [if_pos hdisj, if_neg hno_opt, if_pos hc, mul_zero, sub_zero, mul_one]
        have hl7 := lemma7_crash ht0 hInv.1 hc
        linarith
      · have hno_opt : ¬ IsOpt t ω := fun ho => (regimes_disjoint t ω).2.1 ho |>.2 h4
        have hno_cr : ¬ IsCrash t ω := fun hc => (regimes_disjoint t ω).2.2 hc h4
        rw [if_neg (not_not.mpr h4), if_neg hno_opt, if_neg hno_cr, mul_zero, mul_zero, sub_zero, sub_zero]
        exact hw_nn
    have hsum1 := Finset.sum_le_sum hpw
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
    have hTopt_eq : ∑ t ∈ Finset.Ico k0 n, (if IsOpt t ω then (1 : ℝ) else 0) = (T_opt n ω : ℝ) := by
      unfold T_opt; rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
    have hTcr_eq : ∑ t ∈ Finset.Ico k0 n, (if IsCrash t ω then (1 : ℝ) else 0) = (T_cr n ω : ℝ) := by
      unfold T_cr; rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
    rw [hTopt_eq, hTcr_eq] at hsum1
    have hpow := sum_rpow_neg_theta_le (k := n) k0_pos
    have hmul := mul_le_mul_of_nonneg_left hpow hcoef_nn
    have hCw : (11 / 10 : ℝ) * (1 - theta) * C_wait *
        ((n : ℝ) ^ (1 - theta) / (1 - theta)) = (11 / 10 : ℝ) * C_wait * (n : ℝ) ^ (1 - theta) := by
      have hne : (1 - theta : ℝ) ≠ 0 := by norm_num [theta]
      field_simp [hne]
    linarith only [hsum1, hmul, hCw]
  have hDH_le : ∑ t ∈ Finset.Ico k0 n, D_H t ω ≤ (3 / 10 : ℝ) * C_wait * (n : ℝ) ^ (1 - theta) := by
    have h1 := (abs_le.mp hmart.1).2
    have h2 := mul_le_mul_of_nonneg_left hm_pow (by linarith [C_wait_bounds] : (0 : ℝ) ≤ (3 / 10 : ℝ) * C_wait)
    linarith
  have hH_init_low : H_pot k0 ω + H_low ≤ (1 / 10 : ℝ) * C_wait * (n : ℝ) ^ (1 - theta) := by
    have h1 := hE.2.2.2.2.2.2.2.2.2.2.2.2
    have h2 := H_init_plus_low_le
    rw [← k0_rpow_one_sub_theta] at h2
    have h3 := mul_le_mul_of_nonneg_left hk0_pow (by linarith [C_wait_bounds] : (0 : ℝ) ≤ (1 / 10 : ℝ) * C_wait)
    linarith
  have hcomb : (delta_opt / 2) * (T_opt n ω : ℝ) + (delta_cr_tilde / 2) * (T_cr n ω : ℝ) ≤
      (15 / 10 : ℝ) * C_wait * (n : ℝ) ^ (1 - theta) := by
    have hdt : delta_cr_tilde = delta_cr - betaY * (K_sub : ℝ) * B_max_Y_se := rfl
    have hcr_alg : (delta_cr - (1 / 2 : ℝ) * delta_cr_tilde) * (T_cr n ω : ℝ) -
        betaY * (K_sub : ℝ) * B_max_Y_se * (T_cr n ω : ℝ) =
        (delta_cr_tilde / 2) * (T_cr n ω : ℝ) := by rw [hdt]; ring
    linarith [hdecomp, hp2.2.2.2.2, hp3.2, hdrift_le, hDH_le, hH_init_low, hcr_alg]
  have hdopt_pos : 0 < delta_opt := by linarith [delta_opt_bounds]
  have hdcr_pos : 0 < delta_cr_tilde := by linarith [delta_cr_tilde_bounds]
  have hTopt_34 : (T_opt n ω : ℝ) ≤ (3 / 4 : ℝ) * C_opt * (n : ℝ) ^ (1 - theta) := by
    have h1 : (delta_opt / 2) * (T_opt n ω : ℝ) ≤ (15 / 10 : ℝ) * C_wait * (n : ℝ) ^ (1 - theta) := by
      have hnn : 0 ≤ (delta_cr_tilde / 2) * (T_cr n ω : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    have h2 := (le_div_iff₀' (by linarith : 0 < delta_opt / 2)).mpr h1
    have heq : (15 / 10 : ℝ) * C_wait * (n : ℝ) ^ (1 - theta) / (delta_opt / 2) =
        (3 / 4 : ℝ) * C_opt * (n : ℝ) ^ (1 - theta) := by
      unfold C_opt; have hne : delta_opt ≠ 0 := ne_of_gt hdopt_pos; field_simp [hne]; ring
    linarith
  have hTcr_34 : (T_cr n ω : ℝ) ≤ (3 / 4 : ℝ) * C_cr * (n : ℝ) ^ (1 - theta) := by
    have h1 : (delta_cr_tilde / 2) * (T_cr n ω : ℝ) ≤ (15 / 10 : ℝ) * C_wait * (n : ℝ) ^ (1 - theta) := by
      have hnn : 0 ≤ (delta_opt / 2) * (T_opt n ω : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    have h2 := (le_div_iff₀' (by linarith : 0 < delta_cr_tilde / 2)).mpr h1
    have heq : (15 / 10 : ℝ) * C_wait * (n : ℝ) ^ (1 - theta) / (delta_cr_tilde / 2) =
        (3 / 4 : ℝ) * C_cr * (n : ℝ) ^ (1 - theta) := by
      unfold C_cr; have hne : delta_cr_tilde ≠ 0 := ne_of_gt hdcr_pos; field_simp [hne]; ring
    linarith
  exact ⟨hTopt_34, hTcr_34⟩

private lemma close_Inv3 {n : ℕ} {ω : Ω} (hE : ω ∈ E_init) (hG : ω ∈ G_good)
    (hn0 : k0 < n) (hnt : (n : ℕ∞) ≤ tau ω) :
    Inv3 n ω ∧
    (T_opt n ω : ℝ) ≤ (3 / 4 : ℝ) * C_opt * (n : ℝ) ^ (1 - theta) ∧
    (T_cr n ω : ℝ) ≤ (3 / 4 : ℝ) * C_cr * (n : ℝ) ^ (1 - theta) := by
  have hn_ge : k0 ≤ n := le_of_lt hn0
  have hclean : ∀ t ∈ Finset.Ico k0 n, B_bad t ω = 0 ∧ D_dbl t ω = 0 := fun t ht =>
    hG.1.2 t (Finset.mem_Ico.mp ht).1 (lt_of_lt_of_le (Nat.cast_lt.mpr (Finset.mem_Ico.mp ht).2) hnt)
  obtain ⟨m, hm_lo, hm_hi⟩ := exists_dyadic_bracket hn_ge
  have hmart := hG.2 m n (Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩)
  have hm_pow : ((kn m : ℝ) ^ (1 - theta)) ≤ (n : ℝ) ^ (1 - theta) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hm_lo) (by norm_num [theta])
  have hp3 := lemma6_part3 hE hnt hclean
  obtain ⟨hTopt_34, hTcr_34⟩ := close_Inv3_opt_cr hE hG hn0 hnt
  -- Close T_se using D_se martingale + Lemma 6(3)
  have hTse_le : (T_se n ω : ℝ) ≤ C_se * (n : ℝ) ^ (1 - theta) := by
    have hDse_eq : ∑ t ∈ Finset.Ico k0 n, D_se t ω =
        (∑ t ∈ Finset.Ico k0 n, if IsCase4 t ω ∧ initState (ω t none) = .s then (1 : ℝ) else 0) -
        mu_s * (T_se n ω : ℝ) := by
      have hTse_cast : mu_s * (T_se n ω : ℝ) =
          ∑ t ∈ Finset.Ico k0 n, if IsCase4 t ω then mu_s else 0 := by
        unfold T_se; rw [Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
      rw [hTse_cast, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hlt : (t : ℕ∞) < tau ω := lt_of_lt_of_le (Nat.cast_lt.mpr (Finset.mem_Ico.mp ht).2) hnt
      unfold D_se
      by_cases h4 : IsCase4 t ω <;> by_cases hs : initState (ω t none) = .s <;> simp [hlt, h4, hs]
    have hne_sum : ∑ t ∈ Finset.Ico k0 n, (if IsCase4 t ω ∧ initState (ω t none) = .s then (1 : ℝ) else 0) ≤
        (K_sub : ℝ) * (T_cr n ω : ℝ) := by
      have heq := case4_nonempty_sum_eq (n := n) ω
      calc ∑ t ∈ Finset.Ico k0 n, (if IsCase4 t ω ∧ initState (ω t none) = .s then (1 : ℝ) else 0)
          = ∑ j ∈ subActions, (case4NonEmptyCount n ω j : ℝ) := heq
        _ ≤ ∑ _j ∈ subActions, (T_cr n ω : ℝ) := Finset.sum_le_sum fun j hj => Nat.cast_le.mpr (hp3.1 j hj)
        _ = (K_sub : ℝ) * (T_cr n ω : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, card_subActions]
    have hDse_lb : -((4 / 10 : ℝ) * (K_sub : ℝ) * C_cr * (n : ℝ) ^ (1 - theta)) ≤ ∑ t ∈ Finset.Ico k0 n, D_se t ω := by
      have h1 := (abs_le.mp hmart.2.1).1
      have hcoef : 0 ≤ (4 / 10 : ℝ) * (K_sub : ℝ) * C_cr := by
        have := C_cr_bounds; unfold K_sub; norm_num; linarith
      have h2 := mul_le_mul_of_nonneg_left hm_pow hcoef
      linarith
    have hmu_Tse : mu_s * (T_se n ω : ℝ) ≤ (2 * (K_sub : ℝ) * C_cr) * (n : ℝ) ^ (1 - theta) := by
      have hK_nn : 0 ≤ (K_sub : ℝ) := by norm_num [K_sub]
      have h1 := mul_le_mul_of_nonneg_left hTcr_34 hK_nn
      have hnn : 0 ≤ (K_sub : ℝ) * C_cr * (n : ℝ) ^ (1 - theta) :=
        mul_nonneg (mul_nonneg hK_nn (by linarith [C_cr_bounds])) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      calc mu_s * (T_se n ω : ℝ)
          = (∑ t ∈ Finset.Ico k0 n, if IsCase4 t ω ∧ initState (ω t none) = .s then (1 : ℝ) else 0) -
              ∑ t ∈ Finset.Ico k0 n, D_se t ω := by rw [hDse_eq]; ring
        _ ≤ (K_sub : ℝ) * (T_cr n ω : ℝ) -
              (-((4 / 10 : ℝ) * (K_sub : ℝ) * C_cr * (n : ℝ) ^ (1 - theta))) := sub_le_sub hne_sum hDse_lb
        _ ≤ (2 * (K_sub : ℝ) * C_cr) * (n : ℝ) ^ (1 - theta) := by linarith only [h1, hnn]
    have hdiv := (le_div_iff₀' (by norm_num [mu_s] : 0 < mu_s)).mpr hmu_Tse
    have heq : (2 * (K_sub : ℝ) * C_cr) * (n : ℝ) ^ (1 - theta) / mu_s = C_se * (n : ℝ) ^ (1 - theta) := by
      unfold C_se; ring
    linarith only [hdiv, heq]
  have hTopt_le : (T_opt n ω : ℝ) ≤ C_opt * (n : ℝ) ^ (1 - theta) := by
    have hnn : 0 ≤ C_opt * (n : ℝ) ^ (1 - theta) :=
      mul_nonneg (by linarith [C_opt_bounds]) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith
  have hTcr_le : (T_cr n ω : ℝ) ≤ C_cr * (n : ℝ) ^ (1 - theta) := by
    have hnn : 0 ≤ C_cr * (n : ℝ) ^ (1 - theta) :=
      mul_nonneg (by linarith [C_cr_bounds]) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith
  exact ⟨⟨hTopt_le, hTcr_le, hTse_le⟩, hTopt_34, hTcr_34⟩

private lemma close_Inv4 {n : ℕ} {ω : Ω} (hE : ω ∈ E_init) (hG : ω ∈ G_good)
    (hn0 : k0 < n) (hnt : (n : ℕ∞) ≤ tau ω) (hInv3 : Inv3 n ω) : Inv4 n ω := by
  have hn_ge : k0 ≤ n := le_of_lt hn0
  have hclean : ∀ t ∈ Finset.Ico k0 n, B_bad t ω = 0 ∧ D_dbl t ω = 0 := fun t ht =>
    hG.1.2 t (Finset.mem_Ico.mp ht).1 (lt_of_lt_of_le (Nat.cast_lt.mpr (Finset.mem_Ico.mp ht).2) hnt)
  obtain ⟨m, hm_lo, hm_hi⟩ := exists_dyadic_bracket hn_ge
  have hmart := hG.2 m n (Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩)
  have hm_pow : ((kn m : ℝ) ^ (1 - theta)) ≤ (n : ℝ) ^ (1 - theta) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hm_lo) (by norm_num [theta])
  have hk0_pow : (k0 : ℝ) ^ (1 - theta) ≤ (n : ℝ) ^ (1 - theta) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hn_ge) (by norm_num [theta])
  have hp2 := lemma6_part2 hE hnt hclean
  have hXpos : 0 < X_coord n ω := (hp2 n (Finset.mem_Icc.mpr ⟨hn_ge, le_rfl⟩)).2.1
  have hpw : ∀ t ∈ Finset.Ico k0 n,
      X_coord (t + 1) ω - X_coord t ω ≤
        V_max_g * (if IsOpt t ω then (1 : ℝ) else 0) + c_X_wait * (t : ℝ) ^ (-theta) + D_X t ω := by
    intro t ht
    have ht0 : k0 ≤ t := (Finset.mem_Ico.mp ht).1
    have hlt : (t : ℕ∞) < tau ω := lt_of_lt_of_le (Nat.cast_lt.mpr (Finset.mem_Ico.mp ht).2) hnt
    have hInv := (le_tau_iff n ω).mp hnt t ht
    have hcl := hclean t ht
    have hXt := (hp2 t (Finset.mem_Icc.mpr ⟨ht0, le_of_lt (Finset.mem_Ico.mp ht).2⟩)).2.1
    have hstar := star_bounds hE ht0 (le_of_lt hlt)
    have hcX_nn : 0 ≤ c_X_wait * (t : ℝ) ^ (-theta) :=
      mul_nonneg (by linarith [c_X_wait_bounds]) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hV_nn : 0 ≤ V_max_g := by rw [V_max_g_val]; norm_num
    rcases regimes_exhaustive hInv.2.2.2.2.1 hInv.2.2.2.2.2.1 with hw | ho | hc | h4
    · have hno_opt : ¬ IsOpt t ω := (regimes_disjoint t ω).1 hw |>.1
      rw [if_neg hno_opt, mul_zero, zero_add]
      have hl6 := (lemma6_part1_wait hw hcl.2).2.1
      have hjw := stepExp_J_X_ind_wait ht0 hInv.1 hw
      unfold D_X; rw [if_pos ⟨hlt, hw⟩]; linarith
    · have hnw : ¬ IsWait t ω := fun hw => (regimes_disjoint t ω).1 hw |>.1 ho
      rw [if_pos ho, mul_one]
      have hl6 := (lemma6_part1_opt ho hcl.1 hXt hstar.1).2.1
      unfold D_X; rw [if_neg (fun h => hnw h.2)]; linarith
    · have hnw : ¬ IsWait t ω := fun hw => (regimes_disjoint t ω).1 hw |>.2.1 hc
      have hno_opt : ¬ IsOpt t ω := fun ho => (regimes_disjoint t ω).2.1 ho |>.1 hc
      rw [if_neg hno_opt, mul_zero, zero_add]
      have hl6 := (lemma6_part1_crash hc hcl.1 hXt).1
      unfold D_X; rw [if_neg (fun h => hnw h.2)]; linarith
    · have hnw : ¬ IsWait t ω := fun hw => (regimes_disjoint t ω).1 hw |>.2.2 h4
      have hno_opt : ¬ IsOpt t ω := fun ho => (regimes_disjoint t ω).2.1 ho |>.2 h4
      rw [if_neg hno_opt, mul_zero, zero_add]
      obtain ⟨⟨j₀, hj₀, hMs⟩, hMg⟩ := h4
      have hl6 := (lemma6_part1_case4 ((mem_subActions_iff j₀).mpr hj₀) hMs hMg hcl.1 hXt).1
      unfold D_X; rw [if_neg (fun h => hnw h.2)]; linarith
  have hsum := Finset.sum_le_sum hpw
  rw [← X_coord_sub_k0_eq_sum hn_ge, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hTopt_eq : ∑ t ∈ Finset.Ico k0 n, (if IsOpt t ω then (1 : ℝ) else 0) = (T_opt n ω : ℝ) := by
    unfold T_opt; rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
  rw [hTopt_eq] at hsum
  have h1_le : (1 : ℝ) ≤ (5 / 100 : ℝ) * C_X * (n : ℝ) ^ (1 - theta) := by
    have h1 := one_le_005_CX
    rw [← k0_rpow_one_sub_theta] at h1
    have h2 := mul_le_mul_of_nonneg_left hk0_pow (by linarith [C_X_bounds] : (0 : ℝ) ≤ (5 / 100 : ℝ) * C_X)
    linarith
  have hDX_le : ∑ t ∈ Finset.Ico k0 n, D_X t ω ≤ (1 / 10 : ℝ) * C_X * (n : ℝ) ^ (1 - theta) := by
    have h1 := (abs_le.mp hmart.2.2.1).2
    have h2 := mul_le_mul_of_nonneg_left hm_pow (by linarith [C_X_bounds] : (0 : ℝ) ≤ (1 / 10 : ℝ) * C_X)
    linarith
  have hVt : V_max_g * (T_opt n ω : ℝ) ≤ V_max_g * (C_opt * (n : ℝ) ^ (1 - theta)) :=
    mul_le_mul_of_nonneg_left hInv3.1 (by rw [V_max_g_val]; norm_num)
  have hpow := mul_le_mul_of_nonneg_left (sum_rpow_neg_theta_le (k := n) k0_pos) (by linarith [c_X_wait_bounds] : 0 ≤ c_X_wait)
  have hCX_eq : V_max_g * (C_opt * (n : ℝ) ^ (1 - theta)) + c_X_wait * ((n : ℝ) ^ (1 - theta) / (1 - theta)) =
      (1 / 2 : ℝ) * C_X * (n : ℝ) ^ (1 - theta) := by unfold C_X; ring
  have hCX_nn : 0 ≤ C_X * (n : ℝ) ^ (1 - theta) :=
    mul_nonneg (by linarith [C_X_bounds]) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact ⟨hXpos, by linarith [hE.2.2.2.2.2.2.2.2.1]⟩

private lemma close_Inv2_sub {n : ℕ} {ω : Ω} (hE : ω ∈ E_init) (hG : ω ∈ G_good)
    (hn0 : k0 < n) (hnt : (n : ℕ∞) ≤ tau ω) (hInv3 : Inv3 n ω) :
    ∀ j ∈ subActions, (N_alg n ω ⟨.s, j⟩ : ℝ) ≤ c_sub_plus * (n : ℝ) ^ (1 - theta) := by
  have hn_ge : k0 ≤ n := le_of_lt hn0
  have hclean : ∀ t ∈ Finset.Ico k0 n, B_bad t ω = 0 ∧ D_dbl t ω = 0 := fun t ht =>
    hG.1.2 t (Finset.mem_Ico.mp ht).1 (lt_of_lt_of_le (Nat.cast_lt.mpr (Finset.mem_Ico.mp ht).2) hnt)
  obtain ⟨m, hm_lo, hm_hi⟩ := exists_dyadic_bracket hn_ge
  have hmart := hG.2 m n (Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩)
  have hm_pow : ((kn m : ℝ) ^ (1 - theta)) ≤ (n : ℝ) ^ (1 - theta) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hm_lo) (by norm_num [theta])
  have hk0_pow : (k0 : ℝ) ^ (1 - theta) ≤ (n : ℝ) ^ (1 - theta) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hn_ge) (by norm_num [theta])
  have hp3 := (lemma6_part3 hE hnt hclean).1
  have hTopt_eq : ∑ t ∈ Finset.Ico k0 n, (if IsOpt t ω then (1 : ℝ) else 0) = (T_opt n ω : ℝ) := by
    unfold T_opt; rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
  have hTcr_eq : ∑ t ∈ Finset.Ico k0 n, (if IsCrash t ω then (1 : ℝ) else 0) = (T_cr n ω : ℝ) := by
    unfold T_cr; rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
  intro j hj
  have hpw : ∀ t ∈ Finset.Ico k0 n,
      firstVisitInd (param_alg t ω) (ω t) ⟨.s, j⟩ ≤
        (2 * c_sub_max) * (t : ℝ) ^ (-theta) + D_sa ⟨.s, j⟩ t ω +
        (if IsOpt t ω then (1 : ℝ) else 0) + (if IsCrash t ω then (1 : ℝ) else 0) +
        (if IsCase4 t ω ∧ (param_alg t ω).Ms.1 = {j} ∧ initState (ω t none) = .s then (1 : ℝ) else 0) := by
    intro t ht
    have ht0 : k0 ≤ t := (Finset.mem_Ico.mp ht).1
    have hlt : (t : ℕ∞) < tau ω := lt_of_lt_of_le (Nat.cast_lt.mpr (Finset.mem_Ico.mp ht).2) hnt
    have hInv := (le_tau_iff n ω).mp hnt t ht
    have hcl := hclean t ht
    have hcs_nn : 0 ≤ (2 * c_sub_max) * (t : ℝ) ^ (-theta) :=
      mul_nonneg (by linarith [c_sub_max_bounds]) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hI_le1 : firstVisitInd (param_alg t ω) (ω t) ⟨.s, j⟩ ≤ 1 := by
      unfold firstVisitInd; split_ifs <;> norm_num
    have hcase_nn : 0 ≤ (if IsCase4 t ω ∧ (param_alg t ω).Ms.1 = {j} ∧ initState (ω t none) = .s then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    rcases regimes_exhaustive hInv.2.2.2.2.1 hInv.2.2.2.2.2.1 with hw | ho | hc | h4
    · have hdisj := (regimes_disjoint t ω).1 hw
      have h1 := (wait_pHit_bounds ht0 hInv.1 hw).2.1 j hj
      unfold D_sa; rw [if_pos ⟨hlt, hw⟩, if_neg hdisj.1, if_neg hdisj.2.1]; linarith
    · have hnw : ¬ IsWait t ω := fun hw => (regimes_disjoint t ω).1 hw |>.1 ho
      unfold D_sa; rw [if_neg (fun h => hnw h.2), if_pos ho]
      have hcr_nn : 0 ≤ (if IsCrash t ω then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
    · have hnw : ¬ IsWait t ω := fun hw => (regimes_disjoint t ω).1 hw |>.2.1 hc
      unfold D_sa; rw [if_neg (fun h => hnw h.2), if_pos hc]
      have hopt_nn : 0 ≤ (if IsOpt t ω then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
    · have hnw : ¬ IsWait t ω := fun hw => (regimes_disjoint t ω).1 hw |>.2.2 h4
      obtain ⟨⟨j₀, hj₀, hMs⟩, hMg⟩ := h4
      have h4' : IsCase4 t ω := ⟨⟨j₀, hj₀, hMs⟩, hMg⟩
      have hnv := (case4_not_visited ((mem_subActions_iff j₀).mpr hj₀) hMs hMg hcl.1).2 j hj
      unfold D_sa; rw [if_neg (fun h => hnw h.2)]
      have hopt_nn : 0 ≤ (if IsOpt t ω then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have hcr_nn : 0 ≤ (if IsCrash t ω then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have heq_if : (if IsCase4 t ω ∧ (param_alg t ω).Ms.1 = {j} ∧ initState (ω t none) = .s then (1 : ℝ) else 0) =
          if (param_alg t ω).Ms.1 = {j} ∧ initState (ω t none) = .s then 1 else 0 :=
        if_congr (by simp only [h4', true_and]) rfl rfl
      linarith
  have hsum := Finset.sum_le_sum hpw
  rw [← N_alg_sub_k0_eq_sum hn_ge, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hTopt_eq, hTcr_eq] at hsum
  have hc4_eq : ∑ t ∈ Finset.Ico k0 n,
      (if IsCase4 t ω ∧ (param_alg t ω).Ms.1 = {j} ∧ initState (ω t none) = .s then (1 : ℝ) else 0) =
      (case4NonEmptyCount n ω j : ℝ) := by
    unfold case4NonEmptyCount; rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
  rw [hc4_eq] at hsum
  have hinit : (N_alg k0 ω ⟨.s, j⟩ : ℝ) ≤ (1 / 4 : ℝ) * c_sub_plus * (n : ℝ) ^ (1 - theta) := by
    have h1 := (hE.2.2.2.2.2.2.1 j hj).2
    have h2 := mul_le_mul_of_nonneg_left hk0_pow (by linarith [c_sub_plus_bounds] : (0 : ℝ) ≤ (1 / 4 : ℝ) * c_sub_plus)
    linarith only [h1, h2]
  have hD_le : ∑ t ∈ Finset.Ico k0 n, D_sa ⟨.s, j⟩ t ω ≤ (1 / 10 : ℝ) * c_sub_plus * (n : ℝ) ^ (1 - theta) := by
    have h1 := (abs_le.mp (hmart.2.2.2.2.2.2 j hj)).2
    have h2 := mul_le_mul_of_nonneg_left hm_pow (by linarith [c_sub_plus_bounds] : (0 : ℝ) ≤ (1 / 10 : ℝ) * c_sub_plus)
    linarith only [h1, h2]
  have hpow := mul_le_mul_of_nonneg_left (sum_rpow_neg_theta_le (k := n) k0_pos)
    (by linarith [c_sub_max_bounds] : (0 : ℝ) ≤ 2 * c_sub_max)
  have hmj : (case4NonEmptyCount n ω j : ℝ) ≤ (T_cr n ω : ℝ) := Nat.cast_le.mpr (hp3 j hj)
  have hsp_ge : (2 * c_sub_max) * ((n : ℝ) ^ (1 - theta) / (1 - theta)) +
      C_opt * (n : ℝ) ^ (1 - theta) + 2 * (C_cr * (n : ℝ) ^ (1 - theta)) ≤
      (1 / 2 : ℝ) * c_sub_plus * (n : ℝ) ^ (1 - theta) := by
    have hcr_nn : 0 ≤ C_cr * (n : ℝ) ^ (1 - theta) :=
      mul_nonneg (by linarith [C_cr_bounds]) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hK_eq : (1 / 2 : ℝ) * c_sub_plus * (n : ℝ) ^ (1 - theta) =
        (2 * c_sub_max) * ((n : ℝ) ^ (1 - theta) / (1 - theta)) +
        C_opt * (n : ℝ) ^ (1 - theta) + ((K_sub : ℝ) + 1) * (C_cr * (n : ℝ) ^ (1 - theta)) := by
      unfold c_sub_plus; ring
    have hK_ge : (2 : ℝ) ≤ (K_sub : ℝ) + 1 := by norm_num [K_sub]
    rw [hK_eq]
    nlinarith only [hcr_nn, hK_ge]
  have hsp_nn : 0 ≤ c_sub_plus * (n : ℝ) ^ (1 - theta) :=
    mul_nonneg (by linarith [c_sub_plus_bounds]) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  linarith only [hsum, hinit, hD_le, hpow, hmj, hsp_ge, hsp_nn, hInv3.1, hInv3.2.1]

private lemma close_Inv2_cyc {n : ℕ} {ω : Ω} (hE : ω ∈ E_init) (hG : ω ∈ G_good)
    (hn0 : k0 < n) (hnt : (n : ℕ∞) ≤ tau ω) (hInv3 : Inv3 n ω) :
    (N_alg n ω ⟨.g, 0⟩ : ℝ) ≤ c_cyc_plus * (n : ℝ) ^ (1 - theta) := by
  have hn_ge : k0 ≤ n := le_of_lt hn0
  have hclean : ∀ t ∈ Finset.Ico k0 n, B_bad t ω = 0 ∧ D_dbl t ω = 0 := fun t ht =>
    hG.1.2 t (Finset.mem_Ico.mp ht).1 (lt_of_lt_of_le (Nat.cast_lt.mpr (Finset.mem_Ico.mp ht).2) hnt)
  obtain ⟨m, hm_lo, hm_hi⟩ := exists_dyadic_bracket hn_ge
  have hmart := hG.2 m n (Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩)
  have hm_pow : ((kn m : ℝ) ^ (1 - theta)) ≤ (n : ℝ) ^ (1 - theta) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hm_lo) (by norm_num [theta])
  have hk0_pow : (k0 : ℝ) ^ (1 - theta) ≤ (n : ℝ) ^ (1 - theta) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hn_ge) (by norm_num [theta])
  have hTopt_eq : ∑ t ∈ Finset.Ico k0 n, (if IsOpt t ω then (1 : ℝ) else 0) = (T_opt n ω : ℝ) := by
    unfold T_opt; rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
  have hTcr_eq : ∑ t ∈ Finset.Ico k0 n, (if IsCrash t ω then (1 : ℝ) else 0) = (T_cr n ω : ℝ) := by
    unfold T_cr; rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
  -- Cycle action (g, 0)
  have hpw : ∀ t ∈ Finset.Ico k0 n,
      firstVisitInd (param_alg t ω) (ω t) ⟨.g, 0⟩ ≤
        c_cyc_max * (t : ℝ) ^ (-theta) + D_sa ⟨.g, 0⟩ t ω +
        (if IsOpt t ω then (1 : ℝ) else 0) + (if IsCrash t ω then (1 : ℝ) else 0) := by
    intro t ht
    have ht0 : k0 ≤ t := (Finset.mem_Ico.mp ht).1
    have hlt : (t : ℕ∞) < tau ω := lt_of_lt_of_le (Nat.cast_lt.mpr (Finset.mem_Ico.mp ht).2) hnt
    have hInv := (le_tau_iff n ω).mp hnt t ht
    have hcl := hclean t ht
    have hcc_nn : 0 ≤ c_cyc_max * (t : ℝ) ^ (-theta) :=
      mul_nonneg (by linarith [c_cyc_max_bounds]) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hI_le1 : firstVisitInd (param_alg t ω) (ω t) ⟨.g, 0⟩ ≤ 1 := by
      unfold firstVisitInd; split_ifs <;> norm_num
    rcases regimes_exhaustive hInv.2.2.2.2.1 hInv.2.2.2.2.2.1 with hw | ho | hc | h4
    · have hdisj := (regimes_disjoint t ω).1 hw
      have h1 := (wait_pHit_bounds ht0 hInv.1 hw).1
      unfold D_sa; rw [if_pos ⟨hlt, hw⟩, if_neg hdisj.1, if_neg hdisj.2.1]; linarith
    · have hnw : ¬ IsWait t ω := fun hw => (regimes_disjoint t ω).1 hw |>.1 ho
      unfold D_sa; rw [if_neg (fun h => hnw h.2), if_pos ho]
      have hcr_nn : 0 ≤ (if IsCrash t ω then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
    · have hnw : ¬ IsWait t ω := fun hw => (regimes_disjoint t ω).1 hw |>.2.1 hc
      unfold D_sa; rw [if_neg (fun h => hnw h.2), if_pos hc]
      have hopt_nn : 0 ≤ (if IsOpt t ω then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
    · have hnw : ¬ IsWait t ω := fun hw => (regimes_disjoint t ω).1 hw |>.2.2 h4
      obtain ⟨⟨j₀, hj₀, hMs⟩, hMg⟩ := h4
      have hnv := (case4_not_visited ((mem_subActions_iff j₀).mpr hj₀) hMs hMg hcl.1).1
      unfold D_sa; rw [if_neg (fun h => hnw h.2), hnv]
      have hopt_nn : 0 ≤ (if IsOpt t ω then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have hcr_nn : 0 ≤ (if IsCrash t ω then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
  have hsum := Finset.sum_le_sum hpw
  rw [← N_alg_sub_k0_eq_sum hn_ge, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, hTopt_eq, hTcr_eq] at hsum
  have hinit : (N_alg k0 ω ⟨.g, 0⟩ : ℝ) ≤ (1 / 4 : ℝ) * c_cyc_plus * (n : ℝ) ^ (1 - theta) := by
    have h1 := hE.2.2.2.2.2.1
    have h2 := mul_le_mul_of_nonneg_left hk0_pow (by linarith [c_cyc_plus_bounds] : (0 : ℝ) ≤ (1 / 4 : ℝ) * c_cyc_plus)
    linarith only [h1, h2]
  have hD_le : ∑ t ∈ Finset.Ico k0 n, D_sa ⟨.g, 0⟩ t ω ≤ (1 / 10 : ℝ) * c_cyc_plus * (n : ℝ) ^ (1 - theta) := by
    have h1 := (abs_le.mp hmart.2.2.2.2.2.1).2
    have h2 := mul_le_mul_of_nonneg_left hm_pow (by linarith [c_cyc_plus_bounds] : (0 : ℝ) ≤ (1 / 10 : ℝ) * c_cyc_plus)
    linarith only [h1, h2]
  have hpow := mul_le_mul_of_nonneg_left (sum_rpow_neg_theta_le (k := n) k0_pos)
    (by linarith [c_cyc_max_bounds] : (0 : ℝ) ≤ c_cyc_max)
  have hcp_ge : c_cyc_max * ((n : ℝ) ^ (1 - theta) / (1 - theta)) +
      C_opt * (n : ℝ) ^ (1 - theta) + C_cr * (n : ℝ) ^ (1 - theta) ≤
      (1 / 2 : ℝ) * c_cyc_plus * (n : ℝ) ^ (1 - theta) := by
    have hcm_nn : 0 ≤ c_cyc_max * ((n : ℝ) ^ (1 - theta) / (1 - theta)) :=
      mul_nonneg (by linarith [c_cyc_max_bounds])
        (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num [theta]))
    have heq : (1 / 2 : ℝ) * c_cyc_plus * (n : ℝ) ^ (1 - theta) =
        2 * (c_cyc_max * ((n : ℝ) ^ (1 - theta) / (1 - theta))) +
        C_opt * (n : ℝ) ^ (1 - theta) + C_cr * (n : ℝ) ^ (1 - theta) := by
      unfold c_cyc_plus; ring
    linarith only [hcm_nn, heq]
  have hcp_nn : 0 ≤ c_cyc_plus * (n : ℝ) ^ (1 - theta) :=
    mul_nonneg (by linarith [c_cyc_plus_bounds]) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  linarith only [hsum, hinit, hD_le, hpow, hcp_ge, hcp_nn, hInv3.1, hInv3.2.1]

private lemma close_Inv2 {n : ℕ} {ω : Ω} (hE : ω ∈ E_init) (hG : ω ∈ G_good)
    (hn0 : k0 < n) (hnt : (n : ℕ∞) ≤ tau ω) (hInv3 : Inv3 n ω) : Inv2 n ω :=
  ⟨close_Inv2_sub hE hG hn0 hnt hInv3, close_Inv2_cyc hE hG hn0 hnt hInv3⟩

private lemma close_Inv1_lin {n m : ℕ} {ω : Ω} (hn_ge : k0 ≤ n) (hnt : (n : ℕ∞) ≤ tau ω)
    (hm_le : (kn m : ℝ) ≤ (n : ℝ))
    (hTnw_eq : ∑ t ∈ Finset.Ico k0 n, (if ¬ IsWait t ω then (1 : ℝ) else 0) = (T_nw n ω : ℝ))
    (p : SA) (c_lin : ℝ) (hc_nn : 0 ≤ c_lin) (hc_le1 : c_lin ≤ 1)
    (hclose : ∀ t ∈ Finset.Ico k0 n, IsWait t ω → |pHit (param_alg t ω) p - c_lin| ≤ (1 / 1000 : ℝ) * c_lin)
    (hinit : |((N_alg k0 ω p : ℝ) - c_lin * (k0 : ℝ))| ≤ (5 / 100 : ℝ) * c_lin * (k0 : ℝ))
    (hmart_p : |∑ t ∈ Finset.Ico k0 n, D_sa p t ω| ≤ (2 / 100 : ℝ) * c_lin * (kn m : ℝ))
    (hTnw_c : (T_nw n ω : ℝ) ≤ (1 / 1000 : ℝ) * c_lin * (n : ℝ)) :
    (92 / 100 : ℝ) * c_lin * (n : ℝ) ≤ (N_alg n ω p : ℝ) ∧
      (N_alg n ω p : ℝ) ≤ (108 / 100 : ℝ) * c_lin * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le k0_pos hn_ge)
  have hk0_le : (k0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_ge
  have hdiff_eq : (N_alg n ω p : ℝ) - c_lin * (n : ℝ) =
      ((N_alg k0 ω p : ℝ) - c_lin * (k0 : ℝ)) +
      (∑ t ∈ Finset.Ico k0 n, D_sa p t ω) +
      (∑ t ∈ Finset.Ico k0 n, if IsWait t ω then pHit (param_alg t ω) p - c_lin else
        firstVisitInd (param_alg t ω) (ω t) p - c_lin) := by
    have hsub := N_alg_sub_k0_eq_sum hn_ge ω p
    have hc_sum : c_lin * (n : ℝ) - c_lin * (k0 : ℝ) = ∑ _t ∈ Finset.Ico k0 n, c_lin := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn_ge]; ring
    have hterm : (∑ t ∈ Finset.Ico k0 n, firstVisitInd (param_alg t ω) (ω t) p) -
        (∑ _t ∈ Finset.Ico k0 n, c_lin) =
        (∑ t ∈ Finset.Ico k0 n, D_sa p t ω) +
        (∑ t ∈ Finset.Ico k0 n, if IsWait t ω then pHit (param_alg t ω) p - c_lin else
          firstVisitInd (param_alg t ω) (ω t) p - c_lin) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hlt : (t : ℕ∞) < tau ω := lt_of_lt_of_le (Nat.cast_lt.mpr (Finset.mem_Ico.mp ht).2) hnt
      unfold D_sa
      by_cases hw : IsWait t ω <;> simp [hlt, hw]
    calc (N_alg n ω p : ℝ) - c_lin * (n : ℝ)
        = ((N_alg k0 ω p : ℝ) - c_lin * (k0 : ℝ)) +
          ((∑ t ∈ Finset.Ico k0 n, firstVisitInd (param_alg t ω) (ω t) p) -
            ∑ _t ∈ Finset.Ico k0 n, c_lin) := by rw [← hsub, ← hc_sum]; ring
      _ = ((N_alg k0 ω p : ℝ) - c_lin * (k0 : ℝ)) +
          (∑ t ∈ Finset.Ico k0 n, D_sa p t ω) +
          (∑ t ∈ Finset.Ico k0 n, if IsWait t ω then pHit (param_alg t ω) p - c_lin else
            firstVisitInd (param_alg t ω) (ω t) p - c_lin) := by rw [hterm]; ring
  have hrem_abs : |∑ t ∈ Finset.Ico k0 n, if IsWait t ω then pHit (param_alg t ω) p - c_lin else
      firstVisitInd (param_alg t ω) (ω t) p - c_lin| ≤
      (1 / 1000 : ℝ) * c_lin * (n : ℝ) + (T_nw n ω : ℝ) := by
    calc |∑ t ∈ Finset.Ico k0 n, _|
        ≤ ∑ t ∈ Finset.Ico k0 n, |if IsWait t ω then pHit (param_alg t ω) p - c_lin else
            firstVisitInd (param_alg t ω) (ω t) p - c_lin| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.Ico k0 n, ((1 / 1000 : ℝ) * c_lin + if ¬ IsWait t ω then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun t ht => ?_
          by_cases hw : IsWait t ω
          · rw [if_pos hw, if_neg (not_not.mpr hw), add_zero]; exact hclose t ht hw
          · rw [if_neg hw, if_pos hw]
            have hI : 0 ≤ firstVisitInd (param_alg t ω) (ω t) p ∧
                firstVisitInd (param_alg t ω) (ω t) p ≤ 1 := by unfold firstVisitInd; split_ifs <;> norm_num
            have habs : |firstVisitInd (param_alg t ω) (ω t) p - c_lin| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith
            linarith
      _ = (∑ _t ∈ Finset.Ico k0 n, (1 / 1000 : ℝ) * c_lin) + (T_nw n ω : ℝ) := by
          rw [Finset.sum_add_distrib, hTnw_eq]
      _ ≤ (1 / 1000 : ℝ) * c_lin * (n : ℝ) + (T_nw n ω : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn_ge]
          have hnn : 0 ≤ (1 / 1000 : ℝ) * c_lin * (k0 : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
          linarith only [hnn]
  have hinit' : |(N_alg k0 ω p : ℝ) - c_lin * (k0 : ℝ)| ≤ (5 / 100 : ℝ) * c_lin * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hk0_le (by linarith : 0 ≤ (5 / 100 : ℝ) * c_lin); linarith only [hinit, this]
  have hmart' : |∑ t ∈ Finset.Ico k0 n, D_sa p t ω| ≤ (2 / 100 : ℝ) * c_lin * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm_le (by linarith : 0 ≤ (2 / 100 : ℝ) * c_lin); linarith only [hmart_p, this]
  have hdev : |(N_alg n ω p : ℝ) - c_lin * (n : ℝ)| ≤ (8 / 100 : ℝ) * c_lin * (n : ℝ) := by
    have hnn : 0 ≤ c_lin * (n : ℝ) := mul_nonneg hc_nn (le_of_lt hn_pos)
    calc |(N_alg n ω p : ℝ) - c_lin * (n : ℝ)|
        = |(((N_alg k0 ω p : ℝ) - c_lin * (k0 : ℝ)) + ∑ t ∈ Finset.Ico k0 n, D_sa p t ω) +
            ∑ t ∈ Finset.Ico k0 n, if IsWait t ω then pHit (param_alg t ω) p - c_lin else
              firstVisitInd (param_alg t ω) (ω t) p - c_lin| := by rw [hdiff_eq]
      _ ≤ |((N_alg k0 ω p : ℝ) - c_lin * (k0 : ℝ)) + ∑ t ∈ Finset.Ico k0 n, D_sa p t ω| +
            |∑ t ∈ Finset.Ico k0 n, if IsWait t ω then pHit (param_alg t ω) p - c_lin else
              firstVisitInd (param_alg t ω) (ω t) p - c_lin| := abs_add_le _ _
      _ ≤ (|(N_alg k0 ω p : ℝ) - c_lin * (k0 : ℝ)| + |∑ t ∈ Finset.Ico k0 n, D_sa p t ω|) +
            ((1 / 1000 : ℝ) * c_lin * (n : ℝ) + (T_nw n ω : ℝ)) :=
          add_le_add (abs_add_le _ _) hrem_abs
      _ ≤ ((5 / 100 : ℝ) * c_lin * (n : ℝ) + (2 / 100 : ℝ) * c_lin * (n : ℝ)) +
            ((1 / 1000 : ℝ) * c_lin * (n : ℝ) + (1 / 1000 : ℝ) * c_lin * (n : ℝ)) :=
          add_le_add (add_le_add hinit' hmart') (add_le_add le_rfl hTnw_c)
      _ ≤ (8 / 100 : ℝ) * c_lin * (n : ℝ) := by linarith only [hnn]
  have hbd := abs_le.mp hdev
  exact ⟨by linarith only [hbd.1], by linarith only [hbd.2]⟩

private lemma close_Inv1 {n : ℕ} {ω : Ω} (hE : ω ∈ E_init) (hG : ω ∈ G_good)
    (hn0 : k0 < n) (hnt : (n : ℕ∞) ≤ tau ω) (hInv2 : Inv2 n ω) (hInv3 : Inv3 n ω) : Inv1 n ω := by
  have hn_ge : k0 ≤ n := le_of_lt hn0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le k0_pos hn_ge)
  obtain ⟨m, hm_lo, hm_hi⟩ := exists_dyadic_bracket hn_ge
  have hmart := hG.2 m n (Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩)
  have hm_le : (kn m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hm_lo
  have hk0_le : (k0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_ge
  -- n^(1 - theta) <= n / 10^33
  have hpow_tiny : (n : ℝ) ^ (1 - theta) ≤ (n : ℝ) / (10 : ℝ) ^ 33 := by
    have h1 : (n : ℝ) ^ (1 - theta) = (n : ℝ) * (n : ℝ) ^ (-theta) := by
      rw [← Real.rpow_one_add' (le_of_lt hn_pos) (by norm_num [theta] : (1 : ℝ) + (-theta) ≠ 0)]
      congr 1
    have h2 : (n : ℝ) ^ (-theta) ≤ 1 / (10 : ℝ) ^ 33 := by
      rw [← k0_rpow_neg_three_fifths, Real.rpow_neg (le_of_lt hn_pos), Real.rpow_neg (Nat.cast_nonneg k0)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr k0_pos) _)
        (Real.rpow_le_rpow (Nat.cast_nonneg k0) hk0_le (by norm_num [theta]))
    rw [h1]
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt hn_pos)
    linarith [show (n : ℝ) * (1 / (10 : ℝ) ^ 33) = (n : ℝ) / (10 : ℝ) ^ 33 by ring]
  -- Non-wait count T_nw <= (1/1000) * mu_s * n
  have hTnw_eq : ∑ t ∈ Finset.Ico k0 n, (if ¬ IsWait t ω then (1 : ℝ) else 0) = (T_nw n ω : ℝ) := by
    unfold T_nw T_opt T_cr T_se; push_cast
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hInv := (le_tau_iff n ω).mp hnt t ht
    rcases regimes_exhaustive hInv.2.2.2.2.1 hInv.2.2.2.2.2.1 with hw | ho | hc | h4
    · have hd := (regimes_disjoint t ω).1 hw; simp [hw, hd.1, hd.2.1, hd.2.2]
    · have hd := (regimes_disjoint t ω).2.1 ho
      have hnw : ¬ IsWait t ω := fun hw => (regimes_disjoint t ω).1 hw |>.1 ho
      simp [hnw, ho, hd.1, hd.2]
    · have hd := (regimes_disjoint t ω).2.2 hc
      have hnw : ¬ IsWait t ω := fun hw => (regimes_disjoint t ω).1 hw |>.2.1 hc
      have hno : ¬ IsOpt t ω := fun ho => (regimes_disjoint t ω).2.1 ho |>.1 hc
      simp [hnw, hno, hc, hd]
    · have hnw : ¬ IsWait t ω := fun hw => (regimes_disjoint t ω).1 hw |>.2.2 h4
      have hno : ¬ IsOpt t ω := fun ho => (regimes_disjoint t ω).2.1 ho |>.2 h4
      have hnc : ¬ IsCrash t ω := fun hc => (regimes_disjoint t ω).2.2 hc h4
      simp [hnw, hno, hnc, h4]
  have hTnw_tiny : (T_nw n ω : ℝ) ≤ (1 / 1000 : ℝ) * mu_s * (n : ℝ) := by
    have h1 : (T_nw n ω : ℝ) ≤ C_T * (n : ℝ) ^ (1 - theta) := by
      unfold T_nw C_T; push_cast; linarith [hInv3.1, hInv3.2.1, hInv3.2.2]
    have h2 : C_T * (n : ℝ) ^ (1 - theta) ≤ 9601 * ((n : ℝ) / (10 : ℝ) ^ 33) := by
      have hCT := C_T_bounds
      have hnn : 0 ≤ (n : ℝ) ^ (1 - theta) := Real.rpow_nonneg (le_of_lt hn_pos) _
      nlinarith
    have h3 : 9601 * ((n : ℝ) / (10 : ℝ) ^ 33) ≤ (1 / 1000 : ℝ) * mu_s * (n : ℝ) := by
      have hc : (9601 : ℝ) / (10 : ℝ) ^ 33 ≤ (1 / 1000 : ℝ) * mu_s := by norm_num [mu_s]
      have := mul_le_mul_of_nonneg_right hc (le_of_lt hn_pos)
      linarith [show 9601 * ((n : ℝ) / (10 : ℝ) ^ 33) = (9601 / (10 : ℝ) ^ 33) * (n : ℝ) by ring]
    linarith
  have hTnw_tiny_g : (T_nw n ω : ℝ) ≤ (1 / 1000 : ℝ) * h_sg * (n : ℝ) := by
    have hle : mu_s ≤ h_sg := by norm_num [mu_s, h_sg, mu_g]
    nlinarith
  have hs0_bd := close_Inv1_lin hn_ge hnt hm_le hTnw_eq ⟨.s, 0⟩ mu_s (by norm_num [mu_s]) (by norm_num [mu_s])
    (fun t ht hw => (wait_pHit_s0_g1_close (Finset.mem_Ico.mp ht).1 ((le_tau_iff n ω).mp hnt t ht).1 hw).1)
    (by rw [abs_le]; constructor <;> linarith [hE.1, hE.2.1])
    hmart.2.2.2.1 hTnw_tiny
  have hg1_bd := close_Inv1_lin hn_ge hnt hm_le hTnw_eq ⟨.g, 1⟩ h_sg (by norm_num [h_sg, mu_s, mu_g]) (by norm_num [h_sg, mu_s, mu_g])
    (fun t ht hw => (wait_pHit_s0_g1_close (Finset.mem_Ico.mp ht).1 ((le_tau_iff n ω).mp hnt t ht).1 hw).2)
    (by rw [abs_le]; constructor <;> linarith [hE.2.2.1, hE.2.2.2.1])
    hmart.2.2.2.2.1 hTnw_tiny_g
  -- Bound N_state n .s and N_state n .g using Inv2
  have hNs_ub : (N_state n ω .s : ℝ) ≤ (11 / 10 : ℝ) * mu_s * (n : ℝ) := by
    rw [N_state_s_eq, Nat.cast_add, Nat.cast_sum]
    have hsub : ∑ j ∈ subActions, (N_alg n ω ⟨.s, j⟩ : ℝ) ≤ (2 / 100 : ℝ) * mu_s * (n : ℝ) := by
      calc ∑ j ∈ subActions, (N_alg n ω ⟨.s, j⟩ : ℝ)
          ≤ ∑ _j ∈ subActions, (c_sub_plus * (n : ℝ) ^ (1 - theta)) := Finset.sum_le_sum hInv2.1
        _ = (K_sub : ℝ) * (c_sub_plus * (n : ℝ) ^ (1 - theta)) := by
            rw [Finset.sum_const, nsmul_eq_mul, card_subActions]
        _ ≤ 30 * ((n : ℝ) / (10 : ℝ) ^ 33) := by
            have h1 := c_sub_plus_bounds; unfold K_sub
            have hnn : 0 ≤ (n : ℝ) ^ (1 - theta) := Real.rpow_nonneg (le_of_lt hn_pos) _
            norm_num; nlinarith only [h1.2, hpow_tiny, hnn]
        _ ≤ (2 / 100 : ℝ) * mu_s * (n : ℝ) := by
            have hc : (30 : ℝ) / (10 : ℝ) ^ 33 ≤ (2 / 100 : ℝ) * mu_s := by norm_num [mu_s]
            have hmul := mul_le_mul_of_nonneg_right hc (le_of_lt hn_pos)
            linarith only [hmul, show 30 * ((n : ℝ) / (10 : ℝ) ^ 33) = (30 / (10 : ℝ) ^ 33) * (n : ℝ) by ring]
    linarith only [hs0_bd.2, hsub]
  have hNg_ub : (N_state n ω .g : ℝ) ≤ (11 / 10 : ℝ) * h_sg * (n : ℝ) := by
    rw [N_state_g_eq, Nat.cast_add]
    have hg0 : (N_alg n ω ⟨.g, 0⟩ : ℝ) ≤ (2 / 100 : ℝ) * h_sg * (n : ℝ) := by
      calc (N_alg n ω ⟨.g, 0⟩ : ℝ)
          ≤ c_cyc_plus * (n : ℝ) ^ (1 - theta) := hInv2.2
        _ ≤ 6 * ((n : ℝ) / (10 : ℝ) ^ 33) := by
            have h1 := c_cyc_plus_bounds
            have hnn : 0 ≤ (n : ℝ) ^ (1 - theta) := Real.rpow_nonneg (le_of_lt hn_pos) _
            nlinarith only [h1.2, hpow_tiny, hnn]
        _ ≤ (2 / 100 : ℝ) * h_sg * (n : ℝ) := by
            have hc : (6 : ℝ) / (10 : ℝ) ^ 33 ≤ (2 / 100 : ℝ) * h_sg := by norm_num [h_sg, mu_s, mu_g]
            have hmul := mul_le_mul_of_nonneg_right hc (le_of_lt hn_pos)
            linarith only [hmul, show 6 * ((n : ℝ) / (10 : ℝ) ^ 33) = (6 / (10 : ℝ) ^ 33) * (n : ℝ) by ring]
    linarith only [hg1_bd.2, hg0]
  have hmu_n : 0 ≤ mu_s * (n : ℝ) := mul_nonneg (by norm_num [mu_s]) (le_of_lt hn_pos)
  have hsg_n : 0 ≤ h_sg * (n : ℝ) := mul_nonneg (by norm_num [h_sg, mu_s, mu_g]) (le_of_lt hn_pos)
  exact ⟨by linarith only [hs0_bd.1, hmu_n], hNs_ub, by linarith only [hg1_bd.1, hsg_n], hNg_ub⟩

private lemma close_Inv5 {n : ℕ} {ω : Ω} (hE : ω ∈ E_init) (hG : ω ∈ G_good)
    (hn0 : k0 < n) (hnt : (n : ℕ∞) ≤ tau ω) (hInv1 : Inv1 n ω) (hInv2 : Inv2 n ω) : Inv5 n ω := by
  have hn_ge : k0 ≤ n := le_of_lt hn0
  have hn1 : 1 ≤ n := le_trans k0_pos hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  obtain ⟨_, hg0_pos, hg1_pos, hsj_pos⟩ := counts_pos_of_E_init hE hn_ge
  -- Show E_notie_cond n ω holds
  have hEnt : E_notie_cond n ω := by
    refine ⟨fun j hj => ⟨hsj_pos j ((mem_subActions_iff j).mpr hj), ?_⟩, hg0_pos, hg1_pos⟩
    have hpow_tiny : (n : ℝ) ^ (1 - theta) ≤ (n : ℝ) / (10 : ℝ) ^ 33 := by
      have h1 : (n : ℝ) ^ (1 - theta) = (n : ℝ) * (n : ℝ) ^ (-theta) := by
        rw [← Real.rpow_one_add' (le_of_lt hn_pos) (by norm_num [theta] : (1 : ℝ) + (-theta) ≠ 0)]
        congr 1
      have h2 : (n : ℝ) ^ (-theta) ≤ 1 / (10 : ℝ) ^ 33 := by
        rw [← k0_rpow_neg_three_fifths, Real.rpow_neg (le_of_lt hn_pos), Real.rpow_neg (Nat.cast_nonneg k0)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr k0_pos) _)
          (Real.rpow_le_rpow (Nat.cast_nonneg k0) (Nat.cast_le.mpr hn_ge) (by norm_num [theta]))
      rw [h1]
      have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt hn_pos)
      linarith [show (n : ℝ) * (1 / (10 : ℝ) ^ 33) = (n : ℝ) / (10 : ℝ) ^ 33 by ring]
    have hltR : (N_alg n ω ⟨.s, j⟩ : ℝ) < (N_alg n ω ⟨.s, 0⟩ : ℝ) := by
      have h1 := hInv2.1 j ((mem_subActions_iff j).mpr hj)
      have h2 := hInv1.1
      have hsp := c_sub_plus_bounds
      have hc : (3 / 2 : ℝ) / (10 : ℝ) ^ 33 < (9 / 10 : ℝ) * mu_s := by norm_num [mu_s]
      have hmul := mul_lt_mul_of_pos_right hc hn_pos
      have hnn : 0 ≤ (n : ℝ) ^ (1 - theta) := Real.rpow_nonneg (le_of_lt hn_pos) _
      nlinarith
    exact_mod_cast hltR
  have hNT : NoTieAt n ω := hG.1.1 n hn1 hEnt
  have hMs1 : (param_alg n ω).Ms.1.card = 1 := greedySet_card_one_of_inj hNT.1
  have hMg1 : (param_alg n ω).Mg.1.card = 1 := by
    refine greedySet_card_one_of_inj fun a b hab => ?_
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact hNT.2
    · exact Ne.symm hNT.2
    · exact absurd rfl hab
  have hW_ne : W_coord n ω ≠ 0 := by
    unfold W_coord
    have hNne : (N_alg n ω ⟨.g, 0⟩ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hQg1 : Q_alg n ω ⟨.g, 1⟩ = r_e := Q_alg_g1_eq_re n ω hg1_pos
    have hQne : Q_alg n ω ⟨.g, 0⟩ - r_e ≠ 0 := sub_ne_zero.mpr (by rw [← hQg1]; exact hNT.2)
    exact mul_ne_zero hNne hQne
  have hBD : k0 < n → B_bad (n - 1) ω = 0 ∧ D_dbl (n - 1) ω = 0 := fun _ =>
    hG.1.2 (n - 1) (by omega) (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hnt)
  exact ⟨hMs1, hMg1, hW_ne, hBD⟩

-- Step 1: E_init ∩ G_good ⊆ {tau = ⊤}
lemma bootstrap_closure : E_init ∩ G_good ⊆ {ω : Ω | tau ω = ⊤} := by
  rintro ω ⟨hE, hG⟩
  show tau ω = ⊤
  by_contra hne
  obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, tau ω = n := Option.ne_none_iff_exists'.mp hne
  have hk0_lt : k0 < n := by
    have hlt := k0_lt_tau_of_E_init hE
    rw [hn_eq] at hlt
    exact_mod_cast hlt
  have hnt : (n : ℕ∞) ≤ tau ω := by rw [hn_eq]
  have hInv3 := (close_Inv3 hE hG hk0_lt hnt).1
  have hInv4 := close_Inv4 hE hG hk0_lt hnt hInv3
  have hInv2 := close_Inv2 hE hG hk0_lt hnt hInv3
  have hInv1 := close_Inv1 hE hG hk0_lt hnt hInv2 hInv3
  have hInv5 := close_Inv5 hE hG hk0_lt hnt hInv1 hInv2
  have hall : AllInv n ω := ⟨hInv1, hInv2, hInv3, hInv4, hInv5⟩
  -- Contradicts definition of tau ω = n!
  unfold tau at hn_eq
  by_cases hex : ∃ k : ℕ, k0 ≤ k ∧ ¬ AllInv k ω
  · rw [dif_pos hex] at hn_eq
    have hn_find : Nat.find hex = n := ENat.coe_inj.mp hn_eq
    exact (Nat.find_spec hex).2 (hn_find.symm ▸ hall)
  · rw [dif_neg hex] at hn_eq
    exact absurd hn_eq (WithTop.top_ne_coe)

-- Section 9.3: Step 2 — Positive trapping probability

lemma measurableSet_tau_eq_top : MeasurableSet {ω : Ω | tau ω = ⊤} := by
  have heq : {ω : Ω | tau ω = ⊤} = ⋂ k : ℕ, {ω : Ω | (k : ℕ∞) < tau ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h k; rw [h]; exact WithTop.coe_lt_top k
    · intro h
      by_contra hne
      obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hne
      have hlt := h n
      rw [hn] at hlt
      exact lt_irrefl _ hlt
  rw [heq]
  exact MeasurableSet.iInter fun k => measurableSet_lt_tau k

lemma trapping_probability_lb :
    ENNReal.ofReal (1 / 2) * μ E_init ≤ μ {ω : Ω | tau ω = ⊤} := by
  have hbad : μ (E_init ∩ G_goodᶜ) ≤ ENNReal.ofReal (1 / 2) * μ E_init := by
    have hsub : E_init ∩ G_goodᶜ ⊆ G_notieᶜ ∪ ((E_init ∩ G_cleanᶜ) ∪ (E_init ∩ G_martᶜ)) := by
      rintro ω ⟨hE, hnot⟩
      by_cases h1 : ω ∈ G_notie
      · by_cases h2 : ω ∈ G_clean
        · right; right; exact ⟨hE, fun h3 => hnot ⟨⟨h1, h2⟩, h3⟩⟩
        · right; left; exact ⟨hE, h2⟩
      · left; exact h1
    have hu1 := le_trans (measure_mono hsub) (measure_union_le (μ := μ) _ _)
    have hu2 := measure_union_le (μ := μ) (E_init ∩ G_cleanᶜ) (E_init ∩ G_martᶜ)
    calc μ (E_init ∩ G_goodᶜ)
        ≤ μ G_notieᶜ + (μ (E_init ∩ G_cleanᶜ) + μ (E_init ∩ G_martᶜ)) := le_trans hu1 (add_le_add_left hu2 _)
      _ ≤ 0 + (ENNReal.ofReal (1 / 3) * μ E_init + ENNReal.ofReal (1 / (10 : ℝ) ^ 100) * μ E_init) :=
            add_le_add (le_of_eq lemma3_no_tie) (add_le_add lemma8_bad_explore lemma9_martingales)
      _ = ENNReal.ofReal (1 / 3 + 1 / (10 : ℝ) ^ 100) * μ E_init := by
            rw [zero_add, ← add_mul, ENNReal.ofReal_add (by norm_num) (by positivity)]
      _ ≤ ENNReal.ofReal (1 / 2) * μ E_init :=
            mul_le_mul_right' (ENNReal.ofReal_le_ofReal (by norm_num)) _
  have hcov : E_init ⊆ {ω : Ω | tau ω = ⊤} ∪ (E_init ∩ G_goodᶜ) := by
    intro ω hE
    by_cases hG : ω ∈ G_good
    · exact Or.inl (bootstrap_closure ⟨hE, hG⟩)
    · exact Or.inr ⟨hE, hG⟩
  have hle : μ E_init ≤ μ {ω : Ω | tau ω = ⊤} + ENNReal.ofReal (1 / 2) * μ E_init :=
    le_trans (le_trans (measure_mono hcov) (measure_union_le (μ := μ) _ _)) (add_le_add_left hbad _)
  have hhalf : μ E_init = ENNReal.ofReal (1 / 2) * μ E_init + ENNReal.ofReal (1 / 2) * μ E_init := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hfin : ENNReal.ofReal (1 / 2) * μ E_init ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ E_init)
  have hle' : ENNReal.ofReal (1 / 2) * μ E_init + ENNReal.ofReal (1 / 2) * μ E_init ≤
      μ {ω : Ω | tau ω = ⊤} + ENNReal.ofReal (1 / 2) * μ E_init := by
    calc ENNReal.ofReal (1 / 2) * μ E_init + ENNReal.ofReal (1 / 2) * μ E_init
        = μ E_init := hhalf.symm
      _ ≤ μ {ω : Ω | tau ω = ⊤} + ENNReal.ofReal (1 / 2) * μ E_init := hle
  exact (ENNReal.add_le_add_iff_right hfin).mp hle'

lemma trapping_probability_pos : 0 < μ {ω : Ω | tau ω = ⊤} :=
  lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' lemma10_reachability.ne')
    trapping_probability_lb

-- Section 9.4: Step 3 — Non-convergence on {tau = ⊤} and Main Theorem 1

lemma exists_wait_ge_of_tau_eq_top {ω : Ω} (htau : tau ω = ⊤) (N : ℕ) :
    ∃ k ≥ max N k0, IsWait k ω := by
  -- Choose opaque M >= max N k0 large enough so that C_T * (2 * M)^(1 - theta) < M
  obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, M = max (max N k0) (10 ^ 15 + k0) := ⟨_, rfl⟩
  have hM_ge_max : max N k0 ≤ M := hM_eq ▸ le_max_left _ _
  have hM_ge_k0 : k0 ≤ M := le_trans (le_max_right N k0) hM_ge_max
  have hM_ge_15 : 10 ^ 15 ≤ M := hM_eq ▸ le_trans (Nat.le_add_right _ _) (le_max_right _ _)
  clear hM_eq
  have h2M_lt : (2 * M : ℕ∞) < tau ω := by rw [htau]; exact WithTop.coe_lt_top _
  have hInv_2M := allInv_of_lt_tau (by omega : k0 ≤ 2 * M) h2M_lt
  -- If every k in [M, 2 * M) were non-wait, then T_nw (2 * M) >= M, contradiction!
  by_contra hno
  push_neg at hno
  have hTnw_ge : M ≤ T_nw (2 * M) ω := by
    have hcard : M = ∑ _t ∈ Finset.Ico M (2 * M), 1 := by simp; omega
    have hsub : Finset.Ico M (2 * M) ⊆ Finset.Ico k0 (2 * M) :=
      Finset.Ico_subset_Ico hM_ge_k0 le_rfl
    have hTnw_sum : T_nw (2 * M) ω = ∑ t ∈ Finset.Ico k0 (2 * M), if ¬ IsWait t ω then 1 else 0 := by
      unfold T_nw T_opt T_cr T_se
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hInv := allInv_of_lt_tau (Finset.mem_Ico.mp ht).1 (by rw [htau]; exact WithTop.coe_lt_top _)
      rcases regimes_exhaustive hInv.2.2.2.2.1 hInv.2.2.2.2.2.1 with hw | ho | hc | h4
      · have hd := (regimes_disjoint t ω).1 hw; simp [hw, hd.1, hd.2.1, hd.2.2]
      · have hd := (regimes_disjoint t ω).2.1 ho
        have hnw : ¬ IsWait t ω := fun hw => (regimes_disjoint t ω).1 hw |>.1 ho
        simp [hnw, ho, hd.1, hd.2]
      · have hd := (regimes_disjoint t ω).2.2 hc
        have hnw : ¬ IsWait t ω := fun hw => (regimes_disjoint t ω).1 hw |>.2.1 hc
        have hno' : ¬ IsOpt t ω := fun ho => (regimes_disjoint t ω).2.1 ho |>.1 hc
        simp [hnw, hno', hc, hd]
      · have hnw : ¬ IsWait t ω := fun hw => (regimes_disjoint t ω).1 hw |>.2.2 h4
        have hno' : ¬ IsOpt t ω := fun ho => (regimes_disjoint t ω).2.1 ho |>.2 h4
        have hnc : ¬ IsCrash t ω := fun hc => (regimes_disjoint t ω).2.2 hc h4
        simp [hnw, hno', hnc, h4]
    rw [hTnw_sum]
    calc M = ∑ _t ∈ Finset.Ico M (2 * M), 1 := hcard
      _ = ∑ t ∈ Finset.Ico M (2 * M), if ¬ IsWait t ω then 1 else 0 :=
            Finset.sum_congr rfl fun t ht => by
              have ht1 : max N k0 ≤ t := le_trans hM_ge_max (Finset.mem_Ico.mp ht).1
              rw [if_pos (hno t ht1)]
      _ ≤ ∑ t ∈ Finset.Ico k0 (2 * M), if ¬ IsWait t ω then 1 else 0 :=
            Finset.sum_le_sum_of_subset hsub
  have hTnw_le : (T_nw (2 * M) ω : ℝ) ≤ C_T * ((2 * M : ℕ) : ℝ) ^ (1 - theta) := by
    have h1 : (T_nw (2 * M) ω : ℝ) = (T_opt (2 * M) ω : ℝ) + (T_cr (2 * M) ω : ℝ) + (T_se (2 * M) ω : ℝ) := by
      unfold T_nw; push_cast; ring
    have h2 : C_T * ((2 * M : ℕ) : ℝ) ^ (1 - theta) =
        C_opt * ((2 * M : ℕ) : ℝ) ^ (1 - theta) + C_cr * ((2 * M : ℕ) : ℝ) ^ (1 - theta) +
        C_se * ((2 * M : ℕ) : ℝ) ^ (1 - theta) := by unfold C_T; ring
    linarith only [h1, h2, hInv_2M.2.2.1.1, hInv_2M.2.2.1.2.1, hInv_2M.2.2.1.2.2]
  have hM_ge : (10 : ℝ) ^ 15 ≤ (M : ℝ) := by exact_mod_cast hM_ge_15
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 15 by positivity]
  have h2M_pos : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by push_cast; linarith
  have h2M_pow : ((2 * M : ℕ) : ℝ) ^ (1 - theta) ≤ ((2 * M : ℕ) : ℝ) / (10 : ℝ) ^ 9 := by
    have h1 : ((2 * M : ℕ) : ℝ) ^ (1 - theta) = ((2 * M : ℕ) : ℝ) * ((2 * M : ℕ) : ℝ) ^ (-theta) := by
      rw [← Real.rpow_one_add' (le_of_lt h2M_pos) (by norm_num [theta] : (1 : ℝ) + (-theta) ≠ 0)]
      congr 1
    have h2 : ((2 * M : ℕ) : ℝ) ^ (-theta) ≤ 1 / (10 : ℝ) ^ 9 := by
      rw [Real.rpow_neg (le_of_lt h2M_pos), one_div]
      refine inv_anti₀ (by positivity) ?_
      have hge15 : (10 : ℝ) ^ 15 ≤ ((2 * M : ℕ) : ℝ) := by push_cast; linarith
      have hpow := Real.rpow_le_rpow (by positivity) hge15 (by norm_num [theta] : (0 : ℝ) ≤ theta)
      have heq9 : ((10 : ℝ) ^ 15) ^ theta = (10 : ℝ) ^ 9 := by
        rw [← Real.rpow_natCast (10 : ℝ) 15, ← Real.rpow_mul (by norm_num)]
        have : ((15 : ℕ) : ℝ) * theta = (9 : ℕ) := by norm_num [theta]
        rw [this, Real.rpow_natCast]
      linarith
    rw [h1]
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt h2M_pos)
    linarith [show ((2 * M : ℕ) : ℝ) * (1 / (10 : ℝ) ^ 9) = ((2 * M : ℕ) : ℝ) / (10 : ℝ) ^ 9 by ring]
  have hM_le_Tnw : (M : ℝ) ≤ (T_nw (2 * M) ω : ℝ) := Nat.cast_le.mpr hTnw_ge
  have hCT := C_T_bounds
  have hnn : 0 ≤ ((2 * M : ℕ) : ℝ) ^ (1 - theta) := Real.rpow_nonneg (le_of_lt h2M_pos) _
  have h2M_cast : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
  have h2M_pow' : ((2 * M : ℕ) : ℝ) ^ (1 - theta) ≤ 2 * (M : ℝ) / (10 : ℝ) ^ 9 := by
    calc ((2 * M : ℕ) : ℝ) ^ (1 - theta)
        ≤ ((2 * M : ℕ) : ℝ) / (10 : ℝ) ^ 9 := h2M_pow
      _ = 2 * (M : ℝ) / (10 : ℝ) ^ 9 := by rw [h2M_cast]
  nlinarith only [hM_le_Tnw, hTnw_le, h2M_pow', hCT.2, hM_pos, hnn]

lemma no_convergence_on_trapped {ω : Ω} (htau : tau ω = ⊤) :
    (∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N, 9005 / 199 - ε ≤ supNorm (V_bellman (pi_alg k ω)) V_star) ∧
    ¬ Filter.Tendsto (fun k => supNorm (V_bellman (pi_alg k ω)) V_star) Filter.atTop (nhds 0) := by
  have hlim : ∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N, 9005 / 199 - ε ≤ supNorm (V_bellman (pi_alg k ω)) V_star := by
    intro ε hε N
    let C_v : ℝ := (2 * B_max / (1 - gamma)) * c_eps
    have hCv_pos : 0 < C_v := by
      dsimp only [C_v]; rw [B_max_val]; unfold gamma c_eps c_eps_s; norm_num
    obtain ⟨M, hM⟩ := exists_nat_gt (C_v / ε)
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_trans (div_pos hCv_pos hε) hM
    let N' := max N (M ^ 2 + 1)
    obtain ⟨k, hk_ge, hw⟩ := exists_wait_ge_of_tau_eq_top htau N'
    have hk_ge_N : N ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk_ge)
    have hk_ge_k0 : k0 ≤ k := le_trans (le_max_right _ _) hk_ge
    have hk_ge_M2 : M ^ 2 ≤ k := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk_ge))
    have hInv := allInv_of_lt_tau hk_ge_k0 (by rw [htau]; exact WithTop.coe_lt_top _)
    have ⟨hes, heg, _⟩ := eps_bounds_of_Inv1 hk_ge_k0 hInv.1
    have hpi_s : 1 - pi_alg k ω .s 0 ≤ c_eps * (k : ℝ) ^ (-theta) := by
      change 1 - policyOf (param_alg k ω) .s 0 ≤ _
      unfold policyOf paramGreedy
      rw [hw.1]; simp only [Finset.mem_singleton, ↓reduceIte, Finset.card_singleton, Nat.cast_one, div_one, mul_one]
      have hnn : 0 ≤ paramEps (param_alg k ω) .s / (Fintype.card (Action .s) : ℝ) :=
        div_nonneg (le_of_lt (paramEps_pos _ _)) (Nat.cast_nonneg _)
      unfold c_eps; linarith
    have hpi_g : 1 - pi_alg k ω .g 1 ≤ c_eps * (k : ℝ) ^ (-theta) := by
      change 1 - policyOf (param_alg k ω) .g 1 ≤ _
      unfold policyOf paramGreedy
      rw [hw.2]; simp only [Finset.mem_singleton, ↓reduceIte, Finset.card_singleton, Nat.cast_one, div_one, mul_one]
      have hnn : 0 ≤ paramEps (param_alg k ω) .g / (Fintype.card (Action .g) : ℝ) :=
        div_nonneg (le_of_lt (paramEps_pos _ _)) (Nat.cast_nonneg _)
      have hcg : c_eps_g ≤ c_eps := by norm_num [c_eps, c_eps_g, c_eps_s]
      have h1 := mul_le_mul_of_nonneg_right hcg (Real.rpow_nonneg (Nat.cast_nonneg k) (-theta))
      linarith
    have hsim := simulation_lemma_V (isStochasticPolicy_policyOf (param_alg k ω)) 0 1 hpi_s hpi_g
    have hsim_g : |V_bellman (pi_alg k ω) .g - V_wait .g| ≤ C_v * (k : ℝ) ^ (-theta) := by
      have h1 := abs_sub_le_supNorm (V_bellman (pi_alg k ω)) V_wait .g
      have heq : (2 * B_max / (1 - gamma)) * (c_eps * (k : ℝ) ^ (-theta)) = C_v * (k : ℝ) ^ (-theta) := by
        dsimp only [C_v]; ring
      exact le_trans h1 (by simpa [V_wait, pi_wait, heq] using hsim)
    have hkr_le : (k : ℝ) ^ (-theta) ≤ (M : ℝ)⁻¹ := by
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le k0_pos hk_ge_k0)
      rw [Real.rpow_neg (le_of_lt hkpos)]
      refine inv_anti₀ hM_pos ?_
      have hM2_le : (M : ℝ) ^ (2 : ℕ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_M2
      have h1 : (M : ℝ) ≤ ((M : ℝ) ^ (2 : ℕ)) ^ theta := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
          have : 1 ≤ M := by
            have : (0 : ℝ) < (M : ℝ) := hM_pos
            exact Nat.pos_of_ne_zero (by intro h0; subst h0; simp at this)
          exact_mod_cast this
        rw [← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_mul (le_of_lt hM_pos)]
        have h2 : (M : ℝ) ^ (1 : ℝ) ≤ (M : ℝ) ^ (((2 : ℕ) : ℝ) * theta) :=
          Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num [theta])
        simpa using h2
      exact le_trans h1 (Real.rpow_le_rpow (sq_nonneg _) hM2_le (by norm_num [theta]))
    have herr_le : C_v * (k : ℝ) ^ (-theta) ≤ ε := by
      calc C_v * (k : ℝ) ^ (-theta)
          ≤ C_v * (M : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hkr_le (le_of_lt hCv_pos)
        _ = C_v / (M : ℝ) := by rw [div_eq_mul_inv]
        _ ≤ ε := by
            rw [div_le_iff₀ hM_pos]
            have := (div_lt_iff₀ hε).mp hM
            linarith
    have hgap : V_star .g - V_wait .g = 9005 / 199 := V_star_gap_wait
    have hdiff_g : 9005 / 199 - ε ≤ |V_bellman (pi_alg k ω) .g - V_star .g| := by
      have h1 := (abs_le.mp hsim_g).2
      have h2 : 9005 / 199 - ε ≤ V_star .g - V_bellman (pi_alg k ω) .g := by linarith
      have h3 : V_star .g - V_bellman (pi_alg k ω) .g ≤ |V_bellman (pi_alg k ω) .g - V_star .g| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    exact ⟨k, hk_ge_N, le_trans hdiff_g (abs_sub_le_supNorm (V_bellman (pi_alg k ω)) V_star .g)⟩
  refine ⟨hlim, fun htend => ?_⟩
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend 1 zero_lt_one
  obtain ⟨k, hk, hbig⟩ := hlim 1 zero_lt_one N
  have hlt := hN k hk
  rw [Real.dist_eq, sub_zero] at hlt
  have hnn := le_abs_self (supNorm (V_bellman (pi_alg k ω)) V_star)
  linarith

-- Theorem 1: Main Disproof of FRL-123
theorem theorem1_disproof :
    μ {ω : Ω | Filter.Tendsto (fun k => supNorm (V_bellman (pi_alg k ω)) V_star)
        Filter.atTop (nhds 0)} ≤ 1 - ENNReal.ofReal (1 / 2) * μ E_init ∧
    μ {ω : Ω | Filter.Tendsto (fun k => supNorm (V_bellman (pi_alg k ω)) V_star)
        Filter.atTop (nhds 0)} < 1 := by
  have hsub : {ω : Ω | Filter.Tendsto (fun k => supNorm (V_bellman (pi_alg k ω)) V_star)
      Filter.atTop (nhds 0)} ⊆ {ω : Ω | tau ω = ⊤}ᶜ := by
    intro ω htend htau
    exact (no_convergence_on_trapped htau).2 htend
  have hcompl : μ {ω : Ω | tau ω = ⊤}ᶜ = 1 - μ {ω : Ω | tau ω = ⊤} := by
    rw [measure_compl measurableSet_tau_eq_top (measure_ne_top μ _), measure_univ]
  have hle : μ {ω : Ω | Filter.Tendsto (fun k => supNorm (V_bellman (pi_alg k ω)) V_star)
      Filter.atTop (nhds 0)} ≤ 1 - ENNReal.ofReal (1 / 2) * μ E_init := by
    calc μ {ω : Ω | Filter.Tendsto (fun k => supNorm (V_bellman (pi_alg k ω)) V_star)
            Filter.atTop (nhds 0)}
        ≤ μ {ω : Ω | tau ω = ⊤}ᶜ := measure_mono hsub
      _ = 1 - μ {ω : Ω | tau ω = ⊤} := hcompl
      _ ≤ 1 - ENNReal.ofReal (1 / 2) * μ E_init := tsub_le_tsub_left trapping_probability_lb 1
  have hpos : 0 < ENNReal.ofReal (1 / 2) * μ E_init :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' lemma10_reachability.ne'
  have hlt1 : 1 - ENNReal.ofReal (1 / 2) * μ E_init < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
  exact ⟨hle, lt_of_le_of_lt hle hlt1⟩

end MainTheoremSection

-- Section 9.5: Public Certificate Targets (Theorem 1 + Lemmas 1-10)

namespace Certificate

def specMainDisproof : Prop :=
  (1 / 2 ≤ gamma ∧ gamma < 1) ∧
  (0 < theta ∧ theta ≤ 1) ∧
  (∀ x : State, 0 < mu0 x) ∧
  (∀ π : Policy, IsStochasticPolicy π → ∀ x : State, V_bellman π x ≤ V_star x) ∧
  (0 < μ E_init) ∧
  (ENNReal.ofReal (1 / 2) * μ E_init ≤ μ {ω : Ω | tau ω = ⊤}) ∧
  (∀ ω : Ω, tau ω = ⊤ →
    (∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N, 9005 / 199 - ε ≤ supNorm (V_bellman (pi_alg k ω)) V_star) ∧
    ¬ Filter.Tendsto (fun k => supNorm (V_bellman (pi_alg k ω)) V_star) Filter.atTop (nhds 0)) ∧
  μ {ω : Ω | Filter.Tendsto (fun k => supNorm (V_bellman (pi_alg k ω)) V_star)
      Filter.atTop (nhds 0)} ≤ 1 - ENNReal.ofReal (1 / 2) * μ E_init ∧
  μ {ω : Ω | Filter.Tendsto (fun k => supNorm (V_bellman (pi_alg k ω)) V_star)
      Filter.atTop (nhds 0)} < 1

theorem checkedMainDisproof : specMainDisproof :=
  ⟨⟨by norm_num [gamma], gamma_mem.2⟩,
   ⟨by norm_num [theta], by norm_num [theta]⟩,
   fun x => by cases x <;> norm_num [mu0, mu_s, mu_g, mu_perp],
   fun _ hπ x => V_bellman_le_V_star hπ x,
   lemma10_reachability,
   trapping_probability_lb,
   fun _ htau => no_convergence_on_trapped htau,
   theorem1_disproof.1,
   theorem1_disproof.2⟩

def specLemma1 : Prop :=
  V_star .g = 10000 / 199 ∧
  V_wait .g = r_e ∧
  V_star .g - V_wait .g = 9005 / 199 ∧
  (∀ π : Policy, IsStochasticPolicy π → ∀ x : State, V_bellman π x ≤ V_star x) ∧
  (∀ {S : ℕ → State} {A : (m : ℕ) → Action (S m)} {noise : ℕ → ℝ},
    (∀ m, ValidTransition (S m) (A m) (S (m + 1))) → (∀ m, |noise m| ≤ eta) →
    ∑' m : ℕ, gamma ^ m * realizedReward (S m) (A m) (noise m) ≤ superharmonicV (S 0)) ∧
  (∀ {R : ℕ → ℝ}, (∀ m, |R m| ≤ R_max) →
    (∀ i < 219, r_g - eta ≤ R (2 * i)) → (∀ i < 219, 0 ≤ R (2 * i + 1)) →
    r_e + 1 < ∑' m : ℕ, gamma ^ m * R m ∧ q_s_star + 1 < gamma * ∑' m : ℕ, gamma ^ m * R m)

theorem checkedLemma1 : specLemma1 :=
  ⟨V_star_g_eq, V_wait_g_eq, V_star_gap_wait,
   fun _ hπ x => V_bellman_le_V_star hπ x,
   fun ht hn => pathwise_return_le_superharmonic ht hn,
   fun h1 h2 h3 => ⟨opt_prefix_438_lb h1 h2 h3, opt_prefix_438_s0_lb h1 h2 h3⟩⟩

def specLemma2 : Prop :=
  (∀ {π : Policy}, IsStochasticPolicy π → ∀ (a_s : Action .s) (a_g : Action .g) {eps_max : ℝ},
    1 - π .s a_s ≤ eps_max → 1 - π .g a_g ≤ eps_max →
    supNorm (V_bellman π) (V_bellman (detPolicy a_s a_g)) ≤ (2 * B_max / (1 - gamma)) * eps_max) ∧
  (∀ {π : Policy}, IsStochasticPolicy π → ∀ (a_s : Action .s) (a_g : Action .g) {eps_max : ℝ},
    1 - π .s a_s ≤ eps_max → 1 - π .g a_g ≤ eps_max → ∀ p : SA,
    |Q_bellman π p - Q_bellman (detPolicy a_s a_g) p| ≤ C_sim * eps_max)

theorem checkedLemma2 : specLemma2 :=
  ⟨@simulation_lemma_V, @simulation_lemma_Q⟩

def specLemma3 : Prop :=
  μ G_notieᶜ = 0

theorem checkedLemma3 : specLemma3 :=
  lemma3_no_tie

def specLemma4 : Prop :=
  ∀ {k₀ N : ℕ}, k₀ ≤ N →
    ∀ {A : Set Ω}, MeasurableSet A →
    (∀ ω₁ ω₂ : Ω, (∀ t < k₀, ω₁ t = ω₂ t) → (ω₁ ∈ A ↔ ω₂ ∈ A)) →
    ∀ {D : ℕ → Ω → ℝ} {R : ℝ}, 0 < R →
    (∀ t, Measurable (D t)) →
    (∀ t, DependsOnPrefix (t + 1) (D t)) →
    (∀ t ω, |D t ω| ≤ R) →
    (∀ t ω, stepExp t (D t) ω = 0) →
    ∀ {u v : ℝ}, 0 < u → 0 < v →
    μ (A ∩ {ω : Ω |
      (∃ k ∈ Finset.Icc k₀ N, u ≤ |∑ t ∈ Finset.Ico k₀ k, D t ω|) ∧
      (∑ t ∈ Finset.Ico k₀ N, stepExp t (fun ω' => (D t ω') ^ 2) ω) ≤ v}) ≤
    ENNReal.ofReal (2 * Real.exp (-(u ^ 2 / (2 * (v + R * u / 3))))) * μ A

theorem checkedLemma4 : specLemma4 :=
  @freedman_ineq

def specLemma5 : Prop :=
  (∀ {θ : PolicyParam}, θ.Ms.1 = {0} → θ.Mg.1 = {1} →
    (mu_s * (1 - 20 * d_s_of θ) ≤ pHit θ ⟨.s, 0⟩ ∧ pHit θ ⟨.s, 0⟩ ≤ mu_s + mu_g * d_g_of θ) ∧
    (h_sg * (1 - 20 * (1 - qProb) * d_s_of θ) * (1 - d_g_of θ) ≤ pHit θ ⟨.g, 1⟩ ∧ pHit θ ⟨.g, 1⟩ ≤ h_sg) ∧
    pHit θ ⟨.g, 0⟩ ≤ h_sg * d_g_of θ ∧
    (∀ j : Action .s, j ≠ 0 → pHit θ ⟨.s, j⟩ ≤ (mu_s + mu_g * d_g_of θ) * d_s_of θ / (1 - d_g_of θ))) ∧
  (∀ {θ : PolicyParam}, θ.Ms.1 = {0} → θ.Mg.1 = {0} →
    (h_sg * (1 - 20 * d_s_of θ) * (1 - d_g_of θ) ≤ pHit θ ⟨.g, 0⟩ ∧ pHit θ ⟨.g, 0⟩ ≤ h_sg) ∧
    (∀ j : Action .s, j ≠ 0 →
      (h_sg - mu_g * d_g_of θ) / (lam_hit + d_g_of θ / d_s_of θ) ≤ pHit θ ⟨.s, j⟩ ∧
        pHit θ ⟨.s, j⟩ ≤ h_sg)) ∧
  (∀ {θ : PolicyParam} {j₀ : Action .s}, j₀ ≠ 0 → θ.Ms.1 = {j₀} → θ.Mg.1 = {0} →
    (h_g_cr * (1 - d_g_of θ) ≤ pHit θ ⟨.g, 0⟩ ∧ pHit θ ⟨.g, 0⟩ ≤ h_sg) ∧
    pHit θ ⟨.s, j₀⟩ ≤ h_sg ∧
    (∀ j : Action .s, j ≠ 0 → j ≠ j₀ → pHit θ ⟨.s, j⟩ ≤ h_sg * d_s_of θ / (1 - qProb)))

theorem checkedLemma5 : specLemma5 :=
  ⟨fun hs hg => by
      have h := lemma5_wait hs hg
      exact ⟨h.1, h.2.1, h.2.2.1.2, fun j hj => (h.2.2.2 j hj).2⟩,
   fun hs hg => lemma5_opt hs hg,
   fun hj₀ hs hg => lemma5_crash hj₀ hs hg⟩

open Classical in
def specLemma6 : Prop :=
  ∀ {n : ℕ} {ω : Ω}, ω ∈ E_init → (n : ℕ∞) ≤ tau ω →
    (∀ t ∈ Finset.Ico k0 n, B_bad t ω = 0 ∧ D_dbl t ω = 0) →
    (∀ k ∈ Finset.Icc k0 n,
      X_coord k0 ω ≤ X_coord k ω ∧ 0 < X_coord k ω ∧
      -(r_e + B_max) ≤ W_coord k ω ∧
      (∀ j ∈ subActions, E_coord k ω j < J_max) ∧
      -H_pot k ω ≤ H_low) ∧
    (∀ j ∈ subActions, case4NonEmptyCount n ω j ≤ T_cr n ω) ∧
    (∑ t ∈ Finset.Ico k0 n, if IsCase4 t ω then H_pot (t + 1) ω - H_pot t ω else 0) ≤
      betaY * (K_sub : ℝ) * B_max_Y_se * (T_cr n ω : ℝ)

open Classical in
theorem checkedLemma6 : specLemma6 :=
  fun hE hnt hcl =>
    ⟨lemma6_part2 hE hnt hcl, (lemma6_part3 hE hnt hcl).1, (lemma6_part3 hE hnt hcl).2⟩

def specLemma7 : Prop :=
  (∀ {t : ℕ} {ω : Ω}, k0 ≤ t → Inv1 t ω → IsWait t ω →
    stepExp t (fun ω' => H_pot (t + 1) ω' - H_pot t ω') ω ≤
      (11 / 10 : ℝ) * (1 - theta) * C_wait * (t : ℝ) ^ (-theta)) ∧
  (∀ {t : ℕ} {ω : Ω}, k0 ≤ t → Inv1 t ω → IsOpt t ω →
    stepExp t (fun ω' => H_pot (t + 1) ω' - H_pot t ω') ω ≤ -(delta_opt / 2)) ∧
  (∀ {t : ℕ} {ω : Ω}, k0 ≤ t → Inv1 t ω → IsCrash t ω →
    stepExp t (fun ω' => H_pot (t + 1) ω' - H_pot t ω') ω ≤ -delta_cr + delta_cr_tilde / 2)

theorem checkedLemma7 : specLemma7 :=
  ⟨fun ht h1 hw => lemma7_wait ht h1 hw,
   fun ht h1 ho => lemma7_opt ht h1 ho,
   fun ht h1 hc => lemma7_crash ht h1 hc⟩

def specLemma8 : Prop :=
  μ (E_init ∩ G_cleanᶜ) ≤ ENNReal.ofReal (1 / 3) * μ E_init

theorem checkedLemma8 : specLemma8 :=
  lemma8_bad_explore

def specLemma9 : Prop :=
  μ (E_init ∩ G_martᶜ) ≤ ENNReal.ofReal (1 / (10 : ℝ) ^ 100) * μ E_init

theorem checkedLemma9 : specLemma9 :=
  lemma9_martingales

def specLemma10 : Prop :=
  0 < μ E_init

theorem checkedLemma10 : specLemma10 :=
  lemma10_reachability

end Certificate

end Stage_S09_MainTheorem

end FrontierRL.MonteCarloControl123

-- Public target comparisons and axiom reports.
example : FrontierRL.MonteCarloControl123.Certificate.specMainDisproof := FrontierRL.MonteCarloControl123.Certificate.checkedMainDisproof
#print axioms FrontierRL.MonteCarloControl123.Certificate.checkedMainDisproof
example : FrontierRL.MonteCarloControl123.Certificate.specLemma1 := FrontierRL.MonteCarloControl123.Certificate.checkedLemma1
#print axioms FrontierRL.MonteCarloControl123.Certificate.checkedLemma1
example : FrontierRL.MonteCarloControl123.Certificate.specLemma2 := FrontierRL.MonteCarloControl123.Certificate.checkedLemma2
#print axioms FrontierRL.MonteCarloControl123.Certificate.checkedLemma2
example : FrontierRL.MonteCarloControl123.Certificate.specLemma3 := FrontierRL.MonteCarloControl123.Certificate.checkedLemma3
#print axioms FrontierRL.MonteCarloControl123.Certificate.checkedLemma3
example : FrontierRL.MonteCarloControl123.Certificate.specLemma4 := FrontierRL.MonteCarloControl123.Certificate.checkedLemma4
#print axioms FrontierRL.MonteCarloControl123.Certificate.checkedLemma4
example : FrontierRL.MonteCarloControl123.Certificate.specLemma5 := FrontierRL.MonteCarloControl123.Certificate.checkedLemma5
#print axioms FrontierRL.MonteCarloControl123.Certificate.checkedLemma5
example : FrontierRL.MonteCarloControl123.Certificate.specLemma6 := FrontierRL.MonteCarloControl123.Certificate.checkedLemma6
#print axioms FrontierRL.MonteCarloControl123.Certificate.checkedLemma6
example : FrontierRL.MonteCarloControl123.Certificate.specLemma7 := FrontierRL.MonteCarloControl123.Certificate.checkedLemma7
#print axioms FrontierRL.MonteCarloControl123.Certificate.checkedLemma7
example : FrontierRL.MonteCarloControl123.Certificate.specLemma8 := FrontierRL.MonteCarloControl123.Certificate.checkedLemma8
#print axioms FrontierRL.MonteCarloControl123.Certificate.checkedLemma8
example : FrontierRL.MonteCarloControl123.Certificate.specLemma9 := FrontierRL.MonteCarloControl123.Certificate.checkedLemma9
#print axioms FrontierRL.MonteCarloControl123.Certificate.checkedLemma9
example : FrontierRL.MonteCarloControl123.Certificate.specLemma10 := FrontierRL.MonteCarloControl123.Certificate.checkedLemma10
#print axioms FrontierRL.MonteCarloControl123.Certificate.checkedLemma10

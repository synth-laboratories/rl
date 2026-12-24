import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option autoImplicit false

noncomputable section

namespace FrontierRL
namespace AverageRewardGreedy399

-- Section 1: Core MDP Definitions and Elementary Preliminaries

structure MDP (S A : Type*) [Fintype S] [Fintype A] where
  P : S → A → S → ℝ
  r : S → A → ℝ
  P_nonneg : ∀ s a s', 0 ≤ P s a s'
  P_sum_one : ∀ s a, ∑ s', P s a s' = 1
  r_nonneg : ∀ s a, 0 ≤ r s a
  r_le_one : ∀ s a, r s a ≤ 1

def Q {S A : Type*} [Fintype S] [Fintype A]
    (M : MDP S A) (v : S → ℝ) (s : S) (a : A) : ℝ :=
  M.r s a + ∑ s', M.P s a s' * v s'

def bellmanT {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : MDP S A) (v : S → ℝ) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (Q M v s)

lemma le_bellmanT {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : MDP S A) (v : S → ℝ) (s : S) (a : A) :
    Q M v s a ≤ bellmanT M v s :=
  Finset.le_sup' (Q M v s) (Finset.mem_univ a)

lemma bellmanT_le_iff {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : MDP S A) (v : S → ℝ) (s : S) {x : ℝ} :
    bellmanT M v s ≤ x ↔ ∀ a, Q M v s a ≤ x := by
  simp only [bellmanT, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]

lemma exists_greedy_action {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : MDP S A) (v : S → ℝ) (s : S) :
    ∃ a : A, Q M v s a = bellmanT M v s := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Q M v s)
  exact ⟨a, ha.symm⟩

lemma Q_add_const {S A : Type*} [Fintype S] [Fintype A]
    (M : MDP S A) (v : S → ℝ) (c : ℝ) (s : S) (a : A) :
    Q M (fun s' => v s' + c) s a = Q M v s a + c := by
  unfold Q
  have hsum : ∑ s', M.P s a s' * (v s' + c) = (∑ s', M.P s a s' * v s') + c := by
    calc ∑ s', M.P s a s' * (v s' + c)
        = ∑ s', (M.P s a s' * v s' + M.P s a s' * c) := by
          refine Finset.sum_congr rfl fun s' _ => ?_
          ring
      _ = (∑ s', M.P s a s' * v s') + ∑ s', M.P s a s' * c := Finset.sum_add_distrib
      _ = (∑ s', M.P s a s' * v s') + (∑ s', M.P s a s') * c := by
          rw [← Finset.sum_mul]
      _ = (∑ s', M.P s a s' * v s') + c := by
          rw [M.P_sum_one s a, one_mul]
  linarith

lemma bellmanT_add_const {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : MDP S A) (v : S → ℝ) (c : ℝ) (s : S) :
    bellmanT M (fun s' => v s' + c) s = bellmanT M v s + c := by
  apply le_antisymm
  · rw [bellmanT_le_iff]
    intro a
    rw [Q_add_const]
    linarith [le_bellmanT M v s a]
  · obtain ⟨a, ha⟩ := exists_greedy_action M v s
    have hle := le_bellmanT M (fun s' => v s' + c) s a
    rw [Q_add_const, ha] at hle
    exact hle

lemma bellmanT_fin2 {S : Type*} [Fintype S]
    (M : MDP S (Fin 2)) (v : S → ℝ) (s : S) :
    bellmanT M v s = max (Q M v s 0) (Q M v s 1) := by
  apply le_antisymm
  · rw [bellmanT_le_iff]
    intro a
    match a with
    | ⟨0, _⟩ => exact le_max_left _ _
    | ⟨1, _⟩ => exact le_max_right _ _
  · exact max_le (le_bellmanT M v s 0) (le_bellmanT M v s 1)

def IsGreedy {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : MDP S A) (v : S → ℝ) (π : S → A) : Prop :=
  ∀ s, Q M v s (π s) = bellmanT M v s

lemma exists_greedy_policy {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : MDP S A) (v : S → ℝ) :
    ∃ π : S → A, IsGreedy M v π := by
  classical
  exact ⟨fun s => Classical.choose (exists_greedy_action M v s),
    fun s => Classical.choose_spec (exists_greedy_action M v s)⟩

def rPol {S A : Type*} [Fintype S] [Fintype A]
    (M : MDP S A) (π : S → A) (s : S) : ℝ :=
  M.r s (π s)

def PPol {S A : Type*} [Fintype S] [Fintype A]
    (M : MDP S A) (π : S → A) : Matrix S S ℝ :=
  fun s s' => M.P s (π s) s'

lemma PPol_nonneg {S A : Type*} [Fintype S] [Fintype A]
    (M : MDP S A) (π : S → A) (s s' : S) :
    0 ≤ PPol M π s s' :=
  M.P_nonneg s (π s) s'

lemma PPol_row_sum {S A : Type*} [Fintype S] [Fintype A]
    (M : MDP S A) (π : S → A) (s : S) :
    ∑ s', PPol M π s s' = 1 :=
  M.P_sum_one s (π s)

lemma PPol_pow_nonneg {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A) (π : S → A) :
    ∀ (t : ℕ) (s s' : S), 0 ≤ ((PPol M π) ^ t) s s'
  | 0, s, s' => by
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
  | t + 1, s, s' => by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun u _ =>
        mul_nonneg (PPol_pow_nonneg M π t s u) (PPol_nonneg M π u s')

lemma PPol_pow_row_sum {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A) (π : S → A) :
    ∀ (t : ℕ) (s : S), ∑ s', ((PPol M π) ^ t) s s' = 1
  | 0, s => by
      simp only [pow_zero, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | t + 1, s => by
      calc ∑ s', ((PPol M π) ^ (t + 1)) s s'
          = ∑ s', ∑ u, ((PPol M π) ^ t) s u * PPol M π u s' := by
            refine Finset.sum_congr rfl fun s' _ => ?_
            rw [pow_succ, Matrix.mul_apply]
        _ = ∑ u, ∑ s', ((PPol M π) ^ t) s u * PPol M π u s' := Finset.sum_comm
        _ = ∑ u, ((PPol M π) ^ t) s u * ∑ s', PPol M π u s' := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.mul_sum]
        _ = ∑ u, ((PPol M π) ^ t) s u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [PPol_row_sum, mul_one]
        _ = 1 := PPol_pow_row_sum M π t s

lemma PPol_pow_mulVec_const {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A) (π : S → A) (t : ℕ) (c : ℝ) (s : S) :
    ((PPol M π) ^ t).mulVec (fun _ => c) s = c := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_mul, PPol_pow_row_sum, one_mul]

lemma PPol_pow_add_ge_mul {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A) (π : S → A) (a b : ℕ) (s u s' : S) :
    ((PPol M π) ^ a) s u * ((PPol M π) ^ b) u s' ≤ ((PPol M π) ^ (a + b)) s s' := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.single_le_sum
    (fun v _ => mul_nonneg (PPol_pow_nonneg M π a s v) (PPol_pow_nonneg M π b v s'))
    (Finset.mem_univ u)

def cesaroAvg {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A) (π : S → A) (N : ℕ) (s : S) : ℝ :=
  (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, ((PPol M π) ^ t).mulVec (rPol M π) s

def HasAvgReward {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A) (π : S → A) (ρ : S → ℝ) : Prop :=
  ∀ s, Filter.Tendsto (fun N => cesaroAvg M π N s) Filter.atTop (nhds (ρ s))

lemma hasAvgReward_unique {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    {M : MDP S A} {π : S → A} {ρ₁ ρ₂ : S → ℝ}
    (h₁ : HasAvgReward M π ρ₁) (h₂ : HasAvgReward M π ρ₂) :
    ρ₁ = ρ₂ := by
  funext s
  exact tendsto_nhds_unique (h₁ s) (h₂ s)

lemma PPol_pow_mulVec_rPol_nonneg {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A) (π : S → A) (t : ℕ) (s : S) :
    0 ≤ ((PPol M π) ^ t).mulVec (rPol M π) s := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun s' _ =>
    mul_nonneg (PPol_pow_nonneg M π t s s') (M.r_nonneg s' (π s'))

lemma PPol_pow_mulVec_rPol_le_one {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A) (π : S → A) (t : ℕ) (s : S) :
    ((PPol M π) ^ t).mulVec (rPol M π) s ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  calc ∑ s', ((PPol M π) ^ t) s s' * rPol M π s'
      ≤ ∑ s', ((PPol M π) ^ t) s s' * 1 := by
        refine Finset.sum_le_sum fun s' _ => ?_
        exact mul_le_mul_of_nonneg_left (M.r_le_one s' (π s')) (PPol_pow_nonneg M π t s s')
    _ = 1 := by
        simp only [mul_one, PPol_pow_row_sum]

lemma cesaroAvg_nonneg {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A) (π : S → A) (N : ℕ) (s : S) :
    0 ≤ cesaroAvg M π N s := by
  unfold cesaroAvg
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun t _ => PPol_pow_mulVec_rPol_nonneg M π t s

lemma cesaroAvg_le_one {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A) (π : S → A) (N : ℕ) (s : S) :
    cesaroAvg M π N s ≤ 1 := by
  unfold cesaroAvg
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hsum : ∑ t ∈ Finset.range N, ((PPol M π) ^ t).mulVec (rPol M π) s ≤ N := by
      calc ∑ t ∈ Finset.range N, ((PPol M π) ^ t).mulVec (rPol M π) s
          ≤ ∑ _t ∈ Finset.range N, (1 : ℝ) :=
            Finset.sum_le_sum fun t _ => PPol_pow_mulVec_rPol_le_one M π t s
        _ = N := by simp
    calc (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, ((PPol M π) ^ t).mulVec (rPol M π) s
        ≤ (1 / (N : ℝ)) * N := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by field_simp

lemma hasAvgReward_bounds {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    {M : MDP S A} {π : S → A} {ρ : S → ℝ}
    (h : HasAvgReward M π ρ) (s : S) :
    0 ≤ ρ s ∧ ρ s ≤ 1 := by
  refine ⟨?_, ?_⟩
  · exact ge_of_tendsto (h s) (Filter.Eventually.of_forall fun N => cesaroAvg_nonneg M π N s)
  · exact le_of_tendsto (h s) (Filter.Eventually.of_forall fun N => cesaroAvg_le_one M π N s)

-- Communicating and Ergodic MDPs

def IsCommunicating {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A) : Prop :=
  ∀ s s' : S, ∃ (π : S → A) (m : ℕ), 0 < ((PPol M π) ^ m) s s'

def IsErgodic {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A) : Prop :=
  ∀ π : S → A, ∃ m : ℕ, 0 < m ∧ ∀ s s' : S, 0 < ((PPol M π) ^ m) s s'

lemma IsErgodic.isCommunicating {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [DecidableEq S] {M : MDP S A} (h : IsErgodic M) :
    IsCommunicating M := by
  intro s s'
  let a₀ : A := Classical.arbitrary A
  obtain ⟨m, _, hm⟩ := h (fun _ => a₀)
  exact ⟨fun _ => a₀, m, hm s s'⟩

-- Sup-norm and minimum over finite nonempty state spaces

def supNorm {S : Type*} [Fintype S] [Nonempty S] (v : S → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s => |v s|)

lemma abs_le_supNorm {S : Type*} [Fintype S] [Nonempty S] (v : S → ℝ) (s : S) :
    |v s| ≤ supNorm v :=
  Finset.le_sup' (fun s => |v s|) (Finset.mem_univ s)

lemma supNorm_nonneg {S : Type*} [Fintype S] [Nonempty S] (v : S → ℝ) :
    0 ≤ supNorm v := by
  let s₀ : S := Classical.arbitrary S
  exact le_trans (abs_nonneg (v s₀)) (abs_le_supNorm v s₀)

lemma supNorm_le_iff {S : Type*} [Fintype S] [Nonempty S] (v : S → ℝ) {c : ℝ} :
    supNorm v ≤ c ↔ ∀ s, |v s| ≤ c := by
  simp only [supNorm, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]

lemma abs_PPol_pow_mulVec_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    [DecidableEq S] (M : MDP S A) (π : S → A) (t : ℕ) (h : S → ℝ) (s : S) :
    |((PPol M π) ^ t).mulVec h s| ≤ supNorm h := by
  simp only [Matrix.mulVec, dotProduct]
  calc |∑ s', ((PPol M π) ^ t) s s' * h s'|
      ≤ ∑ s', |((PPol M π) ^ t) s s' * h s'| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s', ((PPol M π) ^ t) s s' * |h s'| := by
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [abs_mul, abs_of_nonneg (PPol_pow_nonneg M π t s s')]
    _ ≤ ∑ s', ((PPol M π) ^ t) s s' * supNorm h := by
        refine Finset.sum_le_sum fun s' _ => ?_
        exact mul_le_mul_of_nonneg_left (abs_le_supNorm h s') (PPol_pow_nonneg M π t s s')
    _ = supNorm h := by
        rw [← Finset.sum_mul, PPol_pow_row_sum, one_mul]

def minVal {S : Type*} [Fintype S] [Nonempty S] (v : S → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty v

lemma minVal_le {S : Type*} [Fintype S] [Nonempty S] (v : S → ℝ) (s : S) :
    minVal v ≤ v s :=
  Finset.inf'_le v (Finset.mem_univ s)

lemma le_minVal_iff {S : Type*} [Fintype S] [Nonempty S] (v : S → ℝ) {c : ℝ} :
    c ≤ minVal v ↔ ∀ s, c ≤ v s := by
  simp only [minVal, Finset.le_inf'_iff, Finset.mem_univ, forall_true_left]

-- Bellman solutions, general occupancy sequences, optimal gain, and bias distance D

def IsBellmanSol {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : MDP S A) (ρ : ℝ) (h : S → ℝ) : Prop :=
  ∀ s, bellmanT M h s = h s + ρ

structure OccupancySeq {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A) (s₀ : S) where
  μ : ℕ → S → A → ℝ
  nonneg : ∀ t s a, 0 ≤ μ t s a
  init : ∀ s, ∑ a, μ 0 s a = if s = s₀ then 1 else 0
  step : ∀ t s', ∑ a', μ (t + 1) s' a' = ∑ s, ∑ a, μ t s a * M.P s a s'

lemma OccupancySeq.total_mass {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    {M : MDP S A} {s₀ : S} (σ : OccupancySeq M s₀) :
    ∀ t : ℕ, ∑ s, ∑ a, σ.μ t s a = 1
  | 0 => by
      simp_rw [σ.init]
      simp
  | t + 1 => by
      simp_rw [σ.step]
      calc ∑ s', ∑ s, ∑ a, σ.μ t s a * M.P s a s'
          = ∑ s, ∑ s', ∑ a, σ.μ t s a * M.P s a s' := Finset.sum_comm
        _ = ∑ s, ∑ a, ∑ s', σ.μ t s a * M.P s a s' := by
            refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
        _ = ∑ s, ∑ a, σ.μ t s a * ∑ s', M.P s a s' := by
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.mul_sum]
        _ = ∑ s, ∑ a, σ.μ t s a := by
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
            rw [M.P_sum_one, mul_one]
        _ = 1 := σ.total_mass t

def occCesaroAvg {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A) {s₀ : S} (σ : OccupancySeq M s₀) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, ∑ s, ∑ a, σ.μ t s a * M.r s a

def IsOptimalGain {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A) (ρ : ℝ) : Prop :=
  (∀ (s₀ : S) (σ : OccupancySeq M s₀) (rlim : ℝ),
    Filter.Tendsto (fun N => occCesaroAvg M σ N) Filter.atTop (nhds rlim) → rlim ≤ ρ) ∧
  (∀ (π : S → A) (s : S) (ρπ : ℝ),
    Filter.Tendsto (fun N => cesaroAvg M π N s) Filter.atTop (nhds ρπ) → ρπ ≤ ρ) ∧
  (∃ πstar : S → A, HasAvgReward M πstar (fun _ => ρ))

def IsMinBiasDistance {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : MDP S A) (ρ D : ℝ) : Prop :=
  IsLeast {d : ℝ | ∃ h, IsBellmanSol M ρ h ∧ supNorm h = d} D

lemma IsMinBiasDistance.sInf_eq {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] {M : MDP S A} {ρ D : ℝ}
    (h : IsMinBiasDistance M ρ D) :
    sInf {d : ℝ | ∃ hsol, IsBellmanSol M ρ hsol ∧ supNorm hsol = d} = D :=
  h.csInf_eq

-- Lemma 1.1(1): Elementary Poisson Policy Evaluation via Telescoping

lemma poisson_telescope {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A) (π : S → A) (h : S → ℝ) (ρ : ℝ)
    (hP : ∀ s, rPol M π s + (PPol M π).mulVec h s = h s + ρ) :
    ∀ (N : ℕ) (s : S),
      ∑ t ∈ Finset.range N, ((PPol M π) ^ t).mulVec (rPol M π) s =
        (N : ℝ) * ρ + h s - ((PPol M π) ^ N).mulVec h s
  | 0, s => by simp
  | N + 1, s => by
      rw [Finset.sum_range_succ, poisson_telescope M π h ρ hP N s]
      have hr : rPol M π = (fun _ => ρ) + (h - (PPol M π).mulVec h) := by
        funext u
        simp only [Pi.add_apply, Pi.sub_apply]
        linarith [hP u]
      have hstep :
          ((PPol M π) ^ N).mulVec (rPol M π) s =
            ρ + ((PPol M π) ^ N).mulVec h s - ((PPol M π) ^ (N + 1)).mulVec h s := by
        rw [hr, Matrix.mulVec_add, Matrix.mulVec_sub]
        simp only [Pi.add_apply, Pi.sub_apply]
        rw [PPol_pow_mulVec_const, Matrix.mulVec_mulVec, ← pow_succ]
        ring
      rw [hstep, Nat.cast_add, Nat.cast_one]
      ring

lemma tendsto_abs_bound_div {C : ℝ} {M : ℕ} {f : ℕ → ℝ} {L : ℝ}
    (hbound : ∀ N : ℕ, M ≤ N → |f N - L| ≤ C / (N : ℝ)) :
    Filter.Tendsto f Filter.atTop (nhds L) := by
  have hlo : Filter.Tendsto (fun N : ℕ => L - C / (N : ℝ)) Filter.atTop (nhds (L - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat C)
  have hhi : Filter.Tendsto (fun N : ℕ => L + C / (N : ℝ)) Filter.atTop (nhds (L + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · rw [Filter.eventually_atTop]
    refine ⟨M, fun N hN => ?_⟩
    have h := (abs_le.mp (hbound N hN)).1
    linarith
  · rw [Filter.eventually_atTop]
    refine ⟨M, fun N hN => ?_⟩
    have h := (abs_le.mp (hbound N hN)).2
    linarith

theorem poisson_policy_eval {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    [DecidableEq S] (M : MDP S A) (π : S → A) (h : S → ℝ) (ρ : ℝ)
    (hP : ∀ s, rPol M π s + (PPol M π).mulVec h s = h s + ρ) :
    HasAvgReward M π (fun _ => ρ) := by
  intro s
  refine tendsto_abs_bound_div (C := 2 * supNorm h) (M := 1) fun N hN => ?_
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have htel := poisson_telescope M π h ρ hP N s
  have hdiff : cesaroAvg M π N s - ρ = (h s - ((PPol M π) ^ N).mulVec h s) / (N : ℝ) := by
    unfold cesaroAvg
    rw [htel]
    field_simp
    ring
  rw [hdiff, abs_div, abs_of_pos hNpos]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hNpos)
  calc |h s - ((PPol M π) ^ N).mulVec h s|
      ≤ |h s| + |((PPol M π) ^ N).mulVec h s| := abs_sub _ _
    _ ≤ supNorm h + supNorm h :=
        add_le_add (abs_le_supNorm h s) (abs_PPol_pow_mulVec_le M π N h s)
    _ = 2 * supNorm h := by ring

-- Lemma 1.1(2): Global Optimality of Bellman Solutions (Occupancy Sequences & Stationary Policies)

lemma occ_step_bound {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S]
    (M : MDP S A) (ρ : ℝ) (h : S → ℝ) (hB : IsBellmanSol M ρ h)
    {s₀ : S} (σ : OccupancySeq M s₀) (t : ℕ) :
    (∑ s, ∑ a, σ.μ t s a * M.r s a) + (∑ s', ∑ a', σ.μ (t + 1) s' a' * h s') ≤
      (∑ s, ∑ a, σ.μ t s a * h s) + ρ := by
  have hnext :
      ∑ s', ∑ a', σ.μ (t + 1) s' a' * h s' =
        ∑ s, ∑ a, σ.μ t s a * (∑ s', M.P s a s' * h s') := by
    calc ∑ s', ∑ a', σ.μ (t + 1) s' a' * h s'
        = ∑ s', (∑ a', σ.μ (t + 1) s' a') * h s' := by
          refine Finset.sum_congr rfl fun s' _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ s', (∑ s, ∑ a, σ.μ t s a * M.P s a s') * h s' := by
          refine Finset.sum_congr rfl fun s' _ => by rw [σ.step]
      _ = ∑ s', ∑ s, ∑ a, σ.μ t s a * (M.P s a s' * h s') := by
          refine Finset.sum_congr rfl fun s' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ s, ∑ s', ∑ a, σ.μ t s a * (M.P s a s' * h s') := Finset.sum_comm
      _ = ∑ s, ∑ a, ∑ s', σ.μ t s a * (M.P s a s' * h s') := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ s, ∑ a, σ.μ t s a * (∑ s', M.P s a s' * h s') := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.mul_sum]
  rw [hnext, ← Finset.sum_add_distrib]
  have hcombine :
      ∑ s, ((∑ a, σ.μ t s a * M.r s a) + ∑ a, σ.μ t s a * ∑ s', M.P s a s' * h s') =
        ∑ s, ∑ a, σ.μ t s a * Q M h s a := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold Q
    ring
  rw [hcombine]
  calc ∑ s, ∑ a, σ.μ t s a * Q M h s a
      ≤ ∑ s, ∑ a, σ.μ t s a * (h s + ρ) := by
        refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => ?_
        have hQ : Q M h s a ≤ h s + ρ := by
          rw [← hB s]
          exact le_bellmanT M h s a
        exact mul_le_mul_of_nonneg_left hQ (σ.nonneg t s a)
    _ = (∑ s, ∑ a, σ.μ t s a * h s) + (∑ s, ∑ a, σ.μ t s a) * ρ := by
        calc ∑ s, ∑ a, σ.μ t s a * (h s + ρ)
            = ∑ s, ∑ a, (σ.μ t s a * h s + σ.μ t s a * ρ) := by
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring
          _ = (∑ s, ∑ a, σ.μ t s a * h s) + ∑ s, ∑ a, σ.μ t s a * ρ := by
              simp_rw [Finset.sum_add_distrib]
          _ = (∑ s, ∑ a, σ.μ t s a * h s) + (∑ s, ∑ a, σ.μ t s a) * ρ := by
              congr 1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm
    _ = (∑ s, ∑ a, σ.μ t s a * h s) + ρ := by
        rw [σ.total_mass t, one_mul]

lemma occ_sum_bound {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S]
    (M : MDP S A) (ρ : ℝ) (h : S → ℝ) (hB : IsBellmanSol M ρ h)
    {s₀ : S} (σ : OccupancySeq M s₀) :
    ∀ N : ℕ,
      (∑ t ∈ Finset.range N, ∑ s, ∑ a, σ.μ t s a * M.r s a) +
          (∑ s, ∑ a, σ.μ N s a * h s) ≤
        (N : ℝ) * ρ + h s₀
  | 0 => by
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, zero_add]
      have h0 : ∑ s, ∑ a, σ.μ 0 s a * h s = h s₀ := by
        calc ∑ s, ∑ a, σ.μ 0 s a * h s
            = ∑ s, (∑ a, σ.μ 0 s a) * h s := by
              refine Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm
          _ = ∑ s, (if s = s₀ then (1 : ℝ) else 0) * h s := by
              refine Finset.sum_congr rfl fun s _ => by rw [σ.init]
          _ = h s₀ := by simp
      linarith
  | N + 1 => by
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      have ih := occ_sum_bound M ρ h hB σ N
      have hst := occ_step_bound M ρ h hB σ N
      linarith

lemma occ_cesaro_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] (M : MDP S A) (ρ : ℝ) (h : S → ℝ) (hB : IsBellmanSol M ρ h)
    {s₀ : S} (σ : OccupancySeq M s₀) (N : ℕ) (hN : 1 ≤ N) :
    occCesaroAvg M σ N ≤ ρ + 2 * supNorm h / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum := occ_sum_bound M ρ h hB σ N
  have htail : -(supNorm h) ≤ ∑ s, ∑ a, σ.μ N s a * h s := by
    calc -(supNorm h)
        = (∑ s, ∑ a, σ.μ N s a) * (-(supNorm h)) := by rw [σ.total_mass N, one_mul]
      _ = ∑ s, ∑ a, σ.μ N s a * (-(supNorm h)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_mul _ _ _
      _ ≤ ∑ s, ∑ a, σ.μ N s a * h s := by
          refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => ?_
          have hh : -(supNorm h) ≤ h s := (abs_le.mp (abs_le_supNorm h s)).1
          exact mul_le_mul_of_nonneg_left hh (σ.nonneg N s a)
  have hhead : h s₀ ≤ supNorm h := (abs_le.mp (abs_le_supNorm h s₀)).2
  have htot : ∑ t ∈ Finset.range N, ∑ s, ∑ a, σ.μ t s a * M.r s a ≤
      (N : ℝ) * ρ + 2 * supNorm h := by linarith
  unfold occCesaroAvg
  calc (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, ∑ s, ∑ a, σ.μ t s a * M.r s a
      ≤ (1 / (N : ℝ)) * ((N : ℝ) * ρ + 2 * supNorm h) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = ρ + 2 * supNorm h / (N : ℝ) := by field_simp

def stationaryOccupancy {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    [DecidableEq A] (M : MDP S A) (π : S → A) (s₀ : S) : OccupancySeq M s₀ where
  μ t s a := if a = π s then ((PPol M π) ^ t) s₀ s else 0
  nonneg t s a := by
    split_ifs
    · exact PPol_pow_nonneg M π t s₀ s
    · exact le_rfl
  init s := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, pow_zero, Matrix.one_apply]
    by_cases hs : s = s₀
    · subst hs; simp
    · simp [hs, Ne.symm hs]
  step t s' := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hinner : ∀ s, ∑ a, (if a = π s then ((PPol M π) ^ t) s₀ s else 0) * M.P s a s' =
        ((PPol M π) ^ t) s₀ s * PPol M π s s' := by
      intro s
      have hite : ∀ a, (if a = π s then ((PPol M π) ^ t) s₀ s else 0) * M.P s a s' =
          if a = π s then ((PPol M π) ^ t) s₀ s * PPol M π s s' else 0 := by
        intro a
        split_ifs with ha
        · subst ha; rfl
        · simp
      simp_rw [hite]
      simp
    simp_rw [hinner]
    rw [pow_succ, Matrix.mul_apply]

lemma occCesaroAvg_stationary {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    [DecidableEq A] (M : MDP S A) (π : S → A) (s₀ : S) (N : ℕ) :
    occCesaroAvg M (stationaryOccupancy M π s₀) N = cesaroAvg M π N s₀ := by
  unfold occCesaroAvg cesaroAvg
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Matrix.mulVec, dotProduct, stationaryOccupancy]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hite : ∀ a, (if a = π s then ((PPol M π) ^ t) s₀ s else 0) * M.r s a =
      if a = π s then ((PPol M π) ^ t) s₀ s * rPol M π s else 0 := by
    intro a
    split_ifs with ha
    · subst ha; rfl
    · simp
  simp_rw [hite]
  simp

theorem bellman_optimal_gain {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] (M : MDP S A) (ρ : ℝ) (h : S → ℝ) (hB : IsBellmanSol M ρ h) :
    IsOptimalGain M ρ ∧
    (∀ πstar : S → A, IsGreedy M h πstar → HasAvgReward M πstar (fun _ => ρ)) := by
  classical
  have hgreedy : ∀ πstar : S → A, IsGreedy M h πstar → HasAvgReward M πstar (fun _ => ρ) := by
    intro πstar hG
    refine poisson_policy_eval M πstar h ρ fun s => ?_
    have hq := hG s
    rw [hB s] at hq
    simpa [Q, rPol, PPol, Matrix.mulVec, dotProduct] using hq
  have hocc : ∀ (s₀ : S) (σ : OccupancySeq M s₀) (rlim : ℝ),
      Filter.Tendsto (fun N => occCesaroAvg M σ N) Filter.atTop (nhds rlim) → rlim ≤ ρ := by
    intro s₀ σ rlim hlim
    have htend : Filter.Tendsto (fun N : ℕ => ρ + 2 * supNorm h / (N : ℝ))
        Filter.atTop (nhds (ρ + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (2 * supNorm h))
    rw [add_zero] at htend
    exact le_of_tendsto_of_tendsto hlim htend
      (Filter.eventually_atTop.mpr ⟨1, fun N hN => occ_cesaro_le M ρ h hB σ N hN⟩)
  have hstat : ∀ (π : S → A) (s : S) (ρπ : ℝ),
      Filter.Tendsto (fun N => cesaroAvg M π N s) Filter.atTop (nhds ρπ) → ρπ ≤ ρ := by
    intro π s ρπ hlim
    refine hocc s (stationaryOccupancy M π s) ρπ ?_
    simpa only [occCesaroAvg_stationary] using hlim
  obtain ⟨πstar, hπstar⟩ := exists_greedy_policy M h
  exact ⟨⟨hocc, hstat, ⟨πstar, hgreedy πstar hπstar⟩⟩, hgreedy⟩

lemma IsOptimalGain.bounds {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    [DecidableEq S] {M : MDP S A} {ρ : ℝ} (h : IsOptimalGain M ρ) :
    0 ≤ ρ ∧ ρ ≤ 1 := by
  obtain ⟨πstar, hπstar⟩ := h.2.2
  let s₀ : S := Classical.arbitrary S
  exact hasAvgReward_bounds hπstar s₀

-- Elementary Cesaro convergence for eventually constant sequences

lemma tendsto_cesaro_of_eventually_const (x : ℕ → ℝ) (M : ℕ) (c : ℝ)
    (hx : ∀ t, M ≤ t → x t = c) :
    Filter.Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, x t)
      Filter.atTop (nhds c) := by
  let C : ℝ := |∑ t ∈ Finset.range M, (x t - c)|
  refine tendsto_abs_bound_div (C := C) (M := max M 1) fun N hN => ?_
  have hMN : M ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hsplit :
      ∑ t ∈ Finset.range N, (x t - c) = ∑ t ∈ Finset.range M, (x t - c) := by
    symm
    refine Finset.sum_subset (Finset.range_mono hMN) fun t htN htM => ?_
    rw [Finset.mem_range] at htM
    have hge : M ≤ t := le_of_not_gt htM
    rw [hx t hge, sub_self]
  have hdiff :
      (1 / (N : ℝ)) * (∑ t ∈ Finset.range N, x t) - c =
        (∑ t ∈ Finset.range M, (x t - c)) / (N : ℝ) := by
    have hsub : ∑ t ∈ Finset.range N, (x t - c) = (∑ t ∈ Finset.range N, x t) - (N : ℝ) * c := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hsplit, hsub]
    field_simp
  rw [hdiff, abs_div, abs_of_pos hNpos]

-- Lemma 1.2: Minimal Sup-Norm of an Arithmetic Progression

theorem arith_prog_min_supNorm (L : ℕ) (hL : 1 ≤ L) (α : ℝ) (hα : 0 < α) :
    (∀ c : ℝ, (L : ℝ) * α / 2 ≤ supNorm (fun s : Fin (L + 1) => c - (s.1 : ℝ) * α)) ∧
    supNorm (fun s : Fin (L + 1) => (L : ℝ) * α / 2 - (s.1 : ℝ) * α) = (L : ℝ) * α / 2 ∧
    (∀ c : ℝ, supNorm (fun s : Fin (L + 1) => c - (s.1 : ℝ) * α) = (L : ℝ) * α / 2 →
      c = (L : ℝ) * α / 2) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hlower : ∀ c : ℝ, (L : ℝ) * α / 2 ≤ supNorm (fun s : Fin (L + 1) => c - (s.1 : ℝ) * α) := by
    intro c
    have h0 : |c| ≤ supNorm (fun s : Fin (L + 1) => c - (s.1 : ℝ) * α) := by
      have := abs_le_supNorm (fun s : Fin (L + 1) => c - (s.1 : ℝ) * α) ⟨0, Nat.succ_pos L⟩
      simpa using this
    have hlast : |c - (L : ℝ) * α| ≤ supNorm (fun s : Fin (L + 1) => c - (s.1 : ℝ) * α) := by
      have := abs_le_supNorm (fun s : Fin (L + 1) => c - (s.1 : ℝ) * α) ⟨L, Nat.lt_succ_self L⟩
      simpa using this
    have hc1 : c ≤ |c| := le_abs_self c
    have hc2 : (L : ℝ) * α - c ≤ |c - (L : ℝ) * α| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  have hattain :
      supNorm (fun s : Fin (L + 1) => (L : ℝ) * α / 2 - (s.1 : ℝ) * α) = (L : ℝ) * α / 2 := by
    apply le_antisymm
    · rw [supNorm_le_iff]
      intro s
      rw [abs_le]
      have hs0 : (0 : ℝ) ≤ (s.1 : ℝ) := Nat.cast_nonneg s.1
      have hsL : (s.1 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp s.2)
      constructor <;> nlinarith
    · exact hlower ((L : ℝ) * α / 2)
  have huniq : ∀ c : ℝ,
      supNorm (fun s : Fin (L + 1) => c - (s.1 : ℝ) * α) = (L : ℝ) * α / 2 →
      c = (L : ℝ) * α / 2 := by
    intro c hc
    have h0 : |c| ≤ (L : ℝ) * α / 2 := by
      rw [← hc]
      simpa using abs_le_supNorm (fun s : Fin (L + 1) => c - (s.1 : ℝ) * α) ⟨0, Nat.succ_pos L⟩
    have hlast : |c - (L : ℝ) * α| ≤ (L : ℝ) * α / 2 := by
      rw [← hc]
      simpa using abs_le_supNorm (fun s : Fin (L + 1) => c - (s.1 : ℝ) * α) ⟨L, Nat.lt_succ_self L⟩
    have h0r : c ≤ (L : ℝ) * α / 2 := (abs_le.mp h0).2
    have hlastr : -((L : ℝ) * α / 2) ≤ c - (L : ℝ) * α := (abs_le.mp hlast).1
    linarith
  exact ⟨hlower, hattain, huniq⟩

-- Lemma 1.3: Nested Constant-Tail Subspaces

def constTailSubspace (L i : ℕ) : Submodule ℝ (Fin (L + 1) → ℝ) where
  carrier := {v | ∀ s t : Fin (L + 1), i ≤ s.1 → i ≤ t.1 → v s = v t}
  add_mem' {u v} hu hv s t hs ht := by
    simp only [Pi.add_apply]
    rw [hu s t hs ht, hv s t hs ht]
  zero_mem' s t _ _ := rfl
  smul_mem' c {v} hv s t hs ht := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hv s t hs ht]

lemma constTailSubspace_mono {L i j : ℕ} (hij : i ≤ j) :
    constTailSubspace L i ≤ constTailSubspace L j := by
  intro v hv s t hs ht
  exact hv s t (le_trans hij hs) (le_trans hij ht)

lemma zero_mem_constTailSubspace (L i : ℕ) :
    (0 : Fin (L + 1) → ℝ) ∈ constTailSubspace L i :=
  (constTailSubspace L i).zero_mem

lemma const_mem_constTailSubspace (L i : ℕ) (c : ℝ) :
    (fun _ : Fin (L + 1) => c) ∈ constTailSubspace L i :=
  fun _ _ _ _ => rfl

-- Allowable Iterate Sequences (Question Spec and Enlarged Shift-Augmented Spec)

def AllowableIterates {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : MDP S A) (k : ℕ) (V : Fin (k + 1) → (S → ℝ)) : Prop :=
  V 0 = 0 ∧
  ∀ i : Fin (k + 1), 0 < i.1 →
    V i ∈ Submodule.span ℝ
      {w : S → ℝ | ∃ j : Fin (k + 1), j.1 < i.1 ∧ w = bellmanT M (V j) - V j}

def EnlargedAllowableIterates {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : MDP S A) (k : ℕ) (V : Fin (k + 1) → (S → ℝ)) : Prop :=
  (∃ c : ℝ, V 0 = fun _ => c) ∧
  ∀ i : Fin (k + 1), 0 < i.1 →
    V i ∈ Submodule.span ℝ
      ({fun _ : S => (1 : ℝ)} ∪
       {w : S → ℝ | ∃ j : Fin (k + 1), j.1 < i.1 ∧ (w = V j ∨ w = bellmanT M (V j))})

lemma AllowableIterates.toEnlarged {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {M : MDP S A} {k : ℕ} {V : Fin (k + 1) → (S → ℝ)}
    (hV : AllowableIterates M k V) :
    EnlargedAllowableIterates M k V := by
  refine ⟨⟨0, hV.1⟩, fun i hi => ?_⟩
  have hmem := hV.2 i hi
  let G : Set (S → ℝ) :=
    {fun _ : S => (1 : ℝ)} ∪
    {w : S → ℝ | ∃ j : Fin (k + 1), j.1 < i.1 ∧ (w = V j ∨ w = bellmanT M (V j))}
  have hsub :
      Submodule.span ℝ
          {w : S → ℝ | ∃ j : Fin (k + 1), j.1 < i.1 ∧ w = bellmanT M (V j) - V j} ≤
        Submodule.span ℝ G := by
    rw [Submodule.span_le]
    rintro w ⟨j, hj, rfl⟩
    have h1 : bellmanT M (V j) ∈ Submodule.span ℝ G :=
      Submodule.subset_span (Or.inr ⟨j, hj, Or.inr rfl⟩)
    have h2 : V j ∈ Submodule.span ℝ G :=
      Submodule.subset_span (Or.inr ⟨j, hj, Or.inl rfl⟩)
    exact Submodule.sub_mem _ h1 h2
  exact hsub hmem

lemma zero_allowableIterates {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : MDP S A) (k : ℕ) :
    AllowableIterates M k (fun _ _ => 0) :=
  ⟨rfl, fun _ _ => Submodule.zero_mem _⟩

-- Worst-case policy losses and global suprema over finite MDPs

def policyLossSet {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] (M : MDP S A) (k : ℕ) (ρStar : ℝ) : Set ℝ :=
  {ℓ : ℝ | ∃ (V : Fin (k + 1) → (S → ℝ)) (π : S → A) (ρπ : S → ℝ),
    AllowableIterates M k V ∧ IsGreedy M (V (Fin.last k)) π ∧
    HasAvgReward M π ρπ ∧ ℓ = supNorm (fun s => ρStar - ρπ s)}

def worstCasePolicyLoss {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] (M : MDP S A) (k : ℕ) (ρStar : ℝ) : ℝ :=
  sInf (policyLossSet M k ρStar)

lemma worstCasePolicyLoss_le_one {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] (M : MDP S A) (k : ℕ) (ρStar : ℝ) (hopt : IsOptimalGain M ρStar) :
    worstCasePolicyLoss M k ρStar ≤ 1 := by
  unfold worstCasePolicyLoss
  by_cases hne : (policyLossSet M k ρStar).Nonempty
  · obtain ⟨ℓ, hℓ⟩ := hne
    have hbdd : BddBelow (policyLossSet M k ρStar) := by
      refine ⟨0, ?_⟩
      rintro x ⟨_, _, _, _, _, _, rfl⟩
      exact supNorm_nonneg _
    have hle1 : ℓ ≤ 1 := by
      rcases hℓ with ⟨_, _, ρπ, _, _, havg, rfl⟩
      rw [supNorm_le_iff]
      intro s
      have hρ := hopt.bounds
      have hπ := hasAvgReward_bounds havg s
      rw [abs_le]
      constructor <;> linarith
    exact le_trans (csInf_le hbdd hℓ) hle1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
    norm_num

def uniformLossSet {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] (M : MDP S A) (k : ℕ) (ρStar : ℝ) : Set ℝ :=
  {ℓ : ℝ | ∃ (V : Fin (k + 1) → (S → ℝ)) (π : S → A) (ρπ : S → ℝ),
    AllowableIterates M k V ∧ IsGreedy M (V (Fin.last k)) π ∧
    HasAvgReward M π ρπ ∧ ℓ = minVal (fun s => ρStar - ρπ s)}

def worstCaseUniformLoss {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] (M : MDP S A) (k : ℕ) (ρStar : ℝ) : ℝ :=
  sInf (uniformLossSet M k ρStar)

lemma worstCaseUniformLoss_le_one {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] (M : MDP S A) (k : ℕ) (ρStar : ℝ) (hopt : IsOptimalGain M ρStar) :
    worstCaseUniformLoss M k ρStar ≤ 1 := by
  unfold worstCaseUniformLoss
  by_cases hne : (uniformLossSet M k ρStar).Nonempty
  · obtain ⟨ℓ, hℓ⟩ := hne
    have hbdd : BddBelow (uniformLossSet M k ρStar) := by
      refine ⟨0, ?_⟩
      rintro x ⟨_, π, ρπ, _, _, havg, rfl⟩
      rw [le_minVal_iff]
      intro s
      have hle := hopt.2.1 π s (ρπ s) (havg s)
      linarith
    have hle1 : ℓ ≤ 1 := by
      rcases hℓ with ⟨_, _, ρπ, _, _, havg, rfl⟩
      let s₀ : S := Classical.arbitrary S
      have hρ := hopt.bounds
      have hπ := hasAvgReward_bounds havg s₀
      have hm := minVal_le (fun s => ρStar - ρπ s) s₀
      linarith
    exact le_trans (csInf_le hbdd hℓ) hle1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
    norm_num

def CommMDPLossSet (k : ℕ) : Set ℝ :=
  {x : ℝ | ∃ (n m : ℕ) (M : MDP (Fin (n + 1)) (Fin (m + 1))) (ρStar D : ℝ),
    IsCommunicating M ∧ IsOptimalGain M ρStar ∧ IsMinBiasDistance M ρStar D ∧
    0 < D ∧ D ≤ 1 ∧ x = worstCasePolicyLoss M k ρStar}

def CommMDPSupLoss (k : ℕ) : ℝ := sSup (CommMDPLossSet k)

lemma commMDPLossSet_bddAbove (k : ℕ) : BddAbove (CommMDPLossSet k) := by
  refine ⟨1, ?_⟩
  rintro x ⟨n, m, M, ρStar, D, _, hopt, _, _, _, rfl⟩
  exact worstCasePolicyLoss_le_one M k ρStar hopt

def ErgMDPUniformLossSet (k : ℕ) : Set ℝ :=
  {x : ℝ | ∃ (n m : ℕ) (M : MDP (Fin (n + 1)) (Fin (m + 1))) (ρStar D : ℝ),
    IsErgodic M ∧ IsOptimalGain M ρStar ∧ IsMinBiasDistance M ρStar D ∧
    0 < D ∧ D ≤ 1 ∧ x = worstCaseUniformLoss M k ρStar}

def ErgMDPSupUniformLoss (k : ℕ) : ℝ := sSup (ErgMDPUniformLossSet k)

lemma ergMDPUniformLossSet_bddAbove (k : ℕ) : BddAbove (ErgMDPUniformLossSet k) := by
  refine ⟨1, ?_⟩
  rintro x ⟨n, m, M, ρStar, D, _, hopt, _, _, _, rfl⟩
  exact worstCaseUniformLoss_le_one M k ρStar hopt

-- Section 2: Deterministic Communicating Chain M_k^{det}(delta, eta) and Theorem 1

def detNext (k : ℕ) (s : Fin (k + 2)) (a : Fin 2) : Fin (k + 2) :=
  if a = 0 then s
  else if _h : s.1 = 0 then Fin.last (k + 1)
  else ⟨s.1 - 1, by omega⟩

def detMDP (k : ℕ) (δ η : ℝ) (hη : 0 < η) (hηδ : η < δ) (hδ : δ ≤ 1) :
    MDP (Fin (k + 2)) (Fin 2) where
  P s a s' := if s' = detNext k s a then 1 else 0
  r s a := if a = 0 then (if s.1 = 0 then δ else η) else 0
  P_nonneg s a s' := by
    split_ifs <;> norm_num
  P_sum_one s a := by
    simp
  r_nonneg s a := by
    split_ifs <;> linarith
  r_le_one s a := by
    split_ifs <;> linarith

lemma detMDP_Q (k : ℕ) (δ η : ℝ) (hη : 0 < η) (hηδ : η < δ) (hδ : δ ≤ 1)
    (v : Fin (k + 2) → ℝ) (s : Fin (k + 2)) (a : Fin 2) :
    Q (detMDP k δ η hη hηδ hδ) v s a =
      (detMDP k δ η hη hηδ hδ).r s a + v (detNext k s a) := by
  unfold Q detMDP
  simp only
  have hite : ∀ s' : Fin (k + 2),
      (if s' = detNext k s a then (1 : ℝ) else 0) * v s' =
        if s' = detNext k s a then v s' else 0 := by
    intro s'
    split_ifs <;> ring
  simp_rw [hite]
  simp

lemma detMDP_Q_zero_0 (k : ℕ) (δ η : ℝ) (hη : 0 < η) (hηδ : η < δ) (hδ : δ ≤ 1)
    (v : Fin (k + 2) → ℝ) :
    Q (detMDP k δ η hη hηδ hδ) v 0 0 = δ + v 0 := by
  rw [detMDP_Q]
  simp [detMDP, detNext]

lemma detMDP_Q_zero_1 (k : ℕ) (δ η : ℝ) (hη : 0 < η) (hηδ : η < δ) (hδ : δ ≤ 1)
    (v : Fin (k + 2) → ℝ) :
    Q (detMDP k δ η hη hηδ hδ) v 0 1 = v (Fin.last (k + 1)) := by
  rw [detMDP_Q]
  simp [detMDP, detNext]

lemma detMDP_Q_pos_0 (k : ℕ) (δ η : ℝ) (hη : 0 < η) (hηδ : η < δ) (hδ : δ ≤ 1)
    (v : Fin (k + 2) → ℝ) (s : Fin (k + 2)) (hs : 0 < s.1) :
    Q (detMDP k δ η hη hηδ hδ) v s 0 = η + v s := by
  rw [detMDP_Q]
  have hs0 : s.1 ≠ 0 := Nat.pos_iff_ne_zero.mp hs
  simp only [detMDP, detNext, ↓reduceIte, hs0]

lemma detMDP_Q_pos_1 (k : ℕ) (δ η : ℝ) (hη : 0 < η) (hηδ : η < δ) (hδ : δ ≤ 1)
    (v : Fin (k + 2) → ℝ) (s : Fin (k + 2)) (hs : 0 < s.1) :
    Q (detMDP k δ η hη hηδ hδ) v s 1 = v ⟨s.1 - 1, by omega⟩ := by
  rw [detMDP_Q]
  have hs0 : s.1 ≠ 0 := Nat.pos_iff_ne_zero.mp hs
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [detMDP, detNext, h10, ↓reduceIte, hs0, ↓reduceDIte, zero_add]

-- Deterministic policy transition dynamics

def detStep (k : ℕ) (π : Fin (k + 2) → Fin 2) (s : Fin (k + 2)) : Fin (k + 2) :=
  detNext k s (π s)

lemma detMDP_PPol_pow (k : ℕ) (δ η : ℝ) (hη : 0 < η) (hηδ : η < δ) (hδ : δ ≤ 1)
    (π : Fin (k + 2) → Fin 2) :
    ∀ (t : ℕ) (s s' : Fin (k + 2)),
      ((PPol (detMDP k δ η hη hηδ hδ) π) ^ t) s s' =
        if s' = (detStep k π)^[t] s then 1 else 0
  | 0, s, s' => by
      simp only [pow_zero, Matrix.one_apply, Function.iterate_zero, id_eq]
      by_cases h : s = s'
      · subst h; simp
      · simp [h, Ne.symm h]
  | t + 1, s, s' => by
      rw [pow_succ, Matrix.mul_apply, Function.iterate_succ_apply']
      have hterm : ∀ u : Fin (k + 2),
          ((PPol (detMDP k δ η hη hηδ hδ) π) ^ t) s u *
              PPol (detMDP k δ η hη hηδ hδ) π u s' =
            if u = (detStep k π)^[t] s then
              PPol (detMDP k δ η hη hηδ hδ) π u s'
            else 0 := by
        intro u
        rw [detMDP_PPol_pow k δ η hη hηδ hδ π t s u]
        split_ifs <;> ring
      simp_rw [hterm]
      simp [PPol, detMDP, detStep]

lemma detMDP_PPol_pow_mulVec (k : ℕ) (δ η : ℝ) (hη : 0 < η) (hηδ : η < δ) (hδ : δ ≤ 1)
    (π : Fin (k + 2) → Fin 2) (t : ℕ) (v : Fin (k + 2) → ℝ) (s : Fin (k + 2)) :
    ((PPol (detMDP k δ η hη hηδ hδ) π) ^ t).mulVec v s = v ((detStep k π)^[t] s) := by
  simp only [Matrix.mulVec, dotProduct]
  have hterm : ∀ s' : Fin (k + 2),
      ((PPol (detMDP k δ η hη hηδ hδ) π) ^ t) s s' * v s' =
        if s' = (detStep k π)^[t] s then v s' else 0 := by
    intro s'
    rw [detMDP_PPol_pow]
    split_ifs <;> ring
  simp_rw [hterm]
  simp

-- Lemma 2.1: Validity and Communicating Property

lemma detStep_cyc_mod (k : ℕ) (s : Fin (k + 2)) :
    ∀ m : ℕ, (((detStep k (fun _ => 1))^[m] s).1 + m) % (k + 2) = s.1
  | 0 => by
      simp [Nat.mod_eq_of_lt s.2]
  | m + 1 => by
      rw [Function.iterate_succ_apply']
      set u := (detStep k (fun _ => 1))^[m] s
      have ih : (u.1 + m) % (k + 2) = s.1 := detStep_cyc_mod k s m
      have hstep : ((detStep k (fun _ => 1) u).1 + (m + 1)) % (k + 2) =
          (u.1 + m) % (k + 2) := by
        unfold detStep detNext
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [h10, ↓reduceIte]
        by_cases hu : u.1 = 0
        · simp only [hu, ↓reduceDIte, Fin.val_last]
          have hrew : k + 1 + (m + 1) = (k + 2) + m := by omega
          rw [hrew, Nat.add_mod_left]
          simp
        · simp only [hu, ↓reduceDIte]
          have hrew : u.1 - 1 + (m + 1) = u.1 + m := by omega
          rw [hrew]
      rw [hstep, ih]

theorem detMDP_communicating (k : ℕ) (δ η : ℝ) (hη : 0 < η) (hηδ : η < δ) (hδ : δ ≤ 1) :
    IsCommunicating (detMDP k δ η hη hηδ hδ) := by
  intro s s'
  let πcyc : Fin (k + 2) → Fin 2 := fun _ => 1
  let m : ℕ := (s.1 + (k + 2) - s'.1) % (k + 2)
  refine ⟨πcyc, m, ?_⟩
  rw [detMDP_PPol_pow]
  have hmod := detStep_cyc_mod k s m
  set u := (detStep k πcyc)^[m] s
  have hu_eq : u = s' := by
    ext
    have hm : (s'.1 + m) % (k + 2) = s.1 := by
      have hmdef : m = (s.1 + (k + 2) - s'.1) % (k + 2) := rfl
      rw [hmdef, Nat.add_mod_mod]
      have hrew : s'.1 + (s.1 + (k + 2) - s'.1) = s.1 + (k + 2) := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt s.2]
    have hmeq : u.1 + m ≡ s'.1 + m [MOD (k + 2)] := by
      show (u.1 + m) % (k + 2) = (s'.1 + m) % (k + 2)
      rw [hmod, hm]
    have hcancel : u.1 ≡ s'.1 [MOD (k + 2)] := Nat.ModEq.add_right_cancel' m hmeq
    have hmod_eq : u.1 % (k + 2) = s'.1 % (k + 2) := hcancel
    rw [Nat.mod_eq_of_lt u.2, Nat.mod_eq_of_lt s'.2] at hmod_eq
    exact hmod_eq
  rw [hu_eq, if_pos rfl]
  norm_num

-- Lemma 2.2: Exact Optimal Gain, Uniqueness of Bellman Solutions, and Exact Bias Distance D

def detBiasStar (k : ℕ) (δ : ℝ) (s : Fin (k + 2)) : ℝ :=
  ((k + 1 : ℝ) / 2 - (s.1 : ℝ)) * δ

lemma detBiasStar_isBellmanSol (k : ℕ) (δ η : ℝ) (hη : 0 < η) (hηδ : η < δ) (hδ : δ ≤ 1) :
    IsBellmanSol (detMDP k δ η hη hηδ hδ) δ (detBiasStar k δ) := by
  intro s
  rw [bellmanT_fin2]
  have hδpos : 0 < δ := lt_trans hη hηδ
  by_cases hs : s.1 = 0
  · have hs0 : s = 0 := Fin.ext hs
    subst hs0
    rw [detMDP_Q_zero_0, detMDP_Q_zero_1]
    simp only [detBiasStar, Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_last]
    have hk : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    rw [max_eq_left]
    · ring
    · push_cast
      nlinarith
  · have hspos : 0 < s.1 := Nat.pos_of_ne_zero hs
    rw [detMDP_Q_pos_0 k δ η hη hηδ hδ (detBiasStar k δ) s hspos,
      detMDP_Q_pos_1 k δ η hη hηδ hδ (detBiasStar k δ) s hspos]
    simp only [detBiasStar]
    have hcast : ((s.1 - 1 : ℕ) : ℝ) = (s.1 : ℝ) - 1 := by
      rw [Nat.cast_sub hspos, Nat.cast_one]
    rw [hcast]
    rw [max_eq_right]
    · ring
    · linarith

theorem detMDP_bellmanSol_iff (k : ℕ) (δ η : ℝ) (hη : 0 < η) (hηδ : η < δ) (hδ : δ ≤ 1)
    (h : Fin (k + 2) → ℝ) :
    IsBellmanSol (detMDP k δ η hη hηδ hδ) δ h ↔
      ∃ c : ℝ, ∀ s : Fin (k + 2), h s = c - (s.1 : ℝ) * δ := by
  constructor
  · intro hB
    refine ⟨h 0, ?_⟩
    have hstep : ∀ s : Fin (k + 2), 0 < s.1 → h s = h ⟨s.1 - 1, by omega⟩ - δ := by
      intro s hspos
      have hBs := hB s
      rw [bellmanT_fin2, detMDP_Q_pos_0 k δ η hη hηδ hδ h s hspos,
        detMDP_Q_pos_1 k δ η hη hηδ hδ h s hspos] at hBs
      have hlt : η + h s < h s + δ := by linarith
      have hmax : max (η + h s) (h ⟨s.1 - 1, by omega⟩) = h s + δ := hBs
      have hsecond : h ⟨s.1 - 1, by omega⟩ = h s + δ := by
        rcases max_choice (η + h s) (h ⟨s.1 - 1, by omega⟩) with h1 | h2
        · linarith
        · linarith
      linarith
    have hind : ∀ (n : ℕ) (hn : n < k + 2), h ⟨n, hn⟩ = h 0 - (n : ℝ) * δ := by
      intro n
      induction n with
      | zero =>
          intro hn
          have hz : (⟨0, hn⟩ : Fin (k + 2)) = 0 := rfl
          simp [hz]
      | succ m ih =>
          intro hn
          have hm : m < k + 2 := by omega
          have hs := hstep ⟨m + 1, hn⟩ (Nat.succ_pos m)
          have hih := ih hm
          simp only [Nat.add_sub_cancel] at hs
          rw [hs, hih, Nat.cast_add, Nat.cast_one]
          ring
    intro s
    exact hind s.1 s.2
  · rintro ⟨c, hc⟩
    have hshift : h = fun s => detBiasStar k δ s + (c - (k + 1 : ℝ) / 2 * δ) := by
      funext s
      rw [hc s]
      unfold detBiasStar
      ring
    intro s
    rw [hshift, bellmanT_add_const, detBiasStar_isBellmanSol k δ η hη hηδ hδ s]
    ring

theorem detMDP_optimalGain (k : ℕ) (δ η : ℝ) (hη : 0 < η) (hηδ : η < δ) (hδ : δ ≤ 1) :
    IsOptimalGain (detMDP k δ η hη hηδ hδ) δ :=
  (bellman_optimal_gain (detMDP k δ η hη hηδ hδ) δ (detBiasStar k δ)
    (detBiasStar_isBellmanSol k δ η hη hηδ hδ)).1

theorem detMDP_minBiasDistance (k : ℕ) (δ η : ℝ) (hη : 0 < η) (hηδ : η < δ) (hδ : δ ≤ 1) :
    IsMinBiasDistance (detMDP k δ η hη hηδ hδ) δ ((k + 1 : ℝ) * δ / 2) := by
  have hδpos : 0 < δ := lt_trans hη hηδ
  have harith := arith_prog_min_supNorm (k + 1) (Nat.succ_pos k) δ hδpos
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
  rw [hcast] at harith
  constructor
  · refine ⟨detBiasStar k δ, detBiasStar_isBellmanSol k δ η hη hηδ hδ, ?_⟩
    have heq : detBiasStar k δ = fun s : Fin (k + 2) => ((k : ℝ) + 1) * δ / 2 - (s.1 : ℝ) * δ := by
      funext s
      unfold detBiasStar
      ring
    rw [heq]
    exact harith.2.1
  · rintro d ⟨h, hB, rfl⟩
    obtain ⟨c, hc⟩ := (detMDP_bellmanSol_iff k δ η hη hηδ hδ h).mp hB
    have hfun : h = fun s : Fin (k + 2) => c - (s.1 : ℝ) * δ := funext hc
    rw [hfun]
    exact harith.1 c

-- Lemma 2.3: One-Step Shift-Invariant Tail Lemma and Subspace Propagation

lemma detMDP_oneStep (k : ℕ) (δ η : ℝ) (hη : 0 < η) (hηδ : η < δ) (hδ : δ ≤ 1)
    (j : ℕ) (hj : j < k + 1) (v : Fin (k + 2) → ℝ) (hv : v ∈ constTailSubspace (k + 1) j) :
    (∀ s : Fin (k + 2), j + 1 ≤ s.1 →
      Q (detMDP k δ η hη hηδ hδ) v s 0 = η + v ⟨j, by omega⟩ ∧
      Q (detMDP k δ η hη hηδ hδ) v s 1 = v ⟨j, by omega⟩ ∧
      Q (detMDP k δ η hη hηδ hδ) v s 1 < Q (detMDP k δ η hη hηδ hδ) v s 0 ∧
      bellmanT (detMDP k δ η hη hηδ hδ) v s = η + v ⟨j, by omega⟩ ∧
      bellmanT (detMDP k δ η hη hηδ hδ) v s - v s = η) ∧
    bellmanT (detMDP k δ η hη hηδ hδ) v ∈ constTailSubspace (k + 1) (j + 1) ∧
    bellmanT (detMDP k δ η hη hηδ hδ) v - v ∈ constTailSubspace (k + 1) (j + 1) := by
  have hpoint : ∀ s : Fin (k + 2), j + 1 ≤ s.1 →
      Q (detMDP k δ η hη hηδ hδ) v s 0 = η + v ⟨j, by omega⟩ ∧
      Q (detMDP k δ η hη hηδ hδ) v s 1 = v ⟨j, by omega⟩ ∧
      Q (detMDP k δ η hη hηδ hδ) v s 1 < Q (detMDP k δ η hη hηδ hδ) v s 0 ∧
      bellmanT (detMDP k δ η hη hηδ hδ) v s = η + v ⟨j, by omega⟩ ∧
      bellmanT (detMDP k δ η hη hηδ hδ) v s - v s = η := by
    intro s hs
    have hspos : 0 < s.1 := by omega
    have hvs : v s = v ⟨j, by omega⟩ := hv s ⟨j, by omega⟩ (by omega) le_rfl
    have hvpred : v ⟨s.1 - 1, by omega⟩ = v ⟨j, by omega⟩ :=
      hv ⟨s.1 - 1, by omega⟩ ⟨j, by omega⟩ (by dsimp; omega) le_rfl
    have hq0 : Q (detMDP k δ η hη hηδ hδ) v s 0 = η + v ⟨j, by omega⟩ := by
      rw [detMDP_Q_pos_0 k δ η hη hηδ hδ v s hspos, hvs]
    have hq1 : Q (detMDP k δ η hη hηδ hδ) v s 1 = v ⟨j, by omega⟩ := by
      rw [detMDP_Q_pos_1 k δ η hη hηδ hδ v s hspos, hvpred]
    have hlt : Q (detMDP k δ η hη hηδ hδ) v s 1 < Q (detMDP k δ η hη hηδ hδ) v s 0 := by
      linarith
    have hT : bellmanT (detMDP k δ η hη hηδ hδ) v s = η + v ⟨j, by omega⟩ := by
      rw [bellmanT_fin2, max_eq_left (le_of_lt hlt), hq0]
    have hdiff : bellmanT (detMDP k δ η hη hηδ hδ) v s - v s = η := by
      rw [hT, hvs]
      ring
    exact ⟨hq0, hq1, hlt, hT, hdiff⟩
  refine ⟨hpoint, ?_, ?_⟩
  · intro s t hs ht
    rw [(hpoint s hs).2.2.2.1, (hpoint t ht).2.2.2.1]
  · intro s t hs ht
    simp only [Pi.sub_apply]
    rw [(hpoint s hs).2.2.2.2, (hpoint t ht).2.2.2.2]

theorem detMDP_span_prop (k : ℕ) (δ η : ℝ) (hη : 0 < η) (hηδ : η < δ) (hδ : δ ≤ 1)
    (V : Fin (k + 1) → (Fin (k + 2) → ℝ))
    (hV : EnlargedAllowableIterates (detMDP k δ η hη hηδ hδ) k V) :
    ∀ i : Fin (k + 1), V i ∈ constTailSubspace (k + 1) i.1 := by
  have hind : ∀ n : ℕ, ∀ hn : n < k + 1, V ⟨n, hn⟩ ∈ constTailSubspace (k + 1) n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro hn
        rcases Nat.eq_zero_or_pos n with rfl | hnpos
        · obtain ⟨c, hc⟩ := hV.1
          have h0 : V ⟨0, hn⟩ = fun _ => c := hc
          rw [h0]
          exact const_mem_constTailSubspace (k + 1) 0 c
        · have hmem := hV.2 ⟨n, hn⟩ hnpos
          have hsub :
              Submodule.span ℝ
                  ({fun _ : Fin (k + 2) => (1 : ℝ)} ∪
                    {w | ∃ j : Fin (k + 1), j.1 < n ∧
                      (w = V j ∨ w = bellmanT (detMDP k δ η hη hηδ hδ) (V j))}) ≤
                constTailSubspace (k + 1) n := by
            rw [Submodule.span_le]
            rintro w (hw1 | ⟨j, hj, rfl | rfl⟩)
            · rw [Set.mem_singleton_iff] at hw1
              rw [hw1]
              exact const_mem_constTailSubspace (k + 1) n 1
            · have hjmem : V j ∈ constTailSubspace (k + 1) j.1 := ih j.1 hj j.2
              exact constTailSubspace_mono (le_of_lt hj) hjmem
            · have hjmem : V j ∈ constTailSubspace (k + 1) j.1 := ih j.1 hj j.2
              have hjlt : j.1 < k + 1 := j.2
              have hTmem : bellmanT (detMDP k δ η hη hηδ hδ) (V j) ∈
                  constTailSubspace (k + 1) (j.1 + 1) :=
                (detMDP_oneStep k δ η hη hηδ hδ j.1 hjlt (V j) hjmem).2.1
              exact constTailSubspace_mono hj hTmem
          exact hsub hmem
  intro i
  exact hind i.1 i.2

-- Lemma 2.4: Forced Unique Greedy Action, Complete Policy Evaluation, and Exact Loss

theorem detMDP_greedy_forced (k : ℕ) (δ η : ℝ) (hη : 0 < η) (hηδ : η < δ) (hδ : δ ≤ 1)
    (V : Fin (k + 1) → (Fin (k + 2) → ℝ))
    (hV : EnlargedAllowableIterates (detMDP k δ η hη hηδ hδ) k V)
    (π : Fin (k + 2) → Fin 2) (hπ : IsGreedy (detMDP k δ η hη hηδ hδ) (V (Fin.last k)) π) :
    π (Fin.last (k + 1)) = 0 := by
  have hVk : V (Fin.last k) ∈ constTailSubspace (k + 1) k := by
    simpa [Fin.val_last] using detMDP_span_prop k δ η hη hηδ hδ V hV (Fin.last k)
  have hone := (detMDP_oneStep k δ η hη hηδ hδ k (Nat.lt_succ_self k) (V (Fin.last k)) hVk).1
    (Fin.last (k + 1)) (by simp [Fin.val_last])
  have hlt : Q (detMDP k δ η hη hηδ hδ) (V (Fin.last k)) (Fin.last (k + 1)) 1 <
      Q (detMDP k δ η hη hηδ hδ) (V (Fin.last k)) (Fin.last (k + 1)) 0 := hone.2.2.1
  have hT : bellmanT (detMDP k δ η hη hηδ hδ) (V (Fin.last k)) (Fin.last (k + 1)) =
      Q (detMDP k δ η hη hηδ hδ) (V (Fin.last k)) (Fin.last (k + 1)) 0 := by
    rw [hone.2.2.2.1, hone.1]
  have hgreedy := hπ (Fin.last (k + 1))
  rw [hT] at hgreedy
  match ha : π (Fin.last (k + 1)) with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ =>
      have h1 : π (Fin.last (k + 1)) = 1 := ha
      rw [h1] at hgreedy
      linarith

lemma iterate_fixed_of_fixed {α : Type*} (f : α → α) {x : α} (hx : f x = x) :
    ∀ t : ℕ, f^[t] x = x
  | 0 => rfl
  | t + 1 => by rw [Function.iterate_succ_apply', iterate_fixed_of_fixed f hx t, hx]

lemma detStep_eventually_fixed (k : ℕ) (π : Fin (k + 2) → Fin 2)
    (hlast : π (Fin.last (k + 1)) = 0) :
    ∀ (n : ℕ) (hn : n < k + 2),
      detStep k π ((detStep k π)^[n + 1] ⟨n, hn⟩) = (detStep k π)^[n + 1] ⟨n, hn⟩ := by
  have hfixLast : detStep k π (Fin.last (k + 1)) = Fin.last (k + 1) := by
    simp [detStep, detNext, hlast]
  intro n
  induction n with
  | zero =>
      intro hn
      have hz : (⟨0, hn⟩ : Fin (k + 2)) = 0 := rfl
      rw [hz]
      change detStep k π (detStep k π 0) = detStep k π 0
      match h0 : π 0 with
      | ⟨0, _⟩ =>
          have h0' : π 0 = 0 := h0
          simp [detStep, detNext, h0']
      | ⟨1, _⟩ =>
          have h0' : π 0 = 1 := h0
          have hstep0 : detStep k π 0 = Fin.last (k + 1) := by
            unfold detStep detNext
            rw [h0']
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp [h10]
          rw [hstep0, hfixLast]
  | succ m ih =>
      intro hn
      match hs : π ⟨m + 1, hn⟩ with
      | ⟨0, _⟩ =>
          have hs' : π ⟨m + 1, hn⟩ = 0 := hs
          have hfix : detStep k π ⟨m + 1, hn⟩ = ⟨m + 1, hn⟩ := by
            simp [detStep, detNext, hs']
          rw [iterate_fixed_of_fixed (detStep k π) hfix, hfix]
      | ⟨1, _⟩ =>
          have hs' : π ⟨m + 1, hn⟩ = 1 := hs
          have hstep : detStep k π ⟨m + 1, hn⟩ = ⟨m, by omega⟩ := by
            unfold detStep detNext
            rw [hs']
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp [h10]
          rw [Function.iterate_succ_apply, hstep]
          exact ih (by omega)

lemma detStep_eventually_const (k : ℕ) (π : Fin (k + 2) → Fin 2)
    (hlast : π (Fin.last (k + 1)) = 0) (s : Fin (k + 2)) (t : ℕ) (ht : k + 2 ≤ t) :
    (detStep k π)^[t] s = (detStep k π)^[k + 2] s := by
  have hfix : detStep k π ((detStep k π)^[s.1 + 1] s) = (detStep k π)^[s.1 + 1] s :=
    detStep_eventually_fixed k π hlast s.1 s.2
  have hge : ∀ m : ℕ, s.1 + 1 ≤ m → (detStep k π)^[m] s = (detStep k π)^[s.1 + 1] s := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_comm (s.1 + 1) d, Function.iterate_add_apply]
    exact iterate_fixed_of_fixed (detStep k π) hfix d
  have hs1 : s.1 + 1 ≤ k + 2 := by omega
  rw [hge t (le_trans hs1 ht), hge (k + 2) hs1]

theorem detMDP_hasAvgReward_of_last_zero (k : ℕ) (δ η : ℝ) (hη : 0 < η) (hηδ : η < δ)
    (hδ : δ ≤ 1) (π : Fin (k + 2) → Fin 2) (hlast : π (Fin.last (k + 1)) = 0) :
    ∃ ρπ : Fin (k + 2) → ℝ,
      HasAvgReward (detMDP k δ η hη hηδ hδ) π ρπ ∧
      ρπ (Fin.last (k + 1)) = η := by
  let M := detMDP k δ η hη hηδ hδ
  let ρπ : Fin (k + 2) → ℝ := fun s => rPol M π ((detStep k π)^[k + 2] s)
  refine ⟨ρπ, ?_, ?_⟩
  · intro s
    have heq : (fun N : ℕ => cesaroAvg M π N s) =
        fun N : ℕ => (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, rPol M π ((detStep k π)^[t] s) := by
      funext N
      unfold cesaroAvg
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      exact detMDP_PPol_pow_mulVec k δ η hη hηδ hδ π t (rPol M π) s
    rw [heq]
    refine tendsto_cesaro_of_eventually_const
      (fun t => rPol M π ((detStep k π)^[t] s)) (k + 2) (ρπ s) fun t ht => ?_
    simp only [ρπ, detStep_eventually_const k π hlast s t ht]
  · have hfixLast : detStep k π (Fin.last (k + 1)) = Fin.last (k + 1) := by
      simp [detStep, detNext, hlast]
    simp only [ρπ, iterate_fixed_of_fixed (detStep k π) hfixLast]
    simp [M, rPol, detMDP, hlast]

theorem detMDP_loss_and_residual (k : ℕ) (δ η : ℝ) (hη : 0 < η) (hηδ : η < δ) (hδ : δ ≤ 1)
    (V : Fin (k + 1) → (Fin (k + 2) → ℝ))
    (hV : EnlargedAllowableIterates (detMDP k δ η hη hηδ hδ) k V)
    (π : Fin (k + 2) → Fin 2) (hπ : IsGreedy (detMDP k δ η hη hηδ hδ) (V (Fin.last k)) π) :
    π (Fin.last (k + 1)) = 0 ∧
    (∃ ρπ : Fin (k + 2) → ℝ,
      HasAvgReward (detMDP k δ η hη hηδ hδ) π ρπ ∧
      ρπ (Fin.last (k + 1)) = η ∧
      δ - η ≤ supNorm (fun s => δ - ρπ s)) ∧
    (∀ ρπ : Fin (k + 2) → ℝ,
      HasAvgReward (detMDP k δ η hη hηδ hδ) π ρπ →
      δ - η ≤ supNorm (fun s => δ - ρπ s)) ∧
    δ - η ≤ supNorm (fun s =>
      bellmanT (detMDP k δ η hη hηδ hδ) (V (Fin.last k)) s - V (Fin.last k) s - δ) := by
  have hlast : π (Fin.last (k + 1)) = 0 := detMDP_greedy_forced k δ η hη hηδ hδ V hV π hπ
  obtain ⟨ρπ, havg, hρL⟩ := detMDP_hasAvgReward_of_last_zero k δ η hη hηδ hδ π hlast
  have hloss : δ - η ≤ supNorm (fun s => δ - ρπ s) := by
    have hL := abs_le_supNorm (fun s => δ - ρπ s) (Fin.last (k + 1))
    rw [hρL, abs_of_pos (by linarith)] at hL
    exact hL
  have hlossAll : ∀ ρπ' : Fin (k + 2) → ℝ,
      HasAvgReward (detMDP k δ η hη hηδ hδ) π ρπ' →
      δ - η ≤ supNorm (fun s => δ - ρπ' s) := by
    intro ρπ' havg'
    rw [hasAvgReward_unique havg' havg]
    exact hloss
  have hres : δ - η ≤ supNorm (fun s =>
      bellmanT (detMDP k δ η hη hηδ hδ) (V (Fin.last k)) s - V (Fin.last k) s - δ) := by
    have hVk : V (Fin.last k) ∈ constTailSubspace (k + 1) k := by
      simpa [Fin.val_last] using detMDP_span_prop k δ η hη hηδ hδ V hV (Fin.last k)
    have hdiff := ((detMDP_oneStep k δ η hη hηδ hδ k (Nat.lt_succ_self k) (V (Fin.last k)) hVk).1
      (Fin.last (k + 1)) (by simp [Fin.val_last])).2.2.2.2
    have hL := abs_le_supNorm (fun s =>
      bellmanT (detMDP k δ η hη hηδ hδ) (V (Fin.last k)) s - V (Fin.last k) s - δ)
      (Fin.last (k + 1))
    rw [hdiff, abs_sub_comm, abs_of_pos (by linarith)] at hL
    exact hL
  exact ⟨hlast, ⟨ρπ, havg, hρL, hloss⟩, hlossAll, hres⟩

lemma detMDP_worstCasePolicyLoss_ge (k : ℕ) (δ η : ℝ) (hη : 0 < η) (hηδ : η < δ) (hδ : δ ≤ 1) :
    δ - η ≤ worstCasePolicyLoss (detMDP k δ η hη hηδ hδ) k δ := by
  let M := detMDP k δ η hη hηδ hδ
  unfold worstCasePolicyLoss
  have hne : (policyLossSet M k δ).Nonempty := by
    let V0 : Fin (k + 1) → (Fin (k + 2) → ℝ) := fun _ _ => 0
    have hV0 : AllowableIterates M k V0 := zero_allowableIterates M k
    obtain ⟨π0, hπ0⟩ := exists_greedy_policy M (V0 (Fin.last k))
    obtain ⟨_, ⟨ρπ, havg, _, _⟩, _, _⟩ :=
      detMDP_loss_and_residual k δ η hη hηδ hδ V0 hV0.toEnlarged π0 hπ0
    exact ⟨supNorm (fun s => δ - ρπ s), V0, π0, ρπ, hV0, hπ0, havg, rfl⟩
  refine le_csInf hne ?_
  rintro ℓ ⟨V, π, ρπ, hV, hπ, havg, rfl⟩
  exact (detMDP_loss_and_residual k δ η hη hηδ hδ V hV.toEnlarged π hπ).2.2.1 ρπ havg

-- Theorem 1: Resolution of FRL-399 (Single Communicating MDP Bounds & Sharp Supremum)

theorem theorem1_single_det_D1 (k : ℕ) (hk : 1 ≤ k) (c : ℝ) (hc0 : 0 < c) (hc2 : c < 2) :
    ∃ (M : MDP (Fin (k + 2)) (Fin 2)) (ρStar : ℝ),
      IsCommunicating M ∧
      IsOptimalGain M ρStar ∧
      IsMinBiasDistance M ρStar 1 ∧
      (∀ (V : Fin (k + 1) → (Fin (k + 2) → ℝ)) (π : Fin (k + 2) → Fin 2),
        EnlargedAllowableIterates M k V → IsGreedy M (V (Fin.last k)) π →
        π (Fin.last (k + 1)) = 0 ∧
        (∃ ρπ : Fin (k + 2) → ℝ, HasAvgReward M π ρπ ∧
          c / ((k : ℝ) + 1) ≤ supNorm (fun s => ρStar - ρπ s)) ∧
        (∀ ρπ : Fin (k + 2) → ℝ, HasAvgReward M π ρπ →
          c / ((k : ℝ) + 1) ≤ supNorm (fun s => ρStar - ρπ s)) ∧
        c / ((k : ℝ) + 1) ≤
          supNorm (fun s => bellmanT M (V (Fin.last k)) s - V (Fin.last k) s - ρStar)) ∧
      c / ((k : ℝ) + 1) ≤ worstCasePolicyLoss M k ρStar := by
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkge2 : (2 : ℝ) ≤ (k : ℝ) + 1 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  let δ : ℝ := 2 / ((k : ℝ) + 1)
  let η : ℝ := (2 - c) / ((k : ℝ) + 1)
  have hη : 0 < η := div_pos (by linarith) hkpos
  have hηδ : η < δ := div_lt_div_of_pos_right (by linarith) hkpos
  have hδ : δ ≤ 1 := (div_le_one hkpos).mpr hkge2
  have hgap : δ - η = c / ((k : ℝ) + 1) := by
    dsimp only [δ, η]
    ring
  have hD : ((k : ℝ) + 1) * δ / 2 = 1 := by
    dsimp only [δ]
    field_simp
  refine ⟨detMDP k δ η hη hηδ hδ, δ, detMDP_communicating k δ η hη hηδ hδ,
    detMDP_optimalGain k δ η hη hηδ hδ, ?_, ?_, ?_⟩
  · simpa [hD] using detMDP_minBiasDistance k δ η hη hηδ hδ
  · intro V π hV hπ
    have hres := detMDP_loss_and_residual k δ η hη hηδ hδ V hV π hπ
    rw [hgap] at hres
    exact ⟨hres.1, ⟨hres.2.1.choose, hres.2.1.choose_spec.1, hres.2.1.choose_spec.2.2⟩,
      hres.2.2.1, hres.2.2.2⟩
  · rw [← hgap]
    exact detMDP_worstCasePolicyLoss_ge k δ η hη hηδ hδ

theorem theorem1_universal_half (k : ℕ) :
    ∃ (M : MDP (Fin (k + 2)) (Fin 2)) (ρStar D : ℝ),
      IsCommunicating M ∧
      IsOptimalGain M ρStar ∧
      IsMinBiasDistance M ρStar D ∧
      0 < D ∧ D ≤ 1 ∧
      (∀ (V : Fin (k + 1) → (Fin (k + 2) → ℝ)) (π : Fin (k + 2) → Fin 2),
        EnlargedAllowableIterates M k V → IsGreedy M (V (Fin.last k)) π →
        (∃ ρπ : Fin (k + 2) → ℝ, HasAvgReward M π ρπ ∧
          (1 / 2 : ℝ) / ((k : ℝ) + 1) ≤ supNorm (fun s => ρStar - ρπ s)) ∧
        (∀ ρπ : Fin (k + 2) → ℝ, HasAvgReward M π ρπ →
          (1 / 2 : ℝ) / ((k : ℝ) + 1) ≤ supNorm (fun s => ρStar - ρπ s))) ∧
      (1 / 2 : ℝ) / ((k : ℝ) + 1) ≤ worstCasePolicyLoss M k ρStar := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hη : (0 : ℝ) < 1 / 2 := by norm_num
    have hηδ : (1 / 2 : ℝ) < 1 := by norm_num
    have hδ : (1 : ℝ) ≤ 1 := le_rfl
    refine ⟨detMDP 0 1 (1 / 2) hη hηδ hδ, 1, 1 / 2,
      detMDP_communicating 0 1 (1 / 2) hη hηδ hδ,
      detMDP_optimalGain 0 1 (1 / 2) hη hηδ hδ, ?_, by norm_num, by norm_num, ?_, ?_⟩
    · simpa using detMDP_minBiasDistance 0 1 (1 / 2) hη hηδ hδ
    · intro V π hV hπ
      have hres := detMDP_loss_and_residual 0 1 (1 / 2) hη hηδ hδ V hV π hπ
      have hval : (1 : ℝ) - 1 / 2 = (1 / 2 : ℝ) / ((0 : ℕ) + 1 : ℝ) := by norm_num
      rw [hval] at hres
      exact ⟨⟨hres.2.1.choose, hres.2.1.choose_spec.1, hres.2.1.choose_spec.2.2⟩, hres.2.2.1⟩
    · have hval : (1 : ℝ) - 1 / 2 = (1 / 2 : ℝ) / ((0 : ℕ) + 1 : ℝ) := by norm_num
      rw [← hval]
      exact detMDP_worstCasePolicyLoss_ge 0 1 (1 / 2) hη hηδ hδ
  · obtain ⟨M, ρStar, hcomm, hopt, hD, hall, hwc⟩ :=
      theorem1_single_det_D1 k hk (1 / 2) (by norm_num) (by norm_num)
    exact ⟨M, ρStar, 1, hcomm, hopt, hD, by norm_num, le_rfl,
      fun V π hV hπ => ⟨(hall V π hV hπ).2.1, (hall V π hV hπ).2.2.1⟩, hwc⟩

theorem theorem1_supremum (k : ℕ) :
    (if k = 0 then (1 : ℝ) else 2 / ((k : ℝ) + 1)) ≤ CommMDPSupLoss k := by
  let target : ℝ := if k = 0 then 1 else 2 / ((k : ℝ) + 1)
  have htarget_pos : 0 < target := by
    dsimp only [target]
    split_ifs
    · norm_num
    · positivity
  have htarget_le_one : target ≤ 1 := by
    dsimp only [target]
    split_ifs with hk0
    · exact le_rfl
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk0)
      rw [div_le_one (by positivity)]
      linarith
  have hD_bounds : 0 < ((k : ℝ) + 1) * target / 2 ∧ ((k : ℝ) + 1) * target / 2 ≤ 1 := by
    dsimp only [target]
    split_ifs with hk0
    · subst hk0
      norm_num
    · have hval : ((k : ℝ) + 1) * (2 / ((k : ℝ) + 1)) / 2 = 1 := by
        have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        field_simp
      rw [hval]
      norm_num
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let η : ℝ := min (target / 2) ε
  have hη : 0 < η := lt_min (by linarith) hε
  have hηδ : η < target := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hηle : η ≤ ε := min_le_right _ _
  let M := detMDP k target η hη hηδ htarget_le_one
  have hmem : worstCasePolicyLoss M k target ∈ CommMDPLossSet k :=
    ⟨k + 1, 1, M, target, ((k : ℝ) + 1) * target / 2,
      detMDP_communicating k target η hη hηδ htarget_le_one,
      detMDP_optimalGain k target η hη hηδ htarget_le_one,
      detMDP_minBiasDistance k target η hη hηδ htarget_le_one,
      hD_bounds.1, hD_bounds.2, rfl⟩
  have hsup : worstCasePolicyLoss M k target ≤ CommMDPSupLoss k :=
    le_csSup (commMDPLossSet_bddAbove k) hmem
  have hwc : target - η ≤ worstCasePolicyLoss M k target :=
    detMDP_worstCasePolicyLoss_ge k target η hη hηδ htarget_le_one
  linarith

-- Section 3: Ergodic (Primitive) Chain M_k^{erg}(delta, eta, q, eps) and Theorem 2

structure ErgParams (k : ℕ) where
  δ : ℝ
  η : ℝ
  q : ℝ
  ε : ℝ
  hq0 : 0 < q
  hq1 : q < 1
  hε0 : 0 < ε
  hε1 : ε < 1
  hδ0 : 0 < δ
  hδ1 : δ ≤ 1
  hη0 : 0 < η
  hη_lt : η < (1 - ε) * (δ / (1 + q * ((k : ℝ) + 1)))
  hD_le : ((k : ℝ) + 1) * (δ / (1 + q * ((k : ℝ) + 1))) / 2 ≤ 1

def ErgParams.rhoStar {k : ℕ} (p : ErgParams k) : ℝ :=
  p.δ / (1 + p.q * ((k : ℝ) + 1))

def ErgParams.B {k : ℕ} (p : ErgParams k) : ℝ :=
  1 / p.q + ((k : ℝ) + 1)

def ErgParams.W {k : ℕ} (p : ErgParams k) : ℝ :=
  1 / p.ε - 1

lemma ErgParams.denom_pos {k : ℕ} (p : ErgParams k) :
    0 < 1 + p.q * ((k : ℝ) + 1) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hq : 0 < p.q := p.hq0
  nlinarith

lemma ErgParams.rhoStar_pos {k : ℕ} (p : ErgParams k) : 0 < p.rhoStar :=
  div_pos p.hδ0 p.denom_pos

lemma ErgParams.rhoStar_lt_δ {k : ℕ} (p : ErgParams k) : p.rhoStar < p.δ := by
  unfold ErgParams.rhoStar
  rw [div_lt_iff₀ p.denom_pos]
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hmul : 0 < p.δ * (p.q * ((k : ℝ) + 1)) := mul_pos p.hδ0 (mul_pos p.hq0 hk)
  linarith

lemma ErgParams.η_le_one {k : ℕ} (p : ErgParams k) : p.η ≤ 1 := by
  have h1 : (1 - p.ε) * p.rhoStar < p.rhoStar := by
    have hε : 0 < p.ε := p.hε0
    have hρ : 0 < p.rhoStar := p.rhoStar_pos
    nlinarith
  have h2 : p.η < (1 - p.ε) * p.rhoStar := p.hη_lt
  linarith [p.rhoStar_lt_δ, p.hδ1]

lemma ErgParams.B_pos {k : ℕ} (p : ErgParams k) : 0 < p.B := by
  unfold ErgParams.B
  have h1 : 0 < 1 / p.q := div_pos one_pos p.hq0
  have h2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  linarith

lemma ErgParams.W_pos {k : ℕ} (p : ErgParams k) : 0 < p.W := by
  unfold ErgParams.W
  have h1 : 1 < 1 / p.ε := (one_lt_div p.hε0).mpr p.hε1
  linarith

lemma ErgParams.B_mul_rhoStar {k : ℕ} (p : ErgParams k) :
    p.B * p.rhoStar = p.δ / p.q := by
  unfold ErgParams.B ErgParams.rhoStar
  have hq : p.q ≠ 0 := ne_of_gt p.hq0
  have hd : 1 + p.q * ((k : ℝ) + 1) ≠ 0 := ne_of_gt p.denom_pos
  field_simp

lemma ErgParams.W_mul_eta_div {k : ℕ} (p : ErgParams k) :
    p.W * (p.η / (1 - p.ε)) = p.η / p.ε := by
  unfold ErgParams.W
  have hε : p.ε ≠ 0 := ne_of_gt p.hε0
  have h1ε : 1 - p.ε ≠ 0 := ne_of_gt (sub_pos.mpr p.hε1)
  field_simp

lemma ErgParams.gap_pos {k : ℕ} (p : ErgParams k) :
    0 < p.rhoStar - p.η / (1 - p.ε) := by
  have h1ε : 0 < 1 - p.ε := sub_pos.mpr p.hε1
  have hlt : p.η / (1 - p.ε) < p.rhoStar := (div_lt_iff₀ h1ε).mpr (by
    have h := p.hη_lt
    unfold ErgParams.rhoStar
    linarith)
  linarith

-- Definition 3.1: The Ergodic Chain M_k^{erg}(delta, eta, q, eps)

def ergMDP {k : ℕ} (p : ErgParams k) : MDP (Fin (k + 2)) (Fin 2) where
  P s a s' :=
    if _hs : s.1 = 0 then
      (if s' = 0 then 1 - p.q else 0) + (if s' = Fin.last (k + 1) then p.q else 0)
    else if a = 0 then
      (if s' = s then 1 - p.ε else 0) + (if s' = ⟨s.1 - 1, by omega⟩ then p.ε else 0)
    else
      if s' = ⟨s.1 - 1, by omega⟩ then 1 else 0
  r s a :=
    if s.1 = 0 then p.δ
    else if a = 0 then p.η
    else 0
  P_nonneg s a s' := by
    have hq0 := p.hq0
    have hq1 := p.hq1
    have hε0 := p.hε0
    have hε1 := p.hε1
    split_ifs <;> linarith
  P_sum_one s a := by
    by_cases hs : s.1 = 0
    · simp only [hs, ↓reduceDIte, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      ring
    · by_cases ha : a = 0
      · simp only [hs, ↓reduceDIte, ha, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ]
        ring
      · simp only [hs, ↓reduceDIte, ha, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
  r_nonneg s a := by
    have hδ0 := p.hδ0
    have hη0 := p.hη0
    split_ifs <;> linarith
  r_le_one s a := by
    have hδ1 := p.hδ1
    have hη1 := p.η_le_one
    split_ifs <;> linarith

lemma ergMDP_Q_zero {k : ℕ} (p : ErgParams k) (v : Fin (k + 2) → ℝ) (a : Fin 2) :
    Q (ergMDP p) v 0 a = p.δ + (1 - p.q) * v 0 + p.q * v (Fin.last (k + 1)) := by
  unfold Q ergMDP
  simp only [Fin.val_zero, ↓reduceDIte, ↓reduceIte]
  have hsum :
      ∑ s' : Fin (k + 2),
          ((if s' = 0 then 1 - p.q else 0) + (if s' = Fin.last (k + 1) then p.q else 0)) * v s' =
        (1 - p.q) * v 0 + p.q * v (Fin.last (k + 1)) := by
    calc ∑ s' : Fin (k + 2),
            ((if s' = 0 then 1 - p.q else 0) + (if s' = Fin.last (k + 1) then p.q else 0)) * v s'
        = ∑ s' : Fin (k + 2),
            ((if s' = 0 then (1 - p.q) * v s' else 0) +
             (if s' = Fin.last (k + 1) then p.q * v s' else 0)) := by
          refine Finset.sum_congr rfl fun s' _ => ?_
          split_ifs <;> ring
      _ = (∑ s' : Fin (k + 2), if s' = 0 then (1 - p.q) * v s' else 0) +
          ∑ s' : Fin (k + 2), if s' = Fin.last (k + 1) then p.q * v s' else 0 :=
          Finset.sum_add_distrib
      _ = (1 - p.q) * v 0 + p.q * v (Fin.last (k + 1)) := by simp
  rw [hsum]
  ring

lemma ergMDP_Q_pos_0 {k : ℕ} (p : ErgParams k) (v : Fin (k + 2) → ℝ)
    (s : Fin (k + 2)) (hs : 0 < s.1) :
    Q (ergMDP p) v s 0 = p.η + (1 - p.ε) * v s + p.ε * v ⟨s.1 - 1, by omega⟩ := by
  unfold Q ergMDP
  have hs0 : s.1 ≠ 0 := Nat.pos_iff_ne_zero.mp hs
  simp only [hs0, ↓reduceDIte, ↓reduceIte]
  have hsum :
      ∑ s' : Fin (k + 2),
          ((if s' = s then 1 - p.ε else 0) +
           (if s' = ⟨s.1 - 1, by omega⟩ then p.ε else 0)) * v s' =
        (1 - p.ε) * v s + p.ε * v ⟨s.1 - 1, by omega⟩ := by
    calc ∑ s' : Fin (k + 2),
            ((if s' = s then 1 - p.ε else 0) +
             (if s' = ⟨s.1 - 1, by omega⟩ then p.ε else 0)) * v s'
        = ∑ s' : Fin (k + 2),
            ((if s' = s then (1 - p.ε) * v s' else 0) +
             (if s' = ⟨s.1 - 1, by omega⟩ then p.ε * v s' else 0)) := by
          refine Finset.sum_congr rfl fun s' _ => ?_
          split_ifs <;> ring
      _ = (∑ s' : Fin (k + 2), if s' = s then (1 - p.ε) * v s' else 0) +
          ∑ s' : Fin (k + 2), if s' = ⟨s.1 - 1, by omega⟩ then p.ε * v s' else 0 :=
          Finset.sum_add_distrib
      _ = (1 - p.ε) * v s + p.ε * v ⟨s.1 - 1, by omega⟩ := by simp
  rw [hsum]
  ring

lemma ergMDP_Q_pos_1 {k : ℕ} (p : ErgParams k) (v : Fin (k + 2) → ℝ)
    (s : Fin (k + 2)) (hs : 0 < s.1) :
    Q (ergMDP p) v s 1 = v ⟨s.1 - 1, by omega⟩ := by
  unfold Q ergMDP
  have hs0 : s.1 ≠ 0 := Nat.pos_iff_ne_zero.mp hs
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [hs0, ↓reduceDIte, h10, ↓reduceIte, zero_add]
  have hterm : ∀ s' : Fin (k + 2),
      (if s' = ⟨s.1 - 1, by omega⟩ then (1 : ℝ) else 0) * v s' =
        if s' = ⟨s.1 - 1, by omega⟩ then v s' else 0 := by
    intro s'
    split_ifs <;> ring
  simp_rw [hterm]
  simp

-- Lemma 3.1: Primitivity (P_pi^{2L} > 0) and Ergodicity

lemma ergMDP_PPol_zero_zero_pos {k : ℕ} (p : ErgParams k) (π : Fin (k + 2) → Fin 2) :
    0 < PPol (ergMDP p) π 0 0 := by
  unfold PPol ergMDP
  have hq0 := p.hq0
  have hq1 := p.hq1
  simp only [Fin.val_zero, ↓reduceDIte, ↓reduceIte]
  split_ifs <;> linarith

lemma ergMDP_PPol_zero_last_pos {k : ℕ} (p : ErgParams k) (π : Fin (k + 2) → Fin 2) :
    0 < PPol (ergMDP p) π 0 (Fin.last (k + 1)) := by
  unfold PPol ergMDP
  have hq0 := p.hq0
  have hq1 := p.hq1
  simp only [Fin.val_zero, ↓reduceDIte, ↓reduceIte]
  split_ifs <;> linarith

lemma ergMDP_PPol_step_left_pos {k : ℕ} (p : ErgParams k) (π : Fin (k + 2) → Fin 2)
    (u : Fin (k + 2)) (hu : 0 < u.1) :
    0 < PPol (ergMDP p) π u ⟨u.1 - 1, by omega⟩ := by
  unfold PPol ergMDP
  have hu0 : u.1 ≠ 0 := Nat.pos_iff_ne_zero.mp hu
  have hε0 := p.hε0
  have hε1 := p.hε1
  simp only [hu0, ↓reduceDIte]
  by_cases ha : π u = 0
  · simp only [ha, ↓reduceIte]
    split_ifs <;> linarith
  · simp only [ha, ↓reduceIte]
    norm_num

lemma ergMDP_walk_down_pos {k : ℕ} (p : ErgParams k) (π : Fin (k + 2) → Fin 2) :
    ∀ (d : ℕ) (s : Fin (k + 2)) (hd : d ≤ s.1),
      0 < ((PPol (ergMDP p) π) ^ d) s ⟨s.1 - d, by omega⟩
  | 0, s, _ => by
      simp only [pow_zero, Matrix.one_apply, Nat.sub_zero, Fin.eta, ↓reduceIte]
      norm_num
  | d + 1, s, hd => by
      have hspos : 0 < s.1 := by omega
      let s1 : Fin (k + 2) := ⟨s.1 - 1, by omega⟩
      have hd1 : d ≤ s1.1 := by dsimp [s1]; omega
      have hfirst : 0 < ((PPol (ergMDP p) π) ^ 1) s s1 := by
        rw [pow_one]
        exact ergMDP_PPol_step_left_pos p π s hspos
      have hrest : 0 < ((PPol (ergMDP p) π) ^ d) s1 ⟨s1.1 - d, by omega⟩ :=
        ergMDP_walk_down_pos p π d s1 hd1
      have htarget : (⟨s1.1 - d, by omega⟩ : Fin (k + 2)) = ⟨s.1 - (d + 1), by omega⟩ := by
        ext
        dsimp [s1]
        omega
      rw [htarget] at hrest
      have hmul := PPol_pow_add_ge_mul (ergMDP p) π 1 d s s1 ⟨s.1 - (d + 1), by omega⟩
      rw [Nat.add_comm 1 d] at hmul
      exact lt_of_lt_of_le (mul_pos hfirst hrest) hmul

lemma ergMDP_stay_zero_pos {k : ℕ} (p : ErgParams k) (π : Fin (k + 2) → Fin 2) :
    ∀ r : ℕ, 0 < ((PPol (ergMDP p) π) ^ r) 0 0
  | 0 => by
      simp only [pow_zero, Matrix.one_apply, ↓reduceIte]
      norm_num
  | r + 1 => by
      have hr := ergMDP_stay_zero_pos p π r
      have h1 : 0 < ((PPol (ergMDP p) π) ^ 1) 0 0 := by
        rw [pow_one]
        exact ergMDP_PPol_zero_zero_pos p π
      exact lt_of_lt_of_le (mul_pos hr h1) (PPol_pow_add_ge_mul (ergMDP p) π r 1 0 0 0)

def ergDistFromZero (k : ℕ) (s' : Fin (k + 2)) : ℕ :=
  if s'.1 = 0 then 0 else k + 2 - s'.1

lemma ergDistFromZero_le (k : ℕ) (s' : Fin (k + 2)) :
    ergDistFromZero k s' ≤ k + 1 := by
  unfold ergDistFromZero
  split_ifs <;> omega

lemma ergMDP_from_zero_pos {k : ℕ} (p : ErgParams k) (π : Fin (k + 2) → Fin 2)
    (s' : Fin (k + 2)) :
    0 < ((PPol (ergMDP p) π) ^ (ergDistFromZero k s')) 0 s' := by
  unfold ergDistFromZero
  by_cases hs' : s'.1 = 0
  · simp only [hs', ↓reduceIte, pow_zero, Matrix.one_apply]
    have hs0 : (0 : Fin (k + 2)) = s' := Fin.ext hs'.symm
    rw [if_pos hs0]
    norm_num
  · simp only [hs', ↓reduceIte]
    have hstep1 : 0 < ((PPol (ergMDP p) π) ^ 1) 0 (Fin.last (k + 1)) := by
      rw [pow_one]
      exact ergMDP_PPol_zero_last_pos p π
    have hd : k + 1 - s'.1 ≤ (Fin.last (k + 1)).1 := by
      simp only [Fin.val_last]
      omega
    have hwalk : 0 < ((PPol (ergMDP p) π) ^ (k + 1 - s'.1)) (Fin.last (k + 1))
        ⟨(Fin.last (k + 1)).1 - (k + 1 - s'.1), by omega⟩ :=
      ergMDP_walk_down_pos p π (k + 1 - s'.1) (Fin.last (k + 1)) hd
    have htarget : (⟨(Fin.last (k + 1)).1 - (k + 1 - s'.1), by omega⟩ : Fin (k + 2)) = s' := by
      ext
      simp only [Fin.val_last]
      omega
    rw [htarget] at hwalk
    have hmul := PPol_pow_add_ge_mul (ergMDP p) π 1 (k + 1 - s'.1) 0 (Fin.last (k + 1)) s'
    have hsum : 1 + (k + 1 - s'.1) = k + 2 - s'.1 := by omega
    rw [hsum] at hmul
    exact lt_of_lt_of_le (mul_pos hstep1 hwalk) hmul

theorem ergMDP_primitive {k : ℕ} (p : ErgParams k) (π : Fin (k + 2) → Fin 2)
    (s s' : Fin (k + 2)) :
    0 < ((PPol (ergMDP p) π) ^ (2 * (k + 1))) s s' := by
  have h1 : 0 < ((PPol (ergMDP p) π) ^ s.1) s 0 := by
    have hw := ergMDP_walk_down_pos p π s.1 s le_rfl
    have h0 : (⟨s.1 - s.1, by omega⟩ : Fin (k + 2)) = 0 := by ext; simp
    rwa [h0] at hw
  let d : ℕ := ergDistFromZero k s'
  have hd_le : d ≤ k + 1 := ergDistFromZero_le k s'
  have hs_le : s.1 ≤ k + 1 := by omega
  let r : ℕ := 2 * (k + 1) - s.1 - d
  have h2 : 0 < ((PPol (ergMDP p) π) ^ r) 0 0 := ergMDP_stay_zero_pos p π r
  have h3 : 0 < ((PPol (ergMDP p) π) ^ d) 0 s' := ergMDP_from_zero_pos p π s'
  have h12 : 0 < ((PPol (ergMDP p) π) ^ (s.1 + r)) s 0 :=
    lt_of_lt_of_le (mul_pos h1 h2) (PPol_pow_add_ge_mul (ergMDP p) π s.1 r s 0 0)
  have h123 : 0 < ((PPol (ergMDP p) π) ^ (s.1 + r + d)) s s' :=
    lt_of_lt_of_le (mul_pos h12 h3) (PPol_pow_add_ge_mul (ergMDP p) π (s.1 + r) d s 0 s')
  have hsum : s.1 + r + d = 2 * (k + 1) := by dsimp [r]; omega
  rwa [hsum] at h123

theorem ergMDP_ergodic {k : ℕ} (p : ErgParams k) : IsErgodic (ergMDP p) :=
  fun π => ⟨2 * (k + 1), by omega, ergMDP_primitive p π⟩

-- Lemma 3.2: Exact Optimal Gain, Uniqueness of Bellman Solutions, and Exact Bias Distance D

def ergBiasStar {k : ℕ} (p : ErgParams k) (s : Fin (k + 2)) : ℝ :=
  ((k + 1 : ℝ) / 2 - (s.1 : ℝ)) * p.rhoStar

lemma ergBiasStar_isBellmanSol {k : ℕ} (p : ErgParams k) :
    IsBellmanSol (ergMDP p) p.rhoStar (ergBiasStar p) := by
  intro s
  rw [bellmanT_fin2]
  by_cases hs : s.1 = 0
  · have hs0 : s = 0 := Fin.ext hs
    subst hs0
    rw [ergMDP_Q_zero, ergMDP_Q_zero, max_self]
    unfold ergBiasStar ErgParams.rhoStar
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_last, Nat.cast_add, Nat.cast_one]
    have hd : 1 + p.q * ((k : ℝ) + 1) ≠ 0 := ne_of_gt p.denom_pos
    field_simp
    ring
  · have hspos : 0 < s.1 := Nat.pos_of_ne_zero hs
    rw [ergMDP_Q_pos_0 p (ergBiasStar p) s hspos, ergMDP_Q_pos_1 p (ergBiasStar p) s hspos]
    simp only [ergBiasStar]
    have hcast : ((s.1 - 1 : ℕ) : ℝ) = (s.1 : ℝ) - 1 := by
      rw [Nat.cast_sub hspos, Nat.cast_one]
    rw [hcast]
    have hη_lt : p.η < (1 - p.ε) * p.rhoStar := p.hη_lt
    rw [max_eq_right]
    · ring
    · nlinarith

theorem ergMDP_bellmanSol_iff {k : ℕ} (p : ErgParams k) (h : Fin (k + 2) → ℝ) :
    IsBellmanSol (ergMDP p) p.rhoStar h ↔
      ∃ c : ℝ, ∀ s : Fin (k + 2), h s = c - (s.1 : ℝ) * p.rhoStar := by
  constructor
  · intro hB
    refine ⟨h 0, ?_⟩
    have hstep : ∀ s : Fin (k + 2), 0 < s.1 → h s = h ⟨s.1 - 1, by omega⟩ - p.rhoStar := by
      intro s hspos
      have hBs := hB s
      rw [bellmanT_fin2, ergMDP_Q_pos_0 p h s hspos, ergMDP_Q_pos_1 p h s hspos] at hBs
      have hle1 : h ⟨s.1 - 1, by omega⟩ ≤ h s + p.rhoStar := by
        rw [← hBs]
        exact le_max_right _ _
      have hq0_lt : p.η + (1 - p.ε) * h s + p.ε * h ⟨s.1 - 1, by omega⟩ < h s + p.rhoStar := by
        have hε0 := p.hε0
        have hη_lt : p.η < (1 - p.ε) * p.rhoStar := p.hη_lt
        nlinarith
      have hsecond : h ⟨s.1 - 1, by omega⟩ = h s + p.rhoStar := by
        rcases max_choice (p.η + (1 - p.ε) * h s + p.ε * h ⟨s.1 - 1, by omega⟩)
            (h ⟨s.1 - 1, by omega⟩) with h1 | h2
        · linarith
        · linarith
      linarith
    have hind : ∀ (n : ℕ) (hn : n < k + 2), h ⟨n, hn⟩ = h 0 - (n : ℝ) * p.rhoStar := by
      intro n
      induction n with
      | zero =>
          intro hn
          have hz : (⟨0, hn⟩ : Fin (k + 2)) = 0 := rfl
          simp [hz]
      | succ m ih =>
          intro hn
          have hm : m < k + 2 := by omega
          have hs := hstep ⟨m + 1, hn⟩ (Nat.succ_pos m)
          have hih := ih hm
          simp only [Nat.add_sub_cancel] at hs
          rw [hs, hih, Nat.cast_add, Nat.cast_one]
          ring
    intro s
    exact hind s.1 s.2
  · rintro ⟨c, hc⟩
    have hshift : h = fun s => ergBiasStar p s + (c - (k + 1 : ℝ) / 2 * p.rhoStar) := by
      funext s
      rw [hc s]
      unfold ergBiasStar
      ring
    intro s
    rw [hshift, bellmanT_add_const, ergBiasStar_isBellmanSol p s]
    ring

theorem ergMDP_optimalGain {k : ℕ} (p : ErgParams k) :
    IsOptimalGain (ergMDP p) p.rhoStar :=
  (bellman_optimal_gain (ergMDP p) p.rhoStar (ergBiasStar p) (ergBiasStar_isBellmanSol p)).1

theorem ergMDP_minBiasDistance {k : ℕ} (p : ErgParams k) :
    IsMinBiasDistance (ergMDP p) p.rhoStar (((k : ℝ) + 1) * p.rhoStar / 2) := by
  have harith := arith_prog_min_supNorm (k + 1) (Nat.succ_pos k) p.rhoStar p.rhoStar_pos
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
  rw [hcast] at harith
  constructor
  · refine ⟨ergBiasStar p, ergBiasStar_isBellmanSol p, ?_⟩
    have heq : ergBiasStar p =
        fun s : Fin (k + 2) => ((k : ℝ) + 1) * p.rhoStar / 2 - (s.1 : ℝ) * p.rhoStar := by
      funext s
      unfold ergBiasStar
      ring
    rw [heq]
    exact harith.2.1
  · rintro d ⟨h, hB, rfl⟩
    obtain ⟨c, hc⟩ := (ergMDP_bellmanSol_iff p h).mp hB
    have hfun : h = fun s : Fin (k + 2) => c - (s.1 : ℝ) * p.rhoStar := funext hc
    rw [hfun]
    exact harith.1 c

-- Lemma 3.3: Closed-Form Poisson Solution and Exact Policy Loss for Every Policy

def lingerCount (k : ℕ) (π : Fin (k + 2) → Fin 2) : ℕ :=
  ((Finset.range (k + 1)).filter (fun i =>
    if h : i < k + 1 then π ⟨i + 1, by omega⟩ = 0 else False)).card

def ergTau {k : ℕ} (p : ErgParams k) (π : Fin (k + 2) → Fin 2) (s : Fin (k + 2)) : ℝ :=
  if π s = 0 then 1 / p.ε else 1

def ergRbar {k : ℕ} (p : ErgParams k) (π : Fin (k + 2) → Fin 2) (s : Fin (k + 2)) : ℝ :=
  if π s = 0 then p.η / p.ε else 0

def ergRhoPol {k : ℕ} (p : ErgParams k) (π : Fin (k + 2) → Fin 2) : ℝ :=
  (p.δ / p.q + (lingerCount k π : ℝ) * (p.η / p.ε)) /
    (p.B + (lingerCount k π : ℝ) * p.W)

def ergHPol {k : ℕ} (p : ErgParams k) (π : Fin (k + 2) → Fin 2) (s : Fin (k + 2)) : ℝ :=
  ∑ i ∈ Finset.range s.1,
    if hi : i < k + 1 then
      ergRbar p π ⟨i + 1, by omega⟩ - ergTau p π ⟨i + 1, by omega⟩ * ergRhoPol p π
    else 0

lemma erg_denom_pol_pos {k : ℕ} (p : ErgParams k) (π : Fin (k + 2) → Fin 2) :
    0 < p.B + (lingerCount k π : ℝ) * p.W := by
  have hB := p.B_pos
  have hW := p.W_pos
  have hm : (0 : ℝ) ≤ (lingerCount k π : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma erg_sum_tau {k : ℕ} (p : ErgParams k) (π : Fin (k + 2) → Fin 2) :
    (∑ i ∈ Finset.range (k + 1),
        if hi : i < k + 1 then ergTau p π ⟨i + 1, by omega⟩ else 0) =
      ((k : ℝ) + 1) + (lingerCount k π : ℝ) * p.W := by
  have hrew : ∀ i ∈ Finset.range (k + 1),
      (if hi : i < k + 1 then ergTau p π ⟨i + 1, by omega⟩ else 0) =
        1 + if (if h : i < k + 1 then π ⟨i + 1, by omega⟩ = 0 else False) then p.W else 0 := by
    intro i hi
    have hlt : i < k + 1 := Finset.mem_range.mp hi
    simp only [hlt, ↓reduceDIte, ergTau, ErgParams.W]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rfl

lemma erg_sum_rbar {k : ℕ} (p : ErgParams k) (π : Fin (k + 2) → Fin 2) :
    (∑ i ∈ Finset.range (k + 1),
        if hi : i < k + 1 then ergRbar p π ⟨i + 1, by omega⟩ else 0) =
      (lingerCount k π : ℝ) * (p.η / p.ε) := by
  have hrew : ∀ i ∈ Finset.range (k + 1),
      (if hi : i < k + 1 then ergRbar p π ⟨i + 1, by omega⟩ else 0) =
        if (if h : i < k + 1 then π ⟨i + 1, by omega⟩ = 0 else False) then p.η / p.ε else 0 := by
    intro i hi
    have hlt : i < k + 1 := Finset.mem_range.mp hi
    simp only [hlt, ↓reduceDIte, ergRbar]
  rw [Finset.sum_congr rfl hrew, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  rfl

lemma ergHPol_zero {k : ℕ} (p : ErgParams k) (π : Fin (k + 2) → Fin 2) :
    ergHPol p π 0 = 0 := by
  simp [ergHPol]

lemma ergHPol_succ {k : ℕ} (p : ErgParams k) (π : Fin (k + 2) → Fin 2)
    (s : Fin (k + 2)) (hs : 0 < s.1) :
    ergHPol p π s =
      ergHPol p π ⟨s.1 - 1, by omega⟩ + ergRbar p π s - ergTau p π s * ergRhoPol p π := by
  unfold ergHPol
  have hs1 : s.1 = (s.1 - 1) + 1 := by omega
  conv_lhs => rw [hs1, Finset.sum_range_succ]
  have hlt : s.1 - 1 < k + 1 := by omega
  simp only [hlt, ↓reduceDIte]
  have hfin : (⟨s.1 - 1 + 1, by omega⟩ : Fin (k + 2)) = s := by
    ext
    dsimp
    omega
  rw [hfin]
  ring

lemma ergHPol_last {k : ℕ} (p : ErgParams k) (π : Fin (k + 2) → Fin 2) :
    ergHPol p π (Fin.last (k + 1)) = (ergRhoPol p π - p.δ) / p.q := by
  have hsum :
      ergHPol p π (Fin.last (k + 1)) =
        (lingerCount k π : ℝ) * (p.η / p.ε) -
          (((k : ℝ) + 1) + (lingerCount k π : ℝ) * p.W) * ergRhoPol p π := by
    unfold ergHPol
    simp only [Fin.val_last]
    have hsplit :
        ∀ i ∈ Finset.range (k + 1),
          (if hi : i < k + 1 then
              ergRbar p π ⟨i + 1, by omega⟩ - ergTau p π ⟨i + 1, by omega⟩ * ergRhoPol p π
            else 0) =
            (if hi : i < k + 1 then ergRbar p π ⟨i + 1, by omega⟩ else 0) -
              (if hi : i < k + 1 then ergTau p π ⟨i + 1, by omega⟩ else 0) * ergRhoPol p π := by
      intro i hi
      have hlt : i < k + 1 := Finset.mem_range.mp hi
      simp only [hlt, ↓reduceDIte]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul,
      erg_sum_rbar, erg_sum_tau]
  rw [hsum]
  have hq : p.q ≠ 0 := ne_of_gt p.hq0
  have hden : p.B + (lingerCount k π : ℝ) * p.W ≠ 0 := ne_of_gt (erg_denom_pol_pos p π)
  have hmul_rho : ergRhoPol p π * (p.B + (lingerCount k π : ℝ) * p.W) =
      p.δ / p.q + (lingerCount k π : ℝ) * (p.η / p.ε) := div_mul_cancel₀ _ hden
  unfold ErgParams.B at hmul_rho
  have hstep :
      (lingerCount k π : ℝ) * (p.η / p.ε) -
          (((k : ℝ) + 1) + (lingerCount k π : ℝ) * p.W) * ergRhoPol p π =
        (ergRhoPol p π - p.δ) / p.q := by
    have hdiv : ergRhoPol p π * (1 / p.q) - p.δ / p.q = (ergRhoPol p π - p.δ) / p.q := by ring
    linarith
  exact hstep

theorem ergMDP_poisson_exact {k : ℕ} (p : ErgParams k) (π : Fin (k + 2) → Fin 2) :
    (∀ s : Fin (k + 2),
      rPol (ergMDP p) π s + (PPol (ergMDP p) π).mulVec (ergHPol p π) s =
        ergHPol p π s + ergRhoPol p π) ∧
    HasAvgReward (ergMDP p) π (fun _ => ergRhoPol p π) := by
  have hP : ∀ s : Fin (k + 2),
      rPol (ergMDP p) π s + (PPol (ergMDP p) π).mulVec (ergHPol p π) s =
        ergHPol p π s + ergRhoPol p π := by
    intro s
    have hQeq : rPol (ergMDP p) π s + (PPol (ergMDP p) π).mulVec (ergHPol p π) s =
        Q (ergMDP p) (ergHPol p π) s (π s) := rfl
    rw [hQeq]
    by_cases hs : s.1 = 0
    · have hs0 : s = 0 := Fin.ext hs
      subst hs0
      rw [ergMDP_Q_zero, ergHPol_zero, ergHPol_last]
      have hq : p.q ≠ 0 := ne_of_gt p.hq0
      field_simp
      ring
    · have hspos : 0 < s.1 := Nat.pos_of_ne_zero hs
      have hsucc := ergHPol_succ p π s hspos
      match ha : π s with
      | ⟨0, _⟩ =>
          have ha0 : π s = 0 := ha
          change Q (ergMDP p) (ergHPol p π) s 0 = ergHPol p π s + ergRhoPol p π
          rw [ergMDP_Q_pos_0 p (ergHPol p π) s hspos]
          simp only [ergRbar, ergTau, ha0, ↓reduceIte] at hsucc
          have hε : p.ε ≠ 0 := ne_of_gt p.hε0
          have hdiff : ergHPol p π ⟨s.1 - 1, by omega⟩ - ergHPol p π s =
              (ergRhoPol p π - p.η) / p.ε := by
            field_simp at hsucc ⊢
            linarith
          have hmul : p.ε * (ergHPol p π ⟨s.1 - 1, by omega⟩ - ergHPol p π s) =
              ergRhoPol p π - p.η := by
            rw [hdiff]
            field_simp
          linarith
      | ⟨1, _⟩ =>
          have ha1 : π s = 1 := ha
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          change Q (ergMDP p) (ergHPol p π) s 1 = ergHPol p π s + ergRhoPol p π
          rw [ergMDP_Q_pos_1 p (ergHPol p π) s hspos]
          simp only [ergRbar, ergTau, ha1, h10, ↓reduceIte] at hsucc
          linarith
  exact ⟨hP, poisson_policy_eval (ergMDP p) π (ergHPol p π) (ergRhoPol p π) hP⟩

theorem ergMDP_loss_identity {k : ℕ} (p : ErgParams k) (π : Fin (k + 2) → Fin 2) :
    p.rhoStar - ergRhoPol p π =
      ((lingerCount k π : ℝ) * p.W / (p.B + (lingerCount k π : ℝ) * p.W)) *
        (p.rhoStar - p.η / (1 - p.ε)) := by
  unfold ergRhoPol
  rw [← p.B_mul_rhoStar, ← p.W_mul_eta_div]
  have hden : p.B + (lingerCount k π : ℝ) * p.W ≠ 0 := ne_of_gt (erg_denom_pol_pos p π)
  field_simp
  ring

theorem ergMDP_loss_lower_of_linger {k : ℕ} (p : ErgParams k) (π : Fin (k + 2) → Fin 2)
    (hm : 1 ≤ lingerCount k π) :
    (p.W / (p.B + p.W)) * (p.rhoStar - p.η / (1 - p.ε)) ≤ p.rhoStar - ergRhoPol p π := by
  rw [ergMDP_loss_identity]
  have hB := p.B_pos
  have hW := p.W_pos
  have hgap := p.gap_pos
  have hm1 : (1 : ℝ) ≤ (lingerCount k π : ℝ) := Nat.one_le_cast.mpr hm
  have hden1 : 0 < p.B + p.W := by linarith
  have hden2 : 0 < p.B + (lingerCount k π : ℝ) * p.W := erg_denom_pol_pos p π
  have hfrac : p.W / (p.B + p.W) ≤
      (lingerCount k π : ℝ) * p.W / (p.B + (lingerCount k π : ℝ) * p.W) := by
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith [mul_pos hB hW]
  exact mul_le_mul_of_nonneg_right hfrac (le_of_lt hgap)

lemma lingerCount_ge_one_of_last_zero {k : ℕ} (π : Fin (k + 2) → Fin 2)
    (hlast : π (Fin.last (k + 1)) = 0) :
    1 ≤ lingerCount k π := by
  unfold lingerCount
  refine Finset.card_pos.mpr ⟨k, ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.lt_succ_self k, ?_⟩
  simp only [Nat.lt_succ_self k, ↓reduceDIte]
  exact hlast

-- Lemma 3.4: Span-Subspace Propagation and Forced Greedy Action on M_k^{erg}

lemma ergMDP_oneStep {k : ℕ} (p : ErgParams k) (j : ℕ) (hj : j < k + 1)
    (v : Fin (k + 2) → ℝ) (hv : v ∈ constTailSubspace (k + 1) j) :
    (∀ s : Fin (k + 2), j + 1 ≤ s.1 →
      Q (ergMDP p) v s 0 = p.η + v ⟨j, by omega⟩ ∧
      Q (ergMDP p) v s 1 = v ⟨j, by omega⟩ ∧
      Q (ergMDP p) v s 1 < Q (ergMDP p) v s 0 ∧
      bellmanT (ergMDP p) v s = p.η + v ⟨j, by omega⟩ ∧
      bellmanT (ergMDP p) v s - v s = p.η) ∧
    bellmanT (ergMDP p) v ∈ constTailSubspace (k + 1) (j + 1) ∧
    bellmanT (ergMDP p) v - v ∈ constTailSubspace (k + 1) (j + 1) := by
  have hpoint : ∀ s : Fin (k + 2), j + 1 ≤ s.1 →
      Q (ergMDP p) v s 0 = p.η + v ⟨j, by omega⟩ ∧
      Q (ergMDP p) v s 1 = v ⟨j, by omega⟩ ∧
      Q (ergMDP p) v s 1 < Q (ergMDP p) v s 0 ∧
      bellmanT (ergMDP p) v s = p.η + v ⟨j, by omega⟩ ∧
      bellmanT (ergMDP p) v s - v s = p.η := by
    intro s hs
    have hspos : 0 < s.1 := by omega
    have hvs : v s = v ⟨j, by omega⟩ := hv s ⟨j, by omega⟩ (by omega) le_rfl
    have hvpred : v ⟨s.1 - 1, by omega⟩ = v ⟨j, by omega⟩ :=
      hv ⟨s.1 - 1, by omega⟩ ⟨j, by omega⟩ (by dsimp; omega) le_rfl
    have hq0 : Q (ergMDP p) v s 0 = p.η + v ⟨j, by omega⟩ := by
      rw [ergMDP_Q_pos_0 p v s hspos, hvs, hvpred]
      ring
    have hq1 : Q (ergMDP p) v s 1 = v ⟨j, by omega⟩ := by
      rw [ergMDP_Q_pos_1 p v s hspos, hvpred]
    have hlt : Q (ergMDP p) v s 1 < Q (ergMDP p) v s 0 := by
      linarith [p.hη0]
    have hT : bellmanT (ergMDP p) v s = p.η + v ⟨j, by omega⟩ := by
      rw [bellmanT_fin2, max_eq_left (le_of_lt hlt), hq0]
    have hdiff : bellmanT (ergMDP p) v s - v s = p.η := by
      rw [hT, hvs]
      ring
    exact ⟨hq0, hq1, hlt, hT, hdiff⟩
  refine ⟨hpoint, ?_, ?_⟩
  · intro s t hs ht
    rw [(hpoint s hs).2.2.2.1, (hpoint t ht).2.2.2.1]
  · intro s t hs ht
    simp only [Pi.sub_apply]
    rw [(hpoint s hs).2.2.2.2, (hpoint t ht).2.2.2.2]

theorem ergMDP_span_prop {k : ℕ} (p : ErgParams k)
    (V : Fin (k + 1) → (Fin (k + 2) → ℝ))
    (hV : EnlargedAllowableIterates (ergMDP p) k V) :
    ∀ i : Fin (k + 1), V i ∈ constTailSubspace (k + 1) i.1 := by
  have hind : ∀ n : ℕ, ∀ hn : n < k + 1, V ⟨n, hn⟩ ∈ constTailSubspace (k + 1) n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro hn
        rcases Nat.eq_zero_or_pos n with rfl | hnpos
        · obtain ⟨c, hc⟩ := hV.1
          have h0 : V ⟨0, hn⟩ = fun _ => c := hc
          rw [h0]
          exact const_mem_constTailSubspace (k + 1) 0 c
        · have hmem := hV.2 ⟨n, hn⟩ hnpos
          have hsub :
              Submodule.span ℝ
                  ({fun _ : Fin (k + 2) => (1 : ℝ)} ∪
                    {w | ∃ j : Fin (k + 1), j.1 < n ∧
                      (w = V j ∨ w = bellmanT (ergMDP p) (V j))}) ≤
                constTailSubspace (k + 1) n := by
            rw [Submodule.span_le]
            rintro w (hw1 | ⟨j, hj, rfl | rfl⟩)
            · rw [Set.mem_singleton_iff] at hw1
              rw [hw1]
              exact const_mem_constTailSubspace (k + 1) n 1
            · have hjmem : V j ∈ constTailSubspace (k + 1) j.1 := ih j.1 hj j.2
              exact constTailSubspace_mono (le_of_lt hj) hjmem
            · have hjmem : V j ∈ constTailSubspace (k + 1) j.1 := ih j.1 hj j.2
              have hTmem : bellmanT (ergMDP p) (V j) ∈ constTailSubspace (k + 1) (j.1 + 1) :=
                (ergMDP_oneStep p j.1 j.2 (V j) hjmem).2.1
              exact constTailSubspace_mono hj hTmem
          exact hsub hmem
  intro i
  exact hind i.1 i.2

theorem ergMDP_greedy_forced {k : ℕ} (p : ErgParams k)
    (V : Fin (k + 1) → (Fin (k + 2) → ℝ))
    (hV : EnlargedAllowableIterates (ergMDP p) k V)
    (π : Fin (k + 2) → Fin 2) (hπ : IsGreedy (ergMDP p) (V (Fin.last k)) π) :
    π (Fin.last (k + 1)) = 0 := by
  have hVk : V (Fin.last k) ∈ constTailSubspace (k + 1) k := by
    simpa [Fin.val_last] using ergMDP_span_prop p V hV (Fin.last k)
  have hone := (ergMDP_oneStep p k (Nat.lt_succ_self k) (V (Fin.last k)) hVk).1
    (Fin.last (k + 1)) (by simp [Fin.val_last])
  have hlt : Q (ergMDP p) (V (Fin.last k)) (Fin.last (k + 1)) 1 <
      Q (ergMDP p) (V (Fin.last k)) (Fin.last (k + 1)) 0 := hone.2.2.1
  have hT : bellmanT (ergMDP p) (V (Fin.last k)) (Fin.last (k + 1)) =
      Q (ergMDP p) (V (Fin.last k)) (Fin.last (k + 1)) 0 := by
    rw [hone.2.2.2.1, hone.1]
  have hgreedy := hπ (Fin.last (k + 1))
  rw [hT] at hgreedy
  match ha : π (Fin.last (k + 1)) with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ =>
      have h1 : π (Fin.last (k + 1)) = 1 := ha
      rw [h1] at hgreedy
      linarith

theorem ergMDP_uniform_loss {k : ℕ} (p : ErgParams k)
    (V : Fin (k + 1) → (Fin (k + 2) → ℝ))
    (hV : EnlargedAllowableIterates (ergMDP p) k V)
    (π : Fin (k + 2) → Fin 2) (hπ : IsGreedy (ergMDP p) (V (Fin.last k)) π) :
    π (Fin.last (k + 1)) = 0 ∧
    HasAvgReward (ergMDP p) π (fun _ => ergRhoPol p π) ∧
    (∀ (ρπ : Fin (k + 2) → ℝ), HasAvgReward (ergMDP p) π ρπ →
      ∀ s : Fin (k + 2),
        (p.W / (p.B + p.W)) * (p.rhoStar - p.η / (1 - p.ε)) ≤ p.rhoStar - ρπ s) := by
  have hlast := ergMDP_greedy_forced p V hV π hπ
  have havg := (ergMDP_poisson_exact p π).2
  have hm : 1 ≤ lingerCount k π := lingerCount_ge_one_of_last_zero π hlast
  have hlb := ergMDP_loss_lower_of_linger p π hm
  refine ⟨hlast, havg, ?_⟩
  intro ρπ havg' s
  have heq : ρπ = fun _ => ergRhoPol p π := hasAvgReward_unique havg' havg
  rw [heq]
  exact hlb

lemma ergMDP_worstCaseUniformLoss_ge {k : ℕ} (p : ErgParams k) :
    (p.W / (p.B + p.W)) * (p.rhoStar - p.η / (1 - p.ε)) ≤
      worstCaseUniformLoss (ergMDP p) k p.rhoStar := by
  let M := ergMDP p
  unfold worstCaseUniformLoss
  have hne : (uniformLossSet M k p.rhoStar).Nonempty := by
    let V0 : Fin (k + 1) → (Fin (k + 2) → ℝ) := fun _ _ => 0
    have hV0 : AllowableIterates M k V0 := zero_allowableIterates M k
    obtain ⟨π0, hπ0⟩ := exists_greedy_policy M (V0 (Fin.last k))
    have havg := (ergMDP_poisson_exact p π0).2
    exact ⟨minVal (fun _ : Fin (k + 2) => p.rhoStar - ergRhoPol p π0),
      V0, π0, fun _ => ergRhoPol p π0, hV0, hπ0, havg, rfl⟩
  refine le_csInf hne ?_
  rintro ℓ ⟨V, π, ρπ, hV, hπ, havg, rfl⟩
  rw [le_minVal_iff]
  exact (ergMDP_uniform_loss p V hV.toEnlarged π hπ).2.2 ρπ havg

-- Theorem 2: Ergodic Strengthening with Uniform State-Wise Loss and Sharp Supremum

def ergParamsGe2 (k : ℕ) (hk : 2 ≤ k) : ErgParams k where
  δ := 3 / ((k : ℝ) + 1)
  η := 6 / (12 * ((k : ℝ) + 1) + 1)
  q := 1 / (2 * ((k : ℝ) + 1))
  ε := 1 / (12 * ((k : ℝ) + 1) + 1)
  hq0 := by positivity
  hq1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    rw [div_lt_one (by positivity)]
    linarith
  hε0 := by positivity
  hε1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    rw [div_lt_one (by positivity)]
    linarith
  hδ0 := by positivity
  hδ1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    rw [div_le_one (by positivity)]
    linarith
  hη0 := by positivity
  hη_lt := by
    have hL : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h12 : (0 : ℝ) < 12 * ((k : ℝ) + 1) + 1 := by positivity
    have hrho : (3 / ((k : ℝ) + 1)) / (1 + (1 / (2 * ((k : ℝ) + 1))) * ((k : ℝ) + 1)) =
        2 / ((k : ℝ) + 1) := by
      field_simp
      ring
    rw [hrho]
    have hprod : (1 - 1 / (12 * ((k : ℝ) + 1) + 1)) * (2 / ((k : ℝ) + 1)) =
        24 / (12 * ((k : ℝ) + 1) + 1) := by
      field_simp
      ring
    rw [hprod]
    exact div_lt_div_of_pos_right (by norm_num) h12
  hD_le := by
    have hL : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hval : ((k : ℝ) + 1) *
        ((3 / ((k : ℝ) + 1)) / (1 + (1 / (2 * ((k : ℝ) + 1))) * ((k : ℝ) + 1))) / 2 = 1 := by
      field_simp
      ring
    rw [hval]

theorem theorem2_single_erg_ge2 (k : ℕ) (hk : 2 ≤ k) :
    ∃ (M : MDP (Fin (k + 2)) (Fin 2)),
      IsErgodic M ∧
      IsOptimalGain M (2 / ((k : ℝ) + 1)) ∧
      IsMinBiasDistance M (2 / ((k : ℝ) + 1)) 1 ∧
      (∀ (V : Fin (k + 1) → (Fin (k + 2) → ℝ)) (π : Fin (k + 2) → Fin 2),
        EnlargedAllowableIterates M k V → IsGreedy M (V (Fin.last k)) π →
        π (Fin.last (k + 1)) = 0 ∧
        (∃ ρπ : ℝ, HasAvgReward M π (fun _ => ρπ) ∧
          6 / (5 * ((k : ℝ) + 1)) ≤ 2 / ((k : ℝ) + 1) - ρπ) ∧
        (∀ (ρπ : Fin (k + 2) → ℝ), HasAvgReward M π ρπ →
          ∀ s : Fin (k + 2), 6 / (5 * ((k : ℝ) + 1)) ≤ 2 / ((k : ℝ) + 1) - ρπ s)) ∧
      6 / (5 * ((k : ℝ) + 1)) ≤ worstCaseUniformLoss M k (2 / ((k : ℝ) + 1)) := by
  let p := ergParamsGe2 k hk
  have hL : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hrho : p.rhoStar = 2 / ((k : ℝ) + 1) := by
    dsimp [p, ErgParams.rhoStar, ergParamsGe2]
    field_simp
    ring
  have hD : ((k : ℝ) + 1) * p.rhoStar / 2 = 1 := by
    rw [hrho]
    field_simp
  have hB : p.B = 3 * ((k : ℝ) + 1) := by
    dsimp [p, ErgParams.B, ergParamsGe2]
    field_simp
    ring
  have hW : p.W = 12 * ((k : ℝ) + 1) := by
    dsimp [p, ErgParams.W, ergParamsGe2]
    have h12 : (0 : ℝ) < 12 * ((k : ℝ) + 1) + 1 := by positivity
    field_simp
    ring
  have hfrac : p.W / (p.B + p.W) = 4 / 5 := by
    rw [hB, hW]
    have h15 : 3 * ((k : ℝ) + 1) + 12 * ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  have hgap_eq : p.rhoStar - p.η / (1 - p.ε) = 3 / (2 * ((k : ℝ) + 1)) := by
    rw [hrho]
    dsimp [p, ergParamsGe2]
    have h12 : (0 : ℝ) < 12 * ((k : ℝ) + 1) + 1 := by positivity
    have h1ε : 1 - 1 / (12 * ((k : ℝ) + 1) + 1) = 12 * ((k : ℝ) + 1) / (12 * ((k : ℝ) + 1) + 1) := by
      field_simp
      ring
    rw [h1ε]
    field_simp
    ring
  have hlb_eq : (p.W / (p.B + p.W)) * (p.rhoStar - p.η / (1 - p.ε)) =
      6 / (5 * ((k : ℝ) + 1)) := by
    rw [hfrac, hgap_eq]
    field_simp
    ring
  refine ⟨ergMDP p, ergMDP_ergodic p, ?_, ?_, ?_, ?_⟩
  · simpa [hrho] using ergMDP_optimalGain p
  · have hmin := ergMDP_minBiasDistance p
    rwa [hD, hrho] at hmin
  · intro V π hV hπ
    have hu := ergMDP_uniform_loss p V hV π hπ
    rw [hlb_eq, hrho] at hu
    exact ⟨hu.1, ⟨ergRhoPol p π, hu.2.1, hu.2.2 _ hu.2.1 0⟩, hu.2.2⟩
  · have hwc := ergMDP_worstCaseUniformLoss_ge p
    rwa [hlb_eq, hrho] at hwc

def ergParams01 (k : ℕ) (hk : k ≤ 1) : ErgParams k where
  δ := 1
  η := 4 * ((k : ℝ) + 1) / (20 * ((k : ℝ) + 1) + 1)
  q := 1 / (4 * ((k : ℝ) + 1))
  ε := 1 / (20 * ((k : ℝ) + 1) + 1)
  hq0 := by positivity
  hq1 := by
    rw [div_lt_one (by positivity)]
    have hL : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith
  hε0 := by positivity
  hε1 := by
    rw [div_lt_one (by positivity)]
    have hL : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith
  hδ0 := by norm_num
  hδ1 := le_rfl
  hη0 := by positivity
  hη_lt := by
    have hL : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h20 : (0 : ℝ) < 20 * ((k : ℝ) + 1) + 1 := by positivity
    have hrho : (1 : ℝ) / (1 + (1 / (4 * ((k : ℝ) + 1))) * ((k : ℝ) + 1)) = 4 / 5 := by
      field_simp
      ring
    rw [hrho]
    have hprod : (1 - 1 / (20 * ((k : ℝ) + 1) + 1)) * (4 / 5 : ℝ) =
        16 * ((k : ℝ) + 1) / (20 * ((k : ℝ) + 1) + 1) := by
      field_simp
      ring
    rw [hprod]
    exact div_lt_div_of_pos_right (by linarith) h20
  hD_le := by
    have hL : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast hk
    have hval : ((k : ℝ) + 1) *
        ((1 : ℝ) / (1 + (1 / (4 * ((k : ℝ) + 1))) * ((k : ℝ) + 1))) / 2 =
        2 * ((k : ℝ) + 1) / 5 := by
      field_simp
      ring
    rw [hval]
    linarith

theorem theorem2_single_erg_01 (k : ℕ) (hk : k ≤ 1) :
    ∃ (M : MDP (Fin (k + 2)) (Fin 2)),
      IsErgodic M ∧
      IsOptimalGain M (4 / 5) ∧
      IsMinBiasDistance M (4 / 5) (2 * ((k : ℝ) + 1) / 5) ∧
      0 < 2 * ((k : ℝ) + 1) / 5 ∧
      2 * ((k : ℝ) + 1) / 5 ≤ 1 ∧
      (∀ (V : Fin (k + 1) → (Fin (k + 2) → ℝ)) (π : Fin (k + 2) → Fin 2),
        EnlargedAllowableIterates M k V → IsGreedy M (V (Fin.last k)) π →
        π (Fin.last (k + 1)) = 0 ∧
        (∃ ρπ : ℝ, HasAvgReward M π (fun _ => ρπ) ∧
          (12 / 25 : ℝ) ≤ 4 / 5 - ρπ) ∧
        (∀ (ρπ : Fin (k + 2) → ℝ), HasAvgReward M π ρπ →
          ∀ s : Fin (k + 2), (12 / 25 : ℝ) ≤ 4 / 5 - ρπ s)) ∧
      (12 / 25 : ℝ) ≤ worstCaseUniformLoss M k (4 / 5) := by
  let p := ergParams01 k hk
  have hL : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast hk
  have hrho : p.rhoStar = 4 / 5 := by
    dsimp [p, ErgParams.rhoStar, ergParams01]
    field_simp
    ring
  have hD : ((k : ℝ) + 1) * p.rhoStar / 2 = 2 * ((k : ℝ) + 1) / 5 := by
    rw [hrho]
    ring
  have hB : p.B = 5 * ((k : ℝ) + 1) := by
    dsimp [p, ErgParams.B, ergParams01]
    field_simp
    ring
  have hW : p.W = 20 * ((k : ℝ) + 1) := by
    dsimp [p, ErgParams.W, ergParams01]
    have h20 : (0 : ℝ) < 20 * ((k : ℝ) + 1) + 1 := by positivity
    field_simp
    ring
  have hfrac : p.W / (p.B + p.W) = 4 / 5 := by
    rw [hB, hW]
    have h25 : 5 * ((k : ℝ) + 1) + 20 * ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  have hgap_eq : p.rhoStar - p.η / (1 - p.ε) = 3 / 5 := by
    rw [hrho]
    dsimp [p, ergParams01]
    have h20 : (0 : ℝ) < 20 * ((k : ℝ) + 1) + 1 := by positivity
    have h1ε : 1 - 1 / (20 * ((k : ℝ) + 1) + 1) =
        20 * ((k : ℝ) + 1) / (20 * ((k : ℝ) + 1) + 1) := by
      field_simp
      ring
    rw [h1ε]
    field_simp
    ring
  have hlb_eq : (p.W / (p.B + p.W)) * (p.rhoStar - p.η / (1 - p.ε)) = 12 / 25 := by
    rw [hfrac, hgap_eq]
    norm_num
  refine ⟨ergMDP p, ergMDP_ergodic p, ?_, ?_, by positivity, by linarith, ?_, ?_⟩
  · simpa [hrho] using ergMDP_optimalGain p
  · have hmin := ergMDP_minBiasDistance p
    rwa [hD, hrho] at hmin
  · intro V π hV hπ
    have hu := ergMDP_uniform_loss p V hV π hπ
    rw [hlb_eq, hrho] at hu
    exact ⟨hu.1, ⟨ergRhoPol p π, hu.2.1, hu.2.2 _ hu.2.1 0⟩, hu.2.2⟩
  · have hwc := ergMDP_worstCaseUniformLoss_ge p
    rwa [hlb_eq, hrho] at hwc

theorem theorem2_universal_erg (k : ℕ) :
    ∃ (M : MDP (Fin (k + 2)) (Fin 2)) (ρStar D : ℝ),
      IsErgodic M ∧
      IsOptimalGain M ρStar ∧
      IsMinBiasDistance M ρStar D ∧
      0 < D ∧ D ≤ 1 ∧
      (∀ (V : Fin (k + 1) → (Fin (k + 2) → ℝ)) (π : Fin (k + 2) → Fin 2),
        EnlargedAllowableIterates M k V → IsGreedy M (V (Fin.last k)) π →
        π (Fin.last (k + 1)) = 0 ∧
        (∀ (ρπ : Fin (k + 2) → ℝ), HasAvgReward M π ρπ →
          ∀ s : Fin (k + 2), (12 / 25 : ℝ) / ((k : ℝ) + 1) ≤ ρStar - ρπ s)) ∧
      (12 / 25 : ℝ) / ((k : ℝ) + 1) ≤ worstCaseUniformLoss M k ρStar := by
  by_cases hk : 2 ≤ k
  · obtain ⟨M, herg, hopt, hD, hall, hwc⟩ := theorem2_single_erg_ge2 k hk
    have hcmp : (12 / 25 : ℝ) / ((k : ℝ) + 1) ≤ 6 / (5 * ((k : ℝ) + 1)) := by
      have hL : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h1 : (12 / 25 : ℝ) ≤ 6 / 5 := by norm_num
      have h2 : 6 / (5 * ((k : ℝ) + 1)) = (6 / 5 : ℝ) / ((k : ℝ) + 1) := by
        field_simp
      rw [h2]
      exact div_le_div_of_nonneg_right h1 (le_of_lt hL)
    exact ⟨M, 2 / ((k : ℝ) + 1), 1, herg, hopt, hD, by norm_num, le_rfl,
      fun V π hV hπ => ⟨(hall V π hV hπ).1,
        fun ρπ havg s => le_trans hcmp ((hall V π hV hπ).2.2 ρπ havg s)⟩,
      le_trans hcmp hwc⟩
  · have hk1 : k ≤ 1 := by omega
    obtain ⟨M, herg, hopt, hD, hD0, hD1, hall, hwc⟩ := theorem2_single_erg_01 k hk1
    have hcmp : (12 / 25 : ℝ) / ((k : ℝ) + 1) ≤ 12 / 25 := by
      have hL1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact div_le_self (by norm_num) hL1
    exact ⟨M, 4 / 5, 2 * ((k : ℝ) + 1) / 5, herg, hopt, hD, hD0, hD1,
      fun V π hV hπ => ⟨(hall V π hV hπ).1,
        fun ρπ havg s => le_trans hcmp ((hall V π hV hπ).2.2 ρπ havg s)⟩,
      le_trans hcmp hwc⟩

-- Sharp Ergodic Supremum (Theorem 2(2))

def ergParamsSupGe2 (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) : ErgParams k where
  δ := 3 / ((k : ℝ) + 1)
  η := ε * (1 - ε) * (2 / ((k : ℝ) + 1))
  q := 1 / (2 * ((k : ℝ) + 1))
  ε := ε
  hq0 := by positivity
  hq1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    rw [div_lt_one (by positivity)]
    linarith
  hε0 := hε0
  hε1 := hε1
  hδ0 := by positivity
  hδ1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    rw [div_le_one (by positivity)]
    linarith
  hη0 := by
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
    positivity
  hη_lt := by
    have hL : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hrho : (3 / ((k : ℝ) + 1)) / (1 + (1 / (2 * ((k : ℝ) + 1))) * ((k : ℝ) + 1)) =
        2 / ((k : ℝ) + 1) := by
      field_simp
      ring
    rw [hrho]
    have hpos : 0 < (1 - ε) * (2 / ((k : ℝ) + 1)) :=
      mul_pos (sub_pos.mpr hε1) (by positivity)
    nlinarith
  hD_le := by
    have hL : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hval : ((k : ℝ) + 1) *
        ((3 / ((k : ℝ) + 1)) / (1 + (1 / (2 * ((k : ℝ) + 1))) * ((k : ℝ) + 1))) / 2 = 1 := by
      field_simp
      ring
    rw [hval]

def ergParamsSup01 (k : ℕ) (hk : k ≤ 1) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : ErgParams k where
  δ := 1
  η := q * (1 - q ^ 2) * (1 / (1 + q * ((k : ℝ) + 1)))
  q := q
  ε := q ^ 2
  hq0 := hq0
  hq1 := hq1
  hε0 := sq_pos_of_pos hq0
  hε1 := by nlinarith
  hδ0 := by norm_num
  hδ1 := le_rfl
  hη0 := by
    have h1q : 0 < 1 - q ^ 2 := by nlinarith
    have hd : 0 < 1 + q * ((k : ℝ) + 1) := by positivity
    positivity
  hη_lt := by
    have h1q : 0 < 1 - q ^ 2 := by nlinarith
    have hd : 0 < 1 + q * ((k : ℝ) + 1) := by positivity
    have hpos : 0 < (1 - q ^ 2) * (1 / (1 + q * ((k : ℝ) + 1))) :=
      mul_pos h1q (div_pos one_pos hd)
    nlinarith
  hD_le := by
    have hd : 0 < 1 + q * ((k : ℝ) + 1) := by positivity
    have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast hk
    have hL : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_le_one (by norm_num : (0 : ℝ) < 2)]
    rw [mul_one_div, div_le_iff₀ hd]
    nlinarith

theorem theorem2_ergodic_supremum (k : ℕ) :
    (if k = 0 then (1 : ℝ) else 2 / ((k : ℝ) + 1)) ≤ ErgMDPSupUniformLoss k := by
  by_cases hk : 2 ≤ k
  · have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte]
    refine le_of_forall_pos_le_add fun τ hτ => ?_
    let L : ℝ := (k : ℝ) + 1
    have hL3 : 3 ≤ L := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
      dsimp [L]; linarith
    have hLpos : 0 < L := by linarith
    let ρs : ℝ := 2 / L
    have hρpos : 0 < ρs := div_pos (by norm_num) hLpos
    let ε : ℝ := min (1 / 2) (τ / ((3 * L + 1) * ρs))
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hτ (by positivity))
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hετ : (3 * L + 1) * ρs * ε ≤ τ := by
      have h1 : ε ≤ τ / ((3 * L + 1) * ρs) := min_le_right _ _
      have hden : 0 < (3 * L + 1) * ρs := by positivity
      calc (3 * L + 1) * ρs * ε
          ≤ (3 * L + 1) * ρs * (τ / ((3 * L + 1) * ρs)) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hden)
        _ = τ := by field_simp
    let p := ergParamsSupGe2 k hk ε hε0 hε1
    have hrho : p.rhoStar = ρs := by
      dsimp [p, ErgParams.rhoStar, ergParamsSupGe2, ρs, L]
      field_simp
      ring
    have hD : ((k : ℝ) + 1) * p.rhoStar / 2 = 1 := by
      rw [hrho]
      dsimp [ρs, L]
      field_simp
    have hmem : worstCaseUniformLoss (ergMDP p) k p.rhoStar ∈ ErgMDPUniformLossSet k :=
      ⟨k + 1, 1, ergMDP p, p.rhoStar, 1, ergMDP_ergodic p, ergMDP_optimalGain p,
        by simpa [hD] using ergMDP_minBiasDistance p, by norm_num, le_rfl, rfl⟩
    have hsup : worstCaseUniformLoss (ergMDP p) k p.rhoStar ≤ ErgMDPSupUniformLoss k :=
      le_csSup (ergMDPUniformLossSet_bddAbove k) hmem
    have hwc := ergMDP_worstCaseUniformLoss_ge p
    have hlb : ρs - (3 * L + 1) * ρs * ε ≤
        (p.W / (p.B + p.W)) * (p.rhoStar - p.η / (1 - p.ε)) := by
      have hformula : (p.W / (p.B + p.W)) * (p.rhoStar - p.η / (1 - p.ε)) =
          ((1 - ε) ^ 2 / (1 + (3 * L - 1) * ε)) * ρs := by
        dsimp [p, ErgParams.W, ErgParams.B, ErgParams.rhoStar, ergParamsSupGe2, ρs, L]
        have hεne : ε ≠ 0 := ne_of_gt hε0
        have h1εne : 1 - ε ≠ 0 := ne_of_gt (sub_pos.mpr hε1)
        have hden1 : 1 + (3 * ((k : ℝ) + 1) - 1) * ε ≠ 0 := by nlinarith
        have hden2 : 1 / (1 / (2 * ((k : ℝ) + 1))) + ((k : ℝ) + 1) + (1 / ε - 1) ≠ 0 := by
          have := p.B_pos
          have := p.W_pos
          dsimp [p, ErgParams.B, ErgParams.W, ergParamsSupGe2] at *
          linarith
        field_simp
        ring
      rw [hformula]
      have hden_pos : 0 < 1 + (3 * L - 1) * ε := by nlinarith
      have hfrac : 1 - (3 * L + 1) * ε ≤ (1 - ε) ^ 2 / (1 + (3 * L - 1) * ε) := by
        rw [le_div_iff₀ hden_pos]
        have hid : (1 - ε) ^ 2 - (1 - (3 * L + 1) * ε) * (1 + (3 * L - 1) * ε) =
            (3 * L * ε) ^ 2 := by ring
        linarith [sq_nonneg (3 * L * ε)]
      calc ρs - (3 * L + 1) * ρs * ε
          = (1 - (3 * L + 1) * ε) * ρs := by ring
        _ ≤ ((1 - ε) ^ 2 / (1 + (3 * L - 1) * ε)) * ρs :=
            mul_le_mul_of_nonneg_right hfrac (le_of_lt hρpos)
    linarith
  · have hk1 : k ≤ 1 := by omega
    have htarget : (if k = 0 then (1 : ℝ) else 2 / ((k : ℝ) + 1)) = 1 := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · have hk_eq : k = 1 := by omega
        subst hk_eq
        norm_num
    rw [htarget]
    refine le_of_forall_pos_le_add fun τ hτ => ?_
    let L : ℝ := (k : ℝ) + 1
    have hL1 : 1 ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hL2 : L ≤ 2 := by
      have hk1' : (k : ℝ) ≤ 1 := by exact_mod_cast hk1
      dsimp [L]; linarith
    let q : ℝ := min (1 / 8) (τ / 7)
    have hq0 : 0 < q := lt_min (by norm_num) (div_pos hτ (by norm_num))
    have hq8 : q ≤ 1 / 8 := min_le_left _ _
    have hq1 : q < 1 := lt_of_le_of_lt hq8 (by norm_num)
    have hqτ : 7 * q ≤ τ := by
      have h := min_le_right (1 / 8 : ℝ) (τ / 7)
      linarith
    let p := ergParamsSup01 k hk1 q hq0 hq1
    have hD0 : 0 < ((k : ℝ) + 1) * p.rhoStar / 2 := by
      have hρ := p.rhoStar_pos
      positivity
    have hmem : worstCaseUniformLoss (ergMDP p) k p.rhoStar ∈ ErgMDPUniformLossSet k :=
      ⟨k + 1, 1, ergMDP p, p.rhoStar, ((k : ℝ) + 1) * p.rhoStar / 2,
        ergMDP_ergodic p, ergMDP_optimalGain p, ergMDP_minBiasDistance p,
        hD0, p.hD_le, rfl⟩
    have hsup : worstCaseUniformLoss (ergMDP p) k p.rhoStar ≤ ErgMDPSupUniformLoss k :=
      le_csSup (ergMDPUniformLossSet_bddAbove k) hmem
    have hwc := ergMDP_worstCaseUniformLoss_ge p
    have hlb : 1 - 7 * q ≤ (p.W / (p.B + p.W)) * (p.rhoStar - p.η / (1 - p.ε)) := by
      have hdenA : 0 < 1 + q + (L - 1) * q ^ 2 := by nlinarith
      have hdenB : 0 < 1 + q * L := by nlinarith
      have hformula : (p.W / (p.B + p.W)) * (p.rhoStar - p.η / (1 - p.ε)) =
          ((1 - q ^ 2) * (1 - q)) / ((1 + q + (L - 1) * q ^ 2) * (1 + q * L)) := by
        dsimp [p, ErgParams.W, ErgParams.B, ErgParams.rhoStar, ergParamsSup01, L]
        have hqne : q ≠ 0 := ne_of_gt hq0
        have h1q2 : 1 - q ^ 2 ≠ 0 := by nlinarith
        have hden1 : 1 + q * ((k : ℝ) + 1) ≠ 0 := ne_of_gt hdenB
        have hden2 : 1 + q + ((k : ℝ) + 1 - 1) * q ^ 2 ≠ 0 := ne_of_gt hdenA
        have hden3 : 1 / q + ((k : ℝ) + 1) + (1 / q ^ 2 - 1) ≠ 0 := by
          have := p.B_pos
          have := p.W_pos
          dsimp [p, ErgParams.B, ErgParams.W, ergParamsSup01] at *
          linarith
        field_simp
        ring
      rw [hformula, le_div_iff₀ (mul_pos hdenA hdenB)]
      have hprod_den : (1 + q + (L - 1) * q ^ 2) * (1 + q * L) ≤ 1 + 5 * q := by
        have h1 : 1 + q + (L - 1) * q ^ 2 ≤ 1 + q + q ^ 2 := by nlinarith
        have h2 : 1 + q * L ≤ 1 + 2 * q := by nlinarith
        have h3 : (1 + q + (L - 1) * q ^ 2) * (1 + q * L) ≤ (1 + q + q ^ 2) * (1 + 2 * q) :=
          mul_le_mul h1 h2 (le_of_lt hdenB) (by nlinarith)
        have h4 : (1 + q + q ^ 2) * (1 + 2 * q) ≤ 1 + 5 * q := by nlinarith
        linarith
      have h17 : 0 ≤ 1 - 7 * q := by linarith
      have hstep : (1 - 7 * q) * ((1 + q + (L - 1) * q ^ 2) * (1 + q * L)) ≤
          (1 - 7 * q) * (1 + 5 * q) :=
        mul_le_mul_of_nonneg_left hprod_den h17
      have hstep2 : (1 - 7 * q) * (1 + 5 * q) ≤ (1 - q ^ 2) * (1 - q) := by nlinarith
      linarith
    linarith

namespace Certificate

-- Target 1: Elementary Poisson Policy Evaluation and Global Bellman Optimality (Lemma 1.1)

def bellmanOptimalitySpec : Prop :=
  (∀ (n m : ℕ) (M : MDP (Fin (n + 1)) (Fin (m + 1))) (π : Fin (n + 1) → Fin (m + 1))
      (h : Fin (n + 1) → ℝ) (ρ : ℝ),
    (∀ s, rPol M π s + (PPol M π).mulVec h s = h s + ρ) →
    HasAvgReward M π (fun _ => ρ)) ∧
  (∀ (n m : ℕ) (M : MDP (Fin (n + 1)) (Fin (m + 1))) (ρ : ℝ) (h : Fin (n + 1) → ℝ),
    IsBellmanSol M ρ h →
    IsOptimalGain M ρ ∧
    (∀ πstar : Fin (n + 1) → Fin (m + 1),
      IsGreedy M h πstar → HasAvgReward M πstar (fun _ => ρ)))

theorem checkedBellmanOptimality : bellmanOptimalitySpec := by
  refine ⟨?_, ?_⟩
  · intro n m M π h ρ hP
    exact poisson_policy_eval M π h ρ hP
  · intro n m M ρ h hB
    exact bellman_optimal_gain M ρ h hB

-- Target 2: Deterministic Communicating Chain Structure, Uniqueness of Bias, and Exact D (Lemmas 2.1-2.2)

def detChainStructureSpec : Prop :=
  ∀ (k : ℕ) (δ η : ℝ) (hη : 0 < η) (hηδ : η < δ) (hδ : δ ≤ 1),
    IsCommunicating (detMDP k δ η hη hηδ hδ) ∧
    IsOptimalGain (detMDP k δ η hη hηδ hδ) δ ∧
    (∀ h : Fin (k + 2) → ℝ,
      IsBellmanSol (detMDP k δ η hη hηδ hδ) δ h ↔
        ∃ c : ℝ, ∀ s : Fin (k + 2), h s = c - (s.1 : ℝ) * δ) ∧
    IsMinBiasDistance (detMDP k δ η hη hηδ hδ) δ (((k : ℝ) + 1) * δ / 2) ∧
    sInf {d : ℝ | ∃ h, IsBellmanSol (detMDP k δ η hη hηδ hδ) δ h ∧ supNorm h = d} =
      ((k : ℝ) + 1) * δ / 2

theorem checkedDetChainStructure : detChainStructureSpec := by
  intro k δ η hη hηδ hδ
  have hD := detMDP_minBiasDistance k δ η hη hηδ hδ
  exact ⟨detMDP_communicating k δ η hη hηδ hδ,
    detMDP_optimalGain k δ η hη hηδ hδ,
    detMDP_bellmanSol_iff k δ η hη hηδ hδ,
    hD, hD.sInf_eq⟩

-- Target 3: Constant-Tail Subspace Propagation, Forced Unique Greedy Action, and Policy Loss (Lemmas 2.3-2.4)

def detSubspaceAndGreedySpec : Prop :=
  ∀ (k : ℕ) (δ η : ℝ) (hη : 0 < η) (hηδ : η < δ) (hδ : δ ≤ 1)
    (V : Fin (k + 1) → (Fin (k + 2) → ℝ)),
    EnlargedAllowableIterates (detMDP k δ η hη hηδ hδ) k V →
    (∀ i : Fin (k + 1), V i ∈ constTailSubspace (k + 1) i.1) ∧
    (∀ π : Fin (k + 2) → Fin 2, IsGreedy (detMDP k δ η hη hηδ hδ) (V (Fin.last k)) π →
      π (Fin.last (k + 1)) = 0 ∧
      (∃ ρπ : Fin (k + 2) → ℝ,
        HasAvgReward (detMDP k δ η hη hηδ hδ) π ρπ ∧
        ρπ (Fin.last (k + 1)) = η ∧
        δ - η ≤ supNorm (fun s => δ - ρπ s)) ∧
      (∀ ρπ : Fin (k + 2) → ℝ,
        HasAvgReward (detMDP k δ η hη hηδ hδ) π ρπ →
        δ - η ≤ supNorm (fun s => δ - ρπ s)) ∧
      δ - η ≤ supNorm (fun s =>
        bellmanT (detMDP k δ η hη hηδ hδ) (V (Fin.last k)) s - V (Fin.last k) s - δ))

theorem checkedDetSubspaceAndGreedy : detSubspaceAndGreedySpec := by
  intro k δ η hη hηδ hδ V hV
  exact ⟨detMDP_span_prop k δ η hη hηδ hδ V hV,
    fun π hπ => detMDP_loss_and_residual k δ η hη hηδ hδ V hV π hπ⟩

-- Target 4: Theorem 1(1) Single Explicit Communicating MDP Lower Bounds (all c in (0,2) for k>=1, c=1/2 for all k>=0)

def theorem1SingleDetSpec : Prop :=
  (∀ (k : ℕ), 1 ≤ k → ∀ (c : ℝ), 0 < c → c < 2 →
    ∃ (M : MDP (Fin (k + 2)) (Fin 2)) (ρStar : ℝ),
      IsCommunicating M ∧
      IsOptimalGain M ρStar ∧
      IsMinBiasDistance M ρStar 1 ∧
      (∀ (V : Fin (k + 1) → (Fin (k + 2) → ℝ)) (π : Fin (k + 2) → Fin 2),
        AllowableIterates M k V → IsGreedy M (V (Fin.last k)) π →
        π (Fin.last (k + 1)) = 0 ∧
        (∃ ρπ : Fin (k + 2) → ℝ, HasAvgReward M π ρπ ∧
          c / ((k : ℝ) + 1) ≤ supNorm (fun s => ρStar - ρπ s)) ∧
        (∀ ρπ : Fin (k + 2) → ℝ, HasAvgReward M π ρπ →
          c / ((k : ℝ) + 1) ≤ supNorm (fun s => ρStar - ρπ s)) ∧
        c / ((k : ℝ) + 1) ≤
          supNorm (fun s => bellmanT M (V (Fin.last k)) s - V (Fin.last k) s - ρStar)) ∧
      c / ((k : ℝ) + 1) ≤ worstCasePolicyLoss M k ρStar) ∧
  (∀ k : ℕ,
    ∃ (M : MDP (Fin (k + 2)) (Fin 2)) (ρStar D : ℝ),
      IsCommunicating M ∧
      IsOptimalGain M ρStar ∧
      IsMinBiasDistance M ρStar D ∧
      0 < D ∧ D ≤ 1 ∧
      (∀ (V : Fin (k + 1) → (Fin (k + 2) → ℝ)) (π : Fin (k + 2) → Fin 2),
        EnlargedAllowableIterates M k V → IsGreedy M (V (Fin.last k)) π →
        (∃ ρπ : Fin (k + 2) → ℝ, HasAvgReward M π ρπ ∧
          (1 / 2 : ℝ) / ((k : ℝ) + 1) ≤ supNorm (fun s => ρStar - ρπ s)) ∧
        (∀ ρπ : Fin (k + 2) → ℝ, HasAvgReward M π ρπ →
          (1 / 2 : ℝ) / ((k : ℝ) + 1) ≤ supNorm (fun s => ρStar - ρπ s))) ∧
      (1 / 2 : ℝ) / ((k : ℝ) + 1) ≤ worstCasePolicyLoss M k ρStar)

theorem checkedTheorem1SingleDet : theorem1SingleDetSpec := by
  refine ⟨?_, theorem1_universal_half⟩
  intro k hk c hc0 hc2
  obtain ⟨M, ρStar, hcomm, hopt, hD, hall, hwc⟩ := theorem1_single_det_D1 k hk c hc0 hc2
  exact ⟨M, ρStar, hcomm, hopt, hD, fun V π hV hπ => hall V π hV.toEnlarged hπ, hwc⟩

-- Target 5: Theorem 1(2) Sharp Supremum Lower Bound over Communicating MDPs

def theorem1SupremumSpec : Prop :=
  ∀ k : ℕ, (if k = 0 then (1 : ℝ) else 2 / ((k : ℝ) + 1)) ≤ CommMDPSupLoss k

theorem checkedTheorem1Supremum : theorem1SupremumSpec :=
  theorem1_supremum

-- Target 6: Ergodic Chain Structure, Primitivity P_pi^{2L} > 0, Uniqueness of Bias, Closed-Form Poisson Loss (Lemmas 3.1-3.3)

def ergChainStructureSpec : Prop :=
  ∀ (k : ℕ) (p : ErgParams k),
    IsErgodic (ergMDP p) ∧
    (∀ (π : Fin (k + 2) → Fin 2) (s s' : Fin (k + 2)),
      0 < ((PPol (ergMDP p) π) ^ (2 * (k + 1))) s s') ∧
    IsCommunicating (ergMDP p) ∧
    IsOptimalGain (ergMDP p) p.rhoStar ∧
    (∀ h : Fin (k + 2) → ℝ,
      IsBellmanSol (ergMDP p) p.rhoStar h ↔
        ∃ c : ℝ, ∀ s : Fin (k + 2), h s = c - (s.1 : ℝ) * p.rhoStar) ∧
    IsMinBiasDistance (ergMDP p) p.rhoStar (((k : ℝ) + 1) * p.rhoStar / 2) ∧
    (∀ π : Fin (k + 2) → Fin 2,
      (∀ s : Fin (k + 2),
        rPol (ergMDP p) π s + (PPol (ergMDP p) π).mulVec (ergHPol p π) s =
          ergHPol p π s + ergRhoPol p π) ∧
      HasAvgReward (ergMDP p) π (fun _ => ergRhoPol p π) ∧
      p.rhoStar - ergRhoPol p π =
        ((lingerCount k π : ℝ) * p.W / (p.B + (lingerCount k π : ℝ) * p.W)) *
          (p.rhoStar - p.η / (1 - p.ε)))

theorem checkedErgChainStructure : ergChainStructureSpec := by
  intro k p
  exact ⟨ergMDP_ergodic p,
    ergMDP_primitive p,
    (ergMDP_ergodic p).isCommunicating,
    ergMDP_optimalGain p,
    ergMDP_bellmanSol_iff p,
    ergMDP_minBiasDistance p,
    fun π => ⟨(ergMDP_poisson_exact p π).1,
      (ergMDP_poisson_exact p π).2,
      ergMDP_loss_identity p π⟩⟩

-- Target 7: Theorem 2(1) Single Explicit Ergodic MDPs with Uniform State-Wise Loss

def theorem2SingleErgSpec : Prop :=
  (∀ (k : ℕ), 2 ≤ k →
    ∃ (M : MDP (Fin (k + 2)) (Fin 2)),
      IsErgodic M ∧
      IsOptimalGain M (2 / ((k : ℝ) + 1)) ∧
      IsMinBiasDistance M (2 / ((k : ℝ) + 1)) 1 ∧
      (∀ (V : Fin (k + 1) → (Fin (k + 2) → ℝ)) (π : Fin (k + 2) → Fin 2),
        EnlargedAllowableIterates M k V → IsGreedy M (V (Fin.last k)) π →
        π (Fin.last (k + 1)) = 0 ∧
        (∃ ρπ : ℝ, HasAvgReward M π (fun _ => ρπ) ∧
          6 / (5 * ((k : ℝ) + 1)) ≤ 2 / ((k : ℝ) + 1) - ρπ) ∧
        (∀ (ρπ : Fin (k + 2) → ℝ), HasAvgReward M π ρπ →
          ∀ s : Fin (k + 2), 6 / (5 * ((k : ℝ) + 1)) ≤ 2 / ((k : ℝ) + 1) - ρπ s)) ∧
      6 / (5 * ((k : ℝ) + 1)) ≤ worstCaseUniformLoss M k (2 / ((k : ℝ) + 1))) ∧
  (∀ (k : ℕ), k ≤ 1 →
    ∃ (M : MDP (Fin (k + 2)) (Fin 2)),
      IsErgodic M ∧
      IsOptimalGain M (4 / 5) ∧
      IsMinBiasDistance M (4 / 5) (2 * ((k : ℝ) + 1) / 5) ∧
      0 < 2 * ((k : ℝ) + 1) / 5 ∧
      2 * ((k : ℝ) + 1) / 5 ≤ 1 ∧
      (∀ (V : Fin (k + 1) → (Fin (k + 2) → ℝ)) (π : Fin (k + 2) → Fin 2),
        EnlargedAllowableIterates M k V → IsGreedy M (V (Fin.last k)) π →
        π (Fin.last (k + 1)) = 0 ∧
        (∃ ρπ : ℝ, HasAvgReward M π (fun _ => ρπ) ∧
          (12 / 25 : ℝ) ≤ 4 / 5 - ρπ) ∧
        (∀ (ρπ : Fin (k + 2) → ℝ), HasAvgReward M π ρπ →
          ∀ s : Fin (k + 2), (12 / 25 : ℝ) ≤ 4 / 5 - ρπ s)) ∧
      (12 / 25 : ℝ) ≤ worstCaseUniformLoss M k (4 / 5)) ∧
  (∀ k : ℕ,
    ∃ (M : MDP (Fin (k + 2)) (Fin 2)) (ρStar D : ℝ),
      IsErgodic M ∧
      IsOptimalGain M ρStar ∧
      IsMinBiasDistance M ρStar D ∧
      0 < D ∧ D ≤ 1 ∧
      (∀ (V : Fin (k + 1) → (Fin (k + 2) → ℝ)) (π : Fin (k + 2) → Fin 2),
        AllowableIterates M k V → IsGreedy M (V (Fin.last k)) π →
        π (Fin.last (k + 1)) = 0 ∧
        (∀ (ρπ : Fin (k + 2) → ℝ), HasAvgReward M π ρπ →
          ∀ s : Fin (k + 2), (12 / 25 : ℝ) / ((k : ℝ) + 1) ≤ ρStar - ρπ s)) ∧
      (12 / 25 : ℝ) / ((k : ℝ) + 1) ≤ worstCaseUniformLoss M k ρStar)

theorem checkedTheorem2SingleErg : theorem2SingleErgSpec := by
  refine ⟨theorem2_single_erg_ge2, theorem2_single_erg_01, ?_⟩
  intro k
  obtain ⟨M, ρStar, D, herg, hopt, hD, hD0, hD1, hall, hwc⟩ := theorem2_universal_erg k
  exact ⟨M, ρStar, D, herg, hopt, hD, hD0, hD1,
    fun V π hV hπ => hall V π hV.toEnlarged hπ, hwc⟩

-- Target 8: Theorem 2(2) Sharp Ergodic Supremum Lower Bound with Uniform State-Wise Loss

def theorem2ErgodicSupremumSpec : Prop :=
  ∀ k : ℕ, (if k = 0 then (1 : ℝ) else 2 / ((k : ℝ) + 1)) ≤ ErgMDPSupUniformLoss k

theorem checkedTheorem2ErgodicSupremum : theorem2ErgodicSupremumSpec :=
  theorem2_ergodic_supremum

end Certificate

end AverageRewardGreedy399
end FrontierRL

end

-- Public target comparisons and axiom reports.
example : FrontierRL.AverageRewardGreedy399.Certificate.bellmanOptimalitySpec := FrontierRL.AverageRewardGreedy399.Certificate.checkedBellmanOptimality
#print axioms FrontierRL.AverageRewardGreedy399.Certificate.checkedBellmanOptimality
example : FrontierRL.AverageRewardGreedy399.Certificate.detChainStructureSpec := FrontierRL.AverageRewardGreedy399.Certificate.checkedDetChainStructure
#print axioms FrontierRL.AverageRewardGreedy399.Certificate.checkedDetChainStructure
example : FrontierRL.AverageRewardGreedy399.Certificate.detSubspaceAndGreedySpec := FrontierRL.AverageRewardGreedy399.Certificate.checkedDetSubspaceAndGreedy
#print axioms FrontierRL.AverageRewardGreedy399.Certificate.checkedDetSubspaceAndGreedy
example : FrontierRL.AverageRewardGreedy399.Certificate.theorem1SingleDetSpec := FrontierRL.AverageRewardGreedy399.Certificate.checkedTheorem1SingleDet
#print axioms FrontierRL.AverageRewardGreedy399.Certificate.checkedTheorem1SingleDet
example : FrontierRL.AverageRewardGreedy399.Certificate.theorem1SupremumSpec := FrontierRL.AverageRewardGreedy399.Certificate.checkedTheorem1Supremum
#print axioms FrontierRL.AverageRewardGreedy399.Certificate.checkedTheorem1Supremum
example : FrontierRL.AverageRewardGreedy399.Certificate.ergChainStructureSpec := FrontierRL.AverageRewardGreedy399.Certificate.checkedErgChainStructure
#print axioms FrontierRL.AverageRewardGreedy399.Certificate.checkedErgChainStructure
example : FrontierRL.AverageRewardGreedy399.Certificate.theorem2SingleErgSpec := FrontierRL.AverageRewardGreedy399.Certificate.checkedTheorem2SingleErg
#print axioms FrontierRL.AverageRewardGreedy399.Certificate.checkedTheorem2SingleErg
example : FrontierRL.AverageRewardGreedy399.Certificate.theorem2ErgodicSupremumSpec := FrontierRL.AverageRewardGreedy399.Certificate.checkedTheorem2ErgodicSupremum
#print axioms FrontierRL.AverageRewardGreedy399.Certificate.checkedTheorem2ErgodicSupremum

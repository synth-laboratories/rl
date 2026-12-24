import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.NaiveQLambda440

open Finset Filter Topology

noncomputable section

-- Section 1: Row-Stochastic Operators and Resolvent Bounds (Lemma 1)

def IsRowStochastic {X : Type*} [Fintype X] (P : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ (∀ x, ∑ y : X, P x y = 1)

def matMulLin {X : Type*} [Fintype X] (P : X → X → ℝ) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun v x := ∑ y : X, P x y * v y
  map_add' u v := by
    ext x
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext x
    simp [Finset.mul_sum, mul_left_comm]

def resolventOp {X : Type*} [Fintype X] (P : X → X → ℝ) (α : ℝ) : (X → ℝ) →ₗ[ℝ] (X → ℝ) :=
  LinearMap.id - α • matMulLin P

lemma resolventOp_apply {X : Type*} [Fintype X] (P : X → X → ℝ) (α : ℝ) (z : X → ℝ) (x : X) :
    resolventOp P α z x = z x - α * matMulLin P z x := by
  simp [resolventOp]

lemma norm_eq_sup'_abs {X : Type*} [Fintype X] [Nonempty X] (v : X → ℝ) :
    ‖v‖ = Finset.univ.sup' Finset.univ_nonempty (fun x : X => |v x|) := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg]
    · intro x
      rw [Real.norm_eq_abs]
      exact Finset.le_sup' (fun y : X => |v y|) (Finset.mem_univ x)
    · obtain ⟨x₀⟩ := ‹Nonempty X›
      exact le_trans (abs_nonneg (v x₀)) (Finset.le_sup' (fun y : X => |v y|) (Finset.mem_univ x₀))
  · apply Finset.sup'_le
    intro x _
    simpa [Real.norm_eq_abs] using norm_le_pi_norm v x

lemma rowStochastic_le_const {X : Type*} [Fintype X] {P : X → X → ℝ}
    (hP : IsRowStochastic P) {v : X → ℝ} {C : ℝ} (hv : ∀ y, v y ≤ C) (x : X) :
    matMulLin P v x ≤ C := by
  calc
    matMulLin P v x = ∑ y : X, P x y * v y := rfl
    _ ≤ ∑ y : X, P x y * C :=
      Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hv y) (hP.1 x y))
    _ = (∑ y : X, P x y) * C := (Finset.sum_mul _ _ _).symm
    _ = C := by rw [hP.2 x, one_mul]

lemma rowStochastic_const_le {X : Type*} [Fintype X] {P : X → X → ℝ}
    (hP : IsRowStochastic P) {v : X → ℝ} {c : ℝ} (hv : ∀ y, c ≤ v y) (x : X) :
    c ≤ matMulLin P v x := by
  calc
    c = (∑ y : X, P x y) * c := by rw [hP.2 x, one_mul]
    _ = ∑ y : X, P x y * c := Finset.sum_mul _ _ _
    _ ≤ ∑ y : X, P x y * v y :=
      Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hv y) (hP.1 x y))
    _ = matMulLin P v x := rfl

lemma rowStochastic_bounds {X : Type*} [Fintype X] {P : X → X → ℝ}
    (hP : IsRowStochastic P) {v : X → ℝ} {c C : ℝ}
    (hlo : ∀ y, c ≤ v y) (hhi : ∀ y, v y ≤ C) (x : X) :
    c ≤ matMulLin P v x ∧ matMulLin P v x ≤ C :=
  ⟨rowStochastic_const_le hP hlo x, rowStochastic_le_const hP hhi x⟩

lemma rowStochastic_norm_le {X : Type*} [Fintype X] {P : X → X → ℝ}
    (hP : IsRowStochastic P) (v : X → ℝ) :
    ‖matMulLin P v‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro x
  rw [Real.norm_eq_abs, abs_le]
  have hlo : ∀ y : X, -‖v‖ ≤ v y := fun y =>
    (abs_le.mp (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v y)).1
  have hhi : ∀ y : X, v y ≤ ‖v‖ := fun y =>
    (abs_le.mp (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v y)).2
  exact rowStochastic_bounds hP hlo hhi x

lemma resolventOp_injective {X : Type*} [Fintype X] {P : X → X → ℝ}
    (hP : IsRowStochastic P) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Function.Injective (resolventOp P α) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hzeq : z = α • matMulLin P z := by
    have hsub : z - α • matMulLin P z = 0 := by simpa [resolventOp] using hz
    exact sub_eq_zero.mp hsub
  have hnorm : ‖z‖ ≤ α * ‖z‖ := by
    calc
      ‖z‖ = ‖α • matMulLin P z‖ := congrArg norm hzeq
      _ = |α| * ‖matMulLin P z‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = α * ‖matMulLin P z‖ := by rw [abs_of_nonneg hα0]
      _ ≤ α * ‖z‖ := mul_le_mul_of_nonneg_left (rowStochastic_norm_le hP z) hα0
  have hzero : ‖z‖ = 0 := by nlinarith [norm_nonneg z]
  exact norm_eq_zero.mp hzero

lemma resolventOp_bijective {X : Type*} [Fintype X] {P : X → X → ℝ}
    (hP : IsRowStochastic P) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Function.Bijective (resolventOp P α) := by
  have hinj := resolventOp_injective hP hα0 hα1
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

def resolventEquiv {X : Type*} [Fintype X] (P : X → X → ℝ)
    (hP : IsRowStochastic P) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (X → ℝ) ≃ₗ[ℝ] (X → ℝ) :=
  LinearEquiv.ofBijective (resolventOp P α) (resolventOp_bijective hP hα0 hα1)

lemma resolvent_le_const {X : Type*} [Fintype X] [Nonempty X] {P : X → X → ℝ}
    (hP : IsRowStochastic P) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {z v : X → ℝ} (hz : resolventOp P α z = v) {C : ℝ} (hv : ∀ x, v x ≤ C) (x : X) :
    z x ≤ C / (1 - α) := by
  obtain ⟨x₁, _, hx₁⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
  have hmax : ∀ y : X, z y ≤ z x₁ := fun y => hx₁ y (Finset.mem_univ y)
  have hPz : matMulLin P z x₁ ≤ z x₁ := rowStochastic_le_const hP hmax x₁
  have hval : z x₁ - α * matMulLin P z x₁ = v x₁ := by
    have := congrFun hz x₁
    simpa [resolventOp_apply] using this
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hmul : (1 - α) * z x₁ ≤ C := by
    have hv1 : v x₁ ≤ C := hv x₁
    nlinarith
  have hM : z x₁ ≤ C / (1 - α) := (le_div_iff₀ h1α).mpr (by linarith)
  exact le_trans (hmax x) hM

lemma resolvent_const_le {X : Type*} [Fintype X] [Nonempty X] {P : X → X → ℝ}
    (hP : IsRowStochastic P) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {z v : X → ℝ} (hz : resolventOp P α z = v) {c : ℝ} (hv : ∀ x, c ≤ v x) (x : X) :
    c / (1 - α) ≤ z x := by
  have hneg : resolventOp P α (-z) = -v := by rw [map_neg, hz]
  have hvneg : ∀ y, (-v) y ≤ -c := fun y => neg_le_neg (hv y)
  have hle := resolvent_le_const hP hα0 hα1 hneg hvneg x
  simp only [Pi.neg_apply, neg_div] at hle
  linarith

-- Section 2: Finite Discounted MDPs, Policies, and Bellman Operators (Lemma 2)

abbrev SA (S : Type*) (A : S → Type*) := Σ s : S, A s
abbrev QTable (S : Type*) (A : S → Type*) := SA S A → ℝ

instance instNonemptySA {S : Type*} {A : S → Type*} [Nonempty S] [∀ s, Nonempty (A s)] :
    Nonempty (SA S A) :=
  let ⟨s⟩ := ‹Nonempty S›
  let ⟨a⟩ := ‹∀ s, Nonempty (A s)› s
  ⟨⟨s, a⟩⟩

structure FiniteMDP (S : Type*) (A : S → Type*)
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)] where
  P : SA S A → S → ℝ
  r : SA S A → ℝ
  γ : ℝ
  P_nonneg : ∀ x s', 0 ≤ P x s'
  P_sum_one : ∀ x, ∑ s' : S, P x s' = 1
  γ_pos : 0 < γ
  γ_lt_one : γ < 1

structure Policy (S : Type*) (A : S → Type*) [∀ s, Fintype (A s)] where
  prob : ∀ s : S, A s → ℝ
  nonneg : ∀ s a, 0 ≤ prob s a
  sum_one : ∀ s, ∑ a : A s, prob s a = 1

def detPolicy {S : Type*} {A : S → Type*} [∀ s, Fintype (A s)] (act : ∀ s : S, A s) :
    Policy S A where
  prob s a := by
    classical
    exact if a = act s then 1 else 0
  nonneg s a := by
    classical
    split_ifs <;> norm_num
  sum_one s := by
    classical
    simp

def stateMax {S : Type*} {A : S → Type*} [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (Q : QTable S A) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a : A s => Q ⟨s, a⟩)

def IsDetGreedy {S : Type*} {A : S → Type*} [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (Q : QTable S A) (act : ∀ s : S, A s) : Prop :=
  ∀ s : S, Q ⟨s, act s⟩ = stateMax Q s

def IsGreedyPolicy {S : Type*} {A : S → Type*} [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (Q : QTable S A) (π : Policy S A) : Prop :=
  ∀ s : S, ∑ a : A s, π.prob s a * Q ⟨s, a⟩ = stateMax Q s

lemma le_stateMax {S : Type*} {A : S → Type*} [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (Q : QTable S A) (s : S) (a : A s) :
    Q ⟨s, a⟩ ≤ stateMax Q s :=
  Finset.le_sup' (fun b : A s => Q ⟨s, b⟩) (Finset.mem_univ a)

lemma isGreedyPolicy_detPolicy {S : Type*} {A : S → Type*}
    [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    {Q : QTable S A} {act : ∀ s : S, A s} (h : IsDetGreedy Q act) :
    IsGreedyPolicy Q (detPolicy act) := by
  intro s
  classical
  simp [detPolicy, h s]

lemma exists_detGreedy {S : Type*} {A : S → Type*}
    [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)] (Q : QTable S A) :
    ∃ act : ∀ s : S, A s, IsDetGreedy Q act := by
  have hex : ∀ s : S, ∃ a : A s, Q ⟨s, a⟩ = stateMax Q s := by
    intro s
    obtain ⟨a, _, ha⟩ :=
      Finset.exists_max_image Finset.univ (fun b : A s => Q ⟨s, b⟩) Finset.univ_nonempty
    refine ⟨a, le_antisymm (le_stateMax Q s a) ?_⟩
    exact Finset.sup'_le _ _ (fun b _ => ha b (Finset.mem_univ b))
  exact ⟨fun s => Classical.choose (hex s), fun s => Classical.choose_spec (hex s)⟩

def policyKernel {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (μ : Policy S A) (x y : SA S A) : ℝ :=
  M.P x y.1 * μ.prob y.1 y.2

lemma policyKernel_rowStochastic {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (μ : Policy S A) :
    IsRowStochastic (policyKernel M μ) := by
  refine ⟨fun x y => mul_nonneg (M.P_nonneg x y.1) (μ.nonneg y.1 y.2), fun x => ?_⟩
  unfold policyKernel
  rw [Fintype.sum_sigma]
  simp_rw [← Finset.mul_sum, μ.sum_one, mul_one]
  exact M.P_sum_one x

def policyOp {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (μ : Policy S A) : QTable S A →ₗ[ℝ] QTable S A :=
  matMulLin (policyKernel M μ)

lemma policyOp_apply {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (μ : Policy S A) (v : QTable S A) (x : SA S A) :
    policyOp M μ v x = ∑ s' : S, M.P x s' * ∑ a' : A s', μ.prob s' a' * v ⟨s', a'⟩ := by
  change ∑ y : SA S A, M.P x y.1 * μ.prob y.1 y.2 * v y = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro s' _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a' _
  ring

def bellmanEval {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (μ : Policy S A) (Q : QTable S A) : QTable S A :=
  fun x => M.r x + M.γ * policyOp M μ Q x

def bellmanOpt {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (Q : QTable S A) : QTable S A :=
  fun x => M.r x + M.γ * ∑ s' : S, M.P x s' * stateMax Q s'

lemma bellmanEval_le_bellmanOpt {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (μ : Policy S A) (Q : QTable S A) (x : SA S A) :
    bellmanEval M μ Q x ≤ bellmanOpt M Q x := by
  unfold bellmanEval bellmanOpt
  rw [policyOp_apply]
  gcongr with s' _
  · exact le_of_lt M.γ_pos
  · exact M.P_nonneg x s'
  · calc
      ∑ a' : A s', μ.prob s' a' * Q ⟨s', a'⟩
          ≤ ∑ a' : A s', μ.prob s' a' * stateMax Q s' :=
        Finset.sum_le_sum (fun a' _ => mul_le_mul_of_nonneg_left (le_stateMax Q s' a') (μ.nonneg s' a'))
      _ = (∑ a' : A s', μ.prob s' a') * stateMax Q s' := (Finset.sum_mul _ _ _).symm
      _ = stateMax Q s' := by rw [μ.sum_one s', one_mul]

lemma bellmanEval_eq_bellmanOpt_of_greedy {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) {Q : QTable S A} {π : Policy S A} (hπ : IsGreedyPolicy Q π) :
    bellmanEval M π Q = bellmanOpt M Q := by
  funext x
  unfold bellmanEval bellmanOpt
  rw [policyOp_apply]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro s' _
  rw [hπ s']

lemma bellmanEval_eq_bellmanOpt_of_detGreedy {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) {Q : QTable S A} {act : ∀ s : S, A s} (h : IsDetGreedy Q act) :
    bellmanEval M (detPolicy act) Q = bellmanOpt M Q :=
  bellmanEval_eq_bellmanOpt_of_greedy M (isGreedyPolicy_detPolicy h)

lemma bellmanOpt_sub_le {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) {Q Q' : QTable S A} {π : Policy S A} (hπ : IsGreedyPolicy Q π)
    (x : SA S A) :
    bellmanOpt M Q x - bellmanOpt M Q' x ≤ M.γ * policyOp M π (Q - Q') x := by
  have heq : bellmanOpt M Q x = bellmanEval M π Q x :=
    congrFun (bellmanEval_eq_bellmanOpt_of_greedy M hπ).symm x
  have hle : bellmanEval M π Q' x ≤ bellmanOpt M Q' x :=
    bellmanEval_le_bellmanOpt M π Q' x
  have hlin : bellmanEval M π Q x - bellmanEval M π Q' x = M.γ * policyOp M π (Q - Q') x := by
    unfold bellmanEval
    rw [map_sub, Pi.sub_apply]
    ring
  linarith

lemma stateMax_sub_le_norm {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (Q Q' : QTable S A) (s : S) :
    stateMax Q s - stateMax Q' s ≤ ‖Q - Q'‖ := by
  obtain ⟨a, _, ha⟩ :=
    Finset.exists_max_image Finset.univ (fun b : A s => Q ⟨s, b⟩) Finset.univ_nonempty
  have hmax : stateMax Q s ≤ Q ⟨s, a⟩ :=
    Finset.sup'_le _ _ (fun b _ => ha b (Finset.mem_univ b))
  have hle' : Q' ⟨s, a⟩ ≤ stateMax Q' s := le_stateMax Q' s a
  have hdiff : Q ⟨s, a⟩ - Q' ⟨s, a⟩ ≤ ‖Q - Q'‖ := by
    have := norm_le_pi_norm (Q - Q') ⟨s, a⟩
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    exact le_trans (le_abs_self _) this
  linarith

lemma abs_stateMax_sub_le_norm {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (Q Q' : QTable S A) (s : S) :
    |stateMax Q s - stateMax Q' s| ≤ ‖Q - Q'‖ := by
  rw [abs_le]
  constructor
  · have h := stateMax_sub_le_norm Q' Q s
    rw [norm_sub_rev] at h
    linarith
  · exact stateMax_sub_le_norm Q Q' s

lemma bellmanOpt_norm_sub_le {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (Q Q' : QTable S A) :
    ‖bellmanOpt M Q - bellmanOpt M Q'‖ ≤ M.γ * ‖Q - Q'‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_of_lt M.γ_pos) (norm_nonneg _))]
  intro x
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hsub : bellmanOpt M Q x - bellmanOpt M Q' x =
      M.γ * ∑ s' : S, M.P x s' * (stateMax Q s' - stateMax Q' s') := by
    unfold bellmanOpt
    have hsum : (∑ s' : S, M.P x s' * stateMax Q s') - (∑ s' : S, M.P x s' * stateMax Q' s') =
        ∑ s' : S, M.P x s' * (stateMax Q s' - stateMax Q' s') := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s' _
      ring
    rw [← hsum]
    ring
  rw [hsub, abs_mul, abs_of_pos M.γ_pos]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt M.γ_pos)
  calc
    |∑ s' : S, M.P x s' * (stateMax Q s' - stateMax Q' s')|
        ≤ ∑ s' : S, |M.P x s' * (stateMax Q s' - stateMax Q' s')| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s' : S, M.P x s' * |stateMax Q s' - stateMax Q' s'| := by
        apply Finset.sum_congr rfl
        intro s' _
        rw [abs_mul, abs_of_nonneg (M.P_nonneg x s')]
    _ ≤ ∑ s' : S, M.P x s' * ‖Q - Q'‖ :=
        Finset.sum_le_sum (fun s' _ =>
          mul_le_mul_of_nonneg_left (abs_stateMax_sub_le_norm Q Q' s') (M.P_nonneg x s'))
    _ = (∑ s' : S, M.P x s') * ‖Q - Q'‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖Q - Q'‖ := by rw [M.P_sum_one x, one_mul]

lemma bellmanOpt_contracting {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) :
    ContractingWith ⟨M.γ, le_of_lt M.γ_pos⟩ (bellmanOpt M) := by
  refine ⟨M.γ_lt_one, ?_⟩
  rw [lipschitzWith_iff_norm_sub_le]
  intro Q Q'
  exact bellmanOpt_norm_sub_le M Q Q'

def qStar {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) : QTable S A :=
  ContractingWith.fixedPoint (bellmanOpt M) (bellmanOpt_contracting M)

lemma bellmanOpt_qStar {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) :
    bellmanOpt M (qStar M) = qStar M :=
  ContractingWith.fixedPoint_isFixedPt (bellmanOpt_contracting M)

lemma qStar_unique {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) {Q : QTable S A} (hQ : bellmanOpt M Q = Q) :
    Q = qStar M :=
  ContractingWith.fixedPoint_unique (bellmanOpt_contracting M) hQ

lemma exists_optDetGreedy {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) :
    ∃ act : ∀ s : S, A s,
      IsDetGreedy (qStar M) act ∧ bellmanEval M (detPolicy act) (qStar M) = qStar M := by
  obtain ⟨act, hact⟩ := exists_detGreedy (qStar M)
  exact ⟨act, hact, (bellmanEval_eq_bellmanOpt_of_detGreedy M hact).trans (bellmanOpt_qStar M)⟩

-- Section 3: Policy Mismatch and Exact Naive-Q(lambda) Operator

def policyL1Dist {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)]
    (μ π : Policy S A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s : S => ∑ a : A s, |μ.prob s a - π.prob s a|)

lemma sum_abs_sub_le_policyL1Dist {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)]
    (μ π : Policy S A) (s : S) :
    ∑ a : A s, |μ.prob s a - π.prob s a| ≤ policyL1Dist μ π :=
  Finset.le_sup' (fun s' : S => ∑ a : A s', |μ.prob s' a - π.prob s' a|) (Finset.mem_univ s)

lemma policyL1Dist_nonneg {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)]
    (μ π : Policy S A) :
    0 ≤ policyL1Dist μ π := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  exact le_trans (Finset.sum_nonneg (fun a _ => abs_nonneg _))
    (sum_abs_sub_le_policyL1Dist μ π s₀)

lemma policyL1Dist_le_two {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)]
    (μ π : Policy S A) :
    policyL1Dist μ π ≤ 2 := by
  apply Finset.sup'_le
  intro s _
  calc
    ∑ a : A s, |μ.prob s a - π.prob s a|
        ≤ ∑ a : A s, (μ.prob s a + π.prob s a) := by
      apply Finset.sum_le_sum
      intro a _
      calc
        |μ.prob s a - π.prob s a| ≤ |μ.prob s a| + |π.prob s a| := abs_sub _ _
        _ = μ.prob s a + π.prob s a := by
          rw [abs_of_nonneg (μ.nonneg s a), abs_of_nonneg (π.nonneg s a)]
    _ = (∑ a : A s, μ.prob s a) + (∑ a : A s, π.prob s a) := Finset.sum_add_distrib
    _ = 2 := by rw [μ.sum_one s, π.sum_one s]; norm_num

lemma policyL1Dist_bddAbove {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)]
    (μ π : ℕ → Policy S A) :
    BddAbove (Set.range (fun k : ℕ => policyL1Dist (μ k) (π k))) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact policyL1Dist_le_two (μ k) (π k)

lemma iSup_policyL1Dist_le_iff {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)]
    (μ π : ℕ → Policy S A) (ε : ℝ) :
    (⨆ k : ℕ, policyL1Dist (μ k) (π k)) ≤ ε ↔ ∀ k : ℕ, policyL1Dist (μ k) (π k) ≤ ε :=
  ciSup_le_iff (policyL1Dist_bddAbove μ π)

lemma sum_abs_sub_detPolicy {S : Type*} {A : S → Type*}
    [∀ s, Fintype (A s)] (μ : Policy S A) (act : ∀ s : S, A s) (s : S) :
    ∑ a : A s, |μ.prob s a - (detPolicy act).prob s a| = 2 * (1 - μ.prob s (act s)) := by
  classical
  have hle1 : μ.prob s (act s) ≤ 1 := by
    calc
      μ.prob s (act s) ≤ ∑ a : A s, μ.prob s a :=
        Finset.single_le_sum (fun a _ => μ.nonneg s a) (Finset.mem_univ (act s))
      _ = 1 := μ.sum_one s
  have hsplit : ∀ a : A s, |μ.prob s a - (detPolicy act).prob s a| =
      if a = act s then 1 - μ.prob s (act s) else μ.prob s a := by
    intro a
    by_cases ha : a = act s
    · subst ha
      simp only [detPolicy, ↓reduceIte]
      rw [abs_of_nonpos (by linarith)]
      ring
    · simp only [detPolicy, ha, ↓reduceIte, sub_zero, abs_of_nonneg (μ.nonneg s a)]
  simp_rw [hsplit]
  have hsum : ∑ a : A s, (if a = act s then 1 - μ.prob s (act s) else μ.prob s a) =
      (1 - μ.prob s (act s)) + ∑ a ∈ Finset.univ.erase (act s), μ.prob s a := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (act s))]
    simp only [↓reduceIte]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    simp [Finset.ne_of_mem_erase ha]
  have herase : ∑ a ∈ Finset.univ.erase (act s), μ.prob s a = 1 - μ.prob s (act s) := by
    have h1 := Finset.add_sum_erase Finset.univ (fun a : A s => μ.prob s a) (Finset.mem_univ (act s))
    rw [μ.sum_one s] at h1
    linarith
  linarith

def bellmanResidual {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (Q : QTable S A) : QTable S A :=
  bellmanOpt M Q - Q

lemma lam_mul_gamma_nonneg {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) {lam : ℝ} (hlam0 : 0 ≤ lam) :
    0 ≤ lam * M.γ :=
  mul_nonneg hlam0 (le_of_lt M.γ_pos)

lemma lam_mul_gamma_lt_one {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) {lam : ℝ} (hlam1 : lam ≤ 1) :
    lam * M.γ < 1 := by
  nlinarith [M.γ_pos, M.γ_lt_one]

def naiveQUpdate {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ : Policy S A) (Q : QTable S A) : QTable S A :=
  (resolventEquiv (policyKernel M μ) (policyKernel_rowStochastic M μ)
    (lam * M.γ) (lam_mul_gamma_nonneg M hlam0) (lam_mul_gamma_lt_one M hlam1)).symm
    (bellmanResidual M Q)

lemma naiveQUpdate_spec {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ : Policy S A) (Q : QTable S A) :
    resolventOp (policyKernel M μ) (lam * M.γ) (naiveQUpdate M lam hlam0 hlam1 μ Q) =
      bellmanResidual M Q := by
  exact (resolventEquiv (policyKernel M μ) (policyKernel_rowStochastic M μ)
    (lam * M.γ) (lam_mul_gamma_nonneg M hlam0) (lam_mul_gamma_lt_one M hlam1)).apply_symm_apply
    (bellmanResidual M Q)

lemma naiveQUpdate_unique {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ : Policy S A) (Q w : QTable S A)
    (hw : resolventOp (policyKernel M μ) (lam * M.γ) w = bellmanResidual M Q) :
    w = naiveQUpdate M lam hlam0 hlam1 μ Q := by
  apply resolventOp_injective (policyKernel_rowStochastic M μ)
    (lam_mul_gamma_nonneg M hlam0) (lam_mul_gamma_lt_one M hlam1)
  rw [hw, naiveQUpdate_spec]

def naiveQStep {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ : Policy S A) (Q : QTable S A) : QTable S A :=
  Q + naiveQUpdate M lam hlam0 hlam1 μ Q

lemma naiveQStep_eq_bellmanOpt_add {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ : Policy S A) (Q : QTable S A) (x : SA S A) :
    naiveQStep M lam hlam0 hlam1 μ Q x =
      bellmanOpt M Q x + lam * M.γ * policyOp M μ (naiveQUpdate M lam hlam0 hlam1 μ Q) x := by
  have hspec := congrFun (naiveQUpdate_spec M lam hlam0 hlam1 μ Q) x
  simp only [resolventOp_apply, bellmanResidual, Pi.sub_apply] at hspec
  simp only [naiveQStep, Pi.add_apply, policyOp]
  linarith

def naiveQIter {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (Q₀ : QTable S A) (μ : ℕ → Policy S A) : ℕ → QTable S A
  | 0 => Q₀
  | k + 1 => naiveQStep M lam hlam0 hlam1 (μ k) (naiveQIter M lam hlam0 hlam1 Q₀ μ k)

lemma naiveQIter_step_spec {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (Q₀ : QTable S A) (μ : ℕ → Policy S A) (k : ℕ) :
    resolventOp (policyKernel M (μ k)) (lam * M.γ)
      (naiveQIter M lam hlam0 hlam1 Q₀ μ (k + 1) - naiveQIter M lam hlam0 hlam1 Q₀ μ k) =
      bellmanOpt M (naiveQIter M lam hlam0 hlam1 Q₀ μ k) -
        naiveQIter M lam hlam0 hlam1 Q₀ μ k := by
  have hdiff : naiveQIter M lam hlam0 hlam1 Q₀ μ (k + 1) - naiveQIter M lam hlam0 hlam1 Q₀ μ k =
      naiveQUpdate M lam hlam0 hlam1 (μ k) (naiveQIter M lam hlam0 hlam1 Q₀ μ k) := by
    simp [naiveQIter, naiveQStep]
  rw [hdiff]
  exact naiveQUpdate_spec M lam hlam0 hlam1 (μ k) (naiveQIter M lam hlam0 hlam1 Q₀ μ k)

lemma naiveQIter_unique {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (Q₀ : QTable S A) (μ : ℕ → Policy S A) (Q : ℕ → QTable S A)
    (h0 : Q 0 = Q₀)
    (hstep : ∀ k, resolventOp (policyKernel M (μ k)) (lam * M.γ) (Q (k + 1) - Q k) =
      bellmanOpt M (Q k) - Q k) :
    Q = naiveQIter M lam hlam0 hlam1 Q₀ μ := by
  funext k
  induction k with
  | zero => exact h0
  | succ k ih =>
    have hw : Q (k + 1) - Q k =
        naiveQUpdate M lam hlam0 hlam1 (μ k) (naiveQIter M lam hlam0 hlam1 Q₀ μ k) := by
      apply naiveQUpdate_unique M lam hlam0 hlam1 (μ k)
      rw [← ih]
      exact hstep k
    simp only [naiveQIter, naiveQStep]
    rw [← hw, ← ih, add_sub_cancel]

-- Section 4: Lyapunov Functional and Comparison Bounds (Lemma 3)

def posMax {X : Type*} [Fintype X] [Nonempty X] (v : X → ℝ) : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty v)

lemma posMax_nonneg {X : Type*} [Fintype X] [Nonempty X] (v : X → ℝ) :
    0 ≤ posMax v :=
  le_max_left _ _

lemma le_posMax {X : Type*} [Fintype X] [Nonempty X] (v : X → ℝ) (x : X) :
    v x ≤ posMax v :=
  le_trans (Finset.le_sup' v (Finset.mem_univ x)) (le_max_right _ _)

lemma posMax_le_iff {X : Type*} [Fintype X] [Nonempty X] {v : X → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    posMax v ≤ C ↔ ∀ x : X, v x ≤ C := by
  unfold posMax
  rw [max_le_iff]
  simp only [hC, true_and, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]

def undershoot {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (Q : QTable S A) : ℝ :=
  posMax (qStar M - Q)

def negResidual {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (Q : QTable S A) : ℝ :=
  posMax (-bellmanResidual M Q)

def posResidual {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (Q : QTable S A) : ℝ :=
  posMax (bellmanResidual M Q)

def lyapunov {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (Q : QTable S A) : ℝ :=
  undershoot M Q + negResidual M Q / (1 - M.γ)

lemma undershoot_nonneg {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (Q : QTable S A) : 0 ≤ undershoot M Q :=
  posMax_nonneg _

lemma negResidual_nonneg {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (Q : QTable S A) : 0 ≤ negResidual M Q :=
  posMax_nonneg _

lemma posResidual_nonneg {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (Q : QTable S A) : 0 ≤ posResidual M Q :=
  posMax_nonneg _

lemma lyapunov_nonneg {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (Q : QTable S A) : 0 ≤ lyapunov M Q := by
  unfold lyapunov
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one
  exact add_nonneg (undershoot_nonneg M Q) (div_nonneg (negResidual_nonneg M Q) (le_of_lt h1γ))

lemma overshoot_le {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (Q : QTable S A) (x : SA S A) :
    Q x - qStar M x ≤ negResidual M Q / (1 - M.γ) := by
  obtain ⟨act, hact⟩ := exists_detGreedy Q
  let π := detPolicy act
  have hgreedy : IsGreedyPolicy Q π := isGreedyPolicy_detPolicy hact
  have hres : ∀ y : SA S A, resolventOp (policyKernel M π) M.γ (Q - qStar M) y ≤ negResidual M Q := by
    intro y
    have h1 : bellmanEval M π Q y = bellmanOpt M Q y :=
      congrFun (bellmanEval_eq_bellmanOpt_of_greedy M hgreedy) y
    have h2 : bellmanEval M π (qStar M) y ≤ qStar M y := by
      have := bellmanEval_le_bellmanOpt M π (qStar M) y
      rwa [bellmanOpt_qStar M] at this
    have hid : resolventOp (policyKernel M π) M.γ (Q - qStar M) y =
        (Q y - bellmanEval M π Q y) + (bellmanEval M π (qStar M) y - qStar M y) := by
      simp only [resolventOp_apply, Pi.sub_apply, bellmanEval]
      change Q y - qStar M y - M.γ * policyOp M π (Q - qStar M) y = _
      rw [map_sub, Pi.sub_apply]
      ring
    have hb : -(bellmanResidual M Q) y ≤ negResidual M Q := le_posMax (-bellmanResidual M Q) y
    simp only [bellmanResidual, Pi.sub_apply] at hb
    linarith
  have hbound := resolvent_le_const (policyKernel_rowStochastic M π)
    (le_of_lt M.γ_pos) M.γ_lt_one rfl hres x
  simpa [Pi.sub_apply] using hbound

lemma norm_sub_qStar_le_max {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (Q : QTable S A) :
    ‖Q - qStar M‖ ≤ max (undershoot M Q) (negResidual M Q / (1 - M.γ)) := by
  have hnonneg : 0 ≤ max (undershoot M Q) (negResidual M Q / (1 - M.γ)) :=
    le_trans (undershoot_nonneg M Q) (le_max_left _ _)
  rw [pi_norm_le_iff_of_nonneg hnonneg]
  intro x
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have hlo : qStar M x - Q x ≤ undershoot M Q := by
    simpa [Pi.sub_apply] using le_posMax (qStar M - Q) x
  have hhi : Q x - qStar M x ≤ negResidual M Q / (1 - M.γ) := overshoot_le M Q x
  constructor
  · have : undershoot M Q ≤ max (undershoot M Q) (negResidual M Q / (1 - M.γ)) := le_max_left _ _
    linarith
  · exact le_trans hhi (le_max_right _ _)

lemma norm_sub_qStar_le_lyapunov {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (Q : QTable S A) :
    ‖Q - qStar M‖ ≤ lyapunov M Q := by
  refine le_trans (norm_sub_qStar_le_max M Q) ?_
  unfold lyapunov
  have ha : 0 ≤ undershoot M Q := undershoot_nonneg M Q
  have hb : 0 ≤ negResidual M Q / (1 - M.γ) :=
    div_nonneg (negResidual_nonneg M Q) (le_of_lt (sub_pos.mpr M.γ_lt_one))
  exact max_le (by linarith) (by linarith)

lemma posResidual_le {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (Q : QTable S A) :
    posResidual M Q ≤ undershoot M Q + (M.γ / (1 - M.γ)) * negResidual M Q := by
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one
  have hrhs : 0 ≤ undershoot M Q + (M.γ / (1 - M.γ)) * negResidual M Q :=
    add_nonneg (undershoot_nonneg M Q)
      (mul_nonneg (div_nonneg (le_of_lt M.γ_pos) (le_of_lt h1γ)) (negResidual_nonneg M Q))
  rw [posResidual, posMax_le_iff hrhs]
  intro x
  obtain ⟨act, hact⟩ := exists_detGreedy Q
  let π := detPolicy act
  have h1 : bellmanOpt M Q x - bellmanOpt M (qStar M) x ≤ M.γ * policyOp M π (Q - qStar M) x :=
    bellmanOpt_sub_le M (isGreedyPolicy_detPolicy hact) x
  have h2 : policyOp M π (Q - qStar M) x ≤ negResidual M Q / (1 - M.γ) :=
    rowStochastic_le_const (policyKernel_rowStochastic M π)
      (fun y => by simpa [Pi.sub_apply] using overshoot_le M Q y) x
  have h3 : qStar M x - Q x ≤ undershoot M Q := by
    simpa [Pi.sub_apply] using le_posMax (qStar M - Q) x
  have h4 : bellmanOpt M (qStar M) x = qStar M x := congrFun (bellmanOpt_qStar M) x
  have h5 : M.γ * policyOp M π (Q - qStar M) x ≤ M.γ * (negResidual M Q / (1 - M.γ)) :=
    mul_le_mul_of_nonneg_left h2 (le_of_lt M.γ_pos)
  have h6 : M.γ * (negResidual M Q / (1 - M.γ)) = (M.γ / (1 - M.γ)) * negResidual M Q := by ring
  simp only [bellmanResidual, Pi.sub_apply]
  linarith

lemma negResidual_add_posResidual_le_lyapunov {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (Q : QTable S A) :
    negResidual M Q + posResidual M Q ≤ lyapunov M Q := by
  have h := posResidual_le M Q
  have h1γ : 1 - M.γ ≠ 0 := ne_of_gt (sub_pos.mpr M.γ_lt_one)
  have hid : negResidual M Q + (M.γ / (1 - M.γ)) * negResidual M Q =
      negResidual M Q / (1 - M.γ) := by
    field_simp
    ring
  unfold lyapunov
  linarith

lemma lyapunov_le_norm {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (Q : QTable S A) :
    lyapunov M Q ≤ (2 / (1 - M.γ)) * ‖Q - qStar M‖ := by
  have ha : undershoot M Q ≤ ‖Q - qStar M‖ := by
    rw [undershoot, posMax_le_iff (norm_nonneg _)]
    intro x
    have h := norm_le_pi_norm (Q - qStar M) x
    rw [Pi.sub_apply, Real.norm_eq_abs] at h
    have h1 := (abs_le.mp h).1
    simp only [Pi.sub_apply]
    linarith
  have hb : negResidual M Q ≤ (1 + M.γ) * ‖Q - qStar M‖ := by
    rw [negResidual, posMax_le_iff (mul_nonneg (by linarith [M.γ_pos]) (norm_nonneg _))]
    intro x
    have h1 : Q x - qStar M x ≤ ‖Q - qStar M‖ := by
      have h := norm_le_pi_norm (Q - qStar M) x
      rw [Pi.sub_apply, Real.norm_eq_abs] at h
      exact le_trans (le_abs_self _) h
    have h2 : bellmanOpt M (qStar M) x - bellmanOpt M Q x ≤ M.γ * ‖Q - qStar M‖ := by
      have h := norm_le_pi_norm (bellmanOpt M (qStar M) - bellmanOpt M Q) x
      rw [Pi.sub_apply, Real.norm_eq_abs] at h
      have hlip := bellmanOpt_norm_sub_le M (qStar M) Q
      rw [norm_sub_rev (qStar M) Q] at hlip
      exact le_trans (le_abs_self _) (le_trans h hlip)
    have h3 : bellmanOpt M (qStar M) x = qStar M x := congrFun (bellmanOpt_qStar M) x
    simp only [Pi.neg_apply, bellmanResidual, Pi.sub_apply]
    linarith
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one
  have hbdiv : negResidual M Q / (1 - M.γ) ≤ ((1 + M.γ) * ‖Q - qStar M‖) / (1 - M.γ) :=
    div_le_div_of_nonneg_right hb (le_of_lt h1γ)
  have hid : ‖Q - qStar M‖ + ((1 + M.γ) * ‖Q - qStar M‖) / (1 - M.γ) =
      (2 / (1 - M.γ)) * ‖Q - qStar M‖ := by
    have hne : 1 - M.γ ≠ 0 := ne_of_gt h1γ
    field_simp
    ring
  unfold lyapunov
  linarith

-- Section 5: One-Step Bounds (Lemmas 4 and 5)

lemma undershoot_step_le {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ : Policy S A) (Q : QTable S A) :
    undershoot M (naiveQStep M lam hlam0 hlam1 μ Q) ≤
      M.γ * undershoot M Q + (lam * M.γ / (1 - lam * M.γ)) * negResidual M Q := by
  have hlg0 : 0 ≤ lam * M.γ := lam_mul_gamma_nonneg M hlam0
  have hlg1 : lam * M.γ < 1 := lam_mul_gamma_lt_one M hlam1
  have h1lg : 0 < 1 - lam * M.γ := sub_pos.mpr hlg1
  have hrhs : 0 ≤ M.γ * undershoot M Q + (lam * M.γ / (1 - lam * M.γ)) * negResidual M Q :=
    add_nonneg (mul_nonneg (le_of_lt M.γ_pos) (undershoot_nonneg M Q))
      (mul_nonneg (div_nonneg hlg0 (le_of_lt h1lg)) (negResidual_nonneg M Q))
  rw [undershoot, posMax_le_iff hrhs]
  intro x
  obtain ⟨actStar, hactStar, _⟩ := exists_optDetGreedy M
  let πStar := detPolicy actStar
  have hTdiff : bellmanOpt M (qStar M) x - bellmanOpt M Q x ≤ M.γ * undershoot M Q := by
    have h1 := bellmanOpt_sub_le M (isGreedyPolicy_detPolicy hactStar) (Q' := Q) x
    have h2 : policyOp M πStar (qStar M - Q) x ≤ undershoot M Q :=
      rowStochastic_le_const (policyKernel_rowStochastic M πStar)
        (fun y => le_posMax (qStar M - Q) y) x
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (le_of_lt M.γ_pos))
  let w := naiveQUpdate M lam hlam0 hlam1 μ Q
  have hw_lo : ∀ y : SA S A, (-negResidual M Q) / (1 - lam * M.γ) ≤ w y := by
    intro y
    apply resolvent_const_le (policyKernel_rowStochastic M μ) hlg0 hlg1
      (naiveQUpdate_spec M lam hlam0 hlam1 μ Q)
    intro z
    have hb : -(bellmanResidual M Q z) ≤ negResidual M Q := le_posMax (-bellmanResidual M Q) z
    linarith
  have hPw_lo : (-negResidual M Q) / (1 - lam * M.γ) ≤ policyOp M μ w x :=
    rowStochastic_const_le (policyKernel_rowStochastic M μ) hw_lo x
  have hstep := naiveQStep_eq_bellmanOpt_add M lam hlam0 hlam1 μ Q x
  have hqstar : bellmanOpt M (qStar M) x = qStar M x := congrFun (bellmanOpt_qStar M) x
  have hterm2 : -(lam * M.γ * policyOp M μ w x) ≤
      (lam * M.γ / (1 - lam * M.γ)) * negResidual M Q := by
    have hmul : lam * M.γ * ((-negResidual M Q) / (1 - lam * M.γ)) ≤ lam * M.γ * policyOp M μ w x :=
      mul_le_mul_of_nonneg_left hPw_lo hlg0
    have hid : -(lam * M.γ * ((-negResidual M Q) / (1 - lam * M.γ))) =
        (lam * M.γ / (1 - lam * M.γ)) * negResidual M Q := by ring
    linarith
  simp only [Pi.sub_apply]
  linarith

lemma bellmanEval_step_sub_step {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ π : Policy S A) (Q : QTable S A) (hπ : IsGreedyPolicy Q π) (x : SA S A) :
    bellmanEval M π (naiveQStep M lam hlam0 hlam1 μ Q) x - naiveQStep M lam hlam0 hlam1 μ Q x =
      M.γ * (policyOp M π (naiveQUpdate M lam hlam0 hlam1 μ Q) x -
        lam * policyOp M μ (naiveQUpdate M lam hlam0 hlam1 μ Q) x) := by
  let w := naiveQUpdate M lam hlam0 hlam1 μ Q
  have hspec := congrFun (naiveQUpdate_spec M lam hlam0 hlam1 μ Q) x
  simp only [resolventOp_apply, bellmanResidual, Pi.sub_apply] at hspec
  have hgreedy : bellmanEval M π Q x = bellmanOpt M Q x :=
    congrFun (bellmanEval_eq_bellmanOpt_of_greedy M hπ) x
  have heval : bellmanEval M π (Q + w) x = bellmanEval M π Q x + M.γ * policyOp M π w x := by
    simp only [bellmanEval, map_add, Pi.add_apply]
    ring
  change bellmanEval M π (Q + w) x - (Q + w) x = M.γ * (policyOp M π w x - lam * policyOp M μ w x)
  rw [heval, hgreedy, Pi.add_apply]
  change w x - lam * M.γ * policyOp M μ w x = bellmanOpt M Q x - Q x at hspec
  linarith

lemma signed_policy_mismatch_bound {ι : Type*} [Fintype ι]
    (p q f : ι → ℝ)
    (hp_sum : ∑ i : ι, p i = 1) (hq_nonneg : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : ι, q i = 1)
    {lam L U : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hf_lo : ∀ i, L ≤ f i) (hf_hi : ∀ i, f i ≤ U) :
    ∑ i : ι, (lam * p i - q i) * f i ≤
      -(1 - lam) * L + (lam * (∑ i : ι, |p i - q i|) / 2) * (U - L) := by
  let δ : ι → ℝ := fun i => p i - q i
  let dp : ι → ℝ := fun i => max (δ i) 0
  let dm : ι → ℝ := fun i => max (-δ i) 0
  have hdp_nonneg : ∀ i, 0 ≤ dp i := fun i => le_max_right _ _
  have hdm_nonneg : ∀ i, 0 ≤ dm i := fun i => le_max_right _ _
  have hdiff : ∀ i, dp i - dm i = δ i := by
    intro i
    dsimp only [dp, dm]
    rcases le_total (δ i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have habs : ∀ i, dp i + dm i = |δ i| := by
    intro i
    dsimp only [dp, dm]
    rcases le_total (δ i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
  have hsum_δ : ∑ i : ι, δ i = 0 := by
    simp only [δ, Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self]
  have hsum_eq : ∑ i : ι, dp i = ∑ i : ι, dm i := by
    have h : ∑ i : ι, dp i - ∑ i : ι, dm i = 0 := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hdiff]
      exact hsum_δ
    linarith
  have hsum_abs : ∑ i : ι, |δ i| = (∑ i : ι, dp i) + (∑ i : ι, dm i) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [habs]
  have hsum_dp : ∑ i : ι, dp i = (∑ i : ι, |p i - q i|) / 2 := by
    dsimp only [δ] at hsum_abs
    linarith
  have hsum_dm : ∑ i : ι, dm i = (∑ i : ι, |p i - q i|) / 2 := by
    linarith
  have hterm : ∀ i : ι, (lam * p i - q i) * f i ≤
      -(1 - lam) * q i * L + lam * dp i * U - lam * dm i * L := by
    intro i
    have hid : lam * p i - q i = -(1 - lam) * q i + lam * dp i - lam * dm i := by
      have h1 : lam * (dp i - dm i) = lam * (p i - q i) := congrArg (lam * ·) (hdiff i)
      linarith
    rw [hid]
    have h1 : -((1 - lam) * q i) * f i ≤ -((1 - lam) * q i) * L := by
      have hc : 0 ≤ (1 - lam) * q i := mul_nonneg (sub_nonneg.mpr hlam1) (hq_nonneg i)
      nlinarith [hf_lo i]
    have h2 : (lam * dp i) * f i ≤ (lam * dp i) * U :=
      mul_le_mul_of_nonneg_left (hf_hi i) (mul_nonneg hlam0 (hdp_nonneg i))
    have h3 : -(lam * dm i) * f i ≤ -(lam * dm i) * L := by
      have hc : 0 ≤ lam * dm i := mul_nonneg hlam0 (hdm_nonneg i)
      nlinarith [hf_lo i]
    linarith
  calc
    ∑ i : ι, (lam * p i - q i) * f i
        ≤ ∑ i : ι, (-(1 - lam) * q i * L + lam * dp i * U - lam * dm i * L) :=
      Finset.sum_le_sum (fun i _ => hterm i)
    _ = ∑ i : ι, (-(1 - lam) * L * q i) + ∑ i : ι, (lam * U * dp i) -
          ∑ i : ι, (lam * L * dm i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · apply Finset.sum_congr rfl; intro i _; ring
        · apply Finset.sum_congr rfl; intro i _; ring
      · apply Finset.sum_congr rfl; intro i _; ring
    _ = -(1 - lam) * L * (∑ i : ι, q i) + lam * U * (∑ i : ι, dp i) -
          lam * L * (∑ i : ι, dm i) := by
      simp_rw [← Finset.mul_sum]
    _ = -(1 - lam) * L + (lam * (∑ i : ι, |p i - q i|) / 2) * (U - L) := by
      rw [hq_sum, hsum_dp, hsum_dm]
      ring

lemma negResidual_step_le {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ π : Policy S A) (Q : QTable S A) (hπ : IsGreedyPolicy Q π) :
    negResidual M (naiveQStep M lam hlam0 hlam1 μ Q) ≤
      (M.γ * (1 - lam) / (1 - lam * M.γ)) * negResidual M Q +
        (lam * M.γ * policyL1Dist μ π / (2 * (1 - lam * M.γ))) * lyapunov M Q := by
  have hlg0 : 0 ≤ lam * M.γ := lam_mul_gamma_nonneg M hlam0
  have hlg1 : lam * M.γ < 1 := lam_mul_gamma_lt_one M hlam1
  have h1lg : 0 < 1 - lam * M.γ := sub_pos.mpr hlg1
  have hrhs : 0 ≤ (M.γ * (1 - lam) / (1 - lam * M.γ)) * negResidual M Q +
      (lam * M.γ * policyL1Dist μ π / (2 * (1 - lam * M.γ))) * lyapunov M Q :=
    add_nonneg
      (mul_nonneg (div_nonneg (mul_nonneg (le_of_lt M.γ_pos) (sub_nonneg.mpr hlam1)) (le_of_lt h1lg))
        (negResidual_nonneg M Q))
      (mul_nonneg (div_nonneg (mul_nonneg hlg0 (policyL1Dist_nonneg μ π)) (by linarith))
        (lyapunov_nonneg M Q))
  rw [negResidual, posMax_le_iff hrhs]
  intro x
  let Q' := naiveQStep M lam hlam0 hlam1 μ Q
  let w := naiveQUpdate M lam hlam0 hlam1 μ Q
  have hstep1 : -(bellmanResidual M Q' x) ≤ M.γ * (lam * policyOp M μ w x - policyOp M π w x) := by
    have hge : bellmanEval M π Q' x ≤ bellmanOpt M Q' x := bellmanEval_le_bellmanOpt M π Q' x
    have hid := bellmanEval_step_sub_step M lam hlam0 hlam1 μ π Q hπ x
    simp only [bellmanResidual, Pi.sub_apply]
    change -(bellmanOpt M Q' x - Q' x) ≤ M.γ * (lam * policyOp M μ w x - policyOp M π w x)
    linarith
  have hw_lo : ∀ y : SA S A, (-negResidual M Q) / (1 - lam * M.γ) ≤ w y := by
    intro y
    apply resolvent_const_le (policyKernel_rowStochastic M μ) hlg0 hlg1
      (naiveQUpdate_spec M lam hlam0 hlam1 μ Q)
    intro z
    have hb : -(bellmanResidual M Q z) ≤ negResidual M Q := le_posMax (-bellmanResidual M Q) z
    linarith
  have hw_hi : ∀ y : SA S A, w y ≤ posResidual M Q / (1 - lam * M.γ) := by
    intro y
    apply resolvent_le_const (policyKernel_rowStochastic M μ) hlg0 hlg1
      (naiveQUpdate_spec M lam hlam0 hlam1 μ Q)
    intro z
    exact le_posMax (bellmanResidual M Q) z
  let L := (-negResidual M Q) / (1 - lam * M.γ)
  let U := posResidual M Q / (1 - lam * M.γ)
  have hinner : ∀ s' : S,
      ∑ a' : A s', (lam * μ.prob s' a' - π.prob s' a') * w ⟨s', a'⟩ ≤
        ((1 - lam) * negResidual M Q +
          (lam * policyL1Dist μ π / 2) * lyapunov M Q) / (1 - lam * M.γ) := by
    intro s'
    have hmb := signed_policy_mismatch_bound (μ.prob s') (π.prob s') (fun a' => w ⟨s', a'⟩)
      (μ.sum_one s') (π.nonneg s') (π.sum_one s') hlam0 hlam1
      (fun a' => hw_lo ⟨s', a'⟩) (fun a' => hw_hi ⟨s', a'⟩)
    have hd : ∑ a' : A s', |μ.prob s' a' - π.prob s' a'| ≤ policyL1Dist μ π :=
      sum_abs_sub_le_policyL1Dist μ π s'
    have hbu : negResidual M Q + posResidual M Q ≤ lyapunov M Q :=
      negResidual_add_posResidual_le_lyapunov M Q
    have hUL : U - L = (negResidual M Q + posResidual M Q) / (1 - lam * M.γ) := by
      dsimp only [U, L]
      ring
    have hUL_le : U - L ≤ lyapunov M Q / (1 - lam * M.γ) := by
      rw [hUL]
      exact div_le_div_of_nonneg_right hbu (le_of_lt h1lg)
    have hUL_nonneg : 0 ≤ U - L := by
      rw [hUL]
      exact div_nonneg (add_nonneg (negResidual_nonneg M Q) (posResidual_nonneg M Q)) (le_of_lt h1lg)
    have hcoeff_le : lam * (∑ a' : A s', |μ.prob s' a' - π.prob s' a'|) / 2 ≤
        lam * policyL1Dist μ π / 2 := by
      have : lam * (∑ a' : A s', |μ.prob s' a' - π.prob s' a'|) ≤ lam * policyL1Dist μ π :=
        mul_le_mul_of_nonneg_left hd hlam0
      linarith
    have hprod_le : (lam * (∑ a' : A s', |μ.prob s' a' - π.prob s' a'|) / 2) * (U - L) ≤
        (lam * policyL1Dist μ π / 2) * (lyapunov M Q / (1 - lam * M.γ)) := by
      calc
        (lam * (∑ a' : A s', |μ.prob s' a' - π.prob s' a'|) / 2) * (U - L)
            ≤ (lam * policyL1Dist μ π / 2) * (U - L) :=
          mul_le_mul_of_nonneg_right hcoeff_le hUL_nonneg
        _ ≤ (lam * policyL1Dist μ π / 2) * (lyapunov M Q / (1 - lam * M.γ)) :=
          mul_le_mul_of_nonneg_left hUL_le (by nlinarith [policyL1Dist_nonneg μ π])
    have hid : -(1 - lam) * L + (lam * policyL1Dist μ π / 2) * (lyapunov M Q / (1 - lam * M.γ)) =
        ((1 - lam) * negResidual M Q + (lam * policyL1Dist μ π / 2) * lyapunov M Q) /
          (1 - lam * M.γ) := by
      dsimp only [L]
      ring
    linarith
  have houter : lam * policyOp M μ w x - policyOp M π w x ≤
      ((1 - lam) * negResidual M Q +
        (lam * policyL1Dist μ π / 2) * lyapunov M Q) / (1 - lam * M.γ) := by
    have hrew : lam * policyOp M μ w x - policyOp M π w x =
        ∑ s' : S, M.P x s' * ∑ a' : A s', (lam * μ.prob s' a' - π.prob s' a') * w ⟨s', a'⟩ := by
      rw [policyOp_apply, policyOp_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s' _
      have hsub : M.P x s' * ∑ a' : A s', (lam * μ.prob s' a' - π.prob s' a') * w ⟨s', a'⟩ =
          lam * (M.P x s' * ∑ a' : A s', μ.prob s' a' * w ⟨s', a'⟩) -
            M.P x s' * ∑ a' : A s', π.prob s' a' * w ⟨s', a'⟩ := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        ring
      exact hsub.symm
    rw [hrew]
    calc
      ∑ s' : S, M.P x s' * ∑ a' : A s', (lam * μ.prob s' a' - π.prob s' a') * w ⟨s', a'⟩
          ≤ ∑ s' : S, M.P x s' * (((1 - lam) * negResidual M Q +
              (lam * policyL1Dist μ π / 2) * lyapunov M Q) / (1 - lam * M.γ)) :=
        Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (hinner s') (M.P_nonneg x s'))
      _ = (∑ s' : S, M.P x s') * (((1 - lam) * negResidual M Q +
            (lam * policyL1Dist μ π / 2) * lyapunov M Q) / (1 - lam * M.γ)) :=
        (Finset.sum_mul _ _ _).symm
      _ = ((1 - lam) * negResidual M Q +
            (lam * policyL1Dist μ π / 2) * lyapunov M Q) / (1 - lam * M.γ) := by
        rw [M.P_sum_one x, one_mul]
  have hmul : M.γ * (lam * policyOp M μ w x - policyOp M π w x) ≤
      M.γ * (((1 - lam) * negResidual M Q +
        (lam * policyL1Dist μ π / 2) * lyapunov M Q) / (1 - lam * M.γ)) :=
    mul_le_mul_of_nonneg_left houter (le_of_lt M.γ_pos)
  have hfinal : M.γ * (((1 - lam) * negResidual M Q +
      (lam * policyL1Dist μ π / 2) * lyapunov M Q) / (1 - lam * M.γ)) =
      (M.γ * (1 - lam) / (1 - lam * M.γ)) * negResidual M Q +
        (lam * M.γ * policyL1Dist μ π / (2 * (1 - lam * M.γ))) * lyapunov M Q := by
    rw [div_mul_eq_div_div (lam * M.γ * policyL1Dist μ π) 2 (1 - lam * M.γ)]
    ring
  simp only [Pi.neg_apply]
  linarith

lemma negResidual_step_le_det {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ : Policy S A) (act : ∀ s : S, A s) (Q : QTable S A) (hact : IsDetGreedy Q act) :
    negResidual M (naiveQStep M lam hlam0 hlam1 μ Q) ≤
      (M.γ * (1 - lam) / (1 - lam * M.γ)) * negResidual M Q +
        (lam * M.γ * policyL1Dist μ (detPolicy act) / (2 * (1 - lam * M.γ))) * lyapunov M Q :=
  negResidual_step_le M lam hlam0 hlam1 μ (detPolicy act) Q (isGreedyPolicy_detPolicy hact)

-- Section 6: Main Theorem (Theorem 1) and Affirmative Resolution (Corollary 1)

def contractionRate (γ lam ε : ℝ) : ℝ :=
  γ + lam * γ * ε / (2 * (1 - γ) * (1 - lam * γ))

lemma contractionRate_ge {γ lam ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hε0 : 0 ≤ ε) :
    γ ≤ contractionRate γ lam ε := by
  unfold contractionRate
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1lg : 0 < 1 - lam * γ := by nlinarith
  have hterm : 0 ≤ lam * γ * ε / (2 * (1 - γ) * (1 - lam * γ)) :=
    div_nonneg (mul_nonneg (mul_nonneg hlam0 (le_of_lt hγ0)) hε0) (by positivity)
  linarith

lemma contractionRate_lt_one {γ lam ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam1 : lam ≤ 1) (hthresh : lam * γ * ε < 2 * (1 - γ) ^ 2 * (1 - lam * γ)) :
    contractionRate γ lam ε < 1 := by
  unfold contractionRate
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1lg : 0 < 1 - lam * γ := by nlinarith
  have hden : 0 < 2 * (1 - γ) * (1 - lam * γ) := by positivity
  rw [← sub_pos]
  have hid : 1 - (γ + lam * γ * ε / (2 * (1 - γ) * (1 - lam * γ))) =
      (2 * (1 - γ) ^ 2 * (1 - lam * γ) - lam * γ * ε) / (2 * (1 - γ) * (1 - lam * γ)) := by
    have hne : 2 * (1 - γ) * (1 - lam * γ) ≠ 0 := ne_of_gt hden
    rw [eq_div_iff hne, sub_mul, add_mul, div_mul_cancel₀ _ hne]
    ring
  rw [hid]
  exact div_pos (sub_pos.mpr hthresh) hden

lemma lyapunov_step_le {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ π : Policy S A) (Q : QTable S A) (hπ : IsGreedyPolicy Q π)
    {ε : ℝ} (hd : policyL1Dist μ π ≤ ε) :
    lyapunov M (naiveQStep M lam hlam0 hlam1 μ Q) ≤
      contractionRate M.γ lam ε * lyapunov M Q := by
  have ha := undershoot_step_le M lam hlam0 hlam1 μ Q
  have hb0 := negResidual_step_le M lam hlam0 hlam1 μ π Q hπ
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one
  have h1lg : 0 < 1 - lam * M.γ := sub_pos.mpr (lam_mul_gamma_lt_one M hlam1)
  have hlg0 : 0 ≤ lam * M.γ := lam_mul_gamma_nonneg M hlam0
  have hd_term : (lam * M.γ * policyL1Dist μ π / (2 * (1 - lam * M.γ))) * lyapunov M Q ≤
      (lam * M.γ * ε / (2 * (1 - lam * M.γ))) * lyapunov M Q := by
    apply mul_le_mul_of_nonneg_right _ (lyapunov_nonneg M Q)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hlg0) (by linarith)
  have hb : negResidual M (naiveQStep M lam hlam0 hlam1 μ Q) ≤
      (M.γ * (1 - lam) / (1 - lam * M.γ)) * negResidual M Q +
        (lam * M.γ * ε / (2 * (1 - lam * M.γ))) * lyapunov M Q := le_trans hb0 (by linarith)
  have hbdiv : negResidual M (naiveQStep M lam hlam0 hlam1 μ Q) / (1 - M.γ) ≤
      ((M.γ * (1 - lam) / (1 - lam * M.γ)) * negResidual M Q +
        (lam * M.γ * ε / (2 * (1 - lam * M.γ))) * lyapunov M Q) / (1 - M.γ) :=
    div_le_div_of_nonneg_right hb (le_of_lt h1γ)
  have hid : M.γ * undershoot M Q + (lam * M.γ / (1 - lam * M.γ)) * negResidual M Q +
      ((M.γ * (1 - lam) / (1 - lam * M.γ)) * negResidual M Q +
        (lam * M.γ * ε / (2 * (1 - lam * M.γ))) * lyapunov M Q) / (1 - M.γ) =
      contractionRate M.γ lam ε * lyapunov M Q := by
    have h1γ_ne : 1 - M.γ ≠ 0 := ne_of_gt h1γ
    have h1lg_ne : 1 - lam * M.γ ≠ 0 := ne_of_gt h1lg
    have hcoeff : lam * M.γ / (1 - lam * M.γ) +
        (M.γ * (1 - lam) / (1 - lam * M.γ)) / (1 - M.γ) = M.γ / (1 - M.γ) := by
      have hprod : (1 - M.γ) * (1 - lam * M.γ) ≠ 0 := mul_ne_zero h1γ_ne h1lg_ne
      apply mul_right_cancel₀ hprod
      have h1 : lam * M.γ / (1 - lam * M.γ) * ((1 - M.γ) * (1 - lam * M.γ)) =
          lam * M.γ * (1 - M.γ) := by
        rw [mul_left_comm, div_mul_cancel₀ _ h1lg_ne]
        ring
      have h2 : (M.γ * (1 - lam) / (1 - lam * M.γ)) / (1 - M.γ) * ((1 - M.γ) * (1 - lam * M.γ)) =
          M.γ * (1 - lam) := by
        rw [div_div, mul_comm (1 - lam * M.γ) (1 - M.γ), div_mul_cancel₀ _ hprod]
      have h3 : M.γ / (1 - M.γ) * ((1 - M.γ) * (1 - lam * M.γ)) = M.γ * (1 - lam * M.γ) := by
        rw [← mul_assoc, div_mul_cancel₀ _ h1γ_ne]
      rw [add_mul, h1, h2, h3]
      ring
    have hrate : (lam * M.γ * ε / (2 * (1 - lam * M.γ))) / (1 - M.γ) =
        lam * M.γ * ε / (2 * (1 - M.γ) * (1 - lam * M.γ)) := by
      rw [div_div]
      congr 1
      ring
    calc
      M.γ * undershoot M Q + (lam * M.γ / (1 - lam * M.γ)) * negResidual M Q +
          ((M.γ * (1 - lam) / (1 - lam * M.γ)) * negResidual M Q +
            (lam * M.γ * ε / (2 * (1 - lam * M.γ))) * lyapunov M Q) / (1 - M.γ)
          = M.γ * undershoot M Q +
            (lam * M.γ / (1 - lam * M.γ) + (M.γ * (1 - lam) / (1 - lam * M.γ)) / (1 - M.γ)) *
              negResidual M Q +
            ((lam * M.γ * ε / (2 * (1 - lam * M.γ))) / (1 - M.γ)) * lyapunov M Q := by ring
      _ = M.γ * undershoot M Q + (M.γ / (1 - M.γ)) * negResidual M Q +
            (lam * M.γ * ε / (2 * (1 - M.γ) * (1 - lam * M.γ))) * lyapunov M Q := by
          rw [hcoeff, hrate]
      _ = contractionRate M.γ lam ε * lyapunov M Q := by
          unfold contractionRate lyapunov
          ring
  calc
    lyapunov M (naiveQStep M lam hlam0 hlam1 μ Q)
        = undershoot M (naiveQStep M lam hlam0 hlam1 μ Q) +
          negResidual M (naiveQStep M lam hlam0 hlam1 μ Q) / (1 - M.γ) := rfl
    _ ≤ M.γ * undershoot M Q + (lam * M.γ / (1 - lam * M.γ)) * negResidual M Q +
        ((M.γ * (1 - lam) / (1 - lam * M.γ)) * negResidual M Q +
          (lam * M.γ * ε / (2 * (1 - lam * M.γ))) * lyapunov M Q) / (1 - M.γ) :=
        add_le_add ha hbdiv
    _ = contractionRate M.γ lam ε * lyapunov M Q := hid

theorem theorem1_stochastic_greedy {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (ε : ℝ) (hε0 : 0 ≤ ε)
    (hthresh : lam * M.γ * ε < 2 * (1 - M.γ) ^ 2 * (1 - lam * M.γ))
    (Q₀ : QTable S A) (π μ : ℕ → Policy S A)
    (hgreedy : ∀ k, IsGreedyPolicy (naiveQIter M lam hlam0 hlam1 Q₀ μ k) (π k))
    (hdist : (⨆ k : ℕ, policyL1Dist (μ k) (π k)) ≤ ε) :
    let θ := contractionRate M.γ lam ε
    let Q := naiveQIter M lam hlam0 hlam1 Q₀ μ
    (M.γ ≤ θ ∧ θ < 1) ∧
    (∀ k, lyapunov M (Q (k + 1)) ≤ θ * lyapunov M (Q k)) ∧
    (∀ k, ‖Q k - qStar M‖ ≤ θ ^ k * lyapunov M Q₀ ∧
      θ ^ k * lyapunov M Q₀ ≤ (2 / (1 - M.γ)) * θ ^ k * ‖Q₀ - qStar M‖) ∧
    Tendsto (fun k => ‖Q k - qStar M‖) atTop (nhds 0) ∧
    Tendsto Q atTop (nhds (qStar M)) := by
  intro θ Q
  have hθ_ge : M.γ ≤ θ := contractionRate_ge M.γ_pos M.γ_lt_one hlam0 hlam1 hε0
  have hθ_pos : 0 ≤ θ := le_trans (le_of_lt M.γ_pos) hθ_ge
  have hθ_lt : θ < 1 := contractionRate_lt_one M.γ_pos M.γ_lt_one hlam1 hthresh
  have hdk : ∀ k, policyL1Dist (μ k) (π k) ≤ ε := (iSup_policyL1Dist_le_iff μ π ε).mp hdist
  have hstep : ∀ k, lyapunov M (Q (k + 1)) ≤ θ * lyapunov M (Q k) := fun k =>
    lyapunov_step_le M lam hlam0 hlam1 (μ k) (π k) (Q k) (hgreedy k) (hdk k)
  have hVpow : ∀ k, lyapunov M (Q k) ≤ θ ^ k * lyapunov M Q₀ := by
    intro k
    induction k with
    | zero => simp [Q, naiveQIter]
    | succ k ih =>
      calc
        lyapunov M (Q (k + 1)) ≤ θ * lyapunov M (Q k) := hstep k
        _ ≤ θ * (θ ^ k * lyapunov M Q₀) := mul_le_mul_of_nonneg_left ih hθ_pos
        _ = θ ^ (k + 1) * lyapunov M Q₀ := by rw [pow_succ']; ring
  have hbound : ∀ k, ‖Q k - qStar M‖ ≤ θ ^ k * lyapunov M Q₀ ∧
      θ ^ k * lyapunov M Q₀ ≤ (2 / (1 - M.γ)) * θ ^ k * ‖Q₀ - qStar M‖ := by
    intro k
    refine ⟨le_trans (norm_sub_qStar_le_lyapunov M (Q k)) (hVpow k), ?_⟩
    have hV0 := lyapunov_le_norm M Q₀
    have hpow : 0 ≤ θ ^ k := pow_nonneg hθ_pos k
    have hmul : θ ^ k * lyapunov M Q₀ ≤ θ ^ k * ((2 / (1 - M.γ)) * ‖Q₀ - qStar M‖) :=
      mul_le_mul_of_nonneg_left hV0 hpow
    linarith
  have htend_norm : Tendsto (fun k => ‖Q k - qStar M‖) atTop (nhds 0) := by
    have hpow : Tendsto (fun k : ℕ => θ ^ k * lyapunov M Q₀) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos hθ_lt).mul_const (lyapunov M Q₀)
    exact squeeze_zero (fun k => norm_nonneg _) (fun k => (hbound k).1) hpow
  have htend_Q : Tendsto Q atTop (nhds (qStar M)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr htend_norm
  exact ⟨⟨hθ_ge, hθ_lt⟩, hstep, hbound, htend_norm, htend_Q⟩

theorem theorem1_det_greedy {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (ε : ℝ) (hε0 : 0 ≤ ε)
    (hthresh : lam * M.γ * ε < 2 * (1 - M.γ) ^ 2 * (1 - lam * M.γ))
    (Q₀ : QTable S A) (π : ℕ → ∀ s : S, A s) (μ : ℕ → Policy S A)
    (hgreedy : ∀ k, IsDetGreedy (naiveQIter M lam hlam0 hlam1 Q₀ μ k) (π k))
    (hdist : (⨆ k : ℕ, policyL1Dist (μ k) (detPolicy (π k))) ≤ ε) :
    let θ := contractionRate M.γ lam ε
    let Q := naiveQIter M lam hlam0 hlam1 Q₀ μ
    (M.γ ≤ θ ∧ θ < 1) ∧
    (∀ k, lyapunov M (Q (k + 1)) ≤ θ * lyapunov M (Q k)) ∧
    (∀ k, ‖Q k - qStar M‖ ≤ θ ^ k * lyapunov M Q₀ ∧
      θ ^ k * lyapunov M Q₀ ≤ (2 / (1 - M.γ)) * θ ^ k * ‖Q₀ - qStar M‖) ∧
    Tendsto (fun k => ‖Q k - qStar M‖) atTop (nhds 0) ∧
    Tendsto Q atTop (nhds (qStar M)) :=
  theorem1_stochastic_greedy M lam hlam0 hlam1 ε hε0 hthresh Q₀
    (fun k => detPolicy (π k)) μ (fun k => isGreedyPolicy_detPolicy (hgreedy k)) hdist

def explicitTol (γ lam : ℝ) : ℝ :=
  (1 - γ) ^ 2 * (1 - lam * γ) / γ

def uniformTol (γ : ℝ) : ℝ :=
  (1 - γ) ^ 3 / γ

lemma explicitTol_pos {γ lam : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam1 : lam ≤ 1) :
    0 < explicitTol γ lam := by
  unfold explicitTol
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1lg : 0 < 1 - lam * γ := by nlinarith
  positivity

lemma uniformTol_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < uniformTol γ := by
  unfold uniformTol
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  positivity

lemma uniformTol_le_explicitTol {γ lam : ℝ} (hγ0 : 0 < γ) (hlam1 : lam ≤ 1) :
    uniformTol γ ≤ explicitTol γ lam := by
  unfold uniformTol explicitTol
  apply div_le_div_of_nonneg_right _ (le_of_lt hγ0)
  have h1γ : 0 ≤ (1 - γ) ^ 2 := sq_nonneg _
  have hle : 1 - γ ≤ 1 - lam * γ := by nlinarith
  calc
    (1 - γ) ^ 3 = (1 - γ) ^ 2 * (1 - γ) := by ring
    _ ≤ (1 - γ) ^ 2 * (1 - lam * γ) := mul_le_mul_of_nonneg_left hle h1γ

lemma explicitTol_threshold {γ lam : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam1 : lam ≤ 1) :
    lam * γ * explicitTol γ lam < 2 * (1 - γ) ^ 2 * (1 - lam * γ) := by
  unfold explicitTol
  have hγne : γ ≠ 0 := ne_of_gt hγ0
  have hid : lam * γ * ((1 - γ) ^ 2 * (1 - lam * γ) / γ) = lam * (1 - γ) ^ 2 * (1 - lam * γ) := by
    field_simp
  rw [hid]
  have h1γ : 0 < (1 - γ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hγ1)
  have h1lg : 0 < 1 - lam * γ := by nlinarith
  have hpos : 0 < (1 - γ) ^ 2 * (1 - lam * γ) := mul_pos h1γ h1lg
  nlinarith

lemma contractionRate_explicitTol_le {γ lam : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam1 : lam ≤ 1) :
    contractionRate γ lam (explicitTol γ lam) ≤ (1 + γ) / 2 := by
  unfold contractionRate explicitTol
  have hγne : γ ≠ 0 := ne_of_gt hγ0
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1lg : 0 < 1 - lam * γ := by nlinarith
  have hden : 2 * (1 - γ) * (1 - lam * γ) ≠ 0 := ne_of_gt (by positivity)
  have hnum : lam * γ * ((1 - γ) ^ 2 * (1 - lam * γ) / γ) = lam * (1 - γ) ^ 2 * (1 - lam * γ) := by
    field_simp
  have hfrac : lam * γ * ((1 - γ) ^ 2 * (1 - lam * γ) / γ) / (2 * (1 - γ) * (1 - lam * γ)) =
      lam * (1 - γ) / 2 := by
    rw [hnum, div_eq_iff hden]
    ring
  rw [hfrac]
  nlinarith

theorem corollary1_explicit {γ lam : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (hMγ : M.γ = γ)
    (Q₀ : QTable S A) (π : ℕ → ∀ s : S, A s) (μ : ℕ → Policy S A)
    (hgreedy : ∀ k, IsDetGreedy (naiveQIter M lam hlam0 hlam1 Q₀ μ k) (π k))
    (hdist : (⨆ k : ℕ, policyL1Dist (μ k) (detPolicy (π k))) ≤ explicitTol γ lam) :
    let Q := naiveQIter M lam hlam0 hlam1 Q₀ μ
    (∀ k, ‖Q k - qStar M‖ ≤ (2 / (1 - γ)) * ((1 + γ) / 2) ^ k * ‖Q₀ - qStar M‖) ∧
    Tendsto (fun k => ‖Q k - qStar M‖) atTop (nhds 0) ∧
    Tendsto Q atTop (nhds (qStar M)) := by
  intro Q
  have hεpos : 0 < explicitTol γ lam := explicitTol_pos hγ0 hγ1 hlam1
  have hthresh : lam * M.γ * explicitTol γ lam < 2 * (1 - M.γ) ^ 2 * (1 - lam * M.γ) := by
    rw [hMγ]
    exact explicitTol_threshold hγ0 hγ1 hlam1
  have hthm := theorem1_det_greedy M lam hlam0 hlam1 (explicitTol γ lam)
    (le_of_lt hεpos) hthresh Q₀ π μ hgreedy hdist
  obtain ⟨⟨hθ_ge, _⟩, _, hbounds, htend_norm, htend_Q⟩ := hthm
  refine ⟨fun k => ?_, htend_norm, htend_Q⟩
  have hθ_le : contractionRate M.γ lam (explicitTol γ lam) ≤ (1 + γ) / 2 := by
    rw [hMγ]
    exact contractionRate_explicitTol_le hγ0 hγ1 hlam1
  have hθ_nonneg : 0 ≤ contractionRate M.γ lam (explicitTol γ lam) :=
    le_trans (le_of_lt M.γ_pos) hθ_ge
  have hpow_le : contractionRate M.γ lam (explicitTol γ lam) ^ k ≤ ((1 + γ) / 2) ^ k :=
    pow_le_pow_left₀ hθ_nonneg hθ_le k
  have h1 : ‖Q k - qStar M‖ ≤
      (2 / (1 - M.γ)) * contractionRate M.γ lam (explicitTol γ lam) ^ k * ‖Q₀ - qStar M‖ :=
    le_trans (hbounds k).1 (hbounds k).2
  have hcoef : 0 ≤ 2 / (1 - γ) := div_nonneg (by norm_num) (le_of_lt (sub_pos.mpr hγ1))
  have hstep : (2 / (1 - γ)) * contractionRate M.γ lam (explicitTol γ lam) ^ k * ‖Q₀ - qStar M‖ ≤
      (2 / (1 - γ)) * ((1 + γ) / 2) ^ k * ‖Q₀ - qStar M‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hcoef) (norm_nonneg _)
  rw [hMγ] at h1 hstep
  exact le_trans h1 hstep

theorem corollary1_uniform {γ lam : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {S : Type*} {A : S → Type*}
    [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (hMγ : M.γ = γ)
    (Q₀ : QTable S A) (π : ℕ → ∀ s : S, A s) (μ : ℕ → Policy S A)
    (hgreedy : ∀ k, IsDetGreedy (naiveQIter M lam hlam0 hlam1 Q₀ μ k) (π k))
    (hdist : (⨆ k : ℕ, policyL1Dist (μ k) (detPolicy (π k))) ≤ uniformTol γ) :
    let Q := naiveQIter M lam hlam0 hlam1 Q₀ μ
    (∀ k, ‖Q k - qStar M‖ ≤ (2 / (1 - γ)) * ((1 + γ) / 2) ^ k * ‖Q₀ - qStar M‖) ∧
    Tendsto (fun k => ‖Q k - qStar M‖) atTop (nhds 0) ∧
    Tendsto Q atTop (nhds (qStar M)) :=
  corollary1_explicit hγ0 hγ1 hlam0 hlam1 M hMγ Q₀ π μ hgreedy
    (le_trans hdist (uniformTol_le_explicitTol hγ0 hlam1))

end

end FrontierRL.NaiveQLambda440

namespace FrontierRL.NaiveQLambda440.Certificate

open Filter Topology

-- Target 1: Row-stochastic resolvent invertibility/bounds (Lemma 1), Bellman contraction and Q* (Lemma 2),
-- and exactness/uniqueness of the naive-Q(lambda) iteration.
def resolventAndBellman : Prop :=
  (∀ {X : Type*} [Fintype X] [Nonempty X] (v : X → ℝ),
    ‖v‖ = Finset.univ.sup' Finset.univ_nonempty (fun x : X => |v x|)) ∧
  (∀ {X : Type*} [Fintype X] [Nonempty X] (P : X → X → ℝ), IsRowStochastic P →
    (∀ (v : X → ℝ) (c C : ℝ), (∀ y, c ≤ v y) → (∀ y, v y ≤ C) →
      ∀ x, c ≤ matMulLin P v x ∧ matMulLin P v x ≤ C) ∧
    (∀ v : X → ℝ, ‖matMulLin P v‖ ≤ ‖v‖) ∧
    (∀ (α : ℝ), 0 ≤ α → α < 1 →
      Function.Bijective (resolventOp P α) ∧
      (∀ (z v : X → ℝ) (C : ℝ), resolventOp P α z = v → (∀ x, v x ≤ C) →
        ∀ x, z x ≤ C / (1 - α)) ∧
      (∀ (z v : X → ℝ) (c : ℝ), resolventOp P α z = v → (∀ x, c ≤ v x) →
        ∀ x, c / (1 - α) ≤ z x))) ∧
  (∀ {S : Type*} {A : S → Type*} [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
      (M : FiniteMDP S A),
    (∀ Q Q' : QTable S A, ‖bellmanOpt M Q - bellmanOpt M Q'‖ ≤ M.γ * ‖Q - Q'‖) ∧
    bellmanOpt M (qStar M) = qStar M ∧
    (∀ Q : QTable S A, bellmanOpt M Q = Q → Q = qStar M) ∧
    (∃ act : ∀ s : S, A s, IsDetGreedy (qStar M) act ∧
      bellmanEval M (detPolicy act) (qStar M) = qStar M) ∧
    (∀ (μ : Policy S A) (Q : QTable S A) (x : SA S A), bellmanEval M μ Q x ≤ bellmanOpt M Q x) ∧
    (∀ (Q : QTable S A) (π : Policy S A), IsGreedyPolicy Q π → bellmanEval M π Q = bellmanOpt M Q) ∧
    (∀ (Q Q' : QTable S A) (π : Policy S A), IsGreedyPolicy Q π →
      ∀ x, bellmanOpt M Q x - bellmanOpt M Q' x ≤ M.γ * policyOp M π (Q - Q') x) ∧
    (∀ (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (Q₀ : QTable S A) (μ : ℕ → Policy S A),
      (∀ k, resolventOp (policyKernel M (μ k)) (lam * M.γ)
        (naiveQIter M lam hlam0 hlam1 Q₀ μ (k + 1) - naiveQIter M lam hlam0 hlam1 Q₀ μ k) =
        bellmanOpt M (naiveQIter M lam hlam0 hlam1 Q₀ μ k) -
          naiveQIter M lam hlam0 hlam1 Q₀ μ k) ∧
      (∀ Q : ℕ → QTable S A, Q 0 = Q₀ →
        (∀ k, resolventOp (policyKernel M (μ k)) (lam * M.γ) (Q (k + 1) - Q k) =
          bellmanOpt M (Q k) - Q k) →
        Q = naiveQIter M lam hlam0 hlam1 Q₀ μ)))

theorem checkedResolventAndBellman : resolventAndBellman := by
  refine ⟨fun v => norm_eq_sup'_abs v,
    fun P hP => ⟨fun v c C hlo hhi x => rowStochastic_bounds hP hlo hhi x,
    fun v => rowStochastic_norm_le hP v,
    fun α hα0 hα1 => ⟨resolventOp_bijective hP hα0 hα1,
      fun z v C hz hv x => resolvent_le_const hP hα0 hα1 hz hv x,
      fun z v c hz hv x => resolvent_const_le hP hα0 hα1 hz hv x⟩⟩,
    fun M => ⟨bellmanOpt_norm_sub_le M, bellmanOpt_qStar M,
      fun _ hQ => qStar_unique M hQ, exists_optDetGreedy M,
      bellmanEval_le_bellmanOpt M,
      fun _ _ hπ => bellmanEval_eq_bellmanOpt_of_greedy M hπ,
      fun _ _ _ hπ x => bellmanOpt_sub_le M hπ x,
      fun lam hlam0 hlam1 Q₀ μ =>
        ⟨naiveQIter_step_spec M lam hlam0 hlam1 Q₀ μ,
         fun Q h0 hstep => naiveQIter_unique M lam hlam0 hlam1 Q₀ μ Q h0 hstep⟩⟩⟩

-- Target 2: Lyapunov comparison bounds (Lemma 3) and deterministic L1 mismatch identity.
def lyapunovComparison : Prop :=
  (∀ {S : Type*} {A : S → Type*} [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
      (M : FiniteMDP S A) (Q : QTable S A),
    (∀ x, Q x - qStar M x ≤ negResidual M Q / (1 - M.γ)) ∧
    ‖Q - qStar M‖ ≤ max (undershoot M Q) (negResidual M Q / (1 - M.γ)) ∧
    ‖Q - qStar M‖ ≤ lyapunov M Q ∧
    posResidual M Q ≤ undershoot M Q + (M.γ / (1 - M.γ)) * negResidual M Q ∧
    negResidual M Q + posResidual M Q ≤ lyapunov M Q ∧
    lyapunov M Q ≤ (2 / (1 - M.γ)) * ‖Q - qStar M‖) ∧
  (∀ {S : Type*} {A : S → Type*} [Fintype S] [Nonempty S] [∀ s, Fintype (A s)]
      (μ : Policy S A) (act : ∀ s : S, A s) (s : S),
    ∑ a : A s, |μ.prob s a - (detPolicy act).prob s a| = 2 * (1 - μ.prob s (act s))) ∧
  (∀ {S : Type*} {A : S → Type*} [Fintype S] [Nonempty S] [∀ s, Fintype (A s)]
      (μ π : ℕ → Policy S A) (ε : ℝ),
    (∀ k, 0 ≤ policyL1Dist (μ k) (π k) ∧ policyL1Dist (μ k) (π k) ≤ 2) ∧
    ((⨆ k : ℕ, policyL1Dist (μ k) (π k)) ≤ ε ↔ ∀ k : ℕ, policyL1Dist (μ k) (π k) ≤ ε))

theorem checkedLyapunovComparison : lyapunovComparison :=
  ⟨fun M Q => ⟨overshoot_le M Q, norm_sub_qStar_le_max M Q, norm_sub_qStar_le_lyapunov M Q,
      posResidual_le M Q, negResidual_add_posResidual_le_lyapunov M Q, lyapunov_le_norm M Q⟩,
   fun μ act s => sum_abs_sub_detPolicy μ act s,
   fun μ π ε => ⟨fun k => ⟨policyL1Dist_nonneg (μ k) (π k), policyL1Dist_le_two (μ k) (π k)⟩,
      iSup_policyL1Dist_le_iff μ π ε⟩⟩

-- Target 3: One-step undershoot bound (Lemma 4) and negative-residual bound (Lemma 5).
def oneStepBounds : Prop :=
  ∀ {S : Type*} {A : S → Type*} [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (M : FiniteMDP S A) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ : Policy S A) (Q : QTable S A),
    undershoot M (naiveQStep M lam hlam0 hlam1 μ Q) ≤
      M.γ * undershoot M Q + (lam * M.γ / (1 - lam * M.γ)) * negResidual M Q ∧
    (∀ π : Policy S A, IsGreedyPolicy Q π →
      negResidual M (naiveQStep M lam hlam0 hlam1 μ Q) ≤
        (M.γ * (1 - lam) / (1 - lam * M.γ)) * negResidual M Q +
          (lam * M.γ * policyL1Dist μ π / (2 * (1 - lam * M.γ))) * lyapunov M Q) ∧
    (∀ act : ∀ s : S, A s, IsDetGreedy Q act →
      negResidual M (naiveQStep M lam hlam0 hlam1 μ Q) ≤
        (M.γ * (1 - lam) / (1 - lam * M.γ)) * negResidual M Q +
          (lam * M.γ * policyL1Dist μ (detPolicy act) / (2 * (1 - lam * M.γ))) * lyapunov M Q)

theorem checkedOneStepBounds : oneStepBounds :=
  fun M lam hlam0 hlam1 μ Q =>
    ⟨undershoot_step_le M lam hlam0 hlam1 μ Q,
     fun π hπ => negResidual_step_le M lam hlam0 hlam1 μ π Q hπ,
     fun act hact => negResidual_step_le_det M lam hlam0 hlam1 μ act Q hact⟩

-- Target 4: Theorem 1 (geometric convergence under the full threshold for both deterministic and stochastic greedy policies).
def geometricConvergence : Prop :=
  (∀ {S : Type*} {A : S → Type*} [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
      (M : FiniteMDP S A) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
      (ε : ℝ), 0 ≤ ε → lam * M.γ * ε < 2 * (1 - M.γ) ^ 2 * (1 - lam * M.γ) →
      ∀ (Q₀ : QTable S A) (π : ℕ → ∀ s : S, A s) (μ : ℕ → Policy S A),
        (∀ k, IsDetGreedy (naiveQIter M lam hlam0 hlam1 Q₀ μ k) (π k)) →
        (⨆ k : ℕ, policyL1Dist (μ k) (detPolicy (π k))) ≤ ε →
        let θ := contractionRate M.γ lam ε
        let Q := naiveQIter M lam hlam0 hlam1 Q₀ μ
        (M.γ ≤ θ ∧ θ < 1) ∧
        (∀ k, lyapunov M (Q (k + 1)) ≤ θ * lyapunov M (Q k)) ∧
        (∀ k, ‖Q k - qStar M‖ ≤ θ ^ k * lyapunov M Q₀ ∧
          θ ^ k * lyapunov M Q₀ ≤ (2 / (1 - M.γ)) * θ ^ k * ‖Q₀ - qStar M‖) ∧
        Tendsto (fun k => ‖Q k - qStar M‖) atTop (nhds 0) ∧
        Tendsto Q atTop (nhds (qStar M))) ∧
  (∀ {S : Type*} {A : S → Type*} [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
      (M : FiniteMDP S A) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
      (ε : ℝ), 0 ≤ ε → lam * M.γ * ε < 2 * (1 - M.γ) ^ 2 * (1 - lam * M.γ) →
      ∀ (Q₀ : QTable S A) (π μ : ℕ → Policy S A),
        (∀ k, IsGreedyPolicy (naiveQIter M lam hlam0 hlam1 Q₀ μ k) (π k)) →
        (⨆ k : ℕ, policyL1Dist (μ k) (π k)) ≤ ε →
        let θ := contractionRate M.γ lam ε
        let Q := naiveQIter M lam hlam0 hlam1 Q₀ μ
        (M.γ ≤ θ ∧ θ < 1) ∧
        (∀ k, lyapunov M (Q (k + 1)) ≤ θ * lyapunov M (Q k)) ∧
        (∀ k, ‖Q k - qStar M‖ ≤ θ ^ k * lyapunov M Q₀ ∧
          θ ^ k * lyapunov M Q₀ ≤ (2 / (1 - M.γ)) * θ ^ k * ‖Q₀ - qStar M‖) ∧
        Tendsto (fun k => ‖Q k - qStar M‖) atTop (nhds 0) ∧
        Tendsto Q atTop (nhds (qStar M)))

theorem checkedGeometricConvergence : geometricConvergence :=
  ⟨fun M lam hlam0 hlam1 ε hε0 hthresh Q₀ π μ hgreedy hdist =>
      theorem1_det_greedy M lam hlam0 hlam1 ε hε0 hthresh Q₀ π μ hgreedy hdist,
   fun M lam hlam0 hlam1 ε hε0 hthresh Q₀ π μ hgreedy hdist =>
      theorem1_stochastic_greedy M lam hlam0 hlam1 ε hε0 hthresh Q₀ π μ hgreedy hdist⟩

-- Target 5: Corollary 1 (explicit and lambda-uniform tolerances + verbatim FRL-440 affirmative resolution).
def affirmativeResolution : Prop :=
  (∀ (γ lam : ℝ), 0 < γ → γ < 1 → (hlam0 : 0 ≤ lam) → (hlam1 : lam ≤ 1) →
    0 < explicitTol γ lam ∧ 0 < uniformTol γ ∧ uniformTol γ ≤ explicitTol γ lam ∧
    contractionRate γ lam (explicitTol γ lam) ≤ (1 + γ) / 2 ∧
    (∀ {S : Type*} {A : S → Type*} [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
        (M : FiniteMDP S A), M.γ = γ →
        ∀ (Q₀ : QTable S A) (π : ℕ → ∀ s : S, A s) (μ : ℕ → Policy S A),
          (∀ k, IsDetGreedy (naiveQIter M lam hlam0 hlam1 Q₀ μ k) (π k)) →
          (⨆ k : ℕ, policyL1Dist (μ k) (detPolicy (π k))) ≤ explicitTol γ lam →
          let Q := naiveQIter M lam hlam0 hlam1 Q₀ μ
          (∀ k, ‖Q k - qStar M‖ ≤ (2 / (1 - γ)) * ((1 + γ) / 2) ^ k * ‖Q₀ - qStar M‖) ∧
          Tendsto (fun k => ‖Q k - qStar M‖) atTop (nhds 0) ∧
          Tendsto Q atTop (nhds (qStar M)))) ∧
  (∀ (γ : ℝ), 0 < γ → γ < 1 →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
        {S : Type*} {A : S → Type*} [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
        (M : FiniteMDP S A), M.γ = γ →
        ∀ (Q₀ : QTable S A) (π : ℕ → ∀ s : S, A s) (μ : ℕ → Policy S A),
          (∀ k, IsDetGreedy (naiveQIter M lam hlam0 hlam1 Q₀ μ k) (π k)) →
          (⨆ k : ℕ, policyL1Dist (μ k) (detPolicy (π k))) ≤ ε →
          let Q := naiveQIter M lam hlam0 hlam1 Q₀ μ
          (∀ k, ‖Q k - qStar M‖ ≤ (2 / (1 - γ)) * ((1 + γ) / 2) ^ k * ‖Q₀ - qStar M‖) ∧
          Tendsto (fun k => ‖Q k - qStar M‖) atTop (nhds 0) ∧
          Tendsto Q atTop (nhds (qStar M))) ∧
  (∀ (γ : ℝ), 0 < γ → γ < 1 →
    ∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ {S : Type*} {A : S → Type*} [Fintype S] [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
          (M : FiniteMDP S A), M.γ = γ →
          ∀ (Q : ℕ → QTable S A) (π : ℕ → ∀ s : S, A s) (μ : ℕ → Policy S A),
            (∀ k, resolventOp (policyKernel M (μ k)) (lam * M.γ) (Q (k + 1) - Q k) =
              bellmanOpt M (Q k) - Q k) →
            (∀ k, IsDetGreedy (Q k) (π k)) →
            (⨆ k : ℕ, policyL1Dist (μ k) (detPolicy (π k))) ≤ ε →
            (∀ k, ‖Q k - qStar M‖ ≤ (2 / (1 - γ)) * ((1 + γ) / 2) ^ k * ‖Q 0 - qStar M‖) ∧
            Tendsto (fun k => ‖Q k - qStar M‖) atTop (nhds 0) ∧
            Tendsto Q atTop (nhds (qStar M)))

theorem checkedAffirmativeResolution : affirmativeResolution := by
  refine ⟨fun γ lam hγ0 hγ1 hlam0 hlam1 =>
      ⟨explicitTol_pos hγ0 hγ1 hlam1, uniformTol_pos hγ0 hγ1,
       uniformTol_le_explicitTol hγ0 hlam1,
       contractionRate_explicitTol_le hγ0 hγ1 hlam1,
       fun M hMγ Q₀ π μ hgreedy hdist =>
         corollary1_explicit hγ0 hγ1 hlam0 hlam1 M hMγ Q₀ π μ hgreedy hdist⟩,
    fun γ hγ0 hγ1 =>
      ⟨uniformTol γ, uniformTol_pos hγ0 hγ1,
       fun lam hlam0 hlam1 {_S} {_A} _ _ _ _ M hMγ Q₀ π μ hgreedy hdist =>
         corollary1_uniform hγ0 hγ1 hlam0 hlam1 M hMγ Q₀ π μ hgreedy hdist⟩,
    fun γ hγ0 hγ1 lam hlam0 hlam1 =>
      ⟨explicitTol γ lam, explicitTol_pos hγ0 hγ1 hlam1,
       fun M hMγ Q π μ hstep hgreedy hdist => by
         have hQeq : Q = naiveQIter M lam hlam0 hlam1 (Q 0) μ :=
           naiveQIter_unique M lam hlam0 hlam1 (Q 0) μ Q rfl hstep
         rw [hQeq] at hgreedy ⊢
         exact corollary1_explicit hγ0 hγ1 hlam0 hlam1 M hMγ (Q 0) π μ hgreedy hdist⟩⟩

end FrontierRL.NaiveQLambda440.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.NaiveQLambda440.Certificate.resolventAndBellman := FrontierRL.NaiveQLambda440.Certificate.checkedResolventAndBellman
#print axioms FrontierRL.NaiveQLambda440.Certificate.checkedResolventAndBellman
example : FrontierRL.NaiveQLambda440.Certificate.lyapunovComparison := FrontierRL.NaiveQLambda440.Certificate.checkedLyapunovComparison
#print axioms FrontierRL.NaiveQLambda440.Certificate.checkedLyapunovComparison
example : FrontierRL.NaiveQLambda440.Certificate.oneStepBounds := FrontierRL.NaiveQLambda440.Certificate.checkedOneStepBounds
#print axioms FrontierRL.NaiveQLambda440.Certificate.checkedOneStepBounds
example : FrontierRL.NaiveQLambda440.Certificate.geometricConvergence := FrontierRL.NaiveQLambda440.Certificate.checkedGeometricConvergence
#print axioms FrontierRL.NaiveQLambda440.Certificate.checkedGeometricConvergence
example : FrontierRL.NaiveQLambda440.Certificate.affirmativeResolution := FrontierRL.NaiveQLambda440.Certificate.checkedAffirmativeResolution
#print axioms FrontierRL.NaiveQLambda440.Certificate.checkedAffirmativeResolution

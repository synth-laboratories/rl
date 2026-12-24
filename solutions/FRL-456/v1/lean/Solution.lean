import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.BellmanQueries456

open Finset Classical

noncomputable section

-- Section 1: Finite Discounted MDPs, Bellman Operator, Contraction, and Adaptive Algorithms

def inner {S : ℕ} (μ v : Fin S → ℝ) : ℝ :=
  ∑ s : Fin S, μ s * v s

def IsProbDist {S : ℕ} (μ : Fin S → ℝ) : Prop :=
  (∀ s : Fin S, 0 ≤ μ s) ∧ ∑ s : Fin S, μ s = 1

def SupportedOn {S : ℕ} (μ : Fin S → ℝ) (B : Set (Fin S)) : Prop :=
  ∀ s : Fin S, s ∉ B → μ s = 0

def pointMass {S : ℕ} (s : Fin S) : Fin S → ℝ :=
  fun s' => if s' = s then 1 else 0

def supNorm {S : ℕ} (v : Fin S → ℝ) : ℝ :=
  if hS : 0 < S then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hS⟩⟩) (fun s => |v s|)
  else 0

lemma inner_add_left {S : ℕ} (μ₁ μ₂ v : Fin S → ℝ) :
    inner (fun s => μ₁ s + μ₂ s) v = inner μ₁ v + inner μ₂ v := by
  simp only [inner, add_mul, Finset.sum_add_distrib]

lemma inner_smul_left {S : ℕ} (c : ℝ) (μ v : Fin S → ℝ) :
    inner (fun s => c * μ s) v = c * inner μ v := by
  simp only [inner, mul_assoc, ← Finset.mul_sum]

lemma inner_pointMass {S : ℕ} (s : Fin S) (v : Fin S → ℝ) :
    inner (pointMass s) v = v s := by
  simp [inner, pointMass]

lemma isProbDist_pointMass {S : ℕ} (s : Fin S) : IsProbDist (pointMass s) := by
  refine ⟨fun s' => ?_, ?_⟩
  · by_cases h : s' = s <;> simp [pointMass, h]
  · simp [pointMass]

lemma supportedOn_nonempty {S : ℕ} {μ : Fin S → ℝ} {B : Set (Fin S)}
    (hμ : IsProbDist μ) (hsupp : SupportedOn μ B) : B.Nonempty := by
  by_contra hB
  rw [Set.not_nonempty_iff_eq_empty] at hB
  have hzero : ∑ s : Fin S, μ s = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    exact hsupp s (by simp [hB])
  linarith [hμ.2]

lemma inner_eq_const_of_supportedOn {S : ℕ} {μ v : Fin S → ℝ} {B : Set (Fin S)} {c : ℝ}
    (hμ : IsProbDist μ) (hsupp : SupportedOn μ B) (hv : ∀ s ∈ B, v s = c) :
    inner μ v = c := by
  have hterm : ∀ s : Fin S, μ s * v s = μ s * c := by
    intro s
    by_cases hs : s ∈ B
    · rw [hv s hs]
    · rw [hsupp s hs, zero_mul, zero_mul]
  calc
    inner μ v = ∑ s : Fin S, μ s * c := Finset.sum_congr rfl (fun s _ => hterm s)
    _ = (∑ s : Fin S, μ s) * c := by rw [← Finset.sum_mul]
    _ = c := by rw [hμ.2, one_mul]

lemma abs_le_supNorm {S : ℕ} (v : Fin S → ℝ) (s : Fin S) : |v s| ≤ supNorm v := by
  have hS : 0 < S := Nat.lt_of_le_of_lt (Nat.zero_le s.1) s.2
  simp only [supNorm, hS, ↓reduceDIte]
  exact Finset.le_sup' (f := fun x : Fin S => |v x|) (Finset.mem_univ s)

lemma supNorm_nonneg {S : ℕ} (v : Fin S → ℝ) : 0 ≤ supNorm v := by
  by_cases hS : 0 < S
  · exact le_trans (abs_nonneg (v ⟨0, hS⟩)) (abs_le_supNorm v ⟨0, hS⟩)
  · simp [supNorm, hS]

lemma supNorm_le {S : ℕ} {v : Fin S → ℝ} {C : ℝ} (hC : 0 ≤ C) (hv : ∀ s : Fin S, |v s| ≤ C) :
    supNorm v ≤ C := by
  by_cases hS : 0 < S
  · simp only [supNorm, hS, ↓reduceDIte]
    exact Finset.sup'_le _ _ (fun s _ => hv s)
  · simp [supNorm, hS, hC]

lemma supNorm_eq_norm {S : ℕ} (v : Fin S → ℝ) : supNorm v = ‖v‖ := by
  apply le_antisymm
  · exact supNorm_le (norm_nonneg v) (fun s => by simpa [Real.norm_eq_abs] using norm_le_pi_norm v s)
  · exact (pi_norm_le_iff_of_nonneg (supNorm_nonneg v)).mpr (fun s => by
      simpa [Real.norm_eq_abs] using abs_le_supNorm v s)

lemma supNorm_sub_comm {S : ℕ} (u v : Fin S → ℝ) : supNorm (u - v) = supNorm (v - u) := by
  rw [supNorm_eq_norm, supNorm_eq_norm, norm_sub_rev]

-- Finite discounted MDP with rewards in [0, 1] and stochastic transition rows.
structure MDP (S A : ℕ) where
  r : Fin S → Fin A → ℝ
  hr : ∀ s a, 0 ≤ r s a ∧ r s a ≤ 1
  P : Fin S → Fin A → Fin S → ℝ
  hP_nonneg : ∀ s a s', 0 ≤ P s a s'
  hP_sum : ∀ s a, ∑ s', P s a s' = 1

-- Exact full-vector Bellman optimality operator T_gamma(v)(s) = max_a [r(s,a) + gamma * <P_{s,a}, v>].
def bellmanOp {S A : ℕ} (hA : 0 < A) (M : MDP S A) (γ : ℝ) (v : Fin S → ℝ) : Fin S → ℝ :=
  fun s =>
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩)
      (fun a => M.r s a + γ * inner (M.P s a) v)

lemma le_bellmanOp {S A : ℕ} (hA : 0 < A) (M : MDP S A) (γ : ℝ) (v : Fin S → ℝ)
    (s : Fin S) (a : Fin A) :
    M.r s a + γ * inner (M.P s a) v ≤ bellmanOp hA M γ v s :=
  Finset.le_sup' (f := fun a' : Fin A => M.r s a' + γ * inner (M.P s a') v) (Finset.mem_univ a)

lemma bellmanOp_exists_max {S A : ℕ} (hA : 0 < A) (M : MDP S A) (γ : ℝ) (v : Fin S → ℝ)
    (s : Fin S) :
    ∃ a : Fin A, bellmanOp hA M γ v s = M.r s a + γ * inner (M.P s a) v := by
  rcases Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩)
      (fun a : Fin A => M.r s a + γ * inner (M.P s a) v) with ⟨a, _, ha⟩
  exact ⟨a, ha⟩

lemma bellmanOp_of_action_indep {S A : ℕ} (hA : 0 < A) (M : MDP S A) (γ : ℝ) (v : Fin S → ℝ)
    (s : Fin S) {r0 : ℝ} {P0 : Fin S → ℝ} (hr : ∀ a, M.r s a = r0) (hP : ∀ a, M.P s a = P0) :
    bellmanOp hA M γ v s = r0 + γ * inner P0 v := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun a _ => by rw [hr a, hP a])
  · have h := le_bellmanOp hA M γ v s ⟨0, hA⟩
    rwa [hr ⟨0, hA⟩, hP ⟨0, hA⟩] at h

-- Proposition 1.2: gamma-contraction in sup-norm and unique fixed point V*_gamma.
lemma bellmanOp_contraction {S A : ℕ} (hA : 0 < A) (M : MDP S A) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (u v : Fin S → ℝ) :
    supNorm (bellmanOp hA M γ u - bellmanOp hA M γ v) ≤ γ * supNorm (u - v) := by
  have hpoint : ∀ x y : Fin S → ℝ, ∀ s : Fin S,
      bellmanOp hA M γ x s - bellmanOp hA M γ y s ≤ γ * supNorm (x - y) := by
    intro x y s
    rcases bellmanOp_exists_max hA M γ x s with ⟨a, ha⟩
    have hy := le_bellmanOp hA M γ y s a
    have hdiff : inner (M.P s a) x - inner (M.P s a) y ≤ supNorm (x - y) := by
      calc
        inner (M.P s a) x - inner (M.P s a) y
            = ∑ s' : Fin S, M.P s a s' * (x s' - y s') := by
              simp only [inner, ← Finset.sum_sub_distrib, mul_sub]
        _ ≤ ∑ s' : Fin S, M.P s a s' * supNorm (x - y) := by
              apply Finset.sum_le_sum
              intro s' _
              apply mul_le_mul_of_nonneg_left _ (M.hP_nonneg s a s')
              exact le_trans (le_abs_self _) (abs_le_supNorm (x - y) s')
        _ = (∑ s' : Fin S, M.P s a s') * supNorm (x - y) := by rw [← Finset.sum_mul]
        _ = supNorm (x - y) := by rw [M.hP_sum s a, one_mul]
    have hmul := mul_le_mul_of_nonneg_left hdiff hγ0
    linarith
  apply supNorm_le (mul_nonneg hγ0 (supNorm_nonneg (u - v)))
  intro s
  rw [Pi.sub_apply, abs_le]
  constructor
  · have hvu := hpoint v u s
    rw [supNorm_sub_comm v u] at hvu
    linarith
  · exact hpoint u v s

lemma bellmanOp_contractingWith {S A : ℕ} (hA : 0 < A) (M : MDP S A)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ContractingWith ⟨γ, hγ0⟩ (bellmanOp hA M γ) := by
  refine ⟨?_, ?_⟩
  · exact NNReal.coe_lt_coe.mp hγ1
  · rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    rw [dist_eq_norm, dist_eq_norm, ← supNorm_eq_norm, ← supNorm_eq_norm]
    exact bellmanOp_contraction hA M hγ0 u v

def optValue {S A : ℕ} (hA : 0 < A) (M : MDP S A) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Fin S → ℝ :=
  (bellmanOp_contractingWith hA M hγ0 hγ1).fixedPoint (bellmanOp hA M γ)

lemma bellmanOp_optValue {S A : ℕ} (hA : 0 < A) (M : MDP S A)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    bellmanOp hA M γ (optValue hA M γ hγ0 hγ1) = optValue hA M γ hγ0 hγ1 :=
  (bellmanOp_contractingWith hA M hγ0 hγ1).fixedPoint_isFixedPt

lemma optValue_unique {S A : ℕ} (hA : 0 < A) (M : MDP S A)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {V : Fin S → ℝ}
    (hV : bellmanOp hA M γ V = V) :
    V = optValue hA M γ hγ0 hγ1 :=
  (bellmanOp_contractingWith hA M hγ0 hγ1).fixedPoint_unique hV

lemma existsUnique_bellmanOp_fixedPoint {S A : ℕ} (hA : 0 < A) (M : MDP S A)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃! V : Fin S → ℝ, bellmanOp hA M γ V = V :=
  ⟨optValue hA M γ hγ0 hγ1, bellmanOp_optValue hA M hγ0 hγ1,
    fun _ hV => optValue_unique hA M hγ0 hγ1 hV⟩

lemma mul_supNorm_sub_optValue_le {S A : ℕ} (hA : 0 < A) (M : MDP S A)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (u : Fin S → ℝ) :
    (1 - γ) * supNorm (u - optValue hA M γ hγ0 hγ1) ≤
      supNorm (bellmanOp hA M γ u - u) := by
  set V := optValue hA M γ hγ0 hγ1
  set T := bellmanOp hA M γ
  have hTV : T V = V := bellmanOp_optValue hA M hγ0 hγ1
  have htri : supNorm (u - V) ≤ supNorm (u - T u) + supNorm (T u - T V) := by
    rw [supNorm_eq_norm, supNorm_eq_norm, supNorm_eq_norm, hTV]
    have hEq : u - V = (u - T u) + (T u - V) := by abel
    rw [hEq]
    exact norm_add_le (u - T u) (T u - V)
  have hcon : supNorm (T u - T V) ≤ γ * supNorm (u - V) :=
    bellmanOp_contraction hA M hγ0 u V
  rw [supNorm_sub_comm u (T u)] at htri
  linarith

-- Definition 1.3: Deterministic adaptive k-query black-box algorithms with early stopping.
-- Sum.inl u means Stop and return u; Sum.inr v means Query the oracle at v.
structure DetAlg (k S : ℕ) where
  decide : (t : Fin k) → (Fin t → Fin S → ℝ) → Sum (Fin S → ℝ) (Fin S → ℝ)
  finish : (Fin k → Fin S → ℝ) → Fin S → ℝ

abbrev UniformDetAlg := (k S A : ℕ) → DetAlg k S

inductive ExecState (S : ℕ) (t : ℕ)
  | halted (u : Fin S → ℝ)
  | active (hist : Fin t → Fin S → ℝ)

def execOutput {k S : ℕ} (alg : DetAlg k S) : ExecState S k → Fin S → ℝ
  | .halted u => u
  | .active h => alg.finish h

def execStep {k S : ℕ} (alg : DetAlg k S) (T : (Fin S → ℝ) → (Fin S → ℝ))
    (t : ℕ) (hlt : t < k) : ExecState S t → ExecState S (t + 1)
  | .halted u => .halted u
  | .active h =>
      match alg.decide ⟨t, hlt⟩ h with
      | .inl u => .halted u
      | .inr v => .active (Fin.snoc h (T v))

def execAt {k S : ℕ} (alg : DetAlg k S) (T : (Fin S → ℝ) → (Fin S → ℝ)) :
    (t : ℕ) → t ≤ k → ExecState S t
  | 0, _ => .active Fin.elim0
  | t + 1, ht => execStep alg T t ht (execAt alg T t (Nat.le_of_succ_le ht))

def runAlg {k S : ℕ} (alg : DetAlg k S) (T : (Fin S → ℝ) → (Fin S → ℝ)) : Fin S → ℝ :=
  execOutput alg (execAt alg T k le_rfl)

-- Stateful resisting oracle interface and interactive execution transcript.
structure ResistingOracle (k S : ℕ) (σ : ℕ → Type*) where
  init : σ 0
  step : (t : Fin k) → σ t.1 → (Fin S → ℝ) → σ (t.1 + 1) × (Fin S → ℝ)

structure InterState (S : ℕ) (σ : ℕ → Type*) (t : ℕ) where
  exec : ExecState S t
  ostate : σ t
  stopStep : ℕ
  stopStep_le : stopStep ≤ t
  halted_iff : stopStep < t ↔ ∃ u, exec = ExecState.halted u
  queries : Fin t → Fin S → ℝ
  responses : Fin t → Fin S → ℝ

def interInit {k S : ℕ} {σ : ℕ → Type*} (O : ResistingOracle k S σ) : InterState S σ 0 where
  exec := .active Fin.elim0
  ostate := O.init
  stopStep := 0
  stopStep_le := le_rfl
  halted_iff := by simp
  queries := Fin.elim0
  responses := Fin.elim0

def interStep {k S : ℕ} {σ : ℕ → Type*} (alg : DetAlg k S) (O : ResistingOracle k S σ)
    (t : ℕ) (hlt : t < k) (st : InterState S σ t) : InterState S σ (t + 1) :=
  match st.exec with
  | .halted u =>
      let res := O.step ⟨t, hlt⟩ st.ostate 0
      { exec := .halted u
        ostate := res.1
        stopStep := st.stopStep
        stopStep_le := Nat.le_succ_of_le st.stopStep_le
        halted_iff := by
          constructor
          · intro _; exact ⟨u, rfl⟩
          · intro _; exact Nat.lt_succ_of_le st.stopStep_le
        queries := Fin.snoc st.queries 0
        responses := Fin.snoc st.responses res.2 }
  | .active h =>
      match alg.decide ⟨t, hlt⟩ h with
      | .inl u =>
          let res := O.step ⟨t, hlt⟩ st.ostate 0
          { exec := .halted u
            ostate := res.1
            stopStep := t
            stopStep_le := Nat.le_succ t
            halted_iff := by
              constructor
              · intro _; exact ⟨u, rfl⟩
              · intro _; exact Nat.lt_succ_self t
            queries := Fin.snoc st.queries 0
            responses := Fin.snoc st.responses res.2 }
      | .inr v =>
          let res := O.step ⟨t, hlt⟩ st.ostate v
          { exec := .active (Fin.snoc h res.2)
            ostate := res.1
            stopStep := t + 1
            stopStep_le := le_rfl
            halted_iff := by simp
            queries := Fin.snoc st.queries v
            responses := Fin.snoc st.responses res.2 }

def interAt {k S : ℕ} {σ : ℕ → Type*} (alg : DetAlg k S) (O : ResistingOracle k S σ) :
    (t : ℕ) → t ≤ k → InterState S σ t
  | 0, _ => interInit O
  | t + 1, ht => interStep alg O t ht (interAt alg O t (Nat.le_of_succ_le ht))

def interRun {k S : ℕ} {σ : ℕ → Type*} (alg : DetAlg k S) (O : ResistingOracle k S σ) :
    InterState S σ k :=
  interAt alg O k le_rfl

def interOutput {k S : ℕ} {σ : ℕ → Type*} (alg : DetAlg k S) (O : ResistingOracle k S σ) :
    Fin S → ℝ :=
  execOutput alg (interRun alg O).exec

-- Lemma 1.4 (Indistinguishability): any operator agreeing with the oracle on all queries made
-- before halting produces the exact same execution state and output vector.
lemma execAt_eq_interAt {k S : ℕ} {σ : ℕ → Type*} (alg : DetAlg k S)
    (O : ResistingOracle k S σ) (T : (Fin S → ℝ) → (Fin S → ℝ)) :
    ∀ (t : ℕ) (ht : t ≤ k),
      (∀ τ : Fin t, τ.1 < (interAt alg O t ht).stopStep →
        T ((interAt alg O t ht).queries τ) = (interAt alg O t ht).responses τ) →
      execAt alg T t ht = (interAt alg O t ht).exec
  | 0, _, _ => rfl
  | t + 1, ht, hagree => by
      have ht' : t ≤ k := Nat.le_of_succ_le ht
      set st := interAt alg O t ht'
      have hrec : interAt alg O (t + 1) ht = interStep alg O t ht st := rfl
      rw [hrec] at hagree ⊢
      rw [execAt]
      dsimp only [interStep] at hagree ⊢
      cases hex : st.exec with
      | halted u =>
          have hagree_prev : ∀ τ : Fin t, τ.1 < st.stopStep →
              T (st.queries τ) = st.responses τ := by
            intro τ hτ
            have h1 := hagree τ.castSucc (by simpa [hex] using hτ)
            simpa [hex, Fin.snoc_castSucc] using h1
          have ih := execAt_eq_interAt alg O T t ht' hagree_prev
          rw [ih, hex]
          rfl
      | active h =>
          have hstop_eq : st.stopStep = t := by
            have hnot : ¬ st.stopStep < t := by
              intro hlt
              rcases st.halted_iff.mp hlt with ⟨u, hu⟩
              rw [hex] at hu
              cases hu
            exact Nat.le_antisymm st.stopStep_le (Nat.not_lt.mp hnot)
          cases hdec : alg.decide ⟨t, ht⟩ h with
          | inl u =>
              have hagree_prev : ∀ τ : Fin t, τ.1 < st.stopStep →
                  T (st.queries τ) = st.responses τ := by
                intro τ hτ
                rw [hstop_eq] at hτ
                have h1 := hagree τ.castSucc (by simp [hex, hdec, hτ])
                simpa [hex, hdec, Fin.snoc_castSucc] using h1
              have ih := execAt_eq_interAt alg O T t ht' hagree_prev
              rw [ih, hex]
              simp [execStep, hdec]
          | inr v =>
              have hagree_prev : ∀ τ : Fin t, τ.1 < st.stopStep →
                  T (st.queries τ) = st.responses τ := by
                intro τ hτ
                have hlt1 : τ.1 < t + 1 := Nat.lt_succ_of_lt τ.2
                have h1 := hagree τ.castSucc (by simpa [hex, hdec] using hlt1)
                simpa [hex, hdec, Fin.snoc_castSucc] using h1
              have ih := execAt_eq_interAt alg O T t ht' hagree_prev
              have hlast := hagree (Fin.last t) (by simp [hex, hdec])
              have hTv : T v = (O.step ⟨t, ht⟩ st.ostate v).2 := by
                simpa [hex, hdec, Fin.snoc_last] using hlast
              rw [ih, hex]
              simp [execStep, hdec, hTv]

theorem indistinguishability {k S : ℕ} {σ : ℕ → Type*} (alg : DetAlg k S)
    (O : ResistingOracle k S σ) (T : (Fin S → ℝ) → (Fin S → ℝ))
    (hagree : ∀ τ : Fin k, τ.1 < (interRun alg O).stopStep →
      T ((interRun alg O).queries τ) = (interRun alg O).responses τ) :
    runAlg alg T = interOutput alg O := by
  unfold runAlg interOutput
  rw [execAt_eq_interAt alg O T k le_rfl hagree]
  rfl

-- Section 2: One-Step Halving and Matching Lemma (Lemma 2.1)

-- Elementary existence of a sorting permutation on Fin n -> R by selection induction.
lemma exists_sorting_perm : ∀ {n : ℕ} (h : Fin n → ℝ),
    ∃ π : Equiv.Perm (Fin n), Monotone (h ∘ π)
  | 0, _ => ⟨Equiv.refl _, fun a _ _ => Fin.elim0 a⟩
  | n + 1, h => by
      rcases Finset.exists_min_image (Finset.univ : Finset (Fin (n + 1))) h Finset.univ_nonempty with
        ⟨imin, _, hmin⟩
      let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 imin
      rcases exists_sorting_perm (fun j : Fin n => h (σ j.succ)) with ⟨τ, hτ⟩
      let lift : Equiv.Perm (Fin (n + 1)) :=
        { toFun := Fin.cases 0 (fun j => (τ j).succ)
          invFun := Fin.cases 0 (fun j => (τ.symm j).succ)
          left_inv := by
            intro x
            refine Fin.cases ?_ ?_ x
            · simp
            · intro j; simp
          right_inv := by
            intro x
            refine Fin.cases ?_ ?_ x
            · simp
            · intro j; simp }
      refine ⟨lift.trans σ, ?_⟩
      intro a b
      refine Fin.cases ?_ ?_ a
      · intro _
        simp only [Function.comp_apply, Equiv.trans_apply, lift, Equiv.coe_fn_mk,
          Fin.cases_zero, σ, Equiv.swap_apply_left]
        exact hmin _ (Finset.mem_univ _)
      · intro a'
        refine Fin.cases ?_ ?_ b
        · intro hab
          exact absurd hab (by exact Nat.not_succ_le_zero a'.1)
        · intro b' hab
          have hab' : a' ≤ b' := Fin.succ_le_succ_iff.mp hab
          simpa [Function.comp_apply, lift] using hτ hab'

structure HalvingResult (S m : ℕ) (G : Fin (2 * m) → Set (Fin S))
    (ν : Fin (2 * m) → Fin S → ℝ) (v : Fin S → ℝ) where
  c : ℝ
  G' : Fin m → Set (Fin S)
  ν' : Fin m → Fin S → ℝ
  G'_disj : Pairwise (fun i j => Disjoint (G' i) (G' j))
  union_eq : (⋃ j : Fin m, G' j) = (⋃ i : Fin (2 * m), G i)
  hν' : ∀ j : Fin m, IsProbDist (ν' j) ∧ SupportedOn (ν' j) (G' j)
  match_v : ∀ j : Fin m, inner (ν' j) v = c
  preserve : ∀ (w : Fin S → ℝ) (c' : ℝ),
    (∀ i : Fin (2 * m), inner (ν i) w = c') → ∀ j : Fin m, inner (ν' j) w = c'

-- Constructive one-step halving and matching via sorting permutation, median, and convex pairing.
def halvingStep {S m : ℕ} (hm : 1 ≤ m)
    (G : Fin (2 * m) → Set (Fin S))
    (hG_disj : Pairwise (fun i j => Disjoint (G i) (G j)))
    (ν : Fin (2 * m) → Fin S → ℝ)
    (hν : ∀ i : Fin (2 * m), IsProbDist (ν i) ∧ SupportedOn (ν i) (G i))
    (v : Fin S → ℝ) : HalvingResult S m G ν v := by
  let h : Fin (2 * m) → ℝ := fun i => inner (ν i) v
  let π : Equiv.Perm (Fin (2 * m)) := (exists_sorting_perm h).choose
  have hπ : Monotone (h ∘ π) := (exists_sorting_perm h).choose_spec
  let lo : Fin m → Fin (2 * m) := fun j => π ⟨j.1, by omega⟩
  let hi : Fin m → Fin (2 * m) := fun j => π ⟨m + j.1, by omega⟩
  let mid : Fin (2 * m) := π ⟨m - 1, by omega⟩
  let c : ℝ := h mid
  have hlo_le : ∀ j : Fin m, h (lo j) ≤ c := fun j =>
    hπ (show (⟨j.1, by omega⟩ : Fin (2 * m)) ≤ ⟨m - 1, by omega⟩ by
      simp only [Fin.le_def]; omega)
  have hle_hi : ∀ j : Fin m, c ≤ h (hi j) := fun j =>
    hπ (show (⟨m - 1, by omega⟩ : Fin (2 * m)) ≤ ⟨m + j.1, by omega⟩ by
      simp only [Fin.le_def]; omega)
  let lam : Fin m → ℝ := fun j =>
    if h (hi j) = h (lo j) then 0 else (c - h (lo j)) / (h (hi j) - h (lo j))
  have hlam : ∀ j : Fin m, 0 ≤ lam j ∧ lam j ≤ 1 := by
    intro j
    dsimp only [lam]
    split_ifs with heq
    · constructor <;> norm_num
    · have hlo := hlo_le j
      have hhi := hle_hi j
      have hpos : 0 < h (hi j) - h (lo j) := by
        have hle : h (lo j) ≤ h (hi j) := le_trans hlo hhi
        exact sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm heq))
      constructor
      · exact div_nonneg (by linarith) (le_of_lt hpos)
      · exact (div_le_one hpos).mpr (by linarith)
  let G' : Fin m → Set (Fin S) := fun j => G (lo j) ∪ G (hi j)
  let ν' : Fin m → Fin S → ℝ := fun j s => (1 - lam j) * ν (lo j) s + lam j * ν (hi j) s
  have hinner_lin : ∀ (j : Fin m) (w : Fin S → ℝ),
      inner (ν' j) w = (1 - lam j) * inner (ν (lo j)) w + lam j * inner (ν (hi j)) w := by
    intro j w
    calc
      inner (ν' j) w
          = inner (fun s => (1 - lam j) * ν (lo j) s) w +
              inner (fun s => lam j * ν (hi j) s) w := inner_add_left _ _ w
      _ = (1 - lam j) * inner (ν (lo j)) w + lam j * inner (ν (hi j)) w := by
            rw [inner_smul_left, inner_smul_left]
  refine
    { c := c
      G' := G'
      ν' := ν'
      G'_disj := ?_
      union_eq := ?_
      hν' := ?_
      match_v := ?_
      preserve := ?_ }
  · intro j₁ j₂ hne
    have hne_val : j₁.1 ≠ j₂.1 := fun hval => hne (Fin.ext hval)
    have h1 : lo j₁ ≠ lo j₂ := fun heq => by
      have := π.injective heq
      simp only [Fin.mk.injEq] at this
      exact hne_val this
    have h2 : lo j₁ ≠ hi j₂ := fun heq => by
      have := π.injective heq
      simp only [Fin.mk.injEq] at this
      omega
    have h3 : hi j₁ ≠ lo j₂ := fun heq => by
      have := π.injective heq
      simp only [Fin.mk.injEq] at this
      omega
    have h4 : hi j₁ ≠ hi j₂ := fun heq => by
      have := π.injective heq
      simp only [Fin.mk.injEq] at this
      omega
    exact Disjoint.union_left
      (Disjoint.union_right (hG_disj h1) (hG_disj h2))
      (Disjoint.union_right (hG_disj h3) (hG_disj h4))
  · ext s
    simp only [Set.mem_iUnion, G', Set.mem_union]
    constructor
    · rintro ⟨j, hs | hs⟩
      · exact ⟨lo j, hs⟩
      · exact ⟨hi j, hs⟩
    · rintro ⟨i, hi_mem⟩
      let idx : Fin (2 * m) := π.symm i
      have hidx : π idx = i := π.apply_symm_apply i
      by_cases hlt : idx.1 < m
      · refine ⟨⟨idx.1, hlt⟩, Or.inl ?_⟩
        simpa [lo, hidx] using hi_mem
      · refine ⟨⟨idx.1 - m, by omega⟩, Or.inr ?_⟩
        have heq : (⟨m + (idx.1 - m), by omega⟩ : Fin (2 * m)) = idx := by
          apply Fin.ext; dsimp; omega
        simpa [hi, heq, hidx] using hi_mem
  · intro j
    rcases hlam j with ⟨hlam0, hlam1⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro s
      exact add_nonneg
        (mul_nonneg (by linarith) ((hν (lo j)).1.1 s))
        (mul_nonneg hlam0 ((hν (hi j)).1.1 s))
    · calc
        ∑ s : Fin S, ν' j s
            = ∑ s : Fin S, (1 - lam j) * ν (lo j) s +
                ∑ s : Fin S, lam j * ν (hi j) s := Finset.sum_add_distrib
        _ = (1 - lam j) * (∑ s : Fin S, ν (lo j) s) +
              lam j * (∑ s : Fin S, ν (hi j) s) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ = (1 - lam j) * 1 + lam j * 1 := by
              rw [(hν (lo j)).1.2, (hν (hi j)).1.2]
        _ = 1 := by ring
    · intro s hs
      have hs1 : s ∉ G (lo j) := fun h1 => hs (Or.inl h1)
      have hs2 : s ∉ G (hi j) := fun h2 => hs (Or.inr h2)
      simp [ν', (hν (lo j)).2 s hs1, (hν (hi j)).2 s hs2]
  · intro j
    rw [hinner_lin j v]
    change (1 - lam j) * h (lo j) + lam j * h (hi j) = c
    dsimp only [lam]
    split_ifs with heq
    · have hlo := hlo_le j
      have hhi := hle_hi j
      linarith
    · have hsub : h (hi j) - h (lo j) ≠ 0 := sub_ne_zero.mpr heq
      field_simp [hsub]
      ring
  · intro w c' hw j
    rw [hinner_lin j w, hw (lo j), hw (hi j)]
    ring

-- Lemma 2.1 existential statement.
theorem halving_matching_lemma {S m : ℕ} (hm : 1 ≤ m)
    (G : Fin (2 * m) → Set (Fin S))
    (hG_disj : Pairwise (fun i j => Disjoint (G i) (G j)))
    (ν : Fin (2 * m) → Fin S → ℝ)
    (hν : ∀ i : Fin (2 * m), IsProbDist (ν i) ∧ SupportedOn (ν i) (G i))
    (v : Fin S → ℝ) :
    ∃ (c : ℝ) (G' : Fin m → Set (Fin S)) (ν' : Fin m → Fin S → ℝ),
      Pairwise (fun i j => Disjoint (G' i) (G' j)) ∧
      (⋃ j : Fin m, G' j) = (⋃ i : Fin (2 * m), G i) ∧
      (∀ j : Fin m, IsProbDist (ν' j) ∧ SupportedOn (ν' j) (G' j)) ∧
      (∀ j : Fin m, inner (ν' j) v = c) ∧
      (∀ (w : Fin S → ℝ) (c' : ℝ),
        (∀ i : Fin (2 * m), inner (ν i) w = c') → ∀ j : Fin m, inner (ν' j) w = c') :=
  let res := halvingStep hm G hG_disj ν hν v
  ⟨res.c, res.G', res.ν', res.G'_disj, res.union_eq, res.hν', res.match_v, res.preserve⟩

-- Section 3: Chain-vs-Absorbing Two-Instance Residual Lower Bound and Sharpness (Lemma 3.1)

structure ChainPartition (k S : ℕ) where
  B : Fin k → Set (Fin S)
  U : Set (Fin S)
  W : Set (Fin S)
  μ : Fin k → Fin S → ℝ
  ν : Fin S → ℝ
  B_disj : Pairwise (fun i j => Disjoint (B i) (B j))
  B_U_disj : ∀ j : Fin k, Disjoint (B j) U
  B_W_disj : ∀ j : Fin k, Disjoint (B j) W
  U_W_disj : Disjoint U W
  cover : ∀ s : Fin S, (∃ j : Fin k, s ∈ B j) ∨ s ∈ U ∨ s ∈ W
  hμ : ∀ j : Fin k, IsProbDist (μ j) ∧ SupportedOn (μ j) (B j)
  hν : IsProbDist ν ∧ SupportedOn ν U

inductive Layer (k : ℕ)
  | layer (j : Fin k)
  | core
  | rest

def ChainPartition.classify {k S : ℕ} (P : ChainPartition k S) (s : Fin S) : Layer k :=
  if hB : ∃ j : Fin k, s ∈ P.B j then .layer hB.choose
  else if s ∈ P.U then .core
  else .rest

lemma ChainPartition.classify_eq_layer_iff {k S : ℕ} (P : ChainPartition k S)
    (s : Fin S) (j : Fin k) :
    P.classify s = .layer j ↔ s ∈ P.B j := by
  unfold ChainPartition.classify
  constructor
  · intro h
    by_cases hB : ∃ j' : Fin k, s ∈ P.B j'
    · simp only [hB, ↓reduceDIte, Layer.layer.injEq] at h
      rw [← h]
      exact hB.choose_spec
    · simp only [hB, ↓reduceDIte] at h
      by_cases hU : s ∈ P.U <;> simp [hU] at h
  · intro hs
    have hB : ∃ j' : Fin k, s ∈ P.B j' := ⟨j, hs⟩
    simp only [hB, ↓reduceDIte, Layer.layer.injEq]
    by_contra hne
    exact Set.disjoint_left.mp (P.B_disj hne) hB.choose_spec hs

lemma ChainPartition.classify_eq_core_iff {k S : ℕ} (P : ChainPartition k S) (s : Fin S) :
    P.classify s = .core ↔ s ∈ P.U := by
  unfold ChainPartition.classify
  constructor
  · intro h
    by_cases hB : ∃ j' : Fin k, s ∈ P.B j'
    · simp only [hB, ↓reduceDIte] at h; cases h
    · simp only [hB, ↓reduceDIte] at h
      by_cases hU : s ∈ P.U
      · exact hU
      · simp [hU] at h
  · intro hs
    have hB : ¬ ∃ j' : Fin k, s ∈ P.B j' := by
      rintro ⟨j', hj'⟩
      exact Set.disjoint_left.mp (P.B_U_disj j') hj' hs
    simp [hB, hs]

lemma ChainPartition.classify_eq_rest_iff {k S : ℕ} (P : ChainPartition k S) (s : Fin S) :
    P.classify s = .rest ↔ s ∈ P.W := by
  unfold ChainPartition.classify
  constructor
  · intro h
    by_cases hB : ∃ j' : Fin k, s ∈ P.B j'
    · simp only [hB, ↓reduceDIte] at h; cases h
    · simp only [hB, ↓reduceDIte] at h
      by_cases hU : s ∈ P.U
      · simp [hU] at h
      · rcases P.cover s with h1 | h2 | h3
        · exact absurd h1 hB
        · exact absurd h2 hU
        · exact h3
  · intro hs
    have hB : ¬ ∃ j' : Fin k, s ∈ P.B j' := by
      rintro ⟨j', hj'⟩
      exact Set.disjoint_left.mp (P.B_W_disj j') hj' hs
    have hU : s ∉ P.U := fun hU => Set.disjoint_left.mp P.U_W_disj hU hs
    simp [hB, hU]

def chainReward {k S : ℕ} (P : ChainPartition k S) (γ : ℝ) (s : Fin S) : ℝ :=
  match P.classify s with
  | .layer j => if j.1 = 0 then 1 - γ else 0
  | .core => 0
  | .rest => 0

def chainTransA {k S : ℕ} (hk : 1 ≤ k) (P : ChainPartition k S) (s : Fin S) : Fin S → ℝ :=
  match P.classify s with
  | .layer j => if j.1 = 0 then P.μ ⟨0, hk⟩ else P.μ ⟨j.1 - 1, by omega⟩
  | .core => P.μ ⟨k - 1, by omega⟩
  | .rest => pointMass s

def chainTransB {k S : ℕ} (hk : 1 ≤ k) (P : ChainPartition k S) (s : Fin S) : Fin S → ℝ :=
  match P.classify s with
  | .layer j => if j.1 = 0 then P.μ ⟨0, hk⟩ else P.μ ⟨j.1 - 1, by omega⟩
  | .core => P.ν
  | .rest => pointMass s

def chainMDP_A {k S : ℕ} (hk : 1 ≤ k) (A : ℕ) (P : ChainPartition k S) (γ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : MDP S A where
  r := fun s _ => chainReward P γ s
  hr := by
    intro s _
    unfold chainReward
    cases P.classify s with
    | layer j =>
        dsimp only
        split_ifs <;> constructor <;> linarith
    | core => dsimp only; constructor <;> norm_num
    | rest => dsimp only; constructor <;> norm_num
  P := fun s _ => chainTransA hk P s
  hP_nonneg := by
    intro s _ s'
    unfold chainTransA
    cases P.classify s with
    | layer j =>
        dsimp only
        split_ifs
        · exact (P.hμ ⟨0, hk⟩).1.1 s'
        · exact (P.hμ ⟨j.1 - 1, by omega⟩).1.1 s'
    | core => exact (P.hμ ⟨k - 1, by omega⟩).1.1 s'
    | rest => exact (isProbDist_pointMass s).1 s'
  hP_sum := by
    intro s _
    unfold chainTransA
    cases P.classify s with
    | layer j =>
        dsimp only
        split_ifs
        · exact (P.hμ ⟨0, hk⟩).1.2
        · exact (P.hμ ⟨j.1 - 1, by omega⟩).1.2
    | core => exact (P.hμ ⟨k - 1, by omega⟩).1.2
    | rest => exact (isProbDist_pointMass s).2

def chainMDP_B {k S : ℕ} (hk : 1 ≤ k) (A : ℕ) (P : ChainPartition k S) (γ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : MDP S A where
  r := fun s _ => chainReward P γ s
  hr := (chainMDP_A hk A P γ hγ0 hγ1).hr
  P := fun s _ => chainTransB hk P s
  hP_nonneg := by
    intro s _ s'
    unfold chainTransB
    cases P.classify s with
    | layer j =>
        dsimp only
        split_ifs
        · exact (P.hμ ⟨0, hk⟩).1.1 s'
        · exact (P.hμ ⟨j.1 - 1, by omega⟩).1.1 s'
    | core => exact P.hν.1.1 s'
    | rest => exact (isProbDist_pointMass s).1 s'
  hP_sum := by
    intro s _
    unfold chainTransB
    cases P.classify s with
    | layer j =>
        dsimp only
        split_ifs
        · exact (P.hμ ⟨0, hk⟩).1.2
        · exact (P.hμ ⟨j.1 - 1, by omega⟩).1.2
    | core => exact P.hν.1.2
    | rest => exact (isProbDist_pointMass s).2

lemma bellmanOp_chainMDP_A_apply {k S A : ℕ} (hk : 1 ≤ k) (hA : 0 < A)
    (P : ChainPartition k S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (v : Fin S → ℝ) (s : Fin S) :
    bellmanOp hA (chainMDP_A hk A P γ hγ0 hγ1) γ v s =
      chainReward P γ s + γ * inner (chainTransA hk P s) v :=
  bellmanOp_of_action_indep hA (chainMDP_A hk A P γ hγ0 hγ1) γ v s (fun _ => rfl) (fun _ => rfl)

lemma bellmanOp_chainMDP_B_apply {k S A : ℕ} (hk : 1 ≤ k) (hA : 0 < A)
    (P : ChainPartition k S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (v : Fin S → ℝ) (s : Fin S) :
    bellmanOp hA (chainMDP_B hk A P γ hγ0 hγ1) γ v s =
      chainReward P γ s + γ * inner (chainTransB hk P s) v :=
  bellmanOp_of_action_indep hA (chainMDP_B hk A P γ hγ0 hγ1) γ v s (fun _ => rfl) (fun _ => rfl)

def chainValA {k S : ℕ} (P : ChainPartition k S) (γ : ℝ) (s : Fin S) : ℝ :=
  match P.classify s with
  | .layer j => γ ^ j.1
  | .core => γ ^ k
  | .rest => 0

def chainValB {k S : ℕ} (P : ChainPartition k S) (γ : ℝ) (s : Fin S) : ℝ :=
  match P.classify s with
  | .layer j => γ ^ j.1
  | .core => 0
  | .rest => 0

def chainSharpVec {k S : ℕ} (P : ChainPartition k S) (γ : ℝ) (s : Fin S) : ℝ :=
  match P.classify s with
  | .layer j => γ ^ j.1 - (1 / 2) * γ ^ k
  | .core => (1 / 2) * γ ^ k
  | .rest => 0

lemma bellmanOp_chainMDP_A_fixedPt {k S A : ℕ} (hk : 1 ≤ k) (hA : 0 < A)
    (P : ChainPartition k S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    bellmanOp hA (chainMDP_A hk A P γ hγ0 hγ1) γ (chainValA P γ) = chainValA P γ := by
  have hinner_layer : ∀ j : Fin k, inner (P.μ j) (chainValA P γ) = γ ^ j.1 := by
    intro j
    apply inner_eq_const_of_supportedOn (P.hμ j).1 (P.hμ j).2
    intro s' hs'
    simp [chainValA, (P.classify_eq_layer_iff s' j).mpr hs']
  funext s
  rw [bellmanOp_chainMDP_A_apply]
  unfold chainReward chainTransA
  cases hcls : P.classify s with
  | layer j =>
      dsimp only
      have hval : chainValA P γ s = γ ^ j.1 := by simp [chainValA, hcls]
      rw [hval]
      by_cases hj : j.1 = 0
      · simp only [hj, ↓reduceIte]
        rw [hinner_layer ⟨0, hk⟩]
        simp
      · simp only [hj, ↓reduceIte]
        rw [hinner_layer ⟨j.1 - 1, by omega⟩]
        have hpow : γ * γ ^ (j.1 - 1) = γ ^ j.1 := by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
        linarith
  | core =>
      dsimp only
      have hval : chainValA P γ s = γ ^ k := by simp [chainValA, hcls]
      rw [hval, hinner_layer ⟨k - 1, by omega⟩]
      have hpow : γ * γ ^ (k - 1) = γ ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel hk]
      linarith
  | rest =>
      dsimp only
      rw [inner_pointMass]
      simp [chainValA, hcls]

lemma bellmanOp_chainMDP_B_fixedPt {k S A : ℕ} (hk : 1 ≤ k) (hA : 0 < A)
    (P : ChainPartition k S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    bellmanOp hA (chainMDP_B hk A P γ hγ0 hγ1) γ (chainValB P γ) = chainValB P γ := by
  have hinner_layer : ∀ j : Fin k, inner (P.μ j) (chainValB P γ) = γ ^ j.1 := by
    intro j
    apply inner_eq_const_of_supportedOn (P.hμ j).1 (P.hμ j).2
    intro s' hs'
    simp [chainValB, (P.classify_eq_layer_iff s' j).mpr hs']
  have hinner_core : inner P.ν (chainValB P γ) = 0 := by
    apply inner_eq_const_of_supportedOn P.hν.1 P.hν.2
    intro s' hs'
    simp [chainValB, (P.classify_eq_core_iff s').mpr hs']
  funext s
  rw [bellmanOp_chainMDP_B_apply]
  unfold chainReward chainTransB
  cases hcls : P.classify s with
  | layer j =>
      dsimp only
      have hval : chainValB P γ s = γ ^ j.1 := by simp [chainValB, hcls]
      rw [hval]
      by_cases hj : j.1 = 0
      · simp only [hj, ↓reduceIte]
        rw [hinner_layer ⟨0, hk⟩]
        simp
      · simp only [hj, ↓reduceIte]
        rw [hinner_layer ⟨j.1 - 1, by omega⟩]
        have hpow : γ * γ ^ (j.1 - 1) = γ ^ j.1 := by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
        linarith
  | core =>
      dsimp only
      have hval : chainValB P γ s = 0 := by simp [chainValB, hcls]
      rw [hval, hinner_core]
      ring
  | rest =>
      dsimp only
      rw [inner_pointMass]
      simp [chainValB, hcls]

lemma optValue_chainMDP_A {k S A : ℕ} (hk : 1 ≤ k) (hA : 0 < A)
    (P : ChainPartition k S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optValue hA (chainMDP_A hk A P γ hγ0 (le_of_lt hγ1)) γ hγ0 hγ1 = chainValA P γ :=
  (optValue_unique hA (chainMDP_A hk A P γ hγ0 (le_of_lt hγ1)) hγ0 hγ1
    (bellmanOp_chainMDP_A_fixedPt hk hA P hγ0 (le_of_lt hγ1))).symm

lemma optValue_chainMDP_B {k S A : ℕ} (hk : 1 ≤ k) (hA : 0 < A)
    (P : ChainPartition k S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optValue hA (chainMDP_B hk A P γ hγ0 (le_of_lt hγ1)) γ hγ0 hγ1 = chainValB P γ :=
  (optValue_unique hA (chainMDP_B hk A P γ hγ0 (le_of_lt hγ1)) hγ0 hγ1
    (bellmanOp_chainMDP_B_fixedPt hk hA P hγ0 (le_of_lt hγ1))).symm

lemma supNorm_chainValA {k S : ℕ} (hk : 1 ≤ k) (P : ChainPartition k S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    supNorm (chainValA P γ) = 1 := by
  apply le_antisymm
  · apply supNorm_le (by norm_num)
    intro s
    unfold chainValA
    cases P.classify s with
    | layer j =>
        rw [abs_of_nonneg (pow_nonneg hγ0 _)]
        exact pow_le_one₀ hγ0 hγ1
    | core =>
        rw [abs_of_nonneg (pow_nonneg hγ0 _)]
        exact pow_le_one₀ hγ0 hγ1
    | rest => norm_num
  · rcases supportedOn_nonempty (P.hμ ⟨0, hk⟩).1 (P.hμ ⟨0, hk⟩).2 with ⟨s0, hs0⟩
    have hval : chainValA P γ s0 = 1 := by
      simp [chainValA, (P.classify_eq_layer_iff s0 ⟨0, hk⟩).mpr hs0]
    have habs := abs_le_supNorm (chainValA P γ) s0
    rw [hval, abs_one] at habs
    exact habs

lemma supNorm_chainValB {k S : ℕ} (hk : 1 ≤ k) (P : ChainPartition k S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    supNorm (chainValB P γ) = 1 := by
  apply le_antisymm
  · apply supNorm_le (by norm_num)
    intro s
    unfold chainValB
    cases P.classify s with
    | layer j =>
        rw [abs_of_nonneg (pow_nonneg hγ0 _)]
        exact pow_le_one₀ hγ0 hγ1
    | core => norm_num
    | rest => norm_num
  · rcases supportedOn_nonempty (P.hμ ⟨0, hk⟩).1 (P.hμ ⟨0, hk⟩).2 with ⟨s0, hs0⟩
    have hval : chainValB P γ s0 = 1 := by
      simp [chainValB, (P.classify_eq_layer_iff s0 ⟨0, hk⟩).mpr hs0]
    have habs := abs_le_supNorm (chainValB P γ) s0
    rw [hval, abs_one] at habs
    exact habs

-- Lemma 3.1(3): Exact minimax residual lower bound for every vector u in R^S.
theorem chain_residual_lower_bound {k S A : ℕ} (hk : 1 ≤ k) (hA : 0 < A)
    (P : ChainPartition k S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (u : Fin S → ℝ) :
    ((1 - γ) / 2) * γ ^ k ≤
      max (supNorm (bellmanOp hA (chainMDP_A hk A P γ hγ0 (le_of_lt hγ1)) γ u - u))
          (supNorm (bellmanOp hA (chainMDP_B hk A P γ hγ0 (le_of_lt hγ1)) γ u - u)) := by
  rcases supportedOn_nonempty P.hν.1 P.hν.2 with ⟨sU, hsU⟩
  have hcls : P.classify sU = .core := (P.classify_eq_core_iff sU).mpr hsU
  have hVA_sU : chainValA P γ sU = γ ^ k := by simp [chainValA, hcls]
  have hVB_sU : chainValB P γ sU = 0 := by simp [chainValB, hcls]
  have hA_bound := mul_supNorm_sub_optValue_le hA (chainMDP_A hk A P γ hγ0 (le_of_lt hγ1)) hγ0 hγ1 u
  have hB_bound := mul_supNorm_sub_optValue_le hA (chainMDP_B hk A P γ hγ0 (le_of_lt hγ1)) hγ0 hγ1 u
  rw [optValue_chainMDP_A hk hA P hγ0 hγ1] at hA_bound
  rw [optValue_chainMDP_B hk hA P hγ0 hγ1] at hB_bound
  have habsA : |u sU - chainValA P γ sU| ≤ supNorm (u - chainValA P γ) :=
    abs_le_supNorm (u - chainValA P γ) sU
  have habsB : |u sU - chainValB P γ sU| ≤ supNorm (u - chainValB P γ) :=
    abs_le_supNorm (u - chainValB P γ) sU
  have hgap : γ ^ k ≤ supNorm (u - chainValA P γ) + supNorm (u - chainValB P γ) := by
    have h1 : γ ^ k - u sU ≤ |u sU - chainValA P γ sU| := by
      rw [hVA_sU]; exact le_trans (by linarith) (neg_le_abs _)
    have h2 : u sU ≤ |u sU - chainValB P γ sU| := by
      rw [hVB_sU, sub_zero]; exact le_abs_self _
    linarith
  have hmul : (1 - γ) * γ ^ k ≤
      (1 - γ) * supNorm (u - chainValA P γ) + (1 - γ) * supNorm (u - chainValB P γ) := by
    have h1γ : 0 ≤ 1 - γ := by linarith
    nlinarith
  have hmaxA : supNorm (bellmanOp hA (chainMDP_A hk A P γ hγ0 (le_of_lt hγ1)) γ u - u) ≤
      max (supNorm (bellmanOp hA (chainMDP_A hk A P γ hγ0 (le_of_lt hγ1)) γ u - u))
          (supNorm (bellmanOp hA (chainMDP_B hk A P γ hγ0 (le_of_lt hγ1)) γ u - u)) := le_max_left _ _
  have hmaxB : supNorm (bellmanOp hA (chainMDP_B hk A P γ hγ0 (le_of_lt hγ1)) γ u - u) ≤
      max (supNorm (bellmanOp hA (chainMDP_A hk A P γ hγ0 (le_of_lt hγ1)) γ u - u))
          (supNorm (bellmanOp hA (chainMDP_B hk A P γ hγ0 (le_of_lt hγ1)) γ u - u)) := le_max_right _ _
  linarith

-- Lemma 3.1(4): Exact sharpness achieved by chainSharpVec.
lemma chain_residual_sharp {k S A : ℕ} (hk : 1 ≤ k) (hA : 0 < A)
    (P : ChainPartition k S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    supNorm (bellmanOp hA (chainMDP_A hk A P γ hγ0 (le_of_lt hγ1)) γ (chainSharpVec P γ) -
        chainSharpVec P γ) = ((1 - γ) / 2) * γ ^ k ∧
    supNorm (bellmanOp hA (chainMDP_B hk A P γ hγ0 (le_of_lt hγ1)) γ (chainSharpVec P γ) -
        chainSharpVec P γ) = ((1 - γ) / 2) * γ ^ k := by
  have hinner_layer : ∀ j : Fin k,
      inner (P.μ j) (chainSharpVec P γ) = γ ^ j.1 - (1 / 2) * γ ^ k := by
    intro j
    apply inner_eq_const_of_supportedOn (P.hμ j).1 (P.hμ j).2
    intro s' hs'
    simp [chainSharpVec, (P.classify_eq_layer_iff s' j).mpr hs']
  have hinner_core : inner P.ν (chainSharpVec P γ) = (1 / 2) * γ ^ k := by
    apply inner_eq_const_of_supportedOn P.hν.1 P.hν.2
    intro s' hs'
    simp [chainSharpVec, (P.classify_eq_core_iff s').mpr hs']
  have htarget_nonneg : 0 ≤ ((1 - γ) / 2) * γ ^ k :=
    mul_nonneg (by linarith) (pow_nonneg hγ0 k)
  rcases supportedOn_nonempty (P.hμ ⟨0, hk⟩).1 (P.hμ ⟨0, hk⟩).2 with ⟨s0, hs0⟩
  have hcls0 : P.classify s0 = .layer ⟨0, hk⟩ := (P.classify_eq_layer_iff s0 ⟨0, hk⟩).mpr hs0
  have hA_pt : ∀ s : Fin S,
      (bellmanOp hA (chainMDP_A hk A P γ hγ0 (le_of_lt hγ1)) γ (chainSharpVec P γ) -
        chainSharpVec P γ) s =
        match P.classify s with
        | .rest => 0
        | _ => ((1 - γ) / 2) * γ ^ k := by
    intro s
    rw [Pi.sub_apply, bellmanOp_chainMDP_A_apply]
    unfold chainReward chainTransA
    cases hcls : P.classify s with
    | layer j =>
        dsimp only
        have hu : chainSharpVec P γ s = γ ^ j.1 - (1 / 2) * γ ^ k := by
          simp [chainSharpVec, hcls]
        rw [hu]
        by_cases hj : j.1 = 0
        · simp only [hj, ↓reduceIte]
          rw [hinner_layer ⟨0, hk⟩]
          simp; ring
        · simp only [hj, ↓reduceIte]
          rw [hinner_layer ⟨j.1 - 1, by omega⟩]
          have hpow : γ * γ ^ (j.1 - 1) = γ ^ j.1 := by
            rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
          dsimp only
          rw [zero_add, mul_sub, hpow]
          ring
    | core =>
        dsimp only
        have hu : chainSharpVec P γ s = (1 / 2) * γ ^ k := by simp [chainSharpVec, hcls]
        rw [hu, hinner_layer ⟨k - 1, by omega⟩]
        have hpow : γ * γ ^ (k - 1) = γ ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel hk]
        dsimp only
        rw [zero_add, mul_sub, hpow]
        ring
    | rest =>
        dsimp only
        rw [inner_pointMass]
        simp [chainSharpVec, hcls]
  have hB_pt : ∀ s : Fin S,
      (bellmanOp hA (chainMDP_B hk A P γ hγ0 (le_of_lt hγ1)) γ (chainSharpVec P γ) -
        chainSharpVec P γ) s =
        match P.classify s with
        | .layer _ => ((1 - γ) / 2) * γ ^ k
        | .core => -(((1 - γ) / 2) * γ ^ k)
        | .rest => 0 := by
    intro s
    rw [Pi.sub_apply, bellmanOp_chainMDP_B_apply]
    unfold chainReward chainTransB
    cases hcls : P.classify s with
    | layer j =>
        dsimp only
        have hu : chainSharpVec P γ s = γ ^ j.1 - (1 / 2) * γ ^ k := by
          simp [chainSharpVec, hcls]
        rw [hu]
        by_cases hj : j.1 = 0
        · simp only [hj, ↓reduceIte]
          rw [hinner_layer ⟨0, hk⟩]
          simp; ring
        · simp only [hj, ↓reduceIte]
          rw [hinner_layer ⟨j.1 - 1, by omega⟩]
          have hpow : γ * γ ^ (j.1 - 1) = γ ^ j.1 := by
            rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
          dsimp only
          rw [zero_add, mul_sub, hpow]
          ring
    | core =>
        dsimp only
        have hu : chainSharpVec P γ s = (1 / 2) * γ ^ k := by simp [chainSharpVec, hcls]
        rw [hu, hinner_core]
        ring
    | rest =>
        dsimp only
        rw [inner_pointMass]
        simp [chainSharpVec, hcls]
  constructor
  · apply le_antisymm
    · apply supNorm_le htarget_nonneg
      intro s
      rw [hA_pt s]
      cases P.classify s with
      | layer _ => rw [abs_of_nonneg htarget_nonneg]
      | core => rw [abs_of_nonneg htarget_nonneg]
      | rest => simp [htarget_nonneg]
    · have h0 := abs_le_supNorm
        (bellmanOp hA (chainMDP_A hk A P γ hγ0 (le_of_lt hγ1)) γ (chainSharpVec P γ) -
          chainSharpVec P γ) s0
      rw [hA_pt s0, hcls0, abs_of_nonneg htarget_nonneg] at h0
      exact h0
  · apply le_antisymm
    · apply supNorm_le htarget_nonneg
      intro s
      rw [hB_pt s]
      cases P.classify s with
      | layer _ => rw [abs_of_nonneg htarget_nonneg]
      | core => rw [abs_neg, abs_of_nonneg htarget_nonneg]
      | rest => simp [htarget_nonneg]
    · have h0 := abs_le_supNorm
        (bellmanOp hA (chainMDP_B hk A P γ hγ0 (le_of_lt hγ1)) γ (chainSharpVec P γ) -
          chainSharpVec P γ) s0
      rw [hB_pt s0, hcls0, abs_of_nonneg htarget_nonneg] at h0
      exact h0

-- Section 4: Online Resisting Oracle and General Lower Bound (Theorem 4.1)

def numGroups (k t : ℕ) : ℕ := 3 * 2 ^ (k - t) - 2
def halfGroups (k t : ℕ) : ℕ := 3 * 2 ^ (k - (t + 1)) - 1
def activeSet (k S : ℕ) : Set (Fin S) := {s : Fin S | s.1 < 3 * 2 ^ k - 2}
def restSet (k S : ℕ) : Set (Fin S) := {s : Fin S | 3 * 2 ^ k - 2 ≤ s.1}

lemma numGroups_zero (k : ℕ) : numGroups k 0 = 3 * 2 ^ k - 2 := by
  simp [numGroups]

lemma numGroups_self (k : ℕ) : numGroups k k = 1 := by
  simp [numGroups]

lemma halfGroups_pos {k t : ℕ} : 1 ≤ halfGroups k t := by
  unfold halfGroups
  have h1 : 1 ≤ 2 ^ (k - (t + 1)) := Nat.one_le_two_pow
  omega

lemma numGroups_eq_two_mul_halfGroups {k t : ℕ} (hlt : t < k) :
    numGroups k t = 2 * halfGroups k t := by
  unfold numGroups halfGroups
  have hsub : k - t = (k - (t + 1)) + 1 := by omega
  rw [hsub, pow_succ]
  have h1 : 1 ≤ 2 ^ (k - (t + 1)) := Nat.one_le_two_pow
  omega

lemma numGroups_succ_add_one {k t : ℕ} :
    numGroups k (t + 1) + 1 = halfGroups k t := by
  unfold numGroups halfGroups
  have h1 : 1 ≤ 2 ^ (k - (t + 1)) := Nat.one_le_two_pow
  omega

lemma disjoint_activeSet_restSet (k S : ℕ) : Disjoint (activeSet k S) (restSet k S) := by
  rw [Set.disjoint_left]
  intro s hs1 hs2
  simp only [activeSet, restSet, Set.mem_setOf_eq] at hs1 hs2
  omega

structure DyadicState (k S : ℕ) (γ : ℝ) (t : ℕ) where
  B : Fin t → Set (Fin S)
  μ : Fin t → Fin S → ℝ
  G : Fin (numGroups k t) → Set (Fin S)
  ν : Fin (numGroups k t) → Fin S → ℝ
  v : Fin t → Fin S → ℝ
  y : Fin t → Fin S → ℝ
  c : Fin t → ℝ
  B_disj : Pairwise (fun i j => Disjoint (B i) (B j))
  G_disj : Pairwise (fun i j => Disjoint (G i) (G j))
  B_G_disj : ∀ (j : Fin t) (i : Fin (numGroups k t)), Disjoint (B j) (G i)
  cover_act : (⋃ j : Fin t, B j) ∪ (⋃ i : Fin (numGroups k t), G i) = activeSet k S
  hμ : ∀ j : Fin t, IsProbDist (μ j) ∧ SupportedOn (μ j) (B j)
  hν : ∀ i : Fin (numGroups k t), IsProbDist (ν i) ∧ SupportedOn (ν i) (G i)
  μ_match : ∀ (j τ : Fin t), τ.1 ≤ j.1 → inner (μ j) (v τ) = c τ
  ν_match : ∀ (i : Fin (numGroups k t)) (τ : Fin t), inner (ν i) (v τ) = c τ
  y_layer0 : ∀ (τ : Fin t) (h0 : 0 < t) (s : Fin S),
    s ∈ B ⟨0, h0⟩ → y τ s = (1 - γ) + γ * inner (μ ⟨0, h0⟩) (v τ)
  y_layer_le : ∀ (τ j : Fin t), 1 ≤ j.1 → j.1 ≤ τ.1 → ∀ s ∈ B j,
    y τ s = γ * inner (μ ⟨j.1 - 1, by omega⟩) (v τ)
  y_layer_gt : ∀ (τ j : Fin t), τ.1 < j.1 → ∀ s ∈ B j,
    y τ s = γ * c τ
  y_active : ∀ (τ : Fin t) (i : Fin (numGroups k t)), ∀ s ∈ G i,
    y τ s = γ * c τ
  y_rest : ∀ (τ : Fin t), ∀ s ∈ restSet k S,
    y τ s = γ * v τ s

def dyadicInit {k S : ℕ} (hS : 3 * 2 ^ k - 2 ≤ S) (γ : ℝ) : DyadicState k S γ 0 :=
  let initState : Fin (numGroups k 0) → Fin S := fun i =>
    ⟨i.1, lt_of_lt_of_le (by exact i.2) hS⟩
  { B := Fin.elim0
    μ := Fin.elim0
    G := fun i => {initState i}
    ν := fun i => pointMass (initState i)
    v := Fin.elim0
    y := Fin.elim0
    c := Fin.elim0
    B_disj := fun i => Fin.elim0 i
    G_disj := by
      intro i j hij
      rw [Set.disjoint_singleton]
      intro heq
      apply hij
      apply Fin.ext
      exact congrArg (Fin.val : Fin S → ℕ) heq
    B_G_disj := fun j => Fin.elim0 j
    cover_act := by
      ext s
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff, activeSet, Set.mem_setOf_eq]
      constructor
      · rintro (⟨j, _⟩ | ⟨i, rfl⟩)
        · exact Fin.elim0 j
        · exact i.2
      · intro hs
        right
        refine ⟨⟨s.1, hs⟩, ?_⟩
        exact Fin.ext rfl
    hμ := fun j => Fin.elim0 j
    hν := by
      intro i
      refine ⟨isProbDist_pointMass _, ?_⟩
      intro s hs
      simp only [Set.mem_singleton_iff] at hs
      simp only [pointMass, hs, ↓reduceIte]
    μ_match := fun j => Fin.elim0 j
    ν_match := fun _ τ => Fin.elim0 τ
    y_layer0 := fun τ => Fin.elim0 τ
    y_layer_le := fun τ => Fin.elim0 τ
    y_layer_gt := fun τ => Fin.elim0 τ
    y_active := fun τ => Fin.elim0 τ
    y_rest := fun τ => Fin.elim0 τ }

def dyadicStep {k S : ℕ} {γ : ℝ} (t : ℕ) (hlt : t < k) (st : DyadicState k S γ t)
    (vNew : Fin S → ℝ) : DyadicState k S γ (t + 1) × (Fin S → ℝ) := by
  have hnum : numGroups k t = 2 * halfGroups k t := numGroups_eq_two_mul_halfGroups hlt
  have hm : 1 ≤ halfGroups k t := halfGroups_pos
  have hnext : numGroups k (t + 1) + 1 = halfGroups k t := numGroups_succ_add_one
  let G0 : Fin (2 * halfGroups k t) → Set (Fin S) := fun i => st.G (Fin.cast hnum.symm i)
  let ν0 : Fin (2 * halfGroups k t) → Fin S → ℝ := fun i => st.ν (Fin.cast hnum.symm i)
  have hG0_disj : Pairwise (fun i j => Disjoint (G0 i) (G0 j)) := by
    intro i j hij
    apply st.G_disj
    intro heq
    apply hij
    apply Fin.ext
    simpa [Fin.ext_iff] using heq
  have hν0 : ∀ i, IsProbDist (ν0 i) ∧ SupportedOn (ν0 i) (G0 i) := fun i =>
    st.hν (Fin.cast hnum.symm i)
  let res := halvingStep hm G0 hG0_disj ν0 hν0 vNew
  have hres_union : (⋃ j : Fin (halfGroups k t), res.G' j) =
      (⋃ i : Fin (numGroups k t), st.G i) := by
    rw [res.union_eq]
    ext s
    simp only [Set.mem_iUnion, G0]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨Fin.cast hnum.symm i, hi⟩
    · rintro ⟨i, hi⟩; refine ⟨Fin.cast hnum i, ?_⟩; simpa using hi
  let Bnew : Set (Fin S) := res.G' ⟨0, by omega⟩
  let μnew : Fin S → ℝ := res.ν' ⟨0, by omega⟩
  let Gnext : Fin (numGroups k (t + 1)) → Set (Fin S) :=
    fun i => res.G' ⟨i.1 + 1, by omega⟩
  let νnext : Fin (numGroups k (t + 1)) → Fin S → ℝ :=
    fun i => res.ν' ⟨i.1 + 1, by omega⟩
  let B' : Fin (t + 1) → Set (Fin S) := Fin.snoc st.B Bnew
  let μ' : Fin (t + 1) → Fin S → ℝ := Fin.snoc st.μ μnew
  let v' : Fin (t + 1) → Fin S → ℝ := Fin.snoc st.v vNew
  let c' : Fin (t + 1) → ℝ := Fin.snoc st.c res.c
  have hBnew_sub : Bnew ⊆ ⋃ i : Fin (numGroups k t), st.G i := by
    rw [← hres_union]
    exact Set.subset_iUnion res.G' ⟨0, by omega⟩
  have hGnext_sub : ∀ i : Fin (numGroups k (t + 1)),
      Gnext i ⊆ ⋃ r : Fin (numGroups k t), st.G r := by
    intro i
    rw [← hres_union]
    exact Set.subset_iUnion res.G' ⟨i.1 + 1, by omega⟩
  have hB'_disj : Pairwise (fun i j => Disjoint (B' i) (B' j)) := by
    intro i j
    refine Fin.lastCases ?_ ?_ i
    · refine Fin.lastCases ?_ ?_ j
      · intro hij; exact absurd rfl hij
      · intro j0 _
        simp only [B', Fin.snoc_last, Fin.snoc_castSucc]
        refine Disjoint.mono_left hBnew_sub ?_
        rw [Set.disjoint_iUnion_left]
        intro r
        exact (st.B_G_disj j0 r).symm
    · intro i0
      refine Fin.lastCases ?_ ?_ j
      · intro _
        simp only [B', Fin.snoc_last, Fin.snoc_castSucc]
        refine Disjoint.mono_right hBnew_sub ?_
        rw [Set.disjoint_iUnion_right]
        intro r
        exact st.B_G_disj i0 r
      · intro j0 hij
        simp only [B', Fin.snoc_castSucc]
        exact st.B_disj (fun h => hij (congrArg Fin.castSucc h))
  have hGnext_disj : Pairwise (fun i j => Disjoint (Gnext i) (Gnext j)) := by
    intro i j hij
    apply res.G'_disj
    intro heq
    apply hij
    apply Fin.ext
    simp only [Fin.mk.injEq] at heq
    omega
  have hB'_Gnext_disj : ∀ (j : Fin (t + 1)) (i : Fin (numGroups k (t + 1))),
      Disjoint (B' j) (Gnext i) := by
    intro j i
    refine Fin.lastCases ?_ ?_ j
    · simp only [B', Fin.snoc_last]
      apply res.G'_disj
      intro heq
      simp only [Fin.mk.injEq] at heq
      omega
    · intro j0
      simp only [B', Fin.snoc_castSucc]
      refine Disjoint.mono_right (hGnext_sub i) ?_
      rw [Set.disjoint_iUnion_right]
      intro r
      exact st.B_G_disj j0 r
  have hcover_act : (⋃ j : Fin (t + 1), B' j) ∪ (⋃ i : Fin (numGroups k (t + 1)), Gnext i) =
      activeSet k S := by
    rw [← st.cover_act, ← hres_union]
    ext s
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨j, hj⟩ | ⟨i, hi⟩)
      · refine Fin.lastCases ?_ ?_ j hj
        · intro hlast
          right
          exact ⟨⟨0, by omega⟩, by simpa [B', Bnew] using hlast⟩
        · intro j0 hj0
          left
          exact ⟨j0, by simpa [B'] using hj0⟩
      · right
        exact ⟨⟨i.1 + 1, by omega⟩, hi⟩
    · rintro (⟨j0, hj0⟩ | ⟨r, hr⟩)
      · left
        exact ⟨j0.castSucc, by simpa [B'] using hj0⟩
      · by_cases hr0 : r.1 = 0
        · left
          refine ⟨Fin.last t, ?_⟩
          have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
          simpa [B', Bnew, hr_eq] using hr
        · right
          refine ⟨⟨r.1 - 1, by omega⟩, ?_⟩
          have hr_eq : (⟨r.1 - 1 + 1, by omega⟩ : Fin (halfGroups k t)) = r := by
            apply Fin.ext; dsimp; omega
          simpa [Gnext, hr_eq] using hr
  have hB'_sub_act : ∀ j : Fin (t + 1), B' j ⊆ activeSet k S := by
    intro j s hs
    rw [← hcover_act]
    exact Or.inl (Set.mem_iUnion.mpr ⟨j, hs⟩)
  have hGnext_sub_act : ∀ i : Fin (numGroups k (t + 1)), Gnext i ⊆ activeSet k S := by
    intro i s hs
    rw [← hcover_act]
    exact Or.inr (Set.mem_iUnion.mpr ⟨i, hs⟩)
  let yNew : Fin S → ℝ := fun s =>
    if hB : ∃ j : Fin (t + 1), s ∈ B' j then
      let j := hB.choose
      if j.1 = 0 then (1 - γ) + γ * inner (μ' ⟨0, Nat.zero_lt_succ t⟩) vNew
      else γ * inner (μ' ⟨j.1 - 1, by omega⟩) vNew
    else if s ∈ restSet k S then γ * vNew s
    else γ * res.c
  let y' : Fin (t + 1) → Fin S → ℝ := Fin.snoc st.y yNew
  have hyNew_layer : ∀ (j : Fin (t + 1)) (s : Fin S), s ∈ B' j →
      yNew s = if j.1 = 0 then (1 - γ) + γ * inner (μ' ⟨0, Nat.zero_lt_succ t⟩) vNew
               else γ * inner (μ' ⟨j.1 - 1, by omega⟩) vNew := by
    intro j s hs
    have hB : ∃ j' : Fin (t + 1), s ∈ B' j' := ⟨j, hs⟩
    have hchoose : hB.choose = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hB'_disj hne) hB.choose_spec hs
    simp only [yNew, hB, ↓reduceDIte, hchoose]
  have hyNew_active : ∀ (i : Fin (numGroups k (t + 1))) (s : Fin S), s ∈ Gnext i →
      yNew s = γ * res.c := by
    intro i s hs
    have hnoB : ¬ ∃ j : Fin (t + 1), s ∈ B' j := by
      rintro ⟨j, hj⟩
      exact Set.disjoint_left.mp (hB'_Gnext_disj j i) hj hs
    have hnoW : s ∉ restSet k S := fun hW =>
      Set.disjoint_left.mp (disjoint_activeSet_restSet k S) (hGnext_sub_act i hs) hW
    simp [yNew, hnoB, hnoW]
  have hyNew_rest : ∀ s ∈ restSet k S, yNew s = γ * vNew s := by
    intro s hs
    have hnoB : ¬ ∃ j : Fin (t + 1), s ∈ B' j := by
      rintro ⟨j, hj⟩
      exact Set.disjoint_left.mp (disjoint_activeSet_restSet k S) (hB'_sub_act j hj) hs
    simp [yNew, hnoB, hs]
  have hres_match_prev : ∀ (r : Fin (halfGroups k t)) (τ0 : Fin t),
      inner (res.ν' r) (st.v τ0) = st.c τ0 := by
    intro r τ0
    exact res.preserve (st.v τ0) (st.c τ0) (fun i => st.ν_match (Fin.cast hnum.symm i) τ0) r
  refine (⟨B', μ', Gnext, νnext, v', y', c', hB'_disj, hGnext_disj, hB'_Gnext_disj, hcover_act,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, yNew)
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · simpa [B', μ', Bnew, μnew] using res.hν' ⟨0, by omega⟩
    · intro j0
      simpa [B', μ'] using st.hμ j0
  · intro i
    exact res.hν' ⟨i.1 + 1, by omega⟩
  · intro j τ hle
    refine Fin.lastCases ?_ ?_ j hle
    · refine Fin.lastCases ?_ ?_ τ
      · intro _
        simpa [μ', v', c', μnew] using res.match_v ⟨0, by omega⟩
      · intro τ0 _
        simpa [μ', v', c', μnew] using hres_match_prev ⟨0, by omega⟩ τ0
    · intro j0
      refine Fin.lastCases ?_ ?_ τ
      · intro hle'
        exact absurd hle' (by simp)
      · intro τ0 hle'
        simpa [μ', v', c'] using st.μ_match j0 τ0 (by simpa using hle')
  · intro i τ
    refine Fin.lastCases ?_ ?_ τ
    · simpa [v', c', νnext] using res.match_v ⟨i.1 + 1, by omega⟩
    · intro τ0
      simpa [v', c', νnext] using hres_match_prev ⟨i.1 + 1, by omega⟩ τ0
  · intro τ _ s hs
    refine Fin.lastCases ?_ ?_ τ
    · simp only [y', v', Fin.snoc_last]
      have h := hyNew_layer ⟨0, Nat.zero_lt_succ t⟩ s hs
      simpa using h
    · intro τ0
      have ht0 : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le τ0.1) τ0.2
      have h0eq : (⟨0, Nat.zero_lt_succ t⟩ : Fin (t + 1)) = (⟨0, ht0⟩ : Fin t).castSucc := rfl
      rw [h0eq] at hs ⊢
      simp only [B', μ', v', y', Fin.snoc_castSucc] at hs ⊢
      exact st.y_layer0 τ0 ht0 s hs
  · intro τ j hj hle s hs
    refine Fin.lastCases ?_ ?_ τ hle
    · intro _
      simp only [y', v', Fin.snoc_last]
      have h := hyNew_layer j s hs
      have hj0 : j.1 ≠ 0 := by omega
      simpa [hj0] using h
    · intro τ0 hle'
      have hjlt : j.1 < t := by
        have : τ0.1 < t := τ0.2
        have : j.1 ≤ τ0.1 := by simpa using hle'
        omega
      have hjeq : j = (⟨j.1, hjlt⟩ : Fin t).castSucc := by apply Fin.ext; rfl
      have hjprev : (⟨j.1 - 1, by omega⟩ : Fin (t + 1)) =
          (⟨j.1 - 1, by omega⟩ : Fin t).castSucc := by apply Fin.ext; rfl
      rw [hjeq] at hs
      simp only [B', Fin.snoc_castSucc] at hs
      rw [hjprev]
      simp only [y', μ', v', Fin.snoc_castSucc]
      exact st.y_layer_le τ0 ⟨j.1, hjlt⟩ hj (by simpa using hle') s hs
  · intro τ j hlt' s hs
    refine Fin.lastCases ?_ ?_ τ hlt'
    · intro hlt''
      exact absurd hlt'' (by simp; omega)
    · intro τ0 hlt''
      refine Fin.lastCases ?_ ?_ j hlt'' hs
      · intro _ hlast
        simp only [B', Fin.snoc_last] at hlast
        rcases Set.mem_iUnion.mp (hBnew_sub hlast) with ⟨r, hr⟩
        simp only [y', c', Fin.snoc_castSucc]
        exact st.y_active τ0 r s hr
      · intro j0 hlt0 hj0
        simp only [B', Fin.snoc_castSucc] at hj0
        simp only [y', c', Fin.snoc_castSucc]
        exact st.y_layer_gt τ0 j0 (by simpa using hlt0) s hj0
  · intro τ i s hs
    refine Fin.lastCases ?_ ?_ τ
    · simp only [y', c', Fin.snoc_last]
      exact hyNew_active i s hs
    · intro τ0
      rcases Set.mem_iUnion.mp (hGnext_sub i hs) with ⟨r, hr⟩
      simp only [y', c', Fin.snoc_castSucc]
      exact st.y_active τ0 r s hr
  · intro τ s hs
    refine Fin.lastCases ?_ ?_ τ
    · simp only [y', v', Fin.snoc_last]
      exact hyNew_rest s hs
    · intro τ0
      simp only [y', v', Fin.snoc_castSucc]
      exact st.y_rest τ0 s hs

def dyadicOracle {k S : ℕ} (hS : 3 * 2 ^ k - 2 ≤ S) (γ : ℝ) :
    ResistingOracle k S (DyadicState k S γ) where
  init := dyadicInit hS γ
  step := fun t st vNew => dyadicStep t.1 t.2 st vNew

lemma dyadicStep_v {k S : ℕ} {γ : ℝ} (t : ℕ) (hlt : t < k) (st : DyadicState k S γ t)
    (vNew : Fin S → ℝ) :
    (dyadicStep t hlt st vNew).1.v = Fin.snoc st.v vNew := rfl

lemma dyadicStep_y {k S : ℕ} {γ : ℝ} (t : ℕ) (hlt : t < k) (st : DyadicState k S γ t)
    (vNew : Fin S → ℝ) :
    (dyadicStep t hlt st vNew).1.y = Fin.snoc st.y (dyadicStep t hlt st vNew).2 := rfl

lemma interAt_dyadic_queries_responses {k S : ℕ} (hS : 3 * 2 ^ k - 2 ≤ S) (γ : ℝ)
    (alg : DetAlg k S) :
    ∀ (t : ℕ) (ht : t ≤ k),
      (interAt alg (dyadicOracle hS γ) t ht).queries =
        (interAt alg (dyadicOracle hS γ) t ht).ostate.v ∧
      (interAt alg (dyadicOracle hS γ) t ht).responses =
        (interAt alg (dyadicOracle hS γ) t ht).ostate.y
  | 0, _ => ⟨funext (fun i => Fin.elim0 i), funext (fun i => Fin.elim0 i)⟩
  | t + 1, ht => by
      have ht' : t ≤ k := Nat.le_of_succ_le ht
      rcases interAt_dyadic_queries_responses hS γ alg t ht' with ⟨ihq, ihr⟩
      set st := interAt alg (dyadicOracle hS γ) t ht'
      change (interStep alg (dyadicOracle hS γ) t ht st).queries =
          (interStep alg (dyadicOracle hS γ) t ht st).ostate.v ∧
        (interStep alg (dyadicOracle hS γ) t ht st).responses =
          (interStep alg (dyadicOracle hS γ) t ht st).ostate.y
      dsimp only [interStep, dyadicOracle]
      cases hex : st.exec with
      | halted u =>
          exact ⟨by dsimp only; rw [dyadicStep_v, ihq], by dsimp only; rw [dyadicStep_y, ihr]⟩
      | active h =>
          cases hdec : alg.decide ⟨t, ht⟩ h with
          | inl u =>
              exact ⟨by simp only [hdec]; rw [dyadicStep_v, ihq],
                by simp only [hdec]; rw [dyadicStep_y, ihr]⟩
          | inr v =>
              exact ⟨by simp only [hdec]; rw [dyadicStep_v, ihq],
                by simp only [hdec]; rw [dyadicStep_y, ihr]⟩

def dyadicPartition {k S : ℕ} {γ : ℝ} (st : DyadicState k S γ k) : ChainPartition k S where
  B := st.B
  U := st.G ⟨0, by simp [numGroups_self]⟩
  W := restSet k S
  μ := st.μ
  ν := st.ν ⟨0, by simp [numGroups_self]⟩
  B_disj := st.B_disj
  B_U_disj := fun j => st.B_G_disj j ⟨0, by simp [numGroups_self]⟩
  B_W_disj := by
    intro j
    refine Disjoint.mono_left ?_ (disjoint_activeSet_restSet k S)
    intro s hs
    rw [← st.cover_act]
    exact Or.inl (Set.mem_iUnion.mpr ⟨j, hs⟩)
  U_W_disj := by
    refine Disjoint.mono_left ?_ (disjoint_activeSet_restSet k S)
    intro s hs
    rw [← st.cover_act]
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨0, by simp [numGroups_self]⟩, hs⟩)
  cover := by
    intro s
    by_cases hs : s.1 < 3 * 2 ^ k - 2
    · have hact : s ∈ activeSet k S := hs
      rw [← st.cover_act] at hact
      rcases hact with hB | hG
      · left; exact Set.mem_iUnion.mp hB
      · right; left
        rcases Set.mem_iUnion.mp hG with ⟨i, hi⟩
        have hi0 : i = ⟨0, by simp [numGroups_self]⟩ := by
          apply Fin.ext
          have hi1 : i.1 < 1 := by simpa [numGroups_self] using i.2
          dsimp
          omega
        rwa [← hi0]
    · right; right
      simp only [restSet, Set.mem_setOf_eq]
      omega
  hμ := st.hμ
  hν := st.hν ⟨0, by simp [numGroups_self]⟩

lemma dyadic_consistency {k S A : ℕ} (hk : 1 ≤ k) (hA : 0 < A)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (st : DyadicState k S γ k) (τ : Fin k) :
    bellmanOp hA (chainMDP_A hk A (dyadicPartition st) γ hγ0 hγ1) γ (st.v τ) = st.y τ ∧
    bellmanOp hA (chainMDP_B hk A (dyadicPartition st) γ hγ0 hγ1) γ (st.v τ) = st.y τ := by
  set P := dyadicPartition st
  constructor
  · funext s
    rw [bellmanOp_chainMDP_A_apply]
    unfold chainReward chainTransA
    cases hcls : P.classify s with
    | layer j =>
        have hsB : s ∈ st.B j := (P.classify_eq_layer_iff s j).mp hcls
        by_cases hj : j.1 = 0
        · have hj0 : j = ⟨0, hk⟩ := Fin.ext hj
          rw [hj0] at hsB
          simp only [hj, ↓reduceIte]
          exact (st.y_layer0 τ hk s hsB).symm
        · simp only [hj, ↓reduceIte]
          by_cases hle : j.1 ≤ τ.1
          · change 0 + γ * inner (st.μ ⟨j.1 - 1, by omega⟩) (st.v τ) = st.y τ s
            rw [zero_add, st.y_layer_le τ j (Nat.pos_of_ne_zero hj) hle s hsB]
          · have hlt : τ.1 < j.1 := Nat.lt_of_not_ge hle
            have hmatch := st.μ_match ⟨j.1 - 1, by omega⟩ τ (by dsimp; omega)
            have hy := st.y_layer_gt τ j hlt s hsB
            change 0 + γ * inner (st.μ ⟨j.1 - 1, by omega⟩) (st.v τ) = st.y τ s
            rw [hmatch, hy, zero_add]
    | core =>
        have hsU : s ∈ st.G ⟨0, by simp [numGroups_self]⟩ := (P.classify_eq_core_iff s).mp hcls
        have hmatch := st.μ_match ⟨k - 1, by omega⟩ τ (by dsimp; omega)
        have hy := st.y_active τ ⟨0, by simp [numGroups_self]⟩ s hsU
        change 0 + γ * inner (st.μ ⟨k - 1, by omega⟩) (st.v τ) = st.y τ s
        rw [hmatch, hy, zero_add]
    | rest =>
        have hsW : s ∈ restSet k S := (P.classify_eq_rest_iff s).mp hcls
        rw [inner_pointMass, zero_add, st.y_rest τ s hsW]
  · funext s
    rw [bellmanOp_chainMDP_B_apply]
    unfold chainReward chainTransB
    cases hcls : P.classify s with
    | layer j =>
        have hsB : s ∈ st.B j := (P.classify_eq_layer_iff s j).mp hcls
        by_cases hj : j.1 = 0
        · have hj0 : j = ⟨0, hk⟩ := Fin.ext hj
          rw [hj0] at hsB
          simp only [hj, ↓reduceIte]
          exact (st.y_layer0 τ hk s hsB).symm
        · simp only [hj, ↓reduceIte]
          by_cases hle : j.1 ≤ τ.1
          · change 0 + γ * inner (st.μ ⟨j.1 - 1, by omega⟩) (st.v τ) = st.y τ s
            rw [zero_add, st.y_layer_le τ j (Nat.pos_of_ne_zero hj) hle s hsB]
          · have hlt : τ.1 < j.1 := Nat.lt_of_not_ge hle
            have hmatch := st.μ_match ⟨j.1 - 1, by omega⟩ τ (by dsimp; omega)
            have hy := st.y_layer_gt τ j hlt s hsB
            change 0 + γ * inner (st.μ ⟨j.1 - 1, by omega⟩) (st.v τ) = st.y τ s
            rw [hmatch, hy, zero_add]
    | core =>
        have hsU : s ∈ st.G ⟨0, by simp [numGroups_self]⟩ := (P.classify_eq_core_iff s).mp hcls
        have hmatch := st.ν_match ⟨0, by simp [numGroups_self]⟩ τ
        have hy := st.y_active τ ⟨0, by simp [numGroups_self]⟩ s hsU
        change 0 + γ * inner (st.ν ⟨0, by simp [numGroups_self]⟩) (st.v τ) = st.y τ s
        rw [hmatch, hy, zero_add]
    | rest =>
        have hsW : s ∈ restSet k S := (P.classify_eq_rest_iff s).mp hcls
        rw [inner_pointMass, zero_add, st.y_rest τ s hsW]

-- Theorem 4.1: Unrestricted black-box lower bound for general gamma in (0, 1).
theorem resisting_oracle_pair_lower_bound {k S A : ℕ} (hk : 1 ≤ k) (hA : 0 < A)
    (hS : 3 * 2 ^ k - 2 ≤ S) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (alg : DetAlg k S) :
    ∃ (M_A M_B : MDP S A),
      supNorm (optValue hA M_A γ (le_of_lt hγ0) hγ1) = 1 ∧
      supNorm (optValue hA M_B γ (le_of_lt hγ0) hγ1) = 1 ∧
      runAlg alg (bellmanOp hA M_A γ) = runAlg alg (bellmanOp hA M_B γ) ∧
      ((1 - γ) / 2) * γ ^ k ≤
        max (supNorm (bellmanOp hA M_A γ (runAlg alg (bellmanOp hA M_A γ)) -
              runAlg alg (bellmanOp hA M_A γ)))
            (supNorm (bellmanOp hA M_B γ (runAlg alg (bellmanOp hA M_B γ)) -
              runAlg alg (bellmanOp hA M_B γ))) := by
  let O := dyadicOracle hS γ
  let run := interRun alg O
  let st : DyadicState k S γ k := run.ostate
  let P := dyadicPartition st
  let M_A := chainMDP_A hk A P γ (le_of_lt hγ0) (le_of_lt hγ1)
  let M_B := chainMDP_B hk A P γ (le_of_lt hγ0) (le_of_lt hγ1)
  rcases interAt_dyadic_queries_responses hS γ alg k le_rfl with ⟨hq0, hr0⟩
  have hq : run.queries = st.v := hq0
  have hr : run.responses = st.y := hr0
  have hrunA : runAlg alg (bellmanOp hA M_A γ) = interOutput alg O := by
    apply indistinguishability alg O (bellmanOp hA M_A γ)
    intro τ _
    change bellmanOp hA M_A γ (run.queries τ) = run.responses τ
    rw [hq, hr]
    exact (dyadic_consistency hk hA (le_of_lt hγ0) (le_of_lt hγ1) st τ).1
  have hrunB : runAlg alg (bellmanOp hA M_B γ) = interOutput alg O := by
    apply indistinguishability alg O (bellmanOp hA M_B γ)
    intro τ _
    change bellmanOp hA M_B γ (run.queries τ) = run.responses τ
    rw [hq, hr]
    exact (dyadic_consistency hk hA (le_of_lt hγ0) (le_of_lt hγ1) st τ).2
  refine ⟨M_A, M_B, ?_, ?_, hrunA.trans hrunB.symm, ?_⟩
  · rw [optValue_chainMDP_A hk hA P (le_of_lt hγ0) hγ1]
    exact supNorm_chainValA hk P (le_of_lt hγ0) (le_of_lt hγ1)
  · rw [optValue_chainMDP_B hk hA P (le_of_lt hγ0) hγ1]
    exact supNorm_chainValB hk P (le_of_lt hγ0) (le_of_lt hγ1)
  · rw [hrunA, hrunB]
    exact chain_residual_lower_bound hk hA P (le_of_lt hγ0) hγ1 (interOutput alg O)

theorem resisting_oracle_single_lower_bound {k S A : ℕ} (hk : 1 ≤ k) (hA : 0 < A)
    (hS : 3 * 2 ^ k - 2 ≤ S) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (alg : DetAlg k S) :
    ∃ M : MDP S A,
      supNorm (optValue hA M γ (le_of_lt hγ0) hγ1) = 1 ∧
      ((1 - γ) / 2) * γ ^ k ≤
        supNorm (bellmanOp hA M γ (runAlg alg (bellmanOp hA M γ)) -
          runAlg alg (bellmanOp hA M γ)) := by
  rcases resisting_oracle_pair_lower_bound hk hA hS hγ0 hγ1 alg with
    ⟨M_A, M_B, hVA, hVB, _, hmax⟩
  rcases le_max_iff.mp hmax with hA_ge | hB_ge
  · exact ⟨M_A, hVA, hA_ge⟩
  · exact ⟨M_B, hVB, hB_ge⟩

-- Section 5: Elementary Exponential Bounds (Lemma 5.1) and Disproof of FRL-456 (Corollary 5.2)

def gammaSeq (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 1)

def aSeq (n : ℕ) : ℝ := (1 - 1 / (n : ℝ)) ^ n

lemma gammaSeq_nonneg (k : ℕ) : 0 ≤ gammaSeq k := by
  unfold gammaSeq
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdiv : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by linarith)).mpr hk1
  linarith

lemma gammaSeq_pos {k : ℕ} (hk : 1 ≤ k) : 0 < gammaSeq k := by
  unfold gammaSeq
  have hk1 : (1 : ℝ) < (k : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hdiv : 1 / ((k : ℝ) + 1) < 1 := (div_lt_one (by linarith)).mpr hk1
  linarith

lemma gammaSeq_lt_one (k : ℕ) : gammaSeq k < 1 := by
  unfold gammaSeq
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  linarith

lemma gammaSeq_eq_div (k : ℕ) : gammaSeq k = (k : ℝ) / ((k : ℝ) + 1) := by
  unfold gammaSeq
  have hne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]
  ring

lemma scaled_gammaSeq_bound (k : ℕ) :
    (k : ℝ) * (((1 - gammaSeq k) / 2) * (gammaSeq k) ^ k) = (1 / 2) * aSeq (k + 1) := by
  unfold aSeq
  rw [Nat.cast_add, Nat.cast_one]
  have h1 : 1 - gammaSeq k = 1 / ((k : ℝ) + 1) := by unfold gammaSeq; ring
  have h2 : (1 - 1 / ((k : ℝ) + 1)) = gammaSeq k := rfl
  rw [h1, h2, pow_succ', gammaSeq_eq_div k]
  have hne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]

lemma aSeq_two : aSeq 2 = 1 / 4 := by
  unfold aSeq
  norm_num

lemma aSeq_pos {n : ℕ} (hn : 2 ≤ n) : 0 < aSeq n := by
  unfold aSeq
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hbase : 0 < 1 - 1 / (n : ℝ) := by
    have hdiv : 1 / (n : ℝ) < 1 := (div_lt_one (by linarith)).mpr hn1
    linarith
  exact pow_pos hbase n

-- Lemma 5.1(1): Strict monotonicity via Bernoulli's inequality and lower bound 1/4.
lemma aSeq_strict_mono_step {n : ℕ} (hn : 2 ≤ n) : aSeq n < aSeq (n + 1) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
  set x : ℝ := 1 / ((n : ℝ) ^ 2 - 1)
  have hx_nonneg : 0 ≤ x := by positivity
  have hbase_mul : (1 - 1 / (n : ℝ)) * (1 + x) = 1 - 1 / ((n : ℝ) + 1) := by
    dsimp only [x]
    have h1 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have h2 : (n : ℝ) + 1 ≠ 0 := ne_of_gt hn1_pos
    have h3 : (n : ℝ) ^ 2 - 1 ≠ 0 := ne_of_gt hsq_pos
    field_simp [h1, h2, h3]
    ring
  have hfac : aSeq (n + 1) = aSeq n * ((1 + x) ^ n * ((n : ℝ) / ((n : ℝ) + 1))) := by
    unfold aSeq
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    have hdiv : 1 - 1 / ((n : ℝ) + 1) = (n : ℝ) / ((n : ℝ) + 1) := by
      have h2 : (n : ℝ) + 1 ≠ 0 := ne_of_gt hn1_pos
      field_simp [h2]; ring
    rw [← mul_assoc, ← mul_pow, hbase_mul, hdiv]
  have hbern : 1 + (n : ℝ) * x ≤ (1 + x) ^ n :=
    one_add_mul_le_pow (by linarith) n
  have hstrict : ((n : ℝ) + 1) / (n : ℝ) < 1 + (n : ℝ) * x := by
    dsimp only [x]
    have hlt_frac : 1 / (n : ℝ) < (n : ℝ) / ((n : ℝ) ^ 2 - 1) := by
      rw [div_lt_div_iff₀ hn_pos hsq_pos]
      nlinarith
    have hsplit : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
      have h1 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp [h1]
    have hmul_div : (n : ℝ) * (1 / ((n : ℝ) ^ 2 - 1)) = (n : ℝ) / ((n : ℝ) ^ 2 - 1) := by ring
    linarith
  have hgt_one : 1 < (1 + x) ^ n * ((n : ℝ) / ((n : ℝ) + 1)) := by
    have h1 : ((n : ℝ) + 1) / (n : ℝ) < (1 + x) ^ n := lt_of_lt_of_le hstrict hbern
    have hmul := mul_lt_mul_of_pos_right h1 (div_pos hn_pos hn1_pos)
    have hcancel : ((n : ℝ) + 1) / (n : ℝ) * ((n : ℝ) / ((n : ℝ) + 1)) = 1 := by
      have h1' : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have h2' : (n : ℝ) + 1 ≠ 0 := ne_of_gt hn1_pos
      field_simp [h1', h2']
    linarith
  have ha_pos : 0 < aSeq n := aSeq_pos hn
  rw [hfac]
  exact lt_mul_of_one_lt_right ha_pos hgt_one

lemma aSeq_ge_quarter {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) / 4 ≤ aSeq n := by
  induction n, hn using Nat.le_induction with
  | base => rw [aSeq_two]
  | succ m hm ih => exact le_trans ih (le_of_lt (aSeq_strict_mono_step hm))

-- Lemma 5.1(2): Explicit lower bound k / ((k + 1) * e) < a_{k+1} and limit 1 / e.
lemma aSeq_gt_inv_e {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) / (((k : ℝ) + 1) * Real.exp 1) < aSeq (k + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h1 : 1 + 1 / (k : ℝ) < Real.exp (1 / (k : ℝ)) := by
    have hne : (1 / (k : ℝ)) ≠ 0 := div_ne_zero one_ne_zero (ne_of_gt hk_pos)
    linarith [Real.add_one_lt_exp hne]
  have hpow : (1 + 1 / (k : ℝ)) ^ k < Real.exp 1 := by
    have hnonneg : 0 ≤ 1 + 1 / (k : ℝ) := by positivity
    have hlt := pow_lt_pow_left₀ h1 hnonneg (by omega : k ≠ 0)
    rw [← Real.exp_nat_mul] at hlt
    have hcancel : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_one_div_cancel (ne_of_gt hk_pos)
    rwa [hcancel] at hlt
  have hprod : aSeq (k + 1) * (1 + 1 / (k : ℝ)) ^ k = (k : ℝ) / ((k : ℝ) + 1) := by
    unfold aSeq
    rw [Nat.cast_add, Nat.cast_one, pow_succ', mul_assoc, ← mul_pow]
    have hdiv : 1 - 1 / ((k : ℝ) + 1) = (k : ℝ) / ((k : ℝ) + 1) := by
      have h2 : (k : ℝ) + 1 ≠ 0 := ne_of_gt hk1_pos
      field_simp [h2]; ring
    have hmul_one : (1 - 1 / ((k : ℝ) + 1)) * (1 + 1 / (k : ℝ)) = 1 := by
      have h1' : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      have h2' : (k : ℝ) + 1 ≠ 0 := ne_of_gt hk1_pos
      field_simp [h1', h2']; ring
    rw [hmul_one, hdiv, one_pow, mul_one]
  have ha_pos : 0 < aSeq (k + 1) := aSeq_pos (by omega)
  have hlt_mul : (k : ℝ) / ((k : ℝ) + 1) < aSeq (k + 1) * Real.exp 1 := by
    rw [← hprod]
    exact mul_lt_mul_of_pos_left hpow ha_pos
  rw [div_lt_iff₀ (mul_pos hk1_pos hexp_pos)]
  have hlt2 := (div_lt_iff₀ hk1_pos).mp hlt_mul
  linarith

lemma aSeq_le_inv_e (k : ℕ) : aSeq (k + 1) ≤ 1 / Real.exp 1 := by
  unfold aSeq
  rw [Nat.cast_add, Nat.cast_one]
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hbase_nonneg : 0 ≤ 1 - 1 / ((k : ℝ) + 1) := gammaSeq_nonneg k
  have hle : 1 - 1 / ((k : ℝ) + 1) ≤ Real.exp (-(1 / ((k : ℝ) + 1))) := by
    have h := Real.add_one_le_exp (-(1 / ((k : ℝ) + 1)))
    linarith
  have hpow := pow_le_pow_left₀ hbase_nonneg hle (k + 1)
  rw [← Real.exp_nat_mul] at hpow
  have harg : ((k + 1 : ℕ) : ℝ) * -(1 / ((k : ℝ) + 1)) = -1 := by
    rw [Nat.cast_add, Nat.cast_one]
    have hne : (k : ℝ) + 1 ≠ 0 := ne_of_gt hk1_pos
    field_simp [hne]
  rw [harg, Real.exp_neg, ← one_div] at hpow
  exact hpow

lemma tendsto_aSeq_succ :
    Filter.Tendsto (fun k : ℕ => aSeq (k + 1)) Filter.atTop (nhds (1 / Real.exp 1)) := by
  have hlo_tendsto :
      Filter.Tendsto (fun k : ℕ => (k : ℝ) / (((k : ℝ) + 1) * Real.exp 1))
        Filter.atTop (nhds (1 / Real.exp 1)) := by
    have hrew : (fun k : ℕ => (k : ℝ) / (((k : ℝ) + 1) * Real.exp 1)) =
        (fun k : ℕ => (1 - 1 / ((k : ℝ) + 1)) * (1 / Real.exp 1)) := by
      funext k
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have he : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
      field_simp [hk1, he]
      ring
    rw [hrew]
    have h1 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 1))
        Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Filter.Tendsto (fun k : ℕ => (1 - 1 / ((k : ℝ) + 1)) * (1 / Real.exp 1))
        Filter.atTop (nhds ((1 - 0) * (1 / Real.exp 1))) :=
      h1.mul tendsto_const_nhds
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tendsto tendsto_const_nhds ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨1, fun k hk => le_of_lt (aSeq_gt_inv_e hk)⟩
  · exact Filter.Eventually.of_forall aSeq_le_inv_e

-- Worst-case Bellman residual in ENNReal (handling unbounded algorithms faithfully).
def mdpResidual {k S A : ℕ} (hA : 0 < A) (alg : DetAlg k S) (M : MDP S A) : ℝ :=
  let u := runAlg alg (bellmanOp hA M (gammaSeq k))
  supNorm (bellmanOp hA M (gammaSeq k) u - u)

def worstResidual (alg : UniformDetAlg) (k : ℕ) : ENNReal :=
  if 1 ≤ k then
    ⨆ (S : ℕ) (_ : 0 < S) (A : ℕ) (hA : 0 < A) (M : MDP S A)
      (_ : supNorm (optValue hA M (gammaSeq k) (gammaSeq_nonneg k) (gammaSeq_lt_one k)) ≤ 1),
      ENNReal.ofReal (mdpResidual hA (alg k S A) M)
  else 0

-- Corollary 5.2(1): Pointwise hard instance for every k >= 1, S >= 3*2^k - 2, A >= 1.
theorem exists_hard_instance_at_gammaSeq (alg : UniformDetAlg) {k S A : ℕ}
    (hk : 1 ≤ k) (hS : 3 * 2 ^ k - 2 ≤ S) (hA : 0 < A) :
    ∃ M : MDP S A,
      supNorm (optValue hA M (gammaSeq k) (gammaSeq_nonneg k) (gammaSeq_lt_one k)) = 1 ∧
      (1 / 2) * aSeq (k + 1) ≤ (k : ℝ) * mdpResidual hA (alg k S A) M ∧
      (1 / 8 : ℝ) ≤ (k : ℝ) * mdpResidual hA (alg k S A) M := by
  rcases resisting_oracle_single_lower_bound hk hA hS (gammaSeq_pos hk) (gammaSeq_lt_one k)
      (alg k S A) with ⟨M, hV, hres⟩
  have hmul : (k : ℝ) * (((1 - gammaSeq k) / 2) * (gammaSeq k) ^ k) ≤
      (k : ℝ) * mdpResidual hA (alg k S A) M :=
    mul_le_mul_of_nonneg_left hres (Nat.cast_nonneg k)
  rw [scaled_gammaSeq_bound k] at hmul
  have hquarter : (1 / 4 : ℝ) ≤ aSeq (k + 1) := aSeq_ge_quarter (by omega)
  refine ⟨M, hV, hmul, by linarith⟩

-- Corollary 5.2(2): Worst-case ENNReal residual lower bounds for all k >= 1.
theorem worstResidual_lower_bound (alg : UniformDetAlg) {k : ℕ} (hk : 1 ≤ k) :
    ENNReal.ofReal ((1 / 2) * aSeq (k + 1)) ≤ (k : ENNReal) * worstResidual alg k ∧
    ENNReal.ofReal (1 / 8) ≤ (k : ENNReal) * worstResidual alg k := by
  let S : ℕ := 3 * 2 ^ k - 2
  have hS_pos : 0 < S := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    dsimp only [S]; omega
  rcases exists_hard_instance_at_gammaSeq alg hk (le_refl S) Nat.one_pos with
    ⟨M, hV, hbound1, hbound2⟩
  have hle_sup : ENNReal.ofReal (mdpResidual Nat.one_pos (alg k S 1) M) ≤ worstResidual alg k := by
    unfold worstResidual
    simp only [hk, ↓reduceIte]
    refine le_trans ?_ (le_iSup (fun S' : ℕ => ⨆ (_ : 0 < S') (A : ℕ) (hA : 0 < A) (M' : MDP S' A)
      (_ : supNorm (optValue hA M' (gammaSeq k) (gammaSeq_nonneg k) (gammaSeq_lt_one k)) ≤ 1),
      ENNReal.ofReal (mdpResidual hA (alg k S' A) M')) S)
    refine le_trans ?_ (le_iSup (fun _ : 0 < S => ⨆ (A : ℕ) (hA : 0 < A) (M' : MDP S A)
      (_ : supNorm (optValue hA M' (gammaSeq k) (gammaSeq_nonneg k) (gammaSeq_lt_one k)) ≤ 1),
      ENNReal.ofReal (mdpResidual hA (alg k S A) M')) hS_pos)
    refine le_trans ?_ (le_iSup (fun A : ℕ => ⨆ (hA : 0 < A) (M' : MDP S A)
      (_ : supNorm (optValue hA M' (gammaSeq k) (gammaSeq_nonneg k) (gammaSeq_lt_one k)) ≤ 1),
      ENNReal.ofReal (mdpResidual hA (alg k S A) M')) 1)
    refine le_trans ?_ (le_iSup (fun hA : 0 < 1 => ⨆ (M' : MDP S 1)
      (_ : supNorm (optValue hA M' (gammaSeq k) (gammaSeq_nonneg k) (gammaSeq_lt_one k)) ≤ 1),
      ENNReal.ofReal (mdpResidual hA (alg k S 1) M')) Nat.one_pos)
    refine le_trans ?_ (le_iSup (fun M' : MDP S 1 =>
      ⨆ (_ : supNorm (optValue Nat.one_pos M' (gammaSeq k) (gammaSeq_nonneg k) (gammaSeq_lt_one k)) ≤ 1),
      ENNReal.ofReal (mdpResidual Nat.one_pos (alg k S 1) M')) M)
    exact le_iSup (fun _ : supNorm (optValue Nat.one_pos M (gammaSeq k) (gammaSeq_nonneg k)
      (gammaSeq_lt_one k)) ≤ 1 =>
      ENNReal.ofReal (mdpResidual Nat.one_pos (alg k S 1) M)) (le_of_eq hV)
  have hmul : ENNReal.ofReal ((k : ℝ) * mdpResidual Nat.one_pos (alg k S 1) M) ≤
      (k : ENNReal) * worstResidual alg k := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
    exact mul_le_mul_left' hle_sup (k : ENNReal)
  exact ⟨le_trans (ENNReal.ofReal_le_ofReal hbound1) hmul,
    le_trans (ENNReal.ofReal_le_ofReal hbound2) hmul⟩

-- Corollary 5.2(3): Asymptotic liminf lower bound 1 / (2e) in ENNReal.
theorem liminf_worstResidual_ge (alg : UniformDetAlg) :
    ENNReal.ofReal (1 / (2 * Real.exp 1)) ≤
      Filter.liminf (fun k : ℕ => (k : ENNReal) * worstResidual alg k) Filter.atTop := by
  have htend :
      Filter.Tendsto (fun k : ℕ => ENNReal.ofReal ((1 / 2) * aSeq (k + 1)))
        Filter.atTop (nhds (ENNReal.ofReal (1 / (2 * Real.exp 1)))) := by
    have hreal : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) * aSeq (k + 1))
        Filter.atTop (nhds (1 / (2 * Real.exp 1))) := by
      have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul tendsto_aSeq_succ
      have heq : (1 / 2 : ℝ) * (1 / Real.exp 1) = 1 / (2 * Real.exp 1) := by ring
      rwa [heq] at h
    exact (ENNReal.continuous_ofReal.tendsto _).comp hreal
  rw [← htend.liminf_eq]
  exact Filter.liminf_le_liminf
    (Filter.eventually_atTop.mpr ⟨1, fun k hk => (worstResidual_lower_bound alg hk).1⟩)

-- Corollary 5.2(4): Direct refutation of lim_{k -> infty} k * sup ||T_{gamma_k} u_k - u_k||_infty = 0.
theorem not_tendsto_worstResidual_zero (alg : UniformDetAlg) :
    ¬ Filter.Tendsto (fun k : ℕ => (k : ENNReal) * worstResidual alg k) Filter.atTop (nhds 0) := by
  intro htend
  have hlim := liminf_worstResidual_ge alg
  rw [htend.liminf_eq] at hlim
  have hpos : (0 : ENNReal) < ENNReal.ofReal (1 / (2 * Real.exp 1)) := by
    rw [ENNReal.ofReal_pos]
    positivity
  exact not_lt_of_ge hlim hpos

-- Corollary 5.2(5): Refutation of any real upper-bound sequence epsilon_k = o(1/k).
theorem not_exists_little_o_upper_bound (alg : UniformDetAlg) :
    ¬ ∃ ε : ℕ → ℝ,
      Filter.Tendsto (fun k : ℕ => (k : ℝ) * ε k) Filter.atTop (nhds 0) ∧
      ∀ (k : ℕ), 1 ≤ k → ∀ (S : ℕ), 0 < S → ∀ (A : ℕ) (hA : 0 < A) (M : MDP S A),
        supNorm (optValue hA M (gammaSeq k) (gammaSeq_nonneg k) (gammaSeq_lt_one k)) ≤ 1 →
        mdpResidual hA (alg k S A) M ≤ ε k := by
  rintro ⟨ε, htend, hbound⟩
  have hev : ∀ᶠ k : ℕ in Filter.atTop, (1 / 8 : ℝ) ≤ (k : ℝ) * ε k := by
    refine Filter.eventually_atTop.mpr ⟨1, fun k hk => ?_⟩
    let S : ℕ := 3 * 2 ^ k - 2
    have hS_pos : 0 < S := by
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      dsimp only [S]; omega
    rcases exists_hard_instance_at_gammaSeq alg hk (le_refl S) Nat.one_pos with ⟨M, hV, _, hge⟩
    have hε := hbound k hk S hS_pos 1 Nat.one_pos M (le_of_eq hV)
    exact le_trans hge (mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg k))
  have hle : (1 / 8 : ℝ) ≤ 0 := ge_of_tendsto htend hev
  linarith

end

namespace Certificate

-- Target 1: Proposition 1.2 (Bellman contraction & unique fixed point) and Lemma 1.4 (Indistinguishability).
def contractionAndIndistinguishability : Prop :=
  (∀ (S A : ℕ) (hA : 0 < A) (M : MDP S A) (γ : ℝ), 0 ≤ γ → γ < 1 →
    (∀ u v : Fin S → ℝ,
      supNorm (bellmanOp hA M γ u - bellmanOp hA M γ v) ≤ γ * supNorm (u - v)) ∧
    (∃! V : Fin S → ℝ, bellmanOp hA M γ V = V)) ∧
  (∀ (k S : ℕ) (σ : ℕ → Type) (alg : DetAlg k S) (O : ResistingOracle k S σ)
      (T : (Fin S → ℝ) → (Fin S → ℝ)),
    (∀ τ : Fin k, τ.1 < (interRun alg O).stopStep →
      T ((interRun alg O).queries τ) = (interRun alg O).responses τ) →
    runAlg alg T = interOutput alg O)

theorem checkedContractionAndIndistinguishability : contractionAndIndistinguishability :=
  ⟨fun _ _ hA M _ hγ0 hγ1 =>
     ⟨fun u v => bellmanOp_contraction hA M hγ0 u v,
      existsUnique_bellmanOp_fixedPoint hA M hγ0 hγ1⟩,
   fun _ _ _ alg O T hagree => indistinguishability alg O T hagree⟩

-- Target 2: Lemma 2.1 (One-Step Halving and Matching Lemma).
def halvingMatching : Prop :=
  ∀ (S m : ℕ) (_ : 1 ≤ m)
    (G : Fin (2 * m) → Set (Fin S))
    (_ : Pairwise (fun i j => Disjoint (G i) (G j)))
    (ν : Fin (2 * m) → Fin S → ℝ)
    (_ : ∀ i : Fin (2 * m), IsProbDist (ν i) ∧ SupportedOn (ν i) (G i))
    (v : Fin S → ℝ),
    ∃ (c : ℝ) (G' : Fin m → Set (Fin S)) (ν' : Fin m → Fin S → ℝ),
      Pairwise (fun i j => Disjoint (G' i) (G' j)) ∧
      (⋃ j : Fin m, G' j) = (⋃ i : Fin (2 * m), G i) ∧
      (∀ j : Fin m, IsProbDist (ν' j) ∧ SupportedOn (ν' j) (G' j)) ∧
      (∀ j : Fin m, inner (ν' j) v = c) ∧
      (∀ (w : Fin S → ℝ) (c' : ℝ),
        (∀ i : Fin (2 * m), inner (ν i) w = c') → ∀ j : Fin m, inner (ν' j) w = c')

theorem checkedHalvingMatching : halvingMatching :=
  fun _ _ hm G hG ν hν v => halving_matching_lemma hm G hG ν hν v

-- Target 3: Lemma 3.1 (Chain-vs-Absorbing Residual Lower Bound and Exact Sharpness).
def chainVsAbsorbing : Prop :=
  ∀ (k S A : ℕ) (hk : 1 ≤ k) (hA : 0 < A) (P : ChainPartition k S)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1),
    optValue hA (chainMDP_A hk A P γ hγ0 (le_of_lt hγ1)) γ hγ0 hγ1 = chainValA P γ ∧
    optValue hA (chainMDP_B hk A P γ hγ0 (le_of_lt hγ1)) γ hγ0 hγ1 = chainValB P γ ∧
    supNorm (optValue hA (chainMDP_A hk A P γ hγ0 (le_of_lt hγ1)) γ hγ0 hγ1) = 1 ∧
    supNorm (optValue hA (chainMDP_B hk A P γ hγ0 (le_of_lt hγ1)) γ hγ0 hγ1) = 1 ∧
    (∀ u : Fin S → ℝ,
      ((1 - γ) / 2) * γ ^ k ≤
        max (supNorm (bellmanOp hA (chainMDP_A hk A P γ hγ0 (le_of_lt hγ1)) γ u - u))
            (supNorm (bellmanOp hA (chainMDP_B hk A P γ hγ0 (le_of_lt hγ1)) γ u - u))) ∧
    supNorm (bellmanOp hA (chainMDP_A hk A P γ hγ0 (le_of_lt hγ1)) γ (chainSharpVec P γ) -
      chainSharpVec P γ) = ((1 - γ) / 2) * γ ^ k ∧
    supNorm (bellmanOp hA (chainMDP_B hk A P γ hγ0 (le_of_lt hγ1)) γ (chainSharpVec P γ) -
      chainSharpVec P γ) = ((1 - γ) / 2) * γ ^ k

theorem checkedChainVsAbsorbing : chainVsAbsorbing := by
  intro k S A hk hA P γ hγ0 hγ1
  have hVA := optValue_chainMDP_A hk hA P hγ0 hγ1
  have hVB := optValue_chainMDP_B hk hA P hγ0 hγ1
  rcases chain_residual_sharp hk hA P hγ0 hγ1 with ⟨hshA, hshB⟩
  refine ⟨hVA, hVB, ?_, ?_, fun u => chain_residual_lower_bound hk hA P hγ0 hγ1 u, hshA, hshB⟩
  · rw [hVA]; exact supNorm_chainValA hk P hγ0 (le_of_lt hγ1)
  · rw [hVB]; exact supNorm_chainValB hk P hγ0 (le_of_lt hγ1)

-- Target 4: Theorem 4.1 (Online Resisting Oracle General-Discount Lower Bound).
def resistingOracleLowerBound : Prop :=
  (∀ (k S A : ℕ) (_ : 1 ≤ k) (hA : 0 < A) (_ : 3 * 2 ^ k - 2 ≤ S)
      (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (alg : DetAlg k S),
    ∃ (M_A M_B : MDP S A),
      supNorm (optValue hA M_A γ (le_of_lt hγ0) hγ1) = 1 ∧
      supNorm (optValue hA M_B γ (le_of_lt hγ0) hγ1) = 1 ∧
      runAlg alg (bellmanOp hA M_A γ) = runAlg alg (bellmanOp hA M_B γ) ∧
      ((1 - γ) / 2) * γ ^ k ≤
        max (supNorm (bellmanOp hA M_A γ (runAlg alg (bellmanOp hA M_A γ)) -
              runAlg alg (bellmanOp hA M_A γ)))
            (supNorm (bellmanOp hA M_B γ (runAlg alg (bellmanOp hA M_B γ)) -
              runAlg alg (bellmanOp hA M_B γ)))) ∧
  (∀ (k S A : ℕ) (_ : 1 ≤ k) (hA : 0 < A) (_ : 3 * 2 ^ k - 2 ≤ S)
      (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (alg : DetAlg k S),
    ∃ M : MDP S A,
      supNorm (optValue hA M γ (le_of_lt hγ0) hγ1) = 1 ∧
      ((1 - γ) / 2) * γ ^ k ≤
        supNorm (bellmanOp hA M γ (runAlg alg (bellmanOp hA M γ)) -
          runAlg alg (bellmanOp hA M γ)))

theorem checkedResistingOracleLowerBound : resistingOracleLowerBound :=
  ⟨fun _ _ _ hk hA hS _ hγ0 hγ1 alg => resisting_oracle_pair_lower_bound hk hA hS hγ0 hγ1 alg,
   fun _ _ _ hk hA hS _ hγ0 hγ1 alg => resisting_oracle_single_lower_bound hk hA hS hγ0 hγ1 alg⟩

-- Target 5: Lemma 5.1 (Monotonicity, 1/4 bound, and 1/e asymptotics of (1 - 1/n)^n).
def elementaryExpBounds : Prop :=
  (∀ n : ℕ, 2 ≤ n → aSeq n < aSeq (n + 1)) ∧
  (∀ n : ℕ, 2 ≤ n → (1 : ℝ) / 4 ≤ aSeq n) ∧
  (∀ k : ℕ, 1 ≤ k → (k : ℝ) / (((k : ℝ) + 1) * Real.exp 1) < aSeq (k + 1)) ∧
  Filter.Tendsto (fun k : ℕ => aSeq (k + 1)) Filter.atTop (nhds (1 / Real.exp 1))

theorem checkedElementaryExpBounds : elementaryExpBounds :=
  ⟨fun _ hn => aSeq_strict_mono_step hn,
   fun _ hn => aSeq_ge_quarter hn,
   fun _ hk => aSeq_gt_inv_e hk,
   tendsto_aSeq_succ⟩

-- Target 6: Corollary 5.2 (Full Disproof of FRL-456).
def mainDisproof : Prop :=
  ∀ alg : UniformDetAlg,
    (∀ (k S A : ℕ), 1 ≤ k → 3 * 2 ^ k - 2 ≤ S → (hA : 0 < A) →
      ∃ M : MDP S A,
        supNorm (optValue hA M (gammaSeq k) (gammaSeq_nonneg k) (gammaSeq_lt_one k)) = 1 ∧
        (1 / 2) * aSeq (k + 1) ≤ (k : ℝ) * mdpResidual hA (alg k S A) M ∧
        (1 / 8 : ℝ) ≤ (k : ℝ) * mdpResidual hA (alg k S A) M) ∧
    (∀ k : ℕ, 1 ≤ k →
      ENNReal.ofReal ((1 / 2) * aSeq (k + 1)) ≤ (k : ENNReal) * worstResidual alg k ∧
      ENNReal.ofReal (1 / 8) ≤ (k : ENNReal) * worstResidual alg k) ∧
    ENNReal.ofReal (1 / (2 * Real.exp 1)) ≤
      Filter.liminf (fun k : ℕ => (k : ENNReal) * worstResidual alg k) Filter.atTop ∧
    ¬ Filter.Tendsto (fun k : ℕ => (k : ENNReal) * worstResidual alg k) Filter.atTop (nhds 0) ∧
    ¬ ∃ ε : ℕ → ℝ,
      Filter.Tendsto (fun k : ℕ => (k : ℝ) * ε k) Filter.atTop (nhds 0) ∧
      ∀ (k : ℕ), 1 ≤ k → ∀ (S : ℕ), 0 < S → ∀ (A : ℕ) (hA : 0 < A) (M : MDP S A),
        supNorm (optValue hA M (gammaSeq k) (gammaSeq_nonneg k) (gammaSeq_lt_one k)) ≤ 1 →
        mdpResidual hA (alg k S A) M ≤ ε k

theorem checkedMainDisproof : mainDisproof := fun alg =>
  ⟨fun _ _ _ hk hS hA => exists_hard_instance_at_gammaSeq alg hk hS hA,
   fun _ hk => worstResidual_lower_bound alg hk,
   liminf_worstResidual_ge alg,
   not_tendsto_worstResidual_zero alg,
   not_exists_little_o_upper_bound alg⟩

end Certificate

end FrontierRL.BellmanQueries456

-- Public target comparisons and axiom reports.
example : FrontierRL.BellmanQueries456.Certificate.contractionAndIndistinguishability := FrontierRL.BellmanQueries456.Certificate.checkedContractionAndIndistinguishability
#print axioms FrontierRL.BellmanQueries456.Certificate.checkedContractionAndIndistinguishability
example : FrontierRL.BellmanQueries456.Certificate.halvingMatching := FrontierRL.BellmanQueries456.Certificate.checkedHalvingMatching
#print axioms FrontierRL.BellmanQueries456.Certificate.checkedHalvingMatching
example : FrontierRL.BellmanQueries456.Certificate.chainVsAbsorbing := FrontierRL.BellmanQueries456.Certificate.checkedChainVsAbsorbing
#print axioms FrontierRL.BellmanQueries456.Certificate.checkedChainVsAbsorbing
example : FrontierRL.BellmanQueries456.Certificate.resistingOracleLowerBound := FrontierRL.BellmanQueries456.Certificate.checkedResistingOracleLowerBound
#print axioms FrontierRL.BellmanQueries456.Certificate.checkedResistingOracleLowerBound
example : FrontierRL.BellmanQueries456.Certificate.elementaryExpBounds := FrontierRL.BellmanQueries456.Certificate.checkedElementaryExpBounds
#print axioms FrontierRL.BellmanQueries456.Certificate.checkedElementaryExpBounds
example : FrontierRL.BellmanQueries456.Certificate.mainDisproof := FrontierRL.BellmanQueries456.Certificate.checkedMainDisproof
#print axioms FrontierRL.BellmanQueries456.Certificate.checkedMainDisproof

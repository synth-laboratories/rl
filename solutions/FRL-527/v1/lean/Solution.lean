-- FrontierRL FRL-527: Disproof of convergence under exact forward-backward refitting
-- Standalone Lean 4.24.0 + Mathlib formalization.
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false

namespace FrontierRL.ForwardBackward527

open scoped BigOperators
open Filter

-- ---------------------------------------------------------------------------
-- Section 1: Exact Problem Formalization (FRL-527)
-- ---------------------------------------------------------------------------

-- First maximizer of a real-valued function on `Fin n` (with canonical linear order).
noncomputable def firstArgmax {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) : Fin n := by
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let M : ℝ := (Finset.univ.image f).max' (hne.image f)
  let S : Finset (Fin n) := Finset.univ.filter (fun a => f a = M)
  have hSne : S.Nonempty := by
    have hMmem : M ∈ Finset.univ.image f := Finset.max'_mem _ _
    rcases Finset.mem_image.mp hMmem with ⟨a, _, ha⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  exact S.min' hSne

lemma firstArgmax_ge {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) (b : Fin n) :
    f b ≤ f (firstArgmax hn f) := by
  classical
  unfold firstArgmax
  set hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set M : ℝ := (Finset.univ.image f).max' (hne.image f)
  set S : Finset (Fin n) := Finset.univ.filter (fun a => f a = M)
  have hSne : S.Nonempty := by
    have hMmem : M ∈ Finset.univ.image f := Finset.max'_mem _ _
    rcases Finset.mem_image.mp hMmem with ⟨a, _, ha⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  have hmin_mem : S.min' hSne ∈ S := Finset.min'_mem S hSne
  have hval : f (S.min' hSne) = M := (Finset.mem_filter.mp hmin_mem).2
  rw [hval]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem f (Finset.mem_univ b))

lemma firstArgmax_le_of_eq {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) (b : Fin n)
    (hb : f b = f (firstArgmax hn f)) : firstArgmax hn f ≤ b := by
  classical
  unfold firstArgmax at hb ⊢
  set hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set M : ℝ := (Finset.univ.image f).max' (hne.image f)
  set S : Finset (Fin n) := Finset.univ.filter (fun a => f a = M)
  have hSne : S.Nonempty := by
    have hMmem : M ∈ Finset.univ.image f := Finset.max'_mem _ _
    rcases Finset.mem_image.mp hMmem with ⟨a, _, ha⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  have hmin_mem : S.min' hSne ∈ S := Finset.min'_mem S hSne
  have hval : f (S.min' hSne) = M := (Finset.mem_filter.mp hmin_mem).2
  have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb.trans hval⟩
  exact Finset.min'_le S b hbS

lemma firstArgmax_eq_iff {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) (a₀ : Fin n) :
    firstArgmax hn f = a₀ ↔
      (∀ b : Fin n, f b ≤ f a₀) ∧ (∀ b : Fin n, f b = f a₀ → a₀ ≤ b) := by
  constructor
  · intro h
    subst h
    exact ⟨firstArgmax_ge hn f, firstArgmax_le_of_eq hn f⟩
  · rintro ⟨hmax, hfirst⟩
    have h1 : f (firstArgmax hn f) ≤ f a₀ := hmax (firstArgmax hn f)
    have h2 : f a₀ ≤ f (firstArgmax hn f) := firstArgmax_ge hn f a₀
    have heq : f (firstArgmax hn f) = f a₀ := le_antisymm h1 h2
    have hle1 : firstArgmax hn f ≤ a₀ := firstArgmax_le_of_eq hn f a₀ heq.symm
    have hle2 : a₀ ≤ firstArgmax hn f := hfirst (firstArgmax hn f) heq
    exact le_antisymm hle1 hle2

lemma firstArgmax_eq_of_strict {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) (a₀ : Fin n)
    (hstrict : ∀ b : Fin n, b ≠ a₀ → f b < f a₀) : firstArgmax hn f = a₀ := by
  rw [firstArgmax_eq_iff]
  refine ⟨fun b => ?_, fun b hb => ?_⟩
  · by_cases h : b = a₀
    · subst h; exact le_rfl
    · exact le_of_lt (hstrict b h)
  · by_cases h : b = a₀
    · subst h; exact le_rfl
    · exfalso; exact ne_of_lt (hstrict b h) hb

lemma firstArgmax_eq_zero_of_const {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) (c : ℝ)
    (hconst : ∀ b : Fin n, f b = c) : firstArgmax hn f = ⟨0, hn⟩ := by
  rw [firstArgmax_eq_iff]
  refine ⟨fun b => by rw [hconst b, hconst ⟨0, hn⟩], fun b _ => Nat.zero_le b.val⟩

lemma firstArgmax_fin1 (f : Fin 1 → ℝ) : firstArgmax (by decide) f = 0 :=
  Subsingleton.elim _ _

-- Finite discounted MDP with positive weights, rank `r < |X|`, and finite nonempty task set `Z`.
structure FBInstance where
  nS : ℕ
  hnS : 0 < nS
  nA : ℕ
  hnA : 0 < nA
  r : ℕ
  hr_pos : 0 < r
  hr_lt : r < nS * nA
  nZ : ℕ
  hnZ : 0 < nZ
  P : (Fin nS × Fin nA) → Fin nS → ℝ
  P_nonneg : ∀ x s', 0 ≤ P x s'
  P_sum : ∀ x, ∑ s' : Fin nS, P x s' = 1
  γ : ℝ
  γ_pos : 0 < γ
  γ_lt : γ < 1
  d : (Fin nS × Fin nA) → ℝ
  d_pos : ∀ x, 0 < d x
  d_sum : ∑ x : Fin nS × Fin nA, d x = 1
  ρ : (Fin nS × Fin nA) → ℝ
  ρ_pos : ∀ x, 0 < ρ x
  ρ_sum : ∑ x : Fin nS × Fin nA, ρ x = 1
  task : Fin nZ → (Fin r → ℝ)
  task_inj : Function.Injective task
  q : Fin nZ → ℝ
  q_pos : ∀ z, 0 < q z
  q_sum : ∑ z : Fin nZ, q z = 1

abbrev StatePair (inst : FBInstance) := Fin inst.nS × Fin inst.nA

@[ext]
structure FBTable (inst : FBInstance) where
  F : StatePair inst → Fin inst.nZ → (Fin inst.r → ℝ)
  B : StatePair inst → (Fin inst.r → ℝ)

def AdmissibleB (inst : FBInstance) (B : StatePair inst → (Fin inst.r → ℝ)) : Prop :=
  ∀ i j : Fin inst.r,
    ∑ y : StatePair inst, inst.ρ y * B y i * B y j = (if i = j then 1 else 0)

def Admissible (inst : FBInstance) (tb : FBTable inst) : Prop :=
  AdmissibleB inst tb.B

def actionScore (inst : FBInstance) (tb : FBTable inst) (s : Fin inst.nS)
    (z : Fin inst.nZ) (a : Fin inst.nA) : ℝ :=
  dotProduct (tb.F (s, a) z) (inst.task z)

noncomputable def greedyPolicy (inst : FBInstance) (tb : FBTable inst)
    (s : Fin inst.nS) (z : Fin inst.nZ) : Fin inst.nA :=
  firstArgmax inst.hnA (actionScore inst tb s z)

def predG (inst : FBInstance) (tb : FBTable inst)
    (x : StatePair inst) (z : Fin inst.nZ) (y : StatePair inst) : ℝ :=
  dotProduct (tb.F x z) (tb.B y)

noncomputable def targetHWithPolicy (inst : FBInstance) (tb : FBTable inst)
    (π : Fin inst.nS → Fin inst.nZ → Fin inst.nA)
    (x : StatePair inst) (z : Fin inst.nZ) (y : StatePair inst) : ℝ :=
  (if x = y then (1 - inst.γ) / inst.ρ y else 0) +
    inst.γ * ∑ s' : Fin inst.nS, inst.P x s' * predG inst tb (s', π s' z) z y

noncomputable def targetH (inst : FBInstance) (tb : FBTable inst)
    (x : StatePair inst) (z : Fin inst.nZ) (y : StatePair inst) : ℝ :=
  targetHWithPolicy inst tb (greedyPolicy inst tb) x z y

noncomputable def refitLoss (inst : FBInstance) (cur cand : FBTable inst) : ℝ :=
  ∑ x : StatePair inst, ∑ z : Fin inst.nZ, ∑ y : StatePair inst,
    inst.d x * inst.q z * inst.ρ y *
      (dotProduct (cand.F x z) (cand.B y) - targetH inst cur x z y) ^ 2

def GlobalMin (inst : FBInstance) (cur cand : FBTable inst) : Prop :=
  Admissible inst cand ∧
    ∀ other : FBTable inst, Admissible inst other →
      refitLoss inst cur cand ≤ refitLoss inst cur other

def BStepSq (inst : FBInstance) (tb₁ tb₂ : FBTable inst) : ℝ :=
  ∑ y : StatePair inst, ∑ i : Fin inst.r, (tb₂.B y i - tb₁.B y i) ^ 2

def FStepSq (inst : FBInstance) (tb₁ tb₂ : FBTable inst) : ℝ :=
  ∑ x : StatePair inst, ∑ z : Fin inst.nZ, ∑ i : Fin inst.r, (tb₂.F x z i - tb₁.F x z i) ^ 2

def GStepSq (inst : FBInstance) (tb₁ tb₂ : FBTable inst) : ℝ :=
  ∑ x : StatePair inst, ∑ z : Fin inst.nZ, ∑ y : StatePair inst,
    (predG inst tb₂ x z y - predG inst tb₁ x z y) ^ 2

def changeSq (inst : FBInstance) (cur cand : FBTable inst) : ℝ :=
  FStepSq inst cur cand + BStepSq inst cur cand

def RefitOp (inst : FBInstance) (cur : FBTable inst) : Set (FBTable inst) :=
  { cand | GlobalMin inst cur cand ∧
      ∀ other : FBTable inst, GlobalMin inst cur other →
        changeSq inst cur cand ≤ changeSq inst cur other }

def AllowedSeq (inst : FBInstance) (seq : ℕ → FBTable inst) : Prop :=
  Admissible inst (seq 0) ∧ ∀ k : ℕ, seq (k + 1) ∈ RefitOp inst (seq k)

def ConvergesTable (inst : FBInstance) (seq : ℕ → FBTable inst) (lim : FBTable inst) : Prop :=
  (∀ x z i, Tendsto (fun k => (seq k).F x z i) atTop (nhds (lim.F x z i))) ∧
  (∀ y i, Tendsto (fun k => (seq k).B y i) atTop (nhds (lim.B y i)))

def ConvergesProd (inst : FBInstance) (seq : ℕ → FBTable inst)
    (Glim : StatePair inst → Fin inst.nZ → StatePair inst → ℝ) : Prop :=
  ∀ x z y, Tendsto (fun k => predG inst (seq k) x z y) atTop (nhds (Glim x z y))

-- Exact universal convergence statement asked by FRL-527.
def UniversalConvergence : Prop :=
  ∀ (inst : FBInstance) (init : FBTable inst),
    Admissible inst init →
    ∀ (seq : ℕ → FBTable inst),
      seq 0 = init →
      AllowedSeq inst seq →
      ∃ lim : FBTable inst,
        ConvergesTable inst seq lim ∧ lim ∈ RefitOp inst lim

-- Elementary non-convergence criteria from positive constant step sizes.
lemma tendsto_sq_diff_zero {f : ℕ → ℝ} {L : ℝ} (h : Tendsto f atTop (nhds L)) :
    Tendsto (fun k => (f (k + 1) - f k) ^ 2) atTop (nhds 0) := by
  have hshift : Tendsto (fun k => f (k + 1)) atTop (nhds L) :=
    h.comp (tendsto_add_atTop_nat 1)
  have hsub : Tendsto (fun k => f (k + 1) - f k) atTop (nhds (L - L)) := hshift.sub h
  rw [sub_self] at hsub
  simpa using hsub.pow 2

lemma tendsto_finset_sum_zero {ι : Type*} [Fintype ι] {f : ι → ℕ → ℝ}
    (hf : ∀ i, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun k => ∑ i : ι, f i k) atTop (nhds 0) := by
  have h := tendsto_finset_sum (Finset.univ : Finset ι) (fun i _ => hf i)
  rwa [Finset.sum_const_zero] at h

lemma not_convergesTable_of_const_BStepSq (inst : FBInstance) (seq : ℕ → FBTable inst)
    {c : ℝ} (hc : 0 < c) (hstep : ∀ k : ℕ, BStepSq inst (seq k) (seq (k + 1)) = c) :
    ¬ ∃ lim : FBTable inst, ConvergesTable inst seq lim := by
  rintro ⟨lim, _, hB⟩
  have h0 := fun y i => tendsto_sq_diff_zero (hB y i)
  have h1 := fun y => tendsto_finset_sum_zero (h0 y)
  have hzero : Tendsto (fun k => BStepSq inst (seq k) (seq (k + 1))) atTop (nhds 0) :=
    tendsto_finset_sum_zero h1
  have hconst : Tendsto (fun k => BStepSq inst (seq k) (seq (k + 1))) atTop (nhds c) :=
    tendsto_const_nhds.congr (fun k => (hstep k).symm)
  exact ne_of_gt hc (tendsto_nhds_unique hconst hzero)

lemma not_convergesProd_of_const_GStepSq (inst : FBInstance) (seq : ℕ → FBTable inst)
    {c : ℝ} (hc : 0 < c) (hstep : ∀ k : ℕ, GStepSq inst (seq k) (seq (k + 1)) = c) :
    ¬ ∃ Glim : StatePair inst → Fin inst.nZ → StatePair inst → ℝ,
        ConvergesProd inst seq Glim := by
  rintro ⟨Glim, hG⟩
  have h0 := fun x z y => tendsto_sq_diff_zero (hG x z y)
  have h1 := fun x z => tendsto_finset_sum_zero (h0 x z)
  have h2 := fun x => tendsto_finset_sum_zero (h1 x)
  have hzero : Tendsto (fun k => GStepSq inst (seq k) (seq (k + 1))) atTop (nhds 0) :=
    tendsto_finset_sum_zero h2
  have hconst : Tendsto (fun k => GStepSq inst (seq k) (seq (k + 1))) atTop (nhds c) :=
    tendsto_const_nhds.congr (fun k => (hstep k).symm)
  exact ne_of_gt hc (tendsto_nhds_unique hconst hzero)

end FrontierRL.ForwardBackward527

namespace FrontierRL.ForwardBackward527

open scoped BigOperators

-- ---------------------------------------------------------------------------
-- Section 2: Core Elementary Reduction Lemmas (Lemmas 1, 2, 3)
-- ---------------------------------------------------------------------------

-- Lemma 1: Exact elimination of F via Pythagoras.
noncomputable def optF (inst : FBInstance) (cur : FBTable inst)
    (B : StatePair inst → (Fin inst.r → ℝ))
    (x : StatePair inst) (z : Fin inst.nZ) (i : Fin inst.r) : ℝ :=
  ∑ y : StatePair inst, inst.ρ y * targetH inst cur x z y * B y i

noncomputable def targetNormSq (inst : FBInstance) (cur : FBTable inst) : ℝ :=
  ∑ x : StatePair inst, ∑ z : Fin inst.nZ, ∑ y : StatePair inst,
    inst.d x * inst.q z * inst.ρ y * (targetH inst cur x z y) ^ 2

noncomputable def gramTrace (inst : FBInstance) (cur : FBTable inst)
    (B : StatePair inst → (Fin inst.r → ℝ)) : ℝ :=
  ∑ x : StatePair inst, ∑ z : Fin inst.nZ,
    inst.d x * inst.q z * ∑ i : Fin inst.r, (optF inst cur B x z i) ^ 2

noncomputable def tildeBOf (inst : FBInstance)
    (B : StatePair inst → (Fin inst.r → ℝ))
    (y : StatePair inst) (i : Fin inst.r) : ℝ :=
  Real.sqrt (inst.ρ y) * B y i

noncomputable def gramM (inst : FBInstance) (cur : FBTable inst)
    (y₁ y₂ : StatePair inst) : ℝ :=
  ∑ x : StatePair inst, ∑ z : Fin inst.nZ,
    inst.d x * inst.q z * Real.sqrt (inst.ρ y₁) * Real.sqrt (inst.ρ y₂) *
      targetH inst cur x z y₁ * targetH inst cur x z y₂

lemma gramM_symm (inst : FBInstance) (cur : FBTable inst) (y₁ y₂ : StatePair inst) :
    gramM inst cur y₁ y₂ = gramM inst cur y₂ y₁ := by
  unfold gramM
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  ring

lemma admissibleB_iff_tildeB_orth (inst : FBInstance)
    (B : StatePair inst → (Fin inst.r → ℝ)) :
    AdmissibleB inst B ↔
      ∀ i j : Fin inst.r,
        ∑ y : StatePair inst, tildeBOf inst B y i * tildeBOf inst B y j =
          if i = j then 1 else 0 := by
  unfold AdmissibleB tildeBOf
  refine forall₂_congr fun i j => ?_
  have hterm : ∀ y : StatePair inst,
      Real.sqrt (inst.ρ y) * B y i * (Real.sqrt (inst.ρ y) * B y j) =
        inst.ρ y * B y i * B y j := fun y => by
    have hsq : Real.sqrt (inst.ρ y) * Real.sqrt (inst.ρ y) = inst.ρ y :=
      Real.mul_self_sqrt (le_of_lt (inst.ρ_pos y))
    calc Real.sqrt (inst.ρ y) * B y i * (Real.sqrt (inst.ρ y) * B y j)
        = (Real.sqrt (inst.ρ y) * Real.sqrt (inst.ρ y)) * B y i * B y j := by ring
      _ = inst.ρ y * B y i * B y j := by rw [hsq]
  simp_rw [hterm]

lemma gramTrace_eq_matrix (inst : FBInstance) (cur : FBTable inst)
    (B : StatePair inst → (Fin inst.r → ℝ)) :
    gramTrace inst cur B =
      ∑ i : Fin inst.r, ∑ y₁ : StatePair inst, ∑ y₂ : StatePair inst,
        tildeBOf inst B y₁ i * gramM inst cur y₁ y₂ * tildeBOf inst B y₂ i := by
  unfold gramTrace optF gramM tildeBOf
  have hsq_opt : ∀ x z i,
      (∑ y : StatePair inst, inst.ρ y * targetH inst cur x z y * B y i) ^ 2 =
        ∑ y₁ : StatePair inst, ∑ y₂ : StatePair inst,
          Real.sqrt (inst.ρ y₁) * B y₁ i *
            (Real.sqrt (inst.ρ y₁) * Real.sqrt (inst.ρ y₂) *
              targetH inst cur x z y₁ * targetH inst cur x z y₂) *
            (Real.sqrt (inst.ρ y₂) * B y₂ i) := fun x z i => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    have h1 : Real.sqrt (inst.ρ y₁) * Real.sqrt (inst.ρ y₁) = inst.ρ y₁ :=
      Real.mul_self_sqrt (le_of_lt (inst.ρ_pos y₁))
    have h2 : Real.sqrt (inst.ρ y₂) * Real.sqrt (inst.ρ y₂) = inst.ρ y₂ :=
      Real.mul_self_sqrt (le_of_lt (inst.ρ_pos y₂))
    calc inst.ρ y₁ * targetH inst cur x z y₁ * B y₁ i *
            (inst.ρ y₂ * targetH inst cur x z y₂ * B y₂ i)
        = (Real.sqrt (inst.ρ y₁) * Real.sqrt (inst.ρ y₁)) * targetH inst cur x z y₁ * B y₁ i *
            ((Real.sqrt (inst.ρ y₂) * Real.sqrt (inst.ρ y₂)) * targetH inst cur x z y₂ * B y₂ i) := by
            rw [h1, h2]
      _ = Real.sqrt (inst.ρ y₁) * B y₁ i *
            (Real.sqrt (inst.ρ y₁) * Real.sqrt (inst.ρ y₂) *
              targetH inst cur x z y₁ * targetH inst cur x z y₂) *
            (Real.sqrt (inst.ρ y₂) * B y₂ i) := by ring
  simp_rw [hsq_opt, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext z
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2; ext z
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  conv_lhs =>
    arg 2; ext z
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_mul]
    arg 2; ext x
    rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  ring

lemma optF_formula (inst : FBInstance) (cur : FBTable inst)
    (B : StatePair inst → (Fin inst.r → ℝ))
    (x : StatePair inst) (z : Fin inst.nZ) (i : Fin inst.r) :
    optF inst cur B x z i =
      (1 - inst.γ) * B x i +
        inst.γ * ∑ j : Fin inst.r,
          (∑ y : StatePair inst, inst.ρ y * B y i * cur.B y j) *
            (∑ s' : Fin inst.nS, inst.P x s' * cur.F (s', greedyPolicy inst cur s' z) z j) := by
  unfold optF targetH targetHWithPolicy predG
  have hsplit : ∀ y : StatePair inst,
      inst.ρ y *
          ((if x = y then (1 - inst.γ) / inst.ρ y else 0) +
            inst.γ * ∑ s' : Fin inst.nS,
              inst.P x s' * dotProduct (cur.F (s', greedyPolicy inst cur s' z) z) (cur.B y)) *
          B y i =
        (if y = x then (1 - inst.γ) * B y i else 0) +
          inst.γ * ∑ j : Fin inst.r,
            (inst.ρ y * B y i * cur.B y j) *
              (∑ s' : Fin inst.nS,
                inst.P x s' * cur.F (s', greedyPolicy inst cur s' z) z j) := fun y => by
    have hρne : inst.ρ y ≠ 0 := ne_of_gt (inst.ρ_pos y)
    have hpart1 :
        inst.ρ y * (if x = y then (1 - inst.γ) / inst.ρ y else 0) * B y i =
          if y = x then (1 - inst.γ) * B y i else 0 := by
      by_cases hxy : x = y
      · subst hxy
        simp [mul_div_cancel₀ _ hρne]
      · have hyx : y ≠ x := Ne.symm hxy
        simp [hxy, hyx]
    have hpart2 :
        inst.ρ y *
            (inst.γ * ∑ s' : Fin inst.nS,
              inst.P x s' * dotProduct (cur.F (s', greedyPolicy inst cur s' z) z) (cur.B y)) *
            B y i =
          inst.γ * ∑ j : Fin inst.r,
            (inst.ρ y * B y i * cur.B y j) *
              (∑ s' : Fin inst.nS,
                inst.P x s' * cur.F (s', greedyPolicy inst cur s' z) z j) := by
      simp_rw [dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s' _ => ?_
      ring
    calc inst.ρ y *
            ((if x = y then (1 - inst.γ) / inst.ρ y else 0) +
              inst.γ * ∑ s' : Fin inst.nS,
                inst.P x s' * dotProduct (cur.F (s', greedyPolicy inst cur s' z) z) (cur.B y)) *
            B y i
        = inst.ρ y * (if x = y then (1 - inst.γ) / inst.ρ y else 0) * B y i +
            inst.ρ y *
              (inst.γ * ∑ s' : Fin inst.nS,
                inst.P x s' * dotProduct (cur.F (s', greedyPolicy inst cur s' z) z) (cur.B y)) *
              B y i := by ring
      _ = (if y = x then (1 - inst.γ) * B y i else 0) +
            inst.γ * ∑ j : Fin inst.r,
              (inst.ρ y * B y i * cur.B y j) *
                (∑ s' : Fin inst.nS,
                  inst.P x s' * cur.F (s', greedyPolicy inst cur s' z) z j) := by
            rw [hpart1, hpart2]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ x (fun y => (1 - inst.γ) * B y i)]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]

lemma pythagoras_single_row {ι : Type*} [Fintype ι] {r : ℕ}
    (ρ : ι → ℝ) (B : ι → Fin r → ℝ) (f : Fin r → ℝ) (h : ι → ℝ)
    (hB : ∀ i j : Fin r, ∑ y : ι, ρ y * B y i * B y j = if i = j then 1 else 0) :
    ∑ y : ι, ρ y * (dotProduct f (B y) - h y) ^ 2 =
      (∑ i : Fin r, (f i - ∑ y : ι, ρ y * h y * B y i) ^ 2) +
        (∑ y : ι, ρ y * (h y) ^ 2) -
        (∑ i : Fin r, (∑ y : ι, ρ y * h y * B y i) ^ 2) := by
  have hexp : ∀ y : ι,
      ρ y * (dotProduct f (B y) - h y) ^ 2 =
        (∑ i : Fin r, ∑ j : Fin r, f i * f j * (ρ y * B y i * B y j)) -
          2 * (∑ i : Fin r, f i * (ρ y * h y * B y i)) +
          ρ y * (h y) ^ 2 := fun y => by
    unfold dotProduct
    have hsq : (∑ i : Fin r, f i * B y i) ^ 2 =
        ∑ i : Fin r, ∑ j : Fin r, f i * B y i * (f j * B y j) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    calc ρ y * ((∑ i : Fin r, f i * B y i) - h y) ^ 2
        = ρ y * (∑ i : Fin r, f i * B y i) ^ 2 -
            2 * (ρ y * h y * ∑ i : Fin r, f i * B y i) + ρ y * (h y) ^ 2 := by ring
      _ = ρ y * (∑ i : Fin r, ∑ j : Fin r, f i * B y i * (f j * B y j)) -
            2 * (ρ y * h y * ∑ i : Fin r, f i * B y i) + ρ y * (h y) ^ 2 := by rw [hsq]
      _ = (∑ i : Fin r, ∑ j : Fin r, f i * f j * (ρ y * B y i * B y j)) -
            2 * (∑ i : Fin r, f i * (ρ y * h y * B y i)) + ρ y * (h y) ^ 2 := by
            congr 1
            congr 1
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
            · congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ y : ι, ∑ i : Fin r, ∑ j : Fin r, f i * f j * (ρ y * B y i * B y j) =
      ∑ i : Fin r, (f i) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin r,
        ∑ y : ι, f i * f j * (ρ y * B y i * B y j) =
          if i = j then (f i) ^ 2 else 0 := fun j => by
      rw [← Finset.mul_sum, hB i j]
      by_cases hij : i = j
      · subst hij; simp [sq]
      · simp [hij]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq Finset.univ i (fun _ => (f i) ^ 2)]
    simp
  have h2 : ∑ y : ι, 2 * ∑ i : Fin r, f i * (ρ y * h y * B y i) =
      ∑ i : Fin r, 2 * f i * (∑ y : ι, ρ y * h y * B y i) := by
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    ring
  rw [h1, h2]
  have h3 : (∑ i : Fin r, (f i - ∑ y : ι, ρ y * h y * B y i) ^ 2) -
      (∑ i : Fin r, (∑ y : ι, ρ y * h y * B y i) ^ 2) =
      (∑ i : Fin r, (f i) ^ 2) - ∑ i : Fin r, 2 * f i * (∑ y : ι, ρ y * h y * B y i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  linarith only [h3]

lemma refitLoss_eq (inst : FBInstance) (cur cand : FBTable inst)
    (hB : Admissible inst cand) :
    refitLoss inst cur cand =
      (∑ x : StatePair inst, ∑ z : Fin inst.nZ,
        inst.d x * inst.q z * ∑ i : Fin inst.r,
          (cand.F x z i - optF inst cur cand.B x z i) ^ 2) +
        targetNormSq inst cur - gramTrace inst cur cand.B := by
  unfold refitLoss targetNormSq gramTrace optF
  have hrow : ∀ x : StatePair inst, ∀ z : Fin inst.nZ,
      ∑ y : StatePair inst,
        inst.d x * inst.q z * inst.ρ y *
          (dotProduct (cand.F x z) (cand.B y) - targetH inst cur x z y) ^ 2 =
        inst.d x * inst.q z *
            (∑ i : Fin inst.r,
              (cand.F x z i - ∑ y : StatePair inst, inst.ρ y * targetH inst cur x z y * cand.B y i) ^ 2) +
          (∑ y : StatePair inst, inst.d x * inst.q z * inst.ρ y * (targetH inst cur x z y) ^ 2) -
          inst.d x * inst.q z *
            (∑ i : Fin inst.r,
              (∑ y : StatePair inst, inst.ρ y * targetH inst cur x z y * cand.B y i) ^ 2) := fun x z => by
    have hfac : ∑ y : StatePair inst,
        inst.d x * inst.q z * inst.ρ y *
          (dotProduct (cand.F x z) (cand.B y) - targetH inst cur x z y) ^ 2 =
        inst.d x * inst.q z * ∑ y : StatePair inst,
          inst.ρ y * (dotProduct (cand.F x z) (cand.B y) - targetH inst cur x z y) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [hfac, pythagoras_single_row inst.ρ cand.B (cand.F x z) (targetH inst cur x z) hB]
    have hnorm : inst.d x * inst.q z * ∑ y : StatePair inst, inst.ρ y * (targetH inst cur x z y) ^ 2 =
        ∑ y : StatePair inst, inst.d x * inst.q z * inst.ρ y * (targetH inst cur x z y) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [mul_sub, mul_add, hnorm]
  simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib]

lemma globalMin_iff (inst : FBInstance) (cur cand : FBTable inst) :
    GlobalMin inst cur cand ↔
      Admissible inst cand ∧
      (∀ x z i, cand.F x z i = optF inst cur cand.B x z i) ∧
      (∀ B' : StatePair inst → (Fin inst.r → ℝ),
        AdmissibleB inst B' → gramTrace inst cur B' ≤ gramTrace inst cur cand.B) := by
  constructor
  · rintro ⟨hAdm, hmin⟩
    have hF : ∀ x z i, cand.F x z i = optF inst cur cand.B x z i := by
      let cand₀ : FBTable inst := ⟨optF inst cur cand.B, cand.B⟩
      have hAdm₀ : Admissible inst cand₀ := hAdm
      have hle := hmin cand₀ hAdm₀
      rw [refitLoss_eq inst cur cand hAdm, refitLoss_eq inst cur cand₀ hAdm₀] at hle
      have hzero₀ : ∑ x : StatePair inst, ∑ z : Fin inst.nZ,
          inst.d x * inst.q z * ∑ i : Fin inst.r,
            (cand₀.F x z i - optF inst cur cand₀.B x z i) ^ 2 = 0 := by
        simp [cand₀]
      rw [hzero₀, zero_add] at hle
      have hsum_le : ∑ x : StatePair inst, ∑ z : Fin inst.nZ,
          inst.d x * inst.q z * ∑ i : Fin inst.r,
            (cand.F x z i - optF inst cur cand.B x z i) ^ 2 ≤ 0 := by
        dsimp [cand₀] at hle
        linarith only [hle]
      have hterm_nn : ∀ x : StatePair inst,
          0 ≤ ∑ z : Fin inst.nZ, inst.d x * inst.q z * ∑ i : Fin inst.r,
            (cand.F x z i - optF inst cur cand.B x z i) ^ 2 := fun x =>
        Finset.sum_nonneg fun z _ => mul_nonneg
          (mul_nonneg (le_of_lt (inst.d_pos x)) (le_of_lt (inst.q_pos z)))
          (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have hsum_eq : ∑ x : StatePair inst, ∑ z : Fin inst.nZ,
          inst.d x * inst.q z * ∑ i : Fin inst.r,
            (cand.F x z i - optF inst cur cand.B x z i) ^ 2 = 0 :=
        le_antisymm hsum_le (Finset.sum_nonneg fun x _ => hterm_nn x)
      intro x z i
      have hx0 : ∑ z' : Fin inst.nZ, inst.d x * inst.q z' * ∑ i' : Fin inst.r,
          (cand.F x z' i' - optF inst cur cand.B x z' i') ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => hterm_nn x').mp hsum_eq x (Finset.mem_univ x)
      have hz0 : inst.d x * inst.q z * ∑ i' : Fin inst.r,
          (cand.F x z i' - optF inst cur cand.B x z i') ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun z' _ => mul_nonneg
          (mul_nonneg (le_of_lt (inst.d_pos x)) (le_of_lt (inst.q_pos z')))
          (Finset.sum_nonneg fun i' _ => sq_nonneg _)).mp hx0 z (Finset.mem_univ z)
      have hdq : inst.d x * inst.q z ≠ 0 :=
        ne_of_gt (mul_pos (inst.d_pos x) (inst.q_pos z))
      have hi_sum0 : ∑ i' : Fin inst.r,
          (cand.F x z i' - optF inst cur cand.B x z i') ^ 2 = 0 :=
        (mul_eq_zero.mp hz0).resolve_left hdq
      have hi0 : (cand.F x z i - optF inst cur cand.B x z i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => sq_nonneg _).mp hi_sum0 i (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi0)
    refine ⟨hAdm, hF, fun B' hB' => ?_⟩
    let other : FBTable inst := ⟨optF inst cur B', B'⟩
    have hle := hmin other hB'
    rw [refitLoss_eq inst cur cand hAdm, refitLoss_eq inst cur other hB'] at hle
    have hzero1 : ∑ x : StatePair inst, ∑ z : Fin inst.nZ,
        inst.d x * inst.q z * ∑ i : Fin inst.r,
          (cand.F x z i - optF inst cur cand.B x z i) ^ 2 = 0 := by
      simp [hF]
    have hzero2 : ∑ x : StatePair inst, ∑ z : Fin inst.nZ,
        inst.d x * inst.q z * ∑ i : Fin inst.r,
          (other.F x z i - optF inst cur other.B x z i) ^ 2 = 0 := by
      simp [other]
    rw [hzero1, hzero2] at hle
    dsimp [other] at hle
    linarith only [hle]
  · rintro ⟨hAdm, hF, hBmax⟩
    refine ⟨hAdm, fun other hOther => ?_⟩
    rw [refitLoss_eq inst cur cand hAdm, refitLoss_eq inst cur other hOther]
    have hzero1 : ∑ x : StatePair inst, ∑ z : Fin inst.nZ,
        inst.d x * inst.q z * ∑ i : Fin inst.r,
          (cand.F x z i - optF inst cur cand.B x z i) ^ 2 = 0 := by
      simp [hF]
    have hnn2 : 0 ≤ ∑ x : StatePair inst, ∑ z : Fin inst.nZ,
        inst.d x * inst.q z * ∑ i : Fin inst.r,
          (other.F x z i - optF inst cur other.B x z i) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => mul_nonneg
        (mul_nonneg (le_of_lt (inst.d_pos x)) (le_of_lt (inst.q_pos z)))
        (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have htr := hBmax other.B hOther
    linarith only [hzero1, hnn2, htr]

-- ---------------------------------------------------------------------------
-- Lemma 2: Unique Top-r Subspace Maximizer for an Explicit Eigenbasis
-- ---------------------------------------------------------------------------

def OrthMat {r : ℕ} (Q : Fin r → Fin r → ℝ) : Prop :=
  (∀ j₁ j₂ : Fin r, ∑ a : Fin r, Q a j₁ * Q a j₂ = if j₁ = j₂ then 1 else 0) ∧
  (∀ i₁ i₂ : Fin r, ∑ j : Fin r, Q i₁ j * Q i₂ j = if i₁ = i₂ then 1 else 0)

lemma orthMat_id (r : ℕ) : OrthMat (fun i j : Fin r => if i = j then (1 : ℝ) else 0) := by
  constructor
  · intro j₁ j₂
    have hterm : ∀ a : Fin r,
        (if a = j₁ then (1 : ℝ) else 0) * (if a = j₂ then 1 else 0) =
          if a = j₁ then (if j₁ = j₂ then 1 else 0) else 0 := fun a => by
      by_cases h1 : a = j₁
      · subst h1; simp
      · simp [h1]
    simp_rw [hterm]
    simp
  · intro i₁ i₂
    have hterm : ∀ j : Fin r,
        (if i₁ = j then (1 : ℝ) else 0) * (if i₂ = j then 1 else 0) =
          if j = i₁ then (if i₁ = i₂ then 1 else 0) else 0 := fun j => by
      by_cases h1 : j = i₁
      · subst h1; simp [eq_comm]
      · have h1' : i₁ ≠ j := Ne.symm h1
        simp [h1, h1']
    simp_rw [hterm]
    simp

lemma orthMat_of_cols {r : ℕ} (Q : Fin r → Fin r → ℝ)
    (hcols : ∀ j₁ j₂ : Fin r, ∑ a : Fin r, Q a j₁ * Q a j₂ = if j₁ = j₂ then 1 else 0) :
    OrthMat Q := by
  refine ⟨hcols, ?_⟩
  let A : Matrix (Fin r) (Fin r) ℝ := Matrix.of Q
  have hAtA : A.transpose * A = 1 := by
    ext j₁ j₂
    simpa [A, Matrix.mul_apply, Matrix.one_apply] using hcols j₁ j₂
  have hAAt : A * A.transpose = 1 := Matrix.mul_eq_one_comm.mp hAtA
  intro i₁ i₂
  have hij := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => M i₁ i₂) hAAt
  simpa [A, Matrix.mul_apply, Matrix.one_apply] using hij

lemma bessel_le_one {ι : Type*} [Fintype ι] {r : ℕ}
    (u : ι → ℝ) (B : ι → Fin r → ℝ)
    (hu : dotProduct u u = 1)
    (hB : ∀ j₁ j₂ : Fin r, ∑ y : ι, B y j₁ * B y j₂ = if j₁ = j₂ then 1 else 0) :
    ∑ j : Fin r, (∑ y : ι, u y * B y j) ^ 2 ≤ 1 := by
  let c : Fin r → ℝ := fun j => ∑ y : ι, u y * B y j
  have hnn : 0 ≤ ∑ y : ι, (u y - ∑ j : Fin r, c j * B y j) ^ 2 :=
    Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp : ∑ y : ι, (u y - ∑ j : Fin r, c j * B y j) ^ 2 =
      1 - ∑ j : Fin r, (c j) ^ 2 := by
    have h1 : ∀ y : ι, (u y - ∑ j : Fin r, c j * B y j) ^ 2 =
        (u y) ^ 2 - 2 * ∑ j : Fin r, c j * (u y * B y j) +
          ∑ j₁ : Fin r, ∑ j₂ : Fin r, c j₁ * c j₂ * (B y j₁ * B y j₂) := fun y => by
      have hsq : (∑ j : Fin r, c j * B y j) ^ 2 =
          ∑ j₁ : Fin r, ∑ j₂ : Fin r, c j₁ * c j₂ * (B y j₁ * B y j₂) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        ring
      calc (u y - ∑ j : Fin r, c j * B y j) ^ 2
          = (u y) ^ 2 - 2 * (u y * ∑ j : Fin r, c j * B y j) +
              (∑ j : Fin r, c j * B y j) ^ 2 := by ring
        _ = (u y) ^ 2 - 2 * ∑ j : Fin r, c j * (u y * B y j) +
              ∑ j₁ : Fin r, ∑ j₂ : Fin r, c j₁ * c j₂ * (B y j₁ * B y j₂) := by
              rw [hsq, Finset.mul_sum]
              congr 1; congr 1; congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hu1 : ∑ y : ι, (u y) ^ 2 = 1 := by
      simpa [dotProduct, sq] using hu
    have hcross : ∑ y : ι, 2 * ∑ j : Fin r, c j * (u y * B y j) =
        2 * ∑ j : Fin r, (c j) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, sq]
    have hdiag : ∑ y : ι, ∑ j₁ : Fin r, ∑ j₂ : Fin r, c j₁ * c j₂ * (B y j₁ * B y j₂) =
        ∑ j : Fin r, (c j) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ j₂ : Fin r,
          ∑ y : ι, c j₁ * c j₂ * (B y j₁ * B y j₂) =
            if j₁ = j₂ then (c j₁) ^ 2 else 0 := fun j₂ => by
        rw [← Finset.mul_sum, hB j₁ j₂]
        by_cases h : j₁ = j₂
        · subst h; simp [sq]
        · simp [h]
      simp_rw [hinner]
      simp
    rw [hu1, hcross, hdiag]
    ring
  linarith only [hnn, hexp]

lemma top_subspace_maximizer {ι β : Type*} [Fintype ι] [Fintype β] {r : ℕ}
    (M : ι → ι → ℝ)
    (uTop : Fin r → (ι → ℝ)) (uBot : β → (ι → ℝ))
    (lamTop : Fin r → ℝ) (lamBot : β → ℝ) (lamCut : ℝ)
    (huTop_orth : ∀ a₁ a₂ : Fin r, dotProduct (uTop a₁) (uTop a₂) = if a₁ = a₂ then 1 else 0)
    (huCross : ∀ a : Fin r, ∀ b : β, dotProduct (uTop a) (uBot b) = 0)
    (hcomplete : ∀ v : ι → ℝ, ∀ y : ι,
      v y = (∑ a : Fin r, dotProduct (uTop a) v * uTop a y) +
        (∑ b : β, dotProduct (uBot b) v * uBot b y))
    (hEigTop : ∀ a : Fin r, ∀ y : ι, ∑ y' : ι, M y y' * uTop a y' = lamTop a * uTop a y)
    (hEigBot : ∀ b : β, ∀ y : ι, ∑ y' : ι, M y y' * uBot b y' = lamBot b * uBot b y)
    (hTop_ge : ∀ a : Fin r, lamCut ≤ lamTop a)
    (hBot_lt : ∀ b : β, lamBot b < lamCut)
    (B : ι → Fin r → ℝ)
    (hB : ∀ j₁ j₂ : Fin r, ∑ y : ι, B y j₁ * B y j₂ = if j₁ = j₂ then 1 else 0) :
    (∑ j : Fin r, ∑ y₁ : ι, ∑ y₂ : ι, B y₁ j * M y₁ y₂ * B y₂ j ≤ ∑ a : Fin r, lamTop a) ∧
    ((∑ j : Fin r, ∑ y₁ : ι, ∑ y₂ : ι, B y₁ j * M y₁ y₂ * B y₂ j = ∑ a : Fin r, lamTop a) ↔
      ∃ Q : Fin r → Fin r → ℝ, OrthMat Q ∧ ∀ y : ι, ∀ j : Fin r, B y j = ∑ a : Fin r, uTop a y * Q a j) := by
  let b : Fin r → (ι → ℝ) := fun j y => B y j
  let pTop : Fin r → ℝ := fun a => ∑ j : Fin r, (dotProduct (uTop a) (b j)) ^ 2
  let pBot : β → ℝ := fun k => ∑ j : Fin r, (dotProduct (uBot k) (b j)) ^ 2
  -- Parseval for any vector v in the basis (uTop, uBot).
  have hparseval : ∀ v : ι → ℝ,
      (∑ a : Fin r, (dotProduct (uTop a) v) ^ 2) + (∑ k : β, (dotProduct (uBot k) v) ^ 2) =
        dotProduct v v := fun v => by
    have hdot : dotProduct v v =
        ∑ y : ι, v y * ((∑ a : Fin r, dotProduct (uTop a) v * uTop a y) +
          (∑ k : β, dotProduct (uBot k) v * uBot k y)) := by
      change ∑ y : ι, v y * v y = _
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← hcomplete v y]
    rw [hdot]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hA : ∑ a : Fin r, ∑ y : ι, v y * (dotProduct (uTop a) v * uTop a y) =
        ∑ a : Fin r, (dotProduct (uTop a) v) ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hterm : ∀ y : ι, v y * (dotProduct (uTop a) v * uTop a y) =
          dotProduct (uTop a) v * (uTop a y * v y) := fun y => by ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [sq]
      rfl
    rw [hA]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hterm : ∀ y : ι, v y * (dotProduct (uBot k) v * uBot k y) =
        dotProduct (uBot k) v * (uBot k y * v y) := fun y => by ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [sq]
    rfl
  -- Bessel bounds: pTop a ≤ 1.
  have hpTop_le : ∀ a : Fin r, pTop a ≤ 1 := fun a => by
    have hu : dotProduct (uTop a) (uTop a) = 1 := by simpa using huTop_orth a a
    simpa [pTop, b, dotProduct] using bessel_le_one (uTop a) B hu hB
  have hpBot_nn : ∀ k : β, 0 ≤ pBot k := fun k => Finset.sum_nonneg fun j _ => sq_nonneg _
  -- Sum of projections equals r.
  have hsum_p : (∑ a : Fin r, pTop a) + (∑ k : β, pBot k) = (r : ℝ) := by
    have h1 : (∑ a : Fin r, pTop a) + (∑ k : β, pBot k) =
        ∑ j : Fin r, ((∑ a : Fin r, (dotProduct (uTop a) (b j)) ^ 2) +
          (∑ k : β, (dotProduct (uBot k) (b j)) ^ 2)) := by
      dsimp [pTop, pBot]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
    rw [h1]
    have hbj : ∀ j : Fin r, dotProduct (b j) (b j) = 1 := fun j => by
      simpa [b, dotProduct] using hB j j
    simp_rw [hparseval, hbj]
    simp
  have hbal : ∑ a : Fin r, (1 - pTop a) = ∑ k : β, pBot k := by
    have h1 : ∑ a : Fin r, (1 - pTop a) = (r : ℝ) - ∑ a : Fin r, pTop a := by
      rw [Finset.sum_sub_distrib]
      simp
    linarith only [h1, hsum_p]
  -- Eigenexpansion of trace.
  have htrace : ∑ j : Fin r, ∑ y₁ : ι, ∑ y₂ : ι, B y₁ j * M y₁ y₂ * B y₂ j =
      (∑ a : Fin r, lamTop a * pTop a) + (∑ k : β, lamBot k * pBot k) := by
    have hMv : ∀ j : Fin r, ∀ y₁ : ι,
        ∑ y₂ : ι, M y₁ y₂ * b j y₂ =
          (∑ a : Fin r, dotProduct (uTop a) (b j) * (lamTop a * uTop a y₁)) +
          (∑ k : β, dotProduct (uBot k) (b j) * (lamBot k * uBot k y₁)) := fun j y₁ => by
      calc ∑ y₂ : ι, M y₁ y₂ * b j y₂
          = ∑ y₂ : ι, M y₁ y₂ *
              ((∑ a : Fin r, dotProduct (uTop a) (b j) * uTop a y₂) +
                (∑ k : β, dotProduct (uBot k) (b j) * uBot k y₂)) := by
              refine Finset.sum_congr rfl fun y₂ _ => ?_
              rw [← hcomplete (b j) y₂]
        _ = (∑ a : Fin r, dotProduct (uTop a) (b j) * (∑ y₂ : ι, M y₁ y₂ * uTop a y₂)) +
            (∑ k : β, dotProduct (uBot k) (b j) * (∑ y₂ : ι, M y₁ y₂ * uBot k y₂)) := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => ?_
                refine Finset.sum_congr rfl fun y₂ _ => ?_; ring
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                refine Finset.sum_congr rfl fun y₂ _ => ?_; ring
        _ = (∑ a : Fin r, dotProduct (uTop a) (b j) * (lamTop a * uTop a y₁)) +
            (∑ k : β, dotProduct (uBot k) (b j) * (lamBot k * uBot k y₁)) := by
              simp_rw [hEigTop, hEigBot]
    have hcol : ∀ j : Fin r,
        ∑ y₁ : ι, ∑ y₂ : ι, B y₁ j * M y₁ y₂ * B y₂ j =
          (∑ a : Fin r, lamTop a * (dotProduct (uTop a) (b j)) ^ 2) +
          (∑ k : β, lamBot k * (dotProduct (uBot k) (b j)) ^ 2) := fun j => by
      have hfac : ∑ y₁ : ι, ∑ y₂ : ι, B y₁ j * M y₁ y₂ * B y₂ j =
          ∑ y₁ : ι, b j y₁ * ∑ y₂ : ι, M y₁ y₂ * b j y₂ := by
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        dsimp [b]; ring
      rw [hfac]
      simp_rw [hMv, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hterm : ∀ y₁ : ι, b j y₁ * (dotProduct (uTop a) (b j) * (lamTop a * uTop a y₁)) =
            (lamTop a * dotProduct (uTop a) (b j)) * (uTop a y₁ * b j y₁) := fun y₁ => by ring
        simp_rw [hterm, ← Finset.mul_sum]
        change lamTop a * dotProduct (uTop a) (b j) * dotProduct (uTop a) (b j) = _
        ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hterm : ∀ y₁ : ι, b j y₁ * (dotProduct (uBot k) (b j) * (lamBot k * uBot k y₁)) =
            (lamBot k * dotProduct (uBot k) (b j)) * (uBot k y₁ * b j y₁) := fun y₁ => by ring
        simp_rw [hterm, ← Finset.mul_sum]
        change lamBot k * dotProduct (uBot k) (b j) * dotProduct (uBot k) (b j) = _
        ring
    simp_rw [hcol, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]
  -- Exact gap identity (3).
  have hgap : (∑ a : Fin r, lamTop a) -
      (∑ j : Fin r, ∑ y₁ : ι, ∑ y₂ : ι, B y₁ j * M y₁ y₂ * B y₂ j) =
      (∑ a : Fin r, (lamTop a - lamCut) * (1 - pTop a)) +
      (∑ k : β, (lamCut - lamBot k) * pBot k) := by
    rw [htrace]
    have h1 : ∑ a : Fin r, (lamTop a - lamCut) * (1 - pTop a) =
        (∑ a : Fin r, lamTop a) - (∑ a : Fin r, lamTop a * pTop a) -
          lamCut * (∑ a : Fin r, (1 - pTop a)) := by
      have ht : ∀ a : Fin r, (lamTop a - lamCut) * (1 - pTop a) =
          lamTop a - lamTop a * pTop a - lamCut * (1 - pTop a) := fun a => by ring
      conv_lhs => arg 2; ext a; rw [ht a]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2 : ∑ k : β, (lamCut - lamBot k) * pBot k =
        lamCut * (∑ k : β, pBot k) - ∑ k : β, lamBot k * pBot k := by
      have ht : ∀ k : β, (lamCut - lamBot k) * pBot k =
          lamCut * pBot k - lamBot k * pBot k := fun k => by ring
      simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, h2, hbal]
    ring
  have htermTop_nn : ∀ a : Fin r, 0 ≤ (lamTop a - lamCut) * (1 - pTop a) := fun a =>
    mul_nonneg (sub_nonneg.mpr (hTop_ge a)) (sub_nonneg.mpr (hpTop_le a))
  have htermBot_nn : ∀ k : β, 0 ≤ (lamCut - lamBot k) * pBot k := fun k =>
    mul_nonneg (le_of_lt (sub_pos.mpr (hBot_lt k))) (hpBot_nn k)
  have hgap_nn : 0 ≤ (∑ a : Fin r, (lamTop a - lamCut) * (1 - pTop a)) +
      (∑ k : β, (lamCut - lamBot k) * pBot k) :=
    add_nonneg (Finset.sum_nonneg fun a _ => htermTop_nn a)
      (Finset.sum_nonneg fun k _ => htermBot_nn k)
  refine ⟨by linarith only [hgap, hgap_nn], ?_⟩
  constructor
  · intro heq
    have hzero : (∑ a : Fin r, (lamTop a - lamCut) * (1 - pTop a)) +
        (∑ k : β, (lamCut - lamBot k) * pBot k) = 0 := by
      linarith only [hgap, heq]
    have hbotSum0 : ∑ k : β, (lamCut - lamBot k) * pBot k = 0 := by
      have h1 : 0 ≤ ∑ a : Fin r, (lamTop a - lamCut) * (1 - pTop a) :=
        Finset.sum_nonneg fun a _ => htermTop_nn a
      have h2 : 0 ≤ ∑ k : β, (lamCut - lamBot k) * pBot k :=
        Finset.sum_nonneg fun k _ => htermBot_nn k
      linarith only [hzero, h1, h2]
    have hbot0 : ∀ k : β, ∀ j : Fin r, dotProduct (uBot k) (b j) = 0 := by
      intro k j
      have hk0 : (lamCut - lamBot k) * pBot k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k' _ => htermBot_nn k').mp hbotSum0 k (Finset.mem_univ k)
      have hp0 : pBot k = 0 := (mul_eq_zero.mp hk0).resolve_left (ne_of_gt (sub_pos.mpr (hBot_lt k)))
      have hj0 : (dotProduct (uBot k) (b j)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => sq_nonneg _).mp hp0 j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hj0
    let Q : Fin r → Fin r → ℝ := fun a j => dotProduct (uTop a) (b j)
    have hB_eq : ∀ y : ι, ∀ j : Fin r, B y j = ∑ a : Fin r, uTop a y * Q a j := by
      intro y j
      have hc := hcomplete (b j) y
      have hbot_term : ∑ k : β, dotProduct (uBot k) (b j) * uBot k y = 0 := by
        simp [hbot0]
      rw [hbot_term, add_zero] at hc
      calc B y j = b j y := rfl
        _ = ∑ a : Fin r, dotProduct (uTop a) (b j) * uTop a y := hc
        _ = ∑ a : Fin r, uTop a y * Q a j := by
              refine Finset.sum_congr rfl fun a _ => ?_
              dsimp [Q]; ring
    have hQcols : ∀ j₁ j₂ : Fin r, ∑ a : Fin r, Q a j₁ * Q a j₂ = if j₁ = j₂ then 1 else 0 := by
      intro j₁ j₂
      calc ∑ a : Fin r, Q a j₁ * Q a j₂
          = ∑ a₁ : Fin r, ∑ a₂ : Fin r, Q a₁ j₁ * Q a₂ j₂ * dotProduct (uTop a₁) (uTop a₂) := by
              refine Finset.sum_congr rfl fun a₁ _ => ?_
              simp_rw [huTop_orth]
              have ht : ∀ a₂ : Fin r, Q a₁ j₁ * Q a₂ j₂ * (if a₁ = a₂ then (1 : ℝ) else 0) =
                  if a₂ = a₁ then Q a₁ j₁ * Q a₁ j₂ else 0 := fun a₂ => by
                by_cases h : a₂ = a₁
                · subst h; simp
                · have h' : a₁ ≠ a₂ := Ne.symm h
                  simp [h, h']
              simp_rw [ht]
              simp
        _ = ∑ y : ι, (∑ a₁ : Fin r, uTop a₁ y * Q a₁ j₁) *
              (∑ a₂ : Fin r, uTop a₂ y * Q a₂ j₂) := by
              simp_rw [dotProduct, Finset.mul_sum]
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext a₂
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              conv_rhs =>
                arg 2; ext a₂
                rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => ?_
              ring
        _ = ∑ y : ι, B y j₁ * B y j₂ := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [hB_eq y j₁, hB_eq y j₂]
        _ = if j₁ = j₂ then 1 else 0 := hB j₁ j₂
    exact ⟨Q, orthMat_of_cols Q hQcols, hB_eq⟩
  · rintro ⟨Q, hQ, hB_eq⟩
    have hbot0 : ∀ k : β, ∀ j : Fin r, dotProduct (uBot k) (b j) = 0 := by
      intro k j
      unfold dotProduct
      have hsub : ∑ y : ι, uBot k y * b j y =
          ∑ a : Fin r, Q a j * dotProduct (uTop a) (uBot k) := by
        have ht : ∀ y : ι, uBot k y * b j y =
            ∑ a : Fin r, Q a j * (uTop a y * uBot k y) := fun y => by
          dsimp [b]
          rw [hB_eq y j, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
        simp_rw [ht]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum]
        rfl
      rw [hsub]
      simp [huCross]
    have hpBot0 : ∀ k : β, pBot k = 0 := fun k => by
      simp [pBot, hbot0]
    have hsumTop0 : ∑ a : Fin r, (1 - pTop a) = 0 := by
      rw [hbal]
      simp [hpBot0]
    have hpTop1 : ∀ a : Fin r, pTop a = 1 := by
      intro a
      have ha0 : 1 - pTop a = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a' _ => sub_nonneg.mpr (hpTop_le a')).mp
          hsumTop0 a (Finset.mem_univ a)
      linarith only [ha0]
    have hzero : (∑ a : Fin r, (lamTop a - lamCut) * (1 - pTop a)) +
        (∑ k : β, (lamCut - lamBot k) * pBot k) = 0 := by
      simp [hpTop1, hpBot0]
    linarith only [hgap, hzero]

-- ---------------------------------------------------------------------------
-- Lemma 3: Unique Orthogonal Procrustes Alignment for Positive Diagonal C_k
-- ---------------------------------------------------------------------------

def rightMulTable (inst : FBInstance) (star : FBTable inst)
    (Q : Fin inst.r → Fin inst.r → ℝ) : FBTable inst where
  F x z j := ∑ i : Fin inst.r, star.F x z i * Q i j
  B y j := ∑ i : Fin inst.r, star.B y i * Q i j

lemma rightMulTable_id (inst : FBInstance) (star : FBTable inst) :
    rightMulTable inst star (fun i j => if i = j then 1 else 0) = star := by
  ext x z j
  · simp [rightMulTable]
  · simp [rightMulTable]

lemma orth_vec_norm_sq {r : ℕ} (v : Fin r → ℝ) (Q : Fin r → Fin r → ℝ) (hQ : OrthMat Q) :
    ∑ j : Fin r, (∑ i : Fin r, v i * Q i j) ^ 2 = ∑ i : Fin r, (v i) ^ 2 := by
  have hsq : ∀ j : Fin r, (∑ i : Fin r, v i * Q i j) ^ 2 =
      ∑ i₁ : Fin r, ∑ i₂ : Fin r, v i₁ * v i₂ * (Q i₁ j * Q i₂ j) := fun j => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ i₂ : Fin r,
      ∑ j : Fin r, v i₁ * v i₂ * (Q i₁ j * Q i₂ j) =
        if i₁ = i₂ then (v i₁) ^ 2 else 0 := fun i₂ => by
    rw [← Finset.mul_sum, hQ.2 i₁ i₂]
    by_cases h : i₁ = i₂
    · subst h; simp [sq]
    · simp [h]
  simp_rw [hinner]
  simp

lemma orthMat_diag_le_one {r : ℕ} (Q : Fin r → Fin r → ℝ) (hQ : OrthMat Q) (i : Fin r) :
    Q i i ≤ 1 := by
  have hcol : ∑ j : Fin r, (Q j i) ^ 2 = 1 := by
    have h := hQ.1 i i
    simpa [sq] using h
  have hle : (Q i i) ^ 2 ≤ ∑ j : Fin r, (Q j i) ^ 2 :=
    Finset.single_le_sum (f := fun j => (Q j i) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hsq : (Q i i) ^ 2 ≤ 1 := by linarith only [hcol, hle]
  nlinarith only [hsq]

lemma orthMat_eq_id_of_diag_one {r : ℕ} (Q : Fin r → Fin r → ℝ) (hQ : OrthMat Q)
    (hdiag : ∀ i : Fin r, Q i i = 1) :
    ∀ i j : Fin r, Q i j = if i = j then 1 else 0 := by
  intro i j
  by_cases hij : i = j
  · subst hij; simp [hdiag i]
  · simp only [hij, ↓reduceIte]
    have hcol : ∑ a : Fin r, (Q a j) ^ 2 = 1 := by
      have h := hQ.1 j j
      simpa [sq] using h
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin r))
      (fun a => (Q a j) ^ 2) (Finset.mem_univ j)
    dsimp only at hsplit
    rw [hdiag j, one_pow] at hsplit
    have hrest0 : ∑ a ∈ Finset.univ.erase j, (Q a j) ^ 2 = 0 := by
      linarith only [hcol, hsplit]
    have hi0 : (Q i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).mp
        hrest0 i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    exact sq_eq_zero_iff.mp hi0

lemma procrustes_unique_diag (inst : FBInstance) (cur star : FBTable inst)
    (hM : ∀ cand : FBTable inst,
      GlobalMin inst cur cand ↔ ∃ Q : Fin inst.r → Fin inst.r → ℝ, OrthMat Q ∧ cand = rightMulTable inst star Q)
    (c : Fin inst.r → ℝ) (hc : ∀ i : Fin inst.r, 0 < c i)
    (hC : ∀ i j : Fin inst.r,
      (∑ x : StatePair inst, ∑ z : Fin inst.nZ, star.F x z i * cur.F x z j) +
      (∑ y : StatePair inst, star.B y i * cur.B y j) = if i = j then c i else 0) :
    RefitOp inst cur = {star} := by
  have hstar_gm : GlobalMin inst cur star :=
    (hM star).mpr ⟨_, orthMat_id inst.r, (rightMulTable_id inst star).symm⟩
  -- Key identity for changeSq difference under orthogonal right-multiplication Q.
  have hdiff : ∀ Q : Fin inst.r → Fin inst.r → ℝ, OrthMat Q →
      changeSq inst cur (rightMulTable inst star Q) - changeSq inst cur star =
        2 * ∑ i : Fin inst.r, c i * (1 - Q i i) := by
    intro Q hQ
    have hvec_diff : ∀ u v : Fin inst.r → ℝ,
        (∑ j : Fin inst.r, ((∑ i : Fin inst.r, u i * Q i j) - v j) ^ 2) -
          (∑ j : Fin inst.r, (u j - v j) ^ 2) =
          2 * ∑ i : Fin inst.r, ∑ j : Fin inst.r, u i * v j * ((if i = j then 1 else 0) - Q i j) := by
      intro u v
      have h1 : ∑ j : Fin inst.r, ((∑ i : Fin inst.r, u i * Q i j) - v j) ^ 2 =
          (∑ i : Fin inst.r, (u i) ^ 2) -
            2 * (∑ i : Fin inst.r, ∑ j : Fin inst.r, u i * v j * Q i j) +
            (∑ j : Fin inst.r, (v j) ^ 2) := by
        have ht : ∀ j : Fin inst.r, ((∑ i : Fin inst.r, u i * Q i j) - v j) ^ 2 =
            (∑ i : Fin inst.r, u i * Q i j) ^ 2 -
              2 * (∑ i : Fin inst.r, u i * v j * Q i j) + (v j) ^ 2 := fun j => by
          have hm : (∑ i : Fin inst.r, u i * Q i j) * v j =
              ∑ i : Fin inst.r, u i * v j * Q i j := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_; ring
          calc ((∑ i : Fin inst.r, u i * Q i j) - v j) ^ 2
              = (∑ i : Fin inst.r, u i * Q i j) ^ 2 -
                  2 * ((∑ i : Fin inst.r, u i * Q i j) * v j) + (v j) ^ 2 := by ring
            _ = (∑ i : Fin inst.r, u i * Q i j) ^ 2 -
                  2 * (∑ i : Fin inst.r, u i * v j * Q i j) + (v j) ^ 2 := by rw [hm]
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [orth_vec_norm_sq u Q hQ, ← Finset.mul_sum, Finset.sum_comm]
      have h2 : ∑ j : Fin inst.r, (u j - v j) ^ 2 =
          (∑ i : Fin inst.r, (u i) ^ 2) -
            2 * (∑ i : Fin inst.r, ∑ j : Fin inst.r, u i * v j * (if i = j then 1 else 0)) +
            (∑ j : Fin inst.r, (v j) ^ 2) := by
        have ht : ∀ j : Fin inst.r, (u j - v j) ^ 2 =
            (u j) ^ 2 - 2 * (u j * v j) + (v j) ^ 2 := fun j => by ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [← Finset.mul_sum]
        have hdiag : ∑ i : Fin inst.r, ∑ j : Fin inst.r,
            u i * v j * (if i = j then (1 : ℝ) else 0) = ∑ i : Fin inst.r, u i * v i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hite : ∀ j : Fin inst.r,
              u i * v j * (if i = j then (1 : ℝ) else 0) =
                if j = i then u i * v i else 0 := fun j => by
            by_cases h : j = i
            · subst h; simp
            · have h' : i ≠ j := Ne.symm h
              simp [h, h']
          simp_rw [hite]
          simp
        rw [hdiag]
      rw [h1, h2]
      have hcomb : (∑ i : Fin inst.r, ∑ j : Fin inst.r, u i * v j * (if i = j then 1 else 0)) -
          (∑ i : Fin inst.r, ∑ j : Fin inst.r, u i * v j * Q i j) =
          ∑ i : Fin inst.r, ∑ j : Fin inst.r, u i * v j * ((if i = j then 1 else 0) - Q i j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      linarith only [hcomb]
    unfold changeSq FStepSq BStepSq rightMulTable
    have hF : (∑ x : StatePair inst, ∑ z : Fin inst.nZ, ∑ j : Fin inst.r,
          ((∑ i : Fin inst.r, star.F x z i * Q i j) - cur.F x z j) ^ 2) -
        (∑ x : StatePair inst, ∑ z : Fin inst.nZ, ∑ j : Fin inst.r,
          (star.F x z j - cur.F x z j) ^ 2) =
        2 * ∑ i : Fin inst.r, ∑ j : Fin inst.r,
          (∑ x : StatePair inst, ∑ z : Fin inst.nZ, star.F x z i * cur.F x z j) *
            ((if i = j then 1 else 0) - Q i j) := by
      rw [← Finset.sum_sub_distrib]
      have hxz : ∀ x : StatePair inst,
          (∑ z : Fin inst.nZ, ∑ j : Fin inst.r,
            ((∑ i : Fin inst.r, star.F x z i * Q i j) - cur.F x z j) ^ 2) -
          (∑ z : Fin inst.nZ, ∑ j : Fin inst.r, (star.F x z j - cur.F x z j) ^ 2) =
          2 * ∑ i : Fin inst.r, ∑ j : Fin inst.r,
            (∑ z : Fin inst.nZ, star.F x z i * cur.F x z j) *
              ((if i = j then 1 else 0) - Q i j) := fun x => by
        rw [← Finset.sum_sub_distrib]
        simp_rw [hvec_diff, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
      simp_rw [hxz, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
    have hB : (∑ y : StatePair inst, ∑ j : Fin inst.r,
          ((∑ i : Fin inst.r, star.B y i * Q i j) - cur.B y j) ^ 2) -
        (∑ y : StatePair inst, ∑ j : Fin inst.r, (star.B y j - cur.B y j) ^ 2) =
        2 * ∑ i : Fin inst.r, ∑ j : Fin inst.r,
          (∑ y : StatePair inst, star.B y i * cur.B y j) *
            ((if i = j then 1 else 0) - Q i j) := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hvec_diff, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
    have hsumC : (∑ i : Fin inst.r, ∑ j : Fin inst.r,
          (∑ x : StatePair inst, ∑ z : Fin inst.nZ, star.F x z i * cur.F x z j) *
            ((if i = j then 1 else 0) - Q i j)) +
        (∑ i : Fin inst.r, ∑ j : Fin inst.r,
          (∑ y : StatePair inst, star.B y i * cur.B y j) *
            ((if i = j then 1 else 0) - Q i j)) =
        ∑ i : Fin inst.r, c i * (1 - Q i i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin inst.r,
          (∑ x : StatePair inst, ∑ z : Fin inst.nZ, star.F x z i * cur.F x z j) *
              ((if i = j then 1 else 0) - Q i j) +
            (∑ y : StatePair inst, star.B y i * cur.B y j) *
              ((if i = j then 1 else 0) - Q i j) =
          if j = i then c i * (1 - Q i i) else 0 := fun j => by
        rw [← add_mul, hC i j]
        by_cases h : j = i
        · subst h; simp
        · have h' : i ≠ j := Ne.symm h
          simp [h, h']
      simp_rw [hterm]
      simp
    linarith only [hF, hB, hsumC]
  ext cand
  simp only [RefitOp, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hgm, hclosest⟩
    rcases (hM cand).mp hgm with ⟨Q, hQ, rfl⟩
    have hle := hclosest star hstar_gm
    have hd := hdiff Q hQ
    have hsum_le : ∑ i : Fin inst.r, c i * (1 - Q i i) ≤ 0 := by
      linarith only [hle, hd]
    have hterm_nn : ∀ i : Fin inst.r, 0 ≤ c i * (1 - Q i i) := fun i =>
      mul_nonneg (le_of_lt (hc i)) (sub_nonneg.mpr (orthMat_diag_le_one Q hQ i))
    have hsum0 : ∑ i : Fin inst.r, c i * (1 - Q i i) = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg fun i _ => hterm_nn i)
    have hdiag : ∀ i : Fin inst.r, Q i i = 1 := by
      intro i
      have hi0 : c i * (1 - Q i i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => hterm_nn i').mp hsum0 i (Finset.mem_univ i)
      have h1 : 1 - Q i i = 0 := (mul_eq_zero.mp hi0).resolve_left (ne_of_gt (hc i))
      linarith only [h1]
    have hQid := orthMat_eq_id_of_diag_one Q hQ hdiag
    have hQfun : Q = fun i j => if i = j then 1 else 0 := by
      funext i j; exact hQid i j
    rw [hQfun, rightMulTable_id]
  · rintro rfl
    refine ⟨hstar_gm, fun other hother => ?_⟩
    rcases (hM other).mp hother with ⟨Q, hQ, rfl⟩
    have hd := hdiff Q hQ
    have hnn : 0 ≤ ∑ i : Fin inst.r, c i * (1 - Q i i) :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (le_of_lt (hc i)) (sub_nonneg.mpr (orthMat_diag_le_one Q hQ i))
    linarith only [hd, hnn]

end FrontierRL.ForwardBackward527

namespace FrontierRL.ForwardBackward527

open scoped BigOperators

-- ---------------------------------------------------------------------------
-- Section 3: Theorem 1A (Empty Fixed-Point Set on 3-State Cyclic MDP)
-- ---------------------------------------------------------------------------

def cycNext : Fin 3 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0

lemma cycNext_zero : cycNext 0 = 1 := rfl
lemma cycNext_one : cycNext 1 = 2 := rfl
lemma cycNext_two : cycNext 2 = 0 := rfl

lemma cycNext_cube (s : Fin 3) : cycNext (cycNext (cycNext s)) = s := by
  fin_cases s <;> rfl

-- 3-state, 1-action deterministic cyclic MDP instance for arbitrary γ ∈ (0, 1) and task set Z.
noncomputable def threeCycleInstance (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1)
    (nZ : ℕ) (hnZ : 0 < nZ)
    (task : Fin nZ → (Fin 2 → ℝ)) (htask : Function.Injective task)
    (q : Fin nZ → ℝ) (hq_pos : ∀ z, 0 < q z) (hq_sum : ∑ z : Fin nZ, q z = 1) :
    FBInstance where
  nS := 3
  hnS := by decide
  nA := 1
  hnA := by decide
  r := 2
  hr_pos := by decide
  hr_lt := by decide
  nZ := nZ
  hnZ := hnZ
  P x s' := if s' = cycNext x.1 then 1 else 0
  P_nonneg x s' := by split_ifs <;> norm_num
  P_sum x := by
    rw [Fin.sum_univ_three]
    rcases x with ⟨s, a⟩
    fin_cases s <;> simp [cycNext]
  γ := γ
  γ_pos := hγ_pos
  γ_lt := hγ_lt
  d _ := 1 / 3
  d_pos _ := by norm_num
  d_sum := by
    rw [Fintype.sum_prod_type]
    simp
  ρ _ := 1 / 3
  ρ_pos _ := by norm_num
  ρ_sum := by
    rw [Fintype.sum_prod_type]
    simp
  task := task
  task_inj := htask
  q := q
  q_pos := hq_pos
  q_sum := hq_sum

def shiftP (w : Fin 3 → ℝ) : Fin 3 → ℝ := fun s => w (cycNext s)

def shiftPT (w : Fin 3 → ℝ) : Fin 3 → ℝ := ![w 2, w 0, w 1]

noncomputable def cycM (γ : ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun s => (w s + γ * w (cycNext s) + γ ^ 2 * w (cycNext (cycNext s))) / (1 + γ + γ ^ 2)

noncomputable def cycMT (γ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun s => (u s + γ * shiftPT u s + γ ^ 2 * shiftPT (shiftPT u) s) / (1 + γ + γ ^ 2)

lemma one_add_γ_add_γ_sq_pos {γ : ℝ} (hγ : 0 < γ) : 0 < 1 + γ + γ ^ 2 := by
  nlinarith only [hγ]

lemma cycM_eq_sub_shift (γ : ℝ) (hγ : 0 < γ) (w : Fin 3 → ℝ) (s : Fin 3) :
    cycM γ w s - γ * cycM γ w (cycNext s) = (1 - γ) * w s := by
  have hden : 1 + γ + γ ^ 2 ≠ 0 := ne_of_gt (one_add_γ_add_γ_sq_pos hγ)
  unfold cycM
  fin_cases s <;> dsimp [cycNext] <;> field_simp [hden] <;> ring

lemma cycM_solve (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1) (f b : Fin 3 → ℝ)
    (heq : ∀ s : Fin 3, f s = (1 - γ) * b s + γ * f (cycNext s)) :
    ∀ s : Fin 3, f s = cycM γ b s := by
  have hden : 1 + γ + γ ^ 2 ≠ 0 := ne_of_gt (one_add_γ_add_γ_sq_pos hγ_pos)
  have h0 : f 0 = (1 - γ) * b 0 + γ * f 1 := heq 0
  have h1 : f 1 = (1 - γ) * b 1 + γ * f 2 := heq 1
  have h2 : f 2 = (1 - γ) * b 2 + γ * f 0 := heq 2
  have h1m : 1 - γ ≠ 0 := by linarith only [hγ_lt]
  intro s
  unfold cycM
  fin_cases s
  · change f 0 = (b 0 + γ * b 1 + γ ^ 2 * b 2) / (1 + γ + γ ^ 2)
    have hlin : (1 - γ) * (1 + γ + γ ^ 2) * f 0 =
        (1 - γ) * (b 0 + γ * b 1 + γ ^ 2 * b 2) := by
      linear_combination h0 + γ * h1 + γ ^ 2 * h2
    have hlin' : (1 + γ + γ ^ 2) * f 0 = b 0 + γ * b 1 + γ ^ 2 * b 2 := by
      apply mul_left_cancel₀ h1m
      linarith only [hlin]
    field_simp [hden]
    linarith only [hlin']
  · change f 1 = (b 1 + γ * b 2 + γ ^ 2 * b 0) / (1 + γ + γ ^ 2)
    have hlin : (1 - γ) * (1 + γ + γ ^ 2) * f 1 =
        (1 - γ) * (b 1 + γ * b 2 + γ ^ 2 * b 0) := by
      linear_combination h1 + γ * h2 + γ ^ 2 * h0
    have hlin' : (1 + γ + γ ^ 2) * f 1 = b 1 + γ * b 2 + γ ^ 2 * b 0 := by
      apply mul_left_cancel₀ h1m
      linarith only [hlin]
    field_simp [hden]
    linarith only [hlin']
  · change f 2 = (b 2 + γ * b 0 + γ ^ 2 * b 1) / (1 + γ + γ ^ 2)
    have hlin : (1 - γ) * (1 + γ + γ ^ 2) * f 2 =
        (1 - γ) * (b 2 + γ * b 0 + γ ^ 2 * b 1) := by
      linear_combination h2 + γ * h0 + γ ^ 2 * h1
    have hlin' : (1 + γ + γ ^ 2) * f 2 = b 2 + γ * b 0 + γ ^ 2 * b 1 := by
      apply mul_left_cancel₀ h1m
      linarith only [hlin]
    field_simp [hden]
    linarith only [hlin']

lemma dotProduct_cycM_eq_cycMT (γ : ℝ) (v u : Fin 3 → ℝ) :
    dotProduct (cycM γ v) u = dotProduct v (cycMT γ u) := by
  simp only [dotProduct, Fin.sum_univ_three, cycM, cycMT, shiftPT,
    cycNext_zero, cycNext_one, cycNext_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma cycMT_eq_sub_shiftPT (γ : ℝ) (hγ : 0 < γ) (u : Fin 3 → ℝ) (s : Fin 3) :
    cycMT γ u s - γ * shiftPT (cycMT γ u) s = (1 - γ) * u s := by
  have hden : 1 + γ + γ ^ 2 ≠ 0 := ne_of_gt (one_add_γ_add_γ_sq_pos hγ)
  fin_cases s
  · change cycMT γ u 0 - γ * cycMT γ u 2 = (1 - γ) * u 0
    simp only [cycMT, shiftPT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [hden]; ring
  · change cycMT γ u 1 - γ * cycMT γ u 0 = (1 - γ) * u 1
    simp only [cycMT, shiftPT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [hden]; ring
  · change cycMT γ u 2 - γ * cycMT γ u 1 = (1 - γ) * u 2
    simp only [cycMT, shiftPT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [hden]; ring

-- Explicit cross product in ℝ^3.
def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma cross3_orth_left (a b : Fin 3 → ℝ) : dotProduct a (cross3 a b) = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma cross3_orth_right (a b : Fin 3 → ℝ) : dotProduct b (cross3 a b) = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma cross3_norm_sq (a b : Fin 3 → ℝ)
    (ha : dotProduct a a = 1) (hb : dotProduct b b = 1) (hab : dotProduct a b = 0) :
    dotProduct (cross3 a b) (cross3 a b) = 1 := by
  simp only [dotProduct, Fin.sum_univ_three, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at ha hb hab ⊢
  have hlag :
      (a 1 * b 2 - a 2 * b 1) * (a 1 * b 2 - a 2 * b 1) +
        (a 2 * b 0 - a 0 * b 2) * (a 2 * b 0 - a 0 * b 2) +
        (a 0 * b 1 - a 1 * b 0) * (a 0 * b 1 - a 1 * b 0) =
      (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) -
        (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2 := by ring
  rw [hlag, ha, hb, hab]
  ring

lemma vec3_eq_smul_of_orth (a b u v : Fin 3 → ℝ)
    (ha : dotProduct a a = 1) (hb : dotProduct b b = 1) (hu : dotProduct u u = 1)
    (hab : dotProduct a b = 0) (hau : dotProduct a u = 0) (hbu : dotProduct b u = 0)
    (hva : dotProduct a v = 0) (hvb : dotProduct b v = 0) :
    ∀ s : Fin 3, v s = dotProduct u v * u s := by
  let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun s j =>
    match j with
    | ⟨0, _⟩ => a s
    | ⟨1, _⟩ => b s
    | ⟨2, _⟩ => u s
  have hUtU : U.transpose * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three, U,
      Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp only [↓reduceIte]
    · simpa [dotProduct, Fin.sum_univ_three] using ha
    · simpa [dotProduct, Fin.sum_univ_three] using hab
    · simpa [dotProduct, Fin.sum_univ_three] using hau
    · rw [dotProduct_comm] at hab; simpa [dotProduct, Fin.sum_univ_three] using hab
    · simpa [dotProduct, Fin.sum_univ_three] using hb
    · simpa [dotProduct, Fin.sum_univ_three] using hbu
    · rw [dotProduct_comm] at hau; simpa [dotProduct, Fin.sum_univ_three] using hau
    · rw [dotProduct_comm] at hbu; simpa [dotProduct, Fin.sum_univ_three] using hbu
    · simpa [dotProduct, Fin.sum_univ_three] using hu
  have hUUt : U * U.transpose = 1 := Matrix.mul_eq_one_comm.mp hUtU
  intro s
  have hrow : ∀ t : Fin 3, a s * a t + b s * b t + u s * u t = if s = t then 1 else 0 := fun t => by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M s t) hUUt
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three, U] using h
  have hsum : ∑ t : Fin 3, (a s * a t + b s * b t + u s * u t) * v t = v s := by
    have ht : ∀ t : Fin 3, (a s * a t + b s * b t + u s * u t) * v t =
        if t = s then v s else 0 := fun t => by
      rw [hrow t]
      by_cases hst : t = s
      · subst hst; simp
      · have hst' : s ≠ t := Ne.symm hst
        simp [hst, hst']
    simp_rw [ht]
    simp
  have hexp : ∑ t : Fin 3, (a s * a t + b s * b t + u s * u t) * v t =
      a s * dotProduct a v + b s * dotProduct b v + u s * dotProduct u v := by
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  rw [hva, hvb] at hexp
  linarith only [hsum, hexp]

lemma quad_le_zero_imp {α β : ℝ} (h : ∀ t : ℝ, 2 * α * t + β * t ^ 2 ≤ 0) :
    α = 0 ∧ β ≤ 0 := by
  have hα : α = 0 := by
    by_contra hne
    let d : ℝ := |β| + 1
    have hd : 0 < d := by positivity
    have hspec := h (α / d)
    have hβ_ge : -|β| ≤ β := neg_abs_le β
    have hpos_fac : 0 < 2 * d + β := by dsimp [d]; linarith only [hβ_ge, abs_nonneg β]
    have hα_sq : 0 < α ^ 2 := sq_pos_of_ne_zero hne
    have hval : 2 * α * (α / d) + β * (α / d) ^ 2 = α ^ 2 * (2 * d + β) / d ^ 2 := by
      field_simp [ne_of_gt hd]
    have hgt : 0 < 2 * α * (α / d) + β * (α / d) ^ 2 := by
      rw [hval]
      exact div_pos (mul_pos hα_sq hpos_fac) (sq_pos_of_pos hd)
    linarith only [hspec, hgt]
  refine ⟨hα, ?_⟩
  have h1 := h 1
  rw [hα] at h1
  linarith only [h1]

lemma shiftPT_eig_real (u : Fin 3 → ℝ) (hu : dotProduct u u = 1) (μ : ℝ)
    (heig : ∀ s : Fin 3, shiftPT u s = μ * u s) :
    μ = 1 ∧ u 0 = u 1 ∧ u 1 = u 2 := by
  have h0 : u 2 = μ * u 0 := by simpa [shiftPT] using heig 0
  have h1 : u 0 = μ * u 1 := by simpa [shiftPT] using heig 1
  have h2 : u 1 = μ * u 2 := by simpa [shiftPT] using heig 2
  have hc0 : (μ ^ 3 - 1) * u 0 = 0 := by
    have hstep : u 0 = μ ^ 3 * u 0 := by
      calc u 0 = μ * u 1 := h1
        _ = μ * (μ * u 2) := by rw [h2]
        _ = μ * (μ * (μ * u 0)) := by rw [h0]
        _ = μ ^ 3 * u 0 := by ring
    linarith only [hstep]
  have hc1 : (μ ^ 3 - 1) * u 1 = 0 := by
    have hstep : u 1 = μ ^ 3 * u 1 := by
      calc u 1 = μ * u 2 := h2
        _ = μ * (μ * u 0) := by rw [h0]
        _ = μ * (μ * (μ * u 1)) := by rw [h1]
        _ = μ ^ 3 * u 1 := by ring
    linarith only [hstep]
  have hc2 : (μ ^ 3 - 1) * u 2 = 0 := by
    have hstep : u 2 = μ ^ 3 * u 2 := by
      calc u 2 = μ * u 0 := h0
        _ = μ * (μ * u 1) := by rw [h1]
        _ = μ * (μ * (μ * u 2)) := by rw [h2]
        _ = μ ^ 3 * u 2 := by ring
    linarith only [hstep]
  have hcube : μ ^ 3 - 1 = 0 := by
    by_contra hne
    have hu0 : u 0 = 0 := (mul_eq_zero.mp hc0).resolve_left hne
    have hu1 : u 1 = 0 := (mul_eq_zero.mp hc1).resolve_left hne
    have hu2 : u 2 = 0 := (mul_eq_zero.mp hc2).resolve_left hne
    simp only [dotProduct, Fin.sum_univ_three, hu0, hu1, hu2] at hu
    norm_num at hu
  have hfac : (μ - 1) * ((μ + 1 / 2) ^ 2 + 3 / 4) = 0 := by
    have : (μ - 1) * ((μ + 1 / 2) ^ 2 + 3 / 4) = μ ^ 3 - 1 := by ring
    rw [this, hcube]
  have hpos : (μ + 1 / 2) ^ 2 + 3 / 4 ≠ 0 := by nlinarith only [sq_nonneg (μ + 1 / 2)]
  have hμ1 : μ = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos)
  rw [hμ1] at h0 h1 h2
  refine ⟨hμ1, by linarith only [h1], by linarith only [h2]⟩

lemma norm_cycM_zero_sum (γ : ℝ) (hγ_pos : 0 < γ) (x : Fin 3 → ℝ)
    (hx_norm : dotProduct x x = 1) (hx_sum : x 0 + x 1 + x 2 = 0) :
    dotProduct (cycM γ x) (cycM γ x) = (1 - γ) ^ 2 / (1 + γ + γ ^ 2) := by
  set w : Fin 3 → ℝ := cycM γ x
  have hden : 1 + γ + γ ^ 2 ≠ 0 := ne_of_gt (one_add_γ_add_γ_sq_pos hγ_pos)
  have hw_sum : w 0 + w 1 + w 2 = 0 := by
    dsimp [w, cycM]
    simp only [cycNext_zero, cycNext_one, cycNext_two]
    field_simp [hden]
    linear_combination (1 + γ + γ ^ 2) * hx_sum
  have heq0 := cycM_eq_sub_shift γ hγ_pos x 0
  have heq1 := cycM_eq_sub_shift γ hγ_pos x 1
  have heq2 := cycM_eq_sub_shift γ hγ_pos x 2
  simp only [cycNext_zero, cycNext_one, cycNext_two] at heq0 heq1 heq2
  have hnorm_id : (1 - γ) ^ 2 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) =
      (1 + γ + γ ^ 2) * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) - γ * (w 0 + w 1 + w 2) ^ 2 := by
    have h1 : (1 - γ) * x 0 = w 0 - γ * w 1 := heq0.symm
    have h2 : (1 - γ) * x 1 = w 1 - γ * w 2 := heq1.symm
    have h3 : (1 - γ) * x 2 = w 2 - γ * w 0 := heq2.symm
    calc (1 - γ) ^ 2 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2)
        = ((1 - γ) * x 0) ^ 2 + ((1 - γ) * x 1) ^ 2 + ((1 - γ) * x 2) ^ 2 := by ring
      _ = (w 0 - γ * w 1) ^ 2 + (w 1 - γ * w 2) ^ 2 + (w 2 - γ * w 0) ^ 2 := by rw [h1, h2, h3]
      _ = (1 + γ + γ ^ 2) * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) - γ * (w 0 + w 1 + w 2) ^ 2 := by ring
  simp only [dotProduct, Fin.sum_univ_three] at hx_norm ⊢
  rw [hx_norm, hw_sum] at hnorm_id
  field_simp [hden]
  linarith only [hnorm_id]

-- Theorem 1A: No admissible pair is a fixed point of the refit operator on the 3-cycle.
theorem threeCycle_no_fixed_point
    (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1)
    (nZ : ℕ) (hnZ : 0 < nZ)
    (task : Fin nZ → (Fin 2 → ℝ)) (htask : Function.Injective task)
    (q : Fin nZ → ℝ) (hq_pos : ∀ z, 0 < q z) (hq_sum : ∑ z : Fin nZ, q z = 1) :
    let inst := threeCycleInstance γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum
    ∀ tb : FBTable inst, Admissible inst tb → tb ∉ RefitOp inst tb := by
  intro inst tb hAdm hfix
  have hgm : GlobalMin inst tb tb := hfix.1
  rcases (globalMin_iff inst tb tb).mp hgm with ⟨_, hF_opt, hB_max⟩
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3_pos
  -- Normalized columns b₁, b₂ ∈ ℝ^3 of B̃ = (1/√3) B.
  let b₁ : Fin 3 → ℝ := fun s => tb.B (s, (0 : Fin 1)) (0 : Fin 2) / Real.sqrt 3
  let b₂ : Fin 3 → ℝ := fun s => tb.B (s, (0 : Fin 1)) (1 : Fin 2) / Real.sqrt 3
  have horth_tb : ∀ i j : Fin 2,
      ∑ s : Fin 3, (1 / 3 : ℝ) * tb.B (s, (0 : Fin 1)) i * tb.B (s, (0 : Fin 1)) j =
        if i = j then 1 else 0 := by
    intro i j
    have h := hAdm i j
    rw [Fintype.sum_prod_type] at h
    simpa [inst, threeCycleInstance, Fin.sum_univ_one] using h
  have hb₁_norm : dotProduct b₁ b₁ = 1 := by
    have h := horth_tb (0 : Fin 2) (0 : Fin 2)
    simp only [↓reduceIte, dotProduct, Fin.sum_univ_three, b₁] at h ⊢
    field_simp [hs3_ne]
    nlinarith only [h, hsq3]
  have hb₂_norm : dotProduct b₂ b₂ = 1 := by
    have h := horth_tb (1 : Fin 2) (1 : Fin 2)
    simp only [↓reduceIte, dotProduct, Fin.sum_univ_three, b₂] at h ⊢
    field_simp [hs3_ne]
    nlinarith only [h, hsq3]
  have hb₁₂_orth : dotProduct b₁ b₂ = 0 := by
    have h := horth_tb (0 : Fin 2) (1 : Fin 2)
    simp only [Fin.reduceEq, ↓reduceIte, dotProduct, Fin.sum_univ_three, b₁, b₂] at h ⊢
    field_simp [hs3_ne]
    nlinarith only [h, hsq3]
  -- Step 1: Exact fixed-point formula F_z = M B for every z.
  have hF_cycM : ∀ z : Fin nZ, ∀ i : Fin 2, ∀ s : Fin 3,
      tb.F (s, (0 : Fin 1)) z i = cycM γ (fun t => tb.B (t, (0 : Fin 1)) i) s := by
    intro z i
    apply cycM_solve γ hγ_pos hγ_lt (fun s => tb.F (s, (0 : Fin 1)) z i)
      (fun s => tb.B (s, (0 : Fin 1)) i)
    intro s
    have hopt := hF_opt (s, (0 : Fin 1)) z i
    rw [optF_formula] at hopt
    have hP : ∀ j : Fin 2,
        ∑ s' : Fin inst.nS, inst.P (s, (0 : Fin 1)) s' *
            tb.F (s', greedyPolicy inst tb s' z) z j =
          tb.F (cycNext s, (0 : Fin 1)) z j := fun j => by
      have hpol : ∀ s' : Fin 3, greedyPolicy inst tb s' z = (0 : Fin 1) := fun s' =>
        Fin.eq_zero (greedyPolicy inst tb s' z)
      change ∑ s' : Fin 3, inst.P (s, (0 : Fin 1)) s' *
          tb.F (s', greedyPolicy inst tb s' z) z j = _
      simp_rw [hpol]
      simp only [inst, threeCycleInstance]
      have hterm : ∀ s' : Fin 3,
          (if s' = cycNext s then (1 : ℝ) else 0) * tb.F (s', (0 : Fin 1)) z j =
            if s' = cycNext s then tb.F (cycNext s, (0 : Fin 1)) z j else 0 := fun s' => by
        by_cases h : s' = cycNext s
        · subst h; simp
        · simp [h]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp
    simp_rw [hP] at hopt
    have hB_orth : ∀ j : Fin 2,
        ∑ y : StatePair inst, inst.ρ y * tb.B y i * tb.B y j = if i = j then 1 else 0 :=
      fun j => hAdm i j
    simp_rw [hB_orth] at hopt
    have hsum_ite : ∑ j : Fin inst.r,
        (if i = j then (1 : ℝ) else 0) * tb.F (cycNext s, (0 : Fin 1)) z j =
        tb.F (cycNext s, (0 : Fin 1)) z i := by
      have ht : ∀ j : Fin inst.r,
          (if i = j then (1 : ℝ) else 0) * tb.F (cycNext s, (0 : Fin 1)) z j =
            if j = i then tb.F (cycNext s, (0 : Fin 1)) z i else 0 := fun j => by
        by_cases h : j = i
        · subst h; simp
        · have h' : i ≠ j := Ne.symm h
          simp [h, h']
      simp_rw [ht]
      simp
    rw [hsum_ite] at hopt
    exact hopt
  have hF_col0 : ∀ z : Fin nZ, ∀ s : Fin 3,
      tb.F (s, (0 : Fin 1)) z (0 : Fin 2) = Real.sqrt 3 * cycM γ b₁ s := by
    intro z s
    rw [hF_cycM z (0 : Fin 2) s]
    unfold cycM
    dsimp [b₁]
    have hden : 1 + γ + γ ^ 2 ≠ 0 := ne_of_gt (one_add_γ_add_γ_sq_pos hγ_pos)
    field_simp [hs3_ne, hden]
  have hF_col1 : ∀ z : Fin nZ, ∀ s : Fin 3,
      tb.F (s, (0 : Fin 1)) z (1 : Fin 2) = Real.sqrt 3 * cycM γ b₂ s := by
    intro z s
    rw [hF_cycM z (1 : Fin 2) s]
    unfold cycM
    dsimp [b₂]
    have hden : 1 + γ + γ ^ 2 ≠ 0 := ne_of_gt (one_add_γ_add_γ_sq_pos hγ_pos)
    field_simp [hs3_ne, hden]
  -- Step 2: Express gramTrace(B') via the linear operator A_op on ℝ^3.
  let Aop : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun v s =>
    (1 - γ) * v s +
      γ * (dotProduct v b₁ * cycM γ b₁ (cycNext s) + dotProduct v b₂ * cycM γ b₂ (cycNext s))
  have hAop_add : ∀ v w : Fin 3 → ℝ, ∀ s : Fin 3,
      Aop (fun t => v t + w t) s = Aop v s + Aop w s := by
    intro v w s
    dsimp [Aop]
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  have hAop_smul : ∀ c : ℝ, ∀ v : Fin 3 → ℝ, ∀ s : Fin 3,
      Aop (fun t => c * v t) s = c * Aop v s := by
    intro c v s
    dsimp [Aop]
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  have hAop_b₁ : ∀ s : Fin 3, Aop b₁ s = cycM γ b₁ s := by
    intro s
    dsimp [Aop]
    rw [hb₁_norm, hb₁₂_orth]
    have heq := cycM_eq_sub_shift γ hγ_pos b₁ s
    linarith only [heq]
  have hAop_b₂ : ∀ s : Fin 3, Aop b₂ s = cycM γ b₂ s := by
    intro s
    dsimp [Aop]
    rw [dotProduct_comm b₂ b₁, hb₁₂_orth, hb₂_norm]
    have heq := cycM_eq_sub_shift γ hγ_pos b₂ s
    linarith only [heq]
  -- Evaluate gramTrace on any pair of orthonormal vectors (v₁, v₂) in ℝ^3.
  have hgram_eval : ∀ v₁ v₂ : Fin 3 → ℝ,
      dotProduct v₁ v₁ = 1 → dotProduct v₂ v₂ = 1 → dotProduct v₁ v₂ = 0 →
      dotProduct (Aop v₁) (Aop v₁) + dotProduct (Aop v₂) (Aop v₂) ≤
        dotProduct (Aop b₁) (Aop b₁) + dotProduct (Aop b₂) (Aop b₂) := by
    intro v₁ v₂ hv₁ hv₂ hv₁₂
    let B' : StatePair inst → (Fin 2 → ℝ) := fun x =>
      ![Real.sqrt 3 * v₁ x.1, Real.sqrt 3 * v₂ x.1]
    have hB'_adm : AdmissibleB inst B' := by
      intro i j
      rw [Fintype.sum_prod_type]
      simp only [inst, threeCycleInstance, Fin.sum_univ_one, B']
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.sum_univ_three]
      · simp only [dotProduct, Fin.sum_univ_three] at hv₁
        change (1 / 3 : ℝ) * (Real.sqrt 3 * v₁ 0) * (Real.sqrt 3 * v₁ 0) +
          (1 / 3 : ℝ) * (Real.sqrt 3 * v₁ 1) * (Real.sqrt 3 * v₁ 1) +
          (1 / 3 : ℝ) * (Real.sqrt 3 * v₁ 2) * (Real.sqrt 3 * v₁ 2) = 1
        nlinarith only [hv₁, hsq3]
      · simp only [dotProduct, Fin.sum_univ_three] at hv₁₂
        change (1 / 3 : ℝ) * (Real.sqrt 3 * v₁ 0) * (Real.sqrt 3 * v₂ 0) +
          (1 / 3 : ℝ) * (Real.sqrt 3 * v₁ 1) * (Real.sqrt 3 * v₂ 1) +
          (1 / 3 : ℝ) * (Real.sqrt 3 * v₁ 2) * (Real.sqrt 3 * v₂ 2) = 0
        nlinarith only [hv₁₂, hsq3]
      · simp only [dotProduct, Fin.sum_univ_three] at hv₁₂
        change (1 / 3 : ℝ) * (Real.sqrt 3 * v₂ 0) * (Real.sqrt 3 * v₁ 0) +
          (1 / 3 : ℝ) * (Real.sqrt 3 * v₂ 1) * (Real.sqrt 3 * v₁ 1) +
          (1 / 3 : ℝ) * (Real.sqrt 3 * v₂ 2) * (Real.sqrt 3 * v₁ 2) = 0
        nlinarith only [hv₁₂, hsq3]
      · simp only [dotProduct, Fin.sum_univ_three] at hv₂
        change (1 / 3 : ℝ) * (Real.sqrt 3 * v₂ 0) * (Real.sqrt 3 * v₂ 0) +
          (1 / 3 : ℝ) * (Real.sqrt 3 * v₂ 1) * (Real.sqrt 3 * v₂ 1) +
          (1 / 3 : ℝ) * (Real.sqrt 3 * v₂ 2) * (Real.sqrt 3 * v₂ 2) = 1
        nlinarith only [hv₂, hsq3]
    have hopt_eval : ∀ (Bcand : StatePair inst → (Fin 2 → ℝ)) (w₁ w₂ : Fin 3 → ℝ),
        (∀ s, Bcand (s, (0 : Fin 1)) (0 : Fin 2) = Real.sqrt 3 * w₁ s) →
        (∀ s, Bcand (s, (0 : Fin 1)) (1 : Fin 2) = Real.sqrt 3 * w₂ s) →
        gramTrace inst tb Bcand =
          dotProduct (Aop w₁) (Aop w₁) + dotProduct (Aop w₂) (Aop w₂) := by
      intro Bcand w₁ w₂ hw₁ hw₂
      have hopt_col : ∀ (col : Fin 2) (w : Fin 3 → ℝ),
          (∀ s, Bcand (s, (0 : Fin 1)) col = Real.sqrt 3 * w s) →
          ∀ s : Fin 3, ∀ z : Fin nZ,
            optF inst tb Bcand (s, (0 : Fin 1)) z col = Real.sqrt 3 * Aop w s := by
        intro col w hw s z
        rw [optF_formula]
        have hP : ∀ j : Fin 2,
            ∑ s' : Fin inst.nS, inst.P (s, (0 : Fin 1)) s' *
                tb.F (s', greedyPolicy inst tb s' z) z j =
              tb.F (cycNext s, (0 : Fin 1)) z j := fun j => by
          have hpol : ∀ s' : Fin 3, greedyPolicy inst tb s' z = (0 : Fin 1) := fun s' =>
            Fin.eq_zero (greedyPolicy inst tb s' z)
          change ∑ s' : Fin 3, inst.P (s, (0 : Fin 1)) s' *
              tb.F (s', greedyPolicy inst tb s' z) z j = _
          simp_rw [hpol]
          simp only [inst, threeCycleInstance]
          have hterm : ∀ s' : Fin 3,
              (if s' = cycNext s then (1 : ℝ) else 0) * tb.F (s', (0 : Fin 1)) z j =
                if s' = cycNext s then tb.F (cycNext s, (0 : Fin 1)) z j else 0 := fun s' => by
            by_cases h : s' = cycNext s
            · subst h; simp
            · simp [h]
          simp_rw [hterm]
          rw [Finset.sum_ite_eq']
          simp
        simp_rw [hP]
        change (1 - inst.γ) * Bcand (s, (0 : Fin 1)) col +
          inst.γ * ∑ j : Fin 2, (∑ y : StatePair inst, inst.ρ y * Bcand y col * tb.B y j) *
            tb.F (cycNext s, (0 : Fin 1)) z j = Real.sqrt 3 * Aop w s
        rw [Fin.sum_univ_two]
        have hc0 : ∑ y : StatePair inst,
            inst.ρ y * Bcand y col * tb.B y (0 : Fin 2) = dotProduct w b₁ := by
          rw [Fintype.sum_prod_type]
          simp only [inst, threeCycleInstance, Fin.sum_univ_one, Fin.sum_univ_three, dotProduct,
            hw, b₁]
          field_simp [hs3_ne]
          rw [Real.sq_sqrt (by norm_num)]
        have hc1 : ∑ y : StatePair inst,
            inst.ρ y * Bcand y col * tb.B y (1 : Fin 2) = dotProduct w b₂ := by
          rw [Fintype.sum_prod_type]
          simp only [inst, threeCycleInstance, Fin.sum_univ_one, Fin.sum_univ_three, dotProduct,
            hw, b₂]
          field_simp [hs3_ne]
          rw [Real.sq_sqrt (by norm_num)]
        rw [hc0, hc1, hF_col0 z (cycNext s), hF_col1 z (cycNext s), hw s]
        dsimp [inst, threeCycleInstance, Aop]
        ring
      have hopt0 := hopt_col (0 : Fin 2) w₁ hw₁
      have hopt1 := hopt_col (1 : Fin 2) w₂ hw₂
      unfold gramTrace
      rw [Fintype.sum_prod_type]
      change ∑ s : Fin 3, ∑ a : Fin 1, ∑ z : Fin nZ,
          inst.d (s, a) * inst.q z * ∑ i : Fin 2, (optF inst tb Bcand (s, a) z i) ^ 2 = _
      have hsum1 : ∀ f : Fin 1 → ℝ, ∑ a : Fin 1, f a = f (0 : Fin 1) := fun f => Fin.sum_univ_one f
      have hsum2 : ∀ f : Fin 2 → ℝ, ∑ i : Fin 2, f i = f (0 : Fin 2) + f (1 : Fin 2) :=
        fun f => Fin.sum_univ_two f
      simp_rw [hsum1, hsum2]
      have hterm : ∀ s : Fin 3,
          ∑ z : Fin nZ, inst.d (s, (0 : Fin 1)) * inst.q z *
            (optF inst tb Bcand (s, (0 : Fin 1)) z (0 : Fin 2) ^ 2 +
              optF inst tb Bcand (s, (0 : Fin 1)) z (1 : Fin 2) ^ 2) =
          Aop w₁ s ^ 2 + Aop w₂ s ^ 2 := fun s => by
        have htz : ∀ z : Fin nZ,
            inst.d (s, (0 : Fin 1)) * inst.q z *
              (optF inst tb Bcand (s, (0 : Fin 1)) z (0 : Fin 2) ^ 2 +
                optF inst tb Bcand (s, (0 : Fin 1)) z (1 : Fin 2) ^ 2) =
            q z * (Aop w₁ s ^ 2 + Aop w₂ s ^ 2) := fun z => by
          rw [hopt0 s z, hopt1 s z]
          dsimp [inst, threeCycleInstance]
          have hsq3' : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          calc (1 / 3 : ℝ) * q z * ((Real.sqrt 3 * Aop w₁ s) ^ 2 + (Real.sqrt 3 * Aop w₂ s) ^ 2)
              = (1 / 3 : ℝ) * q z * (Real.sqrt 3 ^ 2 * (Aop w₁ s ^ 2 + Aop w₂ s ^ 2)) := by ring
            _ = (1 / 3 : ℝ) * q z * (3 * (Aop w₁ s ^ 2 + Aop w₂ s ^ 2)) := by rw [hsq3']
            _ = q z * (Aop w₁ s ^ 2 + Aop w₂ s ^ 2) := by ring
        simp_rw [htz]
        rw [← Finset.sum_mul, hq_sum, one_mul]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [dotProduct, Fin.sum_univ_three]
      ring
    have hle := hB_max B' hB'_adm
    have h1 := hopt_eval B' v₁ v₂ (fun s => rfl) (fun s => rfl)
    have h2 := hopt_eval tb.B b₁ b₂
      (fun s => by dsimp [b₁]; field_simp [hs3_ne])
      (fun s => by dsimp [b₂]; field_simp [hs3_ne])
    rw [h1, h2] at hle
    exact hle
  -- Step 3: Orthonormal completion u = b₁ × b₂ and purely algebraic perturbation.
  let u : Fin 3 → ℝ := cross3 b₁ b₂
  have hu_norm : dotProduct u u = 1 := cross3_norm_sq b₁ b₂ hb₁_norm hb₂_norm hb₁₂_orth
  have hb₁u : dotProduct b₁ u = 0 := cross3_orth_left b₁ b₂
  have hb₂u : dotProduct b₂ u = 0 := cross3_orth_right b₁ b₂
  have hAop_u : ∀ s : Fin 3, Aop u s = (1 - γ) * u s := by
    intro s
    dsimp [Aop]
    rw [dotProduct_comm u b₁, hb₁u, dotProduct_comm u b₂, hb₂u]
    ring
  have hquad1 : ∀ t : ℝ,
      2 * dotProduct (Aop b₁) (Aop u) * t +
        (dotProduct (Aop u) (Aop u) - dotProduct (Aop b₁) (Aop b₁)) * t ^ 2 ≤ 0 := by
    intro t
    have hden_pos : 0 < 1 + t ^ 2 := by positivity
    have hrt_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hden_pos
    have hrt_ne : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt hrt_pos
    have hrt_sq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (le_of_lt hden_pos)
    let v₁ : Fin 3 → ℝ := fun s => (1 / Real.sqrt (1 + t ^ 2)) * (b₁ s + t * u s)
    have hv₁_norm : dotProduct v₁ v₁ = 1 := by
      simp only [dotProduct, Fin.sum_univ_three, v₁]
      simp only [dotProduct, Fin.sum_univ_three] at hb₁_norm hu_norm hb₁u
      have hnum : (b₁ 0 + t * u 0) * (b₁ 0 + t * u 0) +
          (b₁ 1 + t * u 1) * (b₁ 1 + t * u 1) +
          (b₁ 2 + t * u 2) * (b₁ 2 + t * u 2) = 1 + t ^ 2 := by
        linear_combination hb₁_norm + 2 * t * hb₁u + t ^ 2 * hu_norm
      field_simp [hrt_ne]
      rw [hrt_sq]
      linarith only [hnum]
    have hv₁₂ : dotProduct v₁ b₂ = 0 := by
      simp only [dotProduct, Fin.sum_univ_three, v₁]
      simp only [dotProduct, Fin.sum_univ_three] at hb₁₂_orth hb₂u
      have hnum : (b₁ 0 + t * u 0) * b₂ 0 + (b₁ 1 + t * u 1) * b₂ 1 +
          (b₁ 2 + t * u 2) * b₂ 2 = 0 := by
        linear_combination hb₁₂_orth + t * hb₂u
      field_simp [hrt_ne]
      linarith only [hnum]
    have hle := hgram_eval v₁ b₂ hv₁_norm hb₂_norm hv₁₂
    have hle1 : dotProduct (Aop v₁) (Aop v₁) ≤ dotProduct (Aop b₁) (Aop b₁) := by
      linarith only [hle]
    have hAv₁ : ∀ s : Fin 3, Aop v₁ s = (1 / Real.sqrt (1 + t ^ 2)) * (Aop b₁ s + t * Aop u s) := by
      intro s
      have h1 := hAop_smul (1 / Real.sqrt (1 + t ^ 2)) (fun r => b₁ r + t * u r) s
      have h2 := hAop_add b₁ (fun r => t * u r) s
      have h3 := hAop_smul t u s
      dsimp [v₁]
      rw [h1, h2, h3]
    have hexp : dotProduct (Aop v₁) (Aop v₁) =
        (dotProduct (Aop b₁) (Aop b₁) + 2 * dotProduct (Aop b₁) (Aop u) * t +
          dotProduct (Aop u) (Aop u) * t ^ 2) / (1 + t ^ 2) := by
      simp only [dotProduct, Fin.sum_univ_three, hAv₁]
      field_simp [hrt_ne, ne_of_gt hden_pos]
      rw [hrt_sq]
      ring
    rw [hexp, div_le_iff₀ hden_pos] at hle1
    linarith only [hle1]
  have hquad2 : ∀ t : ℝ,
      2 * dotProduct (Aop b₂) (Aop u) * t +
        (dotProduct (Aop u) (Aop u) - dotProduct (Aop b₂) (Aop b₂)) * t ^ 2 ≤ 0 := by
    intro t
    have hden_pos : 0 < 1 + t ^ 2 := by positivity
    have hrt_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hden_pos
    have hrt_ne : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt hrt_pos
    have hrt_sq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (le_of_lt hden_pos)
    let v₂ : Fin 3 → ℝ := fun s => (1 / Real.sqrt (1 + t ^ 2)) * (b₂ s + t * u s)
    have hv₂_norm : dotProduct v₂ v₂ = 1 := by
      simp only [dotProduct, Fin.sum_univ_three, v₂]
      simp only [dotProduct, Fin.sum_univ_three] at hb₂_norm hu_norm hb₂u
      have hnum : (b₂ 0 + t * u 0) * (b₂ 0 + t * u 0) +
          (b₂ 1 + t * u 1) * (b₂ 1 + t * u 1) +
          (b₂ 2 + t * u 2) * (b₂ 2 + t * u 2) = 1 + t ^ 2 := by
        linear_combination hb₂_norm + 2 * t * hb₂u + t ^ 2 * hu_norm
      field_simp [hrt_ne]
      rw [hrt_sq]
      linarith only [hnum]
    have hv₁₂ : dotProduct b₁ v₂ = 0 := by
      simp only [dotProduct, Fin.sum_univ_three, v₂]
      simp only [dotProduct, Fin.sum_univ_three] at hb₁₂_orth hb₁u
      have hnum : b₁ 0 * (b₂ 0 + t * u 0) + b₁ 1 * (b₂ 1 + t * u 1) +
          b₁ 2 * (b₂ 2 + t * u 2) = 0 := by
        linear_combination hb₁₂_orth + t * hb₁u
      field_simp [hrt_ne]
      linarith only [hnum]
    have hle := hgram_eval b₁ v₂ hb₁_norm hv₂_norm hv₁₂
    have hle2 : dotProduct (Aop v₂) (Aop v₂) ≤ dotProduct (Aop b₂) (Aop b₂) := by
      linarith only [hle]
    have hAv₂ : ∀ s : Fin 3, Aop v₂ s = (1 / Real.sqrt (1 + t ^ 2)) * (Aop b₂ s + t * Aop u s) := by
      intro s
      have h1 := hAop_smul (1 / Real.sqrt (1 + t ^ 2)) (fun r => b₂ r + t * u r) s
      have h2 := hAop_add b₂ (fun r => t * u r) s
      have h3 := hAop_smul t u s
      dsimp [v₂]
      rw [h1, h2, h3]
    have hexp : dotProduct (Aop v₂) (Aop v₂) =
        (dotProduct (Aop b₂) (Aop b₂) + 2 * dotProduct (Aop b₂) (Aop u) * t +
          dotProduct (Aop u) (Aop u) * t ^ 2) / (1 + t ^ 2) := by
      simp only [dotProduct, Fin.sum_univ_three, hAv₂]
      field_simp [hrt_ne, ne_of_gt hden_pos]
      rw [hrt_sq]
      ring
    rw [hexp, div_le_iff₀ hden_pos] at hle2
    linarith only [hle2]
  rcases quad_le_zero_imp hquad1 with ⟨hα₁, hβ₁⟩
  rcases quad_le_zero_imp hquad2 with ⟨hα₂, _⟩
  -- Step 4: Determine u = ± (1/√3)(1, 1, 1).
  have h1m_pos : 0 < 1 - γ := by linarith only [hγ_lt]
  have h1m_ne : 1 - γ ≠ 0 := ne_of_gt h1m_pos
  have hMb₁_u : dotProduct b₁ (cycMT γ u) = 0 := by
    rw [← dotProduct_cycM_eq_cycMT]
    have hsc : dotProduct (Aop b₁) (Aop u) = (1 - γ) * dotProduct (cycM γ b₁) u := by
      simp only [dotProduct, Fin.sum_univ_three, hAop_b₁, hAop_u]
      ring
    rw [hα₁] at hsc
    exact (mul_eq_zero.mp hsc.symm).resolve_left h1m_ne
  have hMb₂_u : dotProduct b₂ (cycMT γ u) = 0 := by
    rw [← dotProduct_cycM_eq_cycMT]
    have hsc : dotProduct (Aop b₂) (Aop u) = (1 - γ) * dotProduct (cycM γ b₂) u := by
      simp only [dotProduct, Fin.sum_univ_three, hAop_b₂, hAop_u]
      ring
    rw [hα₂] at hsc
    exact (mul_eq_zero.mp hsc.symm).resolve_left h1m_ne
  set lam : ℝ := dotProduct u (cycMT γ u)
  have hMT_eig : ∀ s : Fin 3, cycMT γ u s = lam * u s :=
    vec3_eq_smul_of_orth b₁ b₂ u (cycMT γ u) hb₁_norm hb₂_norm hu_norm hb₁₂_orth hb₁u hb₂u
      hMb₁_u hMb₂_u
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have hzero : ∀ s : Fin 3, cycMT γ u s = 0 := fun s => by rw [hMT_eig s, h0, zero_mul]
    have hsub : ∀ s : Fin 3, (1 - γ) * u s = 0 := fun s => by
      have h := cycMT_eq_sub_shiftPT γ hγ_pos u s
      rw [hzero s] at h
      have hshift0 : shiftPT (cycMT γ u) s = 0 := by
        fin_cases s <;> simp [shiftPT, hzero]
      rw [hshift0] at h
      linarith only [h]
    have hu0 : ∀ s : Fin 3, u s = 0 := fun s => (mul_eq_zero.mp (hsub s)).resolve_left h1m_ne
    simp only [dotProduct, Fin.sum_univ_three, hu0] at hu_norm
    norm_num at hu_norm
  have hPT_eig : ∀ s : Fin 3, shiftPT u s = ((lam - (1 - γ)) / (γ * lam)) * u s := by
    intro s
    have h := cycMT_eq_sub_shiftPT γ hγ_pos u s
    have hsh : shiftPT (cycMT γ u) s = lam * shiftPT u s := by
      fin_cases s <;> simp [shiftPT, hMT_eig]
    rw [hMT_eig s, hsh] at h
    have hγlam : γ * lam ≠ 0 := mul_ne_zero (ne_of_gt hγ_pos) hlam_ne
    field_simp [hγlam]
    linarith only [h]
  rcases shiftPT_eig_real u hu_norm _ hPT_eig with ⟨_, hu01, hu12⟩
  have hu0_ne : u 0 ≠ 0 := by
    intro h0
    have h1 : u 1 = 0 := by linarith only [h0, hu01]
    have h2 : u 2 = 0 := by linarith only [h1, hu12]
    simp only [dotProduct, Fin.sum_univ_three, h0, h1, h2] at hu_norm
    norm_num at hu_norm
  -- Step 5: b₁ ⊥ u implies b₁ 0 + b₁ 1 + b₁ 2 = 0, giving the strict norm contradiction.
  have hb₁_sum : b₁ 0 + b₁ 1 + b₁ 2 = 0 := by
    simp only [dotProduct, Fin.sum_univ_three] at hb₁u
    have hfac : u 0 * (b₁ 0 + b₁ 1 + b₁ 2) = 0 := by
      rw [← hu12, ← hu01] at hb₁u
      linarith only [hb₁u]
    exact (mul_eq_zero.mp hfac).resolve_left hu0_ne
  have hAb₁_sq : dotProduct (Aop b₁) (Aop b₁) = (1 - γ) ^ 2 / (1 + γ + γ ^ 2) := by
    have heq : dotProduct (Aop b₁) (Aop b₁) = dotProduct (cycM γ b₁) (cycM γ b₁) := by
      simp only [dotProduct, Fin.sum_univ_three, hAop_b₁]
    rw [heq]
    exact norm_cycM_zero_sum γ hγ_pos b₁ hb₁_norm hb₁_sum
  have hAu_sq : dotProduct (Aop u) (Aop u) = (1 - γ) ^ 2 := by
    have heq : dotProduct (Aop u) (Aop u) = (1 - γ) ^ 2 * dotProduct u u := by
      simp only [dotProduct, Fin.sum_univ_three, hAop_u]
      ring
    rw [heq, hu_norm, mul_one]
  rw [hAu_sq, hAb₁_sq] at hβ₁
  have hden_pos : 0 < 1 + γ + γ ^ 2 := one_add_γ_add_γ_sq_pos hγ_pos
  have hle_div : (1 - γ) ^ 2 ≤ (1 - γ) ^ 2 / (1 + γ + γ ^ 2) := by linarith only [hβ₁]
  rw [le_div_iff₀ hden_pos] at hle_div
  have h1m_sq : 0 < (1 - γ) ^ 2 := sq_pos_of_pos h1m_pos
  nlinarith only [hle_div, h1m_sq, hγ_pos]

end FrontierRL.ForwardBackward527

namespace FrontierRL.ForwardBackward527

open scoped BigOperators

-- ---------------------------------------------------------------------------
-- Section 4: Core 3-Cycle Rotation Step (Lemma 4) and Theorem 1B
-- ---------------------------------------------------------------------------

-- Explicit constants for arbitrary γ ∈ (0, 1).
def cVal (γ : ℝ) : ℝ := 1 - γ

noncomputable def DVal (γ : ℝ) : ℝ := (4 - 2 * γ + γ ^ 2) / 4

noncomputable def xStar (γ : ℝ) : ℝ := cVal γ * (4 - γ) / (4 * DVal γ)

noncomputable def yStar (γ : ℝ) : ℝ := Real.sqrt 3 * cVal γ * γ / (4 * DVal γ)

noncomputable def lam2 (γ : ℝ) : ℝ := cVal γ ^ 2 / DVal γ

noncomputable def lamMin (γ : ℝ) : ℝ := cVal γ ^ 4 / DVal γ

lemma cVal_pos {γ : ℝ} (hγ_lt : γ < 1) : 0 < cVal γ := by
  unfold cVal; linarith only [hγ_lt]

lemma DVal_gt_three_fourths {γ : ℝ} (hγ_lt : γ < 1) : 3 / 4 < DVal γ := by
  unfold DVal
  nlinarith only [hγ_lt, sq_nonneg (γ - 1)]

lemma DVal_pos {γ : ℝ} (hγ_lt : γ < 1) : 0 < DVal γ := by
  linarith only [DVal_gt_three_fourths hγ_lt]

lemma four_sub_two_γ_add_sq_ne {γ : ℝ} (hγ_lt : γ < 1) : 4 - 2 * γ + γ ^ 2 ≠ 0 := by
  have h := DVal_pos hγ_lt
  unfold DVal at h
  linarith only [h]

lemma DVal_lt_one {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < 1) : DVal γ < 1 := by
  unfold DVal
  nlinarith only [hγ_pos, hγ_lt]

lemma xStar_sq_add_yStar_sq {γ : ℝ} (hγ_lt : γ < 1) :
    xStar γ ^ 2 + yStar γ ^ 2 = lam2 γ := by
  have hD : DVal γ ≠ 0 := ne_of_gt (DVal_pos hγ_lt)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold xStar yStar lam2
  field_simp [hD]
  rw [hsq3]
  unfold DVal
  ring

lemma lam2_lt_one {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < 1) : lam2 γ < 1 := by
  have hD : 0 < DVal γ := DVal_pos hγ_lt
  unfold lam2
  rw [div_lt_one hD]
  unfold cVal DVal
  nlinarith only [hγ_pos, hγ_lt]

lemma cVal_sq_lt_lam2 {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < 1) : cVal γ ^ 2 < lam2 γ := by
  have hD : 0 < DVal γ := DVal_pos hγ_lt
  have hD1 : DVal γ < 1 := DVal_lt_one hγ_pos hγ_lt
  have hc2 : 0 < cVal γ ^ 2 := sq_pos_of_pos (cVal_pos hγ_lt)
  unfold lam2
  rw [lt_div_iff₀ hD]
  nlinarith only [hc2, hD1]

lemma lamMin_lt_cVal_sq {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < 1) : lamMin γ < cVal γ ^ 2 := by
  have hD : 0 < DVal γ := DVal_pos hγ_lt
  have hc2 : 0 < cVal γ ^ 2 := sq_pos_of_pos (cVal_pos hγ_lt)
  have hlam : lam2 γ < 1 := lam2_lt_one hγ_pos hγ_lt
  unfold lamMin lam2 at *
  rw [div_lt_iff₀ hD] at hlam ⊢
  nlinarith only [hc2, hlam]

lemma lamMin_lt_lam2 {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < 1) : lamMin γ < lam2 γ :=
  lt_trans (lamMin_lt_cVal_sq hγ_pos hγ_lt) (cVal_sq_lt_lam2 hγ_pos hγ_lt)

lemma lam2_pos {γ : ℝ} (hγ_lt : γ < 1) : 0 < lam2 γ :=
  div_pos (sq_pos_of_pos (cVal_pos hγ_lt)) (DVal_pos hγ_lt)

-- Exact 6-phase angle sequences matching cos(kπ/3) and sin(kπ/3).
noncomputable def cosSix (k : ℕ) : ℝ :=
  match k % 6 with
  | 0 => 1
  | 1 => 1 / 2
  | 2 => -(1 / 2)
  | 3 => -1
  | 4 => -(1 / 2)
  | _ => 1 / 2

noncomputable def sinSix (k : ℕ) : ℝ :=
  match k % 6 with
  | 0 => 0
  | 1 => Real.sqrt 3 / 2
  | 2 => Real.sqrt 3 / 2
  | 3 => 0
  | 4 => -(Real.sqrt 3 / 2)
  | _ => -(Real.sqrt 3 / 2)

lemma cosSix_add_six (k : ℕ) : cosSix (k + 6) = cosSix k := by
  simp [cosSix]

lemma sinSix_add_six (k : ℕ) : sinSix (k + 6) = sinSix k := by
  simp [sinSix]

lemma cosSix_add_three (k : ℕ) : cosSix (k + 3) = -cosSix k := by
  have hm : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases hm with h | h | h | h | h | h <;>
    simp [cosSix, Nat.add_mod, h]

lemma sinSix_add_three (k : ℕ) : sinSix (k + 3) = -sinSix k := by
  have hm : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases hm with h | h | h | h | h | h <;>
    simp [sinSix, Nat.add_mod, h]

lemma cosSix_sq_add_sinSix_sq (k : ℕ) : cosSix k ^ 2 + sinSix k ^ 2 = 1 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hm : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases hm with h | h | h | h | h | h <;>
    simp [cosSix, sinSix, h] <;> ring_nf <;> rw [hsq3] <;> norm_num

lemma cosSix_succ (k : ℕ) :
    cosSix (k + 1) = (1 / 2) * cosSix k - (Real.sqrt 3 / 2) * sinSix k := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hm : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases hm with h | h | h | h | h | h <;>
    simp [cosSix, sinSix, Nat.add_mod, h] <;> nlinarith only [hsq3]

lemma sinSix_succ (k : ℕ) :
    sinSix (k + 1) = (Real.sqrt 3 / 2) * cosSix k + (1 / 2) * sinSix k := by
  have hm : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases hm with h | h | h | h | h | h <;>
    simp [cosSix, sinSix, Nat.add_mod, h] <;> ring

lemma cosSix_dot_add (k p : ℕ) :
    cosSix (k + p) * cosSix k + sinSix (k + p) * sinSix k = cosSix p := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hmk : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  have hmp : p % 6 = 0 ∨ p % 6 = 1 ∨ p % 6 = 2 ∨ p % 6 = 3 ∨ p % 6 = 4 ∨ p % 6 = 5 := by omega
  rcases hmk with h1 | h1 | h1 | h1 | h1 | h1 <;>
    rcases hmp with h2 | h2 | h2 | h2 | h2 | h2 <;>
    simp [cosSix, sinSix, Nat.add_mod, h1, h2] <;> nlinarith only [hsq3]

lemma cosSix_ne_one_of_bounds {p : ℕ} (hp1 : 1 ≤ p) (hp5 : p ≤ 5) : cosSix p ≠ 1 := by
  interval_cases p <;> simp [cosSix] <;> norm_num

lemma cosSix_eq_cos_and_sinSix_eq_sin (k : ℕ) :
    cosSix k = Real.cos ((k : ℝ) * Real.pi / 3) ∧
    sinSix k = Real.sin ((k : ℝ) * Real.pi / 3) := by
  induction k with
  | zero =>
    simp [cosSix, sinSix]
  | succ k ih =>
    rcases ih with ⟨hc, hs⟩
    have harg : (((k + 1 : ℕ) : ℝ) * Real.pi / 3) = (k : ℝ) * Real.pi / 3 + Real.pi / 3 := by
      push_cast; ring
    rw [harg, Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three,
      cosSix_succ, sinSix_succ, hc, hs]
    constructor <;> ring

-- Explicit orthonormal basis {e0, e1, e2} on Fin 3 → ℝ.
noncomputable def e0 : Fin 3 → ℝ :=
  ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]

noncomputable def e1 : Fin 3 → ℝ :=
  ![2 / (Real.sqrt 2 * Real.sqrt 3), -(1 / (Real.sqrt 2 * Real.sqrt 3)),
    -(1 / (Real.sqrt 2 * Real.sqrt 3))]

noncomputable def e2 : Fin 3 → ℝ :=
  ![0, -(1 / Real.sqrt 2), 1 / Real.sqrt 2]

lemma e0_dot_e0 : dotProduct e0 e0 = 1 := by
  have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [dotProduct, Fin.sum_univ_three, e0, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp [hs3]
  linarith only [hsq3]

lemma e1_dot_e1 : dotProduct e1 e1 = 1 := by
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [dotProduct, Fin.sum_univ_three, e1, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp [hs2, hs3]
  nlinarith only [hsq2, hsq3]

lemma e2_dot_e2 : dotProduct e2 e2 = 1 := by
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [dotProduct, Fin.sum_univ_three, e2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp [hs2]
  linarith only [hsq2]

lemma e0_dot_e1 : dotProduct e0 e1 = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, e0, e1, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma e0_dot_e2 : dotProduct e0 e2 = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, e0, e2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma e1_dot_e2 : dotProduct e1 e2 = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma e_basis_complete (u : Fin 3 → ℝ) (s : Fin 3) :
    u s = dotProduct e0 u * e0 s + dotProduct e1 u * e1 s + dotProduct e2 u * e2 s := by
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases s
  · change u 0 = dotProduct e0 u * e0 0 + dotProduct e1 u * e1 0 + dotProduct e2 u * e2 0
    simp only [dotProduct, Fin.sum_univ_three, e0, e1, e2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hs2, hs3]; ring_nf; rw [hsq2, hsq3]; ring
  · change u 1 = dotProduct e0 u * e0 1 + dotProduct e1 u * e1 1 + dotProduct e2 u * e2 1
    simp only [dotProduct, Fin.sum_univ_three, e0, e1, e2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hs2, hs3]; ring_nf; rw [hsq2, hsq3]; ring
  · change u 2 = dotProduct e0 u * e0 2 + dotProduct e1 u * e1 2 + dotProduct e2 u * e2 2
    simp only [dotProduct, Fin.sum_univ_three, e0, e1, e2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hs2, hs3]; ring_nf; rw [hsq2, hsq3]; ring

lemma shiftP_e0 (s : Fin 3) : e0 (cycNext s) = e0 s := by
  fin_cases s <;> rfl

lemma shiftP_e1 (s : Fin 3) :
    e1 (cycNext s) = -(1 / 2) * e1 s + (Real.sqrt 3 / 2) * e2 s := by
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases s
  · change e1 1 = -(1 / 2) * e1 0 + (Real.sqrt 3 / 2) * e2 0
    simp [e1, e2]; field_simp [hs2, hs3]
  · change e1 2 = -(1 / 2) * e1 1 + (Real.sqrt 3 / 2) * e2 1
    simp [e1, e2]; field_simp [hs2, hs3]; ring_nf; rw [hsq3]; ring
  · change e1 0 = -(1 / 2) * e1 2 + (Real.sqrt 3 / 2) * e2 2
    simp [e1, e2]; field_simp [hs2, hs3]; ring_nf; rw [hsq3]; ring

lemma shiftP_e2 (s : Fin 3) :
    e2 (cycNext s) = -(Real.sqrt 3 / 2) * e1 s - (1 / 2) * e2 s := by
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  fin_cases s
  · change e2 1 = -(Real.sqrt 3 / 2) * e1 0 - (1 / 2) * e2 0
    simp [e1, e2]; field_simp [hs2, hs3]
  · change e2 2 = -(Real.sqrt 3 / 2) * e1 1 - (1 / 2) * e2 1
    simp [e1, e2]; field_simp [hs2, hs3]; ring
  · change e2 0 = -(Real.sqrt 3 / 2) * e1 2 - (1 / 2) * e2 2
    simp [e1, e2]; field_simp [hs2, hs3]; ring

-- Rotated orthonormal basis (e0, vVec k, vPerp k) and wVec γ k.
noncomputable def vVec (k : ℕ) : Fin 3 → ℝ :=
  fun s => cosSix k * e1 s + sinSix k * e2 s

noncomputable def vPerp (k : ℕ) : Fin 3 → ℝ :=
  fun s => -sinSix k * e1 s + cosSix k * e2 s

noncomputable def wVec (γ : ℝ) (k : ℕ) : Fin 3 → ℝ :=
  fun s => xStar γ * vVec k s + yStar γ * vPerp k s

lemma vVec_add_six (k : ℕ) : vVec (k + 6) = vVec k := by
  funext s; simp [vVec, cosSix_add_six, sinSix_add_six]

lemma vPerp_add_six (k : ℕ) : vPerp (k + 6) = vPerp k := by
  funext s; simp [vPerp, cosSix_add_six, sinSix_add_six]

lemma wVec_add_six (γ : ℝ) (k : ℕ) : wVec γ (k + 6) = wVec γ k := by
  funext s; simp [wVec, vVec_add_six, vPerp_add_six]

lemma vVec_add_three (k : ℕ) (s : Fin 3) : vVec (k + 3) s = -vVec k s := by
  simp only [vVec, cosSix_add_three, sinSix_add_three]; ring

lemma vPerp_add_three (k : ℕ) (s : Fin 3) : vPerp (k + 3) s = -vPerp k s := by
  simp only [vPerp, cosSix_add_three, sinSix_add_three]; ring

lemma wVec_add_three (γ : ℝ) (k : ℕ) (s : Fin 3) : wVec γ (k + 3) s = -wVec γ k s := by
  simp only [wVec, vVec_add_three, vPerp_add_three]; ring

lemma dot_lincomb (a b c d : ℝ) (u₁ u₂ : Fin 3 → ℝ)
    (h11 : dotProduct u₁ u₁ = 1) (h22 : dotProduct u₂ u₂ = 1) (h12 : dotProduct u₁ u₂ = 0) :
    dotProduct (fun s => a * u₁ s + b * u₂ s) (fun s => c * u₁ s + d * u₂ s) =
      a * c + b * d := by
  simp only [dotProduct, Fin.sum_univ_three] at h11 h22 h12 ⊢
  linear_combination (a * c) * h11 + (a * d + b * c) * h12 + (b * d) * h22

lemma e0_dot_vVec (k : ℕ) : dotProduct e0 (vVec k) = 0 := by
  have h1 := e0_dot_e1
  have h2 := e0_dot_e2
  simp only [dotProduct, Fin.sum_univ_three, vVec] at h1 h2 ⊢
  linear_combination cosSix k * h1 + sinSix k * h2

lemma e0_dot_vPerp (k : ℕ) : dotProduct e0 (vPerp k) = 0 := by
  have h1 := e0_dot_e1
  have h2 := e0_dot_e2
  simp only [dotProduct, Fin.sum_univ_three, vPerp] at h1 h2 ⊢
  linear_combination -sinSix k * h1 + cosSix k * h2

lemma e0_dot_wVec (γ : ℝ) (k : ℕ) : dotProduct e0 (wVec γ k) = 0 := by
  have h1 := e0_dot_vVec k
  have h2 := e0_dot_vPerp k
  simp only [dotProduct, Fin.sum_univ_three, wVec] at h1 h2 ⊢
  linear_combination xStar γ * h1 + yStar γ * h2

lemma vVec_dot_vVec (k : ℕ) : dotProduct (vVec k) (vVec k) = 1 := by
  have h := dot_lincomb (cosSix k) (sinSix k) (cosSix k) (sinSix k) e1 e2
    e1_dot_e1 e2_dot_e2 e1_dot_e2
  have hsq := cosSix_sq_add_sinSix_sq k
  change dotProduct (fun s => cosSix k * e1 s + sinSix k * e2 s)
      (fun s => cosSix k * e1 s + sinSix k * e2 s) = 1
  linarith only [h, hsq]

lemma vPerp_dot_vPerp (k : ℕ) : dotProduct (vPerp k) (vPerp k) = 1 := by
  have h := dot_lincomb (-sinSix k) (cosSix k) (-sinSix k) (cosSix k) e1 e2
    e1_dot_e1 e2_dot_e2 e1_dot_e2
  have hsq := cosSix_sq_add_sinSix_sq k
  change dotProduct (fun s => -sinSix k * e1 s + cosSix k * e2 s)
      (fun s => -sinSix k * e1 s + cosSix k * e2 s) = 1
  linarith only [h, hsq]

lemma vVec_dot_vPerp (k : ℕ) : dotProduct (vVec k) (vPerp k) = 0 := by
  have h := dot_lincomb (cosSix k) (sinSix k) (-sinSix k) (cosSix k) e1 e2
    e1_dot_e1 e2_dot_e2 e1_dot_e2
  change dotProduct (fun s => cosSix k * e1 s + sinSix k * e2 s)
      (fun s => -sinSix k * e1 s + cosSix k * e2 s) = 0
  linarith only [h]

lemma vVec_dot_add (k p : ℕ) : dotProduct (vVec (k + p)) (vVec k) = cosSix p := by
  have h := dot_lincomb (cosSix (k + p)) (sinSix (k + p)) (cosSix k) (sinSix k) e1 e2
    e1_dot_e1 e2_dot_e2 e1_dot_e2
  have hc := cosSix_dot_add k p
  change dotProduct (fun s => cosSix (k + p) * e1 s + sinSix (k + p) * e2 s)
      (fun s => cosSix k * e1 s + sinSix k * e2 s) = cosSix p
  linarith only [h, hc]

lemma rotated_basis_complete (k : ℕ) (u : Fin 3 → ℝ) (s : Fin 3) :
    u s = dotProduct e0 u * e0 s + dotProduct (vVec k) u * vVec k s +
      dotProduct (vPerp k) u * vPerp k s := by
  have hbase := e_basis_complete u s
  have hsq := cosSix_sq_add_sinSix_sq k
  have hv1 : dotProduct (vVec k) u = cosSix k * dotProduct e1 u + sinSix k * dotProduct e2 u := by
    simp only [dotProduct, Fin.sum_univ_three, vVec]; ring
  have hv2 : dotProduct (vPerp k) u = -sinSix k * dotProduct e1 u + cosSix k * dotProduct e2 u := by
    simp only [dotProduct, Fin.sum_univ_three, vPerp]; ring
  rw [hv1, hv2]
  dsimp [vVec, vPerp]
  linear_combination hbase - (dotProduct e1 u * e1 s + dotProduct e2 u * e2 s) * hsq

lemma shiftP_vVec (k : ℕ) (s : Fin 3) :
    vVec k (cycNext s) = -(1 / 2) * vVec k s + (Real.sqrt 3 / 2) * vPerp k s := by
  dsimp [vVec, vPerp]
  rw [shiftP_e1 s, shiftP_e2 s]
  ring

lemma shiftP_vPerp (k : ℕ) (s : Fin 3) :
    vPerp k (cycNext s) = -(Real.sqrt 3 / 2) * vVec k s - (1 / 2) * vPerp k s := by
  dsimp [vVec, vPerp]
  rw [shiftP_e1 s, shiftP_e2 s]
  ring

lemma vVec_succ_decomp (k : ℕ) (s : Fin 3) :
    vVec (k + 1) s = (1 / 2) * vVec k s + (Real.sqrt 3 / 2) * vPerp k s := by
  dsimp [vVec, vPerp]
  rw [cosSix_succ, sinSix_succ]
  ring

lemma vPerp_succ_decomp (k : ℕ) (s : Fin 3) :
    vPerp (k + 1) s = -(Real.sqrt 3 / 2) * vVec k s + (1 / 2) * vPerp k s := by
  dsimp [vVec, vPerp]
  rw [cosSix_succ, sinSix_succ]
  ring

lemma wVec_succ_decomp {γ : ℝ} (hγ_lt : γ < 1) (k : ℕ) (s : Fin 3) :
    wVec γ (k + 1) s =
      (cVal γ ^ 2 / (2 * DVal γ)) * vVec k s +
        (Real.sqrt 3 * cVal γ / (2 * DVal γ)) * vPerp k s := by
  have hD : DVal γ ≠ 0 := ne_of_gt (DVal_pos hγ_lt)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  dsimp [wVec]
  rw [vVec_succ_decomp, vPerp_succ_decomp]
  have hcoef1 : (1 / 2) * xStar γ - (Real.sqrt 3 / 2) * yStar γ = cVal γ ^ 2 / (2 * DVal γ) := by
    unfold xStar yStar cVal
    field_simp [hD]
    ring_nf; rw [hsq3]; ring
  have hcoef2 : (Real.sqrt 3 / 2) * xStar γ + (1 / 2) * yStar γ =
      Real.sqrt 3 * cVal γ / (2 * DVal γ) := by
    unfold xStar yStar cVal
    field_simp [hD]
    ring
  calc xStar γ * ((1 / 2) * vVec k s + Real.sqrt 3 / 2 * vPerp k s) +
        yStar γ * (-(Real.sqrt 3 / 2) * vVec k s + (1 / 2) * vPerp k s)
      = ((1 / 2) * xStar γ - (Real.sqrt 3 / 2) * yStar γ) * vVec k s +
          ((Real.sqrt 3 / 2) * xStar γ + (1 / 2) * yStar γ) * vPerp k s := by ring
    _ = (cVal γ ^ 2 / (2 * DVal γ)) * vVec k s +
          (Real.sqrt 3 * cVal γ / (2 * DVal γ)) * vPerp k s := by rw [hcoef1, hcoef2]

-- Core 3x3 operator K(θ_k) and its Gram matrix M3(θ_k) = K(θ_k)ᵀ K(θ_k).
noncomputable def tildeBCyc (k : ℕ) (s : Fin 3) (i : Fin 2) : ℝ :=
  match i with
  | ⟨0, _⟩ => e0 s
  | ⟨1, _⟩ => vVec k s

noncomputable def tildeFCyc (γ : ℝ) (k : ℕ) (s : Fin 3) (i : Fin 2) : ℝ :=
  match i with
  | ⟨0, _⟩ => e0 s
  | ⟨1, _⟩ => wVec γ k s

noncomputable def KMat (γ : ℝ) (k : ℕ) (x y : Fin 3) : ℝ :=
  (if x = y then cVal γ else 0) +
    γ * (e0 (cycNext x) * e0 y + wVec γ k (cycNext x) * vVec k y)

noncomputable def M3 (γ : ℝ) (k : ℕ) (y₁ y₂ : Fin 3) : ℝ :=
  ∑ x : Fin 3, KMat γ k x y₁ * KMat γ k x y₂

lemma KMat_mulVec (γ : ℝ) (k : ℕ) (u : Fin 3 → ℝ) (x : Fin 3) :
    ∑ y : Fin 3, KMat γ k x y * u y =
      cVal γ * u x + γ * (dotProduct e0 u * e0 x + dotProduct (vVec k) u * wVec γ k (cycNext x)) := by
  unfold KMat
  have hsplit : ∀ y : Fin 3,
      ((if x = y then cVal γ else 0) +
          γ * (e0 (cycNext x) * e0 y + wVec γ k (cycNext x) * vVec k y)) * u y =
        (if y = x then cVal γ * u y else 0) +
          γ * (e0 x * (e0 y * u y) + wVec γ k (cycNext x) * (vVec k y * u y)) := fun y => by
    rw [shiftP_e0 x]
    by_cases h : y = x
    · subst h; simp; ring
    · have h' : x ≠ y := Ne.symm h
      simp [h, h']; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ x (fun y => cVal γ * u y)]
  simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  congr 1
  simp only [dotProduct]
  ring

lemma KMat_e0 (γ : ℝ) (k : ℕ) (x : Fin 3) : ∑ y : Fin 3, KMat γ k x y * e0 y = e0 x := by
  rw [KMat_mulVec, e0_dot_e0, dotProduct_comm (vVec k) e0, e0_dot_vVec]
  unfold cVal; ring

lemma shiftP_wVec {γ : ℝ} (hγ_lt : γ < 1) (k : ℕ) (x : Fin 3) :
    γ * wVec γ k (cycNext x) =
      (-(cVal γ * γ * (2 + γ) / (4 * DVal γ))) * vVec k x +
        (Real.sqrt 3 * cVal γ * γ * (2 - γ) / (4 * DVal γ)) * vPerp k x := by
  have hD : DVal γ ≠ 0 := ne_of_gt (DVal_pos hγ_lt)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  dsimp [wVec]
  rw [shiftP_vVec, shiftP_vPerp]
  have hα : γ * (-(1 / 2) * xStar γ - (Real.sqrt 3 / 2) * yStar γ) =
      -(cVal γ * γ * (2 + γ) / (4 * DVal γ)) := by
    unfold xStar yStar
    field_simp [hD]
    ring_nf; rw [hsq3]; ring
  have hβ : γ * ((Real.sqrt 3 / 2) * xStar γ - (1 / 2) * yStar γ) =
      Real.sqrt 3 * cVal γ * γ * (2 - γ) / (4 * DVal γ) := by
    unfold xStar yStar
    field_simp [hD]
    ring
  calc γ * (xStar γ * (-(1 / 2) * vVec k x + Real.sqrt 3 / 2 * vPerp k x) +
          yStar γ * (-(Real.sqrt 3 / 2) * vVec k x - (1 / 2) * vPerp k x))
      = γ * (-(1 / 2) * xStar γ - (Real.sqrt 3 / 2) * yStar γ) * vVec k x +
          γ * ((Real.sqrt 3 / 2) * xStar γ - (1 / 2) * yStar γ) * vPerp k x := by ring
    _ = (-(cVal γ * γ * (2 + γ) / (4 * DVal γ))) * vVec k x +
          (Real.sqrt 3 * cVal γ * γ * (2 - γ) / (4 * DVal γ)) * vPerp k x := by rw [hα, hβ]

lemma KMat_vVec {γ : ℝ} (hγ_lt : γ < 1) (k : ℕ) (x : Fin 3) :
    ∑ y : Fin 3, KMat γ k x y * vVec k y =
      (cVal γ ^ 2 / DVal γ) * vVec k x +
        (Real.sqrt 3 * cVal γ * γ * (2 - γ) / (4 * DVal γ)) * vPerp k x := by
  have hD : DVal γ ≠ 0 := ne_of_gt (DVal_pos hγ_lt)
  rw [KMat_mulVec, e0_dot_vVec, vVec_dot_vVec]
  have hsh := shiftP_wVec hγ_lt k x
  have hcomb : cVal γ - cVal γ * γ * (2 + γ) / (4 * DVal γ) = cVal γ ^ 2 / DVal γ := by
    field_simp [hD]
    unfold cVal DVal
    ring
  calc cVal γ * vVec k x + γ * (0 * e0 x + 1 * wVec γ k (cycNext x))
      = cVal γ * vVec k x + γ * wVec γ k (cycNext x) := by ring
    _ = (cVal γ - cVal γ * γ * (2 + γ) / (4 * DVal γ)) * vVec k x +
          (Real.sqrt 3 * cVal γ * γ * (2 - γ) / (4 * DVal γ)) * vPerp k x := by
          rw [hsh]; ring
    _ = (cVal γ ^ 2 / DVal γ) * vVec k x +
          (Real.sqrt 3 * cVal γ * γ * (2 - γ) / (4 * DVal γ)) * vPerp k x := by rw [hcomb]

lemma KMat_vPerp (γ : ℝ) (k : ℕ) (x : Fin 3) :
    ∑ y : Fin 3, KMat γ k x y * vPerp k y = cVal γ * vPerp k x := by
  rw [KMat_mulVec, e0_dot_vPerp, vVec_dot_vPerp]
  ring

-- Lemma 4(1): K(θ_k) v(θ_{k+1}) = w(θ_{k+1}).
lemma KMat_vVec_succ {γ : ℝ} (hγ_lt : γ < 1) (k : ℕ) (x : Fin 3) :
    ∑ y : Fin 3, KMat γ k x y * vVec (k + 1) y = wVec γ (k + 1) x := by
  have h4D : 4 - 2 * γ + γ ^ 2 ≠ 0 := four_sub_two_γ_add_sq_ne hγ_lt
  have hlin : ∑ y : Fin 3, KMat γ k x y * vVec (k + 1) y =
      (1 / 2) * (∑ y : Fin 3, KMat γ k x y * vVec k y) +
        (Real.sqrt 3 / 2) * (∑ y : Fin 3, KMat γ k x y * vPerp k y) := by
    simp_rw [vVec_succ_decomp, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun y _ => by ring
  rw [hlin, KMat_vVec hγ_lt, KMat_vPerp, wVec_succ_decomp hγ_lt]
  have hc2 : (1 / 2) * (Real.sqrt 3 * cVal γ * γ * (2 - γ) / (4 * DVal γ)) +
      (Real.sqrt 3 / 2) * cVal γ = Real.sqrt 3 * cVal γ / (2 * DVal γ) := by
    unfold DVal
    field_simp [h4D]
    ring
  calc (1 / 2) * (cVal γ ^ 2 / DVal γ * vVec k x +
          Real.sqrt 3 * cVal γ * γ * (2 - γ) / (4 * DVal γ) * vPerp k x) +
        Real.sqrt 3 / 2 * (cVal γ * vPerp k x)
      = (cVal γ ^ 2 / (2 * DVal γ)) * vVec k x +
          ((1 / 2) * (Real.sqrt 3 * cVal γ * γ * (2 - γ) / (4 * DVal γ)) +
            (Real.sqrt 3 / 2) * cVal γ) * vPerp k x := by ring
    _ = (cVal γ ^ 2 / (2 * DVal γ)) * vVec k x +
          (Real.sqrt 3 * cVal γ / (2 * DVal γ)) * vPerp k x := by rw [hc2]

lemma KMat_vPerp_succ {γ : ℝ} (hγ_lt : γ < 1) (k : ℕ) (x : Fin 3) :
    ∑ y : Fin 3, KMat γ k x y * vPerp (k + 1) y =
      (-(Real.sqrt 3 * cVal γ ^ 2 / (2 * DVal γ))) * vVec k x +
        (cVal γ ^ 3 / (2 * DVal γ)) * vPerp k x := by
  have h4D : 4 - 2 * γ + γ ^ 2 ≠ 0 := four_sub_two_γ_add_sq_ne hγ_lt
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlin : ∑ y : Fin 3, KMat γ k x y * vPerp (k + 1) y =
      (-(Real.sqrt 3 / 2)) * (∑ y : Fin 3, KMat γ k x y * vVec k y) +
        (1 / 2) * (∑ y : Fin 3, KMat γ k x y * vPerp k y) := by
    simp_rw [vPerp_succ_decomp, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun y _ => by ring
  rw [hlin, KMat_vVec hγ_lt, KMat_vPerp]
  have hc2 : (-(Real.sqrt 3 / 2)) * (Real.sqrt 3 * cVal γ * γ * (2 - γ) / (4 * DVal γ)) +
      (1 / 2) * cVal γ = cVal γ ^ 3 / (2 * DVal γ) := by
    unfold cVal DVal
    field_simp [h4D]
    ring_nf; rw [hsq3]; ring
  calc (-(Real.sqrt 3 / 2)) * (cVal γ ^ 2 / DVal γ * vVec k x +
          Real.sqrt 3 * cVal γ * γ * (2 - γ) / (4 * DVal γ) * vPerp k x) +
        (1 / 2) * (cVal γ * vPerp k x)
      = (-(Real.sqrt 3 * cVal γ ^ 2 / (2 * DVal γ))) * vVec k x +
          ((-(Real.sqrt 3 / 2)) * (Real.sqrt 3 * cVal γ * γ * (2 - γ) / (4 * DVal γ)) +
            (1 / 2) * cVal γ) * vPerp k x := by ring
    _ = (-(Real.sqrt 3 * cVal γ ^ 2 / (2 * DVal γ))) * vVec k x +
          (cVal γ ^ 3 / (2 * DVal γ)) * vPerp k x := by rw [hc2]

-- Transpose action K(θ_k)ᵀ on basis vectors (e0, vVec k, vPerp k).
lemma KMatT_mulVec_basis (γ : ℝ) (k : ℕ) (u : Fin 3 → ℝ) (y : Fin 3) :
    ∑ x : Fin 3, KMat γ k x y * u x =
      dotProduct (fun x => ∑ z : Fin 3, KMat γ k x z * e0 z) u * e0 y +
      dotProduct (fun x => ∑ z : Fin 3, KMat γ k x z * vVec k z) u * vVec k y +
      dotProduct (fun x => ∑ z : Fin 3, KMat γ k x z * vPerp k z) u * vPerp k y := by
  have hcomp := rotated_basis_complete k (fun z => ∑ x : Fin 3, KMat γ k x z * u x) y
  have hdot : ∀ w : Fin 3 → ℝ,
      dotProduct w (fun z => ∑ x : Fin 3, KMat γ k x z * u x) =
        dotProduct (fun x => ∑ z : Fin 3, KMat γ k x z * w z) u := fun w => by
    unfold dotProduct
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [hdot e0, hdot (vVec k), hdot (vPerp k)] at hcomp
  exact hcomp

lemma M3_mulVec_eq (γ : ℝ) (k : ℕ) (u : Fin 3 → ℝ) (y₁ : Fin 3) :
    ∑ y₂ : Fin 3, M3 γ k y₁ y₂ * u y₂ =
      ∑ x : Fin 3, KMat γ k x y₁ * (∑ y₂ : Fin 3, KMat γ k x y₂ * u y₂) := by
  unfold M3
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y₂ _ => ?_
  ring

-- Lemma 4(2): Exact eigenpairs of M3(θ_k) = K(θ_k)ᵀ K(θ_k).
lemma M3_eig_e0 {γ : ℝ} (hγ_lt : γ < 1) (k : ℕ) (y : Fin 3) :
    ∑ y₂ : Fin 3, M3 γ k y y₂ * e0 y₂ = 1 * e0 y := by
  rw [M3_mulVec_eq]
  simp_rw [KMat_e0]
  rw [KMatT_mulVec_basis]
  simp_rw [KMat_e0, KMat_vVec hγ_lt, KMat_vPerp]
  have h1 : dotProduct e0 e0 = 1 := e0_dot_e0
  have h2 : dotProduct (fun x => cVal γ ^ 2 / DVal γ * vVec k x +
      Real.sqrt 3 * cVal γ * γ * (2 - γ) / (4 * DVal γ) * vPerp k x) e0 = 0 := by
    have hv := e0_dot_vVec k
    have hp := e0_dot_vPerp k
    simp only [dotProduct, Fin.sum_univ_three] at hv hp ⊢
    linear_combination (cVal γ ^ 2 / DVal γ) * hv +
      (Real.sqrt 3 * cVal γ * γ * (2 - γ) / (4 * DVal γ)) * hp
  have h3 : dotProduct (fun x => cVal γ * vPerp k x) e0 = 0 := by
    have hp := e0_dot_vPerp k
    simp only [dotProduct, Fin.sum_univ_three] at hp ⊢
    linear_combination cVal γ * hp
  rw [h1, h2, h3]
  ring

lemma M3_eig_vVec_succ {γ : ℝ} (hγ_lt : γ < 1) (k : ℕ) (y : Fin 3) :
    ∑ y₂ : Fin 3, M3 γ k y y₂ * vVec (k + 1) y₂ = lam2 γ * vVec (k + 1) y := by
  have hD : DVal γ ≠ 0 := ne_of_gt (DVal_pos hγ_lt)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [M3_mulVec_eq]
  simp_rw [KMat_vVec_succ hγ_lt]
  rw [KMatT_mulVec_basis]
  simp_rw [KMat_e0, KMat_vVec hγ_lt, KMat_vPerp]
  have hw : wVec γ (k + 1) = fun x => cVal γ ^ 2 / (2 * DVal γ) * vVec k x +
      Real.sqrt 3 * cVal γ / (2 * DVal γ) * vPerp k x := funext (wVec_succ_decomp hγ_lt k)
  rw [hw]
  have h0 : dotProduct e0 (fun x => cVal γ ^ 2 / (2 * DVal γ) * vVec k x +
      Real.sqrt 3 * cVal γ / (2 * DVal γ) * vPerp k x) = 0 := by
    have hv := e0_dot_vVec k
    have hp := e0_dot_vPerp k
    simp only [dotProduct, Fin.sum_univ_three] at hv hp ⊢
    linear_combination (cVal γ ^ 2 / (2 * DVal γ)) * hv +
      (Real.sqrt 3 * cVal γ / (2 * DVal γ)) * hp
  have h1 : dotProduct (fun x => cVal γ ^ 2 / DVal γ * vVec k x +
      Real.sqrt 3 * cVal γ * γ * (2 - γ) / (4 * DVal γ) * vPerp k x)
      (fun x => cVal γ ^ 2 / (2 * DVal γ) * vVec k x +
        Real.sqrt 3 * cVal γ / (2 * DVal γ) * vPerp k x) =
      lam2 γ * (1 / 2) := by
    rw [dot_lincomb _ _ _ _ (vVec k) (vPerp k) (vVec_dot_vVec k) (vPerp_dot_vPerp k) (vVec_dot_vPerp k)]
    unfold lam2
    field_simp [hD]
    ring_nf; rw [hsq3]; unfold cVal DVal; ring
  have h2 : dotProduct (fun x => cVal γ * vPerp k x)
      (fun x => cVal γ ^ 2 / (2 * DVal γ) * vVec k x +
        Real.sqrt 3 * cVal γ / (2 * DVal γ) * vPerp k x) =
      lam2 γ * (Real.sqrt 3 / 2) := by
    have hd := dot_lincomb 0 (cVal γ) (cVal γ ^ 2 / (2 * DVal γ))
      (Real.sqrt 3 * cVal γ / (2 * DVal γ)) (vVec k) (vPerp k)
      (vVec_dot_vVec k) (vPerp_dot_vPerp k) (vVec_dot_vPerp k)
    have hzero : (fun x => (0 : ℝ) * vVec k x + cVal γ * vPerp k x) =
        fun x => cVal γ * vPerp k x := by funext x; ring
    rw [hzero] at hd
    rw [hd]
    unfold lam2
    field_simp [hD]
    ring
  rw [h0, h1, h2, vVec_succ_decomp]
  ring

lemma M3_eig_vPerp_succ {γ : ℝ} (hγ_lt : γ < 1) (k : ℕ) (y : Fin 3) :
    ∑ y₂ : Fin 3, M3 γ k y y₂ * vPerp (k + 1) y₂ = lamMin γ * vPerp (k + 1) y := by
  have hD : DVal γ ≠ 0 := ne_of_gt (DVal_pos hγ_lt)
  rw [M3_mulVec_eq]
  simp_rw [KMat_vPerp_succ hγ_lt]
  rw [KMatT_mulVec_basis]
  simp_rw [KMat_e0, KMat_vVec hγ_lt, KMat_vPerp]
  have h0 : dotProduct e0 (fun x => -(Real.sqrt 3 * cVal γ ^ 2 / (2 * DVal γ)) * vVec k x +
      cVal γ ^ 3 / (2 * DVal γ) * vPerp k x) = 0 := by
    have hv := e0_dot_vVec k
    have hp := e0_dot_vPerp k
    simp only [dotProduct, Fin.sum_univ_three] at hv hp ⊢
    linear_combination (-(Real.sqrt 3 * cVal γ ^ 2 / (2 * DVal γ))) * hv +
      (cVal γ ^ 3 / (2 * DVal γ)) * hp
  have h1 : dotProduct (fun x => cVal γ ^ 2 / DVal γ * vVec k x +
      Real.sqrt 3 * cVal γ * γ * (2 - γ) / (4 * DVal γ) * vPerp k x)
      (fun x => -(Real.sqrt 3 * cVal γ ^ 2 / (2 * DVal γ)) * vVec k x +
        cVal γ ^ 3 / (2 * DVal γ) * vPerp k x) =
      lamMin γ * (-(Real.sqrt 3 / 2)) := by
    rw [dot_lincomb _ _ _ _ (vVec k) (vPerp k) (vVec_dot_vVec k) (vPerp_dot_vPerp k) (vVec_dot_vPerp k)]
    unfold lamMin
    field_simp [hD]
    unfold cVal DVal
    ring
  have h2 : dotProduct (fun x => cVal γ * vPerp k x)
      (fun x => -(Real.sqrt 3 * cVal γ ^ 2 / (2 * DVal γ)) * vVec k x +
        cVal γ ^ 3 / (2 * DVal γ) * vPerp k x) =
      lamMin γ * (1 / 2) := by
    have hd := dot_lincomb 0 (cVal γ) (-(Real.sqrt 3 * cVal γ ^ 2 / (2 * DVal γ)))
      (cVal γ ^ 3 / (2 * DVal γ)) (vVec k) (vPerp k)
      (vVec_dot_vVec k) (vPerp_dot_vPerp k) (vVec_dot_vPerp k)
    have hzero : (fun x => (0 : ℝ) * vVec k x + cVal γ * vPerp k x) =
        fun x => cVal γ * vPerp k x := by funext x; ring
    rw [hzero] at hd
    rw [hd]
    unfold lamMin
    field_simp [hD]
    ring
  rw [h0, h1, h2, vPerp_succ_decomp]
  ring

-- Lemma 4(3): Exact cross-Gramians and norms.
lemma vVec_succ_dot_vVec (k : ℕ) : dotProduct (vVec (k + 1)) (vVec k) = 1 / 2 := by
  simpa [cosSix] using vVec_dot_add k 1

lemma wVec_dot_wVec {γ : ℝ} (hγ_lt : γ < 1) (k : ℕ) :
    dotProduct (wVec γ k) (wVec γ k) = lam2 γ := by
  have h := dot_lincomb (xStar γ) (yStar γ) (xStar γ) (yStar γ) (vVec k) (vPerp k)
    (vVec_dot_vVec k) (vPerp_dot_vPerp k) (vVec_dot_vPerp k)
  have hxy := xStar_sq_add_yStar_sq hγ_lt
  change dotProduct (fun s => xStar γ * vVec k s + yStar γ * vPerp k s)
      (fun s => xStar γ * vVec k s + yStar γ * vPerp k s) = lam2 γ
  linarith only [h, hxy]

lemma wVec_succ_dot_wVec {γ : ℝ} (hγ_lt : γ < 1) (k : ℕ) :
    dotProduct (wVec γ (k + 1)) (wVec γ k) = lam2 γ / 2 := by
  have hD : DVal γ ≠ 0 := ne_of_gt (DVal_pos hγ_lt)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hfun : wVec γ (k + 1) = fun s => (cVal γ ^ 2 / (2 * DVal γ)) * vVec k s +
      (Real.sqrt 3 * cVal γ / (2 * DVal γ)) * vPerp k s :=
    funext (wVec_succ_decomp hγ_lt k)
  rw [hfun]
  have h := dot_lincomb (cVal γ ^ 2 / (2 * DVal γ)) (Real.sqrt 3 * cVal γ / (2 * DVal γ))
    (xStar γ) (yStar γ) (vVec k) (vPerp k) (vVec_dot_vVec k) (vPerp_dot_vPerp k) (vVec_dot_vPerp k)
  change dotProduct (fun s => cVal γ ^ 2 / (2 * DVal γ) * vVec k s +
      Real.sqrt 3 * cVal γ / (2 * DVal γ) * vPerp k s)
      (fun s => xStar γ * vVec k s + yStar γ * vPerp k s) = lam2 γ / 2
  rw [h]
  unfold xStar yStar lam2
  field_simp [hD]
  ring_nf; rw [hsq3]; unfold cVal DVal; ring

-- Lemma 4(4): Constant positive step sizes.
lemma vVec_step_sq (k : ℕ) : ∑ s : Fin 3, (vVec (k + 1) s - vVec k s) ^ 2 = 1 := by
  have h1 := vVec_dot_vVec (k + 1)
  have h2 := vVec_dot_vVec k
  have h12 := vVec_succ_dot_vVec k
  simp only [dotProduct, Fin.sum_univ_three] at h1 h2 h12 ⊢
  linarith only [h1, h2, h12]

lemma wVec_step_sq {γ : ℝ} (hγ_lt : γ < 1) (k : ℕ) :
    ∑ s : Fin 3, (wVec γ (k + 1) s - wVec γ k s) ^ 2 = lam2 γ := by
  have h1 := wVec_dot_wVec hγ_lt (k + 1)
  have h2 := wVec_dot_wVec hγ_lt k
  have h12 := wVec_succ_dot_wVec hγ_lt k
  simp only [dotProduct, Fin.sum_univ_three] at h1 h2 h12 ⊢
  linarith only [h1, h2, h12]

lemma outer_step_sq {γ : ℝ} (hγ_lt : γ < 1) (k : ℕ) :
    ∑ x : Fin 3, ∑ y : Fin 3,
      (wVec γ (k + 1) x * vVec (k + 1) y - wVec γ k x * vVec k y) ^ 2 =
      3 * lam2 γ / 2 := by
  have hexp : ∑ x : Fin 3, ∑ y : Fin 3,
      (wVec γ (k + 1) x * vVec (k + 1) y - wVec γ k x * vVec k y) ^ 2 =
      dotProduct (wVec γ (k + 1)) (wVec γ (k + 1)) * dotProduct (vVec (k + 1)) (vVec (k + 1)) +
      dotProduct (wVec γ k) (wVec γ k) * dotProduct (vVec k) (vVec k) -
      2 * dotProduct (wVec γ (k + 1)) (wVec γ k) * dotProduct (vVec (k + 1)) (vVec k) := by
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  rw [hexp, wVec_dot_wVec hγ_lt (k + 1), vVec_dot_vVec (k + 1),
    wVec_dot_wVec hγ_lt k, vVec_dot_vVec k,
    wVec_succ_dot_wVec hγ_lt k, vVec_succ_dot_vVec k]
  ring

-- ---------------------------------------------------------------------------
-- Theorem 1B: Exact Unique Period-6 Orbit on the 3-State Cyclic MDP
-- ---------------------------------------------------------------------------

noncomputable def threeCycleSeq
    (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1)
    (nZ : ℕ) (hnZ : 0 < nZ)
    (task : Fin nZ → (Fin 2 → ℝ)) (htask : Function.Injective task)
    (q : Fin nZ → ℝ) (hq_pos : ∀ z, 0 < q z) (hq_sum : ∑ z : Fin nZ, q z = 1)
    (k : ℕ) :
    FBTable (threeCycleInstance γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum) where
  F x _ i := Real.sqrt 3 * tildeFCyc γ k x.1 i
  B y i := Real.sqrt 3 * tildeBCyc k y.1 i

lemma threeCycleSeq_admissible
    (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1)
    (nZ : ℕ) (hnZ : 0 < nZ)
    (task : Fin nZ → (Fin 2 → ℝ)) (htask : Function.Injective task)
    (q : Fin nZ → ℝ) (hq_pos : ∀ z, 0 < q z) (hq_sum : ∑ z : Fin nZ, q z = 1)
    (k : ℕ) :
    Admissible (threeCycleInstance γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum)
      (threeCycleSeq γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum k) := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  intro i j
  rw [Fintype.sum_prod_type]
  simp only [threeCycleInstance, threeCycleSeq, Fin.sum_univ_one]
  fin_cases i <;> fin_cases j <;> simp only [tildeBCyc]
  · have h := e0_dot_e0
    simp only [dotProduct, Fin.sum_univ_three] at h ⊢
    change (1 / 3 : ℝ) * (Real.sqrt 3 * e0 0) * (Real.sqrt 3 * e0 0) +
      (1 / 3 : ℝ) * (Real.sqrt 3 * e0 1) * (Real.sqrt 3 * e0 1) +
      (1 / 3 : ℝ) * (Real.sqrt 3 * e0 2) * (Real.sqrt 3 * e0 2) = 1
    nlinarith only [h, hsq3]
  · have h := e0_dot_vVec k
    simp only [dotProduct, Fin.sum_univ_three] at h ⊢
    change (1 / 3 : ℝ) * (Real.sqrt 3 * e0 0) * (Real.sqrt 3 * vVec k 0) +
      (1 / 3 : ℝ) * (Real.sqrt 3 * e0 1) * (Real.sqrt 3 * vVec k 1) +
      (1 / 3 : ℝ) * (Real.sqrt 3 * e0 2) * (Real.sqrt 3 * vVec k 2) = 0
    nlinarith only [h, hsq3]
  · have h := e0_dot_vVec k
    simp only [dotProduct, Fin.sum_univ_three] at h ⊢
    change (1 / 3 : ℝ) * (Real.sqrt 3 * vVec k 0) * (Real.sqrt 3 * e0 0) +
      (1 / 3 : ℝ) * (Real.sqrt 3 * vVec k 1) * (Real.sqrt 3 * e0 1) +
      (1 / 3 : ℝ) * (Real.sqrt 3 * vVec k 2) * (Real.sqrt 3 * e0 2) = 0
    nlinarith only [h, hsq3]
  · have h := vVec_dot_vVec k
    simp only [dotProduct, Fin.sum_univ_three] at h ⊢
    change (1 / 3 : ℝ) * (Real.sqrt 3 * vVec k 0) * (Real.sqrt 3 * vVec k 0) +
      (1 / 3 : ℝ) * (Real.sqrt 3 * vVec k 1) * (Real.sqrt 3 * vVec k 1) +
      (1 / 3 : ℝ) * (Real.sqrt 3 * vVec k 2) * (Real.sqrt 3 * vVec k 2) = 1
    nlinarith only [h, hsq3]

lemma threeCycleSeq_targetH
    (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1)
    (nZ : ℕ) (hnZ : 0 < nZ)
    (task : Fin nZ → (Fin 2 → ℝ)) (htask : Function.Injective task)
    (q : Fin nZ → ℝ) (hq_pos : ∀ z, 0 < q z) (hq_sum : ∑ z : Fin nZ, q z = 1)
    (k : ℕ) (x : Fin 3 × Fin 1) (z : Fin nZ) (y : Fin 3 × Fin 1) :
    targetH (threeCycleInstance γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum)
      (threeCycleSeq γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum k) x z y =
      3 * KMat γ k x.1 y.1 := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rcases x with ⟨xs, xa⟩
  rcases y with ⟨ys, ya⟩
  have hxa : xa = (0 : Fin 1) := Subsingleton.elim _ _
  have hya : ya = (0 : Fin 1) := Subsingleton.elim _ _
  subst hxa; subst hya
  unfold targetH targetHWithPolicy predG
  have hpol : ∀ s' : Fin 3,
      greedyPolicy (threeCycleInstance γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum)
        (threeCycleSeq γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum k) s' z = (0 : Fin 1) :=
    fun _ => Fin.eq_zero _
  simp_rw [hpol]
  dsimp [threeCycleInstance, threeCycleSeq]
  have hPsum : ∑ s' : Fin 3, (if s' = cycNext xs then (1 : ℝ) else 0) *
      dotProduct (fun i => Real.sqrt 3 * tildeFCyc γ k s' i)
        (fun i => Real.sqrt 3 * tildeBCyc k ys i) =
      3 * (e0 (cycNext xs) * e0 ys + wVec γ k (cycNext xs) * vVec k ys) := by
    have ht : ∀ s' : Fin 3,
        (if s' = cycNext xs then (1 : ℝ) else 0) *
          dotProduct (fun i => Real.sqrt 3 * tildeFCyc γ k s' i)
            (fun i => Real.sqrt 3 * tildeBCyc k ys i) =
        if s' = cycNext xs then
          dotProduct (fun i => Real.sqrt 3 * tildeFCyc γ k (cycNext xs) i)
            (fun i => Real.sqrt 3 * tildeBCyc k ys i) else 0 := fun s' => by
      by_cases h : s' = cycNext xs
      · subst h; simp
      · simp [h]
    simp_rw [ht]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, dotProduct, Fin.sum_univ_two,
      tildeFCyc, tildeBCyc]
    calc Real.sqrt 3 * e0 (cycNext xs) * (Real.sqrt 3 * e0 ys) +
          Real.sqrt 3 * wVec γ k (cycNext xs) * (Real.sqrt 3 * vVec k ys)
        = (Real.sqrt 3 * Real.sqrt 3) * (e0 (cycNext xs) * e0 ys +
            wVec γ k (cycNext xs) * vVec k ys) := by ring
      _ = 3 * (e0 (cycNext xs) * e0 ys + wVec γ k (cycNext xs) * vVec k ys) := by rw [hsq3]
  rw [hPsum]
  unfold KMat cVal
  by_cases hxy : xs = ys
  · subst hxy
    simp; ring
  · have hpair : (xs, (0 : Fin 1)) ≠ (ys, (0 : Fin 1)) := fun h => hxy (congrArg Prod.fst h)
    simp [hxy, hpair]; ring

lemma threeCycleSeq_refitOp_singleton
    (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1)
    (nZ : ℕ) (hnZ : 0 < nZ)
    (task : Fin nZ → (Fin 2 → ℝ)) (htask : Function.Injective task)
    (q : Fin nZ → ℝ) (hq_pos : ∀ z, 0 < q z) (hq_sum : ∑ z : Fin nZ, q z = 1)
    (k : ℕ) :
    let inst := threeCycleInstance γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum
    let seq := threeCycleSeq γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum
    RefitOp inst (seq k) = {seq (k + 1)} := by
  intro inst seq
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3_pos
  have hsq_inv3 : Real.sqrt (1 / 3 : ℝ) * Real.sqrt (1 / 3 : ℝ) = 1 / 3 :=
    Real.mul_self_sqrt (by norm_num)
  have hrt3_mul : Real.sqrt (1 / 3 : ℝ) * Real.sqrt 3 = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  -- Evaluate gramM = M3 γ k.
  have hgramM : ∀ y₁ y₂ : Fin 3 × Fin 1, gramM inst (seq k) y₁ y₂ = M3 γ k y₁.1 y₂.1 := by
    intro y₁ y₂
    unfold gramM
    rw [Fintype.sum_prod_type]
    change ∑ xs : Fin 3, ∑ a : Fin 1, ∑ z : Fin nZ,
        inst.d (xs, a) * inst.q z * Real.sqrt (inst.ρ y₁) * Real.sqrt (inst.ρ y₂) *
          targetH inst (seq k) (xs, a) z y₁ * targetH inst (seq k) (xs, a) z y₂ = M3 γ k y₁.1 y₂.1
    have hsum1 : ∀ f : Fin 1 → ℝ, ∑ a : Fin 1, f a = f (0 : Fin 1) := fun f => Fin.sum_univ_one f
    simp_rw [hsum1]
    have hterm : ∀ xs : Fin 3,
        ∑ z : Fin nZ,
          inst.d (xs, (0 : Fin 1)) * inst.q z * Real.sqrt (inst.ρ y₁) * Real.sqrt (inst.ρ y₂) *
            targetH inst (seq k) (xs, (0 : Fin 1)) z y₁ *
            targetH inst (seq k) (xs, (0 : Fin 1)) z y₂ =
        KMat γ k xs y₁.1 * KMat γ k xs y₂.1 := fun xs => by
      have htz : ∀ z : Fin nZ,
          inst.d (xs, (0 : Fin 1)) * inst.q z * Real.sqrt (inst.ρ y₁) * Real.sqrt (inst.ρ y₂) *
            targetH inst (seq k) (xs, (0 : Fin 1)) z y₁ *
            targetH inst (seq k) (xs, (0 : Fin 1)) z y₂ =
          q z * (KMat γ k xs y₁.1 * KMat γ k xs y₂.1) := fun z => by
        rw [threeCycleSeq_targetH, threeCycleSeq_targetH]
        dsimp [inst, threeCycleInstance]
        calc (1 / 3 : ℝ) * q z * Real.sqrt (1 / 3) * Real.sqrt (1 / 3) *
              (3 * KMat γ k xs y₁.1) * (3 * KMat γ k xs y₂.1)
            = 3 * (Real.sqrt (1 / 3) * Real.sqrt (1 / 3)) * q z *
                (KMat γ k xs y₁.1 * KMat γ k xs y₂.1) := by ring
          _ = 3 * (1 / 3) * q z * (KMat γ k xs y₁.1 * KMat γ k xs y₂.1) := by rw [hsq_inv3]
          _ = q z * (KMat γ k xs y₁.1 * KMat γ k xs y₂.1) := by ring
      simp_rw [htz]
      rw [← Finset.sum_mul, hq_sum, one_mul]
    simp_rw [hterm]
    rfl
  -- Characterize GlobalMin via Lemma 1 + Lemma 2.
  let uTop : Fin 2 → (Fin 3 × Fin 1 → ℝ) := fun a y =>
    match a with
    | ⟨0, _⟩ => e0 y.1
    | ⟨1, _⟩ => vVec (k + 1) y.1
  let uBot : Fin 1 → (Fin 3 × Fin 1 → ℝ) := fun _ y => vPerp (k + 1) y.1
  let lamTop : Fin 2 → ℝ := fun a => match a with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => lam2 γ
  let lamBot : Fin 1 → ℝ := fun _ => lamMin γ
  have huTop_orth : ∀ a₁ a₂ : Fin 2, dotProduct (uTop a₁) (uTop a₂) = if a₁ = a₂ then 1 else 0 := by
    intro a₁ a₂
    unfold dotProduct
    rw [Fintype.sum_prod_type]
    have hsum1 : ∀ f : Fin 1 → ℝ, ∑ a : Fin 1, f a = f (0 : Fin 1) := fun f => Fin.sum_univ_one f
    simp_rw [hsum1]
    fin_cases a₁ <;> fin_cases a₂
    · simpa [uTop, dotProduct] using e0_dot_e0
    · simpa [uTop, dotProduct] using e0_dot_vVec (k + 1)
    · have h := e0_dot_vVec (k + 1)
      rw [dotProduct_comm] at h
      simpa [uTop, dotProduct] using h
    · simpa [uTop, dotProduct] using vVec_dot_vVec (k + 1)
  have huCross : ∀ a : Fin 2, ∀ b : Fin 1, dotProduct (uTop a) (uBot b) = 0 := by
    intro a b
    unfold dotProduct
    rw [Fintype.sum_prod_type]
    have hsum1 : ∀ f : Fin 1 → ℝ, ∑ a : Fin 1, f a = f (0 : Fin 1) := fun f => Fin.sum_univ_one f
    simp_rw [hsum1]
    fin_cases a
    · simpa [uTop, uBot, dotProduct] using e0_dot_vPerp (k + 1)
    · simpa [uTop, uBot, dotProduct] using vVec_dot_vPerp (k + 1)
  have hcomplete : ∀ v : Fin 3 × Fin 1 → ℝ, ∀ y : Fin 3 × Fin 1,
      v y = (∑ a : Fin 2, dotProduct (uTop a) v * uTop a y) +
        (∑ b : Fin 1, dotProduct (uBot b) v * uBot b y) := by
    intro v y
    rcases y with ⟨ys, ya⟩
    have hya : ya = (0 : Fin 1) := Subsingleton.elim _ _
    subst hya
    rw [Fin.sum_univ_two, Fin.sum_univ_one]
    have hc := rotated_basis_complete (k + 1) (fun s => v (s, (0 : Fin 1))) ys
    have hd : ∀ (w : Fin 3 → ℝ),
        dotProduct (fun y : Fin 3 × Fin 1 => w y.1) v =
          dotProduct w (fun s => v (s, (0 : Fin 1))) := fun w => by
      unfold dotProduct
      rw [Fintype.sum_prod_type]
      simp
    have hd0 : dotProduct (uTop (0 : Fin 2)) v = dotProduct e0 (fun s => v (s, (0 : Fin 1))) := hd e0
    have hd1 : dotProduct (uTop (1 : Fin 2)) v =
        dotProduct (vVec (k + 1)) (fun s => v (s, (0 : Fin 1))) := hd (vVec (k + 1))
    have hdb : dotProduct (uBot (0 : Fin 1)) v =
        dotProduct (vPerp (k + 1)) (fun s => v (s, (0 : Fin 1))) := hd (vPerp (k + 1))
    rw [hd0, hd1, hdb]
    exact hc
  have hEigTop : ∀ a : Fin 2, ∀ y : Fin 3 × Fin 1,
      ∑ y' : Fin 3 × Fin 1, gramM inst (seq k) y y' * uTop a y' = lamTop a * uTop a y := by
    intro a y
    rw [Fintype.sum_prod_type]
    have hsum1 : ∀ f : Fin 1 → ℝ, ∑ x : Fin 1, f x = f (0 : Fin 1) := fun f => Fin.sum_univ_one f
    simp_rw [hsum1, hgramM]
    fin_cases a
    · exact M3_eig_e0 hγ_lt k y.1
    · exact M3_eig_vVec_succ hγ_lt k y.1
  have hEigBot : ∀ b : Fin 1, ∀ y : Fin 3 × Fin 1,
      ∑ y' : Fin 3 × Fin 1, gramM inst (seq k) y y' * uBot b y' = lamBot b * uBot b y := by
    intro b y
    rw [Fintype.sum_prod_type]
    have hsum1 : ∀ f : Fin 1 → ℝ, ∑ x : Fin 1, f x = f (0 : Fin 1) := fun f => Fin.sum_univ_one f
    simp_rw [hsum1, hgramM]
    exact M3_eig_vPerp_succ hγ_lt k y.1
  have hTop_ge : ∀ a : Fin 2, lam2 γ ≤ lamTop a := by
    intro a
    fin_cases a
    · exact le_of_lt (lam2_lt_one hγ_pos hγ_lt)
    · exact le_rfl
  have hBot_lt : ∀ b : Fin 1, lamBot b < lam2 γ := fun _ => lamMin_lt_lam2 hγ_pos hγ_lt
  have hseq_next_trace : gramTrace inst (seq k) (seq (k + 1)).B = ∑ a : Fin 2, lamTop a := by
    rw [gramTrace_eq_matrix]
    have horth := (admissibleB_iff_tildeB_orth inst (seq (k + 1)).B).mp
      (threeCycleSeq_admissible γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum (k + 1))
    have hlem := (top_subspace_maximizer (gramM inst (seq k)) uTop uBot lamTop lamBot (lam2 γ)
      huTop_orth huCross hcomplete hEigTop hEigBot hTop_ge hBot_lt
      (tildeBOf inst (seq (k + 1)).B) horth).2
    apply hlem.mpr
    refine ⟨fun i j => if i = j then 1 else 0, orthMat_id 2, fun y j => ?_⟩
    unfold tildeBOf
    dsimp [inst, threeCycleInstance, seq, threeCycleSeq]
    rw [Fin.sum_univ_two]
    fin_cases j
    · simp only [tildeBCyc, uTop]
      change Real.sqrt (1 / 3) * (Real.sqrt 3 * e0 y.1) =
        e0 y.1 * (if (0 : Fin 2) = 0 then 1 else 0) +
          vVec (k + 1) y.1 * (if (1 : Fin 2) = 0 then 1 else 0)
      simp only [↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero]
      calc Real.sqrt (1 / 3) * (Real.sqrt 3 * e0 y.1)
          = (Real.sqrt (1 / 3) * Real.sqrt 3) * e0 y.1 := by ring
        _ = 1 * e0 y.1 := by rw [hrt3_mul]
        _ = e0 y.1 := one_mul _
    · simp only [tildeBCyc, uTop]
      change Real.sqrt (1 / 3) * (Real.sqrt 3 * vVec (k + 1) y.1) =
        e0 y.1 * (if (0 : Fin 2) = 1 then 1 else 0) +
          vVec (k + 1) y.1 * (if (1 : Fin 2) = 1 then 1 else 0)
      simp only [↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_add]
      calc Real.sqrt (1 / 3) * (Real.sqrt 3 * vVec (k + 1) y.1)
          = (Real.sqrt (1 / 3) * Real.sqrt 3) * vVec (k + 1) y.1 := by ring
        _ = 1 * vVec (k + 1) y.1 := by rw [hrt3_mul]
        _ = vVec (k + 1) y.1 := one_mul _
  -- Exact global minimizer characterization: M_k = { (seq (k+1)) Q : Q ∈ O(2) }.
  have hM : ∀ cand : FBTable inst,
      GlobalMin inst (seq k) cand ↔
        ∃ Q : Fin 2 → Fin 2 → ℝ, OrthMat Q ∧ cand = rightMulTable inst (seq (k + 1)) Q := by
    intro cand
    rw [globalMin_iff]
    constructor
    · rintro ⟨hAdm, hF_opt, hBmax⟩
      have horth := (admissibleB_iff_tildeB_orth inst cand.B).mp hAdm
      have hlem := top_subspace_maximizer (gramM inst (seq k)) uTop uBot lamTop lamBot (lam2 γ)
        huTop_orth huCross hcomplete hEigTop hEigBot hTop_ge hBot_lt
        (tildeBOf inst cand.B) horth
      have hle1 : gramTrace inst (seq k) cand.B ≤ ∑ a : Fin 2, lamTop a := by
        rw [gramTrace_eq_matrix]; exact hlem.1
      have hle2 : ∑ a : Fin 2, lamTop a ≤ gramTrace inst (seq k) cand.B := by
        rw [← hseq_next_trace]
        exact hBmax (seq (k + 1)).B
          (threeCycleSeq_admissible γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum (k + 1))
      have heq : ∑ j : Fin 2, ∑ y₁ : Fin 3 × Fin 1, ∑ y₂ : Fin 3 × Fin 1,
          tildeBOf inst cand.B y₁ j * gramM inst (seq k) y₁ y₂ * tildeBOf inst cand.B y₂ j =
          ∑ a : Fin 2, lamTop a :=
        (gramTrace_eq_matrix inst (seq k) cand.B).symm.trans (le_antisymm hle1 hle2)
      rcases hlem.2.mp heq with ⟨Q, hQ, hBtilde⟩
      refine ⟨Q, hQ, ?_⟩
      have hB_eq : ∀ y : Fin 3 × Fin 1, ∀ j : Fin 2,
          cand.B y j = ∑ a : Fin 2, (seq (k + 1)).B y a * Q a j := by
        intro y j
        have htb := hBtilde y j
        unfold tildeBOf at htb
        dsimp [inst, threeCycleInstance] at htb
        have hmul : Real.sqrt 3 * (Real.sqrt (1 / 3) * cand.B y j) =
            Real.sqrt 3 * ∑ a : Fin 2, uTop a y * Q a j := congrArg (fun t => Real.sqrt 3 * t) htb
        have hlhs : Real.sqrt 3 * (Real.sqrt (1 / 3) * cand.B y j) = cand.B y j := by
          calc Real.sqrt 3 * (Real.sqrt (1 / 3) * cand.B y j)
              = (Real.sqrt (1 / 3) * Real.sqrt 3) * cand.B y j := by ring
            _ = 1 * cand.B y j := by rw [hrt3_mul]
            _ = cand.B y j := one_mul _
        rw [hlhs, Finset.mul_sum] at hmul
        exact hmul.trans (Finset.sum_congr rfl fun a _ => by
          fin_cases a <;> simp [seq, threeCycleSeq, tildeBCyc, uTop] <;> ring)
      ext x z j
      · rw [hF_opt x z j]
        unfold optF rightMulTable
        change ∑ y : Fin 3 × Fin 1, inst.ρ y * targetH inst (seq k) x z y * cand.B y j =
          ∑ a : Fin 2, (seq (k + 1)).F x z a * Q a j
        simp_rw [hB_eq]
        dsimp only [inst, seq]
        simp_rw [threeCycleSeq_targetH]
        rw [Fintype.sum_prod_type]
        have hsum1 : ∀ f : Fin 1 → ℝ, ∑ a : Fin 1, f a = f (0 : Fin 1) := fun f => Fin.sum_univ_one f
        simp_rw [hsum1, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp [threeCycleInstance, threeCycleSeq]
        have hpull : ∑ s : Fin 3, (1 / 3 : ℝ) * (3 * KMat γ k x.1 s) *
            (Real.sqrt 3 * tildeBCyc (k + 1) s a * Q a j) =
            (Real.sqrt 3 * ∑ s : Fin 3, KMat γ k x.1 s * tildeBCyc (k + 1) s a) * Q a j := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_; ring
        rw [hpull]
        fin_cases a
        · simp only [tildeBCyc, tildeFCyc, KMat_e0]
        · simp only [tildeBCyc, tildeFCyc, KMat_vVec_succ hγ_lt]
      · exact hB_eq x z
    · rintro ⟨Q, hQ, rfl⟩
      have hAdmQ : Admissible inst (rightMulTable inst (seq (k + 1)) Q) := by
        intro j₁ j₂
        have hAdm0 := threeCycleSeq_admissible γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum (k + 1)
        change ∑ y : Fin 3 × Fin 1, inst.ρ y *
            (∑ a₁ : Fin 2, (seq (k + 1)).B y a₁ * Q a₁ j₁) *
            (∑ a₂ : Fin 2, (seq (k + 1)).B y a₂ * Q a₂ j₂) = if j₁ = j₂ then 1 else 0
        have hexp : ∑ y : Fin 3 × Fin 1, inst.ρ y *
            (∑ a₁ : Fin 2, (seq (k + 1)).B y a₁ * Q a₁ j₁) *
            (∑ a₂ : Fin 2, (seq (k + 1)).B y a₂ * Q a₂ j₂) =
            ∑ a₁ : Fin 2, ∑ a₂ : Fin 2, Q a₁ j₁ * Q a₂ j₂ *
              (∑ y : Fin 3 × Fin 1, inst.ρ y * (seq (k + 1)).B y a₁ * (seq (k + 1)).B y a₂) := by
          have ht : ∀ y : Fin 3 × Fin 1,
              inst.ρ y * (∑ a₁ : Fin 2, (seq (k + 1)).B y a₁ * Q a₁ j₁) *
                (∑ a₂ : Fin 2, (seq (k + 1)).B y a₂ * Q a₂ j₂) =
              ∑ a₁ : Fin 2, ∑ a₂ : Fin 2, Q a₁ j₁ * Q a₂ j₂ *
                (inst.ρ y * (seq (k + 1)).B y a₁ * (seq (k + 1)).B y a₂) := fun y => by
            conv_lhs => arg 1; rw [Finset.mul_sum]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₂ _ => ?_; ring
          simp_rw [ht]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [← Finset.mul_sum]
        rw [hexp]
        have hAdm0' : ∀ a₁ a₂ : Fin 2,
            ∑ y : Fin 3 × Fin 1, inst.ρ y * (seq (k + 1)).B y a₁ * (seq (k + 1)).B y a₂ =
              if a₁ = a₂ then 1 else 0 := fun a₁ a₂ => hAdm0 a₁ a₂
        simp_rw [hAdm0']
        have hdiag : ∀ a₁ : Fin 2, ∑ a₂ : Fin 2, Q a₁ j₁ * Q a₂ j₂ *
            (if a₁ = a₂ then (1 : ℝ) else 0) = Q a₁ j₁ * Q a₁ j₂ := fun a₁ => by
          have ht : ∀ a₂ : Fin 2, Q a₁ j₁ * Q a₂ j₂ * (if a₁ = a₂ then (1 : ℝ) else 0) =
              if a₂ = a₁ then Q a₁ j₁ * Q a₁ j₂ else 0 := fun a₂ => by
            by_cases h : a₂ = a₁
            · subst h; simp
            · have h' : a₁ ≠ a₂ := Ne.symm h
              simp [h, h']
          simp_rw [ht]; simp
        simp_rw [hdiag]
        exact hQ.1 j₁ j₂
      refine ⟨hAdmQ, ?_, ?_⟩
      · intro x z j
        unfold optF rightMulTable
        change ∑ a : Fin 2, (seq (k + 1)).F x z a * Q a j =
          ∑ y : Fin 3 × Fin 1, inst.ρ y * targetH inst (seq k) x z y *
            (∑ a : Fin 2, (seq (k + 1)).B y a * Q a j)
        symm
        dsimp only [inst, seq]
        simp_rw [threeCycleSeq_targetH]
        rw [Fintype.sum_prod_type]
        have hsum1 : ∀ f : Fin 1 → ℝ, ∑ a : Fin 1, f a = f (0 : Fin 1) := fun f => Fin.sum_univ_one f
        simp_rw [hsum1, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp [threeCycleInstance, threeCycleSeq]
        have hpull : ∑ s : Fin 3, (1 / 3 : ℝ) * (3 * KMat γ k x.1 s) *
            (Real.sqrt 3 * tildeBCyc (k + 1) s a * Q a j) =
            (Real.sqrt 3 * ∑ s : Fin 3, KMat γ k x.1 s * tildeBCyc (k + 1) s a) * Q a j := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_; ring
        rw [hpull]
        fin_cases a
        · simp only [tildeBCyc, tildeFCyc, KMat_e0]
        · simp only [tildeBCyc, tildeFCyc, KMat_vVec_succ hγ_lt]
      · intro B' hB'
        have horth' := (admissibleB_iff_tildeB_orth inst B').mp hB'
        have hle' := (top_subspace_maximizer (gramM inst (seq k)) uTop uBot lamTop lamBot (lam2 γ)
          huTop_orth huCross hcomplete hEigTop hEigBot hTop_ge hBot_lt
          (tildeBOf inst B') horth').1
        have horthQ := (admissibleB_iff_tildeB_orth inst (rightMulTable inst (seq (k + 1)) Q).B).mp hAdmQ
        have heqQ : gramTrace inst (seq k) (rightMulTable inst (seq (k + 1)) Q).B =
            ∑ a : Fin 2, lamTop a := by
          rw [gramTrace_eq_matrix]
          apply (top_subspace_maximizer (gramM inst (seq k)) uTop uBot lamTop lamBot (lam2 γ)
            huTop_orth huCross hcomplete hEigTop hEigBot hTop_ge hBot_lt
            (tildeBOf inst (rightMulTable inst (seq (k + 1)) Q).B) horthQ).2.mpr
          refine ⟨Q, hQ, fun y j => ?_⟩
          unfold tildeBOf rightMulTable
          dsimp [inst, threeCycleInstance, seq, threeCycleSeq]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          fin_cases a
          · simp only [tildeBCyc, uTop]
            calc Real.sqrt (1 / 3) * (Real.sqrt 3 * e0 y.1 * Q 0 j)
                = (Real.sqrt (1 / 3) * Real.sqrt 3) * e0 y.1 * Q 0 j := by ring
              _ = 1 * e0 y.1 * Q 0 j := by rw [hrt3_mul]
              _ = e0 y.1 * Q 0 j := by ring
          · simp only [tildeBCyc, uTop]
            calc Real.sqrt (1 / 3) * (Real.sqrt 3 * vVec (k + 1) y.1 * Q 1 j)
                = (Real.sqrt (1 / 3) * Real.sqrt 3) * vVec (k + 1) y.1 * Q 1 j := by ring
              _ = 1 * vVec (k + 1) y.1 * Q 1 j := by rw [hrt3_mul]
              _ = vVec (k + 1) y.1 * Q 1 j := by ring
        rw [gramTrace_eq_matrix, heqQ]
        exact hle'
  -- Apply Lemma 3 (Procrustes with strictly positive diagonal cross-Gramian).
  let cDiag : Fin 2 → ℝ := fun i =>
    match i with
    | ⟨0, _⟩ => 3 * ((nZ : ℝ) + 1)
    | ⟨1, _⟩ => (3 / 2) * (1 + (nZ : ℝ) * lam2 γ)
  have hcDiag_pos : ∀ i : Fin 2, 0 < cDiag i := by
    intro i
    have hnZ_pos : (0 : ℝ) < nZ := Nat.cast_pos.mpr hnZ
    have hlam2 : 0 < lam2 γ := lam2_pos hγ_lt
    fin_cases i
    · dsimp [cDiag]; nlinarith only [hnZ_pos]
    · dsimp [cDiag]; nlinarith only [hnZ_pos, hlam2]
  have hC : ∀ i j : Fin 2,
      (∑ x : StatePair inst, ∑ z : Fin nZ, (seq (k + 1)).F x z i * (seq k).F x z j) +
      (∑ y : StatePair inst, (seq (k + 1)).B y i * (seq k).B y j) =
        if i = j then cDiag i else 0 := by
    intro i j
    change (∑ x : Fin 3 × Fin 1, ∑ z : Fin nZ, (seq (k + 1)).F x z i * (seq k).F x z j) +
      (∑ y : Fin 3 × Fin 1, (seq (k + 1)).B y i * (seq k).B y j) = if i = j then cDiag i else 0
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hsum1 : ∀ f : Fin 1 → ℝ, ∑ a : Fin 1, f a = f (0 : Fin 1) := fun f => Fin.sum_univ_one f
    simp_rw [hsum1]
    dsimp [seq, threeCycleSeq]
    have hFsum : ∑ s : Fin 3, ∑ _z : Fin nZ,
        (Real.sqrt 3 * tildeFCyc γ (k + 1) s i) * (Real.sqrt 3 * tildeFCyc γ k s j) =
        3 * (nZ : ℝ) * dotProduct (fun s => tildeFCyc γ (k + 1) s i) (fun s => tildeFCyc γ k s j) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        dotProduct, Fin.sum_univ_three]
      calc (nZ : ℝ) * (Real.sqrt 3 * tildeFCyc γ (k + 1) 0 i * (Real.sqrt 3 * tildeFCyc γ k 0 j)) +
            (nZ : ℝ) * (Real.sqrt 3 * tildeFCyc γ (k + 1) 1 i * (Real.sqrt 3 * tildeFCyc γ k 1 j)) +
            (nZ : ℝ) * (Real.sqrt 3 * tildeFCyc γ (k + 1) 2 i * (Real.sqrt 3 * tildeFCyc γ k 2 j))
          = (Real.sqrt 3 * Real.sqrt 3) * (nZ : ℝ) *
              (tildeFCyc γ (k + 1) 0 i * tildeFCyc γ k 0 j +
                tildeFCyc γ (k + 1) 1 i * tildeFCyc γ k 1 j +
                tildeFCyc γ (k + 1) 2 i * tildeFCyc γ k 2 j) := by ring
        _ = 3 * (nZ : ℝ) *
              (tildeFCyc γ (k + 1) 0 i * tildeFCyc γ k 0 j +
                tildeFCyc γ (k + 1) 1 i * tildeFCyc γ k 1 j +
                tildeFCyc γ (k + 1) 2 i * tildeFCyc γ k 2 j) := by rw [hsq3]
    have hBsum : ∑ s : Fin 3,
        (Real.sqrt 3 * tildeBCyc (k + 1) s i) * (Real.sqrt 3 * tildeBCyc k s j) =
        3 * dotProduct (fun s => tildeBCyc (k + 1) s i) (fun s => tildeBCyc k s j) := by
      simp only [dotProduct, Fin.sum_univ_three]
      calc Real.sqrt 3 * tildeBCyc (k + 1) 0 i * (Real.sqrt 3 * tildeBCyc k 0 j) +
            Real.sqrt 3 * tildeBCyc (k + 1) 1 i * (Real.sqrt 3 * tildeBCyc k 1 j) +
            Real.sqrt 3 * tildeBCyc (k + 1) 2 i * (Real.sqrt 3 * tildeBCyc k 2 j)
          = (Real.sqrt 3 * Real.sqrt 3) *
              (tildeBCyc (k + 1) 0 i * tildeBCyc k 0 j +
                tildeBCyc (k + 1) 1 i * tildeBCyc k 1 j +
                tildeBCyc (k + 1) 2 i * tildeBCyc k 2 j) := by ring
        _ = 3 *
              (tildeBCyc (k + 1) 0 i * tildeBCyc k 0 j +
                tildeBCyc (k + 1) 1 i * tildeBCyc k 1 j +
                tildeBCyc (k + 1) 2 i * tildeBCyc k 2 j) := by rw [hsq3]
    rw [hFsum, hBsum]
    fin_cases i <;> fin_cases j <;> simp only [tildeFCyc, tildeBCyc, cDiag]
    · change 3 * (nZ : ℝ) * dotProduct e0 e0 + 3 * dotProduct e0 e0 = 3 * ((nZ : ℝ) + 1)
      rw [e0_dot_e0]; ring
    · change 3 * (nZ : ℝ) * dotProduct e0 (wVec γ k) + 3 * dotProduct e0 (vVec k) = 0
      rw [e0_dot_wVec, e0_dot_vVec]; ring
    · change 3 * (nZ : ℝ) * dotProduct (wVec γ (k + 1)) e0 + 3 * dotProduct (vVec (k + 1)) e0 = 0
      rw [dotProduct_comm (wVec γ (k + 1)) e0, e0_dot_wVec,
        dotProduct_comm (vVec (k + 1)) e0, e0_dot_vVec]; ring
    · change 3 * (nZ : ℝ) * dotProduct (wVec γ (k + 1)) (wVec γ k) +
        3 * dotProduct (vVec (k + 1)) (vVec k) = (3 / 2) * (1 + (nZ : ℝ) * lam2 γ)
      rw [wVec_succ_dot_wVec hγ_lt, vVec_succ_dot_vVec]; ring
  exact procrustes_unique_diag inst (seq k) (seq (k + 1)) hM cDiag hcDiag_pos hC

lemma threeCycleSeq_allowed
    (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1)
    (nZ : ℕ) (hnZ : 0 < nZ)
    (task : Fin nZ → (Fin 2 → ℝ)) (htask : Function.Injective task)
    (q : Fin nZ → ℝ) (hq_pos : ∀ z, 0 < q z) (hq_sum : ∑ z : Fin nZ, q z = 1) :
    AllowedSeq (threeCycleInstance γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum)
      (threeCycleSeq γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum) := by
  refine ⟨threeCycleSeq_admissible γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum 0, fun k => ?_⟩
  rw [threeCycleSeq_refitOp_singleton]
  exact Set.mem_singleton _

lemma threeCycleSeq_period_six
    (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1)
    (nZ : ℕ) (hnZ : 0 < nZ)
    (task : Fin nZ → (Fin 2 → ℝ)) (htask : Function.Injective task)
    (q : Fin nZ → ℝ) (hq_pos : ∀ z, 0 < q z) (hq_sum : ∑ z : Fin nZ, q z = 1) :
    let seq := threeCycleSeq γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum
    (∀ k : ℕ, seq (k + 6) = seq k) ∧
    (∀ k p : ℕ, 1 ≤ p → p ≤ 5 → seq (k + p) ≠ seq k) := by
  intro seq
  refine ⟨fun k => ?_, fun k p hp1 hp5 heq => ?_⟩
  · ext x z i
    · fin_cases i <;> simp [seq, threeCycleSeq, tildeFCyc, wVec_add_six]
    · fin_cases z <;> simp [seq, threeCycleSeq, tildeBCyc, vVec_add_six]
  · have hB : ∀ s : Fin 3, (seq (k + p)).B (s, (0 : Fin 1)) (1 : Fin 2) =
        (seq k).B (s, (0 : Fin 1)) (1 : Fin 2) := fun s => by rw [heq]
    have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hv : vVec (k + p) = vVec k := by
      funext s
      have hs := hB s
      simp only [seq, threeCycleSeq, tildeBCyc] at hs
      exact mul_left_cancel₀ hs3_ne hs
    have hdot := vVec_dot_add k p
    rw [hv, vVec_dot_vVec] at hdot
    exact cosSix_ne_one_of_bounds hp1 hp5 hdot.symm

lemma threeCycleSeq_step_sizes
    (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1)
    (nZ : ℕ) (hnZ : 0 < nZ)
    (task : Fin nZ → (Fin 2 → ℝ)) (htask : Function.Injective task)
    (q : Fin nZ → ℝ) (hq_pos : ∀ z, 0 < q z) (hq_sum : ∑ z : Fin nZ, q z = 1)
    (k : ℕ) :
    let inst := threeCycleInstance γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum
    let seq := threeCycleSeq γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum
    BStepSq inst (seq k) (seq (k + 1)) = 3 ∧
    Real.sqrt (BStepSq inst (seq k) (seq (k + 1))) = Real.sqrt 3 ∧
    FStepSq inst (seq k) (seq (k + 1)) = 3 * (nZ : ℝ) * lam2 γ ∧
    GStepSq inst (seq k) (seq (k + 1)) = 27 * (nZ : ℝ) * lam2 γ / 2 := by
  intro inst seq
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hB : BStepSq inst (seq k) (seq (k + 1)) = 3 := by
    unfold BStepSq
    change ∑ y : Fin 3 × Fin 1, ∑ i : Fin 2, ((seq (k + 1)).B y i - (seq k).B y i) ^ 2 = 3
    rw [Fintype.sum_prod_type]
    have hsum1 : ∀ f : Fin 1 → ℝ, ∑ a : Fin 1, f a = f (0 : Fin 1) := fun f => Fin.sum_univ_one f
    have hsum2 : ∀ f : Fin 2 → ℝ, ∑ i : Fin 2, f i = f (0 : Fin 2) + f (1 : Fin 2) :=
      fun f => Fin.sum_univ_two f
    simp_rw [hsum1, hsum2]
    dsimp [seq, threeCycleSeq, tildeBCyc]
    have hstep := vVec_step_sq k
    simp only [Fin.sum_univ_three] at hstep ⊢
    calc (Real.sqrt 3 * e0 0 - Real.sqrt 3 * e0 0) ^ 2 +
            (Real.sqrt 3 * vVec (k + 1) 0 - Real.sqrt 3 * vVec k 0) ^ 2 +
          ((Real.sqrt 3 * e0 1 - Real.sqrt 3 * e0 1) ^ 2 +
            (Real.sqrt 3 * vVec (k + 1) 1 - Real.sqrt 3 * vVec k 1) ^ 2) +
          ((Real.sqrt 3 * e0 2 - Real.sqrt 3 * e0 2) ^ 2 +
            (Real.sqrt 3 * vVec (k + 1) 2 - Real.sqrt 3 * vVec k 2) ^ 2)
        = Real.sqrt 3 ^ 2 *
            ((vVec (k + 1) 0 - vVec k 0) ^ 2 + (vVec (k + 1) 1 - vVec k 1) ^ 2 +
              (vVec (k + 1) 2 - vVec k 2) ^ 2) := by ring
      _ = 3 * 1 := by rw [hsq3, hstep]
      _ = 3 := mul_one 3
  have hF : FStepSq inst (seq k) (seq (k + 1)) = 3 * (nZ : ℝ) * lam2 γ := by
    unfold FStepSq
    change ∑ x : Fin 3 × Fin 1, ∑ z : Fin nZ, ∑ i : Fin 2,
        ((seq (k + 1)).F x z i - (seq k).F x z i) ^ 2 = 3 * (nZ : ℝ) * lam2 γ
    rw [Fintype.sum_prod_type]
    have hsum1 : ∀ f : Fin 1 → ℝ, ∑ a : Fin 1, f a = f (0 : Fin 1) := fun f => Fin.sum_univ_one f
    have hsum2 : ∀ f : Fin 2 → ℝ, ∑ i : Fin 2, f i = f (0 : Fin 2) + f (1 : Fin 2) :=
      fun f => Fin.sum_univ_two f
    simp_rw [hsum1, hsum2]
    dsimp [seq, threeCycleSeq, tildeFCyc]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hstep := wVec_step_sq hγ_lt k
    simp only [Fin.sum_univ_three] at hstep ⊢
    calc (nZ : ℝ) * ((Real.sqrt 3 * e0 0 - Real.sqrt 3 * e0 0) ^ 2 +
            (Real.sqrt 3 * wVec γ (k + 1) 0 - Real.sqrt 3 * wVec γ k 0) ^ 2) +
          (nZ : ℝ) * ((Real.sqrt 3 * e0 1 - Real.sqrt 3 * e0 1) ^ 2 +
            (Real.sqrt 3 * wVec γ (k + 1) 1 - Real.sqrt 3 * wVec γ k 1) ^ 2) +
          (nZ : ℝ) * ((Real.sqrt 3 * e0 2 - Real.sqrt 3 * e0 2) ^ 2 +
            (Real.sqrt 3 * wVec γ (k + 1) 2 - Real.sqrt 3 * wVec γ k 2) ^ 2)
        = (nZ : ℝ) * Real.sqrt 3 ^ 2 *
            ((wVec γ (k + 1) 0 - wVec γ k 0) ^ 2 + (wVec γ (k + 1) 1 - wVec γ k 1) ^ 2 +
              (wVec γ (k + 1) 2 - wVec γ k 2) ^ 2) := by ring
      _ = (nZ : ℝ) * 3 * lam2 γ := by rw [hsq3, hstep]
      _ = 3 * (nZ : ℝ) * lam2 γ := by ring
  have hG : GStepSq inst (seq k) (seq (k + 1)) = 27 * (nZ : ℝ) * lam2 γ / 2 := by
    unfold GStepSq predG
    change ∑ x : Fin 3 × Fin 1, ∑ z : Fin nZ, ∑ y : Fin 3 × Fin 1,
        (dotProduct ((seq (k + 1)).F x z) ((seq (k + 1)).B y) -
          dotProduct ((seq k).F x z) ((seq k).B y)) ^ 2 = 27 * (nZ : ℝ) * lam2 γ / 2
    rw [Fintype.sum_prod_type]
    have hsum1 : ∀ f : Fin 1 → ℝ, ∑ a : Fin 1, f a = f (0 : Fin 1) := fun f => Fin.sum_univ_one f
    simp_rw [hsum1]
    have hinner : ∀ x : Fin 3, ∀ z : Fin nZ,
        ∑ y : Fin 3 × Fin 1,
          (dotProduct ((seq (k + 1)).F (x, (0 : Fin 1)) z) ((seq (k + 1)).B y) -
            dotProduct ((seq k).F (x, (0 : Fin 1)) z) ((seq k).B y)) ^ 2 =
        9 * ∑ y : Fin 3,
          (wVec γ (k + 1) x * vVec (k + 1) y - wVec γ k x * vVec k y) ^ 2 := fun x z => by
      rw [Fintype.sum_prod_type]
      simp_rw [hsum1]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      change (∑ i : Fin 2, (seq (k + 1)).F (x, (0 : Fin 1)) z i * (seq (k + 1)).B (y, (0 : Fin 1)) i -
        ∑ i : Fin 2, (seq k).F (x, (0 : Fin 1)) z i * (seq k).B (y, (0 : Fin 1)) i) ^ 2 = _
      simp only [Fin.sum_univ_two, seq, threeCycleSeq, tildeFCyc, tildeBCyc]
      have hsq3' : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      calc (Real.sqrt 3 * e0 x * (Real.sqrt 3 * e0 y) +
              Real.sqrt 3 * wVec γ (k + 1) x * (Real.sqrt 3 * vVec (k + 1) y) -
            (Real.sqrt 3 * e0 x * (Real.sqrt 3 * e0 y) +
              Real.sqrt 3 * wVec γ k x * (Real.sqrt 3 * vVec k y))) ^ 2
          = ((Real.sqrt 3 * Real.sqrt 3) *
              (wVec γ (k + 1) x * vVec (k + 1) y - wVec γ k x * vVec k y)) ^ 2 := by ring
        _ = (3 * (wVec γ (k + 1) x * vVec (k + 1) y - wVec γ k x * vVec k y)) ^ 2 := by rw [hsq3']
        _ = 9 * (wVec γ (k + 1) x * vVec (k + 1) y - wVec γ k x * vVec k y) ^ 2 := by ring
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, outer_step_sq hγ_lt k]
    ring
  exact ⟨hB, by rw [hB], hF, hG⟩

lemma threeCycleSeq_predG_period_three
    (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1)
    (nZ : ℕ) (hnZ : 0 < nZ)
    (task : Fin nZ → (Fin 2 → ℝ)) (htask : Function.Injective task)
    (q : Fin nZ → ℝ) (hq_pos : ∀ z, 0 < q z) (hq_sum : ∑ z : Fin nZ, q z = 1) :
    let inst := threeCycleInstance γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum
    let seq := threeCycleSeq γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum
    (∀ k x z y, predG inst (seq (k + 3)) x z y = predG inst (seq k) x z y) ∧
    (∀ k p : ℕ, 1 ≤ p → p ≤ 2 → ∃ x z y, predG inst (seq (k + p)) x z y ≠ predG inst (seq k) x z y) := by
  intro inst seq
  have hper3 : ∀ k x z y, predG inst (seq (k + 3)) x z y = predG inst (seq k) x z y := by
    intro k x z y
    unfold predG
    change ∑ i : Fin 2, (seq (k + 3)).F x z i * (seq (k + 3)).B y i =
      ∑ i : Fin 2, (seq k).F x z i * (seq k).B y i
    simp only [Fin.sum_univ_two, seq, threeCycleSeq, tildeFCyc, tildeBCyc,
      wVec_add_three, vVec_add_three]
    ring
  refine ⟨hper3, fun k p hp1 hp2 => ?_⟩
  by_contra hnone
  push_neg at hnone
  have hGpos : ∀ m : ℕ, 0 < GStepSq inst (seq m) (seq (m + 1)) := fun m => by
    rw [(threeCycleSeq_step_sizes γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum m).2.2.2]
    have hnZ_pos : (0 : ℝ) < nZ := Nat.cast_pos.mpr hnZ
    have hlam2 : 0 < lam2 γ := lam2_pos hγ_lt
    positivity
  interval_cases p
  · have hzero : GStepSq inst (seq k) (seq (k + 1)) = 0 := by
      unfold GStepSq
      simp [hnone]
    linarith only [hGpos k, hzero]
  · have hzero : GStepSq inst (seq (k + 2)) (seq (k + 3)) = 0 := by
      unfold GStepSq
      have hterm : ∀ x z y,
          predG inst (seq (k + 3)) x z y - predG inst (seq (k + 2)) x z y = 0 := fun x z y => by
        rw [hper3 k x z y, hnone x z y, sub_self]
      simp [hterm]
    linarith only [hGpos (k + 2), hzero]

theorem threeCycleSeq_nonconvergent
    (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1)
    (nZ : ℕ) (hnZ : 0 < nZ)
    (task : Fin nZ → (Fin 2 → ℝ)) (htask : Function.Injective task)
    (q : Fin nZ → ℝ) (hq_pos : ∀ z, 0 < q z) (hq_sum : ∑ z : Fin nZ, q z = 1) :
    let inst := threeCycleInstance γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum
    let seq := threeCycleSeq γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum
    (¬ ∃ lim : FBTable inst, ConvergesTable inst seq lim) ∧
    (¬ ∃ Glim : StatePair inst → Fin nZ → StatePair inst → ℝ, ConvergesProd inst seq Glim) := by
  intro inst seq
  constructor
  · exact not_convergesTable_of_const_BStepSq inst seq (by norm_num)
      (fun k => (threeCycleSeq_step_sizes γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum k).1)
  · have hcpos : 0 < 27 * (nZ : ℝ) * lam2 γ / 2 := by
      have hnZ_pos : (0 : ℝ) < nZ := Nat.cast_pos.mpr hnZ
      have hlam2 : 0 < lam2 γ := lam2_pos hγ_lt
      positivity
    exact not_convergesProd_of_const_GStepSq inst seq hcpos
      (fun k => (threeCycleSeq_step_sizes γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum k).2.2.2)

end FrontierRL.ForwardBackward527

namespace FrontierRL.ForwardBackward527

open scoped BigOperators

-- ---------------------------------------------------------------------------
-- Section 5: Theorem 2 (4-State, 2-Action Multi-Action Disproof)
-- ---------------------------------------------------------------------------

def cycNext4 : Fin 4 → Fin 4
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 3

noncomputable def twoActionTask : Fin 2 → (Fin 2 → ℝ) :=
  ![![1, 0], ![1, 1 / 2]]

lemma twoActionTask_inj : Function.Injective twoActionTask := by
  intro z₁ z₂ h
  fin_cases z₁ <;> fin_cases z₂
  · rfl
  · have h1 : twoActionTask 0 1 = twoActionTask 1 1 := congrFun h 1
    simp [twoActionTask] at h1
  · have h1 : twoActionTask 1 1 = twoActionTask 0 1 := congrFun h 1
    simp [twoActionTask] at h1
  · rfl

-- 4-state, 2-action MDP with distinct cycle transitions, sink state 3, and spanning task set Z.
noncomputable def twoActionInstance (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1) : FBInstance where
  nS := 4
  hnS := by decide
  nA := 2
  hnA := by decide
  r := 2
  hr_pos := by decide
  hr_lt := by decide
  nZ := 2
  hnZ := by decide
  P x s' := if x.2 = 0 then (if s' = cycNext4 x.1 then 1 else 0) else (if s' = 3 then 1 else 0)
  P_nonneg x s' := by split_ifs <;> norm_num
  P_sum x := by
    rw [Fin.sum_univ_four]
    rcases x with ⟨s, a⟩
    fin_cases s <;> fin_cases a <;> simp [cycNext4]
  γ := γ
  γ_pos := hγ_pos
  γ_lt := hγ_lt
  d _ := 1 / 8
  d_pos _ := by norm_num
  d_sum := by
    rw [Fintype.sum_prod_type]
    simp
    norm_num
  ρ _ := 1 / 8
  ρ_pos _ := by norm_num
  ρ_sum := by
    rw [Fintype.sum_prod_type]
    simp
    norm_num
  task := twoActionTask
  task_inj := twoActionTask_inj
  q _ := 1 / 2
  q_pos _ := by norm_num
  q_sum := by
    rw [Fin.sum_univ_two]
    norm_num

lemma twoAction_tasks_span (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1) :
    Submodule.span ℝ (Set.range (twoActionInstance γ hγ_pos hγ_lt).task) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  have hmem0 : twoActionTask 0 ∈ Submodule.span ℝ (Set.range (twoActionInstance γ hγ_pos hγ_lt).task) :=
    Submodule.subset_span ⟨(0 : Fin 2), rfl⟩
  have hmem1 : twoActionTask 1 ∈ Submodule.span ℝ (Set.range (twoActionInstance γ hγ_pos hγ_lt).task) :=
    Submodule.subset_span ⟨(1 : Fin 2), rfl⟩
  have hv : v = (v (0 : Fin 2) - 2 * v (1 : Fin 2)) • twoActionTask 0 +
      (2 * v (1 : Fin 2)) • twoActionTask 1 := by
    funext i
    fin_cases i
    · change v (0 : Fin 2) = (v (0 : Fin 2) - 2 * v (1 : Fin 2)) * 1 + (2 * v (1 : Fin 2)) * 1
      ring
    · change v (1 : Fin 2) = (v (0 : Fin 2) - 2 * v (1 : Fin 2)) * 0 + (2 * v (1 : Fin 2)) * (1 / 2)
      ring
  rw [hv]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hmem0) (Submodule.smul_mem _ _ hmem1)

lemma twoAction_distinct_actions (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1)
    (s : Fin 4) (hs : s.val < 3) :
    (twoActionInstance γ hγ_pos hγ_lt).P (s, (0 : Fin 2)) ≠
      (twoActionInstance γ hγ_pos hγ_lt).P (s, (1 : Fin 2)) := by
  intro heq
  have h3 := congrFun heq (3 : Fin 4)
  fin_cases s
  · simp [twoActionInstance, cycNext4] at h3
  · simp [twoActionInstance, cycNext4] at h3
  · simp [twoActionInstance, cycNext4] at h3
  · simp at hs

-- Isometric embedding ι : ℝ^3 ↪ ℝ^8 supported on X_cyc = {(0,0), (1,0), (2,0)}.
def embed3to8 (u : Fin 3 → ℝ) (x : Fin 4 × Fin 2) : ℝ :=
  if hx : x.2 = 0 ∧ x.1.val < 3 then u ⟨x.1.val, hx.2⟩ else 0

lemma embed3to8_cyc (u : Fin 3 → ℝ) (s : Fin 3) :
    embed3to8 u (⟨s.val, Nat.lt_trans s.isLt (by decide)⟩, 0) = u s := by
  simp [embed3to8, s.isLt]

lemma embed3to8_rest (u : Fin 3 → ℝ) (x : Fin 4 × Fin 2)
    (hx : ¬ (x.2 = 0 ∧ x.1.val < 3)) : embed3to8 u x = 0 := by
  simp [embed3to8, hx]

lemma sum_embed3to8 (f : Fin 4 × Fin 2 → ℝ)
    (hrest : ∀ x : Fin 4 × Fin 2, ¬ (x.2 = 0 ∧ x.1.val < 3) → f x = 0) :
    ∑ x : Fin 4 × Fin 2, f x =
      ∑ s : Fin 3, f (⟨s.val, Nat.lt_trans s.isLt (by decide)⟩, 0) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_three]
  rw [hrest (0, 1) (by decide), hrest (1, 1) (by decide), hrest (2, 1) (by decide),
    hrest (3, 0) (by decide), hrest (3, 1) (by decide)]
  simp only [add_zero]
  rfl

lemma embed3to8_dot (u v : Fin 3 → ℝ) :
    dotProduct (embed3to8 u) (embed3to8 v) = dotProduct u v := by
  unfold dotProduct
  rw [sum_embed3to8]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [embed3to8_cyc, embed3to8_cyc]
  · intro x hx
    rw [embed3to8_rest u x hx, zero_mul]

-- List of the 5 non-cycle state-action pairs X_rest.
def restList : Fin 5 → Fin 4 × Fin 2 :=
  ![(3, 0), (0, 1), (1, 1), (2, 1), (3, 1)]

lemma embed3to8_restList (u : Fin 3 → ℝ) (j : Fin 5) :
    embed3to8 u (restList j) = 0 := by
  fin_cases j <;> simp [restList, embed3to8]

noncomputable def twoActionSeq (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1) (k : ℕ) :
    FBTable (twoActionInstance γ hγ_pos hγ_lt) where
  F x _ i := Real.sqrt 8 * embed3to8 (fun s => tildeFCyc γ k s i) x
  B y i := Real.sqrt 8 * embed3to8 (fun s => tildeBCyc k s i) y

lemma twoActionSeq_admissible (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1) (k : ℕ) :
    Admissible (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) := by
  have hsq8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  intro i j
  have hpull : ∑ y : Fin 4 × Fin 2,
      (1 / 8 : ℝ) * (Real.sqrt 8 * embed3to8 (fun s => tildeBCyc k s i) y) *
        (Real.sqrt 8 * embed3to8 (fun s => tildeBCyc k s j) y) =
      dotProduct (embed3to8 (fun s => tildeBCyc k s i))
        (embed3to8 (fun s => tildeBCyc k s j)) := by
    unfold dotProduct
    refine Finset.sum_congr rfl fun y _ => ?_
    calc (1 / 8 : ℝ) * (Real.sqrt 8 * embed3to8 (fun s => tildeBCyc k s i) y) *
          (Real.sqrt 8 * embed3to8 (fun s => tildeBCyc k s j) y)
        = (1 / 8 : ℝ) * (Real.sqrt 8 * Real.sqrt 8) *
            (embed3to8 (fun s => tildeBCyc k s i) y * embed3to8 (fun s => tildeBCyc k s j) y) := by ring
      _ = (1 / 8 : ℝ) * 8 *
            (embed3to8 (fun s => tildeBCyc k s i) y * embed3to8 (fun s => tildeBCyc k s j) y) := by rw [hsq8]
      _ = embed3to8 (fun s => tildeBCyc k s i) y * embed3to8 (fun s => tildeBCyc k s j) y := by ring
  change ∑ y : Fin 4 × Fin 2,
      (1 / 8 : ℝ) * (Real.sqrt 8 * embed3to8 (fun s => tildeBCyc k s i) y) *
        (Real.sqrt 8 * embed3to8 (fun s => tildeBCyc k s j) y) = if i = j then 1 else 0
  rw [hpull, embed3to8_dot]
  fin_cases i <;> fin_cases j <;> simp only [tildeBCyc]
  · exact e0_dot_e0
  · exact e0_dot_vVec k
  · rw [dotProduct_comm]; exact e0_dot_vVec k
  · exact vVec_dot_vVec k

-- Elementary coordinate bound for zero-sum 3-vectors.
lemma vec3_coord_sq_le_two_thirds (w : Fin 3 → ℝ) (hsum : w 0 + w 1 + w 2 = 0) (s : Fin 3) :
    (3 / 2 : ℝ) * w s ^ 2 ≤ dotProduct w w := by
  simp only [dotProduct, Fin.sum_univ_three]
  fin_cases s
  · change (3 / 2 : ℝ) * w 0 ^ 2 ≤ _
    have hsq : (w 1 + w 2) ^ 2 = w 0 ^ 2 := by linear_combination (w 1 + w 2 - w 0) * hsum
    nlinarith only [hsq, sq_nonneg (w 1 - w 2)]
  · change (3 / 2 : ℝ) * w 1 ^ 2 ≤ _
    have hsq : (w 2 + w 0) ^ 2 = w 1 ^ 2 := by linear_combination (w 2 + w 0 - w 1) * hsum
    nlinarith only [hsq, sq_nonneg (w 2 - w 0)]
  · change (3 / 2 : ℝ) * w 2 ^ 2 ≤ _
    have hsq : (w 0 + w 1) ^ 2 = w 2 ^ 2 := by linear_combination (w 0 + w 1 - w 2) * hsum
    nlinarith only [hsq, sq_nonneg (w 0 - w 1)]

lemma wVec_coord_bound {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < 1) (k : ℕ) (s : Fin 3) :
    -Real.sqrt (2 / 3) < wVec γ k s ∧ wVec γ k s < Real.sqrt (2 / 3) := by
  have hsum : wVec γ k 0 + wVec γ k 1 + wVec γ k 2 = 0 := by
    have h0 := e0_dot_wVec γ k
    have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    simp only [dotProduct, Fin.sum_univ_three, e0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0
    have hfac : (1 / Real.sqrt 3) * (wVec γ k 0 + wVec γ k 1 + wVec γ k 2) = 0 := by
      linarith only [h0]
    exact (mul_eq_zero.mp hfac).resolve_left (one_div_ne_zero hs3)
  have hle := vec3_coord_sq_le_two_thirds (wVec γ k) hsum s
  rw [wVec_dot_wVec hγ_lt k] at hle
  have hlt1 : lam2 γ < 1 := lam2_lt_one hγ_pos hγ_lt
  have hsq_lt : wVec γ k s ^ 2 < 2 / 3 := by linarith only [hle, hlt1]
  have hrt_sq : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hrt_pos : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> nlinarith only [hsq_lt, hrt_sq, hrt_pos]

-- Strict action maximization on {0, 1, 2} with explicit margin, and zero-tie at sink s = 3.
lemma twoActionSeq_strict_argmax (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1) (k : ℕ)
    (s : Fin 4) (hs : s.val < 3) (z : Fin 2) :
    actionScore (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) s z (1 : Fin 2) = 0 ∧
    Real.sqrt (8 / 3) * (1 - Real.sqrt 2 / 2) <
      actionScore (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) s z (0 : Fin 2) ∧
    0 < Real.sqrt (8 / 3) * (1 - Real.sqrt 2 / 2) ∧
    greedyPolicy (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) s z = (0 : Fin 2) := by
  have hmargin_pos : 0 < Real.sqrt (8 / 3) * (1 - Real.sqrt 2 / 2) := by
    have h1 : 0 < Real.sqrt (8 / 3) := Real.sqrt_pos.mpr (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2 : Real.sqrt 2 < 2 := by nlinarith only [hsq2, Real.sqrt_nonneg 2]
    have h3 : 0 < 1 - Real.sqrt 2 / 2 := by linarith only [h2]
    exact mul_pos h1 h3
  have ha1 : actionScore (twoActionInstance γ hγ_pos hγ_lt)
      (twoActionSeq γ hγ_pos hγ_lt k) s z (1 : Fin 2) = 0 := by
    unfold actionScore
    change ∑ i : Fin 2, (twoActionSeq γ hγ_pos hγ_lt k).F (s, (1 : Fin 2)) z i *
        twoActionTask z i = 0
    simp only [Fin.sum_univ_two, twoActionSeq, embed3to8]
    norm_num
  have hrt83 : Real.sqrt 8 * (1 / Real.sqrt 3) = Real.sqrt (8 / 3) := by
    rw [mul_one_div, ← Real.sqrt_div (by norm_num)]
  have hrt_prod : (1 / 2 : ℝ) * Real.sqrt 8 * Real.sqrt (2 / 3) =
      Real.sqrt (8 / 3) * (Real.sqrt 2 / 2) := by
    have hpos1 : 0 ≤ (1 / 2 : ℝ) * Real.sqrt 8 * Real.sqrt (2 / 3) := by positivity
    have hpos2 : 0 ≤ Real.sqrt (8 / 3) * (Real.sqrt 2 / 2) := by positivity
    have hsq_eq : ((1 / 2 : ℝ) * Real.sqrt 8 * Real.sqrt (2 / 3)) ^ 2 =
        (Real.sqrt (8 / 3) * (Real.sqrt 2 / 2)) ^ 2 := by
      have hs8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
      have hs23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
      have hs83 : Real.sqrt (8 / 3) ^ 2 = 8 / 3 := Real.sq_sqrt (by norm_num)
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc ((1 / 2 : ℝ) * Real.sqrt 8 * Real.sqrt (2 / 3)) ^ 2
          = (1 / 4 : ℝ) * Real.sqrt 8 ^ 2 * Real.sqrt (2 / 3) ^ 2 := by ring
        _ = (1 / 4 : ℝ) * 8 * (2 / 3) := by rw [hs8, hs23]
        _ = (8 / 3) * (2 / 4) := by ring
        _ = Real.sqrt (8 / 3) ^ 2 * (Real.sqrt 2 ^ 2 / 4) := by rw [hs83, hs2]
        _ = (Real.sqrt (8 / 3) * (Real.sqrt 2 / 2)) ^ 2 := by ring
    nlinarith only [hpos1, hpos2, hsq_eq]
  have ha0 : Real.sqrt (8 / 3) * (1 - Real.sqrt 2 / 2) <
      actionScore (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) s z (0 : Fin 2) := by
    unfold actionScore
    change Real.sqrt (8 / 3) * (1 - Real.sqrt 2 / 2) <
      ∑ i : Fin 2, (twoActionSeq γ hγ_pos hγ_lt k).F (s, (0 : Fin 2)) z i * twoActionTask z i
    simp only [Fin.sum_univ_two, twoActionSeq, embed3to8, hs, and_self, ↓reduceDIte, tildeFCyc]
    have he0s : e0 ⟨s.val, hs⟩ = 1 / Real.sqrt 3 := by
      fin_cases s
      · rfl
      · rfl
      · rfl
      · exact absurd hs (by decide)
    rw [he0s, hrt83]
    fin_cases z
    · change Real.sqrt (8 / 3) * (1 - Real.sqrt 2 / 2) <
          Real.sqrt (8 / 3) * twoActionTask 0 0 +
            Real.sqrt 8 * wVec γ k ⟨s.val, hs⟩ * twoActionTask 0 1
      simp only [twoActionTask, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_zero, add_zero]
      have h1 : 0 < Real.sqrt (8 / 3) := Real.sqrt_pos.mpr (by norm_num)
      have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith only [h1, h2]
    · change Real.sqrt (8 / 3) * (1 - Real.sqrt 2 / 2) <
          Real.sqrt (8 / 3) * twoActionTask 1 0 +
            Real.sqrt 8 * wVec γ k ⟨s.val, hs⟩ * twoActionTask 1 1
      simp only [twoActionTask, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one]
      have hwb := (wVec_coord_bound hγ_pos hγ_lt k ⟨s.val, hs⟩).1
      have hs8 : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith only [hwb, hs8, hrt_prod]
  have hpol : greedyPolicy (twoActionInstance γ hγ_pos hγ_lt)
      (twoActionSeq γ hγ_pos hγ_lt k) s z = (0 : Fin 2) := by
    unfold greedyPolicy
    apply firstArgmax_eq_of_strict _ _ (0 : Fin 2)
    intro b hb
    fin_cases b
    · exact absurd rfl hb
    · change actionScore (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) s z (1 : Fin 2) <
        actionScore (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) s z (0 : Fin 2)
      linarith only [ha1, ha0, hmargin_pos]
  exact ⟨ha1, ha0, hmargin_pos, hpol⟩

lemma twoActionSeq_sink_zero (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1) (k : ℕ)
    (z : Fin 2) :
    (twoActionSeq γ hγ_pos hγ_lt k).F ((3 : Fin 4), (0 : Fin 2)) z = 0 ∧
    (twoActionSeq γ hγ_pos hγ_lt k).F ((3 : Fin 4), (1 : Fin 2)) z = 0 ∧
    greedyPolicy (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k)
      (3 : Fin 4) z = (0 : Fin 2) := by
  have hF0 : (twoActionSeq γ hγ_pos hγ_lt k).F ((3 : Fin 4), (0 : Fin 2)) z = 0 := by
    funext i; simp [twoActionSeq, embed3to8]
  have hF1 : (twoActionSeq γ hγ_pos hγ_lt k).F ((3 : Fin 4), (1 : Fin 2)) z = 0 := by
    funext i; simp [twoActionSeq, embed3to8]
  have hpol : greedyPolicy (twoActionInstance γ hγ_pos hγ_lt)
      (twoActionSeq γ hγ_pos hγ_lt k) (3 : Fin 4) z = (0 : Fin 2) := by
    unfold greedyPolicy
    apply firstArgmax_eq_zero_of_const _ _ 0
    intro a
    unfold actionScore
    fin_cases a
    · change dotProduct ((twoActionSeq γ hγ_pos hγ_lt k).F ((3 : Fin 4), (0 : Fin 2)) z) _ = 0
      rw [hF0]; simp
    · change dotProduct ((twoActionSeq γ hγ_pos hγ_lt k).F ((3 : Fin 4), (1 : Fin 2)) z) _ = 0
      rw [hF1]; simp
  exact ⟨hF0, hF1, hpol⟩

lemma twoActionSeq_sink_tie_invariant (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1) (k : ℕ)
    (π : Fin 4 → Fin 2 → Fin 2)
    (hπ : ∀ s : Fin 4, s.val < 3 → ∀ z : Fin 2, π s z = 0)
    (x : Fin 4 × Fin 2) (z : Fin 2) (y : Fin 4 × Fin 2) :
    targetHWithPolicy (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) π x z y =
      targetH (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) x z y := by
  unfold targetH targetHWithPolicy predG
  congr 1; congr 1
  refine Finset.sum_congr rfl fun s' _ => ?_
  fin_cases s'
  · change (twoActionInstance γ hγ_pos hγ_lt).P x (0 : Fin 4) *
        dotProduct ((twoActionSeq γ hγ_pos hγ_lt k).F ((0 : Fin 4), π 0 z) z)
          ((twoActionSeq γ hγ_pos hγ_lt k).B y) =
      (twoActionInstance γ hγ_pos hγ_lt).P x (0 : Fin 4) *
        dotProduct ((twoActionSeq γ hγ_pos hγ_lt k).F
          ((0 : Fin 4), greedyPolicy (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) (0 : Fin 4) z) z)
          ((twoActionSeq γ hγ_pos hγ_lt k).B y)
    rw [hπ 0 (by decide) z, (twoActionSeq_strict_argmax γ hγ_pos hγ_lt k 0 (by decide) z).2.2.2]
  · change (twoActionInstance γ hγ_pos hγ_lt).P x (1 : Fin 4) *
        dotProduct ((twoActionSeq γ hγ_pos hγ_lt k).F ((1 : Fin 4), π 1 z) z)
          ((twoActionSeq γ hγ_pos hγ_lt k).B y) =
      (twoActionInstance γ hγ_pos hγ_lt).P x (1 : Fin 4) *
        dotProduct ((twoActionSeq γ hγ_pos hγ_lt k).F
          ((1 : Fin 4), greedyPolicy (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) (1 : Fin 4) z) z)
          ((twoActionSeq γ hγ_pos hγ_lt k).B y)
    rw [hπ 1 (by decide) z, (twoActionSeq_strict_argmax γ hγ_pos hγ_lt k 1 (by decide) z).2.2.2]
  · change (twoActionInstance γ hγ_pos hγ_lt).P x (2 : Fin 4) *
        dotProduct ((twoActionSeq γ hγ_pos hγ_lt k).F ((2 : Fin 4), π 2 z) z)
          ((twoActionSeq γ hγ_pos hγ_lt k).B y) =
      (twoActionInstance γ hγ_pos hγ_lt).P x (2 : Fin 4) *
        dotProduct ((twoActionSeq γ hγ_pos hγ_lt k).F
          ((2 : Fin 4), greedyPolicy (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) (2 : Fin 4) z) z)
          ((twoActionSeq γ hγ_pos hγ_lt k).B y)
    rw [hπ 2 (by decide) z, (twoActionSeq_strict_argmax γ hγ_pos hγ_lt k 2 (by decide) z).2.2.2]
  · change (twoActionInstance γ hγ_pos hγ_lt).P x (3 : Fin 4) *
        dotProduct ((twoActionSeq γ hγ_pos hγ_lt k).F ((3 : Fin 4), π 3 z) z)
          ((twoActionSeq γ hγ_pos hγ_lt k).B y) =
      (twoActionInstance γ hγ_pos hγ_lt).P x (3 : Fin 4) *
        dotProduct ((twoActionSeq γ hγ_pos hγ_lt k).F
          ((3 : Fin 4), greedyPolicy (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) (3 : Fin 4) z) z)
          ((twoActionSeq γ hγ_pos hγ_lt k).B y)
    have hz := twoActionSeq_sink_zero γ hγ_pos hγ_lt k z
    have h1 : (twoActionSeq γ hγ_pos hγ_lt k).F ((3 : Fin 4), π 3 z) z = 0 := by
      cases h : π 3 z using Fin.cases with
      | zero => exact hz.1
      | succ j =>
        have hj : j = 0 := Fin.eq_zero j
        subst hj
        exact hz.2.1
    rw [h1, hz.2.2, hz.1]

-- Block-diagonal structure of targetH and gramM on ℝ^8 = ℝ^{X_cyc} ⊕ ℝ^{X_rest}.
noncomputable def blockK8 (γ : ℝ) (k : ℕ) (x y : Fin 4 × Fin 2) : ℝ :=
  if hx : x.2 = 0 ∧ x.1.val < 3 then
    if hy : y.2 = 0 ∧ y.1.val < 3 then KMat γ k ⟨x.1.val, hx.2⟩ ⟨y.1.val, hy.2⟩ else 0
  else
    if x = y then cVal γ else 0

lemma cycNext4_of_lt3 (s : Fin 4) (hs : s.val < 3) :
    cycNext4 s = ⟨(cycNext ⟨s.val, hs⟩).val, Nat.lt_trans (cycNext ⟨s.val, hs⟩).isLt (by decide)⟩ := by
  fin_cases s
  · rfl
  · rfl
  · rfl
  · exact absurd hs (by decide)

lemma twoActionSeq_targetH (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1) (k : ℕ)
    (x : Fin 4 × Fin 2) (z : Fin 2) (y : Fin 4 × Fin 2) :
    targetH (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) x z y =
      8 * blockK8 γ k x y := by
  have hsq8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hpol_all : ∀ s' : Fin 4,
      greedyPolicy (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) s' z = (0 : Fin 2) := by
    intro s'
    fin_cases s'
    · exact (twoActionSeq_strict_argmax γ hγ_pos hγ_lt k 0 (by decide) z).2.2.2
    · exact (twoActionSeq_strict_argmax γ hγ_pos hγ_lt k 1 (by decide) z).2.2.2
    · exact (twoActionSeq_strict_argmax γ hγ_pos hγ_lt k 2 (by decide) z).2.2.2
    · exact (twoActionSeq_sink_zero γ hγ_pos hγ_lt k z).2.2
  unfold targetH targetHWithPolicy predG
  change (if x = y then (1 - γ) / (1 / 8 : ℝ) else 0) +
      γ * ∑ s' : Fin 4, (twoActionInstance γ hγ_pos hγ_lt).P x s' *
        dotProduct ((twoActionSeq γ hγ_pos hγ_lt k).F
          (s', greedyPolicy (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) s' z) z)
          ((twoActionSeq γ hγ_pos hγ_lt k).B y) = 8 * blockK8 γ k x y
  simp_rw [hpol_all]
  by_cases hx : x.2 = 0 ∧ x.1.val < 3
  · have hP : ∀ s' : Fin 4,
        (twoActionInstance γ hγ_pos hγ_lt).P x s' = if s' = cycNext4 x.1 then 1 else 0 := fun s' => by
      simp [twoActionInstance, hx.1]
    simp_rw [hP]
    have hsumP : ∑ s' : Fin 4, (if s' = cycNext4 x.1 then (1 : ℝ) else 0) *
        dotProduct ((twoActionSeq γ hγ_pos hγ_lt k).F (s', (0 : Fin 2)) z)
          ((twoActionSeq γ hγ_pos hγ_lt k).B y) =
        dotProduct ((twoActionSeq γ hγ_pos hγ_lt k).F (cycNext4 x.1, (0 : Fin 2)) z)
          ((twoActionSeq γ hγ_pos hγ_lt k).B y) := by
      have ht : ∀ s' : Fin 4, (if s' = cycNext4 x.1 then (1 : ℝ) else 0) *
          dotProduct ((twoActionSeq γ hγ_pos hγ_lt k).F (s', (0 : Fin 2)) z)
            ((twoActionSeq γ hγ_pos hγ_lt k).B y) =
          if s' = cycNext4 x.1 then
            dotProduct ((twoActionSeq γ hγ_pos hγ_lt k).F (cycNext4 x.1, (0 : Fin 2)) z)
              ((twoActionSeq γ hγ_pos hγ_lt k).B y) else 0 := fun s' => by
        by_cases h : s' = cycNext4 x.1
        · subst h; simp
        · simp [h]
      simp_rw [ht]
      rw [Finset.sum_ite_eq']
      simp
    rw [hsumP]
    by_cases hy : y.2 = 0 ∧ y.1.val < 3
    · have hdot : dotProduct ((twoActionSeq γ hγ_pos hγ_lt k).F (cycNext4 x.1, (0 : Fin 2)) z)
          ((twoActionSeq γ hγ_pos hγ_lt k).B y) =
          8 * (e0 (cycNext ⟨x.1.val, hx.2⟩) * e0 ⟨y.1.val, hy.2⟩ +
            wVec γ k (cycNext ⟨x.1.val, hx.2⟩) * vVec k ⟨y.1.val, hy.2⟩) := by
        change ∑ i : Fin 2, (Real.sqrt 8 * embed3to8 (fun s => tildeFCyc γ k s i) (cycNext4 x.1, 0)) *
            (Real.sqrt 8 * embed3to8 (fun s => tildeBCyc k s i) y) = _
        rw [Fin.sum_univ_two, cycNext4_of_lt3 x.1 hx.2]
        have hf0 : embed3to8 (fun s => tildeFCyc γ k s 0)
            (⟨(cycNext ⟨x.1.val, hx.2⟩).val, Nat.lt_trans (cycNext ⟨x.1.val, hx.2⟩).isLt (by decide)⟩, 0) =
            e0 (cycNext ⟨x.1.val, hx.2⟩) := embed3to8_cyc _ _
        have hf1 : embed3to8 (fun s => tildeFCyc γ k s 1)
            (⟨(cycNext ⟨x.1.val, hx.2⟩).val, Nat.lt_trans (cycNext ⟨x.1.val, hx.2⟩).isLt (by decide)⟩, 0) =
            wVec γ k (cycNext ⟨x.1.val, hx.2⟩) := embed3to8_cyc _ _
        have hb0 : embed3to8 (fun s => tildeBCyc k s 0) y = e0 ⟨y.1.val, hy.2⟩ := by
          simp [embed3to8, hy, tildeBCyc]
        have hb1 : embed3to8 (fun s => tildeBCyc k s 1) y = vVec k ⟨y.1.val, hy.2⟩ := by
          simp [embed3to8, hy, tildeBCyc]
        rw [hf0, hf1, hb0, hb1]
        calc Real.sqrt 8 * e0 (cycNext ⟨x.1.val, hx.2⟩) * (Real.sqrt 8 * e0 ⟨y.1.val, hy.2⟩) +
              Real.sqrt 8 * wVec γ k (cycNext ⟨x.1.val, hx.2⟩) * (Real.sqrt 8 * vVec k ⟨y.1.val, hy.2⟩)
            = (Real.sqrt 8 * Real.sqrt 8) *
                (e0 (cycNext ⟨x.1.val, hx.2⟩) * e0 ⟨y.1.val, hy.2⟩ +
                  wVec γ k (cycNext ⟨x.1.val, hx.2⟩) * vVec k ⟨y.1.val, hy.2⟩) := by ring
          _ = 8 * (e0 (cycNext ⟨x.1.val, hx.2⟩) * e0 ⟨y.1.val, hy.2⟩ +
                wVec γ k (cycNext ⟨x.1.val, hx.2⟩) * vVec k ⟨y.1.val, hy.2⟩) := by rw [hsq8]
      rw [hdot]
      unfold blockK8 KMat cVal
      rw [dif_pos hx, dif_pos hy]
      have heq_iff : x = y ↔ (⟨x.1.val, hx.2⟩ : Fin 3) = ⟨y.1.val, hy.2⟩ := by
        constructor
        · intro h; subst h; rfl
        · intro h
          have hv : x.1.val = y.1.val := congrArg (Fin.val : Fin 3 → ℕ) h
          exact Prod.ext (Fin.ext hv) (by rw [hx.1, hy.1])
      by_cases hxy : x = y
      · simp [hxy]; ring
      · have h3 : (⟨x.1.val, hx.2⟩ : Fin 3) ≠ ⟨y.1.val, hy.2⟩ := fun h => hxy (heq_iff.mpr h)
        simp [hxy, h3]; ring
    · have hne : x ≠ y := fun h => hy (h ▸ hx)
      have hBy0 : (twoActionSeq γ hγ_pos hγ_lt k).B y = 0 := by
        funext i; simp [twoActionSeq, embed3to8_rest _ y hy]
      rw [hBy0]
      unfold blockK8
      simp [hx, hy, hne]
  · -- x ∈ X_rest: transitions deterministically to state 3, where F (3, 0) z = 0.
    have hP_rest : ∀ s' : Fin 4,
        (twoActionInstance γ hγ_pos hγ_lt).P x s' = if s' = 3 then 1 else 0 := by
      intro s'
      rcases x with ⟨xs, xa⟩
      fin_cases xs <;> fin_cases xa <;> simp [twoActionInstance, cycNext4] at hx ⊢
    simp_rw [hP_rest]
    have hsum3 : ∑ s' : Fin 4, (if s' = 3 then (1 : ℝ) else 0) *
        dotProduct ((twoActionSeq γ hγ_pos hγ_lt k).F (s', (0 : Fin 2)) z)
          ((twoActionSeq γ hγ_pos hγ_lt k).B y) = 0 := by
      have ht : ∀ s' : Fin 4, (if s' = 3 then (1 : ℝ) else 0) *
          dotProduct ((twoActionSeq γ hγ_pos hγ_lt k).F (s', (0 : Fin 2)) z)
            ((twoActionSeq γ hγ_pos hγ_lt k).B y) = 0 := fun s' => by
        by_cases h : s' = 3
        · subst h
          rw [(twoActionSeq_sink_zero γ hγ_pos hγ_lt k z).1]
          simp
        · simp [h]
      simp_rw [ht]
      simp
    rw [hsum3, mul_zero, add_zero]
    unfold blockK8 cVal
    simp only [hx, ↓reduceDIte]
    by_cases hxy : x = y
    · simp [hxy]; ring
    · simp [hxy]

noncomputable def blockM8 (γ : ℝ) (k : ℕ) (y₁ y₂ : Fin 4 × Fin 2) : ℝ :=
  if h1 : y₁.2 = 0 ∧ y₁.1.val < 3 then
    if h2 : y₂.2 = 0 ∧ y₂.1.val < 3 then M3 γ k ⟨y₁.1.val, h1.2⟩ ⟨y₂.1.val, h2.2⟩ else 0
  else
    if y₁ = y₂ then cVal γ ^ 2 else 0

lemma twoActionSeq_gramM (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1) (k : ℕ)
    (y₁ y₂ : Fin 4 × Fin 2) :
    gramM (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) y₁ y₂ =
      blockM8 γ k y₁ y₂ := by
  have hsq_inv8 : Real.sqrt (1 / 8 : ℝ) * Real.sqrt (1 / 8 : ℝ) = 1 / 8 :=
    Real.mul_self_sqrt (by norm_num)
  unfold gramM
  have hterm : ∀ x : Fin 4 × Fin 2,
      ∑ z : Fin 2,
        (twoActionInstance γ hγ_pos hγ_lt).d x * (twoActionInstance γ hγ_pos hγ_lt).q z *
          Real.sqrt ((twoActionInstance γ hγ_pos hγ_lt).ρ y₁) *
          Real.sqrt ((twoActionInstance γ hγ_pos hγ_lt).ρ y₂) *
          targetH (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) x z y₁ *
          targetH (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) x z y₂ =
      blockK8 γ k x y₁ * blockK8 γ k x y₂ := fun x => by
    rw [Fin.sum_univ_two]
    simp_rw [twoActionSeq_targetH]
    dsimp [twoActionInstance]
    calc (1 / 8 : ℝ) * (1 / 2) * Real.sqrt (1 / 8) * Real.sqrt (1 / 8) *
            (8 * blockK8 γ k x y₁) * (8 * blockK8 γ k x y₂) +
          (1 / 8 : ℝ) * (1 / 2) * Real.sqrt (1 / 8) * Real.sqrt (1 / 8) *
            (8 * blockK8 γ k x y₁) * (8 * blockK8 γ k x y₂)
        = 8 * (Real.sqrt (1 / 8) * Real.sqrt (1 / 8)) * (blockK8 γ k x y₁ * blockK8 γ k x y₂) := by ring
      _ = 8 * (1 / 8) * (blockK8 γ k x y₁ * blockK8 γ k x y₂) := by rw [hsq_inv8]
      _ = blockK8 γ k x y₁ * blockK8 γ k x y₂ := by ring
  change ∑ x : Fin 4 × Fin 2, ∑ z : Fin 2, _ = blockM8 γ k y₁ y₂
  simp_rw [hterm]
  by_cases h1 : y₁.2 = 0 ∧ y₁.1.val < 3
  · by_cases h2 : y₂.2 = 0 ∧ y₂.1.val < 3
    · rw [sum_embed3to8]
      · unfold blockM8 M3
        rw [dif_pos h1, dif_pos h2]
        refine Finset.sum_congr rfl fun s _ => ?_
        unfold blockK8
        simp [h1, h2, s.isLt]
      · intro x hx
        have hne : x ≠ y₁ := fun h => hx (h ▸ h1)
        simp [blockK8, hx, hne]
    · unfold blockM8
      simp only [h1, h2, ↓reduceDIte]
      have hzero : ∀ x : Fin 4 × Fin 2, blockK8 γ k x y₁ * blockK8 γ k x y₂ = 0 := fun x => by
        by_cases hx : x.2 = 0 ∧ x.1.val < 3
        · simp [blockK8, hx, h2]
        · have hne : x ≠ y₁ := fun h => hx (h ▸ h1)
          simp [blockK8, hx, hne]
      simp [hzero]
  · unfold blockM8
    simp only [h1, ↓reduceDIte]
    have hterm_r : ∀ x : Fin 4 × Fin 2,
        blockK8 γ k x y₁ * blockK8 γ k x y₂ =
          if x = y₁ then (if y₁ = y₂ then cVal γ ^ 2 else 0) else 0 := fun x => by
      by_cases hx : x.2 = 0 ∧ x.1.val < 3
      · have hne : x ≠ y₁ := fun h => h1 (h ▸ hx)
        simp [blockK8, hx, h1, hne]
      · by_cases hxy1 : x = y₁
        · subst hxy1
          by_cases hy12 : x = y₂
          · subst hy12; simp [blockK8, hx, sq]
          · simp [blockK8, hx, hy12]
        · simp [blockK8, hx, hxy1]
    simp_rw [hterm_r]
    simp

lemma twoActionSeq_refitOp_singleton (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1) (k : ℕ) :
    RefitOp (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) =
      {twoActionSeq γ hγ_pos hγ_lt (k + 1)} := by
  have hsq8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hrt8_mul : Real.sqrt (1 / 8 : ℝ) * Real.sqrt 8 = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  -- Explicit 8-vector orthonormal eigenbasis (uTop : Fin 2, uBot : Option (Fin 5)).
  let uTop : Fin 2 → (Fin 4 × Fin 2 → ℝ) := fun a =>
    match a with
    | ⟨0, _⟩ => embed3to8 e0
    | ⟨1, _⟩ => embed3to8 (vVec (k + 1))
  let uBot : Option (Fin 5) → (Fin 4 × Fin 2 → ℝ) := fun b =>
    match b with
    | none => embed3to8 (vPerp (k + 1))
    | some j => fun y => if y = restList j then 1 else 0
  let lamTop : Fin 2 → ℝ := fun a => match a with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => lam2 γ
  let lamBot : Option (Fin 5) → ℝ := fun b =>
    match b with
    | none => lamMin γ
    | some _ => cVal γ ^ 2
  have huTop_orth : ∀ a₁ a₂ : Fin 2, dotProduct (uTop a₁) (uTop a₂) = if a₁ = a₂ then 1 else 0 := by
    intro a₁ a₂
    fin_cases a₁ <;> fin_cases a₂
    · simpa [uTop, embed3to8_dot] using e0_dot_e0
    · simpa [uTop, embed3to8_dot] using e0_dot_vVec (k + 1)
    · have h := e0_dot_vVec (k + 1)
      rw [dotProduct_comm] at h
      simpa [uTop, embed3to8_dot] using h
    · simpa [uTop, embed3to8_dot] using vVec_dot_vVec (k + 1)
  have huCross : ∀ a : Fin 2, ∀ b : Option (Fin 5), dotProduct (uTop a) (uBot b) = 0 := by
    intro a b
    cases b with
    | none =>
      fin_cases a
      · simpa [uTop, uBot, embed3to8_dot] using e0_dot_vPerp (k + 1)
      · simpa [uTop, uBot, embed3to8_dot] using vVec_dot_vPerp (k + 1)
    | some j =>
      have hdot_ind : ∀ w : Fin 3 → ℝ,
          dotProduct (embed3to8 w) (fun y => if y = restList j then (1 : ℝ) else 0) = 0 := fun w => by
        unfold dotProduct
        have ht : ∀ y : Fin 4 × Fin 2,
            embed3to8 w y * (if y = restList j then (1 : ℝ) else 0) =
              if y = restList j then embed3to8 w (restList j) else 0 := fun y => by
          by_cases h : y = restList j
          · subst h; simp
          · simp [h]
        simp_rw [ht, embed3to8_restList]
        simp
      fin_cases a
      · exact hdot_ind e0
      · exact hdot_ind (vVec (k + 1))
  have hcomplete : ∀ v : Fin 4 × Fin 2 → ℝ, ∀ y : Fin 4 × Fin 2,
      v y = (∑ a : Fin 2, dotProduct (uTop a) v * uTop a y) +
        (∑ b : Option (Fin 5), dotProduct (uBot b) v * uBot b y) := by
    intro v y
    have hdot_emb : ∀ w : Fin 3 → ℝ,
        dotProduct (embed3to8 w) v =
          dotProduct w (fun s : Fin 3 => v (⟨s.val, Nat.lt_trans s.isLt (by decide)⟩, 0)) := fun w => by
      unfold dotProduct
      rw [sum_embed3to8]
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [embed3to8_cyc]
      · intro x hx
        rw [embed3to8_rest w x hx, zero_mul]
    have hdot_rest : ∀ j : Fin 5,
        dotProduct (uBot (some j)) v = v (restList j) := fun j => by
      unfold dotProduct
      dsimp [uBot]
      have ht : ∀ y' : Fin 4 × Fin 2,
          (if y' = restList j then (1 : ℝ) else 0) * v y' =
            if y' = restList j then v (restList j) else 0 := fun y' => by
        by_cases h : y' = restList j
        · subst h; simp
        · simp [h]
      simp_rw [ht]
      rw [Finset.sum_ite_eq']
      simp
    rw [Fin.sum_univ_two, Fintype.sum_option, Fin.sum_univ_five]
    simp_rw [hdot_rest]
    rcases y with ⟨ys, ya⟩
    fin_cases ys <;> fin_cases ya
    · have hc := rotated_basis_complete (k + 1)
        (fun s : Fin 3 => v (⟨s.val, Nat.lt_trans s.isLt (by decide)⟩, 0)) 0
      dsimp [uTop, uBot, restList]
      rw [hdot_emb, hdot_emb, hdot_emb]
      simpa [embed3to8] using hc
    · simp [uTop, uBot, restList, embed3to8]
    · have hc := rotated_basis_complete (k + 1)
        (fun s : Fin 3 => v (⟨s.val, Nat.lt_trans s.isLt (by decide)⟩, 0)) 1
      dsimp [uTop, uBot, restList]
      rw [hdot_emb, hdot_emb, hdot_emb]
      simpa [embed3to8] using hc
    · simp [uTop, uBot, restList, embed3to8]
    · have hc := rotated_basis_complete (k + 1)
        (fun s : Fin 3 => v (⟨s.val, Nat.lt_trans s.isLt (by decide)⟩, 0)) 2
      dsimp [uTop, uBot, restList]
      rw [hdot_emb, hdot_emb, hdot_emb]
      simpa [embed3to8] using hc
    · simp [uTop, uBot, restList, embed3to8]
    · simp [uTop, uBot, restList, embed3to8]
    · simp [uTop, uBot, restList, embed3to8]
  -- Eigenpair equations for blockM8.
  have hM8_emb : ∀ (w : Fin 3 → ℝ) (lam : ℝ),
      (∀ s : Fin 3, ∑ s' : Fin 3, M3 γ k s s' * w s' = lam * w s) →
      ∀ y : Fin 4 × Fin 2,
        ∑ y' : Fin 4 × Fin 2, blockM8 γ k y y' * embed3to8 w y' = lam * embed3to8 w y := by
    intro w lam heig y
    rw [sum_embed3to8]
    · by_cases hy : y.2 = 0 ∧ y.1.val < 3
      · rw [embed3to8, dif_pos hy]
        have hterm : ∀ s' : Fin 3,
            blockM8 γ k y (⟨s'.val, Nat.lt_trans s'.isLt (by decide)⟩, 0) *
              embed3to8 w (⟨s'.val, Nat.lt_trans s'.isLt (by decide)⟩, 0) =
            M3 γ k ⟨y.1.val, hy.2⟩ s' * w s' := fun s' => by
          rw [embed3to8_cyc]
          unfold blockM8
          simp [hy, s'.isLt]
        simp_rw [hterm]
        exact heig ⟨y.1.val, hy.2⟩
      · rw [embed3to8_rest w y hy, mul_zero]
        have hzero : ∀ s' : Fin 3,
            blockM8 γ k y (⟨s'.val, Nat.lt_trans s'.isLt (by decide)⟩, 0) *
              embed3to8 w (⟨s'.val, Nat.lt_trans s'.isLt (by decide)⟩, 0) = 0 := fun s' => by
          have hne : y ≠ (⟨s'.val, Nat.lt_trans s'.isLt (by decide)⟩, (0 : Fin 2)) := by
            intro h; subst h; exact hy ⟨rfl, s'.isLt⟩
          unfold blockM8
          simp [hy, hne]
        simp [hzero]
    · intro y' hy'
      rw [embed3to8_rest w y' hy', mul_zero]
  have hEigTop : ∀ a : Fin 2, ∀ y : Fin 4 × Fin 2,
      ∑ y' : Fin 4 × Fin 2,
        gramM (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) y y' * uTop a y' =
      lamTop a * uTop a y := by
    intro a y
    simp_rw [twoActionSeq_gramM]
    fin_cases a
    · exact hM8_emb e0 1 (M3_eig_e0 hγ_lt k) y
    · exact hM8_emb (vVec (k + 1)) (lam2 γ) (M3_eig_vVec_succ hγ_lt k) y
  have hEigBot : ∀ b : Option (Fin 5), ∀ y : Fin 4 × Fin 2,
      ∑ y' : Fin 4 × Fin 2,
        gramM (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) y y' * uBot b y' =
      lamBot b * uBot b y := by
    intro b y
    simp_rw [twoActionSeq_gramM]
    cases b with
    | none => exact hM8_emb (vPerp (k + 1)) (lamMin γ) (M3_eig_vPerp_succ hγ_lt k) y
    | some j =>
      dsimp [uBot, lamBot]
      have ht : ∀ y' : Fin 4 × Fin 2,
          blockM8 γ k y y' * (if y' = restList j then (1 : ℝ) else 0) =
            if y' = restList j then blockM8 γ k y (restList j) else 0 := fun y' => by
        by_cases h : y' = restList j
        · subst h; simp
        · simp [h]
      simp_rw [ht]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have hnot : ¬ ((restList j).2 = 0 ∧ (restList j).1.val < 3) := by
        fin_cases j <;> decide
      by_cases hy : y.2 = 0 ∧ y.1.val < 3
      · have hne : y ≠ restList j := fun h => hnot (h ▸ hy)
        simp [blockM8, hy, hnot, hne]
      · simp [blockM8, hy]
  have hTop_ge : ∀ a : Fin 2, lam2 γ ≤ lamTop a := by
    intro a
    fin_cases a
    · exact le_of_lt (lam2_lt_one hγ_pos hγ_lt)
    · exact le_rfl
  have hBot_lt : ∀ b : Option (Fin 5), lamBot b < lam2 γ := by
    intro b
    cases b with
    | none => exact lamMin_lt_lam2 hγ_pos hγ_lt
    | some _ => exact cVal_sq_lt_lam2 hγ_pos hγ_lt
  have hseq_next_trace :
      gramTrace (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k)
        (twoActionSeq γ hγ_pos hγ_lt (k + 1)).B = ∑ a : Fin 2, lamTop a := by
    rw [gramTrace_eq_matrix]
    have horth := (admissibleB_iff_tildeB_orth _ (twoActionSeq γ hγ_pos hγ_lt (k + 1)).B).mp
      (twoActionSeq_admissible γ hγ_pos hγ_lt (k + 1))
    apply (top_subspace_maximizer (gramM (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k))
      uTop uBot lamTop lamBot (lam2 γ) huTop_orth huCross hcomplete hEigTop hEigBot hTop_ge hBot_lt
      (tildeBOf (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt (k + 1)).B) horth).2.mpr
    refine ⟨fun i j => if i = j then 1 else 0, orthMat_id 2, fun y j => ?_⟩
    unfold tildeBOf
    dsimp [twoActionInstance, twoActionSeq]
    rw [Fin.sum_univ_two]
    fin_cases j
    · simp only [tildeBCyc, uTop]
      change Real.sqrt (1 / 8) * (Real.sqrt 8 * embed3to8 e0 y) =
        embed3to8 e0 y * (if (0 : Fin 2) = 0 then 1 else 0) +
          embed3to8 (vVec (k + 1)) y * (if (1 : Fin 2) = 0 then 1 else 0)
      simp only [↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero]
      calc Real.sqrt (1 / 8) * (Real.sqrt 8 * embed3to8 e0 y)
          = (Real.sqrt (1 / 8) * Real.sqrt 8) * embed3to8 e0 y := by ring
        _ = 1 * embed3to8 e0 y := by rw [hrt8_mul]
        _ = embed3to8 e0 y := one_mul _
    · simp only [tildeBCyc, uTop]
      change Real.sqrt (1 / 8) * (Real.sqrt 8 * embed3to8 (vVec (k + 1)) y) =
        embed3to8 e0 y * (if (0 : Fin 2) = 1 then 1 else 0) +
          embed3to8 (vVec (k + 1)) y * (if (1 : Fin 2) = 1 then 1 else 0)
      simp only [↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_add]
      calc Real.sqrt (1 / 8) * (Real.sqrt 8 * embed3to8 (vVec (k + 1)) y)
          = (Real.sqrt (1 / 8) * Real.sqrt 8) * embed3to8 (vVec (k + 1)) y := by ring
        _ = 1 * embed3to8 (vVec (k + 1)) y := by rw [hrt8_mul]
        _ = embed3to8 (vVec (k + 1)) y := one_mul _
  -- Helper: blockK8 applied to embed3to8 (tildeBCyc (k+1) · a) gives embed3to8 (tildeFCyc γ (k+1) · a).
  have hK8_apply : ∀ (x : Fin 4 × Fin 2) (a : Fin 2),
      ∑ y : Fin 4 × Fin 2,
        blockK8 γ k x y * embed3to8 (fun s => tildeBCyc (k + 1) s a) y =
      embed3to8 (fun s => tildeFCyc γ (k + 1) s a) x := by
    intro x a
    rw [sum_embed3to8]
    · by_cases hx : x.2 = 0 ∧ x.1.val < 3
      · rw [embed3to8, dif_pos hx]
        have hterm : ∀ s : Fin 3,
            blockK8 γ k x (⟨s.val, Nat.lt_trans s.isLt (by decide)⟩, 0) *
              embed3to8 (fun s => tildeBCyc (k + 1) s a) (⟨s.val, Nat.lt_trans s.isLt (by decide)⟩, 0) =
            KMat γ k ⟨x.1.val, hx.2⟩ s * tildeBCyc (k + 1) s a := fun s => by
          rw [embed3to8_cyc]
          unfold blockK8
          simp [hx, s.isLt]
        simp_rw [hterm]
        fin_cases a
        · exact KMat_e0 γ k ⟨x.1.val, hx.2⟩
        · exact KMat_vVec_succ hγ_lt k ⟨x.1.val, hx.2⟩
      · rw [embed3to8_rest _ x hx]
        have hzero : ∀ s : Fin 3,
            blockK8 γ k x (⟨s.val, Nat.lt_trans s.isLt (by decide)⟩, 0) *
              embed3to8 (fun s => tildeBCyc (k + 1) s a) (⟨s.val, Nat.lt_trans s.isLt (by decide)⟩, 0) = 0 :=
          fun s => by
            have hne : x ≠ (⟨s.val, Nat.lt_trans s.isLt (by decide)⟩, (0 : Fin 2)) := by
              intro h; subst h; exact hx ⟨rfl, s.isLt⟩
            unfold blockK8
            simp [hx, hne]
        simp [hzero]
    · intro y hy
      rw [embed3to8_rest _ y hy, mul_zero]
  -- Characterize GlobalMin via Lemma 1 + Lemma 2.
  have hM : ∀ cand : FBTable (twoActionInstance γ hγ_pos hγ_lt),
      GlobalMin (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) cand ↔
        ∃ Q : Fin 2 → Fin 2 → ℝ, OrthMat Q ∧
          cand = rightMulTable (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt (k + 1)) Q := by
    intro cand
    rw [globalMin_iff]
    constructor
    · rintro ⟨hAdm, hF_opt, hBmax⟩
      have horth := (admissibleB_iff_tildeB_orth _ cand.B).mp hAdm
      have hlem := top_subspace_maximizer
        (gramM (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k))
        uTop uBot lamTop lamBot (lam2 γ) huTop_orth huCross hcomplete hEigTop hEigBot hTop_ge hBot_lt
        (tildeBOf (twoActionInstance γ hγ_pos hγ_lt) cand.B) horth
      have hle1 : gramTrace (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) cand.B ≤
          ∑ a : Fin 2, lamTop a := by
        rw [gramTrace_eq_matrix]; exact hlem.1
      have hle2 : ∑ a : Fin 2, lamTop a ≤
          gramTrace (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) cand.B := by
        rw [← hseq_next_trace]
        exact hBmax (twoActionSeq γ hγ_pos hγ_lt (k + 1)).B
          (twoActionSeq_admissible γ hγ_pos hγ_lt (k + 1))
      have heq : ∑ j : Fin 2, ∑ y₁ : Fin 4 × Fin 2, ∑ y₂ : Fin 4 × Fin 2,
          tildeBOf (twoActionInstance γ hγ_pos hγ_lt) cand.B y₁ j *
            gramM (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) y₁ y₂ *
            tildeBOf (twoActionInstance γ hγ_pos hγ_lt) cand.B y₂ j =
          ∑ a : Fin 2, lamTop a :=
        (gramTrace_eq_matrix (twoActionInstance γ hγ_pos hγ_lt)
          (twoActionSeq γ hγ_pos hγ_lt k) cand.B).symm.trans (le_antisymm hle1 hle2)
      rcases hlem.2.mp heq with ⟨Q, hQ, hBtilde⟩
      refine ⟨Q, hQ, ?_⟩
      have hB_eq : ∀ y : Fin 4 × Fin 2, ∀ j : Fin 2,
          cand.B y j = ∑ a : Fin 2, (twoActionSeq γ hγ_pos hγ_lt (k + 1)).B y a * Q a j := by
        intro y j
        have htb := hBtilde y j
        unfold tildeBOf at htb
        dsimp [twoActionInstance] at htb
        have hmul : Real.sqrt 8 * (Real.sqrt (1 / 8) * cand.B y j) =
            Real.sqrt 8 * ∑ a : Fin 2, uTop a y * Q a j := congrArg (fun t => Real.sqrt 8 * t) htb
        have hlhs : Real.sqrt 8 * (Real.sqrt (1 / 8) * cand.B y j) = cand.B y j := by
          calc Real.sqrt 8 * (Real.sqrt (1 / 8) * cand.B y j)
              = (Real.sqrt (1 / 8) * Real.sqrt 8) * cand.B y j := by ring
            _ = 1 * cand.B y j := by rw [hrt8_mul]
            _ = cand.B y j := one_mul _
        rw [hlhs, Finset.mul_sum] at hmul
        exact hmul.trans (Finset.sum_congr rfl fun a _ => by
          fin_cases a <;> simp [twoActionSeq, tildeBCyc, uTop] <;> ring)
      ext x z j
      · rw [hF_opt x z j]
        unfold optF rightMulTable
        change ∑ y : Fin 4 × Fin 2, (twoActionInstance γ hγ_pos hγ_lt).ρ y *
            targetH (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) x z y * cand.B y j =
          ∑ a : Fin 2, (twoActionSeq γ hγ_pos hγ_lt (k + 1)).F x z a * Q a j
        simp_rw [hB_eq, twoActionSeq_targetH, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp [twoActionInstance, twoActionSeq]
        have hpull : ∑ y : Fin 4 × Fin 2, (1 / 8 : ℝ) * (8 * blockK8 γ k x y) *
            (Real.sqrt 8 * embed3to8 (fun s => tildeBCyc (k + 1) s a) y * Q a j) =
            Real.sqrt 8 *
              (∑ y : Fin 4 × Fin 2, blockK8 γ k x y * embed3to8 (fun s => tildeBCyc (k + 1) s a) y) *
              Q a j := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_; ring
        rw [hpull, hK8_apply]
      · exact hB_eq x z
    · rintro ⟨Q, hQ, rfl⟩
      have hAdmQ : Admissible (twoActionInstance γ hγ_pos hγ_lt)
          (rightMulTable (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt (k + 1)) Q) := by
        intro j₁ j₂
        have hAdm0 := twoActionSeq_admissible γ hγ_pos hγ_lt (k + 1)
        change ∑ y : Fin 4 × Fin 2, (twoActionInstance γ hγ_pos hγ_lt).ρ y *
            (∑ a₁ : Fin 2, (twoActionSeq γ hγ_pos hγ_lt (k + 1)).B y a₁ * Q a₁ j₁) *
            (∑ a₂ : Fin 2, (twoActionSeq γ hγ_pos hγ_lt (k + 1)).B y a₂ * Q a₂ j₂) =
          if j₁ = j₂ then 1 else 0
        have hexp : ∑ y : Fin 4 × Fin 2, (twoActionInstance γ hγ_pos hγ_lt).ρ y *
            (∑ a₁ : Fin 2, (twoActionSeq γ hγ_pos hγ_lt (k + 1)).B y a₁ * Q a₁ j₁) *
            (∑ a₂ : Fin 2, (twoActionSeq γ hγ_pos hγ_lt (k + 1)).B y a₂ * Q a₂ j₂) =
            ∑ a₁ : Fin 2, ∑ a₂ : Fin 2, Q a₁ j₁ * Q a₂ j₂ *
              (∑ y : Fin 4 × Fin 2, (twoActionInstance γ hγ_pos hγ_lt).ρ y *
                (twoActionSeq γ hγ_pos hγ_lt (k + 1)).B y a₁ *
                (twoActionSeq γ hγ_pos hγ_lt (k + 1)).B y a₂) := by
          have ht : ∀ y : Fin 4 × Fin 2,
              (twoActionInstance γ hγ_pos hγ_lt).ρ y *
                (∑ a₁ : Fin 2, (twoActionSeq γ hγ_pos hγ_lt (k + 1)).B y a₁ * Q a₁ j₁) *
                (∑ a₂ : Fin 2, (twoActionSeq γ hγ_pos hγ_lt (k + 1)).B y a₂ * Q a₂ j₂) =
              ∑ a₁ : Fin 2, ∑ a₂ : Fin 2, Q a₁ j₁ * Q a₂ j₂ *
                ((twoActionInstance γ hγ_pos hγ_lt).ρ y *
                  (twoActionSeq γ hγ_pos hγ_lt (k + 1)).B y a₁ *
                  (twoActionSeq γ hγ_pos hγ_lt (k + 1)).B y a₂) := fun y => by
            conv_lhs => arg 1; rw [Finset.mul_sum]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₂ _ => ?_; ring
          simp_rw [ht]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [← Finset.mul_sum]
        rw [hexp]
        have hAdm0' : ∀ a₁ a₂ : Fin 2,
            ∑ y : Fin 4 × Fin 2, (twoActionInstance γ hγ_pos hγ_lt).ρ y *
              (twoActionSeq γ hγ_pos hγ_lt (k + 1)).B y a₁ *
              (twoActionSeq γ hγ_pos hγ_lt (k + 1)).B y a₂ = if a₁ = a₂ then 1 else 0 :=
          fun a₁ a₂ => hAdm0 a₁ a₂
        simp_rw [hAdm0']
        have hdiag : ∀ a₁ : Fin 2, ∑ a₂ : Fin 2, Q a₁ j₁ * Q a₂ j₂ *
            (if a₁ = a₂ then (1 : ℝ) else 0) = Q a₁ j₁ * Q a₁ j₂ := fun a₁ => by
          have ht : ∀ a₂ : Fin 2, Q a₁ j₁ * Q a₂ j₂ * (if a₁ = a₂ then (1 : ℝ) else 0) =
              if a₂ = a₁ then Q a₁ j₁ * Q a₁ j₂ else 0 := fun a₂ => by
            by_cases h : a₂ = a₁
            · subst h; simp
            · have h' : a₁ ≠ a₂ := Ne.symm h
              simp [h, h']
          simp_rw [ht]; simp
        simp_rw [hdiag]
        exact hQ.1 j₁ j₂
      refine ⟨hAdmQ, ?_, ?_⟩
      · intro x z j
        unfold optF rightMulTable
        change ∑ a : Fin 2, (twoActionSeq γ hγ_pos hγ_lt (k + 1)).F x z a * Q a j =
          ∑ y : Fin 4 × Fin 2, (twoActionInstance γ hγ_pos hγ_lt).ρ y *
            targetH (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) x z y *
            (∑ a : Fin 2, (twoActionSeq γ hγ_pos hγ_lt (k + 1)).B y a * Q a j)
        symm
        simp_rw [twoActionSeq_targetH, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp [twoActionInstance, twoActionSeq]
        have hpull : ∑ y : Fin 4 × Fin 2, (1 / 8 : ℝ) * (8 * blockK8 γ k x y) *
            (Real.sqrt 8 * embed3to8 (fun s => tildeBCyc (k + 1) s a) y * Q a j) =
            Real.sqrt 8 *
              (∑ y : Fin 4 × Fin 2, blockK8 γ k x y * embed3to8 (fun s => tildeBCyc (k + 1) s a) y) *
              Q a j := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_; ring
        rw [hpull, hK8_apply]
      · intro B' hB'
        have horth' := (admissibleB_iff_tildeB_orth _ B').mp hB'
        have hle' := (top_subspace_maximizer
          (gramM (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k))
          uTop uBot lamTop lamBot (lam2 γ) huTop_orth huCross hcomplete hEigTop hEigBot hTop_ge hBot_lt
          (tildeBOf (twoActionInstance γ hγ_pos hγ_lt) B') horth').1
        have horthQ := (admissibleB_iff_tildeB_orth _
          (rightMulTable (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt (k + 1)) Q).B).mp hAdmQ
        have heqQ : gramTrace (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k)
            (rightMulTable (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt (k + 1)) Q).B =
            ∑ a : Fin 2, lamTop a := by
          rw [gramTrace_eq_matrix]
          apply (top_subspace_maximizer
            (gramM (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k))
            uTop uBot lamTop lamBot (lam2 γ) huTop_orth huCross hcomplete hEigTop hEigBot hTop_ge hBot_lt
            (tildeBOf (twoActionInstance γ hγ_pos hγ_lt)
              (rightMulTable (twoActionInstance γ hγ_pos hγ_lt)
                (twoActionSeq γ hγ_pos hγ_lt (k + 1)) Q).B) horthQ).2.mpr
          refine ⟨Q, hQ, fun y j => ?_⟩
          unfold tildeBOf rightMulTable
          dsimp [twoActionInstance, twoActionSeq]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          fin_cases a
          · simp only [tildeBCyc, uTop]
            calc Real.sqrt (1 / 8) * (Real.sqrt 8 * embed3to8 e0 y * Q 0 j)
                = (Real.sqrt (1 / 8) * Real.sqrt 8) * embed3to8 e0 y * Q 0 j := by ring
              _ = 1 * embed3to8 e0 y * Q 0 j := by rw [hrt8_mul]
              _ = embed3to8 e0 y * Q 0 j := by ring
          · simp only [tildeBCyc, uTop]
            calc Real.sqrt (1 / 8) * (Real.sqrt 8 * embed3to8 (vVec (k + 1)) y * Q 1 j)
                = (Real.sqrt (1 / 8) * Real.sqrt 8) * embed3to8 (vVec (k + 1)) y * Q 1 j := by ring
              _ = 1 * embed3to8 (vVec (k + 1)) y * Q 1 j := by rw [hrt8_mul]
              _ = embed3to8 (vVec (k + 1)) y * Q 1 j := by ring
        rw [gramTrace_eq_matrix, heqQ]
        exact hle'
  -- Apply Lemma 3 with C_k = diag(24, 4 + 8 * lam2 γ).
  let cDiag : Fin 2 → ℝ := fun i =>
    match i with
    | ⟨0, _⟩ => 24
    | ⟨1, _⟩ => 4 + 8 * lam2 γ
  have hcDiag_pos : ∀ i : Fin 2, 0 < cDiag i := by
    intro i
    have hlam2 : 0 < lam2 γ := lam2_pos hγ_lt
    fin_cases i
    · dsimp [cDiag]; norm_num
    · dsimp [cDiag]; linarith only [hlam2]
  have hC : ∀ i j : Fin 2,
      (∑ x : Fin 4 × Fin 2, ∑ z : Fin 2,
        (twoActionSeq γ hγ_pos hγ_lt (k + 1)).F x z i * (twoActionSeq γ hγ_pos hγ_lt k).F x z j) +
      (∑ y : Fin 4 × Fin 2,
        (twoActionSeq γ hγ_pos hγ_lt (k + 1)).B y i * (twoActionSeq γ hγ_pos hγ_lt k).B y j) =
        if i = j then cDiag i else 0 := by
    intro i j
    have hFsum : ∑ x : Fin 4 × Fin 2, ∑ _z : Fin 2,
        (Real.sqrt 8 * embed3to8 (fun s => tildeFCyc γ (k + 1) s i) x) *
          (Real.sqrt 8 * embed3to8 (fun s => tildeFCyc γ k s j) x) =
        16 * dotProduct (fun s => tildeFCyc γ (k + 1) s i) (fun s => tildeFCyc γ k s j) := by
      rw [← embed3to8_dot]
      unfold dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fin.sum_univ_two]
      calc Real.sqrt 8 * embed3to8 (fun s => tildeFCyc γ (k + 1) s i) x *
              (Real.sqrt 8 * embed3to8 (fun s => tildeFCyc γ k s j) x) +
            Real.sqrt 8 * embed3to8 (fun s => tildeFCyc γ (k + 1) s i) x *
              (Real.sqrt 8 * embed3to8 (fun s => tildeFCyc γ k s j) x)
          = 2 * (Real.sqrt 8 * Real.sqrt 8) *
              (embed3to8 (fun s => tildeFCyc γ (k + 1) s i) x *
                embed3to8 (fun s => tildeFCyc γ k s j) x) := by ring
        _ = 2 * 8 * (embed3to8 (fun s => tildeFCyc γ (k + 1) s i) x *
              embed3to8 (fun s => tildeFCyc γ k s j) x) := by rw [hsq8]
        _ = 16 * (embed3to8 (fun s => tildeFCyc γ (k + 1) s i) x *
              embed3to8 (fun s => tildeFCyc γ k s j) x) := by ring
    have hBsum : ∑ y : Fin 4 × Fin 2,
        (Real.sqrt 8 * embed3to8 (fun s => tildeBCyc (k + 1) s i) y) *
          (Real.sqrt 8 * embed3to8 (fun s => tildeBCyc k s j) y) =
        8 * dotProduct (fun s => tildeBCyc (k + 1) s i) (fun s => tildeBCyc k s j) := by
      rw [← embed3to8_dot]
      unfold dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      calc Real.sqrt 8 * embed3to8 (fun s => tildeBCyc (k + 1) s i) y *
            (Real.sqrt 8 * embed3to8 (fun s => tildeBCyc k s j) y)
          = (Real.sqrt 8 * Real.sqrt 8) *
              (embed3to8 (fun s => tildeBCyc (k + 1) s i) y *
                embed3to8 (fun s => tildeBCyc k s j) y) := by ring
        _ = 8 * (embed3to8 (fun s => tildeBCyc (k + 1) s i) y *
              embed3to8 (fun s => tildeBCyc k s j) y) := by rw [hsq8]
    dsimp [twoActionSeq]
    rw [hFsum, hBsum]
    fin_cases i <;> fin_cases j <;> simp only [tildeFCyc, tildeBCyc, cDiag]
    · change 16 * dotProduct e0 e0 + 8 * dotProduct e0 e0 = 24
      rw [e0_dot_e0]; ring
    · change 16 * dotProduct e0 (wVec γ k) + 8 * dotProduct e0 (vVec k) = 0
      rw [e0_dot_wVec, e0_dot_vVec]; ring
    · change 16 * dotProduct (wVec γ (k + 1)) e0 + 8 * dotProduct (vVec (k + 1)) e0 = 0
      rw [dotProduct_comm (wVec γ (k + 1)) e0, e0_dot_wVec,
        dotProduct_comm (vVec (k + 1)) e0, e0_dot_vVec]; ring
    · change 16 * dotProduct (wVec γ (k + 1)) (wVec γ k) +
        8 * dotProduct (vVec (k + 1)) (vVec k) = 4 + 8 * lam2 γ
      rw [wVec_succ_dot_wVec hγ_lt, vVec_succ_dot_vVec]; ring
  exact procrustes_unique_diag (twoActionInstance γ hγ_pos hγ_lt)
    (twoActionSeq γ hγ_pos hγ_lt k) (twoActionSeq γ hγ_pos hγ_lt (k + 1)) hM cDiag hcDiag_pos hC

lemma twoActionSeq_allowed (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1) :
    AllowedSeq (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt) := by
  refine ⟨twoActionSeq_admissible γ hγ_pos hγ_lt 0, fun k => ?_⟩
  rw [twoActionSeq_refitOp_singleton]
  exact Set.mem_singleton _

lemma twoActionSeq_period_six (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1) :
    (∀ k : ℕ, twoActionSeq γ hγ_pos hγ_lt (k + 6) = twoActionSeq γ hγ_pos hγ_lt k) ∧
    (∀ k p : ℕ, 1 ≤ p → p ≤ 5 →
      twoActionSeq γ hγ_pos hγ_lt (k + p) ≠ twoActionSeq γ hγ_pos hγ_lt k) := by
  refine ⟨fun k => ?_, fun k p hp1 hp5 heq => ?_⟩
  · ext x z i
    · fin_cases i <;> simp [twoActionSeq, tildeFCyc, wVec_add_six]
    · fin_cases z <;> simp [twoActionSeq, tildeBCyc, vVec_add_six]
  · have hs8_ne : Real.sqrt 8 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hv : vVec (k + p) = vVec k := by
      funext s
      let x : Fin 4 × Fin 2 := (⟨s.val, Nat.lt_trans s.isLt (by decide)⟩, 0)
      have hB : (twoActionSeq γ hγ_pos hγ_lt (k + p)).B x (1 : Fin 2) =
          (twoActionSeq γ hγ_pos hγ_lt k).B x (1 : Fin 2) := by rw [heq]
      simp only [twoActionSeq, tildeBCyc, x, embed3to8_cyc] at hB
      exact mul_left_cancel₀ hs8_ne hB
    have hdot := vVec_dot_add k p
    rw [hv, vVec_dot_vVec] at hdot
    exact cosSix_ne_one_of_bounds hp1 hp5 hdot.symm

lemma twoActionSeq_step_sizes (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1) (k : ℕ) :
    BStepSq (twoActionInstance γ hγ_pos hγ_lt)
        (twoActionSeq γ hγ_pos hγ_lt k) (twoActionSeq γ hγ_pos hγ_lt (k + 1)) = 8 ∧
    Real.sqrt (BStepSq (twoActionInstance γ hγ_pos hγ_lt)
        (twoActionSeq γ hγ_pos hγ_lt k) (twoActionSeq γ hγ_pos hγ_lt (k + 1))) = 2 * Real.sqrt 2 ∧
    FStepSq (twoActionInstance γ hγ_pos hγ_lt)
        (twoActionSeq γ hγ_pos hγ_lt k) (twoActionSeq γ hγ_pos hγ_lt (k + 1)) =
      64 * (1 - γ) ^ 2 / (4 - 2 * γ + γ ^ 2) ∧
    GStepSq (twoActionInstance γ hγ_pos hγ_lt)
        (twoActionSeq γ hγ_pos hγ_lt k) (twoActionSeq γ hγ_pos hγ_lt (k + 1)) =
      768 * (1 - γ) ^ 2 / (4 - 2 * γ + γ ^ 2) := by
  have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hsq8_mul : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hD : 4 - 2 * γ + γ ^ 2 ≠ 0 := four_sub_two_γ_add_sq_ne hγ_lt
  have hlam2_eq : lam2 γ = 4 * (1 - γ) ^ 2 / (4 - 2 * γ + γ ^ 2) := by
    unfold lam2 cVal DVal
    field_simp [hD]
  have hB : BStepSq (twoActionInstance γ hγ_pos hγ_lt)
      (twoActionSeq γ hγ_pos hγ_lt k) (twoActionSeq γ hγ_pos hγ_lt (k + 1)) = 8 := by
    unfold BStepSq
    change ∑ y : Fin 4 × Fin 2, ∑ i : Fin 2,
        ((twoActionSeq γ hγ_pos hγ_lt (k + 1)).B y i - (twoActionSeq γ hγ_pos hγ_lt k).B y i) ^ 2 = 8
    rw [sum_embed3to8]
    · simp only [Fin.sum_univ_two, twoActionSeq, embed3to8_cyc, tildeBCyc]
      have hstep := vVec_step_sq k
      simp only [Fin.sum_univ_three] at hstep ⊢
      calc (Real.sqrt 8 * e0 0 - Real.sqrt 8 * e0 0) ^ 2 +
              (Real.sqrt 8 * vVec (k + 1) 0 - Real.sqrt 8 * vVec k 0) ^ 2 +
            ((Real.sqrt 8 * e0 1 - Real.sqrt 8 * e0 1) ^ 2 +
              (Real.sqrt 8 * vVec (k + 1) 1 - Real.sqrt 8 * vVec k 1) ^ 2) +
            ((Real.sqrt 8 * e0 2 - Real.sqrt 8 * e0 2) ^ 2 +
              (Real.sqrt 8 * vVec (k + 1) 2 - Real.sqrt 8 * vVec k 2) ^ 2)
          = Real.sqrt 8 ^ 2 * ((vVec (k + 1) 0 - vVec k 0) ^ 2 +
              (vVec (k + 1) 1 - vVec k 1) ^ 2 + (vVec (k + 1) 2 - vVec k 2) ^ 2) := by ring
        _ = 8 * 1 := by rw [hsq8, hstep]
        _ = 8 := mul_one 8
    · intro x hx
      simp [twoActionSeq, embed3to8_rest _ x hx]
  have hB_sqrt : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    have h1 : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hF : FStepSq (twoActionInstance γ hγ_pos hγ_lt)
      (twoActionSeq γ hγ_pos hγ_lt k) (twoActionSeq γ hγ_pos hγ_lt (k + 1)) =
      64 * (1 - γ) ^ 2 / (4 - 2 * γ + γ ^ 2) := by
    unfold FStepSq
    change ∑ x : Fin 4 × Fin 2, ∑ z : Fin 2, ∑ i : Fin 2,
        ((twoActionSeq γ hγ_pos hγ_lt (k + 1)).F x z i - (twoActionSeq γ hγ_pos hγ_lt k).F x z i) ^ 2 = _
    rw [sum_embed3to8]
    · simp only [Fin.sum_univ_two, twoActionSeq, embed3to8_cyc, tildeFCyc]
      have hstep := wVec_step_sq hγ_lt k
      simp only [Fin.sum_univ_three] at hstep ⊢
      calc ((Real.sqrt 8 * e0 0 - Real.sqrt 8 * e0 0) ^ 2 +
              (Real.sqrt 8 * wVec γ (k + 1) 0 - Real.sqrt 8 * wVec γ k 0) ^ 2 +
            ((Real.sqrt 8 * e0 0 - Real.sqrt 8 * e0 0) ^ 2 +
              (Real.sqrt 8 * wVec γ (k + 1) 0 - Real.sqrt 8 * wVec γ k 0) ^ 2)) +
            ((Real.sqrt 8 * e0 1 - Real.sqrt 8 * e0 1) ^ 2 +
              (Real.sqrt 8 * wVec γ (k + 1) 1 - Real.sqrt 8 * wVec γ k 1) ^ 2 +
            ((Real.sqrt 8 * e0 1 - Real.sqrt 8 * e0 1) ^ 2 +
              (Real.sqrt 8 * wVec γ (k + 1) 1 - Real.sqrt 8 * wVec γ k 1) ^ 2)) +
            ((Real.sqrt 8 * e0 2 - Real.sqrt 8 * e0 2) ^ 2 +
              (Real.sqrt 8 * wVec γ (k + 1) 2 - Real.sqrt 8 * wVec γ k 2) ^ 2 +
            ((Real.sqrt 8 * e0 2 - Real.sqrt 8 * e0 2) ^ 2 +
              (Real.sqrt 8 * wVec γ (k + 1) 2 - Real.sqrt 8 * wVec γ k 2) ^ 2))
          = 2 * Real.sqrt 8 ^ 2 * ((wVec γ (k + 1) 0 - wVec γ k 0) ^ 2 +
              (wVec γ (k + 1) 1 - wVec γ k 1) ^ 2 + (wVec γ (k + 1) 2 - wVec γ k 2) ^ 2) := by ring
        _ = 2 * 8 * lam2 γ := by rw [hsq8, hstep]
        _ = 64 * (1 - γ) ^ 2 / (4 - 2 * γ + γ ^ 2) := by rw [hlam2_eq]; ring
    · intro x hx
      simp [twoActionSeq, embed3to8_rest _ x hx]
  have hG : GStepSq (twoActionInstance γ hγ_pos hγ_lt)
      (twoActionSeq γ hγ_pos hγ_lt k) (twoActionSeq γ hγ_pos hγ_lt (k + 1)) =
      768 * (1 - γ) ^ 2 / (4 - 2 * γ + γ ^ 2) := by
    unfold GStepSq predG
    have hdiff : ∀ x y : Fin 4 × Fin 2, ∀ z : Fin 2,
        (dotProduct ((twoActionSeq γ hγ_pos hγ_lt (k + 1)).F x z)
            ((twoActionSeq γ hγ_pos hγ_lt (k + 1)).B y) -
          dotProduct ((twoActionSeq γ hγ_pos hγ_lt k).F x z)
            ((twoActionSeq γ hγ_pos hγ_lt k).B y)) ^ 2 =
        64 * (embed3to8 (wVec γ (k + 1)) x * embed3to8 (vVec (k + 1)) y -
          embed3to8 (wVec γ k) x * embed3to8 (vVec k) y) ^ 2 := fun x y z => by
      change (∑ i : Fin 2, (twoActionSeq γ hγ_pos hγ_lt (k + 1)).F x z i *
            (twoActionSeq γ hγ_pos hγ_lt (k + 1)).B y i -
          ∑ i : Fin 2, (twoActionSeq γ hγ_pos hγ_lt k).F x z i *
            (twoActionSeq γ hγ_pos hγ_lt k).B y i) ^ 2 = _
      simp only [Fin.sum_univ_two, twoActionSeq, tildeFCyc, tildeBCyc]
      calc (Real.sqrt 8 * embed3to8 e0 x * (Real.sqrt 8 * embed3to8 e0 y) +
              Real.sqrt 8 * embed3to8 (wVec γ (k + 1)) x * (Real.sqrt 8 * embed3to8 (vVec (k + 1)) y) -
            (Real.sqrt 8 * embed3to8 e0 x * (Real.sqrt 8 * embed3to8 e0 y) +
              Real.sqrt 8 * embed3to8 (wVec γ k) x * (Real.sqrt 8 * embed3to8 (vVec k) y))) ^ 2
          = ((Real.sqrt 8 * Real.sqrt 8) *
              (embed3to8 (wVec γ (k + 1)) x * embed3to8 (vVec (k + 1)) y -
                embed3to8 (wVec γ k) x * embed3to8 (vVec k) y)) ^ 2 := by ring
        _ = (8 * (embed3to8 (wVec γ (k + 1)) x * embed3to8 (vVec (k + 1)) y -
              embed3to8 (wVec γ k) x * embed3to8 (vVec k) y)) ^ 2 := by rw [hsq8_mul]
        _ = 64 * (embed3to8 (wVec γ (k + 1)) x * embed3to8 (vVec (k + 1)) y -
              embed3to8 (wVec γ k) x * embed3to8 (vVec k) y) ^ 2 := by ring
    change ∑ x : Fin 4 × Fin 2, ∑ z : Fin 2, ∑ y : Fin 4 × Fin 2, _ = _
    simp_rw [hdiff]
    have hsum_y : ∀ x : Fin 4 × Fin 2,
        ∑ y : Fin 4 × Fin 2,
          64 * (embed3to8 (wVec γ (k + 1)) x * embed3to8 (vVec (k + 1)) y -
            embed3to8 (wVec γ k) x * embed3to8 (vVec k) y) ^ 2 =
        64 * ∑ sy : Fin 3,
          (embed3to8 (wVec γ (k + 1)) x * vVec (k + 1) sy -
            embed3to8 (wVec γ k) x * vVec k sy) ^ 2 := fun x => by
      rw [← Finset.mul_sum]
      congr 1
      rw [sum_embed3to8]
      · refine Finset.sum_congr rfl fun sy _ => ?_
        rw [embed3to8_cyc, embed3to8_cyc]
      · intro y hy
        rw [embed3to8_rest _ y hy, embed3to8_rest _ y hy]
        ring
    simp_rw [hsum_y, Fin.sum_univ_two]
    rw [sum_embed3to8]
    · simp_rw [embed3to8_cyc]
      have hout := outer_step_sq hγ_lt k
      calc ∑ sx : Fin 3,
            (64 * ∑ sy : Fin 3, (wVec γ (k + 1) sx * vVec (k + 1) sy - wVec γ k sx * vVec k sy) ^ 2 +
              64 * ∑ sy : Fin 3, (wVec γ (k + 1) sx * vVec (k + 1) sy - wVec γ k sx * vVec k sy) ^ 2)
          = 128 * ∑ sx : Fin 3, ∑ sy : Fin 3,
              (wVec γ (k + 1) sx * vVec (k + 1) sy - wVec γ k sx * vVec k sy) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun sx _ => by ring
        _ = 128 * (3 * lam2 γ / 2) := by rw [hout]
        _ = 768 * (1 - γ) ^ 2 / (4 - 2 * γ + γ ^ 2) := by rw [hlam2_eq]; ring
    · intro x hx
      rw [embed3to8_rest _ x hx, embed3to8_rest _ x hx]
      simp
  exact ⟨hB, by rw [hB, hB_sqrt], hF, hG⟩

lemma twoActionSeq_predG_period_three (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1) :
    (∀ k x z y, predG (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt (k + 3)) x z y =
      predG (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) x z y) ∧
    (∀ k p : ℕ, 1 ≤ p → p ≤ 2 →
      ∃ x z y, predG (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt (k + p)) x z y ≠
        predG (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) x z y) := by
  have hper3 : ∀ k x z y,
      predG (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt (k + 3)) x z y =
      predG (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt k) x z y := by
    intro k x z y
    unfold predG
    change ∑ i : Fin 2, (twoActionSeq γ hγ_pos hγ_lt (k + 3)).F x z i *
          (twoActionSeq γ hγ_pos hγ_lt (k + 3)).B y i =
      ∑ i : Fin 2, (twoActionSeq γ hγ_pos hγ_lt k).F x z i *
          (twoActionSeq γ hγ_pos hγ_lt k).B y i
    simp only [Fin.sum_univ_two, twoActionSeq, tildeFCyc, tildeBCyc]
    have hw : embed3to8 (wVec γ (k + 3)) x = -embed3to8 (wVec γ k) x := by
      unfold embed3to8
      split_ifs with h
      · exact wVec_add_three γ k _
      · ring
    have hv : embed3to8 (vVec (k + 3)) y = -embed3to8 (vVec k) y := by
      unfold embed3to8
      split_ifs with h
      · exact vVec_add_three k _
      · ring
    rw [hw, hv]
    ring
  refine ⟨hper3, fun k p hp1 hp2 => ?_⟩
  by_contra hnone
  push_neg at hnone
  have hGpos : ∀ m : ℕ, 0 < GStepSq (twoActionInstance γ hγ_pos hγ_lt)
      (twoActionSeq γ hγ_pos hγ_lt m) (twoActionSeq γ hγ_pos hγ_lt (m + 1)) := fun m => by
    rw [(twoActionSeq_step_sizes γ hγ_pos hγ_lt m).2.2.2]
    have h1m : 0 < 1 - γ := by linarith only [hγ_lt]
    have hD : 0 < 4 - 2 * γ + γ ^ 2 := by
      have h := DVal_pos hγ_lt; unfold DVal at h; linarith only [h]
    positivity
  interval_cases p
  · have hzero : GStepSq (twoActionInstance γ hγ_pos hγ_lt)
        (twoActionSeq γ hγ_pos hγ_lt k) (twoActionSeq γ hγ_pos hγ_lt (k + 1)) = 0 := by
      unfold GStepSq; simp [hnone]
    linarith only [hGpos k, hzero]
  · have hzero : GStepSq (twoActionInstance γ hγ_pos hγ_lt)
        (twoActionSeq γ hγ_pos hγ_lt (k + 2)) (twoActionSeq γ hγ_pos hγ_lt (k + 3)) = 0 := by
      unfold GStepSq
      have hterm : ∀ x z y,
          predG (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt (k + 3)) x z y -
          predG (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt (k + 2)) x z y = 0 :=
        fun x z y => by rw [hper3 k x z y, hnone x z y, sub_self]
      simp [hterm]
    linarith only [hGpos (k + 2), hzero]

theorem twoActionSeq_nonconvergent (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1) :
    (¬ ∃ lim : FBTable (twoActionInstance γ hγ_pos hγ_lt),
        ConvergesTable (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt) lim) ∧
    (¬ ∃ Glim : StatePair (twoActionInstance γ hγ_pos hγ_lt) → Fin 2 →
          StatePair (twoActionInstance γ hγ_pos hγ_lt) → ℝ,
        ConvergesProd (twoActionInstance γ hγ_pos hγ_lt) (twoActionSeq γ hγ_pos hγ_lt) Glim) := by
  constructor
  · exact not_convergesTable_of_const_BStepSq (twoActionInstance γ hγ_pos hγ_lt)
      (twoActionSeq γ hγ_pos hγ_lt) (by norm_num)
      (fun k => (twoActionSeq_step_sizes γ hγ_pos hγ_lt k).1)
  · have hcpos : 0 < 768 * (1 - γ) ^ 2 / (4 - 2 * γ + γ ^ 2) := by
      have h1m : 0 < 1 - γ := by linarith only [hγ_lt]
      have hD : 0 < 4 - 2 * γ + γ ^ 2 := by
        have h := DVal_pos hγ_lt; unfold DVal at h; linarith only [h]
      positivity
    exact not_convergesProd_of_const_GStepSq (twoActionInstance γ hγ_pos hγ_lt)
      (twoActionSeq γ hγ_pos hγ_lt) hcpos
      (fun k => (twoActionSeq_step_sizes γ hγ_pos hγ_lt k).2.2.2)

end FrontierRL.ForwardBackward527

namespace FrontierRL.ForwardBackward527.Certificate

open scoped BigOperators
open FrontierRL.ForwardBackward527

-- ---------------------------------------------------------------------------
-- Section 6: Public Certificate Specifications and Verified Theorems
-- ---------------------------------------------------------------------------

-- Theorem 1A: Empty fixed-point set on the 3-state cyclic MDP for every γ ∈ (0, 1)
-- and every finite nonempty task set Z ⊂ ℝ² with positive weights q summing to 1.
def emptyFixedPointSpec : Prop :=
  ∀ (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1)
    (nZ : ℕ) (hnZ : 0 < nZ)
    (task : Fin nZ → (Fin 2 → ℝ)) (htask : Function.Injective task)
    (q : Fin nZ → ℝ) (hq_pos : ∀ z, 0 < q z) (hq_sum : ∑ z : Fin nZ, q z = 1),
    let inst := threeCycleInstance γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum
    ∀ tb : FBTable inst, Admissible inst tb → tb ∉ RefitOp inst tb

theorem checkedEmptyFixedPoint : emptyFixedPointSpec := by
  intro γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum
  exact threeCycle_no_fixed_point γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum

-- Theorem 1B: Exact unique period-6 limit cycle and non-vacuous allowed sequence
-- on the 3-state cyclic MDP for every γ ∈ (0, 1) and task set Z.
def threeCycleOrbitSpec : Prop :=
  (∀ p : ℕ, 1 ≤ p → p ≤ 5 → Real.cos ((p : ℝ) * Real.pi / 3) ≠ 1) ∧
  ∀ (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1)
    (nZ : ℕ) (hnZ : 0 < nZ)
    (task : Fin nZ → (Fin 2 → ℝ)) (htask : Function.Injective task)
    (q : Fin nZ → ℝ) (hq_pos : ∀ z, 0 < q z) (hq_sum : ∑ z : Fin nZ, q z = 1),
    let inst := threeCycleInstance γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum
    let seq := threeCycleSeq γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum
    AllowedSeq inst seq ∧
    (∀ k : ℕ, Admissible inst (seq k)) ∧
    (∀ k : ℕ, RefitOp inst (seq k) = {seq (k + 1)}) ∧
    (∀ k : ℕ, seq (k + 6) = seq k) ∧
    (∀ k p : ℕ, 1 ≤ p → p ≤ 5 → seq (k + p) ≠ seq k) ∧
    (∀ k : ℕ, BStepSq inst (seq k) (seq (k + 1)) = 3) ∧
    (∀ k : ℕ, Real.sqrt (BStepSq inst (seq k) (seq (k + 1))) = Real.sqrt 3) ∧
    (∀ k : ℕ, FStepSq inst (seq k) (seq (k + 1)) = 3 * (nZ : ℝ) * lam2 γ) ∧
    (∀ k : ℕ, GStepSq inst (seq k) (seq (k + 1)) = 27 * (nZ : ℝ) * lam2 γ / 2) ∧
    (∀ k x z y, predG inst (seq (k + 3)) x z y = predG inst (seq k) x z y) ∧
    (∀ k p : ℕ, 1 ≤ p → p ≤ 2 →
      ∃ x z y, predG inst (seq (k + p)) x z y ≠ predG inst (seq k) x z y) ∧
    (¬ ∃ lim : FBTable inst, ConvergesTable inst seq lim) ∧
    (¬ ∃ Glim : StatePair inst → Fin nZ → StatePair inst → ℝ, ConvergesProd inst seq Glim)

theorem checkedThreeCycleOrbit : threeCycleOrbitSpec := by
  refine ⟨fun p hp1 hp5 => ?_, fun γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum => ?_⟩
  · rw [← (cosSix_eq_cos_and_sinSix_eq_sin p).1]
    exact cosSix_ne_one_of_bounds hp1 hp5
  · have hper6 := threeCycleSeq_period_six γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum
    have hper3 := threeCycleSeq_predG_period_three γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum
    have hnonconv := threeCycleSeq_nonconvergent γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum
    exact ⟨
      threeCycleSeq_allowed γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum,
      threeCycleSeq_admissible γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum,
      threeCycleSeq_refitOp_singleton γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum,
      hper6.1,
      hper6.2,
      fun k => (threeCycleSeq_step_sizes γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum k).1,
      fun k => (threeCycleSeq_step_sizes γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum k).2.1,
      fun k => (threeCycleSeq_step_sizes γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum k).2.2.1,
      fun k => (threeCycleSeq_step_sizes γ hγ_pos hγ_lt nZ hnZ task htask q hq_pos hq_sum k).2.2.2,
      hper3.1,
      hper3.2,
      hnonconv.1,
      hnonconv.2
    ⟩

-- Theorem 2: 4-state, 2-action multi-action disproof with spanning task set Z,
-- distinct cycle transitions, strict action maximization on {0, 1, 2},
-- tie-invariant sink s = 3, singleton R(F_k, B_k), minimal period-6 cycle with
-- ‖B_{k+1} - B_k‖_F = 2√2, and non-convergent period-3 G_k.
def multiActionDisproofSpec : Prop :=
  ∀ (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < 1),
    let inst := twoActionInstance γ hγ_pos hγ_lt
    let seq := twoActionSeq γ hγ_pos hγ_lt
    inst.nS = 4 ∧
    inst.nA = 2 ∧
    inst.r = 2 ∧
    inst.task (0 : Fin 2) = ![1, 0] ∧
    inst.task (1 : Fin 2) = ![1, 1 / 2] ∧
    Submodule.span ℝ (Set.range inst.task) = ⊤ ∧
    (∀ s : Fin 4, s.val < 3 → inst.P (s, (0 : Fin 2)) ≠ inst.P (s, (1 : Fin 2))) ∧
    AllowedSeq inst seq ∧
    (∀ k : ℕ, Admissible inst (seq k)) ∧
    (∀ k : ℕ, ∀ s : Fin 4, s.val < 3 → ∀ z : Fin 2,
      actionScore inst (seq k) s z (1 : Fin 2) = 0 ∧
      Real.sqrt (8 / 3) * (1 - Real.sqrt 2 / 2) < actionScore inst (seq k) s z (0 : Fin 2) ∧
      0 < Real.sqrt (8 / 3) * (1 - Real.sqrt 2 / 2) ∧
      greedyPolicy inst (seq k) s z = (0 : Fin 2)) ∧
    (∀ k : ℕ, ∀ z : Fin 2,
      (seq k).F ((3 : Fin 4), (0 : Fin 2)) z = 0 ∧ (seq k).F ((3 : Fin 4), (1 : Fin 2)) z = 0 ∧
      greedyPolicy inst (seq k) (3 : Fin 4) z = (0 : Fin 2)) ∧
    (∀ k : ℕ, ∀ π : Fin 4 → Fin 2 → Fin 2,
      (∀ s : Fin 4, s.val < 3 → ∀ z : Fin 2, π s z = (0 : Fin 2)) →
      ∀ x z y, targetHWithPolicy inst (seq k) π x z y = targetH inst (seq k) x z y) ∧
    (∀ k : ℕ, RefitOp inst (seq k) = {seq (k + 1)}) ∧
    (∀ k : ℕ, seq (k + 6) = seq k) ∧
    (∀ k p : ℕ, 1 ≤ p → p ≤ 5 → seq (k + p) ≠ seq k) ∧
    (∀ k : ℕ, BStepSq inst (seq k) (seq (k + 1)) = 8) ∧
    (∀ k : ℕ, Real.sqrt (BStepSq inst (seq k) (seq (k + 1))) = 2 * Real.sqrt 2) ∧
    (∀ k : ℕ, FStepSq inst (seq k) (seq (k + 1)) = 64 * (1 - γ) ^ 2 / (4 - 2 * γ + γ ^ 2)) ∧
    (∀ k : ℕ, GStepSq inst (seq k) (seq (k + 1)) = 768 * (1 - γ) ^ 2 / (4 - 2 * γ + γ ^ 2)) ∧
    (∀ k x z y, predG inst (seq (k + 3)) x z y = predG inst (seq k) x z y) ∧
    (∀ k p : ℕ, 1 ≤ p → p ≤ 2 →
      ∃ x z y, predG inst (seq (k + p)) x z y ≠ predG inst (seq k) x z y) ∧
    (¬ ∃ lim : FBTable inst, ConvergesTable inst seq lim) ∧
    (¬ ∃ Glim : StatePair inst → Fin 2 → StatePair inst → ℝ, ConvergesProd inst seq Glim)

theorem checkedMultiActionDisproof : multiActionDisproofSpec := by
  intro γ hγ_pos hγ_lt
  have hper6 := twoActionSeq_period_six γ hγ_pos hγ_lt
  have hper3 := twoActionSeq_predG_period_three γ hγ_pos hγ_lt
  have hnonconv := twoActionSeq_nonconvergent γ hγ_pos hγ_lt
  exact ⟨
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    twoAction_tasks_span γ hγ_pos hγ_lt,
    twoAction_distinct_actions γ hγ_pos hγ_lt,
    twoActionSeq_allowed γ hγ_pos hγ_lt,
    twoActionSeq_admissible γ hγ_pos hγ_lt,
    fun k s hs z => twoActionSeq_strict_argmax γ hγ_pos hγ_lt k s hs z,
    fun k z => twoActionSeq_sink_zero γ hγ_pos hγ_lt k z,
    fun k π hπ x z y => twoActionSeq_sink_tie_invariant γ hγ_pos hγ_lt k π hπ x z y,
    twoActionSeq_refitOp_singleton γ hγ_pos hγ_lt,
    hper6.1,
    hper6.2,
    fun k => (twoActionSeq_step_sizes γ hγ_pos hγ_lt k).1,
    fun k => (twoActionSeq_step_sizes γ hγ_pos hγ_lt k).2.1,
    fun k => (twoActionSeq_step_sizes γ hγ_pos hγ_lt k).2.2.1,
    fun k => (twoActionSeq_step_sizes γ hγ_pos hγ_lt k).2.2.2,
    hper3.1,
    hper3.2,
    hnonconv.1,
    hnonconv.2
  ⟩

-- Direct existential negation of FRL-527: disproves UniversalConvergence and witnesses,
-- for every γ ∈ (0, 1), both (i) a 3-state empty-fixed-point instance paired with a
-- non-vacuous unique allowed sequence failing to converge in (F_k, B_k) and G_k, and
-- (ii) a 4-state 2-action spanning-task instance with a unique allowed sequence failing
-- to converge in both (F_k, B_k) and G_k.
def mainDisproofSpec : Prop :=
  (¬ UniversalConvergence) ∧
  (∀ (γ : ℝ), 0 < γ → γ < 1 →
    ∃ (inst : FBInstance) (init : FBTable inst) (seq : ℕ → FBTable inst),
      inst.γ = γ ∧
      Admissible inst init ∧
      seq 0 = init ∧
      AllowedSeq inst seq ∧
      (∀ tb : FBTable inst, Admissible inst tb → tb ∉ RefitOp inst tb) ∧
      (∀ k : ℕ, RefitOp inst (seq k) = {seq (k + 1)}) ∧
      (¬ ∃ lim : FBTable inst, ConvergesTable inst seq lim) ∧
      (¬ ∃ Glim : StatePair inst → Fin inst.nZ → StatePair inst → ℝ,
        ConvergesProd inst seq Glim)) ∧
  (∀ (γ : ℝ), 0 < γ → γ < 1 →
    ∃ (inst : FBInstance) (init : FBTable inst) (seq : ℕ → FBTable inst),
      inst.γ = γ ∧
      inst.nS = 4 ∧
      inst.nA = 2 ∧
      inst.r = 2 ∧
      Submodule.span ℝ (Set.range inst.task) = ⊤ ∧
      Admissible inst init ∧
      seq 0 = init ∧
      AllowedSeq inst seq ∧
      (∀ k : ℕ, RefitOp inst (seq k) = {seq (k + 1)}) ∧
      (¬ ∃ lim : FBTable inst, ConvergesTable inst seq lim) ∧
      (¬ ∃ Glim : StatePair inst → Fin inst.nZ → StatePair inst → ℝ,
        ConvergesProd inst seq Glim))

theorem checkedMainDisproof : mainDisproofSpec := by
  have hex3 : ∀ (γ : ℝ), 0 < γ → γ < 1 →
      ∃ (inst : FBInstance) (init : FBTable inst) (seq : ℕ → FBTable inst),
        inst.γ = γ ∧
        Admissible inst init ∧
        seq 0 = init ∧
        AllowedSeq inst seq ∧
        (∀ tb : FBTable inst, Admissible inst tb → tb ∉ RefitOp inst tb) ∧
        (∀ k : ℕ, RefitOp inst (seq k) = {seq (k + 1)}) ∧
        (¬ ∃ lim : FBTable inst, ConvergesTable inst seq lim) ∧
        (¬ ∃ Glim : StatePair inst → Fin inst.nZ → StatePair inst → ℝ,
          ConvergesProd inst seq Glim) := by
    intro γ hγ_pos hγ_lt
    let task : Fin 1 → (Fin 2 → ℝ) := fun _ => ![1, 0]
    have htask : Function.Injective task := fun a b _ => Subsingleton.elim a b
    let q : Fin 1 → ℝ := fun _ => 1
    have hq_pos : ∀ z : Fin 1, 0 < q z := fun _ => by norm_num [q]
    have hq_sum : ∑ z : Fin 1, q z = 1 := by simp [q]
    let inst := threeCycleInstance γ hγ_pos hγ_lt 1 (by decide) task htask q hq_pos hq_sum
    let seq := threeCycleSeq γ hγ_pos hγ_lt 1 (by decide) task htask q hq_pos hq_sum
    have hnonconv := threeCycleSeq_nonconvergent γ hγ_pos hγ_lt 1 (by decide) task htask q hq_pos hq_sum
    exact ⟨inst, seq 0, seq, rfl,
      threeCycleSeq_admissible γ hγ_pos hγ_lt 1 (by decide) task htask q hq_pos hq_sum 0,
      rfl,
      threeCycleSeq_allowed γ hγ_pos hγ_lt 1 (by decide) task htask q hq_pos hq_sum,
      threeCycle_no_fixed_point γ hγ_pos hγ_lt 1 (by decide) task htask q hq_pos hq_sum,
      threeCycleSeq_refitOp_singleton γ hγ_pos hγ_lt 1 (by decide) task htask q hq_pos hq_sum,
      hnonconv.1,
      hnonconv.2⟩
  have hex4 : ∀ (γ : ℝ), 0 < γ → γ < 1 →
      ∃ (inst : FBInstance) (init : FBTable inst) (seq : ℕ → FBTable inst),
        inst.γ = γ ∧
        inst.nS = 4 ∧
        inst.nA = 2 ∧
        inst.r = 2 ∧
        Submodule.span ℝ (Set.range inst.task) = ⊤ ∧
        Admissible inst init ∧
        seq 0 = init ∧
        AllowedSeq inst seq ∧
        (∀ k : ℕ, RefitOp inst (seq k) = {seq (k + 1)}) ∧
        (¬ ∃ lim : FBTable inst, ConvergesTable inst seq lim) ∧
        (¬ ∃ Glim : StatePair inst → Fin inst.nZ → StatePair inst → ℝ,
          ConvergesProd inst seq Glim) := by
    intro γ hγ_pos hγ_lt
    let inst := twoActionInstance γ hγ_pos hγ_lt
    let seq := twoActionSeq γ hγ_pos hγ_lt
    have hnonconv := twoActionSeq_nonconvergent γ hγ_pos hγ_lt
    exact ⟨inst, seq 0, seq, rfl, rfl, rfl, rfl,
      twoAction_tasks_span γ hγ_pos hγ_lt,
      twoActionSeq_admissible γ hγ_pos hγ_lt 0,
      rfl,
      twoActionSeq_allowed γ hγ_pos hγ_lt,
      twoActionSeq_refitOp_singleton γ hγ_pos hγ_lt,
      hnonconv.1,
      hnonconv.2⟩
  refine ⟨fun hU => ?_, hex3, hex4⟩
  rcases hex4 (1 / 2) (by norm_num) (by norm_num) with
    ⟨inst, init, seq, _, _, _, _, _, hAdm, h0, hAllow, _, hNoConv, _⟩
  rcases hU inst init hAdm seq h0 hAllow with ⟨lim, hConv, _⟩
  exact hNoConv ⟨lim, hConv⟩

end FrontierRL.ForwardBackward527.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.ForwardBackward527.Certificate.emptyFixedPointSpec := FrontierRL.ForwardBackward527.Certificate.checkedEmptyFixedPoint
#print axioms FrontierRL.ForwardBackward527.Certificate.checkedEmptyFixedPoint
example : FrontierRL.ForwardBackward527.Certificate.threeCycleOrbitSpec := FrontierRL.ForwardBackward527.Certificate.checkedThreeCycleOrbit
#print axioms FrontierRL.ForwardBackward527.Certificate.checkedThreeCycleOrbit
example : FrontierRL.ForwardBackward527.Certificate.multiActionDisproofSpec := FrontierRL.ForwardBackward527.Certificate.checkedMultiActionDisproof
#print axioms FrontierRL.ForwardBackward527.Certificate.checkedMultiActionDisproof
example : FrontierRL.ForwardBackward527.Certificate.mainDisproofSpec := FrontierRL.ForwardBackward527.Certificate.checkedMainDisproof
#print axioms FrontierRL.ForwardBackward527.Certificate.checkedMainDisproof

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

open scoped ENNReal MeasureTheory Topology Classical
open MeasureTheory Set Filter

namespace FrontierRL.VerifySearch564

noncomputable section

-- ============================================================================
-- Part 0: Core Model, Candidate Streams, Policies, and Execution Semantics
-- ============================================================================

-- Section 1: Environments and Candidate Stream Laws

structure Env where
  D : Measure ℝ
  h : ℝ → ℝ
  probD : IsProbabilityMeasure D
  h_mono : Monotone h
  h_mem : ∀ r, h r ∈ Set.Icc (0 : ℝ) 1
  h_pos : 0 < ∫ r, h r ∂D

attribute [instance] Env.probD

lemma Env.h_measurable (E : Env) : Measurable E.h :=
  E.h_mono.measurable

lemma Env.h_nonneg (E : Env) (r : ℝ) : 0 ≤ E.h r :=
  (E.h_mem r).1

lemma Env.h_le_one (E : Env) (r : ℝ) : E.h r ≤ 1 :=
  (E.h_mem r).2

lemma Env.one_sub_h_nonneg (E : Env) (r : ℝ) : 0 ≤ 1 - E.h r :=
  sub_nonneg.mpr (E.h_le_one r)

lemma Env.h_integrable (E : Env) : Integrable E.h E.D := by
  refine Integrable.of_bound E.h_measurable.aestronglyMeasurable 1 (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (E.h_nonneg r)]
  exact E.h_le_one r

-- Joint distribution of a single candidate (R, V) with R ~ D and P(V = true | R = r) = h(r).
def candLaw (E : Env) : Measure (ℝ × Bool) :=
  (E.D.withDensity (fun r => ENNReal.ofReal (E.h r))).map (fun r => (r, true)) +
  (E.D.withDensity (fun r => ENNReal.ofReal (1 - E.h r))).map (fun r => (r, false))

lemma measurable_pair_const (b : Bool) : Measurable (fun r : ℝ => (r, b)) :=
  measurable_id.prodMk measurable_const

lemma lintegral_candLaw (E : Env) {f : ℝ × Bool → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(candLaw E) =
      ∫⁻ r, ENNReal.ofReal (E.h r) * f (r, true) +
            ENNReal.ofReal (1 - E.h r) * f (r, false) ∂E.D := by
  have hm1 : Measurable (fun r => ENNReal.ofReal (E.h r)) :=
    ENNReal.measurable_ofReal.comp E.h_measurable
  have hm2 : Measurable (fun r => ENNReal.ofReal (1 - E.h r)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub E.h_measurable)
  have hf1 : Measurable (fun r => f (r, true)) := hf.comp (measurable_pair_const true)
  have hf2 : Measurable (fun r => f (r, false)) := hf.comp (measurable_pair_const false)
  unfold candLaw
  rw [lintegral_add_measure,
      lintegral_map hf (measurable_pair_const true),
      lintegral_map hf (measurable_pair_const false),
      lintegral_withDensity_eq_lintegral_mul _ hm1 hf1,
      lintegral_withDensity_eq_lintegral_mul _ hm2 hf2]
  simp only [Pi.mul_apply]
  rw [← lintegral_add_left (hm1.mul hf1)]

instance instIsProbabilityMeasureCandLaw (E : Env) : IsProbabilityMeasure (candLaw E) := by
  constructor
  rw [← lintegral_one, lintegral_candLaw E measurable_const]
  have h1 : (fun r => ENNReal.ofReal (E.h r) * (1 : ℝ≥0∞) +
      ENNReal.ofReal (1 - E.h r) * (1 : ℝ≥0∞)) = fun _ => (1 : ℝ≥0∞) := by
    funext r
    simp only [mul_one, ← ENNReal.ofReal_add (E.h_nonneg r) (E.one_sub_h_nonneg r)]
    norm_num
  rw [h1, lintegral_one, measure_univ]

lemma candLaw_map_fst (E : Env) : (candLaw E).map Prod.fst = E.D := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs]
  have hind : (candLaw E) (Prod.fst ⁻¹' s) =
      ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) x.1 ∂(candLaw E) := by
    calc (candLaw E) (Prod.fst ⁻¹' s)
        = ∫⁻ _ in Prod.fst ⁻¹' s, (1 : ℝ≥0∞) ∂(candLaw E) := by simp
      _ = ∫⁻ x, (Prod.fst ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) x ∂(candLaw E) := by
          rw [lintegral_indicator (measurable_fst hs)]
      _ = ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) x.1 ∂(candLaw E) := by
          refine lintegral_congr fun x => ?_
          by_cases hx : x.1 ∈ s <;> simp [hx]
  have hmeas : Measurable (fun x : ℝ × Bool => s.indicator (fun _ => (1 : ℝ≥0∞)) x.1) :=
    (measurable_const.indicator hs).comp measurable_fst
  rw [hind, lintegral_candLaw E hmeas]
  have h1 : (fun r => ENNReal.ofReal (E.h r) * s.indicator (fun _ => (1 : ℝ≥0∞)) r +
      ENNReal.ofReal (1 - E.h r) * s.indicator (fun _ => (1 : ℝ≥0∞)) r) =
      s.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext r
    by_cases hr : r ∈ s
    · simp only [indicator_of_mem hr, mul_one,
        ← ENNReal.ofReal_add (E.h_nonneg r) (E.one_sub_h_nonneg r)]
      norm_num
    · simp [indicator_of_notMem hr]
  rw [h1, lintegral_indicator hs, lintegral_one, Measure.restrict_apply_univ]

lemma integral_candLaw_of_bounded (E : Env) {f : ℝ × Bool → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    ∫ x, f x ∂(candLaw E) =
      ∫ r, (E.h r * f (r, true) + (1 - E.h r) * f (r, false)) ∂E.D := by
  have h_int_d : ∀ (w : ℝ → ℝ) (hw : Measurable w) (hw0 : ∀ r, 0 ≤ w r) (hw1 : ∀ r, w r ≤ 1)
      (b : Bool),
      Integrable f ((E.D.withDensity (fun r => ENNReal.ofReal (w r))).map (fun r => (r, b))) := by
    intro w _ _ hw1 b
    haveI : IsFiniteMeasure (E.D.withDensity (fun r => ENNReal.ofReal (w r))) := by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      calc ∫⁻ r, ENNReal.ofReal (w r) ∂E.D
          ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂E.D := lintegral_mono fun r =>
            ENNReal.ofReal_le_one.mpr (hw1 r)
        _ = 1 := by simp
        _ < ⊤ := ENNReal.one_lt_top
    haveI : IsFiniteMeasure
        ((E.D.withDensity (fun r => ENNReal.ofReal (w r))).map (fun r => (r, b))) :=
      Measure.isFiniteMeasure_map _ _
    exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hb)
  have h_eval : ∀ (w : ℝ → ℝ) (hw : Measurable w) (hw0 : ∀ r, 0 ≤ w r) (hw1 : ∀ r, w r ≤ 1)
      (b : Bool),
      ∫ x, f x ∂((E.D.withDensity (fun r => ENNReal.ofReal (w r))).map (fun r => (r, b))) =
        ∫ r, w r * f (r, b) ∂E.D := by
    intro w hw hw0 _ b
    have hmw : Measurable (fun r => ENNReal.ofReal (w r)) := ENNReal.measurable_ofReal.comp hw
    rw [integral_map (measurable_pair_const b).aemeasurable hf.aestronglyMeasurable]
    rw [integral_withDensity_eq_integral_toReal_smul hmw
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hw0 r)]
  unfold candLaw
  rw [integral_add_measure
        (h_int_d E.h E.h_measurable E.h_nonneg E.h_le_one true)
        (h_int_d (fun r => 1 - E.h r) (measurable_const.sub E.h_measurable)
          E.one_sub_h_nonneg (fun r => by linarith [E.h_nonneg r]) false),
      h_eval E.h E.h_measurable E.h_nonneg E.h_le_one true,
      h_eval (fun r => 1 - E.h r) (measurable_const.sub E.h_measurable)
        E.one_sub_h_nonneg (fun r => by linarith [E.h_nonneg r]) false,
      ← integral_add]
  · exact Integrable.of_bound
      (E.h_measurable.mul (hf.comp (measurable_pair_const true))).aestronglyMeasurable C
      (ae_of_all _ fun r => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (E.h_nonneg r)]
        exact (mul_le_mul_of_nonneg_right (E.h_le_one r) (norm_nonneg _)).trans
          (by simpa using hb (r, true)))
  · exact Integrable.of_bound
      ((measurable_const.sub E.h_measurable).mul
        (hf.comp (measurable_pair_const false))).aestronglyMeasurable C
      (ae_of_all _ fun r => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (E.one_sub_h_nonneg r)]
        have hle : 1 - E.h r ≤ 1 := by linarith [E.h_nonneg r]
        exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans
          (by simpa using hb (r, false)))

-- Infinite i.i.d. candidate stream law on (ℕ → ℝ × Bool).
def streamLaw (E : Env) : Measure (ℕ → ℝ × Bool) :=
  Measure.infinitePi (fun _ : ℕ => candLaw E)

instance instIsProbabilityMeasureStreamLaw (E : Env) : IsProbabilityMeasure (streamLaw E) := by
  unfold streamLaw; infer_instance

-- Bernoulli measure on Bool and infinite i.i.d. Bernoulli stream.
def bernoulli (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

lemma isProbabilityMeasure_bernoulli {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulli p) := by
  constructor
  unfold bernoulli
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
  norm_num

lemma bernoulli_singleton_true (p : ℝ) : bernoulli p {true} = ENNReal.ofReal p := by
  unfold bernoulli
  simp [Measure.dirac_apply' _ (MeasurableSet.singleton true)]

lemma bernoulli_singleton_false (p : ℝ) : bernoulli p {false} = ENNReal.ofReal (1 - p) := by
  unfold bernoulli
  simp [Measure.dirac_apply' _ (MeasurableSet.singleton false)]

def bernoulliStream (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure (ℕ → Bool) :=
  @Measure.infinitePi ℕ (fun _ => Bool) _ (fun _ => bernoulli p)
    (fun _ => isProbabilityMeasure_bernoulli hp0 hp1)

instance instIsProbabilityMeasureBernoulliStream (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliStream p hp0 hp1) := by
  haveI : ∀ _ : ℕ, IsProbabilityMeasure (bernoulli p) := fun _ =>
    isProbabilityMeasure_bernoulli hp0 hp1
  unfold bernoulliStream; infer_instance

-- Section 2: Actions, Policies, and Sequential Search Execution

inductive Action
  | gen
  | ver (i : ℕ)
  | halt
  deriving DecidableEq

instance : MeasurableSpace Action := ⊤

instance : DiscreteMeasurableSpace Action := ⟨fun _ => trivial⟩

instance : Countable Action := by
  refine Function.Injective.countable (f := fun a : Action =>
    match a with
    | .gen => (none : Option (Option ℕ))
    | .ver i => some (some i)
    | .halt => some none) ?_
  intro a b hab
  cases a <;> cases b <;> simp_all

structure Policy where
  Ω : Type
  mΩ : MeasurableSpace Ω
  μ : Measure Ω
  probΩ : IsProbabilityMeasure μ
  choose : (t : ℕ) → Ω → (Fin t → Action) → (Fin t → ℝ) → (Fin t → Bool) → Action
  choose_measurable : ∀ t,
    Measurable (fun p : Ω × (Fin t → Action) × (Fin t → ℝ) × (Fin t → Bool) =>
      choose t p.1 p.2.1 p.2.2.1 p.2.2.2)

attribute [instance] Policy.mΩ Policy.probΩ

-- Discrete execution state after t decision steps.
structure State (t : ℕ) where
  genCount : ℕ
  verCount : ℕ
  pool : Finset ℕ
  succeeded : Bool
  halted : Bool
  acts : Fin t → Action
  obsBits : Fin t → Bool
  deriving DecidableEq

instance (t : ℕ) : MeasurableSpace (State t) := ⊤

instance (t : ℕ) : DiscreteMeasurableSpace (State t) := ⟨fun _ => trivial⟩

instance (t : ℕ) : Countable (State t) := by
  let enc : State t → ℕ × ℕ × Finset ℕ × Bool × Bool × (Fin t → Action) × (Fin t → Bool) :=
    fun st => (st.genCount, st.verCount, st.pool, st.succeeded, st.halted, st.acts, st.obsBits)
  refine Function.Injective.countable (f := enc) ?_
  intro s₁ s₂ h
  cases s₁; cases s₂
  simp only [enc, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

-- Observed scores available at step t: exact scores for generated indices j < genCount, 0 otherwise.
def obsScores {t : ℕ} (st : State t) (ξ : ℕ → ℝ × Bool) : Fin t → ℝ :=
  fun j => if j.1 < st.genCount then (ξ j.1).1 else 0

def initState : State 0 where
  genCount := 0
  verCount := 0
  pool := ∅
  succeeded := false
  halted := false
  acts := Fin.elim0
  obsBits := Fin.elim0

def stepState {t : ℕ} (st : State t) (a : Action) (ξ : ℕ → ℝ × Bool) : State (t + 1) :=
  if st.succeeded || st.halted then
    { genCount := st.genCount
      verCount := st.verCount
      pool := st.pool
      succeeded := st.succeeded
      halted := st.halted
      acts := Fin.snoc st.acts Action.halt
      obsBits := Fin.snoc st.obsBits false }
  else
    match a with
    | Action.gen =>
      { genCount := st.genCount + 1
        verCount := st.verCount
        pool := insert st.genCount st.pool
        succeeded := false
        halted := false
        acts := Fin.snoc st.acts Action.gen
        obsBits := Fin.snoc st.obsBits false }
    | Action.ver i =>
      if i ∈ st.pool then
        { genCount := st.genCount
          verCount := st.verCount + 1
          pool := st.pool.erase i
          succeeded := (ξ i).2
          halted := false
          acts := Fin.snoc st.acts (Action.ver i)
          obsBits := Fin.snoc st.obsBits (ξ i).2 }
      else
        { genCount := st.genCount
          verCount := st.verCount
          pool := st.pool
          succeeded := false
          halted := true
          acts := Fin.snoc st.acts Action.halt
          obsBits := Fin.snoc st.obsBits false }
    | Action.halt =>
      { genCount := st.genCount
        verCount := st.verCount
        pool := st.pool
        succeeded := false
        halted := true
        acts := Fin.snoc st.acts Action.halt
        obsBits := Fin.snoc st.obsBits false }

def runState (π : Policy) (ω : π.Ω) (ξ : ℕ → ℝ × Bool) : (t : ℕ) → State t
  | 0 => initState
  | t + 1 =>
    let st := runState π ω ξ t
    let a := π.choose t ω st.acts (obsScores st ξ) st.obsBits
    stepState st a ξ

-- Section 3: Core Structural Invariants of runState

structure StateInv {t : ℕ} (st : State t) : Prop where
  gen_le : st.genCount ≤ t
  pool_lt : ∀ i ∈ st.pool, i < st.genCount
  card_add_ver : st.pool.card + st.verCount = st.genCount

lemma initState_inv : StateInv initState where
  gen_le := le_rfl
  pool_lt := by simp [initState]
  card_add_ver := by simp [initState]

lemma stepState_inv {t : ℕ} {st : State t} (h : StateInv st) (a : Action) (ξ : ℕ → ℝ × Bool) :
    StateInv (stepState st a ξ) := by
  unfold stepState
  split_ifs with hstop
  · exact ⟨h.gen_le.trans (Nat.le_succ t), h.pool_lt, h.card_add_ver⟩
  · cases a with
    | gen =>
      dsimp only
      have hnotmem : st.genCount ∉ st.pool := fun hm => (h.pool_lt _ hm).ne rfl
      refine ⟨Nat.succ_le_succ h.gen_le, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact Nat.lt_succ_self _
        · exact (h.pool_lt i hi').trans (Nat.lt_succ_self _)
      · dsimp only
        rw [Finset.card_insert_of_notMem hnotmem]
        have := h.card_add_ver; omega
    | ver i =>
      dsimp only
      split_ifs with hi
      · refine ⟨h.gen_le.trans (Nat.le_succ t), ?_, ?_⟩
        · intro j hj
          exact h.pool_lt j (Finset.mem_of_mem_erase hj)
        · dsimp only
          have hcard := Finset.card_erase_add_one hi
          have := h.card_add_ver; omega
      · exact ⟨h.gen_le.trans (Nat.le_succ t), h.pool_lt, h.card_add_ver⟩
    | halt =>
      dsimp only
      exact ⟨h.gen_le.trans (Nat.le_succ t), h.pool_lt, h.card_add_ver⟩

lemma runState_inv (π : Policy) (ω : π.Ω) (ξ : ℕ → ℝ × Bool) (t : ℕ) :
    StateInv (runState π ω ξ t) := by
  induction t with
  | zero => exact initState_inv
  | succ t ih => exact stepState_inv ih _ _

lemma runState_genCount_le (π : Policy) (ω : π.Ω) (ξ : ℕ → ℝ × Bool) (t : ℕ) :
    (runState π ω ξ t).genCount ≤ t :=
  (runState_inv π ω ξ t).gen_le

lemma runState_pool_lt (π : Policy) (ω : π.Ω) (ξ : ℕ → ℝ × Bool) (t : ℕ)
    {i : ℕ} (hi : i ∈ (runState π ω ξ t).pool) : i < (runState π ω ξ t).genCount :=
  (runState_inv π ω ξ t).pool_lt i hi

lemma runState_verCount_le_genCount (π : Policy) (ω : π.Ω) (ξ : ℕ → ℝ × Bool) (t : ℕ) :
    (runState π ω ξ t).verCount ≤ (runState π ω ξ t).genCount := by
  have := (runState_inv π ω ξ t).card_add_ver
  omega

lemma runState_verCount_le (π : Policy) (ω : π.Ω) (ξ : ℕ → ℝ × Bool) (t : ℕ) :
    (runState π ω ξ t).verCount ≤ t :=
  (runState_verCount_le_genCount π ω ξ t).trans (runState_genCount_le π ω ξ t)

lemma stepState_genCount_mono {t : ℕ} (st : State t) (a : Action) (ξ : ℕ → ℝ × Bool) :
    st.genCount ≤ (stepState st a ξ).genCount := by
  unfold stepState
  split_ifs with hstop
  · exact le_rfl
  · cases a with
    | gen => exact Nat.le_succ _
    | ver i => dsimp only; split_ifs <;> exact le_rfl
    | halt => exact le_rfl

lemma stepState_verCount_mono {t : ℕ} (st : State t) (a : Action) (ξ : ℕ → ℝ × Bool) :
    st.verCount ≤ (stepState st a ξ).verCount := by
  unfold stepState
  split_ifs with hstop
  · exact le_rfl
  · cases a with
    | gen => exact le_rfl
    | ver i => dsimp only; split_ifs <;> dsimp only <;> omega
    | halt => exact le_rfl

lemma stepState_succeeded_mono {t : ℕ} (st : State t) (a : Action) (ξ : ℕ → ℝ × Bool)
    (hs : st.succeeded = true) : (stepState st a ξ).succeeded = true := by
  unfold stepState
  simp [hs]

lemma stepState_of_succeeded {t : ℕ} (st : State t) (a : Action) (ξ : ℕ → ℝ × Bool)
    (hs : st.succeeded = true) :
    (stepState st a ξ).genCount = st.genCount ∧
    (stepState st a ξ).verCount = st.verCount ∧
    (stepState st a ξ).succeeded = true := by
  unfold stepState
  simp [hs]

lemma runState_genCount_mono (π : Policy) (ω : π.Ω) (ξ : ℕ → ℝ × Bool) :
    Monotone (fun t => (runState π ω ξ t).genCount) :=
  monotone_nat_of_le_succ fun _ => stepState_genCount_mono _ _ _

lemma runState_verCount_mono (π : Policy) (ω : π.Ω) (ξ : ℕ → ℝ × Bool) :
    Monotone (fun t => (runState π ω ξ t).verCount) :=
  monotone_nat_of_le_succ fun _ => stepState_verCount_mono _ _ _

lemma runState_succeeded_mono (π : Policy) (ω : π.Ω) (ξ : ℕ → ℝ × Bool)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (hs : (runState π ω ξ t₁).succeeded = true) :
    (runState π ω ξ t₂).succeeded = true := by
  induction hle with
  | refl => exact hs
  | step _ ih => exact stepState_succeeded_mono _ _ _ ih

lemma runState_counts_stable_of_succeeded (π : Policy) (ω : π.Ω) (ξ : ℕ → ℝ × Bool)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (hs : (runState π ω ξ t₁).succeeded = true) :
    (runState π ω ξ t₂).genCount = (runState π ω ξ t₁).genCount ∧
    (runState π ω ξ t₂).verCount = (runState π ω ξ t₁).verCount := by
  induction hle with
  | refl => exact ⟨rfl, rfl⟩
  | @step m hm ih =>
    have hsm : (runState π ω ξ m).succeeded = true := runState_succeeded_mono π ω ξ hm hs
    have hst := stepState_of_succeeded (runState π ω ξ m)
      (π.choose m ω (runState π ω ξ m).acts (obsScores (runState π ω ξ m) ξ)
        (runState π ω ξ m).obsBits) ξ hsm
    exact ⟨hst.1.trans ih.1, hst.2.1.trans ih.2⟩

-- Section 4: Data-Dependence (Causal Independence) Lemmas

-- Lemma A: If genCount ≤ n at step t, runState depends only on ξ 0, ..., ξ (n - 1).
lemma runState_eq_of_genCount_le (π : Policy) (ω : π.Ω) {ξ ξ' : ℕ → ℝ × Bool}
    {n t : ℕ} (hgen : (runState π ω ξ t).genCount ≤ n)
    (hagree : ∀ j < n, ξ j = ξ' j) :
    runState π ω ξ t = runState π ω ξ' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev_le : (runState π ω ξ t).genCount ≤ n :=
      (stepState_genCount_mono _ _ _).trans hgen
    have hprev : runState π ω ξ t = runState π ω ξ' t := ih hprev_le
    dsimp only [runState]
    rw [← hprev]
    set st := runState π ω ξ t
    have hscores : obsScores st ξ = obsScores st ξ' := by
      funext j
      unfold obsScores
      split_ifs with hj
      · rw [hagree j.1 (hj.trans_le hprev_le)]
      · rfl
    rw [hscores]
    set a := π.choose t ω st.acts (obsScores st ξ') st.obsBits
    unfold stepState
    split_ifs with hstop
    · rfl
    · cases a with
      | gen => rfl
      | ver i =>
        dsimp only
        split_ifs with hi
        · have hilt : i < n := (runState_pool_lt π ω ξ t hi).trans_le hprev_le
          rw [hagree i hilt]
        · rfl
      | halt => rfl

-- Corollary: runState at step t depends only on ξ 0, ..., ξ (t - 1).
lemma runState_eq_of_prefix (π : Policy) (ω : π.Ω) {ξ ξ' : ℕ → ℝ × Bool} {t : ℕ}
    (hagree : ∀ j < t, ξ j = ξ' j) :
    runState π ω ξ t = runState π ω ξ' t :=
  runState_eq_of_genCount_le π ω (runState_genCount_le π ω ξ t) hagree

-- Lemma B: Unverified-bit invariance.
-- If i is still in pool or not yet generated at step t, flipping (ξ i).2 does not change runState t.
def unverified {t : ℕ} (st : State t) (i : ℕ) : Prop :=
  i ∈ st.pool ∨ st.genCount ≤ i

lemma unverified_of_stepState {t : ℕ} {st : State t} (hinv : StateInv st)
    (a : Action) (ξ : ℕ → ℝ × Bool) {i : ℕ}
    (hu : unverified (stepState st a ξ) i) :
    unverified st i ∧ ¬(¬(st.succeeded || st.halted) ∧ a = Action.ver i ∧ i ∈ st.pool) := by
  unfold unverified at hu ⊢
  unfold stepState at hu
  split_ifs at hu with hstop
  · exact ⟨hu, by simp [hstop]⟩
  · cases a with
    | gen =>
      dsimp only at hu
      refine ⟨?_, by simp⟩
      rcases hu with hmem | hge
      · rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact Or.inr le_rfl
        · exact Or.inl hmem'
      · exact Or.inr (Nat.le_of_succ_le hge)
    | ver j =>
      dsimp only at hu
      split_ifs at hu with hj
      · by_cases hji : j = i
        · subst hji
          rcases hu with hmem | hge
          · exact absurd hmem (Finset.notMem_erase j st.pool)
          · exact absurd (hinv.pool_lt j hj) (not_lt.mpr hge)
        · refine ⟨?_, by simp [hji]⟩
          rcases hu with hmem | hge
          · exact Or.inl (Finset.mem_of_mem_erase hmem)
          · exact Or.inr hge
      · exact ⟨hu, by intro ⟨_, heq, hi⟩; cases heq; exact hj hi⟩
    | halt =>
      dsimp only at hu
      exact ⟨hu, by simp⟩

lemma runState_eq_of_unverified (π : Policy) (ω : π.Ω) {ξ ξ' : ℕ → ℝ × Bool}
    {i t : ℕ} (hother : ∀ j, j ≠ i → ξ j = ξ' j) (hscore : (ξ i).1 = (ξ' i).1)
    (hu : unverified (runState π ω ξ t) i) :
    runState π ω ξ t = runState π ω ξ' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hstep := unverified_of_stepState (runState_inv π ω ξ t)
      (π.choose t ω (runState π ω ξ t).acts (obsScores (runState π ω ξ t) ξ)
        (runState π ω ξ t).obsBits) ξ hu
    have hprev : runState π ω ξ t = runState π ω ξ' t := ih hstep.1
    dsimp only [runState]
    rw [← hprev]
    set st := runState π ω ξ t
    have hscores : obsScores st ξ = obsScores st ξ' := by
      funext j
      unfold obsScores
      split_ifs with hj
      · by_cases hji : j.1 = i
        · rw [hji, hscore]
        · rw [hother j.1 hji]
      · rfl
    rw [hscores]
    set a := π.choose t ω st.acts (obsScores st ξ') st.obsBits
    have hnotveri : ¬(¬(st.succeeded || st.halted) ∧ a = Action.ver i ∧ i ∈ st.pool) := by
      have := hstep.2
      rwa [hscores] at this
    unfold stepState
    split_ifs with hstop
    · rfl
    · cases ha : a with
      | gen => rfl
      | ver j =>
        dsimp only
        split_ifs with hj
        · have hji : j ≠ i := by
            intro heq
            subst heq
            exact hnotveri ⟨hstop, ha, hj⟩
          rw [hother j hji]
        · rfl
      | halt => rfl

-- Section 5: Measurability of runState, Costs, and Expected Cost

lemma measurable_obsScores {t : ℕ} (st : State t) :
    Measurable (fun ξ : ℕ → ℝ × Bool => obsScores st ξ) := by
  refine measurable_pi_lambda _ fun j => ?_
  unfold obsScores
  split_ifs
  · exact measurable_fst.comp (measurable_pi_apply j.1)
  · exact measurable_const

lemma measurable_stepState {t : ℕ} (st : State t) :
    Measurable (fun p : Action × (ℕ → ℝ × Bool) => stepState st p.1 p.2) := by
  refine measurable_from_prod_countable_right fun a => ?_
  unfold stepState
  split_ifs
  · exact measurable_const
  · cases a with
    | gen => exact measurable_const
    | ver i =>
      dsimp only
      split_ifs
      · have hbit : Measurable (fun ξ : ℕ → ℝ × Bool => (ξ i).2) :=
          measurable_snd.comp (measurable_pi_apply i)
        have hmk : Measurable (fun b : Bool =>
            ({ genCount := st.genCount
               verCount := st.verCount + 1
               pool := st.pool.erase i
               succeeded := b
               halted := false
               acts := Fin.snoc st.acts (Action.ver i)
               obsBits := Fin.snoc st.obsBits b } : State (t + 1))) :=
          measurable_of_countable _
        exact hmk.comp hbit
      · exact measurable_const
    | halt => exact measurable_const

lemma measurable_runState (π : Policy) (t : ℕ) :
    Measurable (fun p : π.Ω × (ℕ → ℝ × Bool) => runState π p.1 p.2 t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hstep_of : ∀ st : State t,
        Measurable (fun p : π.Ω × (ℕ → ℝ × Bool) =>
          stepState st (π.choose t p.1 st.acts (obsScores st p.2) st.obsBits) p.2) := by
      intro st
      have harg : Measurable (fun p : π.Ω × (ℕ → ℝ × Bool) =>
          (p.1, st.acts, obsScores st p.2, st.obsBits)) :=
        measurable_fst.prodMk
          (measurable_const.prodMk (((measurable_obsScores st).comp measurable_snd).prodMk
            measurable_const))
      have hact : Measurable (fun p : π.Ω × (ℕ → ℝ × Bool) =>
          π.choose t p.1 st.acts (obsScores st p.2) st.obsBits) :=
        (π.choose_measurable t).comp harg
      exact (measurable_stepState st).comp (hact.prodMk measurable_snd)
    have hpair : Measurable (fun p : State t × (π.Ω × (ℕ → ℝ × Bool)) =>
        stepState p.1 (π.choose t p.2.1 p.1.acts (obsScores p.1 p.2.2) p.1.obsBits) p.2.2) :=
      measurable_from_prod_countable_right hstep_of
    exact hpair.comp (ih.prodMk measurable_id)

lemma measurable_runState_snd (π : Policy) (ω : π.Ω) (t : ℕ) :
    Measurable (fun ξ : ℕ → ℝ × Bool => runState π ω ξ t) :=
  (measurable_runState π t).comp (measurable_const.prodMk measurable_id)

-- Cumulative cost paid in the first t steps.
def cumCost (g v : ℝ) (π : Policy) (ω : π.Ω) (ξ : ℕ → ℝ × Bool) (t : ℕ) : ℝ :=
  g * ((runState π ω ξ t).genCount : ℝ) + v * ((runState π ω ξ t).verCount : ℝ)

lemma cumCost_nonneg {g v : ℝ} (hg : 0 ≤ g) (hv : 0 ≤ v) (π : Policy) (ω : π.Ω)
    (ξ : ℕ → ℝ × Bool) (t : ℕ) : 0 ≤ cumCost g v π ω ξ t := by
  unfold cumCost; positivity

lemma cumCost_mono {g v : ℝ} (hg : 0 ≤ g) (hv : 0 ≤ v) (π : Policy) (ω : π.Ω)
    (ξ : ℕ → ℝ × Bool) : Monotone (cumCost g v π ω ξ) := by
  intro t₁ t₂ hle
  unfold cumCost
  have h1 : ((runState π ω ξ t₁).genCount : ℝ) ≤ (runState π ω ξ t₂).genCount :=
    Nat.cast_le.mpr (runState_genCount_mono π ω ξ hle)
  have h2 : ((runState π ω ξ t₁).verCount : ℝ) ≤ (runState π ω ξ t₂).verCount :=
    Nat.cast_le.mpr (runState_verCount_mono π ω ξ hle)
  nlinarith

-- Event that the search eventually finds a verified positive.
def succeededEver (π : Policy) (ω : π.Ω) (ξ : ℕ → ℝ × Bool) : Prop :=
  ∃ t : ℕ, (runState π ω ξ t).succeeded = true

lemma measurableSet_succeededAt (π : Policy) (t : ℕ) :
    MeasurableSet {p : π.Ω × (ℕ → ℝ × Bool) | (runState π p.1 p.2 t).succeeded = true} :=
  ((measurable_of_countable (fun st : State t => st.succeeded)).comp (measurable_runState π t))
    (MeasurableSet.singleton true)

lemma measurableSet_succeededEver (π : Policy) :
    MeasurableSet {p : π.Ω × (ℕ → ℝ × Bool) | succeededEver π p.1 p.2} := by
  have heq : {p : π.Ω × (ℕ → ℝ × Bool) | succeededEver π p.1 p.2} =
      ⋃ t : ℕ, {p | (runState π p.1 p.2 t).succeeded = true} := by
    ext p; simp [succeededEver]
  rw [heq]
  exact MeasurableSet.iUnion (measurableSet_succeededAt π)

-- Total spending J (in ℝ≥0∞): finite terminal cost if search succeeds, ⊤ otherwise.
def totalCost (g v : ℝ) (π : Policy) (ω : π.Ω) (ξ : ℕ → ℝ × Bool) : ℝ≥0∞ :=
  if succeededEver π ω ξ then
    ⨆ t : ℕ, ENNReal.ofReal (cumCost g v π ω ξ t)
  else
    ⊤

lemma measurable_cumCost (g v : ℝ) (π : Policy) (t : ℕ) :
    Measurable (fun p : π.Ω × (ℕ → ℝ × Bool) => cumCost g v π p.1 p.2 t) := by
  unfold cumCost
  exact (measurable_of_countable (fun st : State t =>
    g * (st.genCount : ℝ) + v * (st.verCount : ℝ))).comp (measurable_runState π t)

lemma measurable_totalCost (g v : ℝ) (π : Policy) :
    Measurable (fun p : π.Ω × (ℕ → ℝ × Bool) => totalCost g v π p.1 p.2) := by
  unfold totalCost
  refine Measurable.ite (measurableSet_succeededEver π) ?_ measurable_const
  exact Measurable.iSup fun t => ENNReal.measurable_ofReal.comp (measurable_cumCost g v π t)

lemma cumCost_le_totalCost (g v : ℝ) (π : Policy) (ω : π.Ω) (ξ : ℕ → ℝ × Bool) (t : ℕ) :
    ENNReal.ofReal (cumCost g v π ω ξ t) ≤ totalCost g v π ω ξ := by
  unfold totalCost
  split_ifs
  · exact le_iSup (fun s => ENNReal.ofReal (cumCost g v π ω ξ s)) t
  · exact le_top

lemma totalCost_eq_of_succeededAt {g v : ℝ} (hg : 0 ≤ g) (hv : 0 ≤ v)
    (π : Policy) (ω : π.Ω) (ξ : ℕ → ℝ × Bool) {T : ℕ}
    (hT : (runState π ω ξ T).succeeded = true) :
    totalCost g v π ω ξ = ENNReal.ofReal (cumCost g v π ω ξ T) := by
  have hs : succeededEver π ω ξ := ⟨T, hT⟩
  unfold totalCost
  rw [if_pos hs]
  refine le_antisymm (iSup_le fun t => ?_) (le_iSup (fun s => ENNReal.ofReal (cumCost g v π ω ξ s)) T)
  rcases le_total t T with hle | hge
  · exact ENNReal.ofReal_le_ofReal (cumCost_mono hg hv π ω ξ hle)
  · have hst := runState_counts_stable_of_succeeded π ω ξ hge hT
    unfold cumCost
    rw [hst.1, hst.2]

-- Joint probability measure over policy randomness and candidate stream.
def jointLaw (π : Policy) (E : Env) : Measure (π.Ω × (ℕ → ℝ × Bool)) :=
  π.μ.prod (streamLaw E)

instance instIsProbabilityMeasureJointLaw (π : Policy) (E : Env) :
    IsProbabilityMeasure (jointLaw π E) := by
  unfold jointLaw; infer_instance

-- Expected cost E_{D, h, π}[J(π)] ∈ ℝ≥0∞.
def expectedCost (g v : ℝ) (E : Env) (π : Policy) : ℝ≥0∞ :=
  ∫⁻ p, totalCost g v π p.1 p.2 ∂(jointLaw π E)

-- Distribution-aware optimal expected cost J★(D, h; g, v) = inf_π E[J(π)].
def JStarInf (g v : ℝ) (E : Env) : ℝ≥0∞ :=
  ⨅ π : Policy, expectedCost g v E π

-- Price-dependent and universal competitive ratios.
def competitiveRatio (g v : ℝ) (π : Policy) : ℝ≥0∞ :=
  ⨆ E : Env, expectedCost g v E π / JStarInf g v E

def optimalPriceRatio (g v : ℝ) : ℝ≥0∞ :=
  ⨅ π : Policy, competitiveRatio g v π

def universalRatio : ℝ≥0∞ :=
  ⨅ A : ((g v : ℝ) → 0 < g → 0 < v → Policy),
    ⨆ (g : {x : ℝ // 0 < x}), ⨆ (v : {x : ℝ // 0 < x}),
      competitiveRatio g.1 v.1 (A g.1 v.1 g.2 v.2)

-- ============================================================================
-- Part I: Informed Benchmark Characterization (Proposition 1)
-- ============================================================================

-- Section 1: Existence, Uniqueness, and Positivity of tauStar

def psi (g v : ℝ) (E : Env) (τ : ℝ) : ℝ :=
  v * (∫ r, max (E.h r - τ) 0 ∂E.D) - g * τ

lemma integrable_max_h_sub (E : Env) (τ : ℝ) :
    Integrable (fun r => max (E.h r - τ) 0) E.D := by
  have hm : Measurable (fun r => max (E.h r - τ) 0) :=
    (E.h_measurable.sub measurable_const).max measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable (1 + |τ|) (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [E.h_le_one r, neg_abs_le τ]) (by positivity)

lemma abs_max_sub_max_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_le]
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · simp only [max_eq_right ha, max_eq_left hb]
    constructor
    · linarith [neg_abs_le (a - b), le_abs_self (a - b)]
    · linarith [abs_nonneg (a - b)]
  · simp only [max_eq_left ha, max_eq_right hb]
    constructor
    · linarith [abs_nonneg (a - b)]
    · linarith [le_abs_self (a - b)]
  · simp only [max_eq_left ha, max_eq_left hb]
    exact ⟨neg_abs_le _, le_abs_self _⟩

lemma continuous_psi (g v : ℝ) (E : Env) : Continuous (psi g v E) := by
  rw [Metric.continuous_iff]
  intro τ ε hε
  refine ⟨ε / (|v| + |g| + 1), div_pos hε (by positivity), fun τ' hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hint_diff : |∫ r, max (E.h r - τ') 0 ∂E.D - ∫ r, max (E.h r - τ) 0 ∂E.D| ≤ |τ' - τ| := by
    rw [← integral_sub (integrable_max_h_sub E τ') (integrable_max_h_sub E τ)]
    calc |∫ r, (max (E.h r - τ') 0 - max (E.h r - τ) 0) ∂E.D|
        ≤ ∫ r, |max (E.h r - τ') 0 - max (E.h r - τ) 0| ∂E.D := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun r => max (E.h r - τ') 0 - max (E.h r - τ) 0)
      _ ≤ ∫ _, |τ' - τ| ∂E.D := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            (integrable_const _) (ae_of_all _ fun r => ?_)
          have h1 := abs_max_sub_max_le (E.h r - τ') (E.h r - τ)
          have h2 : (E.h r - τ') - (E.h r - τ) = -(τ' - τ) := by ring
          rw [h2, abs_neg] at h1
          exact h1
      _ = |τ' - τ| := by simp
  have hpsi_diff : |psi g v E τ' - psi g v E τ| ≤ (|v| + |g|) * |τ' - τ| := by
    have heq : psi g v E τ' - psi g v E τ =
        v * (∫ r, max (E.h r - τ') 0 ∂E.D - ∫ r, max (E.h r - τ) 0 ∂E.D) - g * (τ' - τ) := by
      unfold psi; ring
    rw [heq]
    calc |v * (∫ r, max (E.h r - τ') 0 ∂E.D - ∫ r, max (E.h r - τ) 0 ∂E.D) - g * (τ' - τ)|
        ≤ |v * (∫ r, max (E.h r - τ') 0 ∂E.D - ∫ r, max (E.h r - τ) 0 ∂E.D)| + |g * (τ' - τ)| :=
          abs_sub _ _
      _ = |v| * |∫ r, max (E.h r - τ') 0 ∂E.D - ∫ r, max (E.h r - τ) 0 ∂E.D| + |g| * |τ' - τ| := by
          rw [abs_mul, abs_mul]
      _ ≤ |v| * |τ' - τ| + |g| * |τ' - τ| := by
          gcongr
      _ = (|v| + |g|) * |τ' - τ| := by ring
  have hpos : 0 < |v| + |g| + 1 := by positivity
  calc |psi g v E τ' - psi g v E τ|
      ≤ (|v| + |g|) * |τ' - τ| := hpsi_diff
    _ ≤ (|v| + |g| + 1) * |τ' - τ| := by nlinarith [abs_nonneg (τ' - τ)]
    _ < (|v| + |g| + 1) * (ε / (|v| + |g| + 1)) := by exact mul_lt_mul_of_pos_left hdist hpos
    _ = ε := mul_div_cancel₀ ε hpos.ne'

lemma strictAnti_psi {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (E : Env) : StrictAnti (psi g v E) := by
  intro τ₁ τ₂ hlt
  unfold psi
  have hle : ∫ r, max (E.h r - τ₂) 0 ∂E.D ≤ ∫ r, max (E.h r - τ₁) 0 ∂E.D := by
    refine integral_mono (integrable_max_h_sub E τ₂) (integrable_max_h_sub E τ₁) fun r => ?_
    exact max_le_max_right 0 (by linarith)
  nlinarith

lemma psi_zero (g v : ℝ) (E : Env) : psi g v E 0 = v * ∫ r, E.h r ∂E.D := by
  unfold psi
  simp only [sub_zero, mul_zero]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  exact max_eq_left (E.h_nonneg r)

lemma psi_one (g v : ℝ) (E : Env) : psi g v E 1 = -g := by
  unfold psi
  have h0 : ∫ r, max (E.h r - 1) 0 ∂E.D = 0 := by
    have hfn : (fun r => max (E.h r - 1) 0) = fun _ => (0 : ℝ) := by
      funext r; exact max_eq_right (by linarith [E.h_le_one r])
    rw [hfn, integral_zero]
  rw [h0]; ring

lemma existsUnique_tauStar {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (E : Env) :
    ∃! τ : ℝ, psi g v E τ = 0 := by
  have h0 : 0 < psi g v E 0 := by rw [psi_zero]; exact mul_pos hv E.h_pos
  have h1 : psi g v E 1 < 0 := by rw [psi_one]; linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (psi g v E 1) (psi g v E 0) := ⟨h1.le, h0.le⟩
  have hcont : ContinuousOn (psi g v E) (Set.Icc 0 1) := (continuous_psi g v E).continuousOn
  obtain ⟨τ, _, hτ⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  exact ⟨τ, hτ, fun τ' hτ' => (strictAnti_psi hg hv E).injective (hτ'.trans hτ.symm)⟩

def tauStar (g v : ℝ) (hg : 0 < g) (hv : 0 < v) (E : Env) : ℝ :=
  Classical.choose (existsUnique_tauStar hg hv E)

lemma psi_tauStar {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (E : Env) :
    psi g v E (tauStar g v hg hv E) = 0 :=
  (Classical.choose_spec (existsUnique_tauStar hg hv E)).1

lemma tauStar_unique {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (E : Env) {τ : ℝ}
    (hτ : psi g v E τ = 0) : τ = tauStar g v hg hv E :=
  (Classical.choose_spec (existsUnique_tauStar hg hv E)).2 τ hτ

lemma tauStar_eq {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (E : Env) :
    v * ∫ r, max (E.h r - tauStar g v hg hv E) 0 ∂E.D = g * tauStar g v hg hv E := by
  have h := psi_tauStar hg hv E
  unfold psi at h
  linarith

lemma tauStar_pos {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (E : Env) :
    0 < tauStar g v hg hv E := by
  have h0 : psi g v E (tauStar g v hg hv E) < psi g v E 0 := by
    rw [psi_tauStar, psi_zero]
    exact mul_pos hv E.h_pos
  by_contra hle
  push_neg at hle
  exact (not_lt_of_ge ((strictAnti_psi hg hv E).antitone hle)) h0

lemma tauStar_lt_one {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (E : Env) :
    tauStar g v hg hv E < 1 := by
  have h1 : psi g v E 1 < psi g v E (tauStar g v hg hv E) := by
    rw [psi_tauStar, psi_one]; linarith
  by_contra hge
  push_neg at hge
  exact (not_lt_of_ge ((strictAnti_psi hg hv E).antitone hge)) h1

lemma tauStar_tail_meas_pos {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (E : Env) :
    0 < E.D {r | tauStar g v hg hv E < E.h r} := by
  by_contra hzero
  push_neg at hzero
  have hD0 : E.D {r | tauStar g v hg hv E < E.h r} = 0 := le_antisymm hzero (zero_le _)
  have hae : (fun r => max (E.h r - tauStar g v hg hv E) 0) =ᵐ[E.D] fun _ => (0 : ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun r hr => ?_) hD0
    simp only [Set.mem_setOf_eq] at hr ⊢
    by_contra hle
    push_neg at hle
    exact hr (max_eq_right (by linarith))
  have hint0 : ∫ r, max (E.h r - tauStar g v hg hv E) 0 ∂E.D = 0 := by
    rw [integral_congr_ae hae, integral_zero]
  have heq := tauStar_eq hg hv E
  rw [hint0, mul_zero] at heq
  have hpos := mul_pos hg (tauStar_pos hg hv E)
  linarith

lemma tauStar_tail_pos {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (E : Env) :
    0 < (E.D {r | tauStar g v hg hv E < E.h r}).toReal :=
  ENNReal.toReal_pos (tauStar_tail_meas_pos hg hv E).ne' (measure_ne_top _ _)

-- Section 2: Finite-Prefix Reduction and Single-Coordinate Fubini on streamLaw

def extendFin (n : ℕ) (y : Fin n → ℝ × Bool) : ℕ → ℝ × Bool :=
  fun j => if h : j < n then y ⟨j, h⟩ else (0, false)

lemma measurable_extendFin (n : ℕ) : Measurable (extendFin n) := by
  refine measurable_pi_lambda _ fun j => ?_
  unfold extendFin
  split_ifs with h
  · exact measurable_pi_apply (⟨j, h⟩ : Fin n)
  · exact measurable_const

lemma streamLaw_map_restrictFin (E : Env) (n : ℕ) :
    (streamLaw E).map (fun ξ : ℕ → ℝ × Bool => fun j : Fin n => ξ j.1) =
      Measure.pi (fun _ : Fin n => candLaw E) := by
  have hmeas : Measurable (fun ξ : ℕ → ℝ × Bool => fun j : Fin n => ξ j.1) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply j.1
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set (ℝ × Bool) := fun k => if h : k < n then s ⟨k, h⟩ else Set.univ
  have hpre : (fun ξ : ℕ → ℝ × Bool => fun j : Fin n => ξ j.1) ⁻¹' Set.univ.pi s =
      Set.pi (Finset.range n : Set ℕ) t := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Finset.mem_coe,
      Finset.mem_range, t]
    constructor
    · intro h k hk; simp only [dif_pos hk]; exact h ⟨k, hk⟩
    · intro h j; simpa only [dif_pos j.2] using h j.1 j.2
  rw [hpre]
  unfold streamLaw
  rw [Measure.infinitePi_pi _ (fun k hk => by
    simp only [t, Finset.mem_range.mp hk, dif_pos]
    exact hs ⟨k, Finset.mem_range.mp hk⟩)]
  rw [← Fin.prod_univ_eq_prod_range (fun k => candLaw E (t k)) n]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [t, j.2]

lemma integral_streamLaw_of_depends_prefix (E : Env) (n : ℕ) {F : (ℕ → ℝ × Bool) → ℝ}
    (hF_meas : Measurable F)
    (hF_dep : ∀ ξ ξ', (∀ j < n, ξ j = ξ' j) → F ξ = F ξ') :
    ∫ ξ, F ξ ∂(streamLaw E) =
      ∫ y : Fin n → ℝ × Bool, F (extendFin n y) ∂(Measure.pi (fun _ : Fin n => candLaw E)) := by
  have hmeas_res : Measurable (fun ξ : ℕ → ℝ × Bool => fun j : Fin n => ξ j.1) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply j.1
  have hcomp : (fun ξ => F (extendFin n (fun j : Fin n => ξ j.1))) = F := by
    funext ξ
    refine hF_dep _ _ fun j hj => ?_
    simp [extendFin, hj]
  rw [← streamLaw_map_restrictFin E n,
      integral_map (f := fun y => F (extendFin n y))
        hmeas_res.aemeasurable (hF_meas.comp (measurable_extendFin n)).aestronglyMeasurable,
      hcomp]

lemma lintegral_streamLaw_of_depends_prefix (E : Env) (n : ℕ) {F : (ℕ → ℝ × Bool) → ℝ≥0∞}
    (hF_meas : Measurable F)
    (hF_dep : ∀ ξ ξ', (∀ j < n, ξ j = ξ' j) → F ξ = F ξ') :
    ∫⁻ ξ, F ξ ∂(streamLaw E) =
      ∫⁻ y : Fin n → ℝ × Bool, F (extendFin n y) ∂(Measure.pi (fun _ : Fin n => candLaw E)) := by
  have hmeas_res : Measurable (fun ξ : ℕ → ℝ × Bool => fun j : Fin n => ξ j.1) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply j.1
  have hcomp : (fun ξ => F (extendFin n (fun j : Fin n => ξ j.1))) = F := by
    funext ξ
    refine hF_dep _ _ fun j hj => ?_
    simp [extendFin, hj]
  rw [← streamLaw_map_restrictFin E n,
      lintegral_map (f := fun y => F (extendFin n y))
        (hF_meas.comp (measurable_extendFin n)) hmeas_res,
      hcomp]

lemma integral_pi_split_coord (E : Env) (n : ℕ) (i : Fin (n + 1))
    {G : (Fin (n + 1) → ℝ × Bool) → ℝ} (hG_meas : Measurable G)
    {C : ℝ} (hG_bd : ∀ y, ‖G y‖ ≤ C) :
    ∫ y, G y ∂(Measure.pi (fun _ : Fin (n + 1) => candLaw E)) =
      ∫ rest : Fin n → ℝ × Bool,
        (∫ x : ℝ × Bool, G (Fin.insertNth i x rest) ∂(candLaw E))
        ∂(Measure.pi (fun _ : Fin n => candLaw E)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ × Bool) i
  have hmp : MeasurePreserving e.symm
      ((candLaw E).prod (Measure.pi fun _ : Fin n => candLaw E))
      (Measure.pi fun _ : Fin (n + 1) => candLaw E) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => candLaw E) i).symm e
  have h1 : ∫ y, G y ∂(Measure.pi (fun _ : Fin (n + 1) => candLaw E)) =
      ∫ p : (ℝ × Bool) × (Fin n → ℝ × Bool), G (e.symm p)
        ∂((candLaw E).prod (Measure.pi fun _ : Fin n => candLaw E)) := by
    rw [← hmp.map_eq, integral_map e.symm.measurable.aemeasurable hG_meas.aestronglyMeasurable]
  rw [h1]
  have hint : Integrable (fun p : (ℝ × Bool) × (Fin n → ℝ × Bool) => G (e.symm p))
      ((candLaw E).prod (Measure.pi fun _ : Fin n => candLaw E)) :=
    Integrable.of_bound (hG_meas.comp e.symm.measurable).aestronglyMeasurable C
      (ae_of_all _ fun p => hG_bd (e.symm p))
  rw [integral_prod_symm _ hint]
  rfl

lemma lintegral_pi_split_coord (E : Env) (n : ℕ) (i : Fin (n + 1))
    {G : (Fin (n + 1) → ℝ × Bool) → ℝ≥0∞} (hG_meas : Measurable G) :
    ∫⁻ y, G y ∂(Measure.pi (fun _ : Fin (n + 1) => candLaw E)) =
      ∫⁻ rest : Fin n → ℝ × Bool,
        (∫⁻ x : ℝ × Bool, G (Fin.insertNth i x rest) ∂(candLaw E))
        ∂(Measure.pi (fun _ : Fin n => candLaw E)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ × Bool) i
  have hmp : MeasurePreserving e.symm
      ((candLaw E).prod (Measure.pi fun _ : Fin n => candLaw E))
      (Measure.pi fun _ : Fin (n + 1) => candLaw E) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => candLaw E) i).symm e
  rw [← hmp.map_eq, lintegral_map hG_meas e.symm.measurable,
      lintegral_prod_symm (f := fun p : (ℝ × Bool) × (Fin n → ℝ × Bool) => G (e.symm p))
        (hG_meas.comp e.symm.measurable).aemeasurable]
  rfl

-- Section 3: Submartingale Potential Lower Bound (Proposition 1, Part 2)

def potW (g v τ : ℝ) (E : Env) (π : Policy) (ω : π.Ω) (t : ℕ) (ξ : ℕ → ℝ × Bool) : ℝ :=
  τ * cumCost g v π ω ξ t
  - v * (if (runState π ω ξ t).succeeded then (1 : ℝ) else 0)
  - v * ∑ i ∈ (runState π ω ξ t).pool, max (E.h (ξ i).1 - τ) 0

lemma measurable_potW (g v τ : ℝ) (E : Env) (π : Policy) (ω : π.Ω) (t : ℕ) :
    Measurable (potW g v τ E π ω t) := by
  unfold potW
  have h1 : Measurable (fun ξ : ℕ → ℝ × Bool => τ * cumCost g v π ω ξ t) :=
    measurable_const.mul ((measurable_cumCost g v π t).comp (measurable_const.prodMk measurable_id))
  have h2 : Measurable (fun ξ : ℕ → ℝ × Bool =>
      v * (if (runState π ω ξ t).succeeded then (1 : ℝ) else 0)) := by
    refine measurable_const.mul ?_
    exact (@measurable_of_countable (State t) ℝ _ _ _ _
      (fun st => if st.succeeded then (1 : ℝ) else 0)).comp (measurable_runState_snd π ω t)
  have hpool : Measurable (fun ξ : ℕ → ℝ × Bool =>
      ∑ i ∈ (runState π ω ξ t).pool, max (E.h (ξ i).1 - τ) 0) := by
    have hsum_eq : ∀ ξ : ℕ → ℝ × Bool,
        (∑ i ∈ (runState π ω ξ t).pool, max (E.h (ξ i).1 - τ) 0) =
        ∑ i ∈ Finset.range t,
          if i ∈ (runState π ω ξ t).pool then max (E.h (ξ i).1 - τ) 0 else 0 := by
      intro ξ
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun hi => ⟨(runState_pool_lt π ω ξ t hi).trans_le (runState_genCount_le π ω ξ t), hi⟩,
        And.right⟩
    simp_rw [hsum_eq]
    refine Finset.measurable_sum (Finset.range t) fun i _ => ?_
    have hset : MeasurableSet {ξ : ℕ → ℝ × Bool | i ∈ (runState π ω ξ t).pool} := by
      have hm : Measurable (fun st : State t => decide (i ∈ st.pool)) := measurable_of_countable _
      convert (hm.comp (measurable_runState_snd π ω t)) (MeasurableSet.singleton true) using 1
      ext ξ; simp
    exact Measurable.ite hset
      (((E.h_measurable.comp (measurable_fst.comp (measurable_pi_apply i))).sub
        measurable_const).max measurable_const)
      measurable_const
  exact (h1.sub h2).sub (measurable_const.mul hpool)

lemma potW_bounded {g v τ : ℝ} (hg : 0 < g) (hv : 0 < v) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (E : Env) (π : Policy) (ω : π.Ω) (t : ℕ) :
    ∀ ξ, ‖potW g v τ E π ω t ξ‖ ≤ (t : ℝ) * (g + 2 * v) + v := by
  intro ξ
  unfold potW cumCost
  rw [Real.norm_eq_abs]
  have hgen : ((runState π ω ξ t).genCount : ℝ) ≤ t :=
    Nat.cast_le.mpr (runState_genCount_le π ω ξ t)
  have hver : ((runState π ω ξ t).verCount : ℝ) ≤ t :=
    Nat.cast_le.mpr (runState_verCount_le π ω ξ t)
  have hcard : ((runState π ω ξ t).pool.card : ℝ) ≤ t := by
    have h1 := (runState_inv π ω ξ t).card_add_ver
    have h2 := runState_genCount_le π ω ξ t
    exact Nat.cast_le.mpr (by omega)
  have hsum_nn : 0 ≤ ∑ i ∈ (runState π ω ξ t).pool, max (E.h (ξ i).1 - τ) 0 :=
    Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hsum_le : ∑ i ∈ (runState π ω ξ t).pool, max (E.h (ξ i).1 - τ) 0 ≤ t := by
    calc ∑ i ∈ (runState π ω ξ t).pool, max (E.h (ξ i).1 - τ) 0
        ≤ ∑ _ ∈ (runState π ω ξ t).pool, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => max_le (by linarith [E.h_le_one (ξ i).1]) (by norm_num)
      _ = ((runState π ω ξ t).pool.card : ℝ) := by simp
      _ ≤ t := hcard
  have hsucc_nn : 0 ≤ (if (runState π ω ξ t).succeeded then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have hsucc_le : (if (runState π ω ξ t).succeeded then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have hcost_nn : 0 ≤ g * ((runState π ω ξ t).genCount : ℝ) + v * ((runState π ω ξ t).verCount : ℝ) := by
    positivity
  have hcost_le : g * ((runState π ω ξ t).genCount : ℝ) + v * ((runState π ω ξ t).verCount : ℝ) ≤
      (t : ℝ) * (g + v) := by nlinarith
  have htc_nn : 0 ≤ τ * (g * ((runState π ω ξ t).genCount : ℝ) + v * ((runState π ω ξ t).verCount : ℝ)) :=
    mul_nonneg hτ0.le hcost_nn
  have htc_le : τ * (g * ((runState π ω ξ t).genCount : ℝ) + v * ((runState π ω ξ t).verCount : ℝ)) ≤
      (t : ℝ) * (g + v) := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

lemma potW_zero (g v τ : ℝ) (E : Env) (π : Policy) (ω : π.Ω) (ξ : ℕ → ℝ × Bool) :
    potW g v τ E π ω 0 ξ = 0 := by
  simp [potW, cumCost, runState, initState]

lemma potW_step_diff (g v τ : ℝ) (E : Env) (π : Policy) (ω : π.Ω) (t : ℕ) (ξ : ℕ → ℝ × Bool) :
    potW g v τ E π ω (t + 1) ξ - potW g v τ E π ω t ξ =
      (∑ n : Fin (t + 1),
        if ¬((runState π ω ξ t).succeeded || (runState π ω ξ t).halted) ∧
            π.choose t ω (runState π ω ξ t).acts (obsScores (runState π ω ξ t) ξ)
              (runState π ω ξ t).obsBits = Action.gen ∧
            (runState π ω ξ t).genCount = n.1
        then τ * g - v * max (E.h (ξ n.1).1 - τ) 0 else 0) +
      (∑ i : Fin (t + 1),
        if ¬((runState π ω ξ t).succeeded || (runState π ω ξ t).halted) ∧
            π.choose t ω (runState π ω ξ t).acts (obsScores (runState π ω ξ t) ξ)
              (runState π ω ξ t).obsBits = Action.ver i.1 ∧
            i.1 ∈ (runState π ω ξ t).pool
        then τ * v - v * (if (ξ i.1).2 then 1 else 0) + v * max (E.h (ξ i.1).1 - τ) 0
        else 0) := by
  set st := runState π ω ξ t
  set a := π.choose t ω st.acts (obsScores st ξ) st.obsBits
  have hgen_lt : st.genCount < t + 1 := Nat.lt_succ_of_le (runState_genCount_le π ω ξ t)
  change
    (τ * (g * ((stepState st a ξ).genCount : ℝ) + v * ((stepState st a ξ).verCount : ℝ))
      - v * (if (stepState st a ξ).succeeded then 1 else 0)
      - v * ∑ i ∈ (stepState st a ξ).pool, max (E.h (ξ i).1 - τ) 0) -
    (τ * (g * (st.genCount : ℝ) + v * (st.verCount : ℝ))
      - v * (if st.succeeded then 1 else 0)
      - v * ∑ i ∈ st.pool, max (E.h (ξ i).1 - τ) 0) =
    (∑ n : Fin (t + 1),
      if ¬(st.succeeded || st.halted) ∧ a = Action.gen ∧ st.genCount = n.1
      then τ * g - v * max (E.h (ξ n.1).1 - τ) 0 else 0) +
    (∑ i : Fin (t + 1),
      if ¬(st.succeeded || st.halted) ∧ a = Action.ver i.1 ∧ i.1 ∈ st.pool
      then τ * v - v * (if (ξ i.1).2 then 1 else 0) + v * max (E.h (ξ i.1).1 - τ) 0
      else 0)
  unfold stepState
  by_cases hstop : (st.succeeded || st.halted) = true
  · rw [if_pos hstop]
    dsimp only
    have h1 : (∑ n : Fin (t + 1),
        if ¬((st.succeeded || st.halted) = true) ∧ a = Action.gen ∧ st.genCount = n.1
        then τ * g - v * max (E.h (ξ n.1).1 - τ) 0 else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ => by simp [hstop]
    have h2 : (∑ i : Fin (t + 1),
        if ¬((st.succeeded || st.halted) = true) ∧ a = Action.ver i.1 ∧ i.1 ∈ st.pool
        then τ * v - v * (if (ξ i.1).2 then 1 else 0) + v * max (E.h (ξ i.1).1 - τ) 0
        else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ => by simp [hstop]
    rw [h1, h2]
    ring
  · rw [if_neg hstop]
    have hns : st.succeeded = false := by
      cases hs : st.succeeded <;> simp_all
    cases ha : a with
    | gen =>
      dsimp only
      have hnotmem : st.genCount ∉ st.pool := fun hm => (runState_pool_lt π ω ξ t hm).ne rfl
      have hsum_gen : (∑ n : Fin (t + 1),
          if ¬((st.succeeded || st.halted) = true) ∧ Action.gen = Action.gen ∧ st.genCount = n.1
          then τ * g - v * max (E.h (ξ n.1).1 - τ) 0 else 0) =
          τ * g - v * max (E.h (ξ st.genCount).1 - τ) 0 := by
        rw [Finset.sum_eq_single ⟨st.genCount, hgen_lt⟩]
        · simp [hstop]
        · intro b _ hne
          have : st.genCount ≠ b.1 := fun heq => hne (Fin.ext heq.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsum_ver0 : (∑ i : Fin (t + 1),
          if ¬((st.succeeded || st.halted) = true) ∧ Action.gen = Action.ver i.1 ∧ i.1 ∈ st.pool
          then τ * v - v * (if (ξ i.1).2 then 1 else 0) + v * max (E.h (ξ i.1).1 - τ) 0
          else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp
      rw [hsum_gen, hsum_ver0, add_zero, Finset.sum_insert hnotmem]
      simp only [hns, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring
    | ver i =>
      dsimp only
      have hsum_gen0 : (∑ n : Fin (t + 1),
          if ¬((st.succeeded || st.halted) = true) ∧ Action.ver i = Action.gen ∧ st.genCount = n.1
          then τ * g - v * max (E.h (ξ n.1).1 - τ) 0 else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp
      rw [hsum_gen0, zero_add]
      by_cases hi : i ∈ st.pool
      · have hilt : i < t + 1 := (runState_pool_lt π ω ξ t hi).trans hgen_lt
        have hsum_ver : (∑ j : Fin (t + 1),
            if ¬((st.succeeded || st.halted) = true) ∧ Action.ver i = Action.ver j.1 ∧ j.1 ∈ st.pool
            then τ * v - v * (if (ξ j.1).2 then 1 else 0) + v * max (E.h (ξ j.1).1 - τ) 0
            else 0) =
            τ * v - v * (if (ξ i).2 then 1 else 0) + v * max (E.h (ξ i).1 - τ) 0 := by
          rw [Finset.sum_eq_single ⟨i, hilt⟩]
          · simp [hstop, hi]
          · intro b _ hne
            have : i ≠ b.1 := fun heq => hne (Fin.ext heq.symm)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [if_pos hi, hsum_ver]
        dsimp only
        have hpool_eq : ∑ j ∈ st.pool, max (E.h (ξ j).1 - τ) 0 =
            max (E.h (ξ i).1 - τ) 0 + ∑ j ∈ st.pool.erase i, max (E.h (ξ j).1 - τ) 0 :=
          (Finset.add_sum_erase st.pool (fun j => max (E.h (ξ j).1 - τ) 0) hi).symm
        simp only [hns, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        rw [hpool_eq]
        ring
      · rw [if_neg hi]
        dsimp only
        have hsum0 : (∑ j : Fin (t + 1),
            if ¬((st.succeeded || st.halted) = true) ∧ Action.ver i = Action.ver j.1 ∧ j.1 ∈ st.pool
            then τ * v - v * (if (ξ j.1).2 then 1 else 0) + v * max (E.h (ξ j.1).1 - τ) 0
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [if_neg]
          rintro ⟨_, heq, hj⟩
          cases heq
          exact absurd hj hi
        rw [hsum0]
        simp [hns]
    | halt =>
      dsimp only
      have h1 : (∑ n : Fin (t + 1),
          if ¬((st.succeeded || st.halted) = true) ∧ Action.halt = Action.gen ∧ st.genCount = n.1
          then τ * g - v * max (E.h (ξ n.1).1 - τ) 0 else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp
      have h2 : (∑ i : Fin (t + 1),
          if ¬((st.succeeded || st.halted) = true) ∧ Action.halt = Action.ver i.1 ∧ i.1 ∈ st.pool
          then τ * v - v * (if (ξ i.1).2 then 1 else 0) + v * max (E.h (ξ i.1).1 - τ) 0
          else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp
      rw [h1, h2]
      simp [hns]

lemma integral_potW_step_nonneg {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (E : Env)
    (π : Policy) (ω : π.Ω) (t : ℕ) :
    0 ≤ ∫ ξ, (potW g v (tauStar g v hg hv E) E π ω (t + 1) ξ -
              potW g v (tauStar g v hg hv E) E π ω t ξ) ∂(streamLaw E) := by
  set τ := tauStar g v hg hv E
  have hτ0 : 0 < τ := tauStar_pos hg hv E
  have hτ1 : τ < 1 := tauStar_lt_one hg hv E
  let genTerm : Fin (t + 1) → (ℕ → ℝ × Bool) → ℝ := fun n ξ =>
    let st := runState π ω ξ t
    let a := π.choose t ω st.acts (obsScores st ξ) st.obsBits
    if ¬(st.succeeded || st.halted) ∧ a = Action.gen ∧ st.genCount = n.1
    then τ * g - v * max (E.h (ξ n.1).1 - τ) 0 else 0
  let verTerm : Fin (t + 1) → (ℕ → ℝ × Bool) → ℝ := fun i ξ =>
    let st := runState π ω ξ t
    let a := π.choose t ω st.acts (obsScores st ξ) st.obsBits
    if ¬(st.succeeded || st.halted) ∧ a = Action.ver i.1 ∧ i.1 ∈ st.pool
    then τ * v - v * (if (ξ i.1).2 then 1 else 0) + v * max (E.h (ξ i.1).1 - τ) 0 else 0
  have hact_meas : Measurable (fun ξ : ℕ → ℝ × Bool =>
      π.choose t ω (runState π ω ξ t).acts (obsScores (runState π ω ξ t) ξ)
        (runState π ω ξ t).obsBits) := by
    have hof : ∀ st : State t, Measurable (fun ξ : ℕ → ℝ × Bool =>
        π.choose t ω st.acts (obsScores st ξ) st.obsBits) := fun st => by
      have harg : Measurable (fun ξ : ℕ → ℝ × Bool => (ω, st.acts, obsScores st ξ, st.obsBits)) :=
        measurable_const.prodMk
          (measurable_const.prodMk ((measurable_obsScores st).prodMk measurable_const))
      exact (π.choose_measurable t).comp harg
    have hpair : Measurable (fun p : State t × (ℕ → ℝ × Bool) =>
        π.choose t ω p.1.acts (obsScores p.1 p.2) p.1.obsBits) :=
      measurable_from_prod_countable_right hof
    exact hpair.comp ((measurable_runState_snd π ω t).prodMk measurable_id)
  have hgen_meas : ∀ n : Fin (t + 1), Measurable (genTerm n) := by
    intro n
    have hset : MeasurableSet {ξ : ℕ → ℝ × Bool |
        ¬((runState π ω ξ t).succeeded || (runState π ω ξ t).halted) ∧
        π.choose t ω (runState π ω ξ t).acts (obsScores (runState π ω ξ t) ξ)
          (runState π ω ξ t).obsBits = Action.gen ∧
        (runState π ω ξ t).genCount = n.1} := by
      refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
      · exact ((measurable_of_countable (fun st : State t => st.succeeded || st.halted)).comp
          (measurable_runState_snd π ω t)) (MeasurableSet.singleton true) |>.compl
      · exact hact_meas (MeasurableSet.singleton Action.gen)
      · exact ((measurable_of_countable (fun st : State t => st.genCount)).comp
          (measurable_runState_snd π ω t)) (MeasurableSet.singleton n.1)
    refine Measurable.ite hset ?_ measurable_const
    exact measurable_const.sub (measurable_const.mul
      (((E.h_measurable.comp (measurable_fst.comp (measurable_pi_apply n.1))).sub
        measurable_const).max measurable_const))
  have hver_meas : ∀ i : Fin (t + 1), Measurable (verTerm i) := by
    intro i
    have hset : MeasurableSet {ξ : ℕ → ℝ × Bool |
        ¬((runState π ω ξ t).succeeded || (runState π ω ξ t).halted) ∧
        π.choose t ω (runState π ω ξ t).acts (obsScores (runState π ω ξ t) ξ)
          (runState π ω ξ t).obsBits = Action.ver i.1 ∧
        i.1 ∈ (runState π ω ξ t).pool} := by
      refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
      · exact ((measurable_of_countable (fun st : State t => st.succeeded || st.halted)).comp
          (measurable_runState_snd π ω t)) (MeasurableSet.singleton true) |>.compl
      · exact hact_meas (MeasurableSet.singleton (Action.ver i.1))
      · have hm : Measurable (fun st : State t => decide (i.1 ∈ st.pool)) := measurable_of_countable _
        have hpre := (hm.comp (measurable_runState_snd π ω t)) (MeasurableSet.singleton true)
        convert hpre using 1
        ext ξ
        simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, decide_eq_true_eq]
        rfl
    refine Measurable.ite hset ?_ measurable_const
    have hbit : Measurable (fun ξ : ℕ → ℝ × Bool => if (ξ i.1).2 then (1 : ℝ) else 0) :=
      (@measurable_of_countable Bool ℝ _ _ _ _ (fun b => if b then (1 : ℝ) else 0)).comp
        (measurable_snd.comp (measurable_pi_apply i.1))
    exact (measurable_const.sub (measurable_const.mul hbit)).add (measurable_const.mul
      (((E.h_measurable.comp (measurable_fst.comp (measurable_pi_apply i.1))).sub
        measurable_const).max measurable_const))
  have hgen_bd : ∀ n : Fin (t + 1), ∀ ξ, ‖genTerm n ξ‖ ≤ g + v := by
    intro n ξ
    dsimp only [genTerm]
    split_ifs
    · rw [Real.norm_eq_abs, abs_le]
      have hm0 : 0 ≤ max (E.h (ξ n.1).1 - τ) 0 := le_max_right _ _
      have hm1 : max (E.h (ξ n.1).1 - τ) 0 ≤ 1 := max_le (by linarith [E.h_le_one (ξ n.1).1]) (by norm_num)
      constructor <;> nlinarith
    · simp; linarith
  have hver_bd : ∀ i : Fin (t + 1), ∀ ξ, ‖verTerm i ξ‖ ≤ 3 * v := by
    intro i ξ
    dsimp only [verTerm]
    by_cases hc : ¬((runState π ω ξ t).succeeded || (runState π ω ξ t).halted) ∧
        π.choose t ω (runState π ω ξ t).acts (obsScores (runState π ω ξ t) ξ)
          (runState π ω ξ t).obsBits = Action.ver i.1 ∧
        i.1 ∈ (runState π ω ξ t).pool
    · rw [if_pos hc, Real.norm_eq_abs, abs_le]
      have hm0 : 0 ≤ max (E.h (ξ i.1).1 - τ) 0 := le_max_right _ _
      have hm1 : max (E.h (ξ i.1).1 - τ) 0 ≤ 1 := max_le (by linarith [E.h_le_one (ξ i.1).1]) (by norm_num)
      have htv0 : 0 ≤ τ * v := mul_nonneg hτ0.le hv.le
      have htv1 : τ * v ≤ v := by nlinarith
      by_cases hb : (ξ i.1).2 = true <;> simp [hb] <;> constructor <;> nlinarith
    · rw [if_neg hc]; simp; linarith
  have hgen_int : ∀ n : Fin (t + 1), ∫ ξ, genTerm n ξ ∂(streamLaw E) = 0 := by
    intro n
    have hdep : ∀ ξ ξ', (∀ j < t + 1, ξ j = ξ' j) → genTerm n ξ = genTerm n ξ' := by
      intro ξ ξ' hagree
      have hst : runState π ω ξ t = runState π ω ξ' t :=
        runState_eq_of_prefix π ω (fun j hj => hagree j (hj.trans (Nat.lt_succ_self t)))
      have hobs : obsScores (runState π ω ξ t) ξ = obsScores (runState π ω ξ' t) ξ' := by
        funext j; unfold obsScores
        rw [hst]
        split_ifs
        · show (ξ j.1).1 = (ξ' j.1).1; rw [hagree j.1 (j.2.trans (Nat.lt_succ_self t))]
        · rfl
      dsimp only [genTerm]
      rw [hobs, hst, hagree n.1 n.2]
    rw [integral_streamLaw_of_depends_prefix E (t + 1) (hgen_meas n) hdep,
        integral_pi_split_coord E t n (G := fun y => genTerm n (extendFin (t + 1) y))
          ((hgen_meas n).comp (measurable_extendFin (t + 1)))
          (fun y => hgen_bd n (extendFin (t + 1) y))]
    have hinner : ∀ rest : Fin t → ℝ × Bool,
        ∫ x : ℝ × Bool, genTerm n (extendFin (t + 1) (Fin.insertNth n x rest)) ∂(candLaw E) = 0 := by
      intro rest
      let ξ₀ := extendFin (t + 1) (Fin.insertNth n (0, false) rest)
      have hcond_iff : ∀ x : ℝ × Bool,
          let ξ := extendFin (t + 1) (Fin.insertNth n x rest)
          (¬((runState π ω ξ t).succeeded || (runState π ω ξ t).halted) ∧
            π.choose t ω (runState π ω ξ t).acts (obsScores (runState π ω ξ t) ξ)
              (runState π ω ξ t).obsBits = Action.gen ∧
            (runState π ω ξ t).genCount = n.1) ↔
          (¬((runState π ω ξ₀ t).succeeded || (runState π ω ξ₀ t).halted) ∧
            π.choose t ω (runState π ω ξ₀ t).acts (obsScores (runState π ω ξ₀ t) ξ₀)
              (runState π ω ξ₀ t).obsBits = Action.gen ∧
            (runState π ω ξ₀ t).genCount = n.1) := by
        intro x
        set ξ := extendFin (t + 1) (Fin.insertNth n x rest)
        have hagree : ∀ j < n.1, ξ j = ξ₀ j := by
          intro j hj
          have hjt : j < t + 1 := hj.trans n.2
          have hne : (⟨j, hjt⟩ : Fin (t + 1)) ≠ n := fun h => hj.ne (congrArg Fin.val h)
          simp only [ξ, ξ₀, extendFin, hjt, ↓reduceDIte]
          obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
          rw [← hk]
          simp [Fin.insertNth_apply_succAbove]
        constructor
        · rintro ⟨h1, h2, h3⟩
          have hst : runState π ω ξ t = runState π ω ξ₀ t :=
            runState_eq_of_genCount_le π ω h3.le hagree
          have hobs : obsScores (runState π ω ξ t) ξ = obsScores (runState π ω ξ₀ t) ξ₀ := by
            funext j; unfold obsScores
            rw [← hst]
            split_ifs with hj
            · show (ξ j.1).1 = (ξ₀ j.1).1; rw [hagree j.1 (h3 ▸ hj)]
            · rfl
          rw [← hobs, ← hst]; exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          have hst : runState π ω ξ₀ t = runState π ω ξ t :=
            runState_eq_of_genCount_le π ω h3.le (fun j hj => (hagree j hj).symm)
          have hobs : obsScores (runState π ω ξ₀ t) ξ₀ = obsScores (runState π ω ξ t) ξ := by
            funext j; unfold obsScores
            rw [← hst]
            split_ifs with hj
            · show (ξ₀ j.1).1 = (ξ j.1).1; rw [hagree j.1 (h3 ▸ hj)]
            · rfl
          rw [← hobs, ← hst]; exact ⟨h1, h2, h3⟩
      have hcoord : ∀ x : ℝ × Bool,
          (extendFin (t + 1) (Fin.insertNth n x rest) n.1) = x := by
        intro x; simp [extendFin, n.2]
      by_cases hc : ¬((runState π ω ξ₀ t).succeeded || (runState π ω ξ₀ t).halted) ∧
          π.choose t ω (runState π ω ξ₀ t).acts (obsScores (runState π ω ξ₀ t) ξ₀)
            (runState π ω ξ₀ t).obsBits = Action.gen ∧
          (runState π ω ξ₀ t).genCount = n.1
      · have hfn : (fun x : ℝ × Bool => genTerm n (extendFin (t + 1) (Fin.insertNth n x rest))) =
            fun x : ℝ × Bool => τ * g - v * max (E.h x.1 - τ) 0 := by
          funext x
          dsimp only [genTerm]
          rw [if_pos ((hcond_iff x).mpr hc), hcoord x]
        rw [hfn]
        have hf_meas : Measurable (fun x : ℝ × Bool => τ * g - v * max (E.h x.1 - τ) 0) :=
          measurable_const.sub (measurable_const.mul
            (((E.h_measurable.comp measurable_fst).sub measurable_const).max measurable_const))
        rw [integral_candLaw_of_bounded E hf_meas (C := g + v) (fun x => by
          rw [Real.norm_eq_abs, abs_le]
          have hm0 : 0 ≤ max (E.h x.1 - τ) 0 := le_max_right _ _
          have hm1 : max (E.h x.1 - τ) 0 ≤ 1 := max_le (by linarith [E.h_le_one x.1]) (by norm_num)
          constructor <;> nlinarith)]
        have hsimp : (fun r => E.h r * (τ * g - v * max (E.h r - τ) 0) +
            (1 - E.h r) * (τ * g - v * max (E.h r - τ) 0)) =
            fun r => τ * g - v * max (E.h r - τ) 0 := by
          funext r; ring
        rw [hsimp, integral_sub (integrable_const _) ((integrable_max_h_sub E τ).const_mul v),
            integral_const, integral_const_mul]
        simp only [measureReal_univ_eq_one, one_smul]
        linarith [tauStar_eq hg hv E]
      · have hfn : (fun x : ℝ × Bool => genTerm n (extendFin (t + 1) (Fin.insertNth n x rest))) =
            fun _ => (0 : ℝ) := by
          funext x; dsimp only [genTerm]; rw [if_neg (fun h => hc ((hcond_iff x).mp h))]
        rw [hfn, integral_zero]
    simp [hinner]
  have hver_nonneg : ∀ i : Fin (t + 1), 0 ≤ ∫ ξ, verTerm i ξ ∂(streamLaw E) := by
    intro i
    have hdep : ∀ ξ ξ', (∀ j < t + 1, ξ j = ξ' j) → verTerm i ξ = verTerm i ξ' := by
      intro ξ ξ' hagree
      have hst : runState π ω ξ t = runState π ω ξ' t :=
        runState_eq_of_prefix π ω (fun j hj => hagree j (hj.trans (Nat.lt_succ_self t)))
      have hobs : obsScores (runState π ω ξ t) ξ = obsScores (runState π ω ξ' t) ξ' := by
        funext j; unfold obsScores
        rw [hst]
        split_ifs
        · show (ξ j.1).1 = (ξ' j.1).1; rw [hagree j.1 (j.2.trans (Nat.lt_succ_self t))]
        · rfl
      dsimp only [verTerm]
      rw [hobs, hst, hagree i.1 i.2]
    rw [integral_streamLaw_of_depends_prefix E (t + 1) (hver_meas i) hdep,
        integral_pi_split_coord E t i (G := fun y => verTerm i (extendFin (t + 1) y))
          ((hver_meas i).comp (measurable_extendFin (t + 1)))
          (fun y => hver_bd i (extendFin (t + 1) y))]
    refine integral_nonneg fun rest => ?_
    have hf_meas : Measurable (fun x : ℝ × Bool =>
        verTerm i (extendFin (t + 1) (Fin.insertNth i x rest))) :=
      (hver_meas i).comp ((measurable_extendFin (t + 1)).comp
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) => ℝ × Bool) i).symm.measurable.comp
          (measurable_id.prodMk measurable_const)))
    rw [integral_candLaw_of_bounded E hf_meas (C := 3 * v)
      (fun x => hver_bd i (extendFin (t + 1) (Fin.insertNth i x rest)))]
    refine integral_nonneg fun r => ?_
    set ξT := extendFin (t + 1) (Fin.insertNth i (r, true) rest)
    set ξF := extendFin (t + 1) (Fin.insertNth i (r, false) rest)
    have hother : ∀ j, j ≠ i.1 → ξT j = ξF j := by
      intro j hj
      unfold ξT ξF extendFin
      split_ifs with hlt
      · have hne : (⟨j, hlt⟩ : Fin (t + 1)) ≠ i := fun h => hj (congrArg Fin.val h)
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
        rw [← hk]
        simp [Fin.insertNth_apply_succAbove]
      · rfl
    have hscore_eq : (ξT i.1).1 = (ξF i.1).1 := by simp [ξT, ξF, extendFin, i.2]
    have hcoordT : ξT i.1 = (r, true) := by simp [ξT, extendFin, i.2]
    have hcoordF : ξF i.1 = (r, false) := by simp [ξF, extendFin, i.2]
    have hcond_iff :
        (¬((runState π ω ξT t).succeeded || (runState π ω ξT t).halted) ∧
          π.choose t ω (runState π ω ξT t).acts (obsScores (runState π ω ξT t) ξT)
            (runState π ω ξT t).obsBits = Action.ver i.1 ∧
          i.1 ∈ (runState π ω ξT t).pool) ↔
        (¬((runState π ω ξF t).succeeded || (runState π ω ξF t).halted) ∧
          π.choose t ω (runState π ω ξF t).acts (obsScores (runState π ω ξF t) ξF)
            (runState π ω ξF t).obsBits = Action.ver i.1 ∧
          i.1 ∈ (runState π ω ξF t).pool) := by
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hst : runState π ω ξT t = runState π ω ξF t :=
          runState_eq_of_unverified π ω hother hscore_eq (Or.inl h3)
        have hobs : obsScores (runState π ω ξT t) ξT = obsScores (runState π ω ξF t) ξF := by
          funext j; unfold obsScores
          rw [← hst]
          split_ifs
          · by_cases hji : j.1 = i.1
            · rw [hji, hscore_eq]
            · show (ξT j.1).1 = (ξF j.1).1; rw [hother j.1 hji]
          · rfl
        rw [← hobs, ← hst]; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        have hst : runState π ω ξF t = runState π ω ξT t :=
          runState_eq_of_unverified π ω (fun j hj => (hother j hj).symm) hscore_eq.symm (Or.inl h3)
        have hobs : obsScores (runState π ω ξF t) ξF = obsScores (runState π ω ξT t) ξT := by
          funext j; unfold obsScores
          rw [← hst]
          split_ifs
          · by_cases hji : j.1 = i.1
            · rw [hji, hscore_eq]
            · show (ξF j.1).1 = (ξT j.1).1; rw [hother j.1 hji]
          · rfl
        rw [← hobs, ← hst]; exact ⟨h1, h2, h3⟩
    dsimp only [verTerm]
    by_cases hc : ¬((runState π ω ξF t).succeeded || (runState π ω ξF t).halted) ∧
        π.choose t ω (runState π ω ξF t).acts (obsScores (runState π ω ξF t) ξF)
          (runState π ω ξF t).obsBits = Action.ver i.1 ∧
        i.1 ∈ (runState π ω ξF t).pool
    · rw [if_pos (hcond_iff.mpr hc), if_pos hc, hcoordT, hcoordF]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hident : E.h r * (τ * v - v * 1 + v * max (E.h r - τ) 0) +
          (1 - E.h r) * (τ * v - v * 0 + v * max (E.h r - τ) 0) =
          v * (τ - E.h r + max (E.h r - τ) 0) := by ring
      rw [hident]
      refine mul_nonneg hv.le ?_
      rcases le_total (E.h r) τ with hle | hge
      · rw [max_eq_right (by linarith)]; linarith
      · rw [max_eq_left (by linarith)]; linarith
    · rw [if_neg (fun h => hc (hcond_iff.mp h)), if_neg hc]
      norm_num
  have hpoint : (fun ξ => potW g v τ E π ω (t + 1) ξ - potW g v τ E π ω t ξ) =
      fun ξ => (∑ n : Fin (t + 1), genTerm n ξ) + (∑ i : Fin (t + 1), verTerm i ξ) := by
    funext ξ; exact potW_step_diff g v τ E π ω t ξ
  rw [hpoint]
  have hint_gen : ∀ n : Fin (t + 1), Integrable (genTerm n) (streamLaw E) := fun n =>
    Integrable.of_bound (hgen_meas n).aestronglyMeasurable (g + v) (ae_of_all _ (hgen_bd n))
  have hint_ver : ∀ i : Fin (t + 1), Integrable (verTerm i) (streamLaw E) := fun i =>
    Integrable.of_bound (hver_meas i).aestronglyMeasurable (3 * v) (ae_of_all _ (hver_bd i))
  rw [integral_add (integrable_finset_sum _ fun n _ => hint_gen n)
        (integrable_finset_sum _ fun i _ => hint_ver i),
      integral_finset_sum _ fun n _ => hint_gen n,
      integral_finset_sum _ fun i _ => hint_ver i]
  have hsum0 : ∑ n : Fin (t + 1), ∫ ξ, genTerm n ξ ∂(streamLaw E) = 0 :=
    Finset.sum_eq_zero fun n _ => hgen_int n
  rw [hsum0, zero_add]
  exact Finset.sum_nonneg fun i _ => hver_nonneg i

lemma integral_potW_nonneg {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (E : Env)
    (π : Policy) (ω : π.Ω) (t : ℕ) :
    0 ≤ ∫ ξ, potW g v (tauStar g v hg hv E) E π ω t ξ ∂(streamLaw E) := by
  set τ := tauStar g v hg hv E
  have hτ0 : 0 < τ := tauStar_pos hg hv E
  have hτ1 : τ < 1 := tauStar_lt_one hg hv E
  induction t with
  | zero =>
    have h0 : potW g v τ E π ω 0 = fun _ => 0 := by funext ξ; exact potW_zero g v τ E π ω ξ
    rw [h0, integral_zero]
  | succ t ih =>
    have h1 : Integrable (potW g v τ E π ω (t + 1)) (streamLaw E) :=
      Integrable.of_bound (measurable_potW g v τ E π ω (t + 1)).aestronglyMeasurable
        (((t + 1 : ℕ) : ℝ) * (g + 2 * v) + v)
        (ae_of_all _ (potW_bounded hg hv hτ0 hτ1 E π ω (t + 1)))
    have h2 : Integrable (potW g v τ E π ω t) (streamLaw E) :=
      Integrable.of_bound (measurable_potW g v τ E π ω t).aestronglyMeasurable
        ((t : ℝ) * (g + 2 * v) + v)
        (ae_of_all _ (potW_bounded hg hv hτ0 hτ1 E π ω t))
    have hstep := integral_potW_step_nonneg hg hv E π ω t
    rw [integral_sub h1 h2] at hstep
    linarith

theorem submartingale_lower_bound {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (E : Env) (π : Policy) :
    ENNReal.ofReal (v / tauStar g v hg hv E) ≤ expectedCost g v E π := by
  set τ := tauStar g v hg hv E
  have hτ0 : 0 < τ := tauStar_pos hg hv E
  have hτ1 : τ < 1 := tauStar_lt_one hg hv E
  by_cases hfin : expectedCost g v E π = ⊤
  · rw [hfin]; exact le_top
  -- For each step t and each ω, v * P(succeeded_t | ω) ≤ τ * E[cumCost_t | ω].
  have hstep_ω : ∀ (t : ℕ) (ω : π.Ω),
      ENNReal.ofReal v *
        (streamLaw E {ξ | (runState π ω ξ t).succeeded = true}) ≤
      ENNReal.ofReal τ *
        ∫⁻ ξ, ENNReal.ofReal (cumCost g v π ω ξ t) ∂(streamLaw E) := by
    intro t ω
    have hW := integral_potW_nonneg hg hv E π ω t
    have hle_pt : ∀ ξ, potW g v τ E π ω t ξ ≤
        τ * cumCost g v π ω ξ t - v * (if (runState π ω ξ t).succeeded then 1 else 0) := by
      intro ξ
      unfold potW
      have hpool : 0 ≤ ∑ i ∈ (runState π ω ξ t).pool, max (E.h (ξ i).1 - τ) 0 :=
        Finset.sum_nonneg fun _ _ => le_max_right _ _
      nlinarith
    have hint_W : Integrable (potW g v τ E π ω t) (streamLaw E) :=
      Integrable.of_bound (measurable_potW g v τ E π ω t).aestronglyMeasurable
        ((t : ℝ) * (g + 2 * v) + v) (ae_of_all _ (potW_bounded hg hv hτ0 hτ1 E π ω t))
    have hcum_meas : Measurable (fun ξ => cumCost g v π ω ξ t) :=
      (measurable_cumCost g v π t).comp (measurable_const.prodMk measurable_id)
    have hcum_bd : ∀ ξ, ‖cumCost g v π ω ξ t‖ ≤ (t : ℝ) * (g + v) := by
      intro ξ
      rw [Real.norm_eq_abs, abs_of_nonneg (cumCost_nonneg hg.le hv.le π ω ξ t)]
      unfold cumCost
      have h1 : ((runState π ω ξ t).genCount : ℝ) ≤ t := Nat.cast_le.mpr (runState_genCount_le π ω ξ t)
      have h2 : ((runState π ω ξ t).verCount : ℝ) ≤ t := Nat.cast_le.mpr (runState_verCount_le π ω ξ t)
      nlinarith
    have hint_cum : Integrable (fun ξ => cumCost g v π ω ξ t) (streamLaw E) :=
      Integrable.of_bound hcum_meas.aestronglyMeasurable ((t : ℝ) * (g + v)) (ae_of_all _ hcum_bd)
    have hsucc_meas : Measurable (fun ξ : ℕ → ℝ × Bool =>
        if (runState π ω ξ t).succeeded then (1 : ℝ) else 0) :=
      (@measurable_of_countable (State t) ℝ _ _ _ _ (fun st => if st.succeeded then (1 : ℝ) else 0)).comp
        (measurable_runState_snd π ω t)
    have hint_succ : Integrable (fun ξ : ℕ → ℝ × Bool =>
        if (runState π ω ξ t).succeeded then (1 : ℝ) else 0) (streamLaw E) :=
      Integrable.of_bound hsucc_meas.aestronglyMeasurable 1 (ae_of_all _ fun ξ => by
        split_ifs <;> simp)
    have hineq_real : 0 ≤ ∫ ξ, (τ * cumCost g v π ω ξ t -
        v * (if (runState π ω ξ t).succeeded then 1 else 0)) ∂(streamLaw E) :=
      hW.trans (integral_mono hint_W ((hint_cum.const_mul τ).sub (hint_succ.const_mul v)) hle_pt)
    rw [integral_sub (hint_cum.const_mul τ) (hint_succ.const_mul v),
        integral_const_mul, integral_const_mul] at hineq_real
    have hs_set : MeasurableSet {ξ : ℕ → ℝ × Bool | (runState π ω ξ t).succeeded = true} :=
      ((measurable_of_countable (fun st : State t => st.succeeded)).comp
        (measurable_runState_snd π ω t)) (MeasurableSet.singleton true)
    have hsucc_eq : (∫ ξ, (if (runState π ω ξ t).succeeded then (1 : ℝ) else 0) ∂(streamLaw E)) =
        (streamLaw E {ξ | (runState π ω ξ t).succeeded = true}).toReal := by
      have hind : (fun ξ : ℕ → ℝ × Bool => if (runState π ω ξ t).succeeded then (1 : ℝ) else 0) =
          ({ξ : ℕ → ℝ × Bool | (runState π ω ξ t).succeeded = true}).indicator (fun _ => (1 : ℝ)) := by
        funext ξ; by_cases h : (runState π ω ξ t).succeeded = true <;> simp [h]
      rw [hind, integral_indicator_const _ hs_set, smul_eq_mul, mul_one, Measure.real]
    rw [hsucc_eq] at hineq_real
    have hreal : v * (streamLaw E {ξ | (runState π ω ξ t).succeeded = true}).toReal ≤
        τ * ∫ ξ, cumCost g v π ω ξ t ∂(streamLaw E) := by linarith
    have hofReal := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul hv.le, ENNReal.ofReal_mul hτ0.le,
        ENNReal.ofReal_toReal (measure_ne_top _ _),
        ofReal_integral_eq_lintegral_ofReal hint_cum
          (ae_of_all _ fun ξ => cumCost_nonneg hg.le hv.le π ω ξ t)] at hofReal
    exact hofReal
  -- Integrate over ω to get jointLaw bound at step t.
  have hstep_joint : ∀ t : ℕ,
      ENNReal.ofReal v * jointLaw π E {p | (runState π p.1 p.2 t).succeeded = true} ≤
      ENNReal.ofReal τ * expectedCost g v E π := by
    intro t
    have hmeas_ind : Measurable (fun p : π.Ω × (ℕ → ℝ × Bool) =>
        ({q : π.Ω × (ℕ → ℝ × Bool) | (runState π q.1 q.2 t).succeeded = true}).indicator
          (fun _ => (1 : ℝ≥0∞)) p) :=
      measurable_const.indicator (measurableSet_succeededAt π t)
    have hlhs : jointLaw π E {p | (runState π p.1 p.2 t).succeeded = true} =
        ∫⁻ ω, streamLaw E {ξ | (runState π ω ξ t).succeeded = true} ∂π.μ := by
      calc jointLaw π E {p | (runState π p.1 p.2 t).succeeded = true}
          = ∫⁻ p, ({q : π.Ω × (ℕ → ℝ × Bool) | (runState π q.1 q.2 t).succeeded = true}).indicator
              (fun _ => (1 : ℝ≥0∞)) p ∂(jointLaw π E) := by
            rw [lintegral_indicator (measurableSet_succeededAt π t), lintegral_one,
              Measure.restrict_apply_univ]
        _ = ∫⁻ ω, ∫⁻ ξ, ({q : π.Ω × (ℕ → ℝ × Bool) | (runState π q.1 q.2 t).succeeded = true}).indicator
              (fun _ => (1 : ℝ≥0∞)) (ω, ξ) ∂(streamLaw E) ∂π.μ := by
            unfold jointLaw
            rw [lintegral_prod _ hmeas_ind.aemeasurable]
        _ = ∫⁻ ω, streamLaw E {ξ | (runState π ω ξ t).succeeded = true} ∂π.μ := by
            refine lintegral_congr fun ω => ?_
            have hs : MeasurableSet {ξ : ℕ → ℝ × Bool | (runState π ω ξ t).succeeded = true} :=
              ((measurable_of_countable (fun st : State t => st.succeeded)).comp
                (measurable_runState_snd π ω t)) (MeasurableSet.singleton true)
            have heq : (fun ξ => ({q : π.Ω × (ℕ → ℝ × Bool) | (runState π q.1 q.2 t).succeeded = true}).indicator
                (fun _ => (1 : ℝ≥0∞)) (ω, ξ)) =
                ({ξ : ℕ → ℝ × Bool | (runState π ω ξ t).succeeded = true}).indicator (fun _ => (1 : ℝ≥0∞)) := by
              funext ξ; by_cases h : (runState π ω ξ t).succeeded = true <;> simp [h]
            rw [heq, lintegral_indicator hs, lintegral_one, Measure.restrict_apply_univ]
    have hrhs : ∫⁻ ω, ∫⁻ ξ, ENNReal.ofReal (cumCost g v π ω ξ t) ∂(streamLaw E) ∂π.μ ≤
        expectedCost g v E π := by
      unfold expectedCost jointLaw
      rw [← lintegral_prod (f := fun p : π.Ω × (ℕ → ℝ × Bool) => ENNReal.ofReal (cumCost g v π p.1 p.2 t))
        (ENNReal.measurable_ofReal.comp (measurable_cumCost g v π t)).aemeasurable]
      exact lintegral_mono fun p => cumCost_le_totalCost g v π p.1 p.2 t
    calc ENNReal.ofReal v * jointLaw π E {p | (runState π p.1 p.2 t).succeeded = true}
        = ∫⁻ ω, ENNReal.ofReal v * streamLaw E {ξ | (runState π ω ξ t).succeeded = true} ∂π.μ := by
          rw [hlhs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ ω, ENNReal.ofReal τ *
            ∫⁻ ξ, ENNReal.ofReal (cumCost g v π ω ξ t) ∂(streamLaw E) ∂π.μ :=
          lintegral_mono (hstep_ω t)
      _ = ENNReal.ofReal τ *
            ∫⁻ ω, ∫⁻ ξ, ENNReal.ofReal (cumCost g v π ω ξ t) ∂(streamLaw E) ∂π.μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal τ * expectedCost g v E π :=
          mul_le_mul_left' hrhs _
  -- Since expectedCost < ⊤, succeededEver holds with probability 1.
  have hfail_zero : jointLaw π E {p | ¬ succeededEver π p.1 p.2} = 0 := by
    by_contra hne
    have hpos : 0 < jointLaw π E {p | ¬ succeededEver π p.1 p.2} := pos_iff_ne_zero.mpr hne
    have htop : expectedCost g v E π = ⊤ := by
      refine top_unique ?_
      calc (⊤ : ℝ≥0∞)
          = ⊤ * jointLaw π E {p | ¬ succeededEver π p.1 p.2} := by
            rw [ENNReal.top_mul hne]
        _ = ∫⁻ _ in {p | ¬ succeededEver π p.1 p.2}, (⊤ : ℝ≥0∞) ∂(jointLaw π E) := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ p in {p | ¬ succeededEver π p.1 p.2}, totalCost g v π p.1 p.2 ∂(jointLaw π E) := by
            refine setLIntegral_mono' (measurableSet_succeededEver π).compl fun p hp => ?_
            unfold totalCost; rw [if_neg hp]
        _ ≤ expectedCost g v E π := setLIntegral_le_lintegral _ _
    exact hfin htop
  have hsucc_one : jointLaw π E {p | succeededEver π p.1 p.2} = 1 := by
    have hcompl := measure_add_measure_compl (μ := jointLaw π E) (measurableSet_succeededEver π)
    have hce : ({p : π.Ω × (ℕ → ℝ × Bool) | succeededEver π p.1 p.2}ᶜ) =
        {p | ¬ succeededEver π p.1 p.2} := rfl
    rw [hce, hfail_zero, add_zero, measure_univ] at hcompl
    exact hcompl
  -- Take t → ∞ using monotone convergence of measures.
  have hmono : Monotone (fun t : ℕ => {p : π.Ω × (ℕ → ℝ × Bool) |
      (runState π p.1 p.2 t).succeeded = true}) := by
    intro t₁ t₂ hle p hp
    exact runState_succeeded_mono π p.1 p.2 hle hp
  have hunion : (⋃ t : ℕ, {p : π.Ω × (ℕ → ℝ × Bool) |
      (runState π p.1 p.2 t).succeeded = true}) = {p | succeededEver π p.1 p.2} := by
    ext p; simp [succeededEver]
  have htend : Tendsto (fun t : ℕ =>
      ENNReal.ofReal v * jointLaw π E {p | (runState π p.1 p.2 t).succeeded = true})
      atTop (𝓝 (ENNReal.ofReal v * 1)) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := jointLaw π E) hmono
    rw [hunion, hsucc_one] at h1
    exact ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top)
  have hlim : ENNReal.ofReal v * 1 ≤ ENNReal.ofReal τ * expectedCost g v E π :=
    le_of_tendsto htend (Eventually.of_forall hstep_joint)
  rw [mul_one] at hlim
  rw [ENNReal.ofReal_div_of_pos hτ0]
  exact ENNReal.div_le_of_le_mul (by rwa [mul_comm] at hlim)

-- Section 4: Replay Helper and Threshold Policy Attainment (Proposition 1, Part 3)

def replayAll : {t : ℕ} → (Fin t → Action) → ℕ × ℕ × Finset ℕ
  | 0, _ => (0, 0, ∅)
  | t + 1, acts =>
    let prev := replayAll (Fin.init acts)
    match acts (Fin.last t) with
    | Action.gen => (prev.1 + 1, prev.2.1, insert prev.1 prev.2.2)
    | Action.ver i => if i ∈ prev.2.2 then (prev.1, prev.2.1 + 1, prev.2.2.erase i) else prev
    | Action.halt => prev

lemma replayAll_runState (π : Policy) (ω : π.Ω) (ξ : ℕ → ℝ × Bool) (t : ℕ)
    (hactive : (runState π ω ξ t).succeeded = false ∧ (runState π ω ξ t).halted = false) :
    replayAll (runState π ω ξ t).acts =
      ((runState π ω ξ t).genCount, (runState π ω ξ t).verCount, (runState π ω ξ t).pool) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    set st := runState π ω ξ t
    set a := π.choose t ω st.acts (obsScores st ξ) st.obsBits
    have hprev_active : st.succeeded = false ∧ st.halted = false := by
      have hstep : runState π ω ξ (t + 1) = stepState st a ξ := rfl
      rw [hstep] at hactive
      unfold stepState at hactive
      by_cases hstop : (st.succeeded || st.halted) = true
      · simp only [hstop, ↓reduceIte] at hactive
        cases hs : st.succeeded <;> cases hh : st.halted <;> simp_all
      · cases hs : st.succeeded <;> cases hh : st.halted <;> simp_all
    have hih := ih hprev_active
    have hstop : ¬((st.succeeded || st.halted) = true) := by
      simp [hprev_active.1, hprev_active.2]
    have hstep : runState π ω ξ (t + 1) = stepState st a ξ := rfl
    rw [hstep] at hactive ⊢
    unfold stepState at hactive ⊢
    rw [if_neg hstop] at hactive ⊢
    rcases hactive with ⟨hs_act, hh_act⟩
    cases ha : a with
    | gen =>
      dsimp only
      change replayAll (Fin.snoc st.acts Action.gen) = (st.genCount + 1, st.verCount, insert st.genCount st.pool)
      dsimp only [replayAll]
      rw [Fin.init_snoc, Fin.snoc_last, hih]
    | ver i =>
      dsimp only at hs_act hh_act ⊢
      rw [ha] at hs_act hh_act
      dsimp only at hs_act hh_act
      split_ifs at hs_act hh_act ⊢ with hi
      · change replayAll (Fin.snoc st.acts (Action.ver i)) = (st.genCount, st.verCount + 1, st.pool.erase i)
        dsimp only [replayAll]
        rw [Fin.init_snoc, Fin.snoc_last, hih]
        simp [hi]
    | halt =>
      rw [ha] at hh_act
      simp at hh_act

-- Memoryless threshold policy: generate candidates one by one and verify iff τ < h(R).
def thresholdChoose (E : Env) (τ : ℝ) (t : ℕ) (_ : Unit)
    (acts : Fin t → Action) (scores : Fin t → ℝ) (_ : Fin t → Bool) : Action :=
  let st := replayAll acts
  if h : 0 < st.1 ∧ (st.1 - 1) ∈ st.2.2 ∧ st.1 - 1 < t then
    if τ < E.h (scores ⟨st.1 - 1, h.2.2⟩) then Action.ver (st.1 - 1) else Action.gen
  else
    Action.gen

def thresholdPolicy (E : Env) (τ : ℝ) : Policy where
  Ω := Unit
  mΩ := inferInstance
  μ := Measure.dirac ()
  probΩ := inferInstance
  choose := thresholdChoose E τ
  choose_measurable := by
    intro t
    have hof : ∀ ab : (Fin t → Action) × (Fin t → Bool),
        Measurable (fun p : Unit × (Fin t → ℝ) => thresholdChoose E τ t p.1 ab.1 p.2 ab.2) := by
      intro ab
      dsimp only [thresholdChoose]
      split_ifs with h
      · have hscore : Measurable (fun p : Unit × (Fin t → ℝ) => E.h (p.2 ⟨(replayAll ab.1).1 - 1, h.2.2⟩)) :=
          E.h_measurable.comp ((measurable_pi_apply _).comp measurable_snd)
        exact Measurable.ite (hscore measurableSet_Ioi) measurable_const measurable_const
      · exact measurable_const
    have hpair : Measurable (fun q : ((Fin t → Action) × (Fin t → Bool)) × (Unit × (Fin t → ℝ)) =>
        thresholdChoose E τ t q.2.1 q.1.1 q.2.2 q.1.2) :=
      measurable_from_prod_countable_right hof
    refine hpair.comp (f := fun p : Unit × (Fin t → Action) × (Fin t → ℝ) × (Fin t → Bool) =>
      ((p.2.1, p.2.2.2), (p.1, p.2.2.1))) ?_
    exact ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))

-- Deterministic execution trace of thresholdPolicy.
def threshStep (E : Env) (τ : ℝ) (ξ : ℕ → ℝ × Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => threshStep E τ ξ k + (if τ < E.h (ξ k).1 then 2 else 1)

lemma threshStep_ge (E : Env) (τ : ℝ) (ξ : ℕ → ℝ × Bool) (k : ℕ) :
    k ≤ threshStep E τ ξ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    unfold threshStep
    split_ifs <;> omega

lemma thresholdPolicy_trace (E : Env) (τ : ℝ) (ξ : ℕ → ℝ × Bool) (k : ℕ)
    (hfail : ∀ j < k, ¬(τ < E.h (ξ j).1 ∧ (ξ j).2 = true)) :
    let st := runState (thresholdPolicy E τ) () ξ (threshStep E τ ξ k)
    st.genCount = k ∧
    st.verCount = ∑ j ∈ Finset.range k, (if τ < E.h (ξ j).1 then 1 else 0) ∧
    st.succeeded = false ∧
    st.halted = false ∧
    (0 < k → (k - 1) ∈ st.pool → ¬(τ < E.h (ξ (k - 1)).1)) := by
  induction k with
  | zero =>
    simp [threshStep, runState, initState]
  | succ k ih =>
    have hfail_k : ∀ j < k, ¬(τ < E.h (ξ j).1 ∧ (ξ j).2 = true) :=
      fun j hj => hfail j (hj.trans (Nat.lt_succ_self k))
    obtain ⟨hgen, hver, hsuc, hhal, hlast⟩ := ih hfail_k
    set t := threshStep E τ ξ k
    set st := runState (thresholdPolicy E τ) () ξ t
    have hrep : replayAll st.acts = (st.genCount, st.verCount, st.pool) :=
      replayAll_runState (thresholdPolicy E τ) () ξ t ⟨hsuc, hhal⟩
    have hact0 : (thresholdPolicy E τ).choose t () st.acts (obsScores st ξ) st.obsBits =
        Action.gen := by
      dsimp only [thresholdPolicy, thresholdChoose]
      simp only [hrep]
      split_ifs with hcond hgt
      · exfalso
        have hkpos : 0 < k := by rw [← hgen]; exact hcond.1
        have hmem : k - 1 ∈ st.pool := by rw [← hgen]; exact hcond.2.1
        have hsc : obsScores st ξ ⟨st.genCount - 1, hcond.2.2⟩ = (ξ (k - 1)).1 := by
          have hlt : st.genCount - 1 < st.genCount := by omega
          have h1 : obsScores st ξ ⟨st.genCount - 1, hcond.2.2⟩ = (ξ (st.genCount - 1)).1 := by
            unfold obsScores; simp [hlt]
          rw [h1, hgen]
        rw [hsc] at hgt
        exact hlast hkpos hmem hgt
      · rfl
      · rfl
    have hst1 : runState (thresholdPolicy E τ) () ξ (t + 1) =
        { genCount := k + 1
          verCount := st.verCount
          pool := insert k st.pool
          succeeded := false
          halted := false
          acts := Fin.snoc st.acts Action.gen
          obsBits := Fin.snoc st.obsBits false } := by
      change stepState st ((thresholdPolicy E τ).choose t () st.acts (obsScores st ξ) st.obsBits) ξ = _
      rw [hact0]
      unfold stepState
      simp [hsuc, hhal, hgen]
    have htk : k < t + 1 := Nat.lt_succ_of_le (threshStep_ge E τ ξ k)
    by_cases hgt : τ < E.h (ξ k).1
    · have hbit : (ξ k).2 = false := by
        cases hb : (ξ k).2
        · rfl
        · exact absurd ⟨hgt, hb⟩ (hfail k (Nat.lt_succ_self k))
      have hstep_eq : threshStep E τ ξ (k + 1) = t + 2 := by
        simp [threshStep, t, hgt]
      set st1 := runState (thresholdPolicy E τ) () ξ (t + 1)
      have hgc1 : st1.genCount = k + 1 := congrArg State.genCount hst1
      have hvc1 : st1.verCount = st.verCount := congrArg State.verCount hst1
      have hpl1 : st1.pool = insert k st.pool := congrArg State.pool hst1
      have hsuc1 : st1.succeeded = false := congrArg State.succeeded hst1
      have hhal1 : st1.halted = false := congrArg State.halted hst1
      have hrep1 : replayAll st1.acts = (k + 1, st.verCount, insert k st.pool) := by
        have := replayAll_runState (thresholdPolicy E τ) () ξ (t + 1) ⟨hsuc1, hhal1⟩
        rw [this, hgc1, hvc1, hpl1]
      have hact1 : (thresholdPolicy E τ).choose (t + 1) () st1.acts (obsScores st1 ξ) st1.obsBits =
          Action.ver k := by
        dsimp only [thresholdPolicy, thresholdChoose]
        simp only [hrep1]
        have hcond1 : 0 < k + 1 ∧ (k + 1 - 1) ∈ insert k st.pool ∧ k + 1 - 1 < t + 1 := by
          simp [htk]
        rw [dif_pos hcond1]
        have hsc1 : obsScores st1 ξ ⟨k + 1 - 1, hcond1.2.2⟩ = (ξ k).1 := by
          change (if k + 1 - 1 < st1.genCount then (ξ (k + 1 - 1)).1 else 0) = (ξ k).1
          rw [hgc1]
          simp
        rw [hsc1, if_pos hgt]
        simp
      have hst2 : runState (thresholdPolicy E τ) () ξ (t + 2) =
          { genCount := k + 1
            verCount := st.verCount + 1
            pool := (insert k st.pool).erase k
            succeeded := false
            halted := false
            acts := Fin.snoc st1.acts (Action.ver k)
            obsBits := Fin.snoc st1.obsBits false } := by
        change stepState st1
          ((thresholdPolicy E τ).choose (t + 1) () st1.acts (obsScores st1 ξ) st1.obsBits) ξ = _
        rw [hact1]
        unfold stepState
        have hmem1 : k ∈ st1.pool := by rw [hpl1]; exact Finset.mem_insert_self k st.pool
        have hnotstop1 : ¬((st1.succeeded || st1.halted) = true) := by simp [hsuc1, hhal1]
        rw [if_neg hnotstop1]
        dsimp only
        rw [if_pos hmem1, hgc1, hvc1, hpl1, hbit]
      rw [hstep_eq, hst2]
      refine ⟨rfl, ?_, rfl, rfl, ?_⟩
      · rw [Finset.sum_range_succ, hver, if_pos hgt]
      · intro _ hmem
        simp at hmem
    · have hstep_eq : threshStep E τ ξ (k + 1) = t + 1 := by
        simp [threshStep, t, hgt]
      rw [hstep_eq, hst1]
      refine ⟨rfl, ?_, rfl, rfl, ?_⟩
      · rw [Finset.sum_range_succ, hver, if_neg hgt]; omega
      · intro _ _
        simpa using hgt

lemma thresholdPolicy_totalCost {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (E : Env) (τ : ℝ)
    (ξ : ℕ → ℝ × Bool) :
    totalCost g v (thresholdPolicy E τ) () ξ =
      ∑' k : ℕ,
        if ∀ j < k, ¬(τ < E.h (ξ j).1 ∧ (ξ j).2 = true) then
          ENNReal.ofReal (g + if τ < E.h (ξ k).1 then v else 0)
        else 0 := by
  by_cases hex : ∃ k : ℕ, τ < E.h (ξ k).1 ∧ (ξ k).2 = true
  · let K := Nat.find hex
    have hK_spec : τ < E.h (ξ K).1 ∧ (ξ K).2 = true := Nat.find_spec hex
    have hK_min : ∀ j < K, ¬(τ < E.h (ξ j).1 ∧ (ξ j).2 = true) :=
      fun j hj => Nat.find_min hex hj
    obtain ⟨hgen, hver, hsuc, hhal, hlast⟩ := thresholdPolicy_trace E τ ξ K hK_min
    set t := threshStep E τ ξ K
    set st := runState (thresholdPolicy E τ) () ξ t
    have hrep : replayAll st.acts = (st.genCount, st.verCount, st.pool) :=
      replayAll_runState (thresholdPolicy E τ) () ξ t ⟨hsuc, hhal⟩
    have hact0 : (thresholdPolicy E τ).choose t () st.acts (obsScores st ξ) st.obsBits =
        Action.gen := by
      dsimp only [thresholdPolicy, thresholdChoose]
      simp only [hrep]
      split_ifs with hcond hgt
      · exfalso
        have hsc : obsScores st ξ ⟨st.genCount - 1, hcond.2.2⟩ = (ξ (K - 1)).1 := by
          have hlt : st.genCount - 1 < st.genCount := by omega
          have h1 : obsScores st ξ ⟨st.genCount - 1, hcond.2.2⟩ = (ξ (st.genCount - 1)).1 := by
            unfold obsScores; simp [hlt]
          rw [h1, hgen]
        rw [hsc] at hgt
        exact hlast (by omega) (by rw [← hgen]; exact hcond.2.1) hgt
      · rfl
      · rfl
    have hst1 : runState (thresholdPolicy E τ) () ξ (t + 1) =
        { genCount := K + 1
          verCount := st.verCount
          pool := insert K st.pool
          succeeded := false
          halted := false
          acts := Fin.snoc st.acts Action.gen
          obsBits := Fin.snoc st.obsBits false } := by
      change stepState st ((thresholdPolicy E τ).choose t () st.acts (obsScores st ξ) st.obsBits) ξ = _
      rw [hact0]; unfold stepState; simp [hsuc, hhal, hgen]
    set st1 := runState (thresholdPolicy E τ) () ξ (t + 1)
    have htK : K < t + 1 := Nat.lt_succ_of_le (threshStep_ge E τ ξ K)
    have hgc1 : st1.genCount = K + 1 := congrArg State.genCount hst1
    have hvc1 : st1.verCount = st.verCount := congrArg State.verCount hst1
    have hpl1 : st1.pool = insert K st.pool := congrArg State.pool hst1
    have hsuc1 : st1.succeeded = false := congrArg State.succeeded hst1
    have hhal1 : st1.halted = false := congrArg State.halted hst1
    have hrep1 : replayAll st1.acts = (K + 1, st.verCount, insert K st.pool) := by
      have := replayAll_runState (thresholdPolicy E τ) () ξ (t + 1) ⟨hsuc1, hhal1⟩
      rw [this, hgc1, hvc1, hpl1]
    have hact1 : (thresholdPolicy E τ).choose (t + 1) () st1.acts (obsScores st1 ξ) st1.obsBits =
        Action.ver K := by
      dsimp only [thresholdPolicy, thresholdChoose]
      simp only [hrep1]
      have hcond1 : 0 < K + 1 ∧ (K + 1 - 1) ∈ insert K st.pool ∧ K + 1 - 1 < t + 1 := by
        simp [htK]
      rw [dif_pos hcond1]
      have hsc1 : obsScores st1 ξ ⟨K + 1 - 1, hcond1.2.2⟩ = (ξ K).1 := by
        change (if K + 1 - 1 < st1.genCount then (ξ (K + 1 - 1)).1 else 0) = (ξ K).1
        rw [hgc1]; simp
      rw [hsc1, if_pos hK_spec.1]; simp
    have hst2 : (runState (thresholdPolicy E τ) () ξ (t + 2)).genCount = K + 1 ∧
        (runState (thresholdPolicy E τ) () ξ (t + 2)).verCount = st.verCount + 1 ∧
        (runState (thresholdPolicy E τ) () ξ (t + 2)).succeeded = true := by
      have heq : runState (thresholdPolicy E τ) () ξ (t + 2) = stepState st1 (Action.ver K) ξ := by
        change stepState st1
          ((thresholdPolicy E τ).choose (t + 1) () st1.acts (obsScores st1 ξ) st1.obsBits) ξ = _
        rw [hact1]
      rw [heq]; unfold stepState
      have hmem1 : K ∈ st1.pool := by rw [hpl1]; exact Finset.mem_insert_self K st.pool
      have hnotstop1 : ¬((st1.succeeded || st1.halted) = true) := by simp [hsuc1, hhal1]
      rw [if_neg hnotstop1]
      dsimp only
      rw [if_pos hmem1, hK_spec.2, hgc1, hvc1]
      exact ⟨rfl, rfl, rfl⟩
    rw [totalCost_eq_of_succeededAt hg.le hv.le _ _ _ hst2.2.2]
    have htsum : (∑' k : ℕ,
        if ∀ j < k, ¬(τ < E.h (ξ j).1 ∧ (ξ j).2 = true) then
          ENNReal.ofReal (g + if τ < E.h (ξ k).1 then v else 0)
        else 0) =
        ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (g + if τ < E.h (ξ k).1 then v else 0) := by
      rw [tsum_eq_sum (s := Finset.range (K + 1))]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hlt : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [if_pos (fun j hj => hK_min j (hj.trans_le hlt))]
      · intro k hk
        have hgt : K < k := Nat.not_lt.mp (by simpa [Finset.mem_range] using hk)
        rw [if_neg]; push_neg; exact ⟨K, hgt, hK_spec⟩
    rw [htsum, ← ENNReal.ofReal_sum_of_nonneg (fun k _ => by split_ifs <;> linarith)]
    congr 1
    unfold cumCost
    rw [hst2.1, hst2.2.1, hver, Finset.sum_range_succ, if_pos hK_spec.1]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    have hsumv : (∑ x ∈ Finset.range K, (if τ < E.h (ξ x).1 then v else 0)) =
        v * ∑ x ∈ Finset.range K, ((if τ < E.h (ξ x).1 then 1 else 0 : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    rw [hsumv]
    ring
  · push_neg at hex
    have hnsuc : ¬ succeededEver (thresholdPolicy E τ) () ξ := by
      rintro ⟨t, ht⟩
      have hle := threshStep_ge E τ ξ t
      have htr := thresholdPolicy_trace E τ ξ t (fun j _ h => hex j h.1 h.2)
      have hsuc_ge := runState_succeeded_mono (thresholdPolicy E τ) () ξ hle ht
      rw [htr.2.2.1] at hsuc_ge
      cases hsuc_ge
    unfold totalCost
    rw [if_neg hnsuc]
    symm
    refine top_unique ?_
    have hge_g : ∀ k : ℕ, ENNReal.ofReal g ≤
        (if ∀ j < k, ¬(τ < E.h (ξ j).1 ∧ (ξ j).2 = true) then
          ENNReal.ofReal (g + if τ < E.h (ξ k).1 then v else 0)
        else 0) := by
      intro k
      rw [if_pos (fun j _ h => hex j h.1 h.2)]
      exact ENNReal.ofReal_le_ofReal (by split_ifs <;> linarith)
    calc (⊤ : ℝ≥0∞)
        = ∑' _ : ℕ, ENNReal.ofReal g :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr hg).ne').symm
      _ ≤ _ := ENNReal.tsum_le_tsum hge_g

theorem thresholdPolicy_expectedCost_eq {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (E : Env) :
    expectedCost g v E (thresholdPolicy E (tauStar g v hg hv E)) =
      ENNReal.ofReal (v / tauStar g v hg hv E) := by
  set τ := tauStar g v hg hv E
  have hτ0 : 0 < τ := tauStar_pos hg hv E
  have hτ1 : τ < 1 := tauStar_lt_one hg hv E
  let A : Set (ℝ × Bool) := {x | τ < E.h x.1 ∧ x.2 = true}
  have hA_meas : MeasurableSet A :=
    (E.h_measurable.comp measurable_fst measurableSet_Ioi).inter
      (measurable_snd (MeasurableSet.singleton true))
  let p : ℝ := ∫ r in {r | τ < E.h r}, E.h r ∂E.D
  let q : ℝ := (E.D {r | τ < E.h r}).toReal
  have hset_meas : MeasurableSet {r | τ < E.h r} := E.h_measurable measurableSet_Ioi
  have hq_pos : 0 < q := tauStar_tail_pos hg hv E
  have hq_le : q ≤ 1 := by
    calc q = (E.D {r | τ < E.h r}).toReal := rfl
      _ ≤ (E.D Set.univ).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
      _ = 1 := by simp
  have hp_gt : τ * q < p := by
    have hdiff : 0 < ∫ r, max (E.h r - τ) 0 ∂E.D := by
      have heq := tauStar_eq hg hv E
      nlinarith [mul_pos hg hτ0]
    have hmax_eq : ∫ r, max (E.h r - τ) 0 ∂E.D = p - τ * q := by
      have hind : (fun r => max (E.h r - τ) 0) =
          ({r | τ < E.h r}).indicator (fun r => E.h r - τ) := by
        funext r
        by_cases hr : τ < E.h r
        · simp [hr, max_eq_left (sub_nonneg.mpr hr.le)]
        · push_neg at hr
          simp [not_lt.mpr hr, max_eq_right (sub_nonpos.mpr hr)]
      rw [hind, integral_indicator hset_meas,
          integral_sub E.h_integrable.integrableOn (integrableOn_const (measure_ne_top _ _)),
          setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    linarith
  have hp_pos : 0 < p := by nlinarith
  have hp_le : p ≤ 1 := by
    calc p = ∫ r in {r | τ < E.h r}, E.h r ∂E.D := rfl
      _ ≤ ∫ r in {r | τ < E.h r}, (1 : ℝ) ∂E.D :=
          setIntegral_mono_on E.h_integrable.integrableOn (integrableOn_const (measure_ne_top _ _))
            hset_meas (fun r _ => E.h_le_one r)
      _ = q := by simp [q, Measure.real]
      _ ≤ 1 := hq_le
  -- Compute candLaw E A = ofReal p and candLaw E Aᶜ = ofReal (1 - p).
  have hcand_A : candLaw E A = ENNReal.ofReal p := by
    have hind : candLaw E A = ∫⁻ x, A.indicator (fun _ => (1 : ℝ≥0∞)) x ∂(candLaw E) := by
      rw [lintegral_indicator hA_meas, lintegral_one, Measure.restrict_apply_univ]
    rw [hind, lintegral_candLaw E (measurable_const.indicator hA_meas)]
    have hfn : (fun r => ENNReal.ofReal (E.h r) * A.indicator (fun _ => (1 : ℝ≥0∞)) (r, true) +
        ENNReal.ofReal (1 - E.h r) * A.indicator (fun _ => (1 : ℝ≥0∞)) (r, false)) =
        ({r | τ < E.h r}).indicator (fun r => ENNReal.ofReal (E.h r)) := by
      funext r
      by_cases hr : τ < E.h r <;> simp [A, hr]
    rw [hfn, lintegral_indicator hset_meas,
        ← ofReal_integral_eq_lintegral_ofReal E.h_integrable.integrableOn
          (ae_of_all _ fun r => E.h_nonneg r)]
  have hcand_Ac : candLaw E Aᶜ = ENNReal.ofReal (1 - p) := by
    have hadd := measure_add_measure_compl (μ := candLaw E) hA_meas
    rw [hcand_A, measure_univ] at hadd
    have h1 : ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
      rw [← ENNReal.ofReal_add hp_pos.le (sub_nonneg.mpr hp_le)]; norm_num
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (hadd.trans h1.symm)
  -- Compute single-candidate expected cost ∫⁻ x, ofReal (g + if τ < h x.1 then v else 0) = ofReal (g + v * q).
  have hstep_cost : ∫⁻ x, ENNReal.ofReal (g + if τ < E.h x.1 then v else 0) ∂(candLaw E) =
      ENNReal.ofReal (g + v * q) := by
    have hm : Measurable (fun x : ℝ × Bool => ENNReal.ofReal (g + if τ < E.h x.1 then v else 0)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.add
        (Measurable.ite (E.h_measurable.comp measurable_fst measurableSet_Ioi)
          measurable_const measurable_const))
    rw [lintegral_candLaw E hm]
    have hfn : (fun r => ENNReal.ofReal (E.h r) * ENNReal.ofReal (g + if τ < E.h r then v else 0) +
        ENNReal.ofReal (1 - E.h r) * ENNReal.ofReal (g + if τ < E.h r then v else 0)) =
        fun r => ENNReal.ofReal g + ({r | τ < E.h r}).indicator (fun _ => ENNReal.ofReal v) r := by
      funext r
      rw [← add_mul, ← ENNReal.ofReal_add (E.h_nonneg r) (E.one_sub_h_nonneg r)]
      simp only [add_sub_cancel, ENNReal.ofReal_one, one_mul]
      by_cases hr : τ < E.h r
      · simp [hr, ENNReal.ofReal_add hg.le hv.le]
      · simp [hr]
    rw [hfn, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_indicator hset_meas, setLIntegral_const,
        ENNReal.ofReal_add hg.le (mul_nonneg hv.le hq_pos.le),
        ENNReal.ofReal_mul hv.le, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  -- Evaluate expectedCost via lintegral_tsum.
  unfold expectedCost jointLaw
  rw [lintegral_prod (f := fun p : (thresholdPolicy E τ).Ω × (ℕ → ℝ × Bool) =>
      totalCost g v (thresholdPolicy E τ) p.1 p.2)
    (measurable_totalCost g v (thresholdPolicy E τ)).aemeasurable]
  change ∫⁻ ω : Unit, (∫⁻ ξ, totalCost g v (thresholdPolicy E τ) ω ξ ∂(streamLaw E)) ∂(Measure.dirac ()) = _
  rw [lintegral_dirac]
  have htc : (fun ξ => totalCost g v (thresholdPolicy E τ) () ξ) =
      fun ξ => ∑' k : ℕ,
        if ∀ j < k, ¬(τ < E.h (ξ j).1 ∧ (ξ j).2 = true) then
          ENNReal.ofReal (g + if τ < E.h (ξ k).1 then v else 0)
        else 0 := by
    funext ξ; exact thresholdPolicy_totalCost hg hv E τ ξ
  rw [htc, lintegral_tsum]
  · have hterm : ∀ k : ℕ,
        ∫⁻ ξ, (if ∀ j < k, ¬(τ < E.h (ξ j).1 ∧ (ξ j).2 = true) then
          ENNReal.ofReal (g + if τ < E.h (ξ k).1 then v else 0) else 0) ∂(streamLaw E) =
        ENNReal.ofReal (1 - p) ^ k * ENNReal.ofReal (g + v * q) := by
      intro k
      let fk : (ℕ → ℝ × Bool) → ℝ≥0∞ := fun ξ =>
        if ∀ j < k, ¬(τ < E.h (ξ j).1 ∧ (ξ j).2 = true) then
          ENNReal.ofReal (g + if τ < E.h (ξ k).1 then v else 0)
        else 0
      have hfk_meas : Measurable fk := by
        have hset : MeasurableSet {ξ : ℕ → ℝ × Bool | ∀ j < k, ξ j ∉ A} := by
          have : {ξ : ℕ → ℝ × Bool | ∀ j < k, ξ j ∉ A} =
              ⋂ j ∈ Finset.range k, (fun ξ : ℕ → ℝ × Bool => ξ j) ⁻¹' Aᶜ := by
            ext ξ; simp
          rw [this]
          exact MeasurableSet.biInter (Finset.countable_toSet _) fun j _ =>
            measurable_pi_apply j hA_meas.compl
        exact Measurable.ite hset
          (ENNReal.measurable_ofReal.comp (measurable_const.add
            (Measurable.ite (E.h_measurable.comp (measurable_fst.comp (measurable_pi_apply k))
              measurableSet_Ioi) measurable_const measurable_const)))
          measurable_const
      have hfk_dep : ∀ ξ ξ', (∀ j < k + 1, ξ j = ξ' j) → fk ξ = fk ξ' := by
        intro ξ ξ' hagree
        dsimp only [fk]
        have h1 : (∀ j < k, ¬(τ < E.h (ξ j).1 ∧ (ξ j).2 = true)) ↔
            (∀ j < k, ¬(τ < E.h (ξ' j).1 ∧ (ξ' j).2 = true)) := by
          constructor <;> intro h j hj
          · rw [← hagree j (hj.trans (Nat.lt_succ_self k))]; exact h j hj
          · rw [hagree j (hj.trans (Nat.lt_succ_self k))]; exact h j hj
        simp only [h1, hagree k (Nat.lt_succ_self k)]
      change ∫⁻ ξ, fk ξ ∂(streamLaw E) = _
      rw [lintegral_streamLaw_of_depends_prefix E (k + 1) hfk_meas hfk_dep,
          lintegral_pi_split_coord E k (Fin.last k)
            (G := fun y => fk (extendFin (k + 1) y))
            (hfk_meas.comp (measurable_extendFin (k + 1)))]
      have hinner : ∀ rest : Fin k → ℝ × Bool,
          ∫⁻ x, fk (extendFin (k + 1) (Fin.insertNth (Fin.last k) x rest)) ∂(candLaw E) =
          (if ∀ j : Fin k, rest j ∉ A then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (g + v * q) := by
        intro rest
        have hcond : ∀ x : ℝ × Bool,
            (∀ j < k, ¬(τ < E.h (extendFin (k + 1) (Fin.insertNth (Fin.last k) x rest) j).1 ∧
              (extendFin (k + 1) (Fin.insertNth (Fin.last k) x rest) j).2 = true)) ↔
            (∀ j : Fin k, rest j ∉ A) := by
          intro x
          constructor
          · intro h j
            have hlt : j.1 < k + 1 := j.2.trans (Nat.lt_succ_self k)
            have hval : extendFin (k + 1) (Fin.insertNth (Fin.last k) x rest) j.1 = rest j := by
              simp only [extendFin, hlt, ↓reduceDIte]
              have hcast : (⟨j.1, hlt⟩ : Fin (k + 1)) = (Fin.last k).succAbove j := by
                ext; simp [Fin.succAbove_last]
              rw [hcast, Fin.insertNth_apply_succAbove]
            have := h j.1 j.2
            rwa [hval] at this
          · intro h j hj
            have hlt : j < k + 1 := hj.trans (Nat.lt_succ_self k)
            have hval : extendFin (k + 1) (Fin.insertNth (Fin.last k) x rest) j = rest ⟨j, hj⟩ := by
              simp only [extendFin, hlt, ↓reduceDIte]
              have hcast : (⟨j, hlt⟩ : Fin (k + 1)) = (Fin.last k).succAbove ⟨j, hj⟩ := by
                ext; simp [Fin.succAbove_last]
              rw [hcast, Fin.insertNth_apply_succAbove]
            rw [hval]; exact h ⟨j, hj⟩
        have hlast : ∀ x : ℝ × Bool,
            extendFin (k + 1) (Fin.insertNth (Fin.last k) x rest) k = x := by
          intro x
          simp only [extendFin, Nat.lt_succ_self k, ↓reduceDIte]
          exact Fin.insertNth_apply_same (α := fun _ => ℝ × Bool) (Fin.last k) x rest
        by_cases hrest : ∀ j : Fin k, rest j ∉ A
        · have hfn : (fun x => fk (extendFin (k + 1) (Fin.insertNth (Fin.last k) x rest))) =
              fun x => ENNReal.ofReal (g + if τ < E.h x.1 then v else 0) := by
            funext x; dsimp only [fk]; rw [if_pos ((hcond x).mpr hrest), hlast x]
          rw [hfn, if_pos hrest, one_mul, hstep_cost]
        · have hfn : (fun x => fk (extendFin (k + 1) (Fin.insertNth (Fin.last k) x rest))) =
              fun _ => (0 : ℝ≥0∞) := by
            funext x; dsimp only [fk]; rw [if_neg (fun h => hrest ((hcond x).mp h))]
          rw [hfn, if_neg hrest, zero_mul, lintegral_zero]
      simp_rw [hinner]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      have hprob : ∫⁻ rest : Fin k → ℝ × Bool, (if ∀ j : Fin k, rest j ∉ A then (1 : ℝ≥0∞) else 0)
          ∂(Measure.pi fun _ : Fin k => candLaw E) = ENNReal.ofReal (1 - p) ^ k := by
        have hind : (fun rest : Fin k → ℝ × Bool => if ∀ j : Fin k, rest j ∉ A then (1 : ℝ≥0∞) else 0) =
            (Set.univ.pi (fun _ : Fin k => Aᶜ)).indicator (fun _ => (1 : ℝ≥0∞)) := by
          funext rest
          by_cases h : ∀ j : Fin k, rest j ∉ A <;> simp [h]
        rw [hind, lintegral_indicator (MeasurableSet.univ_pi fun _ => hA_meas.compl),
            lintegral_one, Measure.restrict_apply_univ, Measure.pi_pi]
        simp [hcand_Ac]
      rw [hprob]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    have h1sub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 - p) = ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hp_le)]
      norm_num
    rw [h1sub, mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hp_pos]
    congr 1
    -- Algebra: (g + v * q) / p = v / τ from v * (p - τ * q) = g * τ.
    have hmax_eq : ∫ r, max (E.h r - τ) 0 ∂E.D = p - τ * q := by
      have hind : (fun r => max (E.h r - τ) 0) =
          ({r | τ < E.h r}).indicator (fun r => E.h r - τ) := by
        funext r
        by_cases hr : τ < E.h r
        · simp [hr, max_eq_left (sub_nonneg.mpr hr.le)]
        · push_neg at hr
          simp [not_lt.mpr hr, max_eq_right (sub_nonpos.mpr hr)]
      rw [hind, integral_indicator hset_meas,
          integral_sub E.h_integrable.integrableOn (integrableOn_const (measure_ne_top _ _)),
          setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    have heq := tauStar_eq hg hv E
    rw [hmax_eq] at heq
    field_simp [hp_pos.ne', hτ0.ne']
    linarith
  · intro k
    have hset : MeasurableSet {ξ : ℕ → ℝ × Bool | ∀ j < k, ξ j ∉ A} := by
      have : {ξ : ℕ → ℝ × Bool | ∀ j < k, ξ j ∉ A} =
          ⋂ j ∈ Finset.range k, (fun ξ : ℕ → ℝ × Bool => ξ j) ⁻¹' Aᶜ := by
        ext ξ; simp
      rw [this]
      exact MeasurableSet.biInter (Finset.countable_toSet _) fun j _ =>
        measurable_pi_apply j hA_meas.compl
    exact (Measurable.ite hset
      (ENNReal.measurable_ofReal.comp (measurable_const.add
        (Measurable.ite (E.h_measurable.comp (measurable_fst.comp (measurable_pi_apply k))
          measurableSet_Ioi) measurable_const measurable_const)))
      measurable_const).aemeasurable

-- Main Theorem of Part I (Proposition 1): J★(D, h; g, v) = v / τ★.
theorem JStarInf_eq {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (E : Env) :
    JStarInf g v E = ENNReal.ofReal (v / tauStar g v hg hv E) := by
  refine le_antisymm ?_ ?_
  · calc JStarInf g v E
        ≤ expectedCost g v E (thresholdPolicy E (tauStar g v hg hv E)) :=
          iInf_le _ _
      _ = ENNReal.ofReal (v / tauStar g v hg hv E) :=
          thresholdPolicy_expectedCost_eq hg hv E
  · exact le_iInf fun π => submartingale_lower_bound hg hv E π

-- ============================================================================
-- Part II: Matching Upper Bounds -- Randomized Best-of-M and Deterministic Best-of-ceil(v/g) (Theorem 4)
-- ============================================================================

-- Section 1: Tail Probability and Layer-Cake Identities

def tailProb (E : Env) (t : ℝ) : ℝ :=
  (E.D {r | t < E.h r}).toReal

lemma tailProb_nonneg (E : Env) (t : ℝ) : 0 ≤ tailProb E t :=
  ENNReal.toReal_nonneg

lemma tailProb_le_one (E : Env) (t : ℝ) : tailProb E t ≤ 1 := by
  unfold tailProb
  calc (E.D {r | t < E.h r}).toReal
      ≤ (E.D Set.univ).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
    _ = 1 := by simp

lemma tailProb_antitone (E : Env) : Antitone (tailProb E) := by
  intro t₁ t₂ hle
  unfold tailProb
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun r hr => ?_)
  exact hle.trans_lt hr

lemma tailProb_measurable (E : Env) : Measurable (tailProb E) :=
  (tailProb_antitone E).measurable

lemma tailProb_eq_zero_of_one_le (E : Env) {t : ℝ} (ht : 1 ≤ t) : tailProb E t = 0 := by
  unfold tailProb
  have hemp : {r | t < E.h r} = ∅ := by
    ext r; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (E.h_le_one r).trans ht
  rw [hemp, measure_empty, ENNReal.toReal_zero]

lemma integral_max_h_sub_eq_tailProb (E : Env) {τ : ℝ} (_ : 0 ≤ τ) (_ : τ ≤ 1) :
    ∫ r, max (E.h r - τ) 0 ∂E.D = ∫ t in Set.Ioo τ 1, tailProb E t := by
  have hint : Integrable (fun r => max (E.h r - τ) 0) E.D := integrable_max_h_sub E τ
  have hnn : 0 ≤ᵐ[E.D] fun r => max (E.h r - τ) 0 := ae_of_all _ fun _ => le_max_right _ _
  rw [Integrable.integral_eq_integral_meas_lt hint hnn]
  simp only [Measure.real]
  have hmeas_eq : ∀ u : ℝ, 0 < u →
      (E.D {r | u < max (E.h r - τ) 0}).toReal = tailProb E (τ + u) := by
    intro u hu
    unfold tailProb
    congr 2
    ext r
    simp only [Set.mem_setOf_eq, lt_max_iff]
    constructor
    · rintro (h | h)
      · linarith
      · linarith
    · intro h; left; linarith
  have h1 : ∫ u in Set.Ioi (0 : ℝ), (E.D {r | u < max (E.h r - τ) 0}).toReal =
      ∫ u in Set.Ioi (0 : ℝ), tailProb E (τ + u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => hmeas_eq u hu
  rw [h1]
  have h2 : ∫ u in Set.Ioi (0 : ℝ), tailProb E (τ + u) =
      ∫ u in Set.Ioo (0 : ℝ) (1 - τ), tailProb E (τ + u) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    by_cases h1 : 0 < u
    · by_cases h2 : u < 1 - τ
      · simp [Set.mem_Ioi, Set.mem_Ioo, h1, h2]
      · push_neg at h2
        have hge : 1 ≤ τ + u := by linarith
        simp [Set.mem_Ioi, Set.mem_Ioo, h1, not_lt.mpr h2, tailProb_eq_zero_of_one_le E hge]
    · simp [Set.mem_Ioi, Set.mem_Ioo, h1]
  rw [h2]
  have htrans : (∫ t in Set.Ioo τ 1, tailProb E t) =
      ∫ u in Set.Ioo (0 : ℝ) (1 - τ), tailProb E (τ + u) := by
    have himg : (fun u : ℝ => τ + u) '' Set.Ioo (0 : ℝ) (1 - τ) = Set.Ioo τ 1 := by
      ext t; simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩; constructor <;> linarith
      · rintro ⟨ht0, ht1⟩; exact ⟨t - τ, ⟨by linarith, by linarith⟩, by ring⟩
    rw [← himg]
    have hinv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Set.Ioo (0 : ℝ) (1 - τ)) measurableSet_Ioo
      (f := fun u : ℝ => τ + u) (f' := fun _ => (1 : ℝ))
      (fun u _ => (hasDerivAt_const u τ |>.add (hasDerivAt_id u)).hasDerivWithinAt |>.congr_deriv (by ring))
      (fun u₁ _ u₂ _ h => by linarith)
      (tailProb E)
    simpa using hinv
  exact htrans.symm

-- Section 2: Two-Point Function phiTwoPt, Lemma 2, and Lemma 3

def phiTwoPt (k : ℕ) (θ r : ℝ) : ℝ :=
  (1 - θ) * (1 - (1 - r) ^ k) + θ * (1 - (1 - r) ^ (k + 1))

lemma phiTwoPt_eq (k : ℕ) (θ r : ℝ) :
    phiTwoPt k θ r = 1 - (1 - r) ^ k * (1 - θ * r) := by
  unfold phiTwoPt; rw [pow_succ]; ring

lemma phiTwoPt_nonneg {k : ℕ} {θ r : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 ≤ phiTwoPt k θ r := by
  rw [phiTwoPt_eq]
  have h1 : (1 - r) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h2 : 0 ≤ (1 - r) ^ k := pow_nonneg (by linarith) k
  have h3 : 1 - θ * r ≤ 1 := by nlinarith
  have h4 : 0 ≤ 1 - θ * r := by nlinarith
  nlinarith

lemma phiTwoPt_le_one {k : ℕ} {θ r : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (_ : 0 ≤ r) (hr1 : r ≤ 1) : phiTwoPt k θ r ≤ 1 := by
  rw [phiTwoPt_eq]
  have h2 : 0 ≤ (1 - r) ^ k := pow_nonneg (by linarith) k
  have h4 : 0 ≤ 1 - θ * r := by nlinarith
  nlinarith

lemma phiTwoPt_mono {k : ℕ} {θ r₁ r₂ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (_ : 0 ≤ r₁) (hle : r₁ ≤ r₂) (hr2 : r₂ ≤ 1) :
    phiTwoPt k θ r₁ ≤ phiTwoPt k θ r₂ := by
  rw [phiTwoPt_eq, phiTwoPt_eq]
  have ha : 0 ≤ 1 - r₂ := by linarith
  have hb : 1 - r₂ ≤ 1 - r₁ := by linarith
  have hp : (1 - r₂) ^ k ≤ (1 - r₁) ^ k := pow_le_pow_left₀ ha hb k
  have hq : 1 - θ * r₂ ≤ 1 - θ * r₁ := by nlinarith
  have hq0 : 0 ≤ 1 - θ * r₂ := by nlinarith
  have hp0 : 0 ≤ (1 - r₁) ^ k := pow_nonneg (by linarith) k
  have hmul : (1 - r₂) ^ k * (1 - θ * r₂) ≤ (1 - r₁) ^ k * (1 - θ * r₁) :=
    mul_le_mul hp hq hq0 hp0
  linarith

lemma phiTwoPt_factor (k : ℕ) (θ r : ℝ) :
    phiTwoPt k θ r =
      r * ((1 - θ) * ∑ j ∈ Finset.range k, (1 - r) ^ j +
           θ * ∑ j ∈ Finset.range (k + 1), (1 - r) ^ j) := by
  have hgeom : ∀ m : ℕ, 1 - (1 - r) ^ m = r * ∑ j ∈ Finset.range m, (1 - r) ^ j := by
    intro m
    have h := mul_geom_sum (1 - r) m
    have heq : 1 - r - 1 = -r := by ring
    rw [heq] at h
    linarith
  unfold phiTwoPt
  rw [hgeom k, hgeom (k + 1)]
  ring

lemma phiTwoPt_secant_ge {k : ℕ} {θ r r₀ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hr0_pos : 0 < r₀) (hr0_le : r₀ ≤ 1) (hr_nn : 0 ≤ r) (hr_le : r ≤ r₀) :
    phiTwoPt k θ r₀ / r₀ * r ≤ phiTwoPt k θ r := by
  rw [phiTwoPt_factor k θ r₀, phiTwoPt_factor k θ r]
  rw [mul_div_cancel_left₀ _ hr0_pos.ne']
  rw [mul_comm _ r]
  refine mul_le_mul_of_nonneg_left ?_ hr_nn
  have hsum_le : ∀ m : ℕ, ∑ j ∈ Finset.range m, (1 - r₀) ^ j ≤ ∑ j ∈ Finset.range m, (1 - r) ^ j := by
    intro m
    refine Finset.sum_le_sum fun j _ => ?_
    exact pow_le_pow_left₀ (by linarith) (by linarith) j
  have h1 := hsum_le k
  have h2 := hsum_le (k + 1)
  nlinarith

-- Lemma 3: Three-factor exponential inequality.
lemma three_factor_ineq {k : ℕ} (hk : 1 ≤ k) {θ r : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ((k : ℝ) + θ) / (1 + ((k : ℝ) + θ - 1) * r) ≤ phiTwoPt k θ r / r := by
  have hden_pos : 0 < 1 + ((k : ℝ) + θ - 1) * r := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    nlinarith
  by_cases hr_eq : r = 1
  · subst hr_eq
    have h1 : phiTwoPt k θ 1 = 1 := by
      rw [phiTwoPt_eq]
      have hk0 : k ≠ 0 := by omega
      rw [sub_self, zero_pow hk0]
      ring
    rw [h1, div_one, div_le_one hden_pos]
    linarith
  · have hr_lt : r < 1 := lt_of_le_of_ne hr1 hr_eq
    have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    have h1mtr_pos : 0 < 1 - θ * r := by nlinarith
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub hk |>.trans (by simp)
    have hf1 : (1 - r) ^ (k - 1) ≤ Real.exp (-(((k - 1 : ℕ) : ℝ) * r)) := by
      have hbase : 1 - r ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
      calc (1 - r) ^ (k - 1)
          ≤ (Real.exp (-r)) ^ (k - 1) := pow_le_pow_left₀ h1mr_pos.le hbase (k - 1)
        _ = Real.exp (((k - 1 : ℕ) : ℝ) * (-r)) := (Real.exp_nat_mul (-r) (k - 1)).symm
        _ = Real.exp (-(((k - 1 : ℕ) : ℝ) * r)) := by ring_nf
    have hf2 : 1 - θ * r ≤ Real.exp (-(θ * r)) := by
      linarith [Real.add_one_le_exp (-(θ * r))]
    have hf3 : 1 + ((k : ℝ) + θ - 1) * r ≤ Real.exp (((k : ℝ) + θ - 1) * r) := by
      linarith [Real.add_one_le_exp (((k : ℝ) + θ - 1) * r)]
    have hprod : (1 - r) ^ (k - 1) * (1 - θ * r) * (1 + ((k : ℝ) + θ - 1) * r) ≤ 1 := by
      calc (1 - r) ^ (k - 1) * (1 - θ * r) * (1 + ((k : ℝ) + θ - 1) * r)
          ≤ Real.exp (-(((k - 1 : ℕ) : ℝ) * r)) * Real.exp (-(θ * r)) *
              Real.exp (((k : ℝ) + θ - 1) * r) := by
            have h12 : (1 - r) ^ (k - 1) * (1 - θ * r) ≤
                Real.exp (-(((k - 1 : ℕ) : ℝ) * r)) * Real.exp (-(θ * r)) :=
              mul_le_mul hf1 hf2 h1mtr_pos.le (Real.exp_pos _).le
            exact mul_le_mul h12 hf3 hden_pos.le
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = Real.exp (-(((k - 1 : ℕ) : ℝ) * r) + -(θ * r) + ((k : ℝ) + θ - 1) * r) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ = Real.exp 0 := by rw [hk_cast]; congr 1; ring
        _ = 1 := Real.exp_zero
    have hpow : (1 - r) ^ k = (1 - r) * (1 - r) ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hbound : (1 - r) ^ k * (1 - θ * r) * (1 + ((k : ℝ) + θ - 1) * r) ≤ 1 - r := by
      rw [hpow]
      calc (1 - r) * (1 - r) ^ (k - 1) * (1 - θ * r) * (1 + ((k : ℝ) + θ - 1) * r)
          = (1 - r) * ((1 - r) ^ (k - 1) * (1 - θ * r) * (1 + ((k : ℝ) + θ - 1) * r)) := by ring
        _ ≤ (1 - r) * 1 := mul_le_mul_of_nonneg_left hprod h1mr_pos.le
        _ = 1 - r := mul_one _
    have hphi : ((k : ℝ) + θ) * r ≤ phiTwoPt k θ r * (1 + ((k : ℝ) + θ - 1) * r) := by
      rw [phiTwoPt_eq]
      nlinarith
    rw [div_le_div_iff₀ hden_pos hr0]
    linarith

-- Lemma 2: Tail-integral reduction for phiTwoPt.
lemma tail_integral_reduction {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (E : Env)
    {k : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let τ := tauStar g v hg hv E
    let r₀ := tailProb E τ
    τ / v * (phiTwoPt k θ r₀ / r₀) * (g + v * r₀) ≤
      ∫ t in Set.Ioo (0 : ℝ) 1, phiTwoPt k θ (tailProb E t) := by
  set τ := tauStar g v hg hv E
  set r₀ := tailProb E τ
  have hτ0 : 0 < τ := tauStar_pos hg hv E
  have hτ1 : τ < 1 := tauStar_lt_one hg hv E
  have hr₀_pos : 0 < r₀ := tauStar_tail_pos hg hv E
  have hr₀_le : r₀ ≤ 1 := tailProb_le_one E τ
  have hmeas_phi : Measurable (fun t => phiTwoPt k θ (tailProb E t)) := by
    have hpoly : Measurable (fun r : ℝ => 1 - (1 - r) ^ k * (1 - θ * r)) := by
      fun_prop
    have heq : (fun t => phiTwoPt k θ (tailProb E t)) =
        (fun r => 1 - (1 - r) ^ k * (1 - θ * r)) ∘ tailProb E := by
      funext t; exact phiTwoPt_eq k θ (tailProb E t)
    rw [heq]
    exact hpoly.comp (tailProb_measurable E)
  have hint_on : ∀ a b : ℝ, IntegrableOn (fun t => phiTwoPt k θ (tailProb E t)) (Set.Ioo a b) volume := by
    intro a b
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound hmeas_phi.aestronglyMeasurable 1 (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (phiTwoPt_nonneg hθ0 hθ1 (tailProb_nonneg E t) (tailProb_le_one E t))]
    exact phiTwoPt_le_one hθ0 hθ1 (tailProb_nonneg E t) (tailProb_le_one E t)
  -- Split Ioo 0 1 into Ioo 0 τ and Ioo τ 1 (differing by the null set {τ}).
  have hsplit : ∫ t in Set.Ioo (0 : ℝ) 1, phiTwoPt k θ (tailProb E t) =
      (∫ t in Set.Ioo (0 : ℝ) τ, phiTwoPt k θ (tailProb E t)) +
      (∫ t in Set.Ioo τ 1, phiTwoPt k θ (tailProb E t)) := by
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) τ) (Set.Ioo τ 1) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_gt ht1.2 ht2.1
    have hae : (Set.Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] ((Set.Ioo (0 : ℝ) τ ∪ Set.Ioo τ 1) : Set ℝ) := by
      have hdiff : (Set.Ioo (0 : ℝ) 1) \ ((Set.Ioo (0 : ℝ) τ : Set ℝ) ∪ Set.Ioo τ 1) ⊆ {τ} := by
        intro t ht
        simp only [Set.mem_diff, Set.mem_Ioo, Set.mem_union, not_or, not_and, not_lt] at ht
        have h1 : τ ≤ t := ht.2.1 ht.1.1
        have h2 : t ≤ τ := not_lt.mp fun hlt => not_lt.mpr (ht.2.2 hlt) ht.1.2
        exact le_antisymm h2 h1
      have hsub : (Set.Ioo (0 : ℝ) τ : Set ℝ) ∪ Set.Ioo τ 1 ⊆ Set.Ioo (0 : ℝ) 1 := by
        rintro t (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hτ1⟩
        · exact ⟨hτ0.trans h1, h2⟩
      exact EventuallyEq.symm (ae_eq_set.mpr
        ⟨measure_mono_null (Set.diff_eq_empty.mpr hsub ▸ Subset.rfl) measure_empty,
         measure_mono_null hdiff (measure_singleton τ)⟩)
    rw [setIntegral_congr_set hae,
        setIntegral_union hdisj measurableSet_Ioo (hint_on 0 τ) (hint_on τ 1)]
  -- Part 1: integral over (0, τ) ≥ τ * phiTwoPt k θ r₀.
  have hp1 : τ * phiTwoPt k θ r₀ ≤ ∫ t in Set.Ioo (0 : ℝ) τ, phiTwoPt k θ (tailProb E t) := by
    have h1 : ∫ t in Set.Ioo (0 : ℝ) τ, phiTwoPt k θ r₀ ≤
        ∫ t in Set.Ioo (0 : ℝ) τ, phiTwoPt k θ (tailProb E t) := by
      refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        (hint_on 0 τ) measurableSet_Ioo fun t ht => ?_
      exact phiTwoPt_mono hθ0 hθ1 hr₀_pos.le (tailProb_antitone E ht.2.le) (tailProb_le_one E t)
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith), sub_zero] at h1
    exact h1
  -- Part 2: integral over (τ, 1) ≥ (phiTwoPt k θ r₀ / r₀) * (g * τ / v).
  have hp2 : phiTwoPt k θ r₀ / r₀ * (g * τ / v) ≤
      ∫ t in Set.Ioo τ 1, phiTwoPt k θ (tailProb E t) := by
    have htail_int : ∫ t in Set.Ioo τ 1, tailProb E t = g * τ / v := by
      rw [← integral_max_h_sub_eq_tailProb E hτ0.le hτ1.le]
      have heq := tauStar_eq hg hv E
      field_simp [hv.ne']
      linarith
    have hint_tail : IntegrableOn (tailProb E) (Set.Ioo τ 1) volume := by
      haveI : IsFiniteMeasure (volume.restrict (Set.Ioo τ 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.of_bound (tailProb_measurable E).aestronglyMeasurable 1 (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (tailProb_nonneg E t)]
      exact tailProb_le_one E t
    calc phiTwoPt k θ r₀ / r₀ * (g * τ / v)
        = ∫ t in Set.Ioo τ 1, (phiTwoPt k θ r₀ / r₀ * tailProb E t) := by
          rw [integral_const_mul, htail_int]
      _ ≤ ∫ t in Set.Ioo τ 1, phiTwoPt k θ (tailProb E t) := by
          refine setIntegral_mono_on (hint_tail.const_mul _) (hint_on τ 1) measurableSet_Ioo fun t ht => ?_
          exact phiTwoPt_secant_ge hθ0 hθ1 hr₀_pos hr₀_le (tailProb_nonneg E t)
            (tailProb_antitone E ht.1.le)
  rw [hsplit]
  have halg : τ / v * (phiTwoPt k θ r₀ / r₀) * (g + v * r₀) =
      τ * phiTwoPt k θ r₀ + phiTwoPt k θ r₀ / r₀ * (g * τ / v) := by
    field_simp [hv.ne', hr₀_pos.ne']
    ring
  linarith

-- Section 3: Argmax Selection and Single-Block Success Probability pMax

def pMax (E : Env) (m : ℕ) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, (1 - (1 - tailProb E t) ^ m)

lemma pMax_nonneg (E : Env) (m : ℕ) : 0 ≤ pMax E m := by
  unfold pMax
  refine setIntegral_nonneg measurableSet_Ioo fun t _ => ?_
  have h1 : (1 - tailProb E t) ^ m ≤ 1 :=
    pow_le_one₀ (by linarith [tailProb_le_one E t]) (by linarith [tailProb_nonneg E t])
  linarith

lemma pMax_le_one (E : Env) (m : ℕ) : pMax E m ≤ 1 := by
  unfold pMax
  have hmeas : Measurable (fun t => 1 - (1 - tailProb E t) ^ m) := by
    have hpoly : Measurable (fun r : ℝ => 1 - (1 - r) ^ m) := by fun_prop
    exact hpoly.comp (tailProb_measurable E)
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hint : IntegrableOn (fun t => 1 - (1 - tailProb E t) ^ m) (Set.Ioo (0 : ℝ) 1) volume := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun t => ?_)
    have h0 : 0 ≤ (1 - tailProb E t) ^ m := pow_nonneg (by linarith [tailProb_le_one E t]) m
    have h1 : (1 - tailProb E t) ^ m ≤ 1 :=
      pow_le_one₀ (by linarith [tailProb_le_one E t]) (by linarith [tailProb_nonneg E t])
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  calc ∫ t in Set.Ioo (0 : ℝ) 1, (1 - (1 - tailProb E t) ^ m)
      ≤ ∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ) := by
        refine setIntegral_mono_on hint (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioo fun t _ => ?_
        have h0 : 0 ≤ (1 - tailProb E t) ^ m := pow_nonneg (by linarith [tailProb_le_one E t]) m
        linarith
    _ = 1 := by simp [Measure.real]

-- Deterministic smallest-index argmax on Fin m (m ≥ 1).
def argmaxFin : (m : ℕ) → 0 < m → (Fin m → ℝ) → Fin m
  | 0, hm, _ => absurd hm (Nat.lt_irrefl 0)
  | 1, _, _ => ⟨0, Nat.zero_lt_one⟩
  | m + 2, _, s =>
    let prev := argmaxFin (m + 1) (Nat.succ_pos m) (fun j => s j.castSucc)
    if s prev.castSucc < s (Fin.last (m + 1)) then Fin.last (m + 1) else prev.castSucc

lemma argmaxFin_is_max : ∀ (m : ℕ) (hm : 0 < m) (s : Fin m → ℝ) (j : Fin m),
    s j ≤ s (argmaxFin m hm s)
  | 0, hm, _, _ => absurd hm (Nat.lt_irrefl 0)
  | 1, _, s, j => by
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
    rw [hj]; exact le_rfl
  | m + 2, _, s, j => by
    dsimp only [argmaxFin]
    set prev := argmaxFin (m + 1) (Nat.succ_pos m) (fun i => s i.castSucc)
    have hih : ∀ i : Fin (m + 1), s i.castSucc ≤ s prev.castSucc :=
      fun i => argmaxFin_is_max (m + 1) (Nat.succ_pos m) (fun k => s k.castSucc) i
    split_ifs with hlt
    · refine Fin.lastCases le_rfl (fun i => (hih i).trans hlt.le) j
    · push_neg at hlt
      refine Fin.lastCases hlt hih j

lemma measurable_argmaxFin : ∀ (m : ℕ) (hm : 0 < m), Measurable (argmaxFin m hm)
  | 0, hm => absurd hm (Nat.lt_irrefl 0)
  | 1, _ => measurable_const
  | m + 2, _ => by
    have hprev : Measurable (fun s : Fin (m + 2) → ℝ =>
        argmaxFin (m + 1) (Nat.succ_pos m) (fun j => s j.castSucc)) :=
      (measurable_argmaxFin (m + 1) (Nat.succ_pos m)).comp
        (measurable_pi_lambda _ fun j => measurable_pi_apply j.castSucc)
    have hval_prev : Measurable (fun s : Fin (m + 2) → ℝ =>
        s (argmaxFin (m + 1) (Nat.succ_pos m) (fun j => s j.castSucc)).castSucc) := by
      have hpair : Measurable (fun p : Fin (m + 1) × (Fin (m + 2) → ℝ) => p.2 p.1.castSucc) :=
        measurable_from_prod_countable_right fun idx => measurable_pi_apply idx.castSucc
      exact hpair.comp (hprev.prodMk measurable_id)
    have hset : MeasurableSet {s : Fin (m + 2) → ℝ |
        s (argmaxFin (m + 1) (Nat.succ_pos m) (fun j => s j.castSucc)).castSucc <
        s (Fin.last (m + 1))} :=
      measurableSet_lt hval_prev (measurable_pi_apply (Fin.last (m + 1)))
    exact Measurable.ite hset measurable_const ((measurable_of_countable Fin.castSucc).comp hprev)

lemma argmaxFin_congr {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm : m₁ = m₂)
    (s₁ : Fin m₁ → ℝ) (s₂ : Fin m₂ → ℝ)
    (hs : ∀ (i : ℕ) (h1 : i < m₁) (h2 : i < m₂), s₁ ⟨i, h1⟩ = s₂ ⟨i, h2⟩) :
    (argmaxFin m₁ hm₁ s₁).1 = (argmaxFin m₂ hm₂ s₂).1 := by
  subst hm
  have heq : s₁ = s₂ := funext fun j => hs j.1 j.2 j.2
  rw [heq]

lemma monotone_h_argmaxFin {m : ℕ} (hm : 0 < m) (E : Env) (s : Fin m → ℝ) :
    E.h (s (argmaxFin m hm s)) =
      Finset.univ.sup' (by haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; exact Finset.univ_nonempty)
        (fun j : Fin m => E.h (s j)) := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_sup' (f := fun j : Fin m => E.h (s j)) (Finset.mem_univ (argmaxFin m hm s))
  · exact Finset.sup'_le _ _ fun j _ => E.h_mono (argmaxFin_is_max m hm s j)

def blockWin {m : ℕ} (hm : 0 < m) (y : Fin m → ℝ × Bool) : Prop :=
  (y (argmaxFin m hm (fun j => (y j).1))).2 = true

lemma measurableSet_blockWin {m : ℕ} (hm : 0 < m) :
    MeasurableSet {y : Fin m → ℝ × Bool | blockWin hm y} := by
  have harg : Measurable (fun y : Fin m → ℝ × Bool => argmaxFin m hm (fun j => (y j).1)) :=
    (measurable_argmaxFin m hm).comp (measurable_pi_lambda _ fun j =>
      measurable_fst.comp (measurable_pi_apply j))
  have hbit : Measurable (fun p : Fin m × (Fin m → ℝ × Bool) => (p.2 p.1).2) :=
    measurable_from_prod_countable_right fun i => measurable_snd.comp (measurable_pi_apply i)
  exact (hbit.comp (harg.prodMk measurable_id)) (MeasurableSet.singleton true)

-- Exact single-block success probability under Measure.pi (candLaw E) equals pMax E m.
lemma pi_blockWin_eq_pMax (E : Env) {m : ℕ} (hm : 0 < m) :
    (Measure.pi (fun _ : Fin m => candLaw E)) {y | blockWin hm y} =
      ENNReal.ofReal (pMax E m) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set μ_pi := Measure.pi (fun _ : Fin m => candLaw E)
  -- Express as Bochner integral of indicator, decomposed by argmax index i : Fin m.
  have hmeas_win : Measurable (fun y : Fin m → ℝ × Bool => if blockWin hm y then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_blockWin hm) measurable_const measurable_const
  have hind_int : (μ_pi {y | blockWin hm y}).toReal =
      ∫ y, (if blockWin hm y then (1 : ℝ) else 0) ∂μ_pi := by
    have hfn : (fun y : Fin m → ℝ × Bool => if blockWin hm y then (1 : ℝ) else 0) =
        ({y : Fin m → ℝ × Bool | blockWin hm y}).indicator (fun _ => (1 : ℝ)) := by
      funext y; by_cases h : blockWin hm y <;> simp [h]
    rw [hfn, integral_indicator_const _ (measurableSet_blockWin hm), smul_eq_mul, mul_one, Measure.real]
  -- Pointwise decomposition over i : Fin m.
  have hdecomp : ∀ y : Fin m → ℝ × Bool,
      (if blockWin hm y then (1 : ℝ) else 0) =
      ∑ i : Fin m, if argmaxFin m hm (fun j => (y j).1) = i ∧ (y i).2 = true then (1 : ℝ) else 0 := by
    intro y
    set i₀ := argmaxFin m hm (fun j => (y j).1)
    rw [Finset.sum_eq_single i₀]
    · simp [blockWin, i₀]
    · intro b _ hne
      rw [if_neg]; rintro ⟨heq, _⟩; exact hne heq.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Rewrite m = n + 1 to use integral_pi_split_coord.
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have hterm_eq : ∀ i : Fin (n + 1),
      (∫ y, (if argmaxFin (n + 1) hm (fun j => (y j).1) = i ∧ (y i).2 = true then (1 : ℝ) else 0) ∂μ_pi) =
      ∫ y, (if argmaxFin (n + 1) hm (fun j => (y j).1) = i then E.h (y i).1 else 0) ∂μ_pi := by
    intro i
    have harg_m : Measurable (fun y : Fin (n + 1) → ℝ × Bool =>
        argmaxFin (n + 1) hm (fun j => (y j).1)) :=
      (measurable_argmaxFin (n + 1) hm).comp
        (measurable_pi_lambda _ fun j => measurable_fst.comp (measurable_pi_apply j))
    have hset_i : MeasurableSet {y : Fin (n + 1) → ℝ × Bool |
        argmaxFin (n + 1) hm (fun j => (y j).1) = i} :=
      harg_m (MeasurableSet.singleton i)
    have hm1 : Measurable (fun y : Fin (n + 1) → ℝ × Bool =>
        if argmaxFin (n + 1) hm (fun j => (y j).1) = i ∧ (y i).2 = true then (1 : ℝ) else 0) :=
      Measurable.ite (hset_i.inter ((measurable_snd.comp (measurable_pi_apply i))
        (MeasurableSet.singleton true))) measurable_const measurable_const
    have hm2 : Measurable (fun y : Fin (n + 1) → ℝ × Bool =>
        if argmaxFin (n + 1) hm (fun j => (y j).1) = i then E.h (y i).1 else 0) :=
      Measurable.ite hset_i (E.h_measurable.comp (measurable_fst.comp (measurable_pi_apply i)))
        measurable_const
    have hbd1 : ∀ y : Fin (n + 1) → ℝ × Bool,
        ‖if argmaxFin (n + 1) hm (fun j => (y j).1) = i ∧ (y i).2 = true then (1 : ℝ) else 0‖ ≤ 1 := by
      intro y; split_ifs <;> simp
    have hbd2 : ∀ y : Fin (n + 1) → ℝ × Bool,
        ‖if argmaxFin (n + 1) hm (fun j => (y j).1) = i then E.h (y i).1 else 0‖ ≤ 1 := by
      intro y; split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (E.h_nonneg _)]; exact E.h_le_one _
      · simp
    rw [integral_pi_split_coord E n i hm1 hbd1, integral_pi_split_coord E n i hm2 hbd2]
    refine integral_congr_ae (ae_of_all _ fun rest => ?_)
    dsimp only
    have hins_m : Measurable (fun x : ℝ × Bool =>
        Fin.insertNth (α := fun _ => ℝ × Bool) i x rest) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ × Bool) i).symm.measurable.comp
        (f := fun x : ℝ × Bool => (x, rest))
        (measurable_id.prodMk measurable_const)
    rw [integral_candLaw_of_bounded E
          (f := fun x : ℝ × Bool =>
            if argmaxFin (n + 1) hm (fun j => (Fin.insertNth (α := fun _ => ℝ × Bool) i x rest j).1) = i ∧
              (Fin.insertNth (α := fun _ => ℝ × Bool) i x rest i).2 = true then (1 : ℝ) else 0)
          (hm1.comp hins_m) (fun x => hbd1 _),
        integral_candLaw_of_bounded E
          (f := fun x : ℝ × Bool =>
            if argmaxFin (n + 1) hm (fun j => (Fin.insertNth (α := fun _ => ℝ × Bool) i x rest j).1) = i then
              E.h (Fin.insertNth (α := fun _ => ℝ × Bool) i x rest i).1 else 0)
          (hm2.comp hins_m) (fun x => hbd2 _)]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    dsimp only
    have hscores_eq : (fun j : Fin (n + 1) =>
          (Fin.insertNth (α := fun _ => ℝ × Bool) i (r, true) rest j).1) =
        (fun j : Fin (n + 1) =>
          (Fin.insertNth (α := fun _ => ℝ × Bool) i (r, false) rest j).1) := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hji
        rw [← hk]; simp [Fin.insertNth_apply_succAbove]
    have hcoordT : (Fin.insertNth (α := fun _ => ℝ × Bool) i (r, true) rest i) = (r, true) :=
      Fin.insertNth_apply_same (α := fun _ => ℝ × Bool) i (r, true) rest
    have hcoordF : (Fin.insertNth (α := fun _ => ℝ × Bool) i (r, false) rest i) = (r, false) :=
      Fin.insertNth_apply_same (α := fun _ => ℝ × Bool) i (r, false) rest
    rw [hscores_eq, hcoordT, hcoordF]
    by_cases hmax : argmaxFin (n + 1) hm (fun j =>
        (Fin.insertNth (α := fun _ => ℝ × Bool) i (r, false) rest j).1) = i
    · simp [hmax]; ring
    · simp [hmax]
  -- Combine back into ∫ y, max_j E.h (y j).1 ∂μ_pi.
  have hsum_int : ∫ y, (if blockWin hm y then (1 : ℝ) else 0) ∂μ_pi =
      ∫ y, Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) => E.h (y j).1) ∂μ_pi := by
    have harg_m : Measurable (fun y : Fin (n + 1) → ℝ × Bool =>
        argmaxFin (n + 1) hm (fun j => (y j).1)) :=
      (measurable_argmaxFin (n + 1) hm).comp
        (measurable_pi_lambda _ fun j => measurable_fst.comp (measurable_pi_apply j))
    have hint1 : ∀ i : Fin (n + 1), Integrable (fun y : Fin (n + 1) → ℝ × Bool =>
        if argmaxFin (n + 1) hm (fun j => (y j).1) = i ∧ (y i).2 = true then (1 : ℝ) else 0) μ_pi := by
      intro i
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun y => by split_ifs <;> simp)
      exact (Measurable.ite ((harg_m (MeasurableSet.singleton i)).inter
        ((measurable_snd.comp (measurable_pi_apply i)) (MeasurableSet.singleton true)))
        measurable_const measurable_const).aestronglyMeasurable
    have hint2 : ∀ i : Fin (n + 1), Integrable (fun y : Fin (n + 1) → ℝ × Bool =>
        if argmaxFin (n + 1) hm (fun j => (y j).1) = i then E.h (y i).1 else 0) μ_pi := by
      intro i
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun y => by
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg (E.h_nonneg _)]; exact E.h_le_one _
        · simp)
      exact (Measurable.ite (harg_m (MeasurableSet.singleton i))
        (E.h_measurable.comp (measurable_fst.comp (measurable_pi_apply i)))
        measurable_const).aestronglyMeasurable
    calc ∫ y, (if blockWin hm y then (1 : ℝ) else 0) ∂μ_pi
        = ∫ y, ∑ i : Fin (n + 1),
            (if argmaxFin (n + 1) hm (fun j => (y j).1) = i ∧ (y i).2 = true then (1 : ℝ) else 0) ∂μ_pi := by
          refine integral_congr_ae (ae_of_all _ hdecomp)
      _ = ∑ i : Fin (n + 1), ∫ y,
            (if argmaxFin (n + 1) hm (fun j => (y j).1) = i ∧ (y i).2 = true then (1 : ℝ) else 0) ∂μ_pi :=
          integral_finset_sum _ fun i _ => hint1 i
      _ = ∑ i : Fin (n + 1), ∫ y,
            (if argmaxFin (n + 1) hm (fun j => (y j).1) = i then E.h (y i).1 else 0) ∂μ_pi :=
          Finset.sum_congr rfl fun i _ => hterm_eq i
      _ = ∫ y, ∑ i : Fin (n + 1),
            (if argmaxFin (n + 1) hm (fun j => (y j).1) = i then E.h (y i).1 else 0) ∂μ_pi :=
          (integral_finset_sum _ fun i _ => hint2 i).symm
      _ = ∫ y, Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) => E.h (y j).1) ∂μ_pi := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only
          set i₀ := argmaxFin (n + 1) hm (fun j => (y j).1)
          rw [Finset.sum_eq_single i₀]
          · simp only [i₀, ↓reduceIte]
            exact monotone_h_argmaxFin hm E (fun j => (y j).1)
          · intro b _ hne; rw [if_neg (Ne.symm hne)]
          · intro h; exact absurd (Finset.mem_univ _) h
  -- Evaluate the max integral via layer-cake.
  have hmax_eq_pMax :
      ∫ y, Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) => E.h (y j).1) ∂μ_pi =
      pMax E (n + 1) := by
    let M : (Fin (n + 1) → ℝ × Bool) → ℝ :=
      fun y => Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) => E.h (y j).1)
    have hM_meas : Measurable M := by
      refine measurable_of_Iic fun t => ?_
      have heq : M ⁻¹' Set.Iic t = ⋂ j : Fin (n + 1),
          (fun y : Fin (n + 1) → ℝ × Bool => E.h (y j).1) ⁻¹' Set.Iic t := by
        ext y
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, M, Finset.sup'_le_iff,
          Finset.mem_univ, forall_true_left]
      rw [heq]
      exact MeasurableSet.iInter fun j =>
        (E.h_measurable.comp (measurable_fst.comp (measurable_pi_apply j))) measurableSet_Iic
    have hM_nn : ∀ y, 0 ≤ M y := fun y =>
      (E.h_nonneg (y ⟨0, hm⟩).1).trans (Finset.le_sup' (f := fun j => E.h (y j).1) (Finset.mem_univ _))
    have hM_le : ∀ y, M y ≤ 1 := fun y =>
      Finset.sup'_le _ _ fun j _ => E.h_le_one (y j).1
    have hM_int : Integrable M μ_pi :=
      Integrable.of_bound hM_meas.aestronglyMeasurable 1 (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hM_nn y)]; exact hM_le y)
    rw [Integrable.integral_eq_integral_meas_lt hM_int (ae_of_all _ hM_nn)]
    simp only [Measure.real]
    have htail_M : ∀ t : ℝ, 0 < t →
        (μ_pi {y | t < M y}).toReal = 1 - (1 - tailProb E t) ^ (n + 1) := by
      intro t _
      have hcompl_set : {y : Fin (n + 1) → ℝ × Bool | t < M y}ᶜ =
          Set.univ.pi (fun _ : Fin (n + 1) => Prod.fst ⁻¹' {r | E.h r ≤ t}) := by
        ext y
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt, Set.mem_pi, Set.mem_univ,
          forall_true_left, Set.mem_preimage, M, Finset.sup'_le_iff, Finset.mem_univ]
      have hset_le : MeasurableSet ({r : ℝ | E.h r ≤ t}) :=
        E.h_measurable measurableSet_Iic
      have hmeas_le : candLaw E (Prod.fst ⁻¹' {r | E.h r ≤ t}) = ENNReal.ofReal (1 - tailProb E t) := by
        rw [← Measure.map_apply (μ := candLaw E) measurable_fst hset_le, candLaw_map_fst]
        have hadd := measure_add_measure_compl (μ := E.D) (E.h_measurable (measurableSet_Ioi (a := t)))
        have hceq : (E.h ⁻¹' Set.Ioi t)ᶜ = {r : ℝ | E.h r ≤ t} := by
          ext r; simp [not_lt]
        rw [hceq, measure_univ] at hadd
        have ht_nn : 0 ≤ tailProb E t := tailProb_nonneg E t
        have ht_le : tailProb E t ≤ 1 := tailProb_le_one E t
        have hD_eq : E.D (E.h ⁻¹' Set.Ioi t) = ENNReal.ofReal (tailProb E t) := by
          unfold tailProb; rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl
        rw [hD_eq] at hadd
        have h1 : ENNReal.ofReal (tailProb E t) + ENNReal.ofReal (1 - tailProb E t) = 1 := by
          rw [← ENNReal.ofReal_add ht_nn (sub_nonneg.mpr ht_le)]; norm_num
        exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (hadd.trans h1.symm)
      have hcompl_meas : μ_pi {y | t < M y}ᶜ = ENNReal.ofReal ((1 - tailProb E t) ^ (n + 1)) := by
        rw [hcompl_set, Measure.pi_pi]
        simp only [hmeas_le, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [ENNReal.ofReal_pow (sub_nonneg.mpr (tailProb_le_one E t))]
      have hM_set : MeasurableSet {y : Fin (n + 1) → ℝ × Bool | t < M y} :=
        hM_meas measurableSet_Ioi
      have hadd_pi := measure_add_measure_compl (μ := μ_pi) hM_set
      rw [hcompl_meas, measure_univ] at hadd_pi
      have hp0 : 0 ≤ (1 - tailProb E t) ^ (n + 1) := pow_nonneg (sub_nonneg.mpr (tailProb_le_one E t)) _
      have hp1 : (1 - tailProb E t) ^ (n + 1) ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr (tailProb_le_one E t)) (by linarith [tailProb_nonneg E t])
      have hsum1 : ENNReal.ofReal (1 - (1 - tailProb E t) ^ (n + 1)) +
          ENNReal.ofReal ((1 - tailProb E t) ^ (n + 1)) = 1 := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0]; norm_num
      have hpi_eq : μ_pi {y | t < M y} = ENNReal.ofReal (1 - (1 - tailProb E t) ^ (n + 1)) :=
        (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (hadd_pi.trans hsum1.symm)
      rw [hpi_eq, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), (μ_pi {y | t < M y}).toReal =
        ∫ t in Set.Ioi (0 : ℝ), (1 - (1 - tailProb E t) ^ (n + 1)) :=
      setIntegral_congr_fun measurableSet_Ioi htail_M
    rw [hcongr]
    unfold pMax
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases h1 : 0 < t
    · by_cases h2 : t < 1
      · simp [Set.mem_Ioi, Set.mem_Ioo, h1, h2]
      · push_neg at h2
        simp [Set.mem_Ioi, Set.mem_Ioo, h1, not_lt.mpr h2, tailProb_eq_zero_of_one_le E h2]
    · simp [Set.mem_Ioi, Set.mem_Ioo, h1]
  have hreal_eq : (μ_pi {y | blockWin hm y}).toReal = pMax E (n + 1) := by
    rw [hind_int, hsum_int, hmax_eq_pMax]
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ_pi {y | blockWin hm y}), hreal_eq]

-- Section 4: Stream Shift & Block Independence Lemmas

lemma streamLaw_shift (E : Env) (a : ℕ) :
    (streamLaw E).map (fun ξ : ℕ → ℝ × Bool => fun k => ξ (a + k)) = streamLaw E := by
  have hmeas : Measurable (fun ξ : ℕ → ℝ × Bool => fun k => ξ (a + k)) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply (a + k)
  unfold streamLaw
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet ht)]
  let t' : ℕ → Set (ℝ × Bool) := fun j => if a ≤ j then t (j - a) else Set.univ
  have hpre : (fun ξ : ℕ → ℝ × Bool => fun k => ξ (a + k)) ⁻¹' (s : Set ℕ).pi t =
      ((s.image (a + ·) : Finset ℕ) : Set ℕ).pi t' := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, t']
    constructor
    · intro h j ⟨k, hk, hjk⟩
      rw [← hjk, if_pos (Nat.le_add_right a k), Nat.add_sub_cancel_left]
      exact h k hk
    · intro h k hk
      have hmem : ∃ x ∈ s, a + x = a + k := ⟨k, hk, rfl⟩
      have h1 := h (a + k) hmem
      rwa [if_pos (Nat.le_add_right a k), Nat.add_sub_cancel_left] at h1
  rw [hpre, Measure.infinitePi_pi]
  · rw [Finset.prod_image (fun x _ y _ h => Nat.add_left_cancel h)]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [t']
  · intro j hj
    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    simp only [t', Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
    exact ht k hk

lemma streamLaw_indep_block_split (E : Env) (a m : ℕ)
    {A B : Set (ℕ → ℝ × Bool)} (hA_m : MeasurableSet A) (hB_m : MeasurableSet B)
    (hA_dep : ∀ ξ ξ', (∀ j < a, ξ j = ξ' j) → (ξ ∈ A ↔ ξ' ∈ A))
    (hB_dep : ∀ ξ ξ', (∀ j, a ≤ j → j < a + m → ξ j = ξ' j) → (ξ ∈ B ↔ ξ' ∈ B)) :
    streamLaw E (A ∩ B) = streamLaw E A * streamLaw E B := by
  let e : Fin a ⊕ Fin m ≃ Fin (a + m) := finSumFinEquiv
  let ePi : (Fin a ⊕ Fin m → ℝ × Bool) ≃ᵐ (Fin (a + m) → ℝ × Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ × Bool) e
  let eSum : (Fin a ⊕ Fin m → ℝ × Bool) ≃ᵐ (Fin a → ℝ × Bool) × (Fin m → ℝ × Bool) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ × Bool)
  have hmp1 : MeasurePreserving ePi
      (Measure.pi fun _ : Fin a ⊕ Fin m => candLaw E)
      (Measure.pi fun _ : Fin (a + m) => candLaw E) := by
    refine ⟨ePi.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply ePi.measurable (MeasurableSet.univ_pi hs)]
    have hpre : ePi ⁻¹' Set.univ.pi s = Set.univ.pi (fun j : Fin a ⊕ Fin m => s (e j)) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, ePi]
      constructor
      · intro h j
        have := h (e j)
        simpa [MeasurableEquiv.piCongrLeft_apply_apply] using this
      · intro h k
        have := h (e.symm k)
        have hsimp : ePi f k = f (e.symm k) := by
          have h1 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ × Bool) e f (e.symm k)
          rw [e.apply_symm_apply] at h1
          exact h1
        rw [hsimp]; simpa using this
    rw [hpre, Measure.pi_pi]
    exact Fintype.prod_equiv e (fun j => candLaw E (s (e j))) (fun k => candLaw E (s k))
      (fun _ => rfl)
  have hmp2 : MeasurePreserving eSum
      (Measure.pi fun _ : Fin a ⊕ Fin m => candLaw E)
      ((Measure.pi fun _ : Fin a => candLaw E).prod (Measure.pi fun _ : Fin m => candLaw E)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin m => candLaw E)
  let Φ : (Fin a → ℝ × Bool) × (Fin m → ℝ × Bool) → (ℕ → ℝ × Bool) :=
    fun p => extendFin (a + m) (ePi (eSum.symm p))
  have hΦ_meas : Measurable Φ :=
    (measurable_extendFin (a + m)).comp (ePi.measurable.comp eSum.symm.measurable)
  have hmap_Φ : ((Measure.pi fun _ : Fin a => candLaw E).prod
      (Measure.pi fun _ : Fin m => candLaw E)).map (ePi ∘ eSum.symm) =
      Measure.pi fun _ : Fin (a + m) => candLaw E := by
    rw [← hmp2.map_eq, Measure.map_map (ePi.measurable.comp eSum.symm.measurable) eSum.measurable]
    have hcomp : (ePi ∘ eSum.symm) ∘ eSum = ePi := by funext x; simp
    rw [hcomp, hmp1.map_eq]
  have hmeas_prod : ∀ S : Set (ℕ → ℝ × Bool), MeasurableSet S →
      (∀ ξ ξ', (∀ j < a + m, ξ j = ξ' j) → (ξ ∈ S ↔ ξ' ∈ S)) →
      streamLaw E S =
        ((Measure.pi fun _ : Fin a => candLaw E).prod
          (Measure.pi fun _ : Fin m => candLaw E)) (Φ ⁻¹' S) := by
    intro S hSm hSdep
    have hlhs : streamLaw E S = ∫⁻ ξ, S.indicator (fun _ => (1 : ℝ≥0∞)) ξ ∂(streamLaw E) := by
      rw [lintegral_indicator hSm, lintegral_one, Measure.restrict_apply_univ]
    rw [hlhs, lintegral_streamLaw_of_depends_prefix E (a + m) (measurable_const.indicator hSm)
      (fun ξ ξ' h => by
        by_cases hξ : ξ ∈ S
        · rw [indicator_of_mem hξ, indicator_of_mem ((hSdep ξ ξ' h).mp hξ)]
        · rw [indicator_of_notMem hξ, indicator_of_notMem (fun h' => hξ ((hSdep ξ ξ' h).mpr h'))])]
    rw [← hmap_Φ, lintegral_map (f := fun y => S.indicator (fun _ => (1 : ℝ≥0∞)) (extendFin (a + m) y))
      ((measurable_const.indicator hSm).comp (measurable_extendFin (a + m)))
      (ePi.measurable.comp eSum.symm.measurable)]
    have hpre_ind : (fun p => S.indicator (fun _ => (1 : ℝ≥0∞)) (Φ p)) =
        (Φ ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext p; by_cases hp : Φ p ∈ S <;> simp [hp]
    change ∫⁻ p, S.indicator (fun _ => (1 : ℝ≥0∞)) (Φ p) ∂_ = _
    rw [hpre_ind, lintegral_indicator (hΦ_meas hSm), lintegral_one, Measure.restrict_apply_univ]
  have hA_pre : Φ ⁻¹' A =
      ({x : Fin a → ℝ × Bool | extendFin a x ∈ A}) ×ˢ (Set.univ : Set (Fin m → ℝ × Bool)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_setOf_eq, Set.mem_univ, and_true]
    refine hA_dep _ _ fun j hj => ?_
    have hjam : j < a + m := hj.trans_le (Nat.le_add_right a m)
    have heq : (⟨j, hjam⟩ : Fin (a + m)) = e (Sum.inl ⟨j, hj⟩) := by
      ext; simp [e, finSumFinEquiv_apply_left]
    simp only [Φ, extendFin, hjam, hj, ↓reduceDIte]
    rw [heq]
    simp [ePi, eSum, MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.sumPiEquivProdPi]
  have hB_pre : Φ ⁻¹' B =
      (Set.univ : Set (Fin a → ℝ × Bool)) ×ˢ
        ({y : Fin m → ℝ × Bool |
          (fun j : ℕ => if h : a ≤ j ∧ j < a + m then y ⟨j - a, by omega⟩ else (0, false)) ∈ B}) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_setOf_eq, Set.mem_univ, true_and]
    refine hB_dep _ _ fun j hj1 hj2 => ?_
    have hsub : j - a < m := by omega
    have heq : (⟨j, hj2⟩ : Fin (a + m)) = e (Sum.inr ⟨j - a, hsub⟩) := by
      ext; simp [e, finSumFinEquiv_apply_right]; omega
    simp only [Φ, extendFin, hj1, hj2, and_self, ↓reduceDIte]
    rw [heq]
    simp [ePi, eSum, MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.sumPiEquivProdPi]
  have hAB_dep : ∀ ξ ξ', (∀ j < a + m, ξ j = ξ' j) → (ξ ∈ A ∩ B ↔ ξ' ∈ A ∩ B) := by
    intro ξ ξ' h
    exact and_congr (hA_dep ξ ξ' fun j hj => h j (hj.trans_le (Nat.le_add_right a m)))
      (hB_dep ξ ξ' fun j _ hj2 => h j hj2)
  rw [hmeas_prod (A ∩ B) (hA_m.inter hB_m) hAB_dep,
      hmeas_prod A hA_m (fun ξ ξ' h => hA_dep ξ ξ' fun j hj => h j (hj.trans_le (Nat.le_add_right a m))),
      hmeas_prod B hB_m (fun ξ ξ' h => hB_dep ξ ξ' fun j _ hj2 => h j hj2),
      Set.preimage_inter, hA_pre, hB_pre, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
      mul_one, one_mul]

-- Section 5: Generic Block Best-of-M Policy, randBoM, and detBoN

def blockStart {Ω : Type} (batch : Ω → ℕ → ℕ) (ω : Ω) : ℕ → ℕ
  | 0 => 0
  | r + 1 => blockStart batch ω r + batch ω r

lemma measurable_blockStart {Ω : Type} [MeasurableSpace Ω] (batch : Ω → ℕ → ℕ)
    (hbm : ∀ r, Measurable (fun ω => batch ω r)) :
    ∀ r, Measurable (fun ω => blockStart batch ω r)
  | 0 => measurable_const
  | r + 1 => (measurable_blockStart batch hbm r).add (hbm r)

def blockChoose {Ω : Type} (batch : Ω → ℕ → ℕ) (hpos : ∀ ω r, 1 ≤ batch ω r)
    (t : ℕ) (ω : Ω) (acts : Fin t → Action) (scores : Fin t → ℝ) (_ : Fin t → Bool) : Action :=
  let st := replayAll acts
  let n := st.1
  let r := st.2.1
  let a := blockStart batch ω r
  let m := batch ω r
  if n < a + m then
    Action.gen
  else
    if h : a + m ≤ t then
      let j := argmaxFin m (hpos ω r) (fun idx : Fin m => scores ⟨a + idx.1, by omega⟩)
      Action.ver (a + j.1)
    else
      Action.halt

def blockPolicy (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (batch : Ω → ℕ → ℕ) (hpos : ∀ ω r, 1 ≤ batch ω r)
    (hbm : ∀ r, Measurable (fun ω => batch ω r)) : Policy where
  Ω := Ω
  mΩ := inferInstance
  μ := μ
  probΩ := inferInstance
  choose := blockChoose batch hpos
  choose_measurable := by
    intro t
    let F : (((Fin t → Action) × (Fin t → Bool)) × (ℕ × ℕ)) × (Fin t → ℝ) → Action :=
      fun q =>
        let n := (replayAll q.1.1.1).1
        let a := q.1.2.1
        let m := q.1.2.2
        if n < a + m then Action.gen
        else if h : a + m ≤ t ∧ 0 < m then
          Action.ver (a + (argmaxFin m h.2 (fun idx : Fin m => q.2 ⟨a + idx.1, by omega⟩)).1)
        else Action.halt
    have hof : ∀ p_disc : ((Fin t → Action) × (Fin t → Bool)) × (ℕ × ℕ),
        Measurable (fun scores : Fin t → ℝ => F (p_disc, scores)) := by
      intro p_disc
      dsimp only [F]
      split_ifs with h1 h2
      · exact measurable_const
      · have harg : Measurable (fun scores : Fin t → ℝ =>
            argmaxFin p_disc.2.2 h2.2
              (fun idx : Fin p_disc.2.2 => scores (⟨p_disc.2.1 + idx.1, by omega⟩ : Fin t))) :=
          (measurable_argmaxFin p_disc.2.2 h2.2).comp
            (measurable_pi_lambda _ fun idx =>
              measurable_pi_apply (⟨p_disc.2.1 + idx.1, by omega⟩ : Fin t))
        exact (measurable_of_countable (fun j : Fin p_disc.2.2 => Action.ver (p_disc.2.1 + j.1))).comp harg
      · exact measurable_const
    have hpair : Measurable F := measurable_from_prod_countable_right hof
    have harg_disc : Measurable (fun p : Ω × (Fin t → Action) × (Fin t → ℝ) × (Fin t → Bool) =>
        (((p.2.1, p.2.2.2),
          (blockStart batch p.1 (replayAll p.2.1).2.1, batch p.1 (replayAll p.2.1).2.1)),
         p.2.2.1)) := by
      have hm_start : Measurable (fun p : (Fin t → Action) × Ω =>
          blockStart batch p.2 (replayAll p.1).2.1) :=
        measurable_from_prod_countable_right fun acts =>
          measurable_blockStart batch hbm (replayAll acts).2.1
      have hm_batch : Measurable (fun p : (Fin t → Action) × Ω =>
          batch p.2 (replayAll p.1).2.1) :=
        measurable_from_prod_countable_right fun acts => hbm (replayAll acts).2.1
      refine (((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
        ((hm_start.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).prodMk
         (hm_batch.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)))).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have hcomp := hpair.comp harg_disc
    convert hcomp using 1
    funext p
    dsimp only [blockChoose, F, Function.comp_apply]
    by_cases h1 : (replayAll p.2.1).1 <
        blockStart batch p.1 (replayAll p.2.1).2.1 + batch p.1 (replayAll p.2.1).2.1
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : blockStart batch p.1 (replayAll p.2.1).2.1 + batch p.1 (replayAll p.2.1).2.1 ≤ t
      · rw [dif_pos h2, dif_pos ⟨h2, hpos p.1 (replayAll p.2.1).2.1⟩]
      · rw [dif_neg h2, dif_neg (fun h => h2 h.1)]

-- Round-r winning event for blockPolicy.
def blockWinAt {Ω : Type} (batch : Ω → ℕ → ℕ) (hpos : ∀ ω r, 1 ≤ batch ω r)
    (ω : Ω) (ξ : ℕ → ℝ × Bool) (r : ℕ) : Prop :=
  blockWin (hpos ω r) (fun idx : Fin (batch ω r) => ξ (blockStart batch ω r + idx.1))

def roundStep {Ω : Type} (batch : Ω → ℕ → ℕ) (ω : Ω) (r : ℕ) : ℕ :=
  blockStart batch ω r + r

lemma blockPolicy_gen_phase {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (batch : Ω → ℕ → ℕ) (hpos : ∀ ω r, 1 ≤ batch ω r)
    (hbm : ∀ r, Measurable (fun ω => batch ω r))
    (ω : Ω) (ξ : ℕ → ℝ × Bool) (r : ℕ)
    (hstart :
      let st := runState (blockPolicy Ω μ batch hpos hbm) ω ξ (roundStep batch ω r)
      st.genCount = blockStart batch ω r ∧ st.verCount = r ∧
      st.succeeded = false ∧ st.halted = false) :
    ∀ s ≤ batch ω r,
      let st := runState (blockPolicy Ω μ batch hpos hbm) ω ξ (roundStep batch ω r + s)
      st.genCount = blockStart batch ω r + s ∧ st.verCount = r ∧
      st.succeeded = false ∧ st.halted = false ∧
      (∀ idx < s, blockStart batch ω r + idx ∈ st.pool) := by
  intro s hs
  induction s with
  | zero =>
    refine ⟨by simpa using hstart.1, by simpa using hstart.2.1,
      by simpa using hstart.2.2.1, by simpa using hstart.2.2.2, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ s ih =>
    obtain ⟨hgen, hver, hsuc, hhal, hpool⟩ := ih (Nat.le_of_succ_le hs)
    set π := blockPolicy Ω μ batch hpos hbm
    set t := roundStep batch ω r + s
    set st := runState π ω ξ t
    have hrep : replayAll st.acts = (st.genCount, st.verCount, st.pool) :=
      replayAll_runState π ω ξ t ⟨hsuc, hhal⟩
    have hact : π.choose t ω st.acts (obsScores st ξ) st.obsBits = Action.gen := by
      dsimp only [π, blockPolicy, blockChoose]
      simp only [hrep, hgen, hver]
      rw [if_pos (by omega)]
    have hst' : runState π ω ξ (t + 1) = stepState st Action.gen ξ := by
      change stepState st (π.choose t ω st.acts (obsScores st ξ) st.obsBits) ξ = _
      rw [hact]
    have hnotstop : ¬((st.succeeded || st.halted) = true) := by simp [hsuc, hhal]
    have hstep_eq : roundStep batch ω r + (s + 1) = t + 1 := by omega
    rw [hstep_eq, hst']
    unfold stepState
    rw [if_neg hnotstop]
    dsimp only
    refine ⟨by omega, hver, rfl, rfl, fun idx hidx => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
    · exact Finset.mem_insert_of_mem (hpool idx hlt)
    · rw [hgen]; exact Finset.mem_insert_self _ _

lemma blockPolicy_trace {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (batch : Ω → ℕ → ℕ) (hpos : ∀ ω r, 1 ≤ batch ω r)
    (hbm : ∀ r, Measurable (fun ω => batch ω r))
    (ω : Ω) (ξ : ℕ → ℝ × Bool) (r : ℕ)
    (hfail : ∀ j < r, ¬ blockWinAt batch hpos ω ξ j) :
    let st := runState (blockPolicy Ω μ batch hpos hbm) ω ξ (roundStep batch ω r)
    st.genCount = blockStart batch ω r ∧ st.verCount = r ∧
    st.succeeded = false ∧ st.halted = false := by
  induction r with
  | zero =>
    simp [roundStep, blockStart, runState, initState]
  | succ r ih =>
    have hprev := ih (fun j hj => hfail j (hj.trans (Nat.lt_succ_self r)))
    obtain ⟨hgen, hver, hsuc, hhal, hpool⟩ :=
      blockPolicy_gen_phase μ batch hpos hbm ω ξ r hprev (batch ω r) le_rfl
    set π := blockPolicy Ω μ batch hpos hbm
    set t := roundStep batch ω r + batch ω r
    set st := runState π ω ξ t
    have hrep : replayAll st.acts = (st.genCount, st.verCount, st.pool) :=
      replayAll_runState π ω ξ t ⟨hsuc, hhal⟩
    have hle_t : blockStart batch ω r + batch ω r ≤ t := by
      dsimp only [t, roundStep]; omega
    let jstar := argmaxFin (batch ω r) (hpos ω r)
      (fun idx : Fin (batch ω r) => (ξ (blockStart batch ω r + idx.1)).1)
    have hact : π.choose t ω st.acts (obsScores st ξ) st.obsBits =
        Action.ver (blockStart batch ω r + jstar.1) := by
      dsimp only [π, blockPolicy, blockChoose]
      have hnr : (replayAll st.acts).1 = blockStart batch ω r + batch ω r := by rw [hrep, hgen]
      have hrr : (replayAll st.acts).2.1 = r := by rw [hrep, hver]
      simp only [hnr, hrr, lt_irrefl, ↓reduceIte, hle_t, ↓reduceDIte]
      congr 2
      refine argmaxFin_congr _ _ (by rw [hrr]) _ _ fun idx h1 h2 => ?_
      dsimp only [obsScores]
      have hlt : blockStart batch ω r + idx < st.genCount := by rw [hgen]; omega
      simp [hlt]
    have hbit_false : (ξ (blockStart batch ω r + jstar.1)).2 = false := by
      cases hb : (ξ (blockStart batch ω r + jstar.1)).2
      · rfl
      · exact absurd hb (hfail r (Nat.lt_succ_self r))
    have hstep_eq : roundStep batch ω (r + 1) = t + 1 := by
      dsimp only [roundStep, blockStart, t]; omega
    have hst' : runState π ω ξ (t + 1) = stepState st (Action.ver (blockStart batch ω r + jstar.1)) ξ := by
      change stepState st (π.choose t ω st.acts (obsScores st ξ) st.obsBits) ξ = _
      rw [hact]
    have hnotstop : ¬((st.succeeded || st.halted) = true) := by simp [hsuc, hhal]
    have hmem : blockStart batch ω r + jstar.1 ∈ st.pool := hpool jstar.1 jstar.2
    rw [hstep_eq, hst']
    unfold stepState
    rw [if_neg hnotstop]
    dsimp only
    rw [if_pos hmem, hgen, hver, hbit_false]
    exact ⟨rfl, rfl, rfl, rfl⟩

lemma blockStart_eq_sum {Ω : Type} (batch : Ω → ℕ → ℕ) (ω : Ω) (r : ℕ) :
    blockStart batch ω r = ∑ j ∈ Finset.range r, batch ω j := by
  induction r with
  | zero => simp [blockStart]
  | succ r ih => rw [blockStart, Finset.sum_range_succ, ih]

lemma blockPolicy_totalCost {g v : ℝ} (hg : 0 < g) (hv : 0 < v)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (batch : Ω → ℕ → ℕ) (hpos : ∀ ω r, 1 ≤ batch ω r)
    (hbm : ∀ r, Measurable (fun ω => batch ω r)) (ω : Ω) (ξ : ℕ → ℝ × Bool) :
    totalCost g v (blockPolicy Ω μ batch hpos hbm) ω ξ =
      ∑' r : ℕ,
        if ∀ j < r, ¬ blockWinAt batch hpos ω ξ j then
          ENNReal.ofReal (g * (batch ω r : ℝ) + v)
        else 0 := by
  set π := blockPolicy Ω μ batch hpos hbm
  by_cases hex : ∃ r : ℕ, blockWinAt batch hpos ω ξ r
  · let R := Nat.find hex
    have hR_win : blockWinAt batch hpos ω ξ R := Nat.find_spec hex
    have hR_min : ∀ j < R, ¬ blockWinAt batch hpos ω ξ j := fun j hj => Nat.find_min hex hj
    have hprev := blockPolicy_trace μ batch hpos hbm ω ξ R hR_min
    obtain ⟨hgen, hver, hsuc, hhal, hpool⟩ :=
      blockPolicy_gen_phase μ batch hpos hbm ω ξ R hprev (batch ω R) le_rfl
    set t := roundStep batch ω R + batch ω R
    set st := runState π ω ξ t
    have hrep : replayAll st.acts = (st.genCount, st.verCount, st.pool) :=
      replayAll_runState π ω ξ t ⟨hsuc, hhal⟩
    have hle_t : blockStart batch ω R + batch ω R ≤ t := by dsimp only [t, roundStep]; omega
    let jstar := argmaxFin (batch ω R) (hpos ω R)
      (fun idx : Fin (batch ω R) => (ξ (blockStart batch ω R + idx.1)).1)
    have hact : π.choose t ω st.acts (obsScores st ξ) st.obsBits =
        Action.ver (blockStart batch ω R + jstar.1) := by
      dsimp only [π, blockPolicy, blockChoose]
      have hnr : (replayAll st.acts).1 = blockStart batch ω R + batch ω R := by rw [hrep, hgen]
      have hrr : (replayAll st.acts).2.1 = R := by rw [hrep, hver]
      simp only [hnr, hrr, lt_irrefl, ↓reduceIte, hle_t, ↓reduceDIte]
      congr 2
      refine argmaxFin_congr _ _ (by rw [hrr]) _ _ fun idx h1 h2 => ?_
      dsimp only [obsScores]
      have hlt : blockStart batch ω R + idx < st.genCount := by rw [hgen]; omega
      simp [hlt]
    have hst' : (runState π ω ξ (t + 1)).genCount = blockStart batch ω (R + 1) ∧
        (runState π ω ξ (t + 1)).verCount = R + 1 ∧
        (runState π ω ξ (t + 1)).succeeded = true := by
      have heq : runState π ω ξ (t + 1) = stepState st (Action.ver (blockStart batch ω R + jstar.1)) ξ := by
        change stepState st (π.choose t ω st.acts (obsScores st ξ) st.obsBits) ξ = _
        rw [hact]
      rw [heq]; unfold stepState
      have hnotstop : ¬((st.succeeded || st.halted) = true) := by simp [hsuc, hhal]
      have hmem : blockStart batch ω R + jstar.1 ∈ st.pool := hpool jstar.1 jstar.2
      rw [if_neg hnotstop]; dsimp only
      rw [if_pos hmem, hgen, hver]
      exact ⟨rfl, rfl, hR_win⟩
    rw [totalCost_eq_of_succeededAt hg.le hv.le _ _ _ hst'.2.2]
    have htsum : (∑' r : ℕ,
        if ∀ j < r, ¬ blockWinAt batch hpos ω ξ j then
          ENNReal.ofReal (g * (batch ω r : ℝ) + v) else 0) =
        ∑ r ∈ Finset.range (R + 1), ENNReal.ofReal (g * (batch ω r : ℝ) + v) := by
      rw [tsum_eq_sum (s := Finset.range (R + 1))]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hle : r ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [if_pos (fun j hj => hR_min j (hj.trans_le hle))]
      · intro r hr
        have hgt : R < r := Nat.not_lt.mp (by simpa [Finset.mem_range] using hr)
        rw [if_neg]; push_neg; exact ⟨R, hgt, hR_win⟩
    rw [htsum, ← ENNReal.ofReal_sum_of_nonneg (fun r _ => by positivity)]
    congr 1
    unfold cumCost
    rw [hst'.1, hst'.2.1, blockStart_eq_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_sum, Finset.mul_sum]
    ring
  · push_neg at hex
    have hnsuc : ¬ succeededEver π ω ξ := by
      rintro ⟨t, ht⟩
      have hle : t ≤ roundStep batch ω t := by dsimp only [roundStep]; omega
      have htr := blockPolicy_trace μ batch hpos hbm ω ξ t (fun j _ => hex j)
      have hsuc_ge := runState_succeeded_mono π ω ξ hle ht
      rw [htr.2.2.1] at hsuc_ge
      cases hsuc_ge
    unfold totalCost
    rw [if_neg hnsuc]
    symm
    refine top_unique ?_
    have hge_v : ∀ r : ℕ, ENNReal.ofReal v ≤
        (if ∀ j < r, ¬ blockWinAt batch hpos ω ξ j then
          ENNReal.ofReal (g * (batch ω r : ℝ) + v) else 0) := by
      intro r
      rw [if_pos (fun j _ => hex j)]
      exact ENNReal.ofReal_le_ofReal (by
        have hbn : (0 : ℝ) ≤ (batch ω r : ℝ) := Nat.cast_nonneg _
        nlinarith)
    calc (⊤ : ℝ≥0∞)
        = ∑' _ : ℕ, ENNReal.ofReal v :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr hv).ne').symm
      _ ≤ _ := ENNReal.tsum_le_tsum hge_v

lemma streamLaw_blockFail_prefix (E : Env) {Ω : Type} (batch : Ω → ℕ → ℕ)
    (hpos : ∀ ω r, 1 ≤ batch ω r) (ω : Ω) (r : ℕ) :
    streamLaw E {ξ | ∀ j < r, ¬ blockWinAt batch hpos ω ξ j} =
      ∏ j ∈ Finset.range r, ENNReal.ofReal (1 - pMax E (batch ω j)) := by
  have hsingle : ∀ j : ℕ,
      streamLaw E {ξ | ¬ blockWinAt batch hpos ω ξ j} =
        ENNReal.ofReal (1 - pMax E (batch ω j)) := by
    intro j
    let a := blockStart batch ω j
    let m := batch ω j
    have hm : 0 < m := hpos ω j
    let shift : (ℕ → ℝ × Bool) → (ℕ → ℝ × Bool) := fun ξ k => ξ (a + k)
    let res : (ℕ → ℝ × Bool) → (Fin m → ℝ × Bool) := fun ξ idx => ξ idx.1
    have hshift_m : Measurable shift := measurable_pi_lambda _ fun k => measurable_pi_apply (a + k)
    have hres_m : Measurable res := measurable_pi_lambda _ fun idx => measurable_pi_apply idx.1
    have hset_eq : {ξ : ℕ → ℝ × Bool | blockWinAt batch hpos ω ξ j} =
        (res ∘ shift) ⁻¹' {y : Fin m → ℝ × Bool | blockWin hm y} := rfl
    have hwin_m : MeasurableSet {ξ : ℕ → ℝ × Bool | blockWinAt batch hpos ω ξ j} := by
      rw [hset_eq]; exact (hres_m.comp hshift_m) (measurableSet_blockWin hm)
    have hwin_prob : streamLaw E {ξ | blockWinAt batch hpos ω ξ j} = ENNReal.ofReal (pMax E m) := by
      rw [hset_eq, ← Measure.map_apply (hres_m.comp hshift_m) (measurableSet_blockWin hm),
          ← Measure.map_map hres_m hshift_m, streamLaw_shift E a, streamLaw_map_restrictFin E m,
          pi_blockWin_eq_pMax E hm]
    have hadd := measure_add_measure_compl (μ := streamLaw E) hwin_m
    rw [hwin_prob, measure_univ] at hadd
    have h1 : ENNReal.ofReal (pMax E m) + ENNReal.ofReal (1 - pMax E m) = 1 := by
      rw [← ENNReal.ofReal_add (pMax_nonneg E m) (sub_nonneg.mpr (pMax_le_one E m))]; norm_num
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (hadd.trans h1.symm)
  have hmeas_win : ∀ j : ℕ, MeasurableSet {ξ : ℕ → ℝ × Bool | ¬ blockWinAt batch hpos ω ξ j} := by
    intro j
    have hm : Measurable (fun ξ : ℕ → ℝ × Bool =>
        fun idx : Fin (batch ω j) => ξ (blockStart batch ω j + idx.1)) :=
      measurable_pi_lambda _ fun idx => measurable_pi_apply (blockStart batch ω j + idx.1)
    exact (hm (measurableSet_blockWin (hpos ω j))).compl
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have hsplit_set : {ξ : ℕ → ℝ × Bool | ∀ j < r + 1, ¬ blockWinAt batch hpos ω ξ j} =
        {ξ | ∀ j < r, ¬ blockWinAt batch hpos ω ξ j} ∩ {ξ | ¬ blockWinAt batch hpos ω ξ r} := by
      ext ξ; simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      constructor
      · intro h; exact ⟨fun j hj => h j (hj.trans (Nat.lt_succ_self r)), h r (Nat.lt_succ_self r)⟩
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact h1 j hlt
        · exact h2
    have hA_m : MeasurableSet {ξ : ℕ → ℝ × Bool | ∀ j < r, ¬ blockWinAt batch hpos ω ξ j} := by
      have : {ξ : ℕ → ℝ × Bool | ∀ j < r, ¬ blockWinAt batch hpos ω ξ j} =
          ⋂ j ∈ Finset.range r, {ξ | ¬ blockWinAt batch hpos ω ξ j} := by
        ext ξ; simp
      rw [this]
      exact MeasurableSet.biInter (Finset.countable_toSet _) fun j _ => hmeas_win j
    have hblock_mono : ∀ j < r, blockStart batch ω j + batch ω j ≤ blockStart batch ω r := by
      intro j hj
      rw [blockStart_eq_sum, blockStart_eq_sum]
      have hsub : Finset.range (j + 1) ⊆ Finset.range r := Finset.range_mono (Nat.succ_le_of_lt hj)
      rw [← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset hsub
    have hA_dep : ∀ ξ ξ', (∀ k < blockStart batch ω r, ξ k = ξ' k) →
        ((∀ j < r, ¬ blockWinAt batch hpos ω ξ j) ↔ (∀ j < r, ¬ blockWinAt batch hpos ω ξ' j)) := by
      intro ξ ξ' hagree
      have harg : ∀ j < r,
          (fun idx : Fin (batch ω j) => ξ (blockStart batch ω j + idx.1)) =
          (fun idx : Fin (batch ω j) => ξ' (blockStart batch ω j + idx.1)) := by
        intro j hj; funext idx
        have hlt : blockStart batch ω j + idx.1 < blockStart batch ω r :=
          (Nat.add_lt_add_left idx.2 _).trans_le (hblock_mono j hj)
        exact hagree _ hlt
      constructor <;> intro h j hj
      · unfold blockWinAt; rw [← harg j hj]; exact h j hj
      · unfold blockWinAt; rw [harg j hj]; exact h j hj
    have hB_dep : ∀ ξ ξ',
        (∀ k, blockStart batch ω r ≤ k → k < blockStart batch ω r + batch ω r → ξ k = ξ' k) →
        (¬ blockWinAt batch hpos ω ξ r ↔ ¬ blockWinAt batch hpos ω ξ' r) := by
      intro ξ ξ' hagree
      have harg : (fun idx : Fin (batch ω r) => ξ (blockStart batch ω r + idx.1)) =
          (fun idx : Fin (batch ω r) => ξ' (blockStart batch ω r + idx.1)) := by
        funext idx
        exact hagree _ (Nat.le_add_right _ _) (Nat.add_lt_add_left idx.2 _)
      unfold blockWinAt; rw [harg]
    rw [hsplit_set, streamLaw_indep_block_split E (blockStart batch ω r) (batch ω r)
        hA_m (hmeas_win r) hA_dep hB_dep,
        ih, hsingle r, Finset.prod_range_succ]

lemma blockPolicy_lintegral_fixed_ω {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (E : Env)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (batch : Ω → ℕ → ℕ) (hpos : ∀ ω r, 1 ≤ batch ω r)
    (hbm : ∀ r, Measurable (fun ω => batch ω r)) (ω : Ω) :
    ∫⁻ ξ, totalCost g v (blockPolicy Ω μ batch hpos hbm) ω ξ ∂(streamLaw E) =
      ∑' r : ℕ,
        (∏ j ∈ Finset.range r, ENNReal.ofReal (1 - pMax E (batch ω j))) *
        ENNReal.ofReal (g * (batch ω r : ℝ) + v) := by
  have htc : (fun ξ => totalCost g v (blockPolicy Ω μ batch hpos hbm) ω ξ) =
      fun ξ => ∑' r : ℕ,
        if ∀ j < r, ¬ blockWinAt batch hpos ω ξ j then
          ENNReal.ofReal (g * (batch ω r : ℝ) + v) else 0 := by
    funext ξ; exact blockPolicy_totalCost hg hv μ batch hpos hbm ω ξ
  have hmeas_term : ∀ r : ℕ, Measurable (fun ξ : ℕ → ℝ × Bool =>
      if ∀ j < r, ¬ blockWinAt batch hpos ω ξ j then
        ENNReal.ofReal (g * (batch ω r : ℝ) + v) else 0) := by
    intro r
    have hset : MeasurableSet {ξ : ℕ → ℝ × Bool | ∀ j < r, ¬ blockWinAt batch hpos ω ξ j} := by
      have : {ξ : ℕ → ℝ × Bool | ∀ j < r, ¬ blockWinAt batch hpos ω ξ j} =
          ⋂ j ∈ Finset.range r, {ξ | ¬ blockWinAt batch hpos ω ξ j} := by
        ext ξ; simp
      rw [this]
      refine MeasurableSet.biInter (Finset.countable_toSet _) fun j _ => ?_
      have hm : Measurable (fun ξ : ℕ → ℝ × Bool =>
          fun idx : Fin (batch ω j) => ξ (blockStart batch ω j + idx.1)) :=
        measurable_pi_lambda _ fun idx => measurable_pi_apply (blockStart batch ω j + idx.1)
      exact (hm (measurableSet_blockWin (hpos ω j))).compl
    exact Measurable.ite hset measurable_const measurable_const
  rw [htc, lintegral_tsum (fun r => (hmeas_term r).aemeasurable)]
  refine tsum_congr fun r => ?_
  have hset : MeasurableSet {ξ : ℕ → ℝ × Bool | ∀ j < r, ¬ blockWinAt batch hpos ω ξ j} := by
    have : {ξ : ℕ → ℝ × Bool | ∀ j < r, ¬ blockWinAt batch hpos ω ξ j} =
        ⋂ j ∈ Finset.range r, {ξ | ¬ blockWinAt batch hpos ω ξ j} := by
      ext ξ; simp
    rw [this]
    refine MeasurableSet.biInter (Finset.countable_toSet _) fun j _ => ?_
    have hm : Measurable (fun ξ : ℕ → ℝ × Bool =>
        fun idx : Fin (batch ω j) => ξ (blockStart batch ω j + idx.1)) :=
      measurable_pi_lambda _ fun idx => measurable_pi_apply (blockStart batch ω j + idx.1)
    exact (hm (measurableSet_blockWin (hpos ω j))).compl
  have hind : (fun ξ : ℕ → ℝ × Bool =>
      if ∀ j < r, ¬ blockWinAt batch hpos ω ξ j then
        ENNReal.ofReal (g * (batch ω r : ℝ) + v) else 0) =
      ({ξ : ℕ → ℝ × Bool | ∀ j < r, ¬ blockWinAt batch hpos ω ξ j}).indicator
        (fun _ => ENNReal.ofReal (g * (batch ω r : ℝ) + v)) := by
    funext ξ; by_cases h : ∀ j < r, ¬ blockWinAt batch hpos ω ξ j
    · rw [if_pos h, indicator_of_mem (show ξ ∈ {ξ | ∀ j < r, ¬ blockWinAt batch hpos ω ξ j} from h)]
    · rw [if_neg h, indicator_of_notMem (show ξ ∉ {ξ | ∀ j < r, ¬ blockWinAt batch hpos ω ξ j} from h)]
  rw [hind, lintegral_indicator hset, setLIntegral_const, mul_comm,
      streamLaw_blockFail_prefix E batch hpos ω r]

-- Section 6: Randomized Best-of-M Policy (Theorem 4, Part 1)

def randBoM_k (g v : ℝ) : ℕ := Nat.floor (1 + v / g)

def randBoM_θ (g v : ℝ) : ℝ := 1 + v / g - (randBoM_k g v : ℝ)

lemma randBoM_k_pos {g v : ℝ} (hg : 0 < g) (hv : 0 < v) : 1 ≤ randBoM_k g v := by
  unfold randBoM_k
  exact Nat.le_floor (by have : 0 < v / g := div_pos hv hg; linarith)

lemma randBoM_θ_nonneg {g v : ℝ} (hg : 0 < g) (hv : 0 < v) : 0 ≤ randBoM_θ g v := by
  unfold randBoM_θ randBoM_k
  have h1 : 0 ≤ 1 + v / g := by positivity
  linarith [Nat.floor_le h1]

lemma randBoM_θ_le_one {g v : ℝ} (_ : 0 < g) (_ : 0 < v) : randBoM_θ g v ≤ 1 := by
  unfold randBoM_θ randBoM_k
  linarith [Nat.lt_floor_add_one (1 + v / g)]

def randBoM (g v : ℝ) (hg : 0 < g) (hv : 0 < v) : Policy :=
  letI : IsProbabilityMeasure (bernoulliStream (randBoM_θ g v)
      (randBoM_θ_nonneg hg hv) (randBoM_θ_le_one hg hv)) :=
    instIsProbabilityMeasureBernoulliStream _ _ _
  blockPolicy (ℕ → Bool)
    (bernoulliStream (randBoM_θ g v) (randBoM_θ_nonneg hg hv) (randBoM_θ_le_one hg hv))
    (fun ω r => if ω r then randBoM_k g v + 1 else randBoM_k g v)
    (fun ω r => by dsimp only; split_ifs <;> linarith [randBoM_k_pos hg hv])
    (fun r => (measurable_of_countable (fun b : Bool =>
      if b then randBoM_k g v + 1 else randBoM_k g v)).comp (measurable_pi_apply r))

-- Product integral of independent single-coordinate functions under bernoulliStream.
lemma lintegral_bernoulliStream_prod {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (n : ℕ) (f : Fin n → Bool → ℝ≥0∞) :
    ∫⁻ ω, (∏ j : Fin n, f j (ω j.1)) ∂(bernoulliStream θ hθ0 hθ1) =
      ∏ j : Fin n, (ENNReal.ofReal θ * f j true + ENNReal.ofReal (1 - θ) * f j false) := by
  haveI : IsProbabilityMeasure (bernoulli θ) := isProbabilityMeasure_bernoulli hθ0 hθ1
  haveI : ∀ _ : ℕ, IsProbabilityMeasure (bernoulli θ) := fun _ => inferInstance
  have hmap : (bernoulliStream θ hθ0 hθ1).map (fun ω : ℕ → Bool => fun j : Fin n => ω j.1) =
      Measure.pi (fun _ : Fin n => bernoulli θ) := by
    have hmeas : Measurable (fun ω : ℕ → Bool => fun j : Fin n => ω j.1) :=
      measurable_pi_lambda _ fun j => measurable_pi_apply j.1
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
    let t : ℕ → Set Bool := fun k => if h : k < n then s ⟨k, h⟩ else Set.univ
    have hpre : (fun ω : ℕ → Bool => fun j : Fin n => ω j.1) ⁻¹' Set.univ.pi s =
        Set.pi (Finset.range n : Set ℕ) t := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Finset.mem_coe,
        Finset.mem_range, t]
      constructor
      · intro h k hk; simp only [dif_pos hk]; exact h ⟨k, hk⟩
      · intro h j; simpa only [dif_pos j.2] using h j.1 j.2
    rw [hpre]
    unfold bernoulliStream
    rw [Measure.infinitePi_pi _ (fun k hk => by
      simp only [t, Finset.mem_range.mp hk, dif_pos]
      exact hs ⟨k, Finset.mem_range.mp hk⟩)]
    rw [← Fin.prod_univ_eq_prod_range (fun k => bernoulli θ (t k)) n]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [t, j.2]
  have hres_m : Measurable (fun ω : ℕ → Bool => fun j : Fin n => ω j.1) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply j.1
  have hprod_m : Measurable (fun y : Fin n → Bool => ∏ j : Fin n, f j (y j)) :=
    Finset.measurable_prod Finset.univ fun j _ =>
      (measurable_of_countable (f j)).comp (measurable_pi_apply j)
  have h1 : ∫⁻ ω, (∏ j : Fin n, f j (ω j.1)) ∂(bernoulliStream θ hθ0 hθ1) =
      ∫⁻ y : Fin n → Bool, (∏ j : Fin n, f j (y j)) ∂(Measure.pi fun _ : Fin n => bernoulli θ) := by
    rw [← hmap, lintegral_map hprod_m hres_m]
  rw [h1]
  have hber : ∀ g : Bool → ℝ≥0∞,
      ∫⁻ b, g b ∂(bernoulli θ) = ENNReal.ofReal θ * g true + ENNReal.ofReal (1 - θ) * g false := by
    intro g
    unfold bernoulli
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]
  have hpi : ∀ (m : ℕ) (g : Fin m → Bool → ℝ≥0∞),
      ∫⁻ y : Fin m → Bool, (∏ j : Fin m, g j (y j)) ∂(Measure.pi fun _ : Fin m => bernoulli θ) =
      ∏ j : Fin m, (ENNReal.ofReal θ * g j true + ENNReal.ofReal (1 - θ) * g j false) := by
    intro m
    induction m with
    | zero =>
      intro g
      simp
    | succ m ih =>
      intro g
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Bool) (Fin.last m)
      have hmp : MeasurePreserving e.symm
          ((bernoulli θ).prod (Measure.pi fun _ : Fin m => bernoulli θ))
          (Measure.pi fun _ : Fin (m + 1) => bernoulli θ) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => bernoulli θ) (Fin.last m)).symm e
      have hm_succ : Measurable (fun y : Fin (m + 1) → Bool => ∏ j : Fin (m + 1), g j (y j)) :=
        Finset.measurable_prod Finset.univ fun j _ =>
          (measurable_of_countable (g j)).comp (measurable_pi_apply j)
      rw [← hmp.map_eq, lintegral_map hm_succ e.symm.measurable,
          lintegral_prod_symm (f := fun p : Bool × (Fin m → Bool) =>
            ∏ j : Fin (m + 1), g j (e.symm p j))
            (hm_succ.comp e.symm.measurable).aemeasurable]
      have hsplit : ∀ (rest : Fin m → Bool) (b : Bool),
          (∏ j : Fin (m + 1), g j (e.symm (b, rest) j)) =
          (∏ j : Fin m, g j.castSucc (rest j)) * g (Fin.last m) b := by
        intro rest b
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun j _ => ?_
          have hcast : j.castSucc = (Fin.last m).succAbove j := (congrFun Fin.succAbove_last j).symm
          change g j.castSucc (Fin.insertNth (α := fun _ => Bool) (Fin.last m) b rest j.castSucc) =
            g j.castSucc (rest j)
          rw [hcast, Fin.insertNth_apply_succAbove]
        · change g (Fin.last m) (Fin.insertNth (α := fun _ => Bool) (Fin.last m) b rest (Fin.last m)) =
            g (Fin.last m) b
          rw [Fin.insertNth_apply_same (α := fun _ => Bool)]
      simp_rw [hsplit]
      have hinner : ∀ rest : Fin m → Bool,
          ∫⁻ b, (∏ j : Fin m, g j.castSucc (rest j)) * g (Fin.last m) b ∂(bernoulli θ) =
          (∏ j : Fin m, g j.castSucc (rest j)) *
            (ENNReal.ofReal θ * g (Fin.last m) true + ENNReal.ofReal (1 - θ) * g (Fin.last m) false) := by
        intro rest
        rw [lintegral_const_mul _ (measurable_of_countable _), hber]
      simp_rw [hinner]
      rw [lintegral_mul_const _ (Finset.measurable_prod Finset.univ fun j _ =>
        (measurable_of_countable (g j.castSucc)).comp (measurable_pi_apply j)),
        ih (fun j => g j.castSucc), Fin.prod_univ_castSucc]
  exact hpi n f

theorem randBoM_expectedCost_le {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (E : Env) :
    expectedCost g v E (randBoM g v hg hv) ≤
      ENNReal.ofReal (1 + v / (g + v)) * JStarInf g v E := by
  set k := randBoM_k g v
  set θ := randBoM_θ g v
  have hk : 1 ≤ k := randBoM_k_pos hg hv
  have hθ0 : 0 ≤ θ := randBoM_θ_nonneg hg hv
  have hθ1 : θ ≤ 1 := randBoM_θ_le_one hg hv
  have hmu : (k : ℝ) + θ = 1 + v / g := by
    dsimp only [k, θ, randBoM_θ]; ring
  set p := (1 - θ) * pMax E k + θ * pMax E (k + 1)
  have hp_eq_int : p = ∫ t in Set.Ioo (0 : ℝ) 1, phiTwoPt k θ (tailProb E t) := by
    have hint_m : ∀ m : ℕ, IntegrableOn (fun t => 1 - (1 - tailProb E t) ^ m) (Set.Ioo (0 : ℝ) 1) volume := by
      intro m
      haveI : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      have hm : Measurable (fun t => 1 - (1 - tailProb E t) ^ m) := by
        have hpoly : Measurable (fun r : ℝ => 1 - (1 - r) ^ m) := by fun_prop
        exact hpoly.comp (tailProb_measurable E)
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun t => ?_)
      have h0 : 0 ≤ (1 - tailProb E t) ^ m := pow_nonneg (by linarith [tailProb_le_one E t]) m
      have h1 : (1 - tailProb E t) ^ m ≤ 1 :=
        pow_le_one₀ (by linarith [tailProb_le_one E t]) (by linarith [tailProb_nonneg E t])
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
    dsimp only [p, pMax]
    rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hint_m k).const_mul (1 - θ)) ((hint_m (k + 1)).const_mul θ)]
    rfl
  -- Lower bound on p via Lemma 2 and Lemma 3.
  set τ := tauStar g v hg hv E
  have hτ0 : 0 < τ := tauStar_pos hg hv E
  have hp_lower : τ * (g + v) / v ≤ p := by
    rw [hp_eq_int]
    set r₀ := tailProb E τ
    have hr₀_pos : 0 < r₀ := tauStar_tail_pos hg hv E
    have hr₀_le : r₀ ≤ 1 := tailProb_le_one E τ
    have hL2 := tail_integral_reduction hg hv E (k := k) (θ := θ) hθ0 hθ1
    have hL3 := three_factor_ineq hk hθ0 hθ1 hr₀_pos hr₀_le
    rw [hmu] at hL3
    have hfrac : (1 + v / g) / (1 + (1 + v / g - 1) * r₀) = (g + v) / (g + v * r₀) := by
      have hgvr : 0 < g + v * r₀ := by positivity
      field_simp [hg.ne', hgvr.ne']
      ring
    rw [hfrac] at hL3
    have hstep : τ / v * ((g + v) / (g + v * r₀)) * (g + v * r₀) ≤
        τ / v * (phiTwoPt k θ r₀ / r₀) * (g + v * r₀) := by
      have hpos1 : 0 ≤ τ / v := by positivity
      have hpos2 : 0 ≤ g + v * r₀ := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL3 hpos1) hpos2
    have hsimp : τ / v * ((g + v) / (g + v * r₀)) * (g + v * r₀) = τ * (g + v) / v := by
      have hgvr : 0 < g + v * r₀ := by positivity
      field_simp [hv.ne', hgvr.ne']
    linarith [hL2, hstep, hsimp]
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lower
  have hp_le : p ≤ 1 := by
    dsimp only [p]
    have h1 := pMax_le_one E k
    have h2 := pMax_le_one E (k + 1)
    nlinarith
  -- Compute expectedCost g v E (randBoM g v hg hv) = ENNReal.ofReal ((g + 2 * v) / p).
  have hexp_eq : expectedCost g v E (randBoM g v hg hv) = ENNReal.ofReal ((g + 2 * v) / p) := by
    unfold expectedCost jointLaw
    rw [lintegral_prod (f := fun q : (randBoM g v hg hv).Ω × (ℕ → ℝ × Bool) =>
        totalCost g v (randBoM g v hg hv) q.1 q.2)
      (measurable_totalCost g v (randBoM g v hg hv)).aemeasurable]
    let batch : (ℕ → Bool) → ℕ → ℕ := fun ω r => if ω r then k + 1 else k
    have hpos : ∀ ω r, 1 ≤ batch ω r := fun ω r => by dsimp only [batch]; split_ifs <;> omega
    have hbm : ∀ r, Measurable (fun ω : ℕ → Bool => batch ω r) := fun r =>
      (measurable_of_countable (fun b : Bool => if b then k + 1 else k)).comp (measurable_pi_apply r)
    have hfixed : ∀ ω : ℕ → Bool,
        ∫⁻ ξ, totalCost g v (randBoM g v hg hv) ω ξ ∂(streamLaw E) =
        ∑' r : ℕ,
          (∏ j ∈ Finset.range r, ENNReal.ofReal (1 - pMax E (batch ω j))) *
          ENNReal.ofReal (g * (batch ω r : ℝ) + v) := by
      intro ω
      exact blockPolicy_lintegral_fixed_ω hg hv E
        (bernoulliStream θ hθ0 hθ1) batch hpos hbm ω
    change ∫⁻ ω : ℕ → Bool, (∫⁻ ξ, totalCost g v (randBoM g v hg hv) ω ξ ∂(streamLaw E))
      ∂(bernoulliStream θ hθ0 hθ1) = _
    simp_rw [hfixed]
    rw [lintegral_tsum]
    · have hterm : ∀ r : ℕ,
          ∫⁻ ω, (∏ j ∈ Finset.range r, ENNReal.ofReal (1 - pMax E (batch ω j))) *
            ENNReal.ofReal (g * (batch ω r : ℝ) + v) ∂(bernoulliStream θ hθ0 hθ1) =
          ENNReal.ofReal (1 - p) ^ r * ENNReal.ofReal (g + 2 * v) := by
        intro r
        let f : Fin (r + 1) → Bool → ℝ≥0∞ := fun j b =>
          if j.1 < r then
            ENNReal.ofReal (1 - pMax E (if b then k + 1 else k))
          else
            ENNReal.ofReal (g * ((if b then k + 1 else k : ℕ) : ℝ) + v)
        have hprod_eq : ∀ ω : ℕ → Bool,
            (∏ j ∈ Finset.range r, ENNReal.ofReal (1 - pMax E (batch ω j))) *
              ENNReal.ofReal (g * (batch ω r : ℝ) + v) =
            ∏ j : Fin (r + 1), f j (ω j.1) := by
          intro ω
          rw [Fin.prod_univ_castSucc, ← Fin.prod_univ_eq_prod_range]
          congr 1
          · refine Finset.prod_congr rfl fun j _ => ?_
            simp [f, batch, j.2]
          · simp [f, batch]
        simp_rw [hprod_eq]
        rw [lintegral_bernoulliStream_prod hθ0 hθ1 (r + 1) f, Fin.prod_univ_castSucc]
        have hfail_fac : ∀ j : Fin r,
            ENNReal.ofReal θ * f j.castSucc true + ENNReal.ofReal (1 - θ) * f j.castSucc false =
            ENNReal.ofReal (1 - p) := by
          intro j
          simp only [f, Fin.coe_castSucc, j.2, ↓reduceIte, Bool.false_eq_true]
          rw [← ENNReal.ofReal_mul hθ0, ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ1),
              ← ENNReal.ofReal_add
                (mul_nonneg hθ0 (sub_nonneg.mpr (pMax_le_one E (k + 1))))
                (mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr (pMax_le_one E k)))]
          congr 1; dsimp only [p]; ring
        have hcost_fac :
            ENNReal.ofReal θ * f (Fin.last r) true + ENNReal.ofReal (1 - θ) * f (Fin.last r) false =
            ENNReal.ofReal (g + 2 * v) := by
          simp only [f, Fin.val_last, lt_irrefl, ↓reduceIte, Bool.false_eq_true]
          have hc1 : 0 ≤ θ * (g * ((k + 1 : ℕ) : ℝ) + v) := by
            have hk1 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            exact mul_nonneg hθ0 (by nlinarith)
          have hc2 : 0 ≤ (1 - θ) * (g * (k : ℝ) + v) := by
            have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
            exact mul_nonneg (sub_nonneg.mpr hθ1) (by nlinarith)
          rw [← ENNReal.ofReal_mul hθ0, ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ1),
              ← ENNReal.ofReal_add hc1 hc2]
          congr 1
          have hkg : g * ((k : ℝ) + θ) = g + v := by
            rw [hmu]; field_simp [hg.ne']
          push_cast
          linarith
        rw [hcost_fac]
        simp [hfail_fac]
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
      have h1sub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 - p) = ENNReal.ofReal p := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hp_le)]; norm_num
      rw [h1sub, mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hp_pos]
    · intro r
      refine (Measurable.mul ?_ ?_).aemeasurable
      · refine Finset.measurable_prod (Finset.range r) fun j _ => ?_
        exact (measurable_of_countable (fun n : ℕ => ENNReal.ofReal (1 - pMax E n))).comp (hbm j)
      · exact (measurable_of_countable (fun n : ℕ => ENNReal.ofReal (g * (n : ℝ) + v))).comp (hbm r)
  rw [hexp_eq, JStarInf_eq hg hv E, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hrhs : (1 + v / (g + v)) * (v / τ) = (g + 2 * v) / (τ * (g + v) / v) := by
    have hgv : 0 < g + v := by positivity
    field_simp [hgv.ne', hv.ne', hτ0.ne']
    ring
  rw [hrhs]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hp_lower

-- Section 7: Deterministic Best-of-⌈v/g⌉ Policy (Theorem 4, Part 2)

def detBoN (m : ℕ) (hm : 1 ≤ m) : Policy :=
  blockPolicy Unit (Measure.dirac ()) (fun _ _ => m) (fun _ _ => hm) (fun _ => measurable_const)

theorem detBoN_expectedCost_lt_two {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (E : Env) :
    let m := Nat.ceil (v / g)
    expectedCost g v E (detBoN m (Nat.one_le_iff_ne_zero.mpr (by
      have hpos : 0 < v / g := div_pos hv hg
      exact (Nat.ceil_pos.mpr hpos).ne'))) <
    2 * JStarInf g v E := by
  dsimp only
  set m := Nat.ceil (v / g)
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hv hg)).ne'
  set τ := tauStar g v hg hv E
  have hτ0 : 0 < τ := tauStar_pos hg hv E
  set r₀ := tailProb E τ
  have hr₀_pos : 0 < r₀ := tauStar_tail_pos hg hv E
  have hr₀_le : r₀ ≤ 1 := tailProb_le_one E τ
  have hp_eq : pMax E m = ∫ t in Set.Ioo (0 : ℝ) 1, phiTwoPt m 0 (tailProb E t) := by
    unfold pMax
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    unfold phiTwoPt; ring
  have hL2 := tail_integral_reduction hg hv E (k := m) (θ := 0) le_rfl (by norm_num)
  have hL3 := three_factor_ineq hm (θ := 0) le_rfl (by norm_num) hr₀_pos hr₀_le
  have hp_lower : τ / v * ((m : ℝ) / (1 + ((m : ℝ) - 1) * r₀)) * (g + v * r₀) ≤ pMax E m := by
    rw [hp_eq]
    have hstep : τ / v * (((m : ℝ) + 0) / (1 + ((m : ℝ) + 0 - 1) * r₀)) * (g + v * r₀) ≤
        τ / v * (phiTwoPt m 0 r₀ / r₀) * (g + v * r₀) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL3 (by positivity)) (by positivity)
    simpa using hstep.trans hL2
  have hden_pos : 0 < 1 + ((m : ℝ) - 1) * r₀ := by
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    nlinarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hp_pos : 0 < pMax E m := lt_of_lt_of_le (by positivity) hp_lower
  have hp_le : pMax E m ≤ 1 := pMax_le_one E m
  have hexp_eq : expectedCost g v E (detBoN m hm) = ENNReal.ofReal ((g * (m : ℝ) + v) / pMax E m) := by
    unfold expectedCost jointLaw
    rw [lintegral_prod (f := fun q : (detBoN m hm).Ω × (ℕ → ℝ × Bool) =>
        totalCost g v (detBoN m hm) q.1 q.2)
      (measurable_totalCost g v (detBoN m hm)).aemeasurable]
    change ∫⁻ ω : Unit, (∫⁻ ξ, totalCost g v (detBoN m hm) ω ξ ∂(streamLaw E))
      ∂(Measure.dirac ()) = _
    rw [lintegral_dirac]
    unfold detBoN
    rw [blockPolicy_lintegral_fixed_ω hg hv E (Measure.dirac ()) (fun _ _ => m)
          (fun _ _ => hm) (fun _ => measurable_const) ()]
    simp only [Finset.prod_const, Finset.card_range, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    have h1sub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 - pMax E m) = ENNReal.ofReal (pMax E m) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hp_le)]; norm_num
    rw [h1sub, mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hp_pos]
  rw [hexp_eq, JStarInf_eq hg hv E]
  have h2_eq : (2 : ℝ≥0∞) * ENNReal.ofReal (v / τ) = ENNReal.ofReal (2 * (v / τ)) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  rw [h2_eq, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  -- Strict inequality: (g * m + v) / pMax E m < 2 * (v / τ).
  have hceil_lt : (m : ℝ) - 1 < v / g := by
    have h1 : (m - 1 : ℕ) < v / g := by
      by_contra hge
      push_neg at hge
      have hle : m ≤ m - 1 := Nat.ceil_le.mpr hge
      omega
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub hm |>.trans (by simp)
    linarith
  have hceil_ge : v / g ≤ (m : ℝ) := Nat.le_ceil (v / g)
  have hgm1 : g * ((m : ℝ) - 1) < v := by
    have := mul_lt_mul_of_pos_left hceil_lt hg
    rwa [mul_div_cancel₀ _ hg.ne'] at this
  have hgm2 : v ≤ g * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hceil_ge hg.le
    rwa [mul_div_cancel₀ _ hg.ne'] at this
  have hratio_gt : g + g * ((m : ℝ) - 1) * r₀ < g + v * r₀ := by nlinarith
  have hp_strict : τ / v * (g * (m : ℝ)) < pMax E m := by
    have hlt : τ / v * (g * (m : ℝ)) <
        τ / v * ((m : ℝ) / (1 + ((m : ℝ) - 1) * r₀)) * (g + v * r₀) := by
      have heq : τ / v * ((m : ℝ) / (1 + ((m : ℝ) - 1) * r₀)) * (g + v * r₀) =
          τ / v * (g * (m : ℝ)) * ((g + v * r₀) / (g + g * ((m : ℝ) - 1) * r₀)) := by
        have hg_den : 0 < g + g * ((m : ℝ) - 1) * r₀ := by
          have : g + g * ((m : ℝ) - 1) * r₀ = g * (1 + ((m : ℝ) - 1) * r₀) := by ring
          rw [this]; positivity
        field_simp [hv.ne', hden_pos.ne', hg_den.ne']
      rw [heq]
      have hgt1 : 1 < (g + v * r₀) / (g + g * ((m : ℝ) - 1) * r₀) := by
        have hg_den : 0 < g + g * ((m : ℝ) - 1) * r₀ := by
          have : g + g * ((m : ℝ) - 1) * r₀ = g * (1 + ((m : ℝ) - 1) * r₀) := by ring
          rw [this]; positivity
        exact (one_lt_div hg_den).mpr hratio_gt
      have hpos_pre : 0 < τ / v * (g * (m : ℝ)) := by positivity
      linarith [mul_lt_mul_of_pos_left hgt1 hpos_pre]
    exact lt_of_lt_of_le hlt hp_lower
  calc (g * (m : ℝ) + v) / pMax E m
      < (g * (m : ℝ) + v) / (τ / v * (g * (m : ℝ))) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) hp_strict
    _ = (1 + v / (g * (m : ℝ))) * (v / τ) := by
        field_simp [hv.ne', hτ0.ne', hg.ne', hm_pos.ne']
    _ ≤ 2 * (v / τ) := by
        have hle1 : v / (g * (m : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr hgm2
        have hvτ : 0 ≤ v / τ := by positivity
        nlinarith

-- Summary upper bounds on optimalPriceRatio and universalRatio.
theorem optimalPriceRatio_le {g v : ℝ} (hg : 0 < g) (hv : 0 < v) :
    optimalPriceRatio g v ≤ ENNReal.ofReal (1 + v / (g + v)) := by
  calc optimalPriceRatio g v
      ≤ competitiveRatio g v (randBoM g v hg hv) := iInf_le _ _
    _ ≤ ENNReal.ofReal (1 + v / (g + v)) := by
        refine iSup_le fun E => ?_
        have hJ_pos : 0 < JStarInf g v E := by
          rw [JStarInf_eq hg hv E]
          exact ENNReal.ofReal_pos.mpr (div_pos hv (tauStar_pos hg hv E))
        have hJ_ne_top : JStarInf g v E ≠ ⊤ := by
          rw [JStarInf_eq hg hv E]; exact ENNReal.ofReal_ne_top
        exact ENNReal.div_le_of_le_mul (randBoM_expectedCost_le hg hv E)

theorem universalRatio_le_two : universalRatio ≤ 2 := by
  let A : (g v : ℝ) → 0 < g → 0 < v → Policy := fun g v hg hv => randBoM g v hg hv
  calc universalRatio
      ≤ ⨆ (g : {x : ℝ // 0 < x}), ⨆ (v : {x : ℝ // 0 < x}),
          competitiveRatio g.1 v.1 (A g.1 v.1 g.2 v.2) := iInf_le _ A
    _ ≤ 2 := by
        refine iSup_le fun g => iSup_le fun v => iSup_le fun E => ?_
        have h1 : expectedCost g.1 v.1 E (A g.1 v.1 g.2 v.2) / JStarInf g.1 v.1 E ≤
            ENNReal.ofReal (1 + v.1 / (g.1 + v.1)) :=
          ENNReal.div_le_of_le_mul (randBoM_expectedCost_le g.2 v.2 E)
        refine h1.trans ?_
        have hlt : 1 + v.1 / (g.1 + v.1) ≤ 2 := by
          have hgv : 0 < g.1 + v.1 := by linarith [g.2, v.2]
          have : v.1 / (g.1 + v.1) ≤ 1 := (div_le_one hgv).mpr (by linarith [g.2])
          linarith
        calc ENNReal.ofReal (1 + v.1 / (g.1 + v.1))
            ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hlt
          _ = 2 := by norm_num

-- ============================================================================
-- Part III-A: Reciprocal Abel-Laplace Inequality (Lemma 5)
-- ============================================================================

-- Section 1: Kernel W(z) = exp(2z - exp z) and Basic Real Integral Helpers

def kernelW (z : ℝ) : ℝ := Real.exp (2 * z - Real.exp z)

lemma kernelW_pos (z : ℝ) : 0 < kernelW z := Real.exp_pos _

lemma kernelW_nonneg (z : ℝ) : 0 ≤ kernelW z := (kernelW_pos z).le

lemma kernelW_continuous : Continuous kernelW := by
  unfold kernelW; fun_prop

lemma kernelW_le_exp_two (z : ℝ) : kernelW z ≤ Real.exp (2 * z) := by
  unfold kernelW
  exact Real.exp_le_exp.mpr (by linarith [Real.exp_pos z])

lemma integral_comp_exp_Ioi (g : ℝ → ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), g y = ∫ t : ℝ, Real.exp t * g (Real.exp t) := by
  have himg : Real.exp '' (Set.univ : Set ℝ) = Set.Ioi (0 : ℝ) := by
    rw [Set.image_univ]; exact Real.range_exp
  rw [← himg]
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := (Set.univ : Set ℝ)) MeasurableSet.univ
    (f := Real.exp) (f' := Real.exp)
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    (Real.exp_injective.injOn) g
  rw [h, setIntegral_univ]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [abs_of_pos (Real.exp_pos t), smul_eq_mul]

lemma integral_exp_neg_mul_Ici (c : ℝ) (hc : 0 < c) (a : ℝ) :
    ∫ z in Set.Ici a, Real.exp (-c * z) = Real.exp (-c * a) / c := by
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (neg_lt_zero.mpr hc) a]
  field_simp [hc.ne']

lemma integral_exp_neg_mul_Ioc (c : ℝ) (hc : 0 < c) (a b : ℝ) (hab : a ≤ b) :
    ∫ y in Set.Ioc a b, Real.exp (-c * y) = (Real.exp (-c * a) - Real.exp (-c * b)) / c := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y => -(Real.exp (-c * y) / c)) (Real.exp (-c * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y => -c * y) (-c) x := by
      simpa using (hasDerivAt_id x).const_mul (-c)
    have h2 : HasDerivAt (fun y => Real.exp (-c * y)) (Real.exp (-c * x) * (-c)) x := h1.exp
    convert (h2.div_const c).neg using 1
    field_simp [hc.ne']
  have hint : IntervalIntegrable (fun y => Real.exp (-c * y)) volume a b :=
    (by fun_prop : Continuous (fun y => Real.exp (-c * y))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

lemma integrable_kernelW : Integrable kernelW volume := by
  have h1 : IntegrableOn kernelW (Set.Iic 0) volume := by
    refine Integrable.mono' (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) 0)
      kernelW_continuous.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (kernelW_pos z)]
    exact kernelW_le_exp_two z
  have h2 : IntegrableOn kernelW (Set.Ioi 0) volume := by
    have hbd : ∀ z : ℝ, kernelW z ≤ Real.exp (3 * Real.log 3 - 3) * Real.exp (-z) := by
      intro z
      have hlin : 1 + (z - Real.log 3) ≤ Real.exp (z - Real.log 3) :=
        by linarith [Real.add_one_le_exp (z - Real.log 3)]
      have hexp3 : Real.exp (z - Real.log 3) = Real.exp z / 3 := by
        rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      rw [hexp3] at hlin
      have h3 : 3 * z + 3 - 3 * Real.log 3 ≤ Real.exp z := by linarith
      unfold kernelW
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    refine Integrable.mono'
      ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (Real.exp (3 * Real.log 3 - 3)))
      kernelW_continuous.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (kernelW_pos z)]
    simpa using hbd z
  have hunion : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := (Set.Iic_union_Ioi).symm
  rw [← integrableOn_univ, hunion]
  exact h1.union h2

lemma integrable_abs_mul_kernelW : Integrable (fun z : ℝ => |z| * kernelW z) volume := by
  have hcont : Continuous (fun z : ℝ => |z| * kernelW z) :=
    continuous_abs.mul kernelW_continuous
  have h1 : IntegrableOn (fun z : ℝ => |z| * kernelW z) (Set.Iic 0) volume := by
    refine Integrable.mono'
      (by simpa using integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0)
      hcont.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Iic fun z hz => ?_)
    have hz0 : z ≤ 0 := hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg z) (kernelW_nonneg z)),
        abs_of_nonpos hz0]
    have hnz : -z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
    calc (-z) * kernelW z
        ≤ (-z) * Real.exp (2 * z) := mul_le_mul_of_nonneg_left (kernelW_le_exp_two z) (by linarith)
      _ ≤ Real.exp (-z) * Real.exp (2 * z) := mul_le_mul_of_nonneg_right hnz (Real.exp_pos _).le
      _ = Real.exp z := by rw [← Real.exp_add]; congr 1; ring
  have h2 : IntegrableOn (fun z : ℝ => |z| * kernelW z) (Set.Ioi 0) volume := by
    have hbd : ∀ z : ℝ, 0 < z → |z| * kernelW z ≤ Real.exp (4 * Real.log 4 - 4) * Real.exp (-z) := by
      intro z hz
      rw [abs_of_pos hz]
      have hz_exp : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
      have hlin : 1 + (z - Real.log 4) ≤ Real.exp (z - Real.log 4) :=
        by linarith [Real.add_one_le_exp (z - Real.log 4)]
      have hexp4 : Real.exp (z - Real.log 4) = Real.exp z / 4 := by
        rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      rw [hexp4] at hlin
      have h4 : 4 * z + 4 - 4 * Real.log 4 ≤ Real.exp z := by linarith
      calc z * kernelW z
          ≤ Real.exp z * Real.exp (2 * z - Real.exp z) :=
            mul_le_mul_of_nonneg_right hz_exp (kernelW_nonneg z)
        _ = Real.exp (3 * z - Real.exp z) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (4 * Real.log 4 - 4 + (-z)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (4 * Real.log 4 - 4) * Real.exp (-z) := Real.exp_add _ _
    refine Integrable.mono'
      ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (Real.exp (4 * Real.log 4 - 4)))
      hcont.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg z) (kernelW_nonneg z))]
    simpa using hbd z hz
  have hunion : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := (Set.Iic_union_Ioi).symm
  rw [← integrableOn_univ, hunion]
  exact h1.union h2

lemma integral_kernelW_eq_one : ∫ z : ℝ, kernelW z = 1 := by
  have h1 : ∫ z : ℝ, kernelW z = ∫ y in Set.Ioi (0 : ℝ), y * Real.exp (-y) := by
    rw [integral_comp_exp_Ioi (fun y => y * Real.exp (-y))]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    unfold kernelW
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [h1]
  have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x => -(x + 1) * Real.exp (-x)) (y * Real.exp (-y)) y := by
    intro y _
    have h1 : HasDerivAt (fun x => -(x + 1)) (-1) y := by
      have ha : HasDerivAt (fun x : ℝ => x + 1) (1 + 0) y :=
        (hasDerivAt_id y).add (hasDerivAt_const y 1)
      convert ha.neg using 1
      ring
    have h2 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-y) * (-1)) y :=
      (hasDerivAt_id y).neg.exp
    convert h1.mul h2 using 1
    ring
  have hcont : ContinuousWithinAt (fun x : ℝ => -(x + 1) * Real.exp (-x)) (Set.Ici 0) 0 :=
    (by fun_prop : Continuous (fun x : ℝ => -(x + 1) * Real.exp (-x))).continuousWithinAt
  have htend : Tendsto (fun x : ℝ => -(x + 1) * Real.exp (-x)) atTop (𝓝 0) := by
    have hpow1 : Tendsto (fun x : ℝ => x ^ 1 * Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hpow0 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hsum : Tendsto (fun x : ℝ => -(x ^ 1 * Real.exp (-x) + Real.exp (-x))) atTop (𝓝 (-(0 + 0))) :=
      (hpow1.add hpow0).neg
    simpa [pow_one, add_mul, neg_add, neg_mul] using hsum
  have hint : IntegrableOn (fun y : ℝ => y * Real.exp (-y)) (Set.Ioi 0) volume := by
    have hbd : ∀ y : ℝ, 0 < y → y * Real.exp (-y) ≤ 2 * Real.exp (-(1 / 2 : ℝ) * y) := by
      intro y hy
      have hhalf : y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
      calc y * Real.exp (-y)
          = 2 * (y / 2) * Real.exp (-y) := by ring
        _ ≤ 2 * Real.exp (y / 2) * Real.exp (-y) := by
            have := Real.exp_pos (-y)
            nlinarith
        _ = 2 * Real.exp (-(1 / 2 : ℝ) * y) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    refine Integrable.mono'
      ((integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2 : ℝ)) < 0) 0).const_mul 2)
      (by fun_prop : Continuous (fun y : ℝ => y * Real.exp (-y))).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hy.le (Real.exp_pos _).le)]
    exact hbd y hy
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  simpa using hftc

-- Section 2: Step 4.1 (Uniform Linear Growth Bounds)

lemma step41_s0_le {A_bd : ℝ} {s : ℕ → ℝ} (hs_nn : ∀ k, 0 ≤ s k)
    (hsumA : ∀ p ∈ Set.Ioo (0 : ℝ) 1, Summable (fun k : ℕ => (1 - p) ^ k * s k))
    (hineqA : ∀ p ∈ Set.Ioo (0 : ℝ) 1, p ^ 2 * (∑' k : ℕ, (1 - p) ^ k * s k) ≤ A_bd) :
    s 0 ≤ A_bd := by
  have hp_seq : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 2)) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro n
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    constructor
    · have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    · have : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one (by linarith)
      linarith
  have hle_n : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 2)) ^ 2 * s 0 ≤ A_bd := by
    intro n
    set p := 1 - 1 / ((n : ℝ) + 2)
    have hp := hp_seq n
    have h0_le : s 0 ≤ ∑' k : ℕ, (1 - p) ^ k * s k := by
      have hterm0 : s 0 = (1 - p) ^ 0 * s 0 := by simp
      rw [hterm0]
      exact (hsumA p hp).le_tsum 0 fun k _ => mul_nonneg (pow_nonneg (by linarith [hp.2]) k) (hs_nn k)
    calc p ^ 2 * s 0
        ≤ p ^ 2 * ∑' k : ℕ, (1 - p) ^ k * s k := mul_le_mul_of_nonneg_left h0_le (sq_nonneg p)
      _ ≤ A_bd := hineqA p hp
  have htend : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) ^ 2 * s 0) atTop (𝓝 ((1 - 0) ^ 2 * s 0)) := by
    have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat
      have hshift : Tendsto (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        h1.comp (tendsto_add_atTop_nat 1)
      refine hshift.congr fun n => ?_
      push_cast; ring_nf
    exact ((tendsto_const_nhds.sub hinv).pow 2).mul_const (s 0)
  have hlim := le_of_tendsto htend (Eventually.of_forall hle_n)
  simpa using hlim

lemma step41_linear_upper {A_bd : ℝ} (hA : 0 < A_bd) {s : ℕ → ℝ}
    (hs_mono : Monotone s) (hs_nn : ∀ k, 0 ≤ s k)
    (hsumA : ∀ p ∈ Set.Ioo (0 : ℝ) 1, Summable (fun k : ℕ => (1 - p) ^ k * s k))
    (hineqA : ∀ p ∈ Set.Ioo (0 : ℝ) 1, p ^ 2 * (∑' k : ℕ, (1 - p) ^ k * s k) ≤ A_bd)
    (n : ℕ) :
    s n ≤ Real.exp 1 * A_bd * ((n : ℝ) + 1) := by
  by_cases hn : n = 0
  · subst hn
    have h0 := step41_s0_le hs_nn hsumA hineqA
    have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    simp only [Nat.cast_zero, zero_add, mul_one]
    nlinarith
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    set p : ℝ := 1 / ((n : ℝ) + 1)
    have hp : p ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor
      · exact div_pos zero_lt_one (by linarith)
      · exact (div_lt_one (by linarith)).mpr (by linarith)
    have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp.2
    -- Lower bound the sum by restricting to k ≥ n where s k ≥ s n.
    have htail_sum : HasSum (fun m : ℕ => (1 - p) ^ (n + m) * s n)
        ((1 - p) ^ n * s n * ((n : ℝ) + 1)) := by
      have hgeom := hasSum_geometric_of_lt_one h1mp_pos.le (by linarith [hp.1])
      have h1 : (1 - (1 - p))⁻¹ = (n : ℝ) + 1 := by
        simp only [sub_sub_cancel, p, one_div, inv_inv]
      rw [h1] at hgeom
      have hmul := (hgeom.mul_left ((1 - p) ^ n * s n))
      convert hmul using 1
      funext m; rw [pow_add]; ring
    have hle_tail : (1 - p) ^ n * s n * ((n : ℝ) + 1) ≤ ∑' k : ℕ, (1 - p) ^ k * s k := by
      have hshift : Summable (fun m : ℕ => (1 - p) ^ (n + m) * s (n + m)) :=
        (hsumA p hp).comp_injective (add_right_injective n)
      have h1 : (1 - p) ^ n * s n * ((n : ℝ) + 1) ≤ ∑' m : ℕ, (1 - p) ^ (n + m) * s (n + m) := by
        rw [← htail_sum.tsum_eq]
        exact htail_sum.summable.tsum_le_tsum
          (fun m => mul_le_mul_of_nonneg_left (hs_mono (Nat.le_add_right n m))
            (pow_nonneg h1mp_pos.le _)) hshift
      have h2 : ∑' m : ℕ, (1 - p) ^ (n + m) * s (n + m) ≤ ∑' k : ℕ, (1 - p) ^ k * s k := by
        rw [← (hsumA p hp).sum_add_tsum_nat_add n]
        have hpref : 0 ≤ ∑ k ∈ Finset.range n, (1 - p) ^ k * s k :=
          Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg h1mp_pos.le _) (hs_nn k)
        have hcomm : (fun m : ℕ => (1 - p) ^ (n + m) * s (n + m)) =
            (fun m : ℕ => (1 - p) ^ (m + n) * s (m + n)) := by
          funext m; rw [add_comm]
        rw [hcomm]
        linarith
      exact h1.trans h2
    have hbound1 : (1 - p) ^ n * s n / ((n : ℝ) + 1) ≤ A_bd := by
      have h := (mul_le_mul_of_nonneg_left hle_tail (sq_nonneg p)).trans (hineqA p hp)
      have halg : p ^ 2 * ((1 - p) ^ n * s n * ((n : ℝ) + 1)) = (1 - p) ^ n * s n / ((n : ℝ) + 1) := by
        dsimp only [p]; field_simp [(by linarith : (n : ℝ) + 1 ≠ 0)]
      linarith
    -- Show 1 / exp 1 ≤ (1 - p) ^ n via ((1 - p)⁻¹)^n = (1 + 1/n)^n ≤ exp 1.
    have hexp_inv : 1 / Real.exp 1 ≤ (1 - p) ^ n := by
      have h1mp_eq : (1 - p)⁻¹ = 1 + 1 / (n : ℝ) := by
        dsimp only [p]; field_simp [(by linarith : (n : ℝ) + 1 ≠ 0), hn_pos.ne']; ring
      have hpow_le : ((1 - p)⁻¹) ^ n ≤ Real.exp 1 := by
        rw [h1mp_eq]
        have hbase : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
          linarith [Real.add_one_le_exp (1 / (n : ℝ))]
        calc (1 + 1 / (n : ℝ)) ^ n
            ≤ (Real.exp (1 / (n : ℝ))) ^ n := pow_le_pow_left₀ (by positivity) hbase n
          _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
          _ = Real.exp 1 := by rw [mul_one_div_cancel hn_pos.ne']
      rw [inv_pow] at hpow_le
      have hpos_pow : 0 < (1 - p) ^ n := pow_pos h1mp_pos n
      rw [div_le_iff₀ (Real.exp_pos 1)]
      have := mul_le_mul_of_nonneg_left hpow_le hpos_pow.le
      rw [mul_inv_cancel₀ hpos_pow.ne'] at this
      linarith
    have hsn_le : s n / ((n : ℝ) + 1) * (1 / Real.exp 1) ≤ A_bd := by
      calc s n / ((n : ℝ) + 1) * (1 / Real.exp 1)
          ≤ s n / ((n : ℝ) + 1) * (1 - p) ^ n :=
            mul_le_mul_of_nonneg_left hexp_inv (div_nonneg (hs_nn n) (by linarith))
        _ = (1 - p) ^ n * s n / ((n : ℝ) + 1) := by ring
        _ ≤ A_bd := hbound1
    have hprod := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsn_le (Real.exp_pos 1).le) (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
    have hlhs : s n / ((n : ℝ) + 1) * (1 / Real.exp 1) * Real.exp 1 * ((n : ℝ) + 1) = s n := by
      field_simp [(by linarith : (n : ℝ) + 1 ≠ 0), (Real.exp_pos 1).ne']
    rw [hlhs] at hprod
    linarith

lemma step41_linear_lower {c B_bd : ℝ} (hc : 0 < c) (hB : 0 < B_bd) {s : ℕ → ℝ}
    (hs_mono : Monotone s) (hs_lower : ∀ k, c ≤ s k)
    (hsumB : ∀ lam > (0 : ℝ), Summable (fun k : ℕ => Real.exp (-lam * s k)))
    (hineqB : ∀ lam > (0 : ℝ), lam * (∑' k : ℕ, Real.exp (-lam * s k)) ≤ B_bd * (1 + (1 + c) * lam))
    (n : ℕ) :
    c / (Real.exp 1 * B_bd * (1 + 2 * c)) * ((n : ℝ) + 1) ≤ s n := by
  have hsn_pos : 0 < s n := lt_of_lt_of_le hc (hs_lower n)
  set lam : ℝ := 1 / s n
  have hlam : 0 < lam := div_pos zero_lt_one hsn_pos
  have hfin_sum : ((n : ℝ) + 1) * Real.exp (-1) ≤ ∑' k : ℕ, Real.exp (-lam * s k) := by
    have h1 : ((n : ℝ) + 1) * Real.exp (-1) ≤ ∑ k ∈ Finset.range (n + 1), Real.exp (-lam * s k) := by
      have hcard : ((n : ℝ) + 1) * Real.exp (-1) =
          ∑ _ ∈ Finset.range (n + 1), Real.exp (-1) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hcard]
      refine Finset.sum_le_sum fun k hk => ?_
      have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine Real.exp_le_exp.mpr ?_
      have hsk : s k ≤ s n := hs_mono hle
      dsimp only [lam]
      have : s k / s n ≤ 1 := (div_le_one hsn_pos).mpr hsk
      linarith [show -((1 : ℝ) / s n) * s k = -(s k / s n) by ring]
    exact h1.trans ((hsumB lam hlam).sum_le_tsum (Finset.range (n + 1)) fun k _ => (Real.exp_pos _).le)
  have hB_est : lam * (((n : ℝ) + 1) * Real.exp (-1)) ≤ B_bd * ((1 + 2 * c) / c) := by
    have h1 := (mul_le_mul_of_nonneg_left hfin_sum hlam.le).trans (hineqB lam hlam)
    have h2 : 1 + (1 + c) * lam ≤ (1 + 2 * c) / c := by
      have hlam_le : lam ≤ 1 / c := one_div_le_one_div_of_le hc (hs_lower n)
      have h3 : 1 + (1 + c) * lam ≤ 1 + (1 + c) * (1 / c) := by nlinarith
      have h4 : 1 + (1 + c) * (1 / c) = (1 + 2 * c) / c := by field_simp [hc.ne']; ring
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hB.le)
  have hden_pos : 0 < Real.exp 1 * B_bd * (1 + 2 * c) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB_est (Real.exp_pos 1).le) hc.le) hsn_pos.le
  have hlhs : lam * (((n : ℝ) + 1) * Real.exp (-1)) * Real.exp 1 * c * s n = c * ((n : ℝ) + 1) := by
    have hexp : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    dsimp only [lam]
    calc 1 / s n * (((n : ℝ) + 1) * Real.exp (-1)) * Real.exp 1 * c * s n
        = (1 / s n * s n) * (Real.exp (-1) * Real.exp 1) * (c * ((n : ℝ) + 1)) := by ring
      _ = c * ((n : ℝ) + 1) := by rw [one_div_mul_cancel hsn_pos.ne', hexp]; ring
  have hrhs : B_bd * ((1 + 2 * c) / c) * Real.exp 1 * c * s n =
      s n * (Real.exp 1 * B_bd * (1 + 2 * c)) := by
    field_simp [hc.ne']
  linarith

-- Section 3: Step 4.2 (Continuous sCont, Counting MCount, Galois Equivalence, Laplace Identities)

def sCont (s : ℕ → ℝ) (y : ℝ) : ℝ := s (Nat.ceil y - 1)

def MCount (s : ℕ → ℝ) (c_min x : ℝ) : ℕ :=
  ((Finset.range (Nat.floor (max x 0 / c_min) + 2)).filter (fun k => s k ≤ x)).card

lemma sCont_mono {s : ℕ → ℝ} (hs : Monotone s) : Monotone (sCont s) := by
  intro y₁ y₂ hle
  exact hs (Nat.sub_le_sub_right (Nat.ceil_mono hle) 1)

lemma sCont_eq_of_Ioc (s : ℕ → ℝ) (k : ℕ) {y : ℝ} (hy : y ∈ Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :
    sCont s y = s k := by
  unfold sCont
  have hceil : Nat.ceil y = k + 1 := by
    refine le_antisymm ?_ ?_
    · exact Nat.ceil_le.mpr hy.2
    · exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr hy.1)
  rw [hceil, Nat.add_sub_cancel]

lemma mem_filter_MCount_iff {s : ℕ → ℝ} {c_min : ℝ} (hcmin : 0 < c_min)
    (hs_lb : ∀ k : ℕ, c_min * ((k : ℝ) + 1) ≤ s k) (x : ℝ) (k : ℕ) :
    k ∈ (Finset.range (Nat.floor (max x 0 / c_min) + 2)).filter (fun j => s j ≤ x) ↔ s k ≤ x := by
  simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro hsk
  have h1 : (k : ℝ) + 1 ≤ x / c_min := (le_div_iff₀ hcmin).mpr (by linarith [hs_lb k])
  have h2 : x / c_min ≤ max x 0 / c_min := div_le_div_of_nonneg_right (le_max_left x 0) hcmin.le
  have h3 : (k : ℝ) < (Nat.floor (max x 0 / c_min) : ℝ) + 1 := by
    linarith [Nat.lt_floor_add_one (max x 0 / c_min)]
  have h4 : k < Nat.floor (max x 0 / c_min) + 1 := by exact_mod_cast h3
  omega

lemma filter_MCount_eq_range {s : ℕ → ℝ} {c_min : ℝ} (hcmin : 0 < c_min)
    (hs_mono : Monotone s) (hs_lb : ∀ k : ℕ, c_min * ((k : ℝ) + 1) ≤ s k) (x : ℝ) :
    (Finset.range (Nat.floor (max x 0 / c_min) + 2)).filter (fun j => s j ≤ x) =
      Finset.range (MCount s c_min x) := by
  set S := (Finset.range (Nat.floor (max x 0 / c_min) + 2)).filter (fun j => s j ≤ x)
  have hdown : ∀ a b : ℕ, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    rw [mem_filter_MCount_iff hcmin hs_lb] at hb ⊢
    exact (hs_mono hab).trans hb
  -- Any downward-closed finite subset of ℕ equals Finset.range S.card.
  have hrange : ∀ (T : Finset ℕ), (∀ a b, a ≤ b → b ∈ T → a ∈ T) → T = Finset.range T.card := by
    intro T hT
    have hsub : T ⊆ Finset.range T.card := by
      intro b hb
      rw [Finset.mem_range]
      have hlt : Finset.range (b + 1) ⊆ T := fun a ha =>
        hT a b (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) hb
      have hcard := Finset.card_le_card hlt
      rw [Finset.card_range] at hcard
      omega
    exact Finset.eq_of_subset_of_card_le hsub (by simp)
  exact hrange S hdown

lemma s_le_iff_lt_MCount {s : ℕ → ℝ} {c_min : ℝ} (hcmin : 0 < c_min)
    (hs_mono : Monotone s) (hs_lb : ∀ k : ℕ, c_min * ((k : ℝ) + 1) ≤ s k) (x : ℝ) (k : ℕ) :
    s k ≤ x ↔ k < MCount s c_min x := by
  rw [← mem_filter_MCount_iff hcmin hs_lb x k, filter_MCount_eq_range hcmin hs_mono hs_lb x,
      Finset.mem_range]

lemma MCount_mono {s : ℕ → ℝ} {c_min : ℝ} (hcmin : 0 < c_min)
    (hs_mono : Monotone s) (hs_lb : ∀ k : ℕ, c_min * ((k : ℝ) + 1) ≤ s k) :
    Monotone (fun x : ℝ => (MCount s c_min x : ℝ)) := by
  intro x₁ x₂ hle
  rw [Nat.cast_le]
  by_contra hgt
  push_neg at hgt
  have h1 : s (MCount s c_min x₂) ≤ x₁ := (s_le_iff_lt_MCount hcmin hs_mono hs_lb x₁ _).mpr hgt
  have h2 : MCount s c_min x₂ < MCount s c_min x₂ :=
    (s_le_iff_lt_MCount hcmin hs_mono hs_lb x₂ _).mp (h1.trans hle)
  exact Nat.lt_irrefl _ h2

-- Exact Galois equivalence (9): sCont s y ≤ x ↔ y ≤ MCount s c_min x for y > 0.
lemma galois_sCont_MCount {s : ℕ → ℝ} {c_min : ℝ} (hcmin : 0 < c_min)
    (hs_mono : Monotone s) (hs_lb : ∀ k : ℕ, c_min * ((k : ℝ) + 1) ≤ s k)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    sCont s y ≤ x ↔ y ≤ (MCount s c_min x : ℝ) := by
  unfold sCont
  rw [s_le_iff_lt_MCount hcmin hs_mono hs_lb x (Nat.ceil y - 1)]
  have hceil_pos : 1 ≤ Nat.ceil y := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hy).ne'
  constructor
  · intro hlt
    exact Nat.ceil_le.mp (by omega)
  · intro hle
    have := Nat.ceil_le.mpr hle
    omega

-- Laplace identity for A(u) (11).
lemma laplace_A_bound {A_bd c_max : ℝ} (hA : 0 < A_bd) (hcmax : 0 < c_max)
    {s : ℕ → ℝ} (hs_mono : Monotone s) (hs_nn : ∀ k, 0 ≤ s k)
    (hs_ub : ∀ k, s k ≤ c_max * ((k : ℝ) + 1))
    (hsumA : ∀ p ∈ Set.Ioo (0 : ℝ) 1, Summable (fun k : ℕ => (1 - p) ^ k * s k))
    (hineqA : ∀ p ∈ Set.Ioo (0 : ℝ) 1, p ^ 2 * (∑' k : ℕ, (1 - p) ^ k * s k) ≤ A_bd)
    (u : ℝ) :
    Integrable (fun t : ℝ => kernelW (t - u) * (sCont s (Real.exp t) / Real.exp t)) volume ∧
    ∫ t : ℝ, kernelW (t - u) * (sCont s (Real.exp t) / Real.exp t) ≤ (1 + Real.exp (-u)) * A_bd := by
  set mu : ℝ := Real.exp (-u)
  have hmu : 0 < mu := Real.exp_pos (-u)
  set p : ℝ := 1 - Real.exp (-mu)
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    · linarith [Real.exp_pos (-mu)]
  have hmeas_sCont : Measurable (sCont s) := (sCont_mono hs_mono).measurable
  -- Compute lintegral over y ∈ Ioi 0 by partitioning into (k, k + 1].
  have hlint_y : ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (mu ^ 2 * Real.exp (-mu * y) * sCont s y) =
      ENNReal.ofReal (mu / p * (p ^ 2 * ∑' k : ℕ, (1 - p) ^ k * s k)) := by
    have hunion : Set.Ioi (0 : ℝ) = ⋃ k : ℕ, Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
      ext y
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro hy
        refine ⟨Nat.ceil y - 1, ?_, ?_⟩
        · have hcpos : 1 ≤ Nat.ceil y := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hy).ne'
          have hlt : ((Nat.ceil y - 1 : ℕ) : ℝ) < y := by
            by_contra hge
            push_neg at hge
            have := Nat.ceil_le.mpr hge
            omega
          exact hlt
        · have hcpos : 1 ≤ Nat.ceil y := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hy).ne'
          have : Nat.ceil y - 1 + 1 = Nat.ceil y := Nat.sub_add_cancel hcpos
          rw [this]
          exact Nat.le_ceil y
      · rintro ⟨k, hk1, _⟩
        exact lt_of_le_of_lt (Nat.cast_nonneg k) hk1
    have hdisj : Pairwise fun i j : ℕ =>
        Disjoint (Set.Ioc (i : ℝ) ((i + 1 : ℕ) : ℝ)) (Set.Ioc (j : ℝ) ((j + 1 : ℕ) : ℝ)) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro y hi hj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
        linarith [hi.2, hj.1]
      · have : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)
        linarith [hj.2, hi.1]
    rw [hunion, lintegral_iUnion (fun k => measurableSet_Ioc) hdisj]
    have hpiece : ∀ k : ℕ,
        ∫⁻ y in Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ),
          ENNReal.ofReal (mu ^ 2 * Real.exp (-mu * y) * sCont s y) =
        ENNReal.ofReal (mu / p * (p ^ 2 * ((1 - p) ^ k * s k))) := by
      intro k
      have hcongr : ∀ y ∈ Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ),
          ENNReal.ofReal (mu ^ 2 * Real.exp (-mu * y) * sCont s y) =
          ENNReal.ofReal (mu ^ 2 * s k * Real.exp (-mu * y)) := by
        intro y hy
        rw [sCont_eq_of_Ioc s k hy]; ring_nf
      rw [setLIntegral_congr_fun measurableSet_Ioc hcongr]
      have hint_k : IntegrableOn (fun y => mu ^ 2 * s k * Real.exp (-mu * y))
          (Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ)) volume :=
        (by fun_prop : Continuous (fun y => mu ^ 2 * s k * Real.exp (-mu * y))).integrableOn_Ioc
      rw [← ofReal_integral_eq_lintegral_ofReal hint_k
          (ae_of_all _ fun y => mul_nonneg (mul_nonneg (sq_nonneg mu) (hs_nn k)) (Real.exp_pos _).le)]
      congr 1
      rw [integral_const_mul, integral_exp_neg_mul_Ioc mu hmu k ((k + 1 : ℕ) : ℝ) (by push_cast; linarith)]
      have h1mp : (1 - p) ^ k = Real.exp (-mu * (k : ℝ)) := by
        have : 1 - p = Real.exp (-mu) := by dsimp only [p]; ring
        rw [this, ← Real.exp_nat_mul]; congr 1; ring
      have hexp_diff : Real.exp (-mu * (k : ℝ)) - Real.exp (-mu * ((k + 1 : ℕ) : ℝ)) =
          Real.exp (-mu * (k : ℝ)) * p := by
        have h1 : -mu * ((k + 1 : ℕ) : ℝ) = -mu * (k : ℝ) + (-mu) := by push_cast; ring
        rw [h1, Real.exp_add]
        dsimp only [p]; ring
      rw [hexp_diff, ← h1mp]
      field_simp [hmu.ne', hp.1.ne']
    simp_rw [hpiece]
    have hsum_scaled : Summable (fun k : ℕ => mu / p * (p ^ 2 * ((1 - p) ^ k * s k))) :=
      ((hsumA p hp).mul_left (p ^ 2)).mul_left (mu / p)
    rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k => mul_nonneg (div_nonneg hmu.le hp.1.le)
          (mul_nonneg (sq_nonneg p) (mul_nonneg (pow_nonneg (by linarith [hp.2]) k) (hs_nn k))))
        hsum_scaled,
        tsum_mul_left, tsum_mul_left]
  -- Change of variables y = exp t gives integrability and exact integral on ℝ.
  have hmeas_t : Measurable (fun t : ℝ => kernelW (t - u) * (sCont s (Real.exp t) / Real.exp t)) :=
    (kernelW_continuous.comp (continuous_id.sub continuous_const)).measurable.mul
      ((hmeas_sCont.comp Real.measurable_exp).div Real.measurable_exp)
  have hnn_t : ∀ t : ℝ, 0 ≤ kernelW (t - u) * (sCont s (Real.exp t) / Real.exp t) := fun t =>
    mul_nonneg (kernelW_nonneg _) (div_nonneg (hs_nn _) (Real.exp_pos t).le)
  have hident_t : ∀ t : ℝ,
      Real.exp t * (mu ^ 2 * Real.exp (-mu * Real.exp t) * sCont s (Real.exp t)) =
      kernelW (t - u) * (sCont s (Real.exp t) / Real.exp t) := by
    intro t
    unfold kernelW
    have hpow : mu ^ 2 = Real.exp (-2 * u) := by
      dsimp only [mu]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp_tu : Real.exp (t - u) = mu * Real.exp t := by
      dsimp only [mu]; rw [← Real.exp_add]; congr 1; ring
    rw [hpow, hexp_tu]
    have hdiv : Real.exp (2 * (t - u) - mu * Real.exp t) / Real.exp t =
        Real.exp t * (Real.exp (-2 * u) * Real.exp (-mu * Real.exp t)) := by
      rw [div_eq_iff (Real.exp_pos t).ne']
      simp only [← Real.exp_add]
      congr 1; ring
    calc Real.exp t * (Real.exp (-2 * u) * Real.exp (-mu * Real.exp t) * sCont s (Real.exp t))
        = (Real.exp t * (Real.exp (-2 * u) * Real.exp (-mu * Real.exp t))) * sCont s (Real.exp t) := by ring
      _ = (Real.exp (2 * (t - u) - mu * Real.exp t) / Real.exp t) * sCont s (Real.exp t) := by rw [← hdiv]
      _ = Real.exp (2 * (t - u) - mu * Real.exp t) * (sCont s (Real.exp t) / Real.exp t) := by ring
  -- Establish integrability on ℝ directly via piecewise bound on (-∞, 0] and (0, ∞).
  have hint_t : Integrable (fun t : ℝ => kernelW (t - u) * (sCont s (Real.exp t) / Real.exp t)) volume := by
    have h1 : IntegrableOn (fun t : ℝ => kernelW (t - u) * (sCont s (Real.exp t) / Real.exp t))
        (Set.Iic 0) volume := by
      have hbd : ∀ t ≤ (0 : ℝ),
          kernelW (t - u) * (sCont s (Real.exp t) / Real.exp t) ≤
          (s 0 * Real.exp (-2 * u)) * Real.exp t := by
        intro t ht
        have hexp_le : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht
        have hs0 : sCont s (Real.exp t) = s 0 :=
          sCont_eq_of_Ioc s 0 (by simp [Set.mem_Ioc, Real.exp_pos t, hexp_le])
        rw [hs0]
        have hW : kernelW (t - u) ≤ Real.exp (2 * (t - u)) := kernelW_le_exp_two (t - u)
        have hcalc : Real.exp (2 * (t - u)) * (s 0 / Real.exp t) = (s 0 * Real.exp (-2 * u)) * Real.exp t := by
          have : Real.exp (2 * (t - u)) / Real.exp t = Real.exp (-2 * u) * Real.exp t := by
            rw [div_eq_iff (Real.exp_pos t).ne', ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc Real.exp (2 * (t - u)) * (s 0 / Real.exp t)
              = s 0 * (Real.exp (2 * (t - u)) / Real.exp t) := by ring
            _ = (s 0 * Real.exp (-2 * u)) * Real.exp t := by rw [this]; ring
        calc kernelW (t - u) * (s 0 / Real.exp t)
            ≤ Real.exp (2 * (t - u)) * (s 0 / Real.exp t) :=
              mul_le_mul_of_nonneg_right hW (div_nonneg (hs_nn 0) (Real.exp_pos t).le)
          _ = (s 0 * Real.exp (-2 * u)) * Real.exp t := hcalc
      have hint_exp1 : IntegrableOn (fun t : ℝ => Real.exp t) (Set.Iic 0) volume := by
        simpa using integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0
      refine Integrable.mono' (hint_exp1.const_mul (s 0 * Real.exp (-2 * u)))
        hmeas_t.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Iic fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn_t t)]
      exact hbd t ht
    have h2 : IntegrableOn (fun t : ℝ => kernelW (t - u) * (sCont s (Real.exp t) / Real.exp t))
        (Set.Ioi 0) volume := by
      have hbd : ∀ t : ℝ, 0 < t →
          kernelW (t - u) * (sCont s (Real.exp t) / Real.exp t) ≤ (2 * c_max) * kernelW (t - u) := by
        intro t ht
        have hexp_ge : 1 ≤ Real.exp t := Real.one_le_exp ht.le
        have hceil_le : (Nat.ceil (Real.exp t) : ℝ) ≤ 2 * Real.exp t := by
          have h1 := Nat.ceil_lt_add_one (Real.exp_pos t).le
          linarith
        have hs_le : sCont s (Real.exp t) ≤ 2 * c_max * Real.exp t := by
          unfold sCont
          have hcpos : 1 ≤ Nat.ceil (Real.exp t) :=
            Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos t)).ne'
          have hcast : ((Nat.ceil (Real.exp t) - 1 : ℕ) : ℝ) + 1 = (Nat.ceil (Real.exp t) : ℝ) := by
            have := Nat.sub_add_cancel hcpos
            exact_mod_cast this
          calc s (Nat.ceil (Real.exp t) - 1)
              ≤ c_max * (((Nat.ceil (Real.exp t) - 1 : ℕ) : ℝ) + 1) := hs_ub _
            _ = c_max * (Nat.ceil (Real.exp t) : ℝ) := by rw [hcast]
            _ ≤ c_max * (2 * Real.exp t) := mul_le_mul_of_nonneg_left hceil_le hcmax.le
            _ = 2 * c_max * Real.exp t := by ring
        have hdiv_le : sCont s (Real.exp t) / Real.exp t ≤ 2 * c_max := by
          rw [div_le_iff₀ (Real.exp_pos t)]; linarith
        calc kernelW (t - u) * (sCont s (Real.exp t) / Real.exp t)
            ≤ kernelW (t - u) * (2 * c_max) :=
              mul_le_mul_of_nonneg_left hdiv_le (kernelW_nonneg _)
          _ = (2 * c_max) * kernelW (t - u) := by ring
      have hintW_shift : IntegrableOn (fun t : ℝ => kernelW (t - u)) (Set.Ioi 0) volume :=
        (integrable_kernelW.comp_sub_right u).integrableOn
      refine Integrable.mono' (hintW_shift.const_mul (2 * c_max))
        hmeas_t.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn_t t)]
      exact hbd t ht
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact h1.union h2
  refine ⟨hint_t, ?_⟩
  -- Compute exact Bochner integral via integral_comp_exp_Ioi and hlint_y.
  have hint_y : IntegrableOn (fun y : ℝ => mu ^ 2 * Real.exp (-mu * y) * sCont s y) (Set.Ioi 0) volume := by
    have hmeas_y : Measurable (fun y : ℝ => mu ^ 2 * Real.exp (-mu * y) * sCont s y) :=
      (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul hmeas_sCont
    refine ⟨hmeas_y.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (f := fun y : ℝ => mu ^ 2 * Real.exp (-mu * y) * sCont s y)
      (ae_of_all _ fun y => mul_nonneg (mul_nonneg (sq_nonneg mu) (Real.exp_pos _).le) (hs_nn _)),
      hlint_y]
    exact ENNReal.ofReal_lt_top
  have heq_int : ∫ t : ℝ, kernelW (t - u) * (sCont s (Real.exp t) / Real.exp t) =
      mu / p * (p ^ 2 * ∑' k : ℕ, (1 - p) ^ k * s k) := by
    have hcov : ∫ t : ℝ, kernelW (t - u) * (sCont s (Real.exp t) / Real.exp t) =
        ∫ y in Set.Ioi (0 : ℝ), mu ^ 2 * Real.exp (-mu * y) * sCont s y := by
      rw [integral_comp_exp_Ioi]
      exact integral_congr_ae (ae_of_all _ fun t => (hident_t t).symm)
    rw [hcov]
    have hof := ofReal_integral_eq_lintegral_ofReal hint_y
      (ae_of_all _ fun y => mul_nonneg (mul_nonneg (sq_nonneg mu) (Real.exp_pos _).le) (hs_nn _))
    rw [hlint_y] at hof
    have hrhs_nn : 0 ≤ mu / p * (p ^ 2 * ∑' k : ℕ, (1 - p) ^ k * s k) :=
      mul_nonneg (div_nonneg hmu.le hp.1.le)
        (mul_nonneg (sq_nonneg p) (tsum_nonneg fun k =>
          mul_nonneg (pow_nonneg (by linarith [hp.2]) k) (hs_nn k)))
    have hlhs_nn : 0 ≤ ∫ y in Set.Ioi (0 : ℝ), mu ^ 2 * Real.exp (-mu * y) * sCont s y :=
      setIntegral_nonneg measurableSet_Ioi fun y _ =>
        mul_nonneg (mul_nonneg (sq_nonneg mu) (Real.exp_pos _).le) (hs_nn _)
    exact (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp hof
  rw [heq_int]
  have hmu_div : mu / p ≤ 1 + mu := by
    rw [div_le_iff₀ hp.1]
    dsimp only [p]
    have hexp : 1 + mu ≤ Real.exp mu := by linarith [Real.add_one_le_exp mu]
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-mu)).le
    have he1 : Real.exp mu * Real.exp (-mu) = 1 := by rw [← Real.exp_add]; simp
    rw [he1] at hmul
    nlinarith
  calc mu / p * (p ^ 2 * ∑' k : ℕ, (1 - p) ^ k * s k)
      ≤ mu / p * A_bd := mul_le_mul_of_nonneg_left (hineqA p hp) (div_nonneg hmu.le hp.1.le)
    _ ≤ (1 + mu) * A_bd := mul_le_mul_of_nonneg_right hmu_div hA.le

-- Laplace identity for B(v_sh) (12).
lemma laplace_B_bound {c B_bd c_min : ℝ} (hc : 0 < c) (_hB : 0 < B_bd) (hcmin : 0 < c_min)
    {s : ℕ → ℝ} (hs_mono : Monotone s) (hs_lower : ∀ k : ℕ, c ≤ s k)
    (hs_lb : ∀ k : ℕ, c_min * ((k : ℝ) + 1) ≤ s k)
    (hsumB : ∀ lam > (0 : ℝ), Summable (fun k : ℕ => Real.exp (-lam * s k)))
    (hineqB : ∀ lam > (0 : ℝ), lam * (∑' k : ℕ, Real.exp (-lam * s k)) ≤ B_bd * (1 + (1 + c) * lam))
    (v_sh : ℝ) :
    Integrable (fun w : ℝ => kernelW (w - v_sh) * ((MCount s c_min (Real.exp w) : ℝ) / Real.exp w)) volume ∧
    ∫ w : ℝ, kernelW (w - v_sh) * ((MCount s c_min (Real.exp w) : ℝ) / Real.exp w) ≤
      (1 + (1 + c) * Real.exp (-v_sh)) * B_bd := by
  set lam : ℝ := Real.exp (-v_sh)
  have hlam : 0 < lam := Real.exp_pos (-v_sh)
  have hmeas_M : Measurable (fun x : ℝ => (MCount s c_min x : ℝ)) :=
    (MCount_mono hcmin hs_mono hs_lb).measurable
  -- Compute lintegral over x ∈ Ioi 0 via MCount x = ∑' k, 1_{s k ≤ x} and lintegral_tsum.
  have hlint_x : ∫⁻ x in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (lam ^ 2 * Real.exp (-lam * x) * (MCount s c_min x : ℝ)) =
      ENNReal.ofReal (lam * ∑' k : ℕ, Real.exp (-lam * s k)) := by
    have hM_tsum : ∀ x : ℝ,
        ENNReal.ofReal (lam ^ 2 * Real.exp (-lam * x) * (MCount s c_min x : ℝ)) =
        ∑' k : ℕ, (Set.Ici (s k)).indicator
          (fun y => ENNReal.ofReal (lam ^ 2 * Real.exp (-lam * y))) x := by
      intro x
      have hcard_tsum : (MCount s c_min x : ℝ≥0∞) =
          ∑' k : ℕ, if s k ≤ x then (1 : ℝ≥0∞) else 0 := by
        rw [tsum_eq_sum (s := Finset.range (MCount s c_min x))]
        · have h1 : ∀ k ∈ Finset.range (MCount s c_min x),
              (if s k ≤ x then (1 : ℝ≥0∞) else 0) = 1 := by
            intro k hk
            rw [if_pos ((s_le_iff_lt_MCount hcmin hs_mono hs_lb x k).mpr (Finset.mem_range.mp hk))]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        · intro k hk
          rw [if_neg]
          intro hle
          exact hk (Finset.mem_range.mpr ((s_le_iff_lt_MCount hcmin hs_mono hs_lb x k).mp hle))
      rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg lam) (Real.exp_pos _).le),
          ENNReal.ofReal_natCast, hcard_tsum, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun k => ?_
      by_cases hk : s k ≤ x
      · simp [Set.mem_Ici, hk]
      · simp [Set.mem_Ici, hk]
    simp_rw [hM_tsum]
    rw [lintegral_tsum]
    · have hterm : ∀ k : ℕ,
          ∫⁻ x in Set.Ioi (0 : ℝ), (Set.Ici (s k)).indicator
            (fun y => ENNReal.ofReal (lam ^ 2 * Real.exp (-lam * y))) x =
          ENNReal.ofReal (lam * Real.exp (-lam * s k)) := by
        intro k
        rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
        have hinter : Set.Ici (s k) ∩ Set.Ioi (0 : ℝ) = Set.Ici (s k) :=
          Set.inter_eq_left.mpr fun x hx => lt_of_lt_of_le (lt_of_lt_of_le hc (hs_lower k)) hx
        rw [hinter]
        have hint_k : IntegrableOn (fun y => lam ^ 2 * Real.exp (-lam * y)) (Set.Ici (s k)) volume := by
          rw [integrableOn_Ici_iff_integrableOn_Ioi]
          exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) (s k)).const_mul (lam ^ 2)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_k
            (ae_of_all _ fun y => mul_nonneg (sq_nonneg lam) (Real.exp_pos _).le),
            integral_const_mul, integral_exp_neg_mul_Ici lam hlam (s k)]
        congr 1; field_simp [hlam.ne']
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun k => mul_nonneg hlam.le (Real.exp_pos _).le) ((hsumB lam hlam).mul_left lam),
          tsum_mul_left]
    · intro k
      exact (ENNReal.measurable_ofReal.comp
        (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id)))).indicator
        measurableSet_Ici |>.aemeasurable
  have hmeas_w : Measurable (fun w : ℝ =>
      kernelW (w - v_sh) * ((MCount s c_min (Real.exp w) : ℝ) / Real.exp w)) :=
    (kernelW_continuous.comp (continuous_id.sub continuous_const)).measurable.mul
      ((hmeas_M.comp Real.measurable_exp).div Real.measurable_exp)
  have hnn_w : ∀ w : ℝ, 0 ≤ kernelW (w - v_sh) * ((MCount s c_min (Real.exp w) : ℝ) / Real.exp w) :=
    fun w => mul_nonneg (kernelW_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Real.exp_pos w).le)
  have hM_le : ∀ x : ℝ, 0 < x → (MCount s c_min x : ℝ) ≤ x / c_min := by
    intro x hx
    cases hm : MCount s c_min x with
    | zero => simp; exact div_nonneg hx.le hcmin.le
    | succ m =>
      have hsm : s m ≤ x := (s_le_iff_lt_MCount hcmin hs_mono hs_lb x m).mpr (by rw [hm]; exact Nat.lt_succ_self m)
      have hlb := hs_lb m
      rw [le_div_iff₀ hcmin]
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      nlinarith
  have hint_w : Integrable (fun w : ℝ =>
      kernelW (w - v_sh) * ((MCount s c_min (Real.exp w) : ℝ) / Real.exp w)) volume := by
    have hbd : ∀ w : ℝ,
        kernelW (w - v_sh) * ((MCount s c_min (Real.exp w) : ℝ) / Real.exp w) ≤
        (1 / c_min) * kernelW (w - v_sh) := by
      intro w
      have h1 : (MCount s c_min (Real.exp w) : ℝ) / Real.exp w ≤ 1 / c_min := by
        rw [div_le_div_iff₀ (Real.exp_pos w) hcmin]
        have := (le_div_iff₀ hcmin).mp (hM_le (Real.exp w) (Real.exp_pos w))
        linarith
      calc kernelW (w - v_sh) * ((MCount s c_min (Real.exp w) : ℝ) / Real.exp w)
          ≤ kernelW (w - v_sh) * (1 / c_min) := mul_le_mul_of_nonneg_left h1 (kernelW_nonneg _)
        _ = (1 / c_min) * kernelW (w - v_sh) := by ring
    refine Integrable.mono' ((integrable_kernelW.comp_sub_right v_sh).const_mul (1 / c_min))
      hmeas_w.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn_w w)]
    exact hbd w
  refine ⟨hint_w, ?_⟩
  have hint_x : IntegrableOn (fun x : ℝ => lam ^ 2 * Real.exp (-lam * x) * (MCount s c_min x : ℝ))
      (Set.Ioi 0) volume := by
    have hmeas_x : Measurable (fun x : ℝ => lam ^ 2 * Real.exp (-lam * x) * (MCount s c_min x : ℝ)) :=
      (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul hmeas_M
    refine ⟨hmeas_x.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (f := fun x : ℝ => lam ^ 2 * Real.exp (-lam * x) * (MCount s c_min x : ℝ))
      (ae_of_all _ fun x => mul_nonneg (mul_nonneg (sq_nonneg lam) (Real.exp_pos _).le) (Nat.cast_nonneg _)),
      hlint_x]
    exact ENNReal.ofReal_lt_top
  have hident_w : ∀ w : ℝ,
      Real.exp w * (lam ^ 2 * Real.exp (-lam * Real.exp w) * (MCount s c_min (Real.exp w) : ℝ)) =
      kernelW (w - v_sh) * ((MCount s c_min (Real.exp w) : ℝ) / Real.exp w) := by
    intro w
    unfold kernelW
    have hpow : lam ^ 2 = Real.exp (-2 * v_sh) := by
      dsimp only [lam]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp_wv : Real.exp (w - v_sh) = lam * Real.exp w := by
      dsimp only [lam]; rw [← Real.exp_add]; congr 1; ring
    rw [hpow, hexp_wv]
    have hdiv : Real.exp (2 * (w - v_sh) - lam * Real.exp w) / Real.exp w =
        Real.exp w * (Real.exp (-2 * v_sh) * Real.exp (-lam * Real.exp w)) := by
      rw [div_eq_iff (Real.exp_pos w).ne']
      simp only [← Real.exp_add]
      congr 1; ring
    calc Real.exp w * (Real.exp (-2 * v_sh) * Real.exp (-lam * Real.exp w) * (MCount s c_min (Real.exp w) : ℝ))
        = (Real.exp w * (Real.exp (-2 * v_sh) * Real.exp (-lam * Real.exp w))) *
            (MCount s c_min (Real.exp w) : ℝ) := by ring
      _ = (Real.exp (2 * (w - v_sh) - lam * Real.exp w) / Real.exp w) *
            (MCount s c_min (Real.exp w) : ℝ) := by rw [← hdiv]
      _ = Real.exp (2 * (w - v_sh) - lam * Real.exp w) *
            ((MCount s c_min (Real.exp w) : ℝ) / Real.exp w) := by ring
  have heq_int : ∫ w : ℝ, kernelW (w - v_sh) * ((MCount s c_min (Real.exp w) : ℝ) / Real.exp w) =
      lam * ∑' k : ℕ, Real.exp (-lam * s k) := by
    have hcov : ∫ w : ℝ, kernelW (w - v_sh) * ((MCount s c_min (Real.exp w) : ℝ) / Real.exp w) =
        ∫ x in Set.Ioi (0 : ℝ), lam ^ 2 * Real.exp (-lam * x) * (MCount s c_min x : ℝ) := by
      rw [integral_comp_exp_Ioi]
      exact integral_congr_ae (ae_of_all _ fun w => (hident_w w).symm)
    rw [hcov]
    have hof := ofReal_integral_eq_lintegral_ofReal hint_x
      (ae_of_all _ fun x => mul_nonneg (mul_nonneg (sq_nonneg lam) (Real.exp_pos _).le) (Nat.cast_nonneg _))
    rw [hlint_x] at hof
    have hrhs_nn : 0 ≤ lam * ∑' k : ℕ, Real.exp (-lam * s k) :=
      mul_nonneg hlam.le (tsum_nonneg fun k => (Real.exp_pos _).le)
    have hlhs_nn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), lam ^ 2 * Real.exp (-lam * x) * (MCount s c_min x : ℝ) :=
      setIntegral_nonneg measurableSet_Ioi fun x _ =>
        mul_nonneg (mul_nonneg (sq_nonneg lam) (Real.exp_pos _).le) (Nat.cast_nonneg _)
    exact (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp hof
  rw [heq_int]
  linarith [hineqB lam hlam]

-- Section 4: Steps 4.3 & 4.4 (Pointwise Log Bound and Fubini Window Error)

lemma step43_log_bound {w₀ α K β : ℝ} (hα : 0 < α) (_ : 0 ≤ K)
    {φ : ℝ → ℝ} (hφ_m : Measurable φ) (hφ_bd : ∀ t ≥ w₀, |φ t| ≤ K)
    {Y_fn : ℝ → ℝ} (hY_nn : ∀ t, 0 ≤ Y_fn t)
    (hY_eq : ∀ t ≥ w₀, Y_fn t = Real.exp (φ t))
    (u : ℝ)
    (hY_int : Integrable (fun t : ℝ => kernelW (t - u) * Y_fn t) volume)
    (hY_le : ∫ t : ℝ, kernelW (t - u) * Y_fn t ≤ (1 + β * Real.exp (-u)) * α) :
    ∫ t in Set.Ici w₀, kernelW (t - u) * φ t ≤
      Real.log α + (|Real.log α| + 1) / 2 * Real.exp (2 * (w₀ - u)) + β * Real.exp (-u) := by
  have hint_W_shift : Integrable (fun t : ℝ => kernelW (t - u)) volume :=
    integrable_kernelW.comp_sub_right u
  have hint_W_Ici : IntegrableOn (fun t : ℝ => kernelW (t - u)) (Set.Ici w₀) volume :=
    hint_W_shift.integrableOn
  have hint_W_Iic : IntegrableOn (fun t : ℝ => kernelW (t - u)) (Set.Iic w₀) volume :=
    hint_W_shift.integrableOn
  have hint_Wφ : IntegrableOn (fun t : ℝ => kernelW (t - u) * φ t) (Set.Ici w₀) volume := by
    refine Integrable.mono' (hint_W_Ici.const_mul K)
      ((kernelW_continuous.comp (continuous_id.sub continuous_const)).measurable.mul hφ_m).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ici fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (kernelW_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hφ_bd t ht) (kernelW_nonneg _)
  set q := ∫ t in Set.Ici w₀, kernelW (t - u)
  -- Pointwise: φ t = log (Y_fn t) ≤ log α + Y_fn t / α - 1 on [w₀, ∞).
  have hpt : ∀ t ∈ Set.Ici w₀,
      kernelW (t - u) * φ t ≤
      kernelW (t - u) * Real.log α + (1 / α) * (kernelW (t - u) * Y_fn t) - kernelW (t - u) := by
    intro t ht
    have hlog_le : φ t ≤ Real.log α + Y_fn t / α - 1 := by
      have hlog1 : Real.log (Y_fn t / α) ≤ Y_fn t / α - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by rw [hY_eq t ht]; exact Real.exp_pos _) hα)
      rw [Real.log_div (by rw [hY_eq t ht]; exact (Real.exp_pos _).ne') hα.ne',
          hY_eq t ht, Real.log_exp] at hlog1
      rw [hY_eq t ht]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_le (kernelW_nonneg (t - u))
    have halg : kernelW (t - u) * (Real.log α + Y_fn t / α - 1) =
        kernelW (t - u) * Real.log α + (1 / α) * (kernelW (t - u) * Y_fn t) - kernelW (t - u) := by
      ring
    linarith
  have h1 : ∫ t in Set.Ici w₀, kernelW (t - u) * φ t ≤
      q * Real.log α + (1 / α) * (∫ t in Set.Ici w₀, kernelW (t - u) * Y_fn t) - q := by
    have hia : IntegrableOn (fun t : ℝ => kernelW (t - u) * Real.log α) (Set.Ici w₀) volume :=
      hint_W_Ici.mul_const (Real.log α)
    have hib : IntegrableOn (fun t : ℝ => (1 / α) * (kernelW (t - u) * Y_fn t)) (Set.Ici w₀) volume :=
      hY_int.integrableOn.const_mul (1 / α)
    have hiab : IntegrableOn (fun t : ℝ =>
        kernelW (t - u) * Real.log α + (1 / α) * (kernelW (t - u) * Y_fn t)) (Set.Ici w₀) volume :=
      hia.add hib
    have hint_rhs : IntegrableOn (fun t : ℝ =>
        kernelW (t - u) * Real.log α + (1 / α) * (kernelW (t - u) * Y_fn t) - kernelW (t - u))
        (Set.Ici w₀) volume :=
      hiab.sub hint_W_Ici
    have hmono := setIntegral_mono_on hint_Wφ hint_rhs measurableSet_Ici hpt
    rw [integral_sub hiab hint_W_Ici, integral_add hia hib,
        integral_mul_const, integral_const_mul] at hmono
    exact hmono
  have hY_sub : ∫ t in Set.Ici w₀, kernelW (t - u) * Y_fn t ≤ ∫ t : ℝ, kernelW (t - u) * Y_fn t := by
    exact setIntegral_le_integral hY_int (ae_of_all _ fun t => mul_nonneg (kernelW_nonneg _) (hY_nn t))
  have h2 : (1 / α) * (∫ t in Set.Ici w₀, kernelW (t - u) * Y_fn t) ≤ 1 + β * Real.exp (-u) := by
    calc (1 / α) * (∫ t in Set.Ici w₀, kernelW (t - u) * Y_fn t)
        ≤ (1 / α) * ((1 + β * Real.exp (-u)) * α) :=
          mul_le_mul_of_nonneg_left (hY_sub.trans hY_le) (by positivity)
      _ = 1 + β * Real.exp (-u) := by field_simp [hα.ne']
  -- Bound 1 - q ≤ (1 / 2) * exp (2 * (w₀ - u)).
  have hq_compl : 1 - q = ∫ t in Set.Iic w₀, kernelW (t - u) := by
    have htot : ∫ t : ℝ, kernelW (t - u) = 1 := by
      rw [integral_sub_right_eq_self kernelW u, integral_kernelW_eq_one]
    have hsplit : (∫ t in Set.Iic w₀, kernelW (t - u)) + (∫ t in Set.Ici w₀, kernelW (t - u)) = 1 := by
      rw [integral_Ici_eq_integral_Ioi]
      have hdisj : Disjoint (Set.Iic w₀) (Set.Ioi w₀) := Set.Iic_disjoint_Ioi le_rfl
      rw [← setIntegral_union hdisj measurableSet_Ioi hint_W_Iic hint_W_shift.integrableOn,
          Set.Iic_union_Ioi, setIntegral_univ, htot]
    linarith
  have h1mq_nn : 0 ≤ 1 - q := by
    rw [hq_compl]; exact setIntegral_nonneg measurableSet_Iic fun _ _ => kernelW_nonneg _
  have h1mq_le : 1 - q ≤ (1 / 2 : ℝ) * Real.exp (2 * (w₀ - u)) := by
    rw [hq_compl]
    have htrans : ∫ t in Set.Iic w₀, kernelW (t - u) = ∫ z in Set.Iic (w₀ - u), kernelW z := by
      have himg : (fun z : ℝ => z + u) '' Set.Iic (w₀ - u) = Set.Iic w₀ := by
        ext t; simp only [Set.mem_image, Set.mem_Iic]
        constructor
        · rintro ⟨z, hz, rfl⟩; linarith
        · intro ht; exact ⟨t - u, by linarith, by ring⟩
      rw [← himg]
      have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        (s := Set.Iic (w₀ - u)) measurableSet_Iic
        (f := fun z : ℝ => z + u) (f' := fun _ => (1 : ℝ))
        (fun z _ => ((hasDerivAt_id z).add (hasDerivAt_const z u)).hasDerivWithinAt |>.congr_deriv (by ring))
        (fun z₁ _ z₂ _ heq => by linarith) (fun t => kernelW (t - u))
      simpa using h
    rw [htrans]
    calc ∫ z in Set.Iic (w₀ - u), kernelW z
        ≤ ∫ z in Set.Iic (w₀ - u), Real.exp (2 * z) :=
          setIntegral_mono_on integrable_kernelW.integrableOn
            (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) (w₀ - u))
            measurableSet_Iic fun z _ => kernelW_le_exp_two z
      _ = Real.exp (2 * (w₀ - u)) / 2 := integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) (w₀ - u)
      _ = (1 / 2 : ℝ) * Real.exp (2 * (w₀ - u)) := by ring
  have hlog_est : -(1 - q) * Real.log α + (1 - q) ≤ (|Real.log α| + 1) / 2 * Real.exp (2 * (w₀ - u)) := by
    have h1 : -(1 - q) * Real.log α ≤ (1 - q) * |Real.log α| := by
      have := neg_le_abs (Real.log α)
      nlinarith
    have h2 : (1 - q) * (|Real.log α| + 1) ≤ ((1 / 2 : ℝ) * Real.exp (2 * (w₀ - u))) * (|Real.log α| + 1) :=
      mul_le_mul_of_nonneg_right h1mq_le (by positivity)
    linarith
  linarith

-- Step 4.4: Fubini window error ≤ 2 * K * C_W (also yields integrability of the convolution).
lemma step44_window_error {w₀ T K : ℝ} (hT : w₀ < T) (hK : 0 ≤ K)
    {φ : ℝ → ℝ} (hφ_m : Measurable φ) (hφ_bd : ∀ t ≥ w₀, |φ t| ≤ K) :
    IntegrableOn (fun u : ℝ => ∫ t in Set.Ici w₀, kernelW (t - u) * φ t) (Set.Icc w₀ T) volume ∧
    ∫ t in Set.Icc w₀ T, φ t ≤
      (∫ u in Set.Icc w₀ T, ∫ t in Set.Ici w₀, kernelW (t - u) * φ t) +
      2 * K * (∫ z : ℝ, |z| * kernelW z) := by
  let μU := volume.restrict (Set.Icc w₀ T)
  let μT := volume.restrict (Set.Ici w₀)
  haveI : IsFiniteMeasure μU :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hmeas_prod : Measurable (fun p : ℝ × ℝ => kernelW (p.2 - p.1) * φ p.2) :=
    (kernelW_continuous.comp (continuous_snd.sub continuous_fst)).measurable.mul (hφ_m.comp measurable_snd)
  -- Justify Fubini on Icc w₀ T × Ici w₀.
  have hint_prod : Integrable (fun p : ℝ × ℝ => kernelW (p.2 - p.1) * φ p.2) (μU.prod μT) := by
    rw [integrable_prod_iff hmeas_prod.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun u => ?_, ?_⟩
    · refine Integrable.mono' ((integrable_kernelW.comp_sub_right u).integrableOn.const_mul K)
        ((kernelW_continuous.comp (continuous_id.sub continuous_const)).measurable.mul hφ_m).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ici fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (kernelW_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hφ_bd t ht) (kernelW_nonneg _)
    · refine Integrable.mono' (integrable_const K)
        (hmeas_prod.norm.stronglyMeasurable.integral_prod_right' (ν := μT)).aestronglyMeasurable
        (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc ∫ t in Set.Ici w₀, ‖kernelW (t - u) * φ t‖
          ≤ ∫ t in Set.Ici w₀, K * kernelW (t - u) := by
            refine setIntegral_mono_on ?_ ((integrable_kernelW.comp_sub_right u).integrableOn.const_mul K)
              measurableSet_Ici fun t ht => ?_
            · refine Integrable.mono' ((integrable_kernelW.comp_sub_right u).integrableOn.const_mul K)
                ((kernelW_continuous.comp (continuous_id.sub continuous_const)).measurable.mul hφ_m).norm.aestronglyMeasurable
                (ae_restrict_of_forall_mem measurableSet_Ici fun t' ht' => ?_)
              rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_of_pos (kernelW_pos _), mul_comm]
              exact mul_le_mul_of_nonneg_right (hφ_bd t' ht') (kernelW_nonneg _)
            · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (kernelW_pos _), mul_comm]
              exact mul_le_mul_of_nonneg_right (hφ_bd t ht) (kernelW_nonneg _)
        _ ≤ ∫ t : ℝ, K * kernelW (t - u) :=
            setIntegral_le_integral ((integrable_kernelW.comp_sub_right u).const_mul K)
              (ae_of_all _ fun t => mul_nonneg hK (kernelW_nonneg _))
        _ = K := by
            rw [integral_const_mul, integral_sub_right_eq_self kernelW u, integral_kernelW_eq_one, mul_one]
  have hconv_int : IntegrableOn (fun u : ℝ => ∫ t in Set.Ici w₀, kernelW (t - u) * φ t)
      (Set.Icc w₀ T) volume := hint_prod.integral_prod_left
  refine ⟨hconv_int, ?_⟩
  have hfubini : (∫ u in Set.Icc w₀ T, ∫ t in Set.Ici w₀, kernelW (t - u) * φ t) =
      ∫ t in Set.Ici w₀, φ t * (∫ u in Set.Icc w₀ T, kernelW (t - u)) := by
    have hsw := integral_integral_swap (f := fun u t => kernelW (t - u) * φ t) hint_prod
    rw [hsw]
    refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
    rw [integral_mul_const, mul_comm]
  rw [hfubini]
  set phiT : ℝ → ℝ := fun t => ∫ u in Set.Icc w₀ T, kernelW (t - u)
  have hphiT_eq : ∀ t : ℝ, phiT t = ∫ z in Set.Icc (t - T) (t - w₀), kernelW z := by
    intro t
    have himg : (fun u : ℝ => t - u) '' Set.Icc w₀ T = Set.Icc (t - T) (t - w₀) := by
      ext z; simp only [Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩; constructor <;> linarith
      · rintro ⟨hz1, hz2⟩; exact ⟨t - z, ⟨by linarith, by linarith⟩, by ring⟩
    rw [← himg]
    have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Set.Icc w₀ T) measurableSet_Icc
      (f := fun u : ℝ => t - u) (f' := fun _ => (-1 : ℝ))
      (fun u _ => ((hasDerivAt_const u t).sub (hasDerivAt_id u)).hasDerivWithinAt |>.congr_deriv (by ring))
      (fun u₁ _ u₂ _ heq => by linarith) kernelW
    simpa [phiT] using h.symm
  have hphiT_nn : ∀ t, 0 ≤ phiT t := fun t =>
    setIntegral_nonneg measurableSet_Icc fun _ _ => kernelW_nonneg _
  have hphiT_le1 : ∀ t, phiT t ≤ 1 := fun t => by
    rw [hphiT_eq t]
    calc ∫ z in Set.Icc (t - T) (t - w₀), kernelW z
        ≤ ∫ z : ℝ, kernelW z := setIntegral_le_integral integrable_kernelW (ae_of_all _ kernelW_nonneg)
      _ = 1 := integral_kernelW_eq_one
  have hphiT_meas : Measurable phiT := by
    have hsm : StronglyMeasurable (fun p : ℝ × ℝ => kernelW (p.1 - p.2)) :=
      (kernelW_continuous.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable
    exact (hsm.integral_prod_right' (ν := μU)).measurable
  -- Split ∫_{Ici w₀} φ * phiT into Icc w₀ T and Ioi T.
  have hint_prod_t : IntegrableOn (fun t : ℝ => φ t * phiT t) (Set.Ici w₀) volume := by
    have h2 : Integrable (fun t : ℝ => ∫ u in Set.Icc w₀ T, kernelW (t - u) * φ t) μT :=
      hint_prod.swap.integral_prod_left
    refine h2.congr (ae_of_all _ fun t => ?_)
    dsimp only
    rw [integral_mul_const, mul_comm]
  have hint_φ_Icc : IntegrableOn φ (Set.Icc w₀ T) volume := by
    refine Integrable.of_bound hφ_m.aestronglyMeasurable K
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => by
        rw [Real.norm_eq_abs]; exact hφ_bd t ht.1)
  have hsplit_t : ∫ t in Set.Ici w₀, φ t * phiT t =
      (∫ t in Set.Icc w₀ T, φ t * phiT t) + (∫ t in Set.Ioi T, φ t * phiT t) := by
    have hunion : Set.Ici w₀ = Set.Icc w₀ T ∪ Set.Ioi T := by
      ext t; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
      constructor
      · intro ht; by_cases h : t ≤ T
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr (not_le.mp h)
      · rintro (⟨h1, _⟩ | h2); exact h1; linarith
    have hdisj : Disjoint (Set.Icc w₀ T) (Set.Ioi T) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1.2 ht2
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hint_prod_t.mono_set (fun t ht => ht.1))
      (hint_prod_t.mono_set (fun t (ht : T < t) => hT.le.trans ht.le))]
  -- Bound the two window-error terms via Tonelli in ℝ≥0∞.
  set CW := ∫ z : ℝ, |z| * kernelW z
  have hCW_nn : 0 ≤ CW := integral_nonneg fun z => mul_nonneg (abs_nonneg z) (kernelW_nonneg z)
  have hCW_lint : ∫⁻ z : ℝ, ENNReal.ofReal (|z| * kernelW z) = ENNReal.ofReal CW :=
    (ofReal_integral_eq_lintegral_ofReal integrable_abs_mul_kernelW
      (ae_of_all _ fun z => mul_nonneg (abs_nonneg z) (kernelW_nonneg z))).symm
  -- Error 1: ∫ t in Icc w₀ T, (1 - phiT t) ≤ CW.
  have herr1 : ∫ t in Set.Icc w₀ T, (1 - phiT t) ≤ CW := by
    have h1_m : ∀ t : ℝ,
        ENNReal.ofReal (1 - phiT t) ≤
        (∫⁻ z in Set.Iic (t - T), ENNReal.ofReal (kernelW z)) +
        (∫⁻ z in Set.Ici (t - w₀), ENNReal.ofReal (kernelW z)) := by
      intro t
      have htot : ∫⁻ z : ℝ, ENNReal.ofReal (kernelW z) = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal integrable_kernelW (ae_of_all _ kernelW_nonneg),
            integral_kernelW_eq_one, ENNReal.ofReal_one]
      have hphi_l : ∫⁻ z in Set.Icc (t - T) (t - w₀), ENNReal.ofReal (kernelW z) =
          ENNReal.ofReal (phiT t) := by
        rw [hphiT_eq t, ← ofReal_integral_eq_lintegral_ofReal integrable_kernelW.integrableOn
            (ae_of_all _ kernelW_nonneg)]
      have hcov : (Set.univ : Set ℝ) = Set.Iic (t - T) ∪ (Set.Icc (t - T) (t - w₀) ∪ Set.Ici (t - w₀)) := by
        ext z; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, true_iff]
        by_cases h1 : z ≤ t - T
        · exact Or.inl h1
        · by_cases h2 : z ≤ t - w₀
          · exact Or.inr (Or.inl ⟨le_of_not_ge h1, h2⟩)
          · exact Or.inr (Or.inr (le_of_not_ge h2))
      have hle_tot : (1 : ℝ≥0∞) ≤
          (∫⁻ z in Set.Iic (t - T), ENNReal.ofReal (kernelW z)) +
          ENNReal.ofReal (phiT t) +
          (∫⁻ z in Set.Ici (t - w₀), ENNReal.ofReal (kernelW z)) := by
        rw [← htot, ← setLIntegral_univ, hcov, ← hphi_l]
        calc ∫⁻ z in Set.Iic (t - T) ∪ (Set.Icc (t - T) (t - w₀) ∪ Set.Ici (t - w₀)),
              ENNReal.ofReal (kernelW z)
            ≤ (∫⁻ z in Set.Iic (t - T), ENNReal.ofReal (kernelW z)) +
              (∫⁻ z in Set.Icc (t - T) (t - w₀) ∪ Set.Ici (t - w₀), ENNReal.ofReal (kernelW z)) :=
              lintegral_union_le _ _ _
          _ ≤ (∫⁻ z in Set.Iic (t - T), ENNReal.ofReal (kernelW z)) +
              ((∫⁻ z in Set.Icc (t - T) (t - w₀), ENNReal.ofReal (kernelW z)) +
               (∫⁻ z in Set.Ici (t - w₀), ENNReal.ofReal (kernelW z))) :=
              add_le_add_left (lintegral_union_le _ _ _) _
          _ = _ := by rw [add_assoc]
      have hsub_eq : ENNReal.ofReal (1 - phiT t) + ENNReal.ofReal (phiT t) = 1 := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hphiT_le1 t)) (hphiT_nn t)]; norm_num
      have hcomp : ENNReal.ofReal (1 - phiT t) + ENNReal.ofReal (phiT t) ≤
          ((∫⁻ z in Set.Iic (t - T), ENNReal.ofReal (kernelW z)) +
           (∫⁻ z in Set.Ici (t - w₀), ENNReal.ofReal (kernelW z))) + ENNReal.ofReal (phiT t) := by
        rw [hsub_eq]
        calc (1 : ℝ≥0∞)
            ≤ (∫⁻ z in Set.Iic (t - T), ENNReal.ofReal (kernelW z)) +
              ENNReal.ofReal (phiT t) +
              (∫⁻ z in Set.Ici (t - w₀), ENNReal.ofReal (kernelW z)) := hle_tot
          _ = ((∫⁻ z in Set.Iic (t - T), ENNReal.ofReal (kernelW z)) +
              (∫⁻ z in Set.Ici (t - w₀), ENNReal.ofReal (kernelW z))) + ENNReal.ofReal (phiT t) := by
              rw [add_assoc, add_comm (ENNReal.ofReal (phiT t)), ← add_assoc]
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hcomp
    -- Apply Tonelli to each of the two pieces.
    have hpieceL : ∫⁻ t in Set.Icc w₀ T, ∫⁻ z in Set.Iic (t - T), ENNReal.ofReal (kernelW z) ≤
        ∫⁻ z in Set.Iic (0 : ℝ), ENNReal.ofReal (|z| * kernelW z) := by
      let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1 - T}
      have hSm : MeasurableSet S := measurableSet_le measurable_snd (measurable_fst.sub measurable_const)
      have hlhs : ∫⁻ t in Set.Icc w₀ T, ∫⁻ z in Set.Iic (t - T), ENNReal.ofReal (kernelW z) =
          ∫⁻ t in Set.Icc w₀ T, ∫⁻ z : ℝ, S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z) := by
        refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
        rw [← lintegral_indicator measurableSet_Iic]
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ Set.Iic (t - T)
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show (t, z) ∈ S from hz)]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show (t, z) ∉ S from hz)]
      have hswap : ∫⁻ t in Set.Icc w₀ T, ∫⁻ z : ℝ, S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z) =
          ∫⁻ z : ℝ, ∫⁻ t in Set.Icc w₀ T, S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z) :=
        lintegral_lintegral_swap (f := fun t z => S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z))
          ((ENNReal.measurable_ofReal.comp (kernelW_continuous.measurable.comp measurable_snd)).indicator hSm).aemeasurable
      rw [hlhs, hswap]
      have hinner : ∀ z : ℝ,
          ∫⁻ t in Set.Icc w₀ T, S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z) ≤
          (Set.Iic (0 : ℝ)).indicator (fun y => ENNReal.ofReal (|y| * kernelW y)) z := by
        intro z
        by_cases hz : z ∈ Set.Iic (0 : ℝ)
        · rw [Set.indicator_of_mem hz]
          have hle_ind : ∀ t ∈ Set.Icc w₀ T,
              S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z) ≤
              (Set.Icc (T + z) T).indicator (fun _ => ENNReal.ofReal (kernelW z)) t := by
            intro t ht
            by_cases hmem : (t, z) ∈ S
            · have htz : t ∈ Set.Icc (T + z) T := ⟨by simp only [S, Set.mem_setOf_eq] at hmem; linarith, ht.2⟩
              simp [hmem, htz]
            · simp [hmem]
          calc ∫⁻ t in Set.Icc w₀ T, S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z)
              ≤ ∫⁻ t in Set.Icc w₀ T, (Set.Icc (T + z) T).indicator (fun _ => ENNReal.ofReal (kernelW z)) t :=
                setLIntegral_mono_ae (measurable_const.indicator measurableSet_Icc).aemeasurable
                  (ae_of_all _ hle_ind)
            _ ≤ ∫⁻ t : ℝ, (Set.Icc (T + z) T).indicator (fun _ => ENNReal.ofReal (kernelW z)) t :=
                setLIntegral_le_lintegral _ _
            _ = ENNReal.ofReal (kernelW z) * ENNReal.ofReal (T - (T + z)) := by
                rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
            _ = ENNReal.ofReal (|z| * kernelW z) := by
                rw [← ENNReal.ofReal_mul (kernelW_nonneg z), abs_of_nonpos hz]
                congr 1; ring
        · rw [Set.indicator_of_notMem hz]
          have h0 : ∀ t ∈ Set.Icc w₀ T, S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z) = 0 := by
            intro t ht
            have hnot : (t, z) ∉ S := by
              simp only [S, Set.mem_setOf_eq]; intro hle
              exact hz (show z ≤ 0 by linarith [ht.2])
            simp [hnot]
          rw [setLIntegral_congr_fun measurableSet_Icc h0, lintegral_zero]
      calc ∫⁻ z : ℝ, ∫⁻ t in Set.Icc w₀ T, S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z)
          ≤ ∫⁻ z : ℝ, (Set.Iic (0 : ℝ)).indicator (fun y => ENNReal.ofReal (|y| * kernelW y)) z :=
            lintegral_mono hinner
        _ = ∫⁻ z in Set.Iic (0 : ℝ), ENNReal.ofReal (|z| * kernelW z) :=
            lintegral_indicator measurableSet_Iic _
    have hpieceR : ∫⁻ t in Set.Icc w₀ T, ∫⁻ z in Set.Ici (t - w₀), ENNReal.ofReal (kernelW z) ≤
        ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (|z| * kernelW z) := by
      let S : Set (ℝ × ℝ) := {p | p.1 - w₀ ≤ p.2}
      have hSm : MeasurableSet S := measurableSet_le (measurable_fst.sub measurable_const) measurable_snd
      have hlhs : ∫⁻ t in Set.Icc w₀ T, ∫⁻ z in Set.Ici (t - w₀), ENNReal.ofReal (kernelW z) =
          ∫⁻ t in Set.Icc w₀ T, ∫⁻ z : ℝ, S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z) := by
        refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
        rw [← lintegral_indicator measurableSet_Ici]
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ Set.Ici (t - w₀)
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show (t, z) ∈ S from hz)]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show (t, z) ∉ S from hz)]
      have hswap : ∫⁻ t in Set.Icc w₀ T, ∫⁻ z : ℝ, S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z) =
          ∫⁻ z : ℝ, ∫⁻ t in Set.Icc w₀ T, S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z) :=
        lintegral_lintegral_swap (f := fun t z => S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z))
          ((ENNReal.measurable_ofReal.comp (kernelW_continuous.measurable.comp measurable_snd)).indicator hSm).aemeasurable
      rw [hlhs, hswap]
      have hinner : ∀ z : ℝ,
          ∫⁻ t in Set.Icc w₀ T, S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z) ≤
          (Set.Ici (0 : ℝ)).indicator (fun y => ENNReal.ofReal (|y| * kernelW y)) z := by
        intro z
        by_cases hz : z ∈ Set.Ici (0 : ℝ)
        · rw [Set.indicator_of_mem hz]
          have hle_ind : ∀ t ∈ Set.Icc w₀ T,
              S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z) ≤
              (Set.Icc w₀ (w₀ + z)).indicator (fun _ => ENNReal.ofReal (kernelW z)) t := by
            intro t ht
            by_cases hmem : (t, z) ∈ S
            · have htz : t ∈ Set.Icc w₀ (w₀ + z) := ⟨ht.1, by simp only [S, Set.mem_setOf_eq] at hmem; linarith⟩
              simp [hmem, htz]
            · simp [hmem]
          calc ∫⁻ t in Set.Icc w₀ T, S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z)
              ≤ ∫⁻ t in Set.Icc w₀ T, (Set.Icc w₀ (w₀ + z)).indicator (fun _ => ENNReal.ofReal (kernelW z)) t :=
                setLIntegral_mono_ae (measurable_const.indicator measurableSet_Icc).aemeasurable
                  (ae_of_all _ hle_ind)
            _ ≤ ∫⁻ t : ℝ, (Set.Icc w₀ (w₀ + z)).indicator (fun _ => ENNReal.ofReal (kernelW z)) t :=
                setLIntegral_le_lintegral _ _
            _ = ENNReal.ofReal (kernelW z) * ENNReal.ofReal (w₀ + z - w₀) := by
                rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
            _ = ENNReal.ofReal (|z| * kernelW z) := by
                rw [← ENNReal.ofReal_mul (kernelW_nonneg z), abs_of_nonneg hz]
                congr 1; ring
        · rw [Set.indicator_of_notMem hz]
          have h0 : ∀ t ∈ Set.Icc w₀ T, S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z) = 0 := by
            intro t ht
            have hnot : (t, z) ∉ S := by
              simp only [S, Set.mem_setOf_eq]; intro hle
              exact hz (show (0 : ℝ) ≤ z by linarith [ht.1])
            simp [hnot]
          rw [setLIntegral_congr_fun measurableSet_Icc h0, lintegral_zero]
      calc ∫⁻ z : ℝ, ∫⁻ t in Set.Icc w₀ T, S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z)
          ≤ ∫⁻ z : ℝ, (Set.Ici (0 : ℝ)).indicator (fun y => ENNReal.ofReal (|y| * kernelW y)) z :=
            lintegral_mono hinner
        _ = ∫⁻ z in Set.Ici (0 : ℝ), ENNReal.ofReal (|z| * kernelW z) :=
            lintegral_indicator measurableSet_Ici _
        _ = ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (|z| * kernelW z) :=
            setLIntegral_congr Ioi_ae_eq_Ici.symm
    have hlint_err1 : ∫⁻ t in Set.Icc w₀ T, ENNReal.ofReal (1 - phiT t) ≤ ENNReal.ofReal CW := by
      calc ∫⁻ t in Set.Icc w₀ T, ENNReal.ofReal (1 - phiT t)
          ≤ ∫⁻ t in Set.Icc w₀ T,
              ((∫⁻ z in Set.Iic (t - T), ENNReal.ofReal (kernelW z)) +
               (∫⁻ z in Set.Ici (t - w₀), ENNReal.ofReal (kernelW z))) :=
            lintegral_mono h1_m
        _ = (∫⁻ t in Set.Icc w₀ T, ∫⁻ z in Set.Iic (t - T), ENNReal.ofReal (kernelW z)) +
            (∫⁻ t in Set.Icc w₀ T, ∫⁻ z in Set.Ici (t - w₀), ENNReal.ofReal (kernelW z)) := by
            rw [lintegral_add_left']
            let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1 - T}
            have hSm : MeasurableSet S := measurableSet_le measurable_snd (measurable_fst.sub measurable_const)
            have heq : (fun t : ℝ => ∫⁻ z in Set.Iic (t - T), ENNReal.ofReal (kernelW z)) =
                fun t : ℝ => ∫⁻ z : ℝ, S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z) := by
              funext t; rw [← lintegral_indicator measurableSet_Iic]
              refine lintegral_congr fun z => ?_
              by_cases hz : z ∈ Set.Iic (t - T)
              · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show (t, z) ∈ S from hz)]
              · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show (t, z) ∉ S from hz)]
            rw [heq]
            exact ((ENNReal.measurable_ofReal.comp
              (kernelW_continuous.measurable.comp measurable_snd)).indicator hSm).lintegral_prod_right'.aemeasurable
        _ ≤ (∫⁻ z in Set.Iic (0 : ℝ), ENNReal.ofReal (|z| * kernelW z)) +
            (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (|z| * kernelW z)) :=
            add_le_add hpieceL hpieceR
        _ = ∫⁻ z : ℝ, ENNReal.ofReal (|z| * kernelW z) := by
            rw [← lintegral_union measurableSet_Ioi (Set.Iic_disjoint_Ioi le_rfl),
                Set.Iic_union_Ioi, setLIntegral_univ]
        _ = ENNReal.ofReal CW := hCW_lint
    have hint_1m : IntegrableOn (fun t => 1 - phiT t) (Set.Icc w₀ T) volume := by
      refine Integrable.of_bound (measurable_const.sub hphiT_meas).aestronglyMeasurable 1
        (ae_of_all _ fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hphiT_le1 t))]
          linarith [hphiT_nn t])
    have hof1 := ofReal_integral_eq_lintegral_ofReal hint_1m (ae_of_all _ fun t => sub_nonneg.mpr (hphiT_le1 t))
    rw [← hof1] at hlint_err1
    exact (ENNReal.ofReal_le_ofReal_iff hCW_nn).mp hlint_err1
  -- Error 2: IntegrableOn phiT (Ioi T) and ∫ t in Ioi T, phiT t ≤ CW.
  have herr2_both : IntegrableOn phiT (Set.Ioi T) volume ∧ ∫ t in Set.Ioi T, phiT t ≤ CW := by
    let S : Set (ℝ × ℝ) := {p | p.1 - T ≤ p.2}
    have hSm : MeasurableSet S := measurableSet_le (measurable_fst.sub measurable_const) measurable_snd
    have hpt2 : ∀ t : ℝ, ENNReal.ofReal (phiT t) ≤
        ∫⁻ z : ℝ, S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z) := by
      intro t
      rw [hphiT_eq t, ofReal_integral_eq_lintegral_ofReal integrable_kernelW.integrableOn
          (ae_of_all _ kernelW_nonneg)]
      have heq : (∫⁻ z : ℝ, S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z)) =
          ∫⁻ z in Set.Ici (t - T), ENNReal.ofReal (kernelW z) := by
        rw [← lintegral_indicator measurableSet_Ici]
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ Set.Ici (t - T)
        · rw [Set.indicator_of_mem (show (t, z) ∈ S from hz), Set.indicator_of_mem hz]
        · rw [Set.indicator_of_notMem (show (t, z) ∉ S from hz), Set.indicator_of_notMem hz]
      rw [heq]
      exact lintegral_mono_set fun z hz => hz.1
    have hlint_err2 : ∫⁻ t in Set.Ioi T, ENNReal.ofReal (phiT t) ≤ ENNReal.ofReal CW := by
      calc ∫⁻ t in Set.Ioi T, ENNReal.ofReal (phiT t)
          ≤ ∫⁻ t in Set.Ioi T, ∫⁻ z : ℝ, S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z) :=
            lintegral_mono hpt2
        _ = ∫⁻ z : ℝ, ∫⁻ t in Set.Ioi T, S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z) :=
            lintegral_lintegral_swap (f := fun t z => S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z))
              ((ENNReal.measurable_ofReal.comp (kernelW_continuous.measurable.comp measurable_snd)).indicator hSm).aemeasurable
        _ ≤ ∫⁻ z : ℝ, ENNReal.ofReal (|z| * kernelW z) := by
            refine lintegral_mono fun z => ?_
            by_cases hz : 0 < z
            · have hle_ind : ∀ t ∈ Set.Ioi T,
                  S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z) ≤
                  (Set.Ioc T (T + z)).indicator (fun _ => ENNReal.ofReal (kernelW z)) t := by
                intro t (ht : T < t)
                by_cases hmem : (t, z) ∈ S
                · have htz : t ∈ Set.Ioc T (T + z) := ⟨ht, by simp only [S, Set.mem_setOf_eq] at hmem; linarith⟩
                  simp [hmem, htz]
                · simp [hmem]
              calc ∫⁻ t in Set.Ioi T, S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z)
                  ≤ ∫⁻ t in Set.Ioi T, (Set.Ioc T (T + z)).indicator (fun _ => ENNReal.ofReal (kernelW z)) t :=
                    setLIntegral_mono_ae (measurable_const.indicator measurableSet_Ioc).aemeasurable
                      (ae_of_all _ hle_ind)
                _ ≤ ∫⁻ t : ℝ, (Set.Ioc T (T + z)).indicator (fun _ => ENNReal.ofReal (kernelW z)) t :=
                    setLIntegral_le_lintegral _ _
                _ = ENNReal.ofReal (kernelW z) * ENNReal.ofReal (T + z - T) := by
                    rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc]
                _ = ENNReal.ofReal (|z| * kernelW z) := by
                    rw [← ENNReal.ofReal_mul (kernelW_nonneg z), abs_of_pos hz]
                    congr 1; ring
            · have h0 : ∀ t ∈ Set.Ioi T, S.indicator (fun p => ENNReal.ofReal (kernelW p.2)) (t, z) = 0 := by
                intro t (ht : T < t)
                have hnot : (t, z) ∉ S := by
                  simp only [S, Set.mem_setOf_eq]; intro hle; linarith [not_lt.mp hz]
                simp [hnot]
              rw [setLIntegral_congr_fun measurableSet_Ioi h0, lintegral_zero]
              exact zero_le _
        _ = ENNReal.ofReal CW := hCW_lint
    have hint_phi_Ioi : IntegrableOn phiT (Set.Ioi T) volume := by
      refine ⟨hphiT_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hphiT_nn)]
      exact lt_of_le_of_lt hlint_err2 ENNReal.ofReal_lt_top
    have hof2 := ofReal_integral_eq_lintegral_ofReal hint_phi_Ioi (ae_of_all _ hphiT_nn)
    rw [← hof2] at hlint_err2
    exact ⟨hint_phi_Ioi, (ENNReal.ofReal_le_ofReal_iff hCW_nn).mp hlint_err2⟩
  have hint_phiT_Ioi : IntegrableOn phiT (Set.Ioi T) volume := herr2_both.1
  have herr2 : ∫ t in Set.Ioi T, phiT t ≤ CW := herr2_both.2
  -- Combine error bounds.
  have hint_phi_Icc : IntegrableOn (fun t => φ t * phiT t) (Set.Icc w₀ T) volume :=
    hint_prod_t.mono_set (fun t ht => ht.1)
  have hint_phi_Ioi_prod : IntegrableOn (fun t => φ t * phiT t) (Set.Ioi T) volume :=
    hint_prod_t.mono_set (fun t (ht : T < t) => hT.le.trans ht.le)
  have hint_1m_Icc : IntegrableOn (fun t => 1 - phiT t) (Set.Icc w₀ T) volume :=
    Integrable.of_bound (measurable_const.sub hphiT_meas).aestronglyMeasurable 1
      (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hphiT_le1 t))]
        linarith [hphiT_nn t])
  have hb1 : (∫ t in Set.Icc w₀ T, φ t) - (∫ t in Set.Icc w₀ T, φ t * phiT t) ≤ K * CW := by
    rw [← integral_sub hint_φ_Icc hint_phi_Icc]
    calc ∫ t in Set.Icc w₀ T, (φ t - φ t * phiT t)
        ≤ ∫ t in Set.Icc w₀ T, K * (1 - phiT t) := by
          refine setIntegral_mono_on (hint_φ_Icc.sub hint_phi_Icc) (hint_1m_Icc.const_mul K)
            measurableSet_Icc fun t ht => ?_
          have h1 : φ t - φ t * phiT t = φ t * (1 - phiT t) := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right ((le_abs_self (φ t)).trans (hφ_bd t ht.1))
            (sub_nonneg.mpr (hphiT_le1 t))
      _ = K * ∫ t in Set.Icc w₀ T, (1 - phiT t) := integral_const_mul K _
      _ ≤ K * CW := mul_le_mul_of_nonneg_left herr1 hK
  have hb2 : -(∫ t in Set.Ioi T, φ t * phiT t) ≤ K * CW := by
    rw [← integral_neg]
    calc ∫ t in Set.Ioi T, -(φ t * phiT t)
        ≤ ∫ t in Set.Ioi T, K * phiT t := by
          refine setIntegral_mono_on hint_phi_Ioi_prod.neg (hint_phiT_Ioi.const_mul K)
            measurableSet_Ioi fun t (ht : T < t) => ?_
          have hneg : -φ t ≤ K := (neg_le_abs (φ t)).trans (hφ_bd t (hT.le.trans ht.le))
          have : -(φ t * phiT t) = (-φ t) * phiT t := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hneg (hphiT_nn t)
      _ = K * ∫ t in Set.Ioi T, phiT t := integral_const_mul K _
      _ ≤ K * CW := mul_le_mul_of_nonneg_left herr2 hK
  rw [hsplit_t]
  linarith [hb1, hb2]

-- Section 5: Step 4.5 (Square Partition on [w₀, T]²)

lemma step45_square_partition {w₀ T K : ℝ} (hT : w₀ < T) (hK : 0 ≤ K)
    {X Y : ℝ → ℝ} (hX_m : Measurable X) (hY_m : Measurable Y)
    (hX_lb : ∀ t ∈ Set.Icc w₀ T, t - K ≤ X t)
    (hY_lb : ∀ w ∈ Set.Icc w₀ T, w - K ≤ Y w)
    (hX_ub : ∀ t ∈ Set.Icc w₀ T, X t ≤ t + K)
    (hY_ub : ∀ w ∈ Set.Icc w₀ T, Y w ≤ w + K)
    (hgalois : ∀ t ∈ Set.Icc w₀ T, ∀ w ∈ Set.Icc w₀ T, X t ≤ w ↔ t ≤ Y w) :
    0 ≤ (∫ t in Set.Icc w₀ T, (X t - t)) + (∫ w in Set.Icc w₀ T, (Y w - w)) + K ^ 2 := by
  let μI := volume.restrict (Set.Icc w₀ T)
  haveI : IsFiniteMeasure μI :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hS1_m : MeasurableSet {p : ℝ × ℝ | p.2 < X p.1} :=
    measurableSet_lt measurable_snd (hX_m.comp measurable_fst)
  have hS2_m : MeasurableSet {p : ℝ × ℝ | p.1 ≤ Y p.2} :=
    measurableSet_le measurable_fst (hY_m.comp measurable_snd)
  have h1_int : Integrable (fun p : ℝ × ℝ => if p.2 < X p.1 then (1 : ℝ) else 0) (μI.prod μI) :=
    Integrable.of_bound (Measurable.ite hS1_m measurable_const measurable_const).aestronglyMeasurable
      1 (ae_of_all _ fun _ => by split_ifs <;> simp)
  have h2_int : Integrable (fun p : ℝ × ℝ => if p.1 ≤ Y p.2 then (1 : ℝ) else 0) (μI.prod μI) :=
    Integrable.of_bound (Measurable.ite hS2_m measurable_const measurable_const).aestronglyMeasurable
      1 (ae_of_all _ fun _ => by split_ifs <;> simp)
  -- Partition of unity on [w₀, T]²: 1_{w < X t} + 1_{t ≤ Y w} = 1.
  have hpart : (T - w₀) ^ 2 =
      (∫ t in Set.Icc w₀ T, ∫ w in Set.Icc w₀ T, if w < X t then (1 : ℝ) else 0) +
      (∫ w in Set.Icc w₀ T, ∫ t in Set.Icc w₀ T, if t ≤ Y w then (1 : ℝ) else 0) := by
    have hvol : (T - w₀) ^ 2 = ∫ _ : ℝ × ℝ, (1 : ℝ) ∂(μI.prod μI) := by
      rw [integral_const, smul_eq_mul, mul_one, Measure.real,
          ← Set.univ_prod_univ, Measure.prod_prod,
          Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by linarith)]
      ring
    have hsum_ae : (fun _ : ℝ × ℝ => (1 : ℝ)) =ᵐ[μI.prod μI]
        fun p : ℝ × ℝ => (if p.2 < X p.1 then (1 : ℝ) else 0) + (if p.1 ≤ Y p.2 then (1 : ℝ) else 0) := by
      have hprod_eq : μI.prod μI = (volume.prod volume).restrict (Set.Icc w₀ T ×ˢ Set.Icc w₀ T) :=
        Measure.prod_restrict (Set.Icc w₀ T) (Set.Icc w₀ T)
      rw [hprod_eq]
      refine ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) fun p hp => ?_
      have hiff := hgalois p.1 hp.1 p.2 hp.2
      by_cases hlt : p.2 < X p.1
      · have hnot : ¬(p.1 ≤ Y p.2) := fun h => not_le_of_gt hlt (hiff.mpr h)
        simp [hlt, hnot]
      · have hle : X p.1 ≤ p.2 := not_lt.mp hlt
        simp [hlt, hiff.mp hle]
    rw [hvol, integral_congr_ae hsum_ae, integral_add h1_int h2_int,
        integral_prod _ h1_int, integral_prod_symm _ h2_int]
  -- Evaluate inner indicator integrals and bound by (X t - w₀) + max 0 (w₀ + K - t).
  have hinner_lt : ∀ t ∈ Set.Icc w₀ T,
      (∫ w in Set.Icc w₀ T, if w < X t then (1 : ℝ) else 0) ≤
      (X t - w₀) + max 0 (w₀ + K - t) := by
    intro t ht
    have hind : (fun w : ℝ => if w < X t then (1 : ℝ) else 0) =
        (Set.Iio (X t)).indicator (fun _ => (1 : ℝ)) := by
      funext w; by_cases h : w < X t <;> simp [h]
    rw [hind, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hsub : Set.Iio (X t) ∩ Set.Icc w₀ T ⊆ Set.Icc w₀ (min (X t) T) := fun w hw =>
      ⟨hw.2.1, le_min (le_of_lt hw.1) hw.2.2⟩
    have hvol_le : (volume (Set.Iio (X t) ∩ Set.Icc w₀ T)).toReal ≤ max 0 (min (X t) T - w₀) := by
      calc (volume (Set.Iio (X t) ∩ Set.Icc w₀ T)).toReal
          ≤ (volume (Set.Icc w₀ (min (X t) T))).toReal :=
            ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
        _ = max 0 (min (X t) T - w₀) := by
            rw [Real.volume_Icc]
            rcases le_total 0 (min (X t) T - w₀) with h | h
            · rw [ENNReal.toReal_ofReal h, max_eq_right h]
            · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_left h]
    have hcase : max 0 (min (X t) T - w₀) ≤ (X t - w₀) + max 0 (w₀ - X t) := by
      rcases le_total (X t) w₀ with h1 | h1
      · rw [max_eq_left (by linarith [min_le_left (X t) T]), max_eq_right (by linarith)]; linarith
      · rw [max_eq_right (by linarith [le_min h1 hT.le]), max_eq_left (by linarith)]
        linarith [min_le_left (X t) T]
    have hlb := hX_lb t ht
    have hmax_le : max 0 (w₀ - X t) ≤ max 0 (w₀ + K - t) := max_le_max_left 0 (by linarith)
    linarith
  have hinner_le : ∀ w ∈ Set.Icc w₀ T,
      (∫ t in Set.Icc w₀ T, if t ≤ Y w then (1 : ℝ) else 0) ≤
      (Y w - w₀) + max 0 (w₀ + K - w) := by
    intro w hw
    have hind : (fun t : ℝ => if t ≤ Y w then (1 : ℝ) else 0) =
        (Set.Iic (Y w)).indicator (fun _ => (1 : ℝ)) := by
      funext t; by_cases h : t ≤ Y w <;> simp [h]
    rw [hind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hsub : Set.Iic (Y w) ∩ Set.Icc w₀ T ⊆ Set.Icc w₀ (min (Y w) T) := fun t ht =>
      ⟨ht.2.1, le_min ht.1 ht.2.2⟩
    have hvol_le : (volume (Set.Iic (Y w) ∩ Set.Icc w₀ T)).toReal ≤ max 0 (min (Y w) T - w₀) := by
      calc (volume (Set.Iic (Y w) ∩ Set.Icc w₀ T)).toReal
          ≤ (volume (Set.Icc w₀ (min (Y w) T))).toReal :=
            ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
        _ = max 0 (min (Y w) T - w₀) := by
            rw [Real.volume_Icc]
            rcases le_total 0 (min (Y w) T - w₀) with h | h
            · rw [ENNReal.toReal_ofReal h, max_eq_right h]
            · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_left h]
    have hcase : max 0 (min (Y w) T - w₀) ≤ (Y w - w₀) + max 0 (w₀ - Y w) := by
      rcases le_total (Y w) w₀ with h1 | h1
      · rw [max_eq_left (by linarith [min_le_left (Y w) T]), max_eq_right (by linarith)]; linarith
      · rw [max_eq_right (by linarith [le_min h1 hT.le]), max_eq_left (by linarith)]
        linarith [min_le_left (Y w) T]
    have hlb := hY_lb w hw
    have hmax_le : max 0 (w₀ - Y w) ≤ max 0 (w₀ + K - w) := max_le_max_left 0 (by linarith)
    linarith
  -- Compute ∫_{w₀}^T max 0 (w₀ + K - t) ≤ K^2 / 2 and ∫_{w₀}^T (t - w₀) = (T - w₀)^2 / 2.
  have htail_K : ∫ t in Set.Icc w₀ T, max 0 (w₀ + K - t) ≤ K ^ 2 / 2 := by
    have hint_m : IntegrableOn (fun t : ℝ => max 0 (w₀ + K - t)) (Set.Icc w₀ (max T (w₀ + K))) volume :=
      (by fun_prop : Continuous (fun t : ℝ => max 0 (w₀ + K - t))).integrableOn_Icc
    have h1 : ∫ t in Set.Icc w₀ T, max 0 (w₀ + K - t) ≤
        ∫ t in Set.Icc w₀ (w₀ + K), (w₀ + K - t) := by
      calc ∫ t in Set.Icc w₀ T, max 0 (w₀ + K - t)
          ≤ ∫ t in Set.Icc w₀ (max T (w₀ + K)), max 0 (w₀ + K - t) :=
            setIntegral_mono_set hint_m (ae_of_all _ fun _ => le_max_left _ _)
              (Eventually.of_forall fun t ht => ⟨ht.1, ht.2.trans (le_max_left _ _)⟩)
        _ = ∫ t in Set.Icc w₀ (w₀ + K), max 0 (w₀ + K - t) := by
            rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
            refine integral_congr_ae (ae_of_all _ fun t => ?_)
            by_cases h1 : t ∈ Set.Icc w₀ (w₀ + K)
            · have h2 : t ∈ Set.Icc w₀ (max T (w₀ + K)) := ⟨h1.1, h1.2.trans (le_max_right _ _)⟩
              rw [Set.indicator_of_mem h2, Set.indicator_of_mem h1]
            · rw [Set.indicator_of_notMem h1]
              by_cases h2 : t ∈ Set.Icc w₀ (max T (w₀ + K))
              · rw [Set.indicator_of_mem h2]
                have hgt : w₀ + K < t := not_le.mp (fun hle => h1 ⟨h2.1, hle⟩)
                exact max_eq_left (by linarith)
              · rw [Set.indicator_of_notMem h2]
        _ = ∫ t in Set.Icc w₀ (w₀ + K), (w₀ + K - t) := by
            refine setIntegral_congr_fun measurableSet_Icc fun t ht => max_eq_right (by linarith [ht.2])
    have hftc : ∫ t in Set.Icc w₀ (w₀ + K), (w₀ + K - t) = K ^ 2 / 2 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      have hd : ∀ x ∈ Set.uIcc w₀ (w₀ + K),
          HasDerivAt (fun t => -((w₀ + K - t) ^ 2) / 2) (w₀ + K - x) x := by
        intro x _
        have h1 : HasDerivAt (fun t => w₀ + K - t) (-1) x := by
          convert (hasDerivAt_const x (w₀ + K)).sub (hasDerivAt_id x) using 1
          ring
        have h2 : HasDerivAt (fun t => (w₀ + K - t) ^ 2) (2 * (w₀ + K - x) ^ (2 - 1) * (-1)) x :=
          h1.pow 2
        convert (h2.neg.div_const 2) using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous (fun t => w₀ + K - t)).intervalIntegrable _ _)]
      ring
    linarith
  have hlin_int : ∫ t in Set.Icc w₀ T, (t - w₀) = (T - w₀) ^ 2 / 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
    have hd : ∀ x ∈ Set.uIcc w₀ T, HasDerivAt (fun t => (t - w₀) ^ 2 / 2) (x - w₀) x := by
      intro x _
      have h1 : HasDerivAt (fun t => t - w₀) 1 x := by
        convert (hasDerivAt_id x).sub (hasDerivAt_const x w₀) using 1
        ring
      have h2 := h1.pow 2
      convert h2.div_const 2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun t => t - w₀)).intervalIntegrable _ _)]
    ring
  have hint_X : IntegrableOn X (Set.Icc w₀ T) volume := by
    refine Integrable.of_bound hX_m.aestronglyMeasurable (|w₀| + |T| + K)
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have := ht.1; have := ht.2
    have := hX_lb t ht; have := hX_ub t ht
    constructor <;> linarith [neg_abs_le w₀, le_abs_self T, le_abs_self w₀, neg_abs_le T]
  have hint_Y : IntegrableOn Y (Set.Icc w₀ T) volume := by
    refine Integrable.of_bound hY_m.aestronglyMeasurable (|w₀| + |T| + K)
      (ae_restrict_of_forall_mem measurableSet_Icc fun w hw => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have := hw.1; have := hw.2
    have := hY_lb w hw; have := hY_ub w hw
    constructor <;> linarith [neg_abs_le w₀, le_abs_self T, le_abs_self w₀, neg_abs_le T]
  have hint_max : IntegrableOn (fun t => max 0 (w₀ + K - t)) (Set.Icc w₀ T) volume :=
    (by fun_prop : Continuous (fun t => max 0 (w₀ + K - t))).integrableOn_Icc
  have hint_c : IntegrableOn (fun _ : ℝ => w₀) (Set.Icc w₀ T) volume :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hint_id : IntegrableOn (fun t : ℝ => t) (Set.Icc w₀ T) volume :=
    continuous_id.integrableOn_Icc
  have hint_Xw : IntegrableOn (fun t : ℝ => X t - w₀) (Set.Icc w₀ T) volume := hint_X.sub hint_c
  have hint_Yw : IntegrableOn (fun w : ℝ => Y w - w₀) (Set.Icc w₀ T) volume := hint_Y.sub hint_c
  have hint_tw : IntegrableOn (fun t : ℝ => t - w₀) (Set.Icc w₀ T) volume := hint_id.sub hint_c
  have hsum1 : (∫ t in Set.Icc w₀ T, ∫ w in Set.Icc w₀ T, if w < X t then (1 : ℝ) else 0) ≤
      (∫ t in Set.Icc w₀ T, (X t - w₀)) + K ^ 2 / 2 := by
    have h1_l : IntegrableOn (fun t : ℝ => ∫ w in Set.Icc w₀ T, if w < X t then (1 : ℝ) else 0)
        (Set.Icc w₀ T) volume := h1_int.integral_prod_left
    have hint_Xwm : IntegrableOn (fun t : ℝ => (X t - w₀) + max 0 (w₀ + K - t))
        (Set.Icc w₀ T) volume := hint_Xw.add hint_max
    have hle := setIntegral_mono_on h1_l hint_Xwm measurableSet_Icc hinner_lt
    rw [integral_add hint_Xw hint_max] at hle
    linarith
  have hsum2 : (∫ w in Set.Icc w₀ T, ∫ t in Set.Icc w₀ T, if t ≤ Y w then (1 : ℝ) else 0) ≤
      (∫ w in Set.Icc w₀ T, (Y w - w₀)) + K ^ 2 / 2 := by
    have h2_l : IntegrableOn (fun w : ℝ => ∫ t in Set.Icc w₀ T, if t ≤ Y w then (1 : ℝ) else 0)
        (Set.Icc w₀ T) volume := h2_int.swap.integral_prod_left
    have hint_Ywm : IntegrableOn (fun w : ℝ => (Y w - w₀) + max 0 (w₀ + K - w))
        (Set.Icc w₀ T) volume := hint_Yw.add hint_max
    have hle := setIntegral_mono_on h2_l hint_Ywm measurableSet_Icc hinner_le
    rw [integral_add hint_Yw hint_max] at hle
    linarith
  have hX_sub : ∫ t in Set.Icc w₀ T, (X t - t) =
      (∫ t in Set.Icc w₀ T, (X t - w₀)) - (T - w₀) ^ 2 / 2 := by
    rw [← hlin_int, ← integral_sub hint_Xw hint_tw]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => by ring
  have hY_sub : ∫ w in Set.Icc w₀ T, (Y w - w) =
      (∫ w in Set.Icc w₀ T, (Y w - w₀)) - (T - w₀) ^ 2 / 2 := by
    rw [← hlin_int, ← integral_sub hint_Yw hint_tw]
    refine setIntegral_congr_fun measurableSet_Icc fun w _ => by ring
  linarith

lemma one_le_of_log_linear_lower {w₀ D₀ x : ℝ} (hx : 0 < x)
    (h : ∀ T : ℝ, w₀ < T → -D₀ ≤ (T - w₀) * Real.log x) : 1 ≤ x := by
  have hlog_nn : 0 ≤ Real.log x := by
    by_contra hneg
    push_neg at hneg
    have hpos : 0 < -Real.log x := by linarith
    let T := w₀ + (|D₀| + 1) / (-Real.log x)
    have hT : w₀ < T := by
      dsimp only [T]
      have : 0 < (|D₀| + 1) / (-Real.log x) := div_pos (by positivity) hpos
      linarith
    have h1 := h T hT
    have h2 : (T - w₀) * Real.log x = -(|D₀| + 1) := by
      dsimp only [T]
      have : w₀ + (|D₀| + 1) / (-Real.log x) - w₀ = (|D₀| + 1) / (-Real.log x) := by ring
      rw [this]
      have hmul : (|D₀| + 1) / (-Real.log x) * (-Real.log x) = |D₀| + 1 :=
        div_mul_cancel₀ _ hpos.ne'
      linarith
    linarith [le_abs_self D₀]
  have hexp := Real.exp_le_exp.mpr hlog_nn
  rwa [Real.exp_zero, Real.exp_log hx] at hexp

-- Section 6: Main Reciprocal Abel-Laplace Theorem (Lemma 5)

theorem reciprocal_abel_laplace {c A_bd B_bd : ℝ} (hc : 0 < c) (hA : 0 < A_bd) (hB : 0 < B_bd)
    {s : ℕ → ℝ} (hs_mono : Monotone s) (hs_lower : ∀ k : ℕ, c ≤ s k)
    (hsumA : ∀ p ∈ Set.Ioo (0 : ℝ) 1, Summable (fun k : ℕ => (1 - p) ^ k * s k))
    (hineqA : ∀ p ∈ Set.Ioo (0 : ℝ) 1, p ^ 2 * (∑' k : ℕ, (1 - p) ^ k * s k) ≤ A_bd)
    (hsumB : ∀ lam > (0 : ℝ), Summable (fun k : ℕ => Real.exp (-lam * s k)))
    (hineqB : ∀ lam > (0 : ℝ), lam * (∑' k : ℕ, Real.exp (-lam * s k)) ≤ B_bd * (1 + (1 + c) * lam)) :
    1 ≤ A_bd * B_bd := by
  have hs_nn : ∀ k, 0 ≤ s k := fun k => hc.le.trans (hs_lower k)
  set c_max := Real.exp 1 * A_bd
  set c_min := c / (Real.exp 1 * B_bd * (1 + 2 * c))
  have hcmax : 0 < c_max := mul_pos (Real.exp_pos 1) hA
  have hcmin : 0 < c_min := by positivity
  have hs_ub : ∀ n : ℕ, s n ≤ c_max * ((n : ℝ) + 1) :=
    step41_linear_upper hA hs_mono hs_nn hsumA hineqA
  have hs_lb : ∀ n : ℕ, c_min * ((n : ℝ) + 1) ≤ s n :=
    step41_linear_lower hc hB hs_mono hs_lower hsumB hineqB
  set w₀ : ℝ := max 0 (Real.log (2 * c_max))
  have hw₀_nn : 0 ≤ w₀ := le_max_left 0 _
  have hexp_w₀_ge1 : 1 ≤ Real.exp w₀ := Real.one_le_exp hw₀_nn
  have hexp_w₀_ge2c : 2 * c_max ≤ Real.exp w₀ := by
    have hlog : Real.log (2 * c_max) ≤ w₀ := le_max_right 0 _
    calc 2 * c_max = Real.exp (Real.log (2 * c_max)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp w₀ := Real.exp_le_exp.mpr hlog
  -- Bounds on sCont (exp t) and MCount (exp w) for t, w ≥ w₀.
  have hsCont_bounds : ∀ t ≥ w₀,
      c_min * Real.exp t ≤ sCont s (Real.exp t) ∧ sCont s (Real.exp t) ≤ 2 * c_max * Real.exp t := by
    intro t ht
    have het_ge1 : 1 ≤ Real.exp t := hexp_w₀_ge1.trans (Real.exp_le_exp.mpr ht)
    have hcpos : 1 ≤ Nat.ceil (Real.exp t) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos t)).ne'
    have hcast : ((Nat.ceil (Real.exp t) - 1 : ℕ) : ℝ) + 1 = (Nat.ceil (Real.exp t) : ℝ) := by
      have := Nat.sub_add_cancel hcpos; exact_mod_cast this
    unfold sCont
    constructor
    · calc c_min * Real.exp t
          ≤ c_min * (Nat.ceil (Real.exp t) : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hcmin.le
        _ = c_min * (((Nat.ceil (Real.exp t) - 1 : ℕ) : ℝ) + 1) := by rw [hcast]
        _ ≤ s (Nat.ceil (Real.exp t) - 1) := hs_lb _
    · have hceil_le : (Nat.ceil (Real.exp t) : ℝ) ≤ 2 * Real.exp t := by
        linarith [Nat.ceil_lt_add_one (Real.exp_pos t).le]
      calc s (Nat.ceil (Real.exp t) - 1)
          ≤ c_max * (((Nat.ceil (Real.exp t) - 1 : ℕ) : ℝ) + 1) := hs_ub _
        _ = c_max * (Nat.ceil (Real.exp t) : ℝ) := by rw [hcast]
        _ ≤ c_max * (2 * Real.exp t) := mul_le_mul_of_nonneg_left hceil_le hcmax.le
        _ = 2 * c_max * Real.exp t := by ring
  have hMCount_bounds : ∀ w ≥ w₀,
      (1 / (2 * c_max)) * Real.exp w ≤ (MCount s c_min (Real.exp w) : ℝ) ∧
      (MCount s c_min (Real.exp w) : ℝ) ≤ (1 / c_min) * Real.exp w := by
    intro w hw
    have hew_ge2c : 2 * c_max ≤ Real.exp w := hexp_w₀_ge2c.trans (Real.exp_le_exp.mpr hw)
    set m := MCount s c_min (Real.exp w)
    constructor
    · have hnot : ¬(s m ≤ Real.exp w) := by
        intro hle
        exact Nat.lt_irrefl m ((s_le_iff_lt_MCount hcmin hs_mono hs_lb (Real.exp w) m).mp hle)
      have hgt : Real.exp w < s m := not_le.mp hnot
      have hub : s m ≤ c_max * ((m : ℝ) + 1) := hs_ub m
      have h1 : Real.exp w / c_max < (m : ℝ) + 1 := (div_lt_iff₀ hcmax).mpr (by linarith)
      have h2 : 1 ≤ Real.exp w / (2 * c_max) := (one_le_div (by positivity)).mpr hew_ge2c
      have h3 : Real.exp w / c_max = 2 * (Real.exp w / (2 * c_max)) := by field_simp [hcmax.ne']
      have h4 : Real.exp w / (2 * c_max) ≤ (m : ℝ) := by linarith
      rw [one_div_mul_eq_div]
      exact h4
    · change (MCount s c_min (Real.exp w) : ℝ) ≤ (1 / c_min) * Real.exp w
      cases hm : MCount s c_min (Real.exp w) with
      | zero => simp; positivity
      | succ m' =>
        have hle : s m' ≤ Real.exp w :=
          (s_le_iff_lt_MCount hcmin hs_mono hs_lb (Real.exp w) m').mpr (by rw [hm]; exact Nat.lt_succ_self m')
        have hlb := hs_lb m'
        have hcast : ((m' + 1 : ℕ) : ℝ) = (m' : ℝ) + 1 := by push_cast; ring
        rw [hcast, one_div_mul_eq_div, le_div_iff₀ hcmin]
        nlinarith
  set K : ℝ := max |Real.log c_min| |Real.log (2 * c_max)|
  have hK : 0 ≤ K := le_trans (abs_nonneg _) (le_max_left _ _)
  let X : ℝ → ℝ := fun t => Real.log (sCont s (Real.exp t))
  let Y : ℝ → ℝ := fun w => Real.log (MCount s c_min (Real.exp w) : ℝ)
  let f : ℝ → ℝ := fun t => X t - t
  let g_log : ℝ → ℝ := fun w => Y w - w
  have hX_m : Measurable X := Real.measurable_log.comp ((sCont_mono hs_mono).measurable.comp Real.measurable_exp)
  have hY_m : Measurable Y :=
    Real.measurable_log.comp ((MCount_mono hcmin hs_mono hs_lb).measurable.comp Real.measurable_exp)
  have hf_m : Measurable f := hX_m.sub measurable_id
  have hg_m : Measurable g_log := hY_m.sub measurable_id
  have hf_bd : ∀ t ≥ w₀, |f t| ≤ K := by
    intro t ht
    obtain ⟨h1, h2⟩ := hsCont_bounds t ht
    have hpos : 0 < sCont s (Real.exp t) := lt_of_lt_of_le (by positivity) h1
    have hlog1 : Real.log c_min + t ≤ X t := by
      have := Real.log_le_log (by positivity) h1
      rwa [Real.log_mul hcmin.ne' (Real.exp_pos t).ne', Real.log_exp] at this
    have hlog2 : X t ≤ Real.log (2 * c_max) + t := by
      have := Real.log_le_log hpos h2
      rwa [Real.log_mul (by positivity) (Real.exp_pos t).ne', Real.log_exp] at this
    rw [abs_le]
    have hK1 : |Real.log c_min| ≤ K := le_max_left _ _
    have hK2 : |Real.log (2 * c_max)| ≤ K := le_max_right _ _
    dsimp only [f]
    constructor <;> linarith [neg_abs_le (Real.log c_min), le_abs_self (Real.log (2 * c_max))]
  have hg_bd : ∀ w ≥ w₀, |g_log w| ≤ K := by
    intro w hw
    obtain ⟨h1, h2⟩ := hMCount_bounds w hw
    have hpos : 0 < (MCount s c_min (Real.exp w) : ℝ) := lt_of_lt_of_le (by positivity) h1
    have hlog1 : -Real.log (2 * c_max) + w ≤ Y w := by
      have := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by positivity) (Real.exp_pos w).ne', Real.log_exp, one_div, Real.log_inv] at this
      exact this
    have hlog2 : Y w ≤ -Real.log c_min + w := by
      have := Real.log_le_log hpos h2
      rw [Real.log_mul (by positivity) (Real.exp_pos w).ne', Real.log_exp, one_div, Real.log_inv] at this
      exact this
    rw [abs_le]
    have hK1 : |Real.log c_min| ≤ K := le_max_left _ _
    have hK2 : |Real.log (2 * c_max)| ≤ K := le_max_right _ _
    dsimp only [g_log]
    constructor <;> linarith [le_abs_self (Real.log (2 * c_max)), neg_abs_le (Real.log c_min)]
  -- Average Step 4.3 over u ∈ [w₀, T] and combine with Steps 4.4 & 4.5 for any T > w₀.
  set CW := ∫ z : ℝ, |z| * kernelW z
  set D₀ : ℝ := K ^ 2 + (|Real.log A_bd| + |Real.log B_bd| + 2) / 4 + (2 + c) + 4 * K * CW
  have hmain_T : ∀ T : ℝ, w₀ < T → -D₀ ≤ (T - w₀) * Real.log (A_bd * B_bd) := by
    intro T hT
    have hexp_int2 : ∫ u in Set.Icc w₀ T, Real.exp (2 * (w₀ - u)) ≤ 1 / 2 := by
      have h1 : ∫ u in Set.Icc w₀ T, Real.exp (2 * (w₀ - u)) =
          Real.exp (2 * w₀) * ∫ u in Set.Icc w₀ T, Real.exp (-2 * u) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
        rw [← Real.exp_add]; congr 1; ring
      rw [h1, MeasureTheory.integral_Icc_eq_integral_Ioc,
          integral_exp_neg_mul_Ioc 2 (by norm_num) w₀ T hT.le]
      have h2 : Real.exp (2 * w₀) * ((Real.exp (-2 * w₀) - Real.exp (-2 * T)) / 2) =
          (1 - Real.exp (2 * (w₀ - T))) / 2 := by
        have ha : Real.exp (2 * w₀) * Real.exp (-2 * w₀) = 1 := by rw [← Real.exp_add]; simp
        have hb : Real.exp (2 * w₀) * Real.exp (-2 * T) = Real.exp (2 * (w₀ - T)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (2 * w₀) * ((Real.exp (-2 * w₀) - Real.exp (-2 * T)) / 2)
            = (Real.exp (2 * w₀) * Real.exp (-2 * w₀) - Real.exp (2 * w₀) * Real.exp (-2 * T)) / 2 := by ring
          _ = (1 - Real.exp (2 * (w₀ - T))) / 2 := by rw [ha, hb]
      rw [h2]
      linarith [Real.exp_pos (2 * (w₀ - T))]
    have hexp_int1 : ∫ u in Set.Icc w₀ T, Real.exp (-u) ≤ 1 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
      have h := integral_exp_neg_mul_Ioc 1 (by norm_num) w₀ T hT.le
      simp only [neg_mul, one_mul, div_one] at h
      rw [h]
      have hew : Real.exp (-w₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith [Real.exp_pos (-T)]
    -- Upper bound on ∫_{w₀}^T f.
    have hf_avg : ∫ t in Set.Icc w₀ T, f t ≤
        (T - w₀) * Real.log A_bd + (|Real.log A_bd| + 1) / 4 + 1 + 2 * K * CW := by
      have hpt_u : ∀ u ∈ Set.Icc w₀ T,
          ∫ t in Set.Ici w₀, kernelW (t - u) * f t ≤
          Real.log A_bd + (|Real.log A_bd| + 1) / 2 * Real.exp (2 * (w₀ - u)) + 1 * Real.exp (-u) := by
        intro u _
        have hLA := laplace_A_bound hA hcmax hs_mono hs_nn hs_ub hsumA hineqA u
        refine step43_log_bound hA hK hf_m hf_bd
          (fun t => div_nonneg (hs_nn _) (Real.exp_pos t).le)
          (fun t ht => by
            have hpos : 0 < sCont s (Real.exp t) := lt_of_lt_of_le (by positivity) (hsCont_bounds t ht).1
            dsimp only [f, X]
            rw [Real.exp_sub, Real.exp_log hpos]
            rfl)
          u hLA.1 (by simpa only [one_mul] using hLA.2)
      have h44 := step44_window_error hT hK hf_m hf_bd
      have hint_lhs : IntegrableOn (fun u => ∫ t in Set.Ici w₀, kernelW (t - u) * f t) (Set.Icc w₀ T) volume :=
        h44.1
      have hi1 : IntegrableOn (fun _ : ℝ => Real.log A_bd) (Set.Icc w₀ T) volume :=
        integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      have hi2 : IntegrableOn (fun u : ℝ => (|Real.log A_bd| + 1) / 2 * Real.exp (2 * (w₀ - u)))
          (Set.Icc w₀ T) volume :=
        (by fun_prop : Continuous _).integrableOn_Icc
      have hi3 : IntegrableOn (fun u : ℝ => 1 * Real.exp (-u)) (Set.Icc w₀ T) volume :=
        (by fun_prop : Continuous _).integrableOn_Icc
      have hi12 : IntegrableOn (fun u : ℝ =>
          Real.log A_bd + (|Real.log A_bd| + 1) / 2 * Real.exp (2 * (w₀ - u))) (Set.Icc w₀ T) volume :=
        hi1.add hi2
      have hi123 : IntegrableOn (fun u : ℝ =>
          Real.log A_bd + (|Real.log A_bd| + 1) / 2 * Real.exp (2 * (w₀ - u)) + 1 * Real.exp (-u))
          (Set.Icc w₀ T) volume :=
        hi12.add hi3
      have hmono := setIntegral_mono_on hint_lhs hi123 measurableSet_Icc hpt_u
      rw [integral_add hi12 hi3, integral_add hi1 hi2,
          setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith),
          integral_const_mul, integral_const_mul] at hmono
      have h1 : (|Real.log A_bd| + 1) / 2 * ∫ u in Set.Icc w₀ T, Real.exp (2 * (w₀ - u)) ≤
          (|Real.log A_bd| + 1) / 4 := by
        have := mul_le_mul_of_nonneg_left hexp_int2 (by positivity : (0 : ℝ) ≤ (|Real.log A_bd| + 1) / 2)
        linarith
      linarith [h44.2]
    -- Upper bound on ∫_{w₀}^T g_log.
    have hg_avg : ∫ w in Set.Icc w₀ T, g_log w ≤
        (T - w₀) * Real.log B_bd + (|Real.log B_bd| + 1) / 4 + (1 + c) + 2 * K * CW := by
      have hpt_v : ∀ v_sh ∈ Set.Icc w₀ T,
          ∫ w in Set.Ici w₀, kernelW (w - v_sh) * g_log w ≤
          Real.log B_bd + (|Real.log B_bd| + 1) / 2 * Real.exp (2 * (w₀ - v_sh)) + (1 + c) * Real.exp (-v_sh) := by
        intro v_sh _
        have hLB := laplace_B_bound hc hB hcmin hs_mono hs_lower hs_lb hsumB hineqB v_sh
        refine step43_log_bound hB hK hg_m hg_bd
          (fun w => div_nonneg (Nat.cast_nonneg _) (Real.exp_pos w).le)
          (fun w hw => by
            have hpos : 0 < (MCount s c_min (Real.exp w) : ℝ) :=
              lt_of_lt_of_le (by positivity) (hMCount_bounds w hw).1
            dsimp only [g_log, Y]
            rw [Real.exp_sub, Real.exp_log hpos])
          v_sh hLB.1 hLB.2
      have h44 := step44_window_error hT hK hg_m hg_bd
      have hint_lhs : IntegrableOn (fun v_sh => ∫ w in Set.Ici w₀, kernelW (w - v_sh) * g_log w) (Set.Icc w₀ T) volume :=
        h44.1
      have hi1 : IntegrableOn (fun _ : ℝ => Real.log B_bd) (Set.Icc w₀ T) volume :=
        integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      have hi2 : IntegrableOn (fun v_sh : ℝ => (|Real.log B_bd| + 1) / 2 * Real.exp (2 * (w₀ - v_sh)))
          (Set.Icc w₀ T) volume :=
        (by fun_prop : Continuous _).integrableOn_Icc
      have hi3 : IntegrableOn (fun v_sh : ℝ => (1 + c) * Real.exp (-v_sh)) (Set.Icc w₀ T) volume :=
        (by fun_prop : Continuous _).integrableOn_Icc
      have hi12 : IntegrableOn (fun v_sh : ℝ =>
          Real.log B_bd + (|Real.log B_bd| + 1) / 2 * Real.exp (2 * (w₀ - v_sh))) (Set.Icc w₀ T) volume :=
        hi1.add hi2
      have hi123 : IntegrableOn (fun v_sh : ℝ =>
          Real.log B_bd + (|Real.log B_bd| + 1) / 2 * Real.exp (2 * (w₀ - v_sh)) + (1 + c) * Real.exp (-v_sh))
          (Set.Icc w₀ T) volume :=
        hi12.add hi3
      have hmono := setIntegral_mono_on hint_lhs hi123 measurableSet_Icc hpt_v
      rw [integral_add hi12 hi3, integral_add hi1 hi2,
          setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith),
          integral_const_mul, integral_const_mul] at hmono
      have h1 : (|Real.log B_bd| + 1) / 2 * ∫ v_sh in Set.Icc w₀ T, Real.exp (2 * (w₀ - v_sh)) ≤
          (|Real.log B_bd| + 1) / 4 := by
        have := mul_le_mul_of_nonneg_left hexp_int2 (by positivity : (0 : ℝ) ≤ (|Real.log B_bd| + 1) / 2)
        linarith
      have h2 : (1 + c) * ∫ v_sh in Set.Icc w₀ T, Real.exp (-v_sh) ≤ 1 + c := by
        have := mul_le_mul_of_nonneg_left hexp_int1 (by linarith : (0 : ℝ) ≤ 1 + c)
        linarith
      linarith [h44.2]
    -- Square partition lower bound from Step 4.5.
    have h45 := step45_square_partition hT hK hX_m hY_m
      (fun t ht => by have := (abs_le.mp (hf_bd t ht.1)).1; dsimp only [f] at this; linarith)
      (fun w hw => by have := (abs_le.mp (hg_bd w hw.1)).1; dsimp only [g_log] at this; linarith)
      (fun t ht => by have := (abs_le.mp (hf_bd t ht.1)).2; dsimp only [f] at this; linarith)
      (fun w hw => by have := (abs_le.mp (hg_bd w hw.1)).2; dsimp only [g_log] at this; linarith)
      (fun t ht w hw => by
        have hs_pos : 0 < sCont s (Real.exp t) := lt_of_lt_of_le (by positivity) (hsCont_bounds t ht.1).1
        have hM_pos : 0 < (MCount s c_min (Real.exp w) : ℝ) :=
          lt_of_lt_of_le (by positivity) (hMCount_bounds w hw.1).1
        dsimp only [X, Y]
        rw [Real.log_le_iff_le_exp hs_pos, Real.le_log_iff_exp_le hM_pos]
        exact galois_sCont_MCount hcmin hs_mono hs_lb (Real.exp_pos t) (Real.exp w))
    have hlogAB : Real.log (A_bd * B_bd) = Real.log A_bd + Real.log B_bd :=
      Real.log_mul hA.ne' hB.ne'
    rw [hlogAB]
    dsimp only [D₀]
    linarith
  exact one_le_of_log_linear_lower (mul_pos hA hB) hmain_T

-- ============================================================================
-- Part III-B: Null-Environment Couplings, Tangent-Line Jensen, and Matching Lower Bound (Theorem 6)
-- ============================================================================

-- Section 0: Reusable ENNReal, Measure, and State Step Helpers

lemma ennreal_tsum_ite_le (f : ℕ → ℝ≥0∞) (a : ℕ) :
    ∑' k : ℕ, (if a ≤ k then f k else 0) = ∑' b : ℕ, f (a + b) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  have hshift : ∀ N : ℕ,
      ∑ k ∈ Finset.range (a + N), (if a ≤ k then f k else 0) =
      ∑ b ∈ Finset.range N, f (a + b) := by
    intro N
    rw [Finset.sum_range_add]
    have h0 : ∑ k ∈ Finset.range a, (if a ≤ k then f k else 0) = 0 :=
      Finset.sum_eq_zero fun k hk => if_neg (not_le.mpr (Finset.mem_range.mp hk))
    rw [h0, zero_add]
    exact Finset.sum_congr rfl fun b _ => if_pos (Nat.le_add_right a b)
  refine le_antisymm (iSup_le fun N => ?_) (iSup_le fun N => ?_)
  · refine le_trans ?_ (le_iSup (fun M => ∑ b ∈ Finset.range M, f (a + b)) N)
    rw [← hshift N]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left N a))
  · refine le_trans ?_ (le_iSup (fun M => ∑ k ∈ Finset.range M, (if a ≤ k then f k else 0)) (a + N))
    exact le_of_eq (hshift N).symm

lemma ennreal_tsum_tail_geom {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (n : ℕ) :
    ∑' m : ℕ, (if n ≤ m then ENNReal.ofReal q * ENNReal.ofReal (1 - q) ^ m else 0) =
      ENNReal.ofReal (1 - q) ^ n := by
  rw [ennreal_tsum_ite_le]
  have hfac : ∀ j : ℕ,
      ENNReal.ofReal q * ENNReal.ofReal (1 - q) ^ (n + j) =
      (ENNReal.ofReal (1 - q) ^ n * ENNReal.ofReal q) * ENNReal.ofReal (1 - q) ^ j := by
    intro j
    rw [pow_add]
    ring
  simp_rw [hfac]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h1sub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 - q) = ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hq1)]
    norm_num
  rw [h1sub, mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top,
      mul_one]

lemma ennreal_tsum_succ_mul_pow {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑' k : ℕ, ENNReal.ofReal p * ENNReal.ofReal (1 - p) ^ k * ENNReal.ofReal ((k : ℝ) + 1) =
      ENNReal.ofReal (1 / p) := by
  set r : ℝ≥0∞ := ENNReal.ofReal (1 - p)
  have h1sub : (1 : ℝ≥0∞) - r = ENNReal.ofReal p := by
    dsimp only [r]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hp1)]
    norm_num
  have hgeom : ∑' a : ℕ, r ^ a = (ENNReal.ofReal p)⁻¹ := by
    rw [ENNReal.tsum_geometric, h1sub]
  have hsq : ∑' k : ℕ, r ^ k * ENNReal.ofReal ((k : ℝ) + 1) =
      (ENNReal.ofReal p)⁻¹ * (ENNReal.ofReal p)⁻¹ := by
    calc ∑' k : ℕ, r ^ k * ENNReal.ofReal ((k : ℝ) + 1)
        = ∑' k : ℕ, ∑' a : ℕ, (if a ≤ k then r ^ k else 0) := by
            congr 1; funext k
            rw [tsum_eq_sum (s := Finset.range (k + 1)) (fun a ha => by
              simp only [Finset.mem_range, not_lt] at ha
              rw [if_neg (by omega)])]
            have hsum : ∑ a ∈ Finset.range (k + 1), (if a ≤ k then r ^ k else 0) =
                ∑ _ ∈ Finset.range (k + 1), r ^ k :=
              Finset.sum_congr rfl fun a ha => by
                rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
            rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
            congr 1
            rw [← Nat.cast_succ, ENNReal.ofReal_natCast]
      _ = ∑' a : ℕ, ∑' k : ℕ, (if a ≤ k then r ^ k else 0) := ENNReal.tsum_comm
      _ = ∑' a : ℕ, ∑' b : ℕ, r ^ (a + b) := by
            congr 1; funext a; exact ennreal_tsum_ite_le (fun k => r ^ k) a
      _ = ∑' a : ℕ, r ^ a * (∑' b : ℕ, r ^ b) := by
            congr 1; funext a
            simp_rw [pow_add]
            exact ENNReal.tsum_mul_left
      _ = (∑' a : ℕ, r ^ a) * (∑' b : ℕ, r ^ b) := ENNReal.tsum_mul_right
      _ = (ENNReal.ofReal p)⁻¹ * (ENNReal.ofReal p)⁻¹ := by rw [hgeom]
  calc ∑' k : ℕ, ENNReal.ofReal p * r ^ k * ENNReal.ofReal ((k : ℝ) + 1)
      = ∑' k : ℕ, ENNReal.ofReal p * (r ^ k * ENNReal.ofReal ((k : ℝ) + 1)) := by
          congr 1; funext k; ring
    _ = ENNReal.ofReal p * ∑' k : ℕ, r ^ k * ENNReal.ofReal ((k : ℝ) + 1) :=
          ENNReal.tsum_mul_left
    _ = ENNReal.ofReal p * ((ENNReal.ofReal p)⁻¹ * (ENNReal.ofReal p)⁻¹) := by rw [hsq]
    _ = (ENNReal.ofReal p * (ENNReal.ofReal p)⁻¹) * (ENNReal.ofReal p)⁻¹ := by rw [mul_assoc]
    _ = (ENNReal.ofReal p)⁻¹ := by
          rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top, one_mul]
    _ = ENNReal.ofReal (1 / p) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos hp0]

lemma lintegral_ge_tsum_disjoint {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ≥0∞} {E : ℕ → Set α} (hEm : ∀ k, MeasurableSet (E k))
    (hdisj : Pairwise fun i j => Disjoint (E i) (E j)) {c : ℕ → ℝ≥0∞}
    (hle : ∀ k x, x ∈ E k → c k ≤ f x) :
    ∑' k : ℕ, μ (E k) * c k ≤ ∫⁻ x, f x ∂μ := by
  calc ∑' k : ℕ, μ (E k) * c k
      = ∑' k : ℕ, ∫⁻ x, (E k).indicator (fun _ => c k) x ∂μ := by
          congr 1; funext k
          rw [lintegral_indicator (hEm k), lintegral_const, Measure.restrict_apply_univ, mul_comm]
    _ = ∫⁻ x, (∑' k : ℕ, (E k).indicator (fun _ => c k) x) ∂μ :=
          (lintegral_tsum fun k => (measurable_const.indicator (hEm k)).aemeasurable).symm
    _ ≤ ∫⁻ x, f x ∂μ := by
          refine lintegral_mono fun x => ?_
          by_cases hex : ∃ k, x ∈ E k
          · rcases hex with ⟨k, hk⟩
            rw [tsum_eq_single k fun j hj => by
              rw [Set.indicator_of_notMem]
              exact fun hxj => Set.disjoint_left.mp (hdisj hj) hxj hk]
            rw [Set.indicator_of_mem hk]
            exact hle k x hk
          · push_neg at hex
            have h0 : (∑' k : ℕ, (E k).indicator (fun _ => c k) x) = 0 := by
              simp [Set.indicator_of_notMem (hex _)]
            rw [h0]
            exact zero_le _

lemma streamLaw_eq_map_bernoulliStream (E : Env) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ : Bool → ℝ × Bool) (hφ : Measurable φ) (hmap : candLaw E = (bernoulli p).map φ) :
    (bernoulliStream p hp0 hp1).map (fun bs : ℕ → Bool => fun j => φ (bs j)) = streamLaw E := by
  have hmeas : Measurable (fun bs : ℕ → Bool => fun j => φ (bs j)) :=
    measurable_pi_lambda _ fun j => hφ.comp (measurable_pi_apply j)
  unfold streamLaw
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet ht)]
  have hpre : (fun bs : ℕ → Bool => fun j => φ (bs j)) ⁻¹' (s : Set ℕ).pi t =
      (s : Set ℕ).pi (fun j => φ ⁻¹' t j) := by
    ext bs
    simp [Set.mem_pi]
  rw [hpre]
  unfold bernoulliStream
  rw [@Measure.infinitePi_pi ℕ (fun _ => Bool) _ (fun _ => bernoulli p)
    (fun _ => isProbabilityMeasure_bernoulli hp0 hp1) _ _ (fun j hj => hφ (ht j hj))]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [hmap, Measure.map_apply hφ (ht j hj)]

lemma stepState_genCount_le_succ {t : ℕ} (st : State t) (a : Action) (ξ : ℕ → ℝ × Bool) :
    (stepState st a ξ).genCount ≤ st.genCount + 1 := by
  unfold stepState
  split_ifs
  · exact Nat.le_succ _
  · cases a with
    | gen => exact le_rfl
    | ver i => dsimp only; split_ifs <;> exact Nat.le_succ _
    | halt => exact Nat.le_succ _

lemma stepState_genCount_eq_succ_iff {t : ℕ} (st : State t) (a : Action) (ξ : ℕ → ℝ × Bool) :
    (stepState st a ξ).genCount = st.genCount + 1 ↔
      ¬(st.succeeded || st.halted) ∧ a = Action.gen := by
  unfold stepState
  split_ifs with hstop
  · simp [hstop]
  · cases a with
    | gen => simp [hstop]
    | ver i => dsimp only; split_ifs <;> simp [hstop]
    | halt => simp [hstop]

lemma stepState_verCount_le_succ {t : ℕ} (st : State t) (a : Action) (ξ : ℕ → ℝ × Bool) :
    (stepState st a ξ).verCount ≤ st.verCount + 1 := by
  unfold stepState
  split_ifs
  · exact Nat.le_succ _
  · cases a with
    | gen => exact Nat.le_succ _
    | ver i => dsimp only; split_ifs <;> dsimp only <;> omega
    | halt => exact Nat.le_succ _

lemma stepState_verCount_eq_succ_iff {t : ℕ} (st : State t) (a : Action) (ξ : ℕ → ℝ × Bool) :
    (stepState st a ξ).verCount = st.verCount + 1 ↔
      ¬(st.succeeded || st.halted) ∧ ∃ i ∈ st.pool, a = Action.ver i := by
  unfold stepState
  split_ifs with hstop
  · simp [hstop]
  · cases a with
    | gen => simp [hstop]
    | ver i =>
      dsimp only
      split_ifs with hi
      · simp [hstop, hi]
      · simp [hstop, hi]
    | halt => simp [hstop]

lemma stepState_verCount_succ_of_succeeded_flip {t : ℕ} (st : State t) (a : Action)
    (ξ : ℕ → ℝ × Bool) (h0 : st.succeeded = false) (h1 : (stepState st a ξ).succeeded = true) :
    (stepState st a ξ).verCount = st.verCount + 1 := by
  unfold stepState at h1 ⊢
  split_ifs at h1 ⊢ with hstop
  · simp [h0] at h1
  · cases a with
    | gen => simp at h1
    | ver i =>
      dsimp only at h1 ⊢
      split_ifs at h1 ⊢ with hi
      rfl
    | halt => simp at h1

lemma not_mem_pool_of_lt_genCount_step {t : ℕ} (st : State t) (a : Action) (ξ : ℕ → ℝ × Bool)
    {i : ℕ} (hlt : i < st.genCount) (hnot : i ∉ st.pool) :
    i < (stepState st a ξ).genCount ∧ i ∉ (stepState st a ξ).pool := by
  unfold stepState
  split_ifs with hstop
  · exact ⟨hlt, hnot⟩
  · cases a with
    | gen =>
      dsimp only
      refine ⟨hlt.trans (Nat.lt_succ_self _), ?_⟩
      intro hmem
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · exact lt_irrefl _ hlt
      · exact hnot hmem'
    | ver j =>
      dsimp only
      split_ifs with hj
      · exact ⟨hlt, fun hm => hnot (Finset.mem_of_mem_erase hm)⟩
      · exact ⟨hlt, hnot⟩
    | halt =>
      exact ⟨hlt, hnot⟩

lemma not_mem_pool_of_lt_genCount_mono (π : Policy) (ω : π.Ω) (ξ : ℕ → ℝ × Bool)
    {t₁ t₂ i : ℕ} (hle : t₁ ≤ t₂)
    (hlt : i < (runState π ω ξ t₁).genCount)
    (hnot : i ∉ (runState π ω ξ t₁).pool) :
    i ∉ (runState π ω ξ t₂).pool := by
  have hboth : i < (runState π ω ξ t₂).genCount ∧ i ∉ (runState π ω ξ t₂).pool := by
    induction hle with
    | refl => exact ⟨hlt, hnot⟩
    | step _ ih => exact not_mem_pool_of_lt_genCount_step _ _ _ ih.1 ih.2
  exact hboth.2

-- Section 1: Null-Environment Trace and Verification Schedule

def nullStream : ℕ → ℝ × Bool := fun _ => (0, false)

lemma runState_nullStream_succeeded (π : Policy) (ω : π.Ω) (t : ℕ) :
    (runState π ω nullStream t).succeeded = false := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [runState]
    unfold stepState
    split_ifs with hstop
    · exact ih
    · cases π.choose t ω (runState π ω nullStream t).acts
        (obsScores (runState π ω nullStream t) nullStream)
        (runState π ω nullStream t).obsBits with
      | gen => rfl
      | ver i =>
        dsimp only
        split_ifs <;> rfl
      | halt => rfl

def chosenAct (π : Policy) (ω : π.Ω) (ξ : ℕ → ℝ × Bool) (t : ℕ) : Action :=
  let st := runState π ω ξ t
  π.choose t ω st.acts (obsScores st ξ) st.obsBits

def hasVer (π : Policy) (ω : π.Ω) (k : ℕ) : Prop :=
  ∃ t : ℕ, k + 1 ≤ (runState π ω nullStream t).verCount

def infVer (π : Policy) (ω : π.Ω) : Prop :=
  ∀ k : ℕ, hasVer π ω k

def verStep (π : Policy) (ω : π.Ω) (k : ℕ) : ℕ :=
  if h : hasVer π ω k then Nat.find h - 1 else 0

def verIdx (π : Policy) (ω : π.Ω) (k : ℕ) : ℕ :=
  match chosenAct π ω nullStream (verStep π ω k) with
  | Action.ver i => i
  | _ => 0

def Ngen (π : Policy) (ω : π.Ω) (k : ℕ) : ℕ :=
  if hasVer π ω k then (runState π ω nullStream (verStep π ω k)).genCount else 0

lemma verStep_find_pos {π : Policy} {ω : π.Ω} {k : ℕ} (h : hasVer π ω k) :
    1 ≤ Nat.find h := by
  by_contra hlt
  have h0 : Nat.find h = 0 := by omega
  have hspec := Nat.find_spec h
  rw [h0] at hspec
  simp [runState, initState] at hspec

lemma verStep_succ_eq_find {π : Policy} {ω : π.Ω} {k : ℕ} (h : hasVer π ω k) :
    verStep π ω k + 1 = Nat.find h := by
  unfold verStep
  rw [dif_pos h]
  exact Nat.sub_add_cancel (verStep_find_pos h)

lemma verStep_verCount_eq {π : Policy} {ω : π.Ω} {k : ℕ} (h : hasVer π ω k) :
    (runState π ω nullStream (verStep π ω k)).verCount = k ∧
    (runState π ω nullStream (verStep π ω k + 1)).verCount = k + 1 := by
  have hpos : 1 ≤ Nat.find h := verStep_find_pos h
  have hlt_find : verStep π ω k < Nat.find h := by
    have := verStep_succ_eq_find h; omega
  have hlt : (runState π ω nullStream (verStep π ω k)).verCount < k + 1 :=
    not_le.mp (Nat.find_min h hlt_find)
  have hge : k + 1 ≤ (runState π ω nullStream (verStep π ω k + 1)).verCount := by
    rw [verStep_succ_eq_find h]
    exact Nat.find_spec h
  have hstep : (runState π ω nullStream (verStep π ω k + 1)).verCount ≤
      (runState π ω nullStream (verStep π ω k)).verCount + 1 :=
    stepState_verCount_le_succ _ _ _
  omega

lemma verStep_unique {π : Policy} {ω : π.Ω} {k t : ℕ}
    (h0 : (runState π ω nullStream t).verCount = k)
    (h1 : (runState π ω nullStream (t + 1)).verCount = k + 1) :
    hasVer π ω k ∧ verStep π ω k = t := by
  have h : hasVer π ω k := ⟨t + 1, by omega⟩
  refine ⟨h, ?_⟩
  have hle : Nat.find h ≤ t + 1 := Nat.find_min' h (by omega)
  have hgt : ¬(Nat.find h ≤ t) := by
    intro hmt
    have hmono := runState_verCount_mono π ω nullStream hmt
    dsimp only at hmono
    have hspec := Nat.find_spec h
    omega
  have heq : Nat.find h = t + 1 := by omega
  have hs := verStep_succ_eq_find h
  omega

lemma verStep_action {π : Policy} {ω : π.Ω} {k : ℕ} (h : hasVer π ω k) :
    ¬((runState π ω nullStream (verStep π ω k)).succeeded ||
      (runState π ω nullStream (verStep π ω k)).halted) ∧
    verIdx π ω k ∈ (runState π ω nullStream (verStep π ω k)).pool ∧
    chosenAct π ω nullStream (verStep π ω k) = Action.ver (verIdx π ω k) := by
  have hvc := verStep_verCount_eq h
  have hiff : (stepState (runState π ω nullStream (verStep π ω k))
      (chosenAct π ω nullStream (verStep π ω k)) nullStream).verCount =
      (runState π ω nullStream (verStep π ω k)).verCount + 1 := by
    change (runState π ω nullStream (verStep π ω k + 1)).verCount = _
    omega
  obtain ⟨hstop, i, hi_pool, ha⟩ := (stepState_verCount_eq_succ_iff _ _ _).mp hiff
  have hidx : verIdx π ω k = i := by
    unfold verIdx; rw [ha]
  rw [hidx]
  exact ⟨hstop, hi_pool, ha⟩

lemma verStep_next_state {π : Policy} {ω : π.Ω} {k : ℕ} (h : hasVer π ω k) :
    (runState π ω nullStream (verStep π ω k + 1)).genCount = Ngen π ω k ∧
    (runState π ω nullStream (verStep π ω k + 1)).pool =
      (runState π ω nullStream (verStep π ω k)).pool.erase (verIdx π ω k) := by
  obtain ⟨hstop, hi_pool, ha⟩ := verStep_action h
  have hN : Ngen π ω k = (runState π ω nullStream (verStep π ω k)).genCount := by
    unfold Ngen; rw [if_pos h]
  rw [hN]
  change (stepState (runState π ω nullStream (verStep π ω k))
      (chosenAct π ω nullStream (verStep π ω k)) nullStream).genCount = _ ∧
    (stepState (runState π ω nullStream (verStep π ω k))
      (chosenAct π ω nullStream (verStep π ω k)) nullStream).pool = _
  rw [ha]
  unfold stepState
  rw [if_neg hstop]
  dsimp only
  rw [if_pos hi_pool]
  exact ⟨rfl, rfl⟩

lemma Ngen_ge_succ {π : Policy} {ω : π.Ω} {k : ℕ} (h : hasVer π ω k) :
    k + 1 ≤ Ngen π ω k := by
  have hvc := (verStep_verCount_eq h).2
  have hle := runState_verCount_le_genCount π ω nullStream (verStep π ω k + 1)
  rw [(verStep_next_state h).1] at hle
  omega

lemma hasVer_of_le {π : Policy} {ω : π.Ω} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (h : hasVer π ω k₂) :
    hasVer π ω k₁ := by
  rcases h with ⟨t, ht⟩
  exact ⟨t, by omega⟩

lemma verStep_succ_le_of_lt {π : Policy} {ω : π.Ω} {k₁ k₂ : ℕ}
    (hlt : k₁ < k₂) (h₂ : hasVer π ω k₂) :
    verStep π ω k₁ + 1 ≤ verStep π ω k₂ := by
  have h₁ : hasVer π ω k₁ := hasVer_of_le hlt.le h₂
  by_contra hnot
  have hle : verStep π ω k₂ ≤ verStep π ω k₁ := by omega
  have hmono := runState_verCount_mono π ω nullStream hle
  dsimp only at hmono
  have hvc₁ := (verStep_verCount_eq h₁).1
  have hvc₂ := (verStep_verCount_eq h₂).1
  omega

lemma Ngen_mono_of_infVer {π : Policy} {ω : π.Ω} (hinf : infVer π ω) :
    Monotone (Ngen π ω) := by
  intro k₁ k₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hs : verStep π ω k₁ ≤ verStep π ω k₂ :=
      Nat.le_of_succ_le (verStep_succ_le_of_lt hlt (hinf k₂))
    unfold Ngen
    rw [if_pos (hinf k₁), if_pos (hinf k₂)]
    exact runState_genCount_mono π ω nullStream hs

lemma verIdx_injective_of_infVer {π : Policy} {ω : π.Ω} (hinf : infVer π ω) :
    Function.Injective (verIdx π ω) := by
  intro k₁ k₂ heq
  by_contra hne
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this heq.symm (Ne.symm hne) (by omega)
  have h₁ := hinf k₁
  have h₂ := hinf k₂
  have hs : verStep π ω k₁ + 1 ≤ verStep π ω k₂ := verStep_succ_le_of_lt hlt h₂
  have hi₁_pool : verIdx π ω k₁ ∈ (runState π ω nullStream (verStep π ω k₁)).pool :=
    (verStep_action h₁).2.1
  have hi₁_lt : verIdx π ω k₁ < (runState π ω nullStream (verStep π ω k₁ + 1)).genCount := by
    rw [(verStep_next_state h₁).1]
    have hN : Ngen π ω k₁ = (runState π ω nullStream (verStep π ω k₁)).genCount := by
      unfold Ngen; rw [if_pos h₁]
    rw [hN]
    exact runState_pool_lt π ω nullStream (verStep π ω k₁) hi₁_pool
  have hi₁_not : verIdx π ω k₁ ∉ (runState π ω nullStream (verStep π ω k₁ + 1)).pool := by
    rw [(verStep_next_state h₁).2]
    exact Finset.notMem_erase _ _
  have hnot₂ : verIdx π ω k₁ ∉ (runState π ω nullStream (verStep π ω k₂)).pool :=
    not_mem_pool_of_lt_genCount_mono π ω nullStream hs hi₁_lt hi₁_not
  have hi₂_pool : verIdx π ω k₂ ∈ (runState π ω nullStream (verStep π ω k₂)).pool :=
    (verStep_action h₂).2.1
  rw [← heq] at hi₂_pool
  exact hnot₂ hi₂_pool

lemma measurable_runState_null (π : Policy) (t : ℕ) :
    Measurable (fun ω : π.Ω => runState π ω nullStream t) :=
  (measurable_runState π t).comp (measurable_id.prodMk measurable_const)

lemma measurableSet_hasVer (π : Policy) (k : ℕ) :
    MeasurableSet {ω : π.Ω | hasVer π ω k} := by
  have heq : {ω : π.Ω | hasVer π ω k} =
      ⋃ t : ℕ, {ω : π.Ω | k + 1 ≤ (runState π ω nullStream t).verCount} := by
    ext ω; simp [hasVer]
  rw [heq]
  refine MeasurableSet.iUnion fun t => ?_
  exact ((measurable_of_countable (fun st : State t => st.verCount)).comp
    (measurable_runState_null π t)) MeasurableSet.of_discrete

lemma measurableSet_infVer (π : Policy) :
    MeasurableSet {ω : π.Ω | infVer π ω} := by
  have heq : {ω : π.Ω | infVer π ω} = ⋂ k : ℕ, {ω : π.Ω | hasVer π ω k} := by
    ext ω; simp [infVer]
  rw [heq]
  exact MeasurableSet.iInter (measurableSet_hasVer π)

lemma measurable_Ngen (π : Policy) (k : ℕ) :
    Measurable (fun ω : π.Ω => Ngen π ω k) := by
  refine measurable_to_countable' fun n => ?_
  have hpre : (fun ω : π.Ω => Ngen π ω k) ⁻¹' {n} =
      ({ω : π.Ω | ¬ hasVer π ω k} ∩ {ω : π.Ω | (0 : ℕ) = n}) ∪
      ⋃ s : ℕ, ({ω : π.Ω | (runState π ω nullStream s).verCount = k} ∩
                {ω : π.Ω | (runState π ω nullStream (s + 1)).verCount = k + 1} ∩
                {ω : π.Ω | (runState π ω nullStream s).genCount = n}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hN
      by_cases hv : hasVer π ω k
      · right
        refine ⟨verStep π ω k, ⟨(verStep_verCount_eq hv).1, (verStep_verCount_eq hv).2⟩, ?_⟩
        unfold Ngen at hN
        rwa [if_pos hv] at hN
      · left
        unfold Ngen at hN
        rw [if_neg hv] at hN
        exact ⟨hv, hN⟩
    · rintro (⟨hnv, h0⟩ | ⟨s, ⟨hvc0, hvc1⟩, hgc⟩)
      · unfold Ngen; rw [if_neg hnv]; exact h0
      · obtain ⟨hv, hvs⟩ := verStep_unique hvc0 hvc1
        unfold Ngen
        rw [if_pos hv, hvs]
        exact hgc
  rw [hpre]
  refine ((measurableSet_hasVer π k).compl.inter (MeasurableSet.const _)).union ?_
  refine MeasurableSet.iUnion fun s => ?_
  have hm1 : MeasurableSet {ω : π.Ω | (runState π ω nullStream s).verCount = k} :=
    ((measurable_of_countable (fun st : State s => st.verCount)).comp
      (measurable_runState_null π s)) (MeasurableSet.singleton k)
  have hm2 : MeasurableSet {ω : π.Ω | (runState π ω nullStream (s + 1)).verCount = k + 1} :=
    ((measurable_of_countable (fun st : State (s + 1) => st.verCount)).comp
      (measurable_runState_null π (s + 1))) (MeasurableSet.singleton (k + 1))
  have hm3 : MeasurableSet {ω : π.Ω | (runState π ω nullStream s).genCount = n} :=
    ((measurable_of_countable (fun st : State s => st.genCount)).comp
      (measurable_runState_null π s)) (MeasurableSet.singleton n)
  exact (hm1.inter hm2).inter hm3

-- Section 2: Environment Family E_B(p) and Exact Null Coupling

def envB (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : Env where
  D := Measure.dirac 0
  h := fun _ => p
  probD := inferInstance
  h_mono := monotone_const
  h_mem := fun _ => ⟨hp0.le, hp1.le⟩
  h_pos := by simpa using hp0

lemma tauStar_envB {g v p : ℝ} (hg : 0 < g) (hv : 0 < v) (hp0 : 0 < p) (hp1 : p < 1) :
    tauStar g v hg hv (envB p hp0 hp1) = v * p / (g + v) := by
  symm
  refine tauStar_unique hg hv (envB p hp0 hp1) ?_
  unfold psi envB
  dsimp only
  rw [integral_dirac]
  have hsub : 0 ≤ p - v * p / (g + v) := by
    have hgv : 0 < g + v := by linarith
    have heq : p - v * p / (g + v) = g * p / (g + v) := by field_simp [hgv.ne']; ring
    rw [heq]; positivity
  rw [max_eq_left hsub]
  have hgv : 0 < g + v := by linarith
  field_simp [hgv.ne']
  ring

lemma JStarInf_envB {g v p : ℝ} (hg : 0 < g) (hv : 0 < v) (hp0 : 0 < p) (hp1 : p < 1) :
    JStarInf g v (envB p hp0 hp1) = ENNReal.ofReal ((g + v) / p) := by
  rw [JStarInf_eq hg hv (envB p hp0 hp1), tauStar_envB hg hv hp0 hp1]
  congr 1
  have hgv : 0 < g + v := by linarith
  field_simp [hv.ne', hp0.ne', hgv.ne']

lemma candLaw_envB {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    candLaw (envB p hp0 hp1) = (bernoulli p).map (fun b : Bool => ((0 : ℝ), b)) := by
  have hφ : Measurable (fun b : Bool => ((0 : ℝ), b)) := measurable_const.prodMk measurable_id
  ext s hs
  have h1 : candLaw (envB p hp0 hp1) s =
      ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) x ∂(candLaw (envB p hp0 hp1)) := by
    rw [lintegral_indicator hs, lintegral_one, Measure.restrict_apply_univ]
  rw [h1, lintegral_candLaw (envB p hp0 hp1) (measurable_const.indicator hs)]
  simp only [envB, lintegral_dirac]
  rw [Measure.map_apply hφ hs]
  unfold bernoulli
  simp only [Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (hφ hs), smul_eq_mul]
  by_cases ht : ((0 : ℝ), true) ∈ s <;> by_cases hf : ((0 : ℝ), false) ∈ s <;>
    simp [Set.mem_preimage, ht, hf]

lemma streamLaw_envB {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (bernoulliStream p hp0.le hp1.le).map (fun bs : ℕ → Bool => fun j => ((0 : ℝ), bs j)) =
      streamLaw (envB p hp0 hp1) :=
  streamLaw_eq_map_bernoulliStream (envB p hp0 hp1) hp0.le hp1.le
    (fun b : Bool => ((0 : ℝ), b)) (measurable_const.prodMk measurable_id) (candLaw_envB hp0 hp1)

lemma runState_envB_eq_null_prefix (π : Policy) (ω : π.Ω) (bs : ℕ → Bool) (t : ℕ)
    (hfalse : ∀ k : ℕ, hasVer π ω k → verStep π ω k < t → bs (verIdx π ω k) = false) :
    runState π ω (fun j => ((0 : ℝ), bs j)) t = runState π ω nullStream t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev : runState π ω (fun j => ((0 : ℝ), bs j)) t = runState π ω nullStream t :=
      ih fun k hk hlt => hfalse k hk (hlt.trans (Nat.lt_succ_self t))
    dsimp only [runState]
    rw [hprev]
    set st := runState π ω nullStream t
    have hscores : obsScores st (fun j => ((0 : ℝ), bs j)) = obsScores st nullStream := by
      funext j
      unfold obsScores nullStream
      split_ifs <;> rfl
    rw [hscores]
    set a := π.choose t ω st.acts (obsScores st nullStream) st.obsBits
    unfold stepState
    split_ifs with hstop
    · rfl
    · cases ha : a with
      | gen => rfl
      | ver i =>
        dsimp only
        split_ifs with hi
        · have hvc1 : (runState π ω nullStream (t + 1)).verCount = st.verCount + 1 := by
            change (stepState st a nullStream).verCount = st.verCount + 1
            exact (stepState_verCount_eq_succ_iff st a nullStream).mpr ⟨hstop, i, hi, ha⟩
          obtain ⟨hv, hvs⟩ := verStep_unique (k := st.verCount) (t := t) rfl hvc1
          have hidx : verIdx π ω st.verCount = i := by
            have hact := (verStep_action hv).2.2
            rw [hvs] at hact
            change a = Action.ver (verIdx π ω st.verCount) at hact
            rw [ha] at hact
            injection hact with h
            exact h.symm
          have hbsi : bs i = false := by
            rw [← hidx]
            exact hfalse st.verCount hv (by rw [hvs]; exact Nat.lt_succ_self t)
          simp [nullStream, hbsi]
        · rfl
      | halt => rfl

lemma lintegral_envB_of_not_infVer {g v p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (π : Policy) (ω : π.Ω) (hnot : ¬ infVer π ω) :
    ∫⁻ ξ, totalCost g v π ω ξ ∂(streamLaw (envB p hp0 hp1)) = ⊤ := by
  have hK : ∃ K : ℕ, ¬ hasVer π ω K := by
    unfold infVer at hnot
    push_neg at hnot
    exact hnot
  rcases hK with ⟨K, hnoK⟩
  let S : Finset ℕ := (Finset.range K).image (verIdx π ω)
  let Ebad : Set (ℕ → Bool) := (S : Set ℕ).pi (fun _ => {false})
  have hEbad_m : MeasurableSet Ebad :=
    MeasurableSet.pi S.countable_toSet fun _ _ => MeasurableSet.singleton false
  have hEbad_pos : bernoulliStream p hp0.le hp1.le Ebad ≠ 0 := by
    unfold Ebad bernoulliStream
    rw [@Measure.infinitePi_pi ℕ (fun _ => Bool) _ (fun _ => bernoulli p)
      (fun _ => isProbabilityMeasure_bernoulli hp0.le hp1.le) _ _
      (fun _ _ => MeasurableSet.singleton false)]
    simp only [bernoulli_singleton_false, Finset.prod_const]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp1)).ne'
  have hmap_m : Measurable (fun bs : ℕ → Bool => fun j => ((0 : ℝ), bs j)) :=
    measurable_pi_lambda _ fun j => measurable_const.prodMk (measurable_pi_apply j)
  have htot_m : Measurable (fun ξ : ℕ → ℝ × Bool => totalCost g v π ω ξ) :=
    (measurable_totalCost g v π).comp (measurable_const.prodMk measurable_id)
  rw [← streamLaw_envB hp0 hp1, lintegral_map htot_m hmap_m]
  have htop : ∀ bs ∈ Ebad, totalCost g v π ω (fun j => ((0 : ℝ), bs j)) = ⊤ := by
    intro bs hbs
    have hall : ∀ t : ℕ, runState π ω (fun j => ((0 : ℝ), bs j)) t = runState π ω nullStream t := by
      intro t
      refine runState_envB_eq_null_prefix π ω bs t fun k hk _ => ?_
      have hk_lt : k < K := by
        by_contra hge
        exact hnoK (hasVer_of_le (by omega) hk)
      have hmem : verIdx π ω k ∈ S := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk_lt)
      exact hbs (verIdx π ω k) hmem
    have hns : ¬ succeededEver π ω (fun j => ((0 : ℝ), bs j)) := by
      rintro ⟨t, ht⟩
      rw [hall t, runState_nullStream_succeeded] at ht
      exact Bool.false_ne_true ht
    unfold totalCost
    rw [if_neg hns]
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞)
      = ⊤ * bernoulliStream p hp0.le hp1.le Ebad := (ENNReal.top_mul hEbad_pos).symm
    _ = ∫⁻ bs, Ebad.indicator (fun _ => (⊤ : ℝ≥0∞)) bs ∂(bernoulliStream p hp0.le hp1.le) := by
          rw [lintegral_indicator hEbad_m, lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ∫⁻ bs, totalCost g v π ω (fun j => ((0 : ℝ), bs j)) ∂(bernoulliStream p hp0.le hp1.le) := by
          refine lintegral_mono fun bs => ?_
          by_cases h : bs ∈ Ebad
          · rw [Set.indicator_of_mem h, htop bs h]
          · rw [Set.indicator_of_notMem h]; exact zero_le _

lemma ae_infVer_of_expectedCost_envB_lt_top {g v p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (π : Policy) (hfin : expectedCost g v (envB p hp0 hp1) π < ⊤) :
    ∀ᵐ ω ∂π.μ, infVer π ω := by
  rw [ae_iff]
  by_contra hne
  have hpos : 0 < π.μ {ω : π.Ω | ¬ infVer π ω} := pos_iff_ne_zero.mpr hne
  have hmeas_bad : MeasurableSet {ω : π.Ω | ¬ infVer π ω} := (measurableSet_infVer π).compl
  have htop : expectedCost g v (envB p hp0 hp1) π = ⊤ := by
    unfold expectedCost jointLaw
    rw [lintegral_prod (f := fun q : π.Ω × (ℕ → ℝ × Bool) => totalCost g v π q.1 q.2)
      (measurable_totalCost g v π).aemeasurable]
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞)
        = ⊤ * π.μ {ω : π.Ω | ¬ infVer π ω} := (ENNReal.top_mul hpos.ne').symm
      _ = ∫⁻ ω, {ω : π.Ω | ¬ infVer π ω}.indicator (fun _ => (⊤ : ℝ≥0∞)) ω ∂π.μ := by
            rw [lintegral_indicator hmeas_bad, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ ω, (∫⁻ ξ, totalCost g v π ω ξ ∂(streamLaw (envB p hp0 hp1))) ∂π.μ := by
            refine lintegral_mono fun ω => ?_
            by_cases h : ¬ infVer π ω
            · rw [Set.indicator_of_mem h, lintegral_envB_of_not_infVer hp0 hp1 π ω h]
            · rw [Set.indicator_of_notMem h]; exact zero_le _
  rw [htop] at hfin
  exact lt_irrefl ⊤ hfin

lemma lintegral_envB_of_infVer {g v p : ℝ} (hg : 0 < g) (hv : 0 < v) (hp0 : 0 < p) (hp1 : p < 1)
    (π : Policy) (ω : π.Ω) (hinf : infVer π ω) :
    ∑' k : ℕ, ENNReal.ofReal p * ENNReal.ofReal (1 - p) ^ k *
        ENNReal.ofReal (g * (Ngen π ω k : ℝ) + v * ((k : ℝ) + 1)) ≤
      ∫⁻ ξ, totalCost g v π ω ξ ∂(streamLaw (envB p hp0 hp1)) := by
  let idx : ℕ → ℕ := verIdx π ω
  have hinj : Function.Injective idx := verIdx_injective_of_infVer hinf
  let E : ℕ → Set (ℕ → Bool) := fun k =>
    {bs : ℕ → Bool | (∀ j < k, bs (idx j) = false) ∧ bs (idx k) = true}
  have hE_eq_pi : ∀ k : ℕ,
      E k = (((Finset.range (k + 1)).image idx : Finset ℕ) : Set ℕ).pi
        (fun i => if i = idx k then {true} else {false}) := by
    intro k
    ext bs
    simp only [E, Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨hprev, hcur⟩ i ⟨j, hj, rfl⟩
      by_cases hjk : j = k
      · subst hjk; simp [hcur]
      · have hne : idx j ≠ idx k := fun h => hjk (hinj h)
        rw [if_neg hne]
        exact hprev j (by omega)
    · intro h
      refine ⟨fun j hj => ?_, ?_⟩
      · have hmem : ∃ x < k + 1, idx x = idx j := ⟨j, by omega, rfl⟩
        have h1 := h (idx j) hmem
        have hne : idx j ≠ idx k := fun heq => (Nat.ne_of_lt hj) (hinj heq)
        rwa [if_neg hne] at h1
      · have hmem : ∃ x < k + 1, idx x = idx k := ⟨k, Nat.lt_succ_self k, rfl⟩
        have h1 := h (idx k) hmem
        rwa [if_pos rfl] at h1
  have hEm : ∀ k : ℕ, MeasurableSet (E k) := by
    intro k
    rw [hE_eq_pi k]
    exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => by
      split_ifs <;> exact MeasurableSet.singleton _
  have hdisj : Pairwise fun k₁ k₂ => Disjoint (E k₁) (E k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro bs h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := h2.1 k₁ hlt
      rw [h1.2] at this
      exact Bool.noConfusion this
    · have := h1.1 k₂ hgt
      rw [h2.2] at this
      exact Bool.noConfusion this
  have hmeas_E : ∀ k : ℕ,
      bernoulliStream p hp0.le hp1.le (E k) = ENNReal.ofReal p * ENNReal.ofReal (1 - p) ^ k := by
    intro k
    rw [hE_eq_pi k]
    unfold bernoulliStream
    rw [@Measure.infinitePi_pi ℕ (fun _ => Bool) _ (fun _ => bernoulli p)
      (fun _ => isProbabilityMeasure_bernoulli hp0.le hp1.le) _ _
      (fun _ _ => by split_ifs <;> exact MeasurableSet.singleton _)]
    rw [Finset.prod_image (fun x _ y _ h => hinj h), Finset.prod_range_succ]
    have hprod_prev : ∏ j ∈ Finset.range k,
        bernoulli p (if idx j = idx k then {true} else {false}) =
        ENNReal.ofReal (1 - p) ^ k := by
      calc ∏ j ∈ Finset.range k, bernoulli p (if idx j = idx k then {true} else {false})
          = ∏ _ ∈ Finset.range k, ENNReal.ofReal (1 - p) := by
              refine Finset.prod_congr rfl fun j hj => ?_
              have hjlt : j < k := Finset.mem_range.mp hj
              have hne : idx j ≠ idx k := fun h => (Nat.ne_of_lt hjlt) (hinj h)
              rw [if_neg hne, bernoulli_singleton_false]
        _ = ENNReal.ofReal (1 - p) ^ k := by simp
    rw [hprod_prev, if_pos rfl, bernoulli_singleton_true, mul_comm]
  have hcost_on_E : ∀ k : ℕ, ∀ bs ∈ E k,
      ENNReal.ofReal (g * (Ngen π ω k : ℝ) + v * ((k : ℝ) + 1)) ≤
        totalCost g v π ω (fun j => ((0 : ℝ), bs j)) := by
    intro k bs hbs
    set s := verStep π ω k
    have hprefix : runState π ω (fun j => ((0 : ℝ), bs j)) s = runState π ω nullStream s := by
      refine runState_envB_eq_null_prefix π ω bs s fun j hj hlt => ?_
      have hjk : j < k := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
        · exact lt_irrefl _ hlt
        · have hs_le := verStep_succ_le_of_lt hgt (hinf j)
          omega
      exact hbs.1 j hjk
    have hnext : (runState π ω (fun j => ((0 : ℝ), bs j)) (s + 1)).succeeded = true ∧
        (runState π ω (fun j => ((0 : ℝ), bs j)) (s + 1)).genCount = Ngen π ω k ∧
        (runState π ω (fun j => ((0 : ℝ), bs j)) (s + 1)).verCount = k + 1 := by
      dsimp only [runState]
      rw [hprefix]
      set st := runState π ω nullStream s
      have hscores : obsScores st (fun j => ((0 : ℝ), bs j)) = obsScores st nullStream := by
        funext j; unfold obsScores nullStream; split_ifs <;> rfl
      rw [hscores]
      obtain ⟨hstop, hi_pool, ha⟩ := verStep_action (hinf k)
      change (stepState st (chosenAct π ω nullStream s) (fun j => ((0 : ℝ), bs j))).succeeded = true ∧
        (stepState st (chosenAct π ω nullStream s) (fun j => ((0 : ℝ), bs j))).genCount = Ngen π ω k ∧
        (stepState st (chosenAct π ω nullStream s) (fun j => ((0 : ℝ), bs j))).verCount = k + 1
      rw [ha]
      unfold stepState
      rw [if_neg hstop]
      dsimp only
      rw [if_pos hi_pool]
      have hN : Ngen π ω k = st.genCount := by unfold Ngen; rw [if_pos (hinf k)]
      have hvc : st.verCount = k := (verStep_verCount_eq (hinf k)).1
      dsimp only
      refine ⟨hbs.2, hN.symm, by omega⟩
    rw [totalCost_eq_of_succeededAt hg.le hv.le π ω _ hnext.1]
    unfold cumCost
    rw [hnext.2.1, hnext.2.2]
    push_cast
    exact le_rfl
  have hmap_m : Measurable (fun bs : ℕ → Bool => fun j => ((0 : ℝ), bs j)) :=
    measurable_pi_lambda _ fun j => measurable_const.prodMk (measurable_pi_apply j)
  have htot_m : Measurable (fun ξ : ℕ → ℝ × Bool => totalCost g v π ω ξ) :=
    (measurable_totalCost g v π).comp (measurable_const.prodMk measurable_id)
  rw [← streamLaw_envB hp0 hp1, lintegral_map htot_m hmap_m]
  have hge := lintegral_ge_tsum_disjoint (bernoulliStream p hp0.le hp1.le) hEm hdisj hcost_on_E
  simpa only [hmeas_E] using hge

lemma expectedCost_envB_ge {g v p : ℝ} (hg : 0 < g) (hv : 0 < v) (hp0 : 0 < p) (hp1 : p < 1)
    (π : Policy) (hae : ∀ᵐ ω ∂π.μ, infVer π ω) :
    ENNReal.ofReal (v / p) +
      ENNReal.ofReal (g * p) *
        ∑' k : ℕ, ENNReal.ofReal (1 - p) ^ k * (∫⁻ ω, (Ngen π ω k : ℝ≥0∞) ∂π.μ) ≤
      expectedCost g v (envB p hp0 hp1) π := by
  have hstep1 :
      ∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal p * ENNReal.ofReal (1 - p) ^ k *
          ENNReal.ofReal (g * (Ngen π ω k : ℝ) + v * ((k : ℝ) + 1))) ∂π.μ ≤
        expectedCost g v (envB p hp0 hp1) π := by
    unfold expectedCost jointLaw
    rw [lintegral_prod (f := fun q : π.Ω × (ℕ → ℝ × Bool) => totalCost g v π q.1 q.2)
      (measurable_totalCost g v π).aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with ω hinf
    exact lintegral_envB_of_infVer hg hv hp0 hp1 π ω hinf
  have hterm_meas : ∀ k : ℕ, Measurable (fun ω : π.Ω =>
      ENNReal.ofReal p * ENNReal.ofReal (1 - p) ^ k *
        ENNReal.ofReal (g * (Ngen π ω k : ℝ) + v * ((k : ℝ) + 1))) := by
    intro k
    refine measurable_const.mul (ENNReal.measurable_ofReal.comp ?_)
    exact (measurable_const.mul (measurable_from_top.comp (measurable_Ngen π k))).add measurable_const
  rw [lintegral_tsum (fun k => (hterm_meas k).aemeasurable)] at hstep1
  have hsplit : ∀ k : ℕ,
      ∫⁻ ω, ENNReal.ofReal p * ENNReal.ofReal (1 - p) ^ k *
          ENNReal.ofReal (g * (Ngen π ω k : ℝ) + v * ((k : ℝ) + 1)) ∂π.μ =
      ENNReal.ofReal (g * p) * (ENNReal.ofReal (1 - p) ^ k * ∫⁻ ω, (Ngen π ω k : ℝ≥0∞) ∂π.μ) +
      ENNReal.ofReal v * (ENNReal.ofReal p * ENNReal.ofReal (1 - p) ^ k *
          ENNReal.ofReal ((k : ℝ) + 1)) := by
    intro k
    have hpt : (fun ω : π.Ω =>
        ENNReal.ofReal p * ENNReal.ofReal (1 - p) ^ k *
          ENNReal.ofReal (g * (Ngen π ω k : ℝ) + v * ((k : ℝ) + 1))) =
        (fun ω : π.Ω =>
          (ENNReal.ofReal (g * p) * ENNReal.ofReal (1 - p) ^ k) * (Ngen π ω k : ℝ≥0∞) +
          ENNReal.ofReal v * (ENNReal.ofReal p * ENNReal.ofReal (1 - p) ^ k *
            ENNReal.ofReal ((k : ℝ) + 1))) := by
      funext ω
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul hg.le, ENNReal.ofReal_mul hv.le,
          ENNReal.ofReal_natCast, ENNReal.ofReal_mul hg.le]
      ring
    have hN_m : Measurable (fun ω : π.Ω => (Ngen π ω k : ℝ≥0∞)) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp (measurable_Ngen π k)
    rw [hpt, lintegral_add_right _ measurable_const, lintegral_const_mul _ hN_m,
        lintegral_const, measure_univ, mul_one, mul_assoc]
  simp_rw [hsplit] at hstep1
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
      ennreal_tsum_succ_mul_pow hp0 hp1.le,
      ← ENNReal.ofReal_mul hv.le, add_comm] at hstep1
  have hvdiv : v * (1 / p) = v / p := by ring
  rwa [hvdiv] at hstep1

-- Section 3: Environment Family E_C(q) and Exact Null Coupling

def envC (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : Env where
  D := ENNReal.ofReal (1 - q) • Measure.dirac 0 + ENNReal.ofReal q • Measure.dirac 1
  h := fun r => if 1 ≤ r then 1 else 0
  probD := by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hq1.le) hq0.le]
    norm_num
  h_mono := by
    intro x y hle
    dsimp only
    split_ifs <;> linarith
  h_mem := by
    intro r
    split_ifs <;> constructor <;> norm_num
  h_pos := by
    have hfm : Measurable (fun r : ℝ => if 1 ≤ r then (1 : ℝ) else 0) :=
      Measurable.ite measurableSet_Ici measurable_const measurable_const
    have hint : ∀ (c : ℝ) (x : ℝ),
        Integrable (fun r : ℝ => if 1 ≤ r then (1 : ℝ) else 0)
          (ENNReal.ofReal c • Measure.dirac x) := by
      intro c x
      haveI : IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac x) := by
        constructor
        simp
      exact Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun r => by
        rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    rw [integral_add_measure (hint (1 - q) 0) (hint q 1),
        integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
    simp only [show ¬((1 : ℝ) ≤ 0) by norm_num, le_refl, ↓reduceIte, smul_eq_mul, mul_zero,
      mul_one, zero_add, ENNReal.toReal_ofReal hq0.le]
    exact hq0

lemma tauStar_envC {g v q : ℝ} (hg : 0 < g) (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    tauStar g v hg hv (envC q hq0 hq1) = v * q / (g + v * q) := by
  symm
  refine tauStar_unique hg hv (envC q hq0 hq1) ?_
  unfold psi envC
  dsimp only
  set τ : ℝ := v * q / (g + v * q)
  have hgvq : 0 < g + v * q := by positivity
  have hτ0 : 0 < τ := div_pos (mul_pos hv hq0) hgvq
  have hτ1 : τ < 1 := (div_lt_one hgvq).mpr (by linarith)
  have hfm : Measurable (fun r : ℝ => max ((if 1 ≤ r then (1 : ℝ) else 0) - τ) 0) :=
    ((Measurable.ite measurableSet_Ici measurable_const measurable_const).sub
      measurable_const).max measurable_const
  have hint : ∀ (c x : ℝ),
      Integrable (fun r : ℝ => max ((if 1 ≤ r then (1 : ℝ) else 0) - τ) 0)
        (ENNReal.ofReal c • Measure.dirac x) := by
    intro c x
    haveI : IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac x) := by
      constructor
      simp
    exact Integrable.of_bound hfm.aestronglyMeasurable 2 (ae_of_all _ fun r => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      split_ifs <;> exact max_le (by linarith) (by norm_num))
  rw [integral_add_measure (hint (1 - q) 0) (hint q 1),
      integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
  simp only [show ¬((1 : ℝ) ≤ 0) by norm_num, le_refl, ↓reduceIte, zero_sub,
    max_eq_right (neg_nonpos.mpr hτ0.le), max_eq_left (sub_nonneg.mpr hτ1.le),
    smul_eq_mul, mul_zero, zero_add, ENNReal.toReal_ofReal hq0.le]
  dsimp only [τ]
  field_simp [hgvq.ne']
  ring

lemma JStarInf_envC {g v q : ℝ} (hg : 0 < g) (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    JStarInf g v (envC q hq0 hq1) = ENNReal.ofReal (g / q + v) := by
  rw [JStarInf_eq hg hv (envC q hq0 hq1), tauStar_envC hg hv hq0 hq1]
  congr 1
  have hgvq : 0 < g + v * q := by positivity
  field_simp [hv.ne', hq0.ne', hgvq.ne']

def pairOfBool (b : Bool) : ℝ × Bool :=
  if b then (1, true) else (0, false)

lemma measurable_pairOfBool : Measurable pairOfBool :=
  measurable_of_countable pairOfBool

lemma candLaw_envC {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    candLaw (envC q hq0 hq1) = (bernoulli q).map pairOfBool := by
  ext s hs
  have h1 : candLaw (envC q hq0 hq1) s =
      ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) x ∂(candLaw (envC q hq0 hq1)) := by
    rw [lintegral_indicator hs, lintegral_one, Measure.restrict_apply_univ]
  rw [h1, lintegral_candLaw (envC q hq0 hq1) (measurable_const.indicator hs)]
  simp only [envC, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
  simp only [show ¬((1 : ℝ) ≤ 0) by norm_num, le_refl, ↓reduceIte, sub_zero, sub_self,
    ENNReal.ofReal_zero, ENNReal.ofReal_one, zero_mul, one_mul, zero_add, add_zero, smul_eq_mul]
  rw [Measure.map_apply measurable_pairOfBool hs]
  unfold bernoulli
  simp only [Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (measurable_pairOfBool hs), smul_eq_mul]
  by_cases ht : ((1 : ℝ), true) ∈ s <;> by_cases hf : ((0 : ℝ), false) ∈ s <;>
    simp [Set.mem_preimage, pairOfBool, ht, hf, add_comm]

lemma streamLaw_envC {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (bernoulliStream q hq0.le hq1.le).map (fun bs : ℕ → Bool => fun j => pairOfBool (bs j)) =
      streamLaw (envC q hq0 hq1) :=
  streamLaw_eq_map_bernoulliStream (envC q hq0 hq1) hq0.le hq1.le
    pairOfBool measurable_pairOfBool (candLaw_envC hq0 hq1)

lemma verCount_gt_of_succeeded_after {π : Policy} {ω : π.Ω} {ξ : ℕ → ℝ × Bool}
    {s T : ℕ} (hs : (runState π ω ξ s).succeeded = false)
    (hT : (runState π ω ξ T).succeeded = true) :
    (runState π ω ξ s).verCount + 1 ≤ (runState π ω ξ T).verCount := by
  have hlt : s < T := by
    by_contra hle
    have htrue := runState_succeeded_mono π ω ξ (not_lt.mp hle) hT
    rw [hs] at htrue
    exact Bool.false_ne_true htrue
  have hex : ∃ r : ℕ, s ≤ r ∧ r < T ∧
      (runState π ω ξ r).succeeded = false ∧ (runState π ω ξ (r + 1)).succeeded = true := by
    have hP : ∃ n : ℕ, (runState π ω ξ (s + n)).succeeded = true :=
      ⟨T - s, by rwa [Nat.add_sub_cancel' hlt.le]⟩
    set n := Nat.find hP
    have hn_pos : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      have hspec : (runState π ω ξ (s + n)).succeeded = true := Nat.find_spec hP
      rw [hn0, add_zero, hs] at hspec
      exact Bool.false_ne_true hspec
    have hn_le : n ≤ T - s := Nat.find_min' hP (by rwa [Nat.add_sub_cancel' hlt.le])
    refine ⟨s + (n - 1), Nat.le_add_right _ _, by omega, ?_, ?_⟩
    · have hmin := Nat.find_min hP (show n - 1 < n by omega)
      cases hval : (runState π ω ξ (s + (n - 1))).succeeded
      · rfl
      · exact absurd hval hmin
    · have heq : s + (n - 1) + 1 = s + n := by omega
      rw [heq]
      exact Nat.find_spec hP
  rcases hex with ⟨r, hsr, hrT, hr0, hr1⟩
  have hstep : (runState π ω ξ (r + 1)).verCount = (runState π ω ξ r).verCount + 1 :=
    stepState_verCount_succ_of_succeeded_flip _ _ _ hr0 hr1
  have h1 : (runState π ω ξ s).verCount ≤ (runState π ω ξ r).verCount :=
    runState_verCount_mono π ω ξ hsr
  have h2 : (runState π ω ξ (r + 1)).verCount ≤ (runState π ω ξ T).verCount :=
    runState_verCount_mono π ω ξ (by omega)
  omega

lemma lintegral_envC_of_infVer {g v q : ℝ} (hg : 0 < g) (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1)
    (π : Policy) (ω : π.Ω) (hinf : infVer π ω) :
    ENNReal.ofReal (g / q + v) +
      ENNReal.ofReal v * ∑' k : ℕ, ENNReal.ofReal ((1 - q) ^ Ngen π ω k) ≤
      ∫⁻ ξ, totalCost g v π ω ξ ∂(streamLaw (envC q hq0 hq1)) := by
  let F : ℕ → Set (ℕ → Bool) := fun m =>
    {bs : ℕ → Bool | (∀ j < m, bs j = false) ∧ bs m = true}
  have hF_eq_pi : ∀ m : ℕ,
      F m = ((Finset.range (m + 1) : Finset ℕ) : Set ℕ).pi
        (fun j => if j = m then {true} else {false}) := by
    intro m
    ext bs
    simp only [F, Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨hprev, hcur⟩ j hj
      by_cases hjm : j = m
      · subst hjm; simp [hcur]
      · rw [if_neg hjm]; exact hprev j (by omega)
    · intro h
      refine ⟨fun j hj => ?_, ?_⟩
      · have h1 := h j (by omega)
        rwa [if_neg (Nat.ne_of_lt hj)] at h1
      · have h1 := h m (Nat.lt_succ_self m)
        rwa [if_pos rfl] at h1
  have hFm : ∀ m : ℕ, MeasurableSet (F m) := by
    intro m
    rw [hF_eq_pi m]
    exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => by
      split_ifs <;> exact MeasurableSet.singleton _
  have hdisj : Pairwise fun m₁ m₂ => Disjoint (F m₁) (F m₂) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro bs h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := h2.1 m₁ hlt; rw [h1.2] at this; exact Bool.noConfusion this
    · have := h1.1 m₂ hgt; rw [h2.2] at this; exact Bool.noConfusion this
  have hmeas_F : ∀ m : ℕ,
      bernoulliStream q hq0.le hq1.le (F m) = ENNReal.ofReal q * ENNReal.ofReal (1 - q) ^ m := by
    intro m
    rw [hF_eq_pi m]
    unfold bernoulliStream
    rw [@Measure.infinitePi_pi ℕ (fun _ => Bool) _ (fun _ => bernoulli q)
      (fun _ => isProbabilityMeasure_bernoulli hq0.le hq1.le) _ _
      (fun _ _ => by split_ifs <;> exact MeasurableSet.singleton _),
        Finset.prod_range_succ]
    have hprev : ∏ j ∈ Finset.range m, bernoulli q (if j = m then {true} else {false}) =
        ENNReal.ofReal (1 - q) ^ m := by
      calc ∏ j ∈ Finset.range m, bernoulli q (if j = m then {true} else {false})
          = ∏ _ ∈ Finset.range m, ENNReal.ofReal (1 - q) :=
              Finset.prod_congr rfl fun j hj => by
                rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hj)), bernoulli_singleton_false]
        _ = ENNReal.ofReal (1 - q) ^ m := by simp
    rw [hprev, if_pos rfl, bernoulli_singleton_true, mul_comm]
  let cF : ℕ → ℝ≥0∞ := fun m =>
    ENNReal.ofReal (g * ((m : ℝ) + 1) + v) +
      ENNReal.ofReal v * ∑' k : ℕ, (if Ngen π ω k ≤ m then (1 : ℝ≥0∞) else 0)
  have hcost_on_F : ∀ m : ℕ, ∀ bs ∈ F m,
      cF m ≤ totalCost g v π ω (fun j => pairOfBool (bs j)) := by
    intro m bs hbs
    set ξC : ℕ → ℝ × Bool := fun j => pairOfBool (bs j)
    have hagree : ∀ j < m, nullStream j = ξC j := by
      intro j hj
      simp [nullStream, ξC, pairOfBool, hbs.1 j hj]
    have hexGen : ∃ t : ℕ, m + 1 ≤ (runState π ω nullStream t).genCount := by
      refine ⟨verStep π ω m, ?_⟩
      have hge := Ngen_ge_succ (hinf m)
      unfold Ngen at hge
      rwa [if_pos (hinf m)] at hge
    set tStar := Nat.find hexGen
    have htStar_pos : 1 ≤ tStar := by
      by_contra h0
      have hzero : tStar = 0 := by omega
      have hspec := Nat.find_spec hexGen
      change m + 1 ≤ (runState π ω nullStream tStar).genCount at hspec
      rw [hzero] at hspec
      simp [runState, initState] at hspec
    set s := tStar - 1
    have hs_succ : s + 1 = tStar := Nat.sub_add_cancel htStar_pos
    have hgc_s : (runState π ω nullStream s).genCount = m := by
      have hlt : (runState π ω nullStream s).genCount < m + 1 :=
        not_le.mp (Nat.find_min hexGen (by omega))
      have hge : m + 1 ≤ (runState π ω nullStream (s + 1)).genCount := by
        rw [hs_succ]; exact Nat.find_spec hexGen
      have hstep := stepState_genCount_le_succ (runState π ω nullStream s)
        (chosenAct π ω nullStream s) nullStream
      change (runState π ω nullStream (s + 1)).genCount ≤ _ at hstep
      omega
    have hgc_s1 : (runState π ω nullStream (s + 1)).genCount = m + 1 := by
      have hge : m + 1 ≤ (runState π ω nullStream (s + 1)).genCount := by
        rw [hs_succ]; exact Nat.find_spec hexGen
      have hstep := stepState_genCount_le_succ (runState π ω nullStream s)
        (chosenAct π ω nullStream s) nullStream
      change (runState π ω nullStream (s + 1)).genCount ≤ _ at hstep
      omega
    have heq_s : runState π ω nullStream s = runState π ω ξC s :=
      runState_eq_of_genCount_le π ω (n := m) (by omega) hagree
    have heq_s1 : runState π ω ξC (s + 1) = runState π ω nullStream (s + 1) := by
      have hact_gen : ¬((runState π ω nullStream s).succeeded ||
          (runState π ω nullStream s).halted) ∧
          chosenAct π ω nullStream s = Action.gen := by
        have hstep : (stepState (runState π ω nullStream s)
            (chosenAct π ω nullStream s) nullStream).genCount =
            (runState π ω nullStream s).genCount + 1 := by
          change (runState π ω nullStream (s + 1)).genCount = _
          omega
        exact (stepState_genCount_eq_succ_iff _ _ _).mp hstep
      dsimp only [runState]
      rw [← heq_s]
      set st := runState π ω nullStream s
      have hscores : obsScores st ξC = obsScores st nullStream := by
        funext j
        unfold obsScores
        split_ifs with hj
        · rw [← hagree j.1 (by omega)]
        · rfl
      rw [hscores]
      change stepState st (chosenAct π ω nullStream s) ξC =
        stepState st (chosenAct π ω nullStream s) nullStream
      rw [hact_gen.2]
      unfold stepState
      rw [if_neg hact_gen.1]
    set V := (runState π ω nullStream (s + 1)).verCount
    have hsum_le_V :
        (∑' k : ℕ, (if Ngen π ω k ≤ m then (1 : ℝ≥0∞) else 0)) ≤ (V : ℝ≥0∞) := by
      have hvanish : ∀ k ∉ Finset.range V,
          (if Ngen π ω k ≤ m then (1 : ℝ≥0∞) else 0) = 0 := by
        intro k hk
        rw [Finset.mem_range, not_lt] at hk
        rw [if_neg]
        intro hNle
        have hvs_lt : verStep π ω k < s + 1 := by
          by_contra hge
          have hmono : (runState π ω nullStream (s + 1)).genCount ≤
              (runState π ω nullStream (verStep π ω k)).genCount :=
            runState_genCount_mono π ω nullStream (not_lt.mp hge)
          have hN : Ngen π ω k = (runState π ω nullStream (verStep π ω k)).genCount := by
            unfold Ngen; rw [if_pos (hinf k)]
          omega
        have hvc_le : (runState π ω nullStream (verStep π ω k + 1)).verCount ≤
            (runState π ω nullStream (s + 1)).verCount :=
          runState_verCount_mono π ω nullStream (by omega)
        have hvc_k := (verStep_verCount_eq (hinf k)).2
        omega
      rw [tsum_eq_sum hvanish]
      calc ∑ k ∈ Finset.range V, (if Ngen π ω k ≤ m then (1 : ℝ≥0∞) else 0)
          ≤ ∑ _ ∈ Finset.range V, (1 : ℝ≥0∞) :=
              Finset.sum_le_sum fun k _ => by split_ifs <;> simp
        _ = (V : ℝ≥0∞) := by simp
    by_cases hsuc : succeededEver π ω ξC
    · rcases hsuc with ⟨T, hT⟩
      have hs_false : (runState π ω ξC (s + 1)).succeeded = false := by
        rw [heq_s1]; exact runState_nullStream_succeeded π ω (s + 1)
      have hs1_lt_T : s + 1 < T := by
        by_contra hle
        have htrue := runState_succeeded_mono π ω ξC (not_lt.mp hle) hT
        rw [hs_false] at htrue
        exact Bool.false_ne_true htrue
      have hgen_T : m + 1 ≤ (runState π ω ξC T).genCount := by
        have hmono : (runState π ω ξC (s + 1)).genCount ≤ (runState π ω ξC T).genCount :=
          runState_genCount_mono π ω ξC hs1_lt_T.le
        rw [heq_s1, hgc_s1] at hmono
        exact hmono
      have hver_T : V + 1 ≤ (runState π ω ξC T).verCount := by
        have h := verCount_gt_of_succeeded_after hs_false hT
        rwa [heq_s1] at h
      calc cF m
          ≤ ENNReal.ofReal (g * ((m : ℝ) + 1) + v) + ENNReal.ofReal v * (V : ℝ≥0∞) :=
              add_le_add_left (mul_le_mul_left' hsum_le_V _) _
        _ = ENNReal.ofReal (g * ((m : ℝ) + 1) + v * ((V : ℝ) + 1)) := by
              rw [← ENNReal.ofReal_natCast V, ← ENNReal.ofReal_mul hv.le,
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
        _ ≤ ENNReal.ofReal (cumCost g v π ω ξC T) := by
              refine ENNReal.ofReal_le_ofReal ?_
              unfold cumCost
              have hgT : ((m : ℝ) + 1) ≤ ((runState π ω ξC T).genCount : ℝ) := by exact_mod_cast hgen_T
              have hvT : ((V : ℝ) + 1) ≤ ((runState π ω ξC T).verCount : ℝ) := by exact_mod_cast hver_T
              nlinarith
        _ ≤ totalCost g v π ω ξC := cumCost_le_totalCost g v π ω ξC T
    · unfold totalCost
      rw [if_neg hsuc]
      exact le_top
  have hmap_m : Measurable (fun bs : ℕ → Bool => fun j => pairOfBool (bs j)) :=
    measurable_pi_lambda _ fun j => measurable_pairOfBool.comp (measurable_pi_apply j)
  have htot_m : Measurable (fun ξ : ℕ → ℝ × Bool => totalCost g v π ω ξ) :=
    (measurable_totalCost g v π).comp (measurable_const.prodMk measurable_id)
  rw [← streamLaw_envC hq0 hq1, lintegral_map htot_m hmap_m]
  have hge := lintegral_ge_tsum_disjoint (bernoulliStream q hq0.le hq1.le) hFm hdisj hcost_on_F
  refine le_trans ?_ hge
  simp_rw [hmeas_F, cF]
  have hsplit : ∀ m : ℕ,
      ENNReal.ofReal q * ENNReal.ofReal (1 - q) ^ m *
        (ENNReal.ofReal (g * ((m : ℝ) + 1) + v) +
          ENNReal.ofReal v * ∑' k : ℕ, (if Ngen π ω k ≤ m then (1 : ℝ≥0∞) else 0)) =
      (ENNReal.ofReal g * (ENNReal.ofReal q * ENNReal.ofReal (1 - q) ^ m *
          ENNReal.ofReal ((m : ℝ) + 1)) +
        ENNReal.ofReal v * (ENNReal.ofReal q * ENNReal.ofReal (1 - q) ^ m)) +
      ENNReal.ofReal v * ∑' k : ℕ,
        (if Ngen π ω k ≤ m then ENNReal.ofReal q * ENNReal.ofReal (1 - q) ^ m else 0) := by
    intro m
    rw [mul_add, ENNReal.ofReal_add (by positivity) hv.le, ENNReal.ofReal_mul hg.le, mul_add]
    congr 1
    · ring
    · rw [← mul_assoc, mul_comm (ENNReal.ofReal q * ENNReal.ofReal (1 - q) ^ m) (ENNReal.ofReal v),
          mul_assoc, ← ENNReal.tsum_mul_left]
      congr 1; congr 1; funext k
      split_ifs <;> simp
  simp_rw [hsplit]
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ennreal_tsum_succ_mul_pow hq0 hq1.le]
  have hgeom1 : ENNReal.ofReal q * ∑' m : ℕ, ENNReal.ofReal (1 - q) ^ m = 1 := by
    have h := ennreal_tsum_tail_geom hq0 hq1.le 0
    simp only [Nat.zero_le, ↓reduceIte, pow_zero, ENNReal.tsum_mul_left] at h
    exact h
  rw [hgeom1, mul_one, ← ENNReal.ofReal_mul hg.le,
      ← ENNReal.ofReal_add (by positivity) hv.le]
  have hgvq : g * (1 / q) + v = g / q + v := by ring
  rw [hgvq]
  refine add_le_add_left (mul_le_mul_left' ?_ _) _
  rw [ENNReal.tsum_comm]
  refine le_of_eq ?_
  congr 1
  funext k
  rw [ennreal_tsum_tail_geom hq0 hq1.le (Ngen π ω k),
      ENNReal.ofReal_pow (sub_nonneg.mpr hq1.le)]

lemma expectedCost_envC_ge {g v q : ℝ} (hg : 0 < g) (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1)
    (π : Policy) (hae : ∀ᵐ ω ∂π.μ, infVer π ω) :
    ENNReal.ofReal (g / q + v) +
      ENNReal.ofReal v * ∑' k : ℕ, (∫⁻ ω, ENNReal.ofReal ((1 - q) ^ Ngen π ω k) ∂π.μ) ≤
      expectedCost g v (envC q hq0 hq1) π := by
  have hstep1 :
      ∫⁻ ω, (ENNReal.ofReal (g / q + v) +
        ENNReal.ofReal v * ∑' k : ℕ, ENNReal.ofReal ((1 - q) ^ Ngen π ω k)) ∂π.μ ≤
        expectedCost g v (envC q hq0 hq1) π := by
    unfold expectedCost jointLaw
    rw [lintegral_prod (f := fun q' : π.Ω × (ℕ → ℝ × Bool) => totalCost g v π q'.1 q'.2)
      (measurable_totalCost g v π).aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with ω hinf
    exact lintegral_envC_of_infVer hg hv hq0 hq1 π ω hinf
  have hmeas_k : ∀ k : ℕ, Measurable (fun ω : π.Ω => ENNReal.ofReal ((1 - q) ^ Ngen π ω k)) :=
    fun k => (measurable_of_countable (fun n : ℕ => ENNReal.ofReal ((1 - q) ^ n))).comp
      (measurable_Ngen π k)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (Measurable.ennreal_tsum hmeas_k),
      lintegral_tsum (fun k => (hmeas_k k).aemeasurable)] at hstep1
  exact hstep1

-- Section 4: Elementary Tangent-Line Jensen Inequality

lemma lintegral_pow_ge_exp_log_mul_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {N : Ω → ℕ} (hNm : Measurable N) (hNint : Integrable (fun ω => (N ω : ℝ)) μ) :
    ENNReal.ofReal (Real.exp (Real.log (1 - q) * ∫ ω, (N ω : ℝ) ∂μ)) ≤
      ∫⁻ ω, ENNReal.ofReal ((1 - q) ^ N ω) ∂μ := by
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  set a : ℝ := Real.log (1 - q)
  set m : ℝ := ∫ ω, (N ω : ℝ) ∂μ
  have hpow_eq : ∀ ω : Ω, (1 - q) ^ N ω = Real.exp (a * (N ω : ℝ)) := by
    intro ω
    calc (1 - q) ^ N ω
        = (Real.exp a) ^ N ω := by rw [Real.exp_log h1mq]
      _ = Real.exp ((N ω : ℝ) * a) := (Real.exp_nat_mul a (N ω)).symm
      _ = Real.exp (a * (N ω : ℝ)) := by ring_nf
  have hpt : ∀ ω : Ω,
      Real.exp (a * m) * (1 + a * ((N ω : ℝ) - m)) ≤ (1 - q) ^ N ω := by
    intro ω
    rw [hpow_eq ω]
    have htan : 1 + a * ((N ω : ℝ) - m) ≤ Real.exp (a * ((N ω : ℝ) - m)) := by
      linarith [Real.add_one_le_exp (a * ((N ω : ℝ) - m))]
    calc Real.exp (a * m) * (1 + a * ((N ω : ℝ) - m))
        ≤ Real.exp (a * m) * Real.exp (a * ((N ω : ℝ) - m)) :=
          mul_le_mul_of_nonneg_left htan (Real.exp_pos _).le
      _ = Real.exp (a * (N ω : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have hint_lhs : Integrable (fun ω => Real.exp (a * m) * (1 + a * ((N ω : ℝ) - m))) μ :=
    ((integrable_const (1 : ℝ)).add ((hNint.sub (integrable_const m)).const_mul a)).const_mul _
  have hpow_meas : Measurable (fun ω => (1 - q) ^ N ω) :=
    (measurable_from_top.comp hNm)
  have hint_rhs : Integrable (fun ω => (1 - q) ^ N ω) μ := by
    refine Integrable.of_bound hpow_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h1mq.le _)]
    exact pow_le_one₀ h1mq.le (by linarith)
  have hmono : ∫ ω, Real.exp (a * m) * (1 + a * ((N ω : ℝ) - m)) ∂μ ≤
      ∫ ω, (1 - q) ^ N ω ∂μ :=
    integral_mono hint_lhs hint_rhs hpt
  have hlhs_eval : ∫ ω, Real.exp (a * m) * (1 + a * ((N ω : ℝ) - m)) ∂μ = Real.exp (a * m) := by
    have hsub_int : Integrable (fun ω => (N ω : ℝ) - m) μ := hNint.sub (integrable_const m)
    have hmul_int : Integrable (fun ω => a * ((N ω : ℝ) - m)) μ := hsub_int.const_mul a
    rw [integral_const_mul,
        integral_add (integrable_const (1 : ℝ)) hmul_int,
        integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
        integral_const_mul, integral_sub hNint (integrable_const m),
        integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    dsimp only [m]
    ring
  rw [hlhs_eval] at hmono
  have hrhs_eq : ENNReal.ofReal (∫ ω, (1 - q) ^ N ω ∂μ) =
      ∫⁻ ω, ENNReal.ofReal ((1 - q) ^ N ω) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hint_rhs (ae_of_all _ fun ω => pow_nonneg h1mq.le _)
  rw [← hrhs_eq]
  exact ENNReal.ofReal_le_ofReal hmono

-- Section 5: Matching Lower Bound and Exact Theorems

theorem competitiveRatio_ge {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (π : Policy) :
    ENNReal.ofReal (1 + v / (g + v)) ≤ competitiveRatio g v π := by
  by_cases htop : competitiveRatio g v π = ⊤
  · rw [htop]; exact le_top
  set C : ℝ := (competitiveRatio g v π).toReal
  have hC_eq : competitiveRatio g v π = ENNReal.ofReal C :=
    (ENNReal.ofReal_toReal htop).symm
  have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
  have hbound : ∀ E : Env, expectedCost g v E π ≤ ENNReal.ofReal C * JStarInf g v E := by
    intro E
    have hdiv : expectedCost g v E π / JStarInf g v E ≤ ENNReal.ofReal C := by
      rw [← hC_eq]; exact le_iSup (fun E' => expectedCost g v E' π / JStarInf g v E') E
    have hJ_pos : 0 < JStarInf g v E := by
      rw [JStarInf_eq hg hv E]
      exact ENNReal.ofReal_pos.mpr (div_pos hv (tauStar_pos hg hv E))
    have hJ_ne_top : JStarInf g v E ≠ ⊤ := by
      rw [JStarInf_eq hg hv E]; exact ENNReal.ofReal_ne_top
    exact (ENNReal.div_le_iff_le_mul (Or.inl hJ_pos.ne') (Or.inl hJ_ne_top)).mp hdiv
  -- Step 1: Apply E_B(1/2) to establish infVer a.e. and integrability of Ngen k.
  have h12_0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h12_1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hfin_B12 : expectedCost g v (envB (1 / 2) h12_0 h12_1) π < ⊤ := by
    refine lt_of_le_of_lt (hbound (envB (1 / 2) h12_0 h12_1)) ?_
    rw [JStarInf_envB hg hv h12_0 h12_1]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hae_inf : ∀ᵐ ω ∂π.μ, infVer π ω :=
    ae_infVer_of_expectedCost_envB_lt_top h12_0 h12_1 π hfin_B12
  have hN_lint_lt_top : ∀ k : ℕ, ∫⁻ ω, (Ngen π ω k : ℝ≥0∞) ∂π.μ < ⊤ := by
    intro k
    have hle := (expectedCost_envB_ge hg hv h12_0 h12_1 π hae_inf).trans_lt hfin_B12
    have hterm_le : ENNReal.ofReal (g * (1 / 2)) *
        (ENNReal.ofReal (1 - (1 / 2 : ℝ)) ^ k * ∫⁻ ω, (Ngen π ω k : ℝ≥0∞) ∂π.μ) < ⊤ := by
      refine lt_of_le_of_lt ?_ hle
      refine le_trans ?_ le_add_self
      exact mul_le_mul_left' (ENNReal.le_tsum k) _
    by_contra hnot
    have heq_top : ∫⁻ ω, (Ngen π ω k : ℝ≥0∞) ∂π.μ = ⊤ := top_unique (not_lt.mp hnot)
    rw [heq_top] at hterm_le
    have hpos1 : ENNReal.ofReal (g * (1 / 2)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hpos2 : ENNReal.ofReal (1 - (1 / 2 : ℝ)) ^ k ≠ 0 :=
      pow_ne_zero k (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    rw [ENNReal.mul_top hpos2, ENNReal.mul_top hpos1] at hterm_le
    exact lt_irrefl ⊤ hterm_le
  have hN_int : ∀ k : ℕ, Integrable (fun ω => (Ngen π ω k : ℝ)) π.μ := by
    intro k
    refine ⟨(measurable_from_top.comp (measurable_Ngen π k)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun ω : π.Ω => ‖(Ngen π ω k : ℝ)‖ₑ) = fun ω => (Ngen π ω k : ℝ≥0∞) := by
      funext ω
      rw [Real.enorm_eq_ofReal (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [heq]
    exact hN_lint_lt_top k
  have hN_lint_eq : ∀ k : ℕ,
      ∫⁻ ω, (Ngen π ω k : ℝ≥0∞) ∂π.μ = ENNReal.ofReal (∫ ω, (Ngen π ω k : ℝ) ∂π.μ) := by
    intro k
    have h := ofReal_integral_eq_lintegral_ofReal (hN_int k) (ae_of_all _ fun _ => Nat.cast_nonneg _)
    simpa only [ENNReal.ofReal_natCast] using h.symm
  -- Step 2: Define c = g / v and s k = c * E[Ngen k], and verify all Lemma 5 hypotheses.
  set c : ℝ := g / v
  have hc : 0 < c := div_pos hg hv
  let s : ℕ → ℝ := fun k => c * ∫ ω, (Ngen π ω k : ℝ) ∂π.μ
  have hs_mono : Monotone s := by
    intro k₁ k₂ hle
    dsimp only [s]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    refine integral_mono_ae (hN_int k₁) (hN_int k₂) ?_
    filter_upwards [hae_inf] with ω hinf
    exact Nat.cast_le.mpr (Ngen_mono_of_infVer hinf hle)
  have hs_lower : ∀ k : ℕ, c ≤ s k := by
    intro k
    have h1 : (1 : ℝ) ≤ ∫ ω, (Ngen π ω k : ℝ) ∂π.μ := by
      calc (1 : ℝ) = ∫ _ : π.Ω, (1 : ℝ) ∂π.μ := by simp
        _ ≤ ∫ ω, (Ngen π ω k : ℝ) ∂π.μ := by
            refine integral_mono_ae (integrable_const (1 : ℝ)) (hN_int k) ?_
            filter_upwards [hae_inf] with ω hinf
            have hge := Ngen_ge_succ (hinf k)
            exact_mod_cast (show 1 ≤ Ngen π ω k by omega)
    dsimp only [s]
    nlinarith
  have hs_nn : ∀ k : ℕ, 0 ≤ s k := fun k => hc.le.trans (hs_lower k)
  set A_bd : ℝ := C * (1 + c) - 1
  set B_bd : ℝ := C - 1
  -- Step 2a: Bounds from E_B(p) for all p ∈ (0, 1).
  have hB_partial : ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ F : Finset ℕ,
      p ^ 2 * ∑ k ∈ F, (1 - p) ^ k * s k ≤ A_bd := by
    intro p hp F
    rcases hp with ⟨hp0, hp1⟩
    have hle := (expectedCost_envB_ge hg hv hp0 hp1 π hae_inf).trans
      (hbound (envB p hp0 hp1))
    rw [JStarInf_envB hg hv hp0 hp1, ← ENNReal.ofReal_mul hC_nn] at hle
    have hfin_le :
        ENNReal.ofReal (v / p + g * p * ∑ k ∈ F, (1 - p) ^ k * ∫ ω, (Ngen π ω k : ℝ) ∂π.μ) ≤
        ENNReal.ofReal (C * ((g + v) / p)) := by
      refine le_trans ?_ hle
      rw [ENNReal.ofReal_add (by positivity)
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ =>
              mul_nonneg (pow_nonneg (sub_nonneg.mpr hp1.le) k)
                (integral_nonneg fun _ => Nat.cast_nonneg _)))]
      refine add_le_add_left ?_ _
      rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun k _ =>
            mul_nonneg (pow_nonneg (sub_nonneg.mpr hp1.le) k)
              (integral_nonneg fun _ => Nat.cast_nonneg _)]
      refine mul_le_mul_left' ?_ _
      have hterm_eq : ∀ k : ℕ,
          ENNReal.ofReal ((1 - p) ^ k * ∫ ω, (Ngen π ω k : ℝ) ∂π.μ) =
          ENNReal.ofReal (1 - p) ^ k * ∫⁻ ω, (Ngen π ω k : ℝ≥0∞) ∂π.μ := by
        intro k
        rw [ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hp1.le) k),
            ENNReal.ofReal_pow (sub_nonneg.mpr hp1.le), hN_lint_eq k]
      simp_rw [hterm_eq]
      exact ENNReal.sum_le_tsum F
    have hreal : v / p + g * p * ∑ k ∈ F, (1 - p) ^ k * ∫ ω, (Ngen π ω k : ℝ) ∂π.μ ≤
        C * ((g + v) / p) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin_le
    have hsum_s : ∑ k ∈ F, (1 - p) ^ k * s k =
        c * ∑ k ∈ F, (1 - p) ^ k * ∫ ω, (Ngen π ω k : ℝ) ∂π.μ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [s]; ring
    rw [hsum_s]
    have hmul := mul_le_mul_of_nonneg_left hreal (div_pos hp0 hv).le
    have h1 : p / v * (v / p + g * p * ∑ k ∈ F, (1 - p) ^ k * ∫ ω, (Ngen π ω k : ℝ) ∂π.μ) =
        1 + p ^ 2 * (c * ∑ k ∈ F, (1 - p) ^ k * ∫ ω, (Ngen π ω k : ℝ) ∂π.μ) := by
      dsimp only [c]; field_simp [hv.ne', hp0.ne']
    have h2 : p / v * (C * ((g + v) / p)) = C * (1 + c) := by
      dsimp only [c]; field_simp [hv.ne', hp0.ne']; ring
    rw [h1, h2] at hmul
    dsimp only [A_bd]
    linarith
  have hA : 0 < A_bd := by
    have h := hB_partial (1 / 2) ⟨h12_0, h12_1⟩ {0}
    simp only [Finset.sum_singleton, pow_zero, one_mul] at h
    have hs0 : c ≤ s 0 := hs_lower 0
    nlinarith
  have hsumA : ∀ p ∈ Set.Ioo (0 : ℝ) 1, Summable (fun k : ℕ => (1 - p) ^ k * s k) := by
    intro p hp
    refine summable_of_sum_le (c := A_bd / p ^ 2)
      (fun k => mul_nonneg (pow_nonneg (sub_nonneg.mpr hp.2.le) k) (hs_nn k))
      fun F => ?_
    exact (le_div_iff₀' (pow_pos hp.1 2)).mpr (hB_partial p hp F)
  have hineqA : ∀ p ∈ Set.Ioo (0 : ℝ) 1, p ^ 2 * (∑' k : ℕ, (1 - p) ^ k * s k) ≤ A_bd := by
    intro p hp
    have hle : ∑' k : ℕ, (1 - p) ^ k * s k ≤ A_bd / p ^ 2 :=
      Real.tsum_le_of_sum_range_le
        (fun k => mul_nonneg (pow_nonneg (sub_nonneg.mpr hp.2.le) k) (hs_nn k))
        fun n => (le_div_iff₀' (pow_pos hp.1 2)).mpr (hB_partial p hp (Finset.range n))
    exact (le_div_iff₀' (pow_pos hp.1 2)).mp hle
  -- Step 2b: Bounds from E_C(q) for all lam > 0 (setting q = 1 - exp(-c * lam)).
  have hC_partial : ∀ lam > (0 : ℝ), ∀ F : Finset ℕ,
      lam * ∑ k ∈ F, Real.exp (-lam * s k) ≤ B_bd * (1 + (1 + c) * lam) := by
    intro lam hlam F
    set q : ℝ := 1 - Real.exp (-c * lam)
    have hexp_pos : 0 < Real.exp (-c * lam) := Real.exp_pos _
    have hexp_lt1 : Real.exp (-c * lam) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hq0 : 0 < q := sub_pos.mpr hexp_lt1
    have hq1 : q < 1 := by dsimp only [q]; linarith
    have h1mq : 1 - q = Real.exp (-c * lam) := by dsimp only [q]; ring
    have hle := (expectedCost_envC_ge hg hv hq0 hq1 π hae_inf).trans
      (hbound (envC q hq0 hq1))
    rw [JStarInf_envC hg hv hq0 hq1, ← ENNReal.ofReal_mul hC_nn] at hle
    have hterm_jensen : ∀ k : ℕ,
        ENNReal.ofReal (Real.exp (-lam * s k)) ≤
        ∫⁻ ω, ENNReal.ofReal ((1 - q) ^ Ngen π ω k) ∂π.μ := by
      intro k
      have hj := lintegral_pow_ge_exp_log_mul_integral hq0 hq1 (measurable_Ngen π k) (hN_int k)
      have harg : Real.log (1 - q) * ∫ ω, (Ngen π ω k : ℝ) ∂π.μ = -lam * s k := by
        rw [h1mq, Real.log_exp]
        dsimp only [s]; ring
      rwa [harg] at hj
    have hfin_le :
        ENNReal.ofReal (g / q + v + v * ∑ k ∈ F, Real.exp (-lam * s k)) ≤
        ENNReal.ofReal (C * (g / q + v)) := by
      refine le_trans ?_ hle
      rw [ENNReal.ofReal_add (by positivity)
            (mul_nonneg hv.le (Finset.sum_nonneg fun k _ => (Real.exp_pos _).le)),
          ENNReal.ofReal_mul hv.le,
          ENNReal.ofReal_sum_of_nonneg fun k _ => (Real.exp_pos _).le]
      refine add_le_add_left (mul_le_mul_left' ?_ _) _
      calc ∑ k ∈ F, ENNReal.ofReal (Real.exp (-lam * s k))
          ≤ ∑ k ∈ F, ∫⁻ ω, ENNReal.ofReal ((1 - q) ^ Ngen π ω k) ∂π.μ :=
              Finset.sum_le_sum fun k _ => hterm_jensen k
        _ ≤ ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal ((1 - q) ^ Ngen π ω k) ∂π.μ :=
              ENNReal.sum_le_tsum F
    have hreal : g / q + v + v * ∑ k ∈ F, Real.exp (-lam * s k) ≤ C * (g / q + v) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin_le
    have hdiv_v : ∑ k ∈ F, Real.exp (-lam * s k) ≤ B_bd * ((c + q) / q) := by
      have heq1 : g / q + v = v * ((c + q) / q) := by
        dsimp only [c]; field_simp [hv.ne', hq0.ne']
      rw [heq1] at hreal
      have hreal2 : v * ∑ k ∈ F, Real.exp (-lam * s k) ≤ v * (B_bd * ((c + q) / q)) := by
        dsimp only [B_bd]; linarith
      exact le_of_mul_le_mul_left hreal2 hv
    -- Show B_bd ≥ 0 first (in fact > 0) so we can bound (c + q) / q via 1 + c * lam ≤ exp(c * lam).
    have hB_nn : 0 ≤ B_bd := by
      have hsum_nn : 0 ≤ ∑ k ∈ F, Real.exp (-lam * s k) :=
        Finset.sum_nonneg fun k _ => (Real.exp_pos _).le
      have hcq_pos : 0 < (c + q) / q := div_pos (by linarith) hq0
      nlinarith
    have hq_lower : lam * ((c + q) / q) ≤ 1 + (1 + c) * lam := by
      have hexp_ge : 1 + c * lam ≤ Real.exp (c * lam) := by
        linarith [Real.add_one_le_exp (c * lam)]
      have h1 : Real.exp (-c * lam) * (1 + c * lam) ≤ 1 := by
        calc Real.exp (-c * lam) * (1 + c * lam)
            ≤ Real.exp (-c * lam) * Real.exp (c * lam) :=
              mul_le_mul_of_nonneg_left hexp_ge hexp_pos.le
          _ = 1 := by rw [← Real.exp_add]; simp
      have h2 : c * lam ≤ q * (1 + c * lam) := by
        dsimp only [q]; linarith
      rw [mul_div_assoc', div_le_iff₀ hq0]
      nlinarith
    calc lam * ∑ k ∈ F, Real.exp (-lam * s k)
        ≤ lam * (B_bd * ((c + q) / q)) := mul_le_mul_of_nonneg_left hdiv_v hlam.le
      _ = B_bd * (lam * ((c + q) / q)) := by ring
      _ ≤ B_bd * (1 + (1 + c) * lam) := mul_le_mul_of_nonneg_left hq_lower hB_nn
  have hB : 0 < B_bd := by
    have h := hC_partial 1 (by norm_num) {0}
    simp only [Finset.sum_singleton, one_mul] at h
    have hexp : 0 < Real.exp (-1 * s 0) := Real.exp_pos _
    have hden : 0 < 1 + (1 + c) * 1 := by linarith
    nlinarith
  have hsumB : ∀ lam > (0 : ℝ), Summable (fun k : ℕ => Real.exp (-lam * s k)) := by
    intro lam hlam
    refine summable_of_sum_le (c := B_bd * (1 + (1 + c) * lam) / lam)
      (fun k => (Real.exp_pos _).le) fun F => ?_
    exact (le_div_iff₀' hlam).mpr (hC_partial lam hlam F)
  have hineqB : ∀ lam > (0 : ℝ),
      lam * (∑' k : ℕ, Real.exp (-lam * s k)) ≤ B_bd * (1 + (1 + c) * lam) := by
    intro lam hlam
    have hle : ∑' k : ℕ, Real.exp (-lam * s k) ≤ B_bd * (1 + (1 + c) * lam) / lam :=
      Real.tsum_le_of_sum_range_le (fun k => (Real.exp_pos _).le)
        fun n => (le_div_iff₀' hlam).mpr (hC_partial lam hlam (Finset.range n))
    exact (le_div_iff₀' hlam).mp hle
  -- Step 3: Invoke Lemma 5 (Reciprocal Abel-Laplace) to get A_bd * B_bd ≥ 1.
  have hAB : 1 ≤ A_bd * B_bd :=
    reciprocal_abel_laplace hc hA hB hs_mono hs_lower hsumA hineqA hsumB hineqB
  -- Step 4: Conclude C ≥ 1 + v / (g + v).
  have hC_ge : 1 + v / (g + v) ≤ C := by
    have hC_pos : 0 < C := by dsimp only [B_bd] at hB; linarith
    have hquad : 0 ≤ C * (C * (1 + c) - (2 + c)) := by
      dsimp only [A_bd, B_bd] at hAB
      linarith
    have hlin : 2 + c ≤ C * (1 + c) := by nlinarith
    have heq : 1 + v / (g + v) = (2 + c) / (1 + c) := by
      have hgv : 0 < g + v := by linarith
      have h1c : 0 < 1 + c := by linarith
      dsimp only [c]
      field_simp [hv.ne', hgv.ne', h1c.ne']
      ring
    rw [heq, div_le_iff₀ (by linarith : 0 < 1 + c)]
    exact hlin
  rw [hC_eq]
  exact ENNReal.ofReal_le_ofReal hC_ge

theorem optimalPriceRatio_ge {g v : ℝ} (hg : 0 < g) (hv : 0 < v) :
    ENNReal.ofReal (1 + v / (g + v)) ≤ optimalPriceRatio g v :=
  le_iInf fun π => competitiveRatio_ge hg hv π

theorem optimalPriceRatio_eq {g v : ℝ} (hg : 0 < g) (hv : 0 < v) :
    optimalPriceRatio g v = ENNReal.ofReal (1 + v / (g + v)) :=
  le_antisymm (optimalPriceRatio_le hg hv) (optimalPriceRatio_ge hg hv)

theorem universalRatio_ge_two : (2 : ℝ≥0∞) ≤ universalRatio := by
  refine le_iInf fun A => ?_
  set R : ℝ≥0∞ := ⨆ (g : {x : ℝ // 0 < x}), ⨆ (v : {x : ℝ // 0 < x}),
    competitiveRatio g.1 v.1 (A g.1 v.1 g.2 v.2)
  by_cases htop : R = ⊤
  · rw [htop]; exact le_top
  have hR_eq : R = ENNReal.ofReal R.toReal := (ENNReal.ofReal_toReal htop).symm
  have h2_le : (2 : ℝ) ≤ R.toReal := by
    by_contra hlt
    push_neg at hlt
    set ε : ℝ := (2 - R.toReal) / 2
    have hε_eq : ε = (2 - R.toReal) / 2 := rfl
    have hε : 0 < ε := by linarith
    have hle_R : ENNReal.ofReal (1 + 1 / (ε + 1)) ≤ R := by
      calc ENNReal.ofReal (1 + 1 / (ε + 1))
          ≤ competitiveRatio ε 1 (A ε 1 hε one_pos) :=
            competitiveRatio_ge hε one_pos (A ε 1 hε one_pos)
        _ ≤ ⨆ (v : {x : ℝ // 0 < x}), competitiveRatio ε v.1 (A ε v.1 hε v.2) :=
            le_iSup (fun v : {x : ℝ // 0 < x} => competitiveRatio ε v.1 (A ε v.1 hε v.2))
              ⟨1, one_pos⟩
        _ ≤ R :=
            le_iSup (fun g : {x : ℝ // 0 < x} =>
              ⨆ (v : {x : ℝ // 0 < x}), competitiveRatio g.1 v.1 (A g.1 v.1 g.2 v.2))
              ⟨ε, hε⟩
    rw [hR_eq] at hle_R
    have hreal : 1 + 1 / (ε + 1) ≤ R.toReal :=
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle_R
    have hstrict : 2 - ε < 1 + 1 / (ε + 1) := by
      have h1 : 0 < ε + 1 := by linarith
      have h2 : (1 - ε) * (ε + 1) < 1 := by nlinarith
      have h3 : 1 - ε < 1 / (ε + 1) := (lt_div_iff₀ h1).mpr h2
      linarith
    linarith
  rw [hR_eq]
  calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    _ ≤ ENNReal.ofReal R.toReal := ENNReal.ofReal_le_ofReal h2_le

theorem universalRatio_eq_two : universalRatio = 2 :=
  le_antisymm universalRatio_le_two universalRatio_ge_two

end

namespace Certificate

-- Certified target propositions and checked proofs for FRL-564 v1.

def informedBenchmark : Prop :=
  ∀ (g v : ℝ) (hg : 0 < g) (hv : 0 < v) (E : Env),
    0 < tauStar g v hg hv E ∧
    tauStar g v hg hv E < 1 ∧
    v * ∫ r, max (E.h r - tauStar g v hg hv E) 0 ∂E.D = g * tauStar g v hg hv E ∧
    JStarInf g v E = ENNReal.ofReal (v / tauStar g v hg hv E)

theorem checkedInformedBenchmark : informedBenchmark :=
  fun _ _ hg hv E =>
    ⟨tauStar_pos hg hv E, tauStar_lt_one hg hv E, tauStar_eq hg hv E, JStarInf_eq hg hv E⟩

def sharpUpperBound : Prop :=
  (∀ (g v : ℝ) (hg : 0 < g) (hv : 0 < v) (E : Env),
    expectedCost g v E (randBoM g v hg hv) ≤
      ENNReal.ofReal (1 + v / (g + v)) * JStarInf g v E) ∧
  (∀ (g v : ℝ) (hg : 0 < g) (hv : 0 < v) (E : Env),
    expectedCost g v E (detBoN (Nat.ceil (v / g))
      (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hv hg)).ne')) <
      2 * JStarInf g v E) ∧
  (∀ (g v : ℝ), 0 < g → 0 < v →
    optimalPriceRatio g v ≤ ENNReal.ofReal (1 + v / (g + v))) ∧
  universalRatio ≤ 2

theorem checkedSharpUpperBound : sharpUpperBound :=
  ⟨fun _ _ hg hv E => randBoM_expectedCost_le hg hv E,
   fun _ _ hg hv E => detBoN_expectedCost_lt_two hg hv E,
   fun _ _ hg hv => optimalPriceRatio_le hg hv,
   universalRatio_le_two⟩

def reciprocalAbelLaplace : Prop :=
  ∀ (c A_bd B_bd : ℝ), 0 < c → 0 < A_bd → 0 < B_bd →
    ∀ (s : ℕ → ℝ), Monotone s → (∀ k : ℕ, c ≤ s k) →
      (∀ p ∈ Set.Ioo (0 : ℝ) 1, Summable (fun k : ℕ => (1 - p) ^ k * s k)) →
      (∀ p ∈ Set.Ioo (0 : ℝ) 1, p ^ 2 * (∑' k : ℕ, (1 - p) ^ k * s k) ≤ A_bd) →
      (∀ lam > (0 : ℝ), Summable (fun k : ℕ => Real.exp (-lam * s k))) →
      (∀ lam > (0 : ℝ), lam * (∑' k : ℕ, Real.exp (-lam * s k)) ≤ B_bd * (1 + (1 + c) * lam)) →
      1 ≤ A_bd * B_bd

theorem checkedReciprocalAbelLaplace : reciprocalAbelLaplace :=
  fun _ _ _ hc hA hB _ hs_mono hs_lower hsumA hineqA hsumB hineqB =>
    reciprocal_abel_laplace hc hA hB hs_mono hs_lower hsumA hineqA hsumB hineqB

def sharpLowerBound : Prop :=
  (∀ (g v : ℝ), 0 < g → 0 < v → ∀ π : Policy,
    ENNReal.ofReal (1 + v / (g + v)) ≤ competitiveRatio g v π) ∧
  (∀ (g v : ℝ), 0 < g → 0 < v →
    ENNReal.ofReal (1 + v / (g + v)) ≤ optimalPriceRatio g v) ∧
  (2 : ℝ≥0∞) ≤ universalRatio

theorem checkedSharpLowerBound : sharpLowerBound :=
  ⟨fun _ _ hg hv π => competitiveRatio_ge hg hv π,
   fun _ _ hg hv => optimalPriceRatio_ge hg hv,
   universalRatio_ge_two⟩

def exactPriceOptimalRatio : Prop :=
  ∀ (g v : ℝ), 0 < g → 0 < v →
    optimalPriceRatio g v = ENNReal.ofReal (1 + v / (g + v))

theorem checkedExactPriceOptimalRatio : exactPriceOptimalRatio :=
  fun _ _ hg hv => optimalPriceRatio_eq hg hv

def exactUniversalRatio : Prop :=
  universalRatio = 2

theorem checkedExactUniversalRatio : exactUniversalRatio :=
  universalRatio_eq_two

end Certificate

end FrontierRL.VerifySearch564

-- Public target comparisons and axiom reports.
example : FrontierRL.VerifySearch564.Certificate.informedBenchmark := FrontierRL.VerifySearch564.Certificate.checkedInformedBenchmark
#print axioms FrontierRL.VerifySearch564.Certificate.checkedInformedBenchmark
example : FrontierRL.VerifySearch564.Certificate.sharpUpperBound := FrontierRL.VerifySearch564.Certificate.checkedSharpUpperBound
#print axioms FrontierRL.VerifySearch564.Certificate.checkedSharpUpperBound
example : FrontierRL.VerifySearch564.Certificate.reciprocalAbelLaplace := FrontierRL.VerifySearch564.Certificate.checkedReciprocalAbelLaplace
#print axioms FrontierRL.VerifySearch564.Certificate.checkedReciprocalAbelLaplace
example : FrontierRL.VerifySearch564.Certificate.sharpLowerBound := FrontierRL.VerifySearch564.Certificate.checkedSharpLowerBound
#print axioms FrontierRL.VerifySearch564.Certificate.checkedSharpLowerBound
example : FrontierRL.VerifySearch564.Certificate.exactPriceOptimalRatio := FrontierRL.VerifySearch564.Certificate.checkedExactPriceOptimalRatio
#print axioms FrontierRL.VerifySearch564.Certificate.checkedExactPriceOptimalRatio
example : FrontierRL.VerifySearch564.Certificate.exactUniversalRatio := FrontierRL.VerifySearch564.Certificate.checkedExactUniversalRatio
#print axioms FrontierRL.VerifySearch564.Certificate.checkedExactUniversalRatio

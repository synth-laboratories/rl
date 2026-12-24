import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.KLUCBSwitch468

open MeasureTheory InformationTheory Finset
open scoped ENNReal

noncomputable section

-- A K-arm bounded stochastic bandit instance with Borel probability laws supported on [0, 1].
structure BanditInstance (K : ℕ) where
  ν : Fin K → Measure ℝ
  isProb : ∀ a : Fin K, IsProbabilityMeasure (ν a)
  supp01 : ∀ a : Fin K, ν a (Set.Icc (0 : ℝ) 1)ᶜ = 0

attribute [instance] BanditInstance.isProb

abbrev RewardTape (K T : ℕ) := Fin K → Fin T → ℝ

def armMean {K : ℕ} (inst : BanditInstance K) (a : Fin K) : ℝ :=
  ∫ x, x ∂(inst.ν a)

def optMean {K : ℕ} (hK : 0 < K) (inst : BanditInstance K) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (armMean inst)

def gap {K : ℕ} (hK : 0 < K) (inst : BanditInstance K) (a : Fin K) : ℝ :=
  optMean hK inst - armMean inst a

def HasPositiveGap {K : ℕ} (hK : 0 < K) (inst : BanditInstance K) : Prop :=
  ∃ a : Fin K, 0 < gap hK inst a

def rewardLaw {K : ℕ} (inst : BanditInstance K) (T : ℕ) : Measure (RewardTape K T) :=
  Measure.pi (fun a : Fin K => Measure.pi (fun _ : Fin T => inst.ν a))

instance rewardLaw_isProbabilityMeasure {K : ℕ} (inst : BanditInstance K) (T : ℕ) :
    IsProbabilityMeasure (rewardLaw inst T) := by
  unfold rewardLaw
  infer_instance

-- Exact specification of the fixed-horizon KL-UCB-Switch policy.

def rewardAt {K T : ℕ} (ω : RewardTape K T) (a : Fin K) (i : ℕ) : ℝ :=
  if h : i < T then ω a ⟨i, h⟩ else 0

def empiricalLaw (x : ℕ → ℝ) (n : ℕ) : Measure ℝ :=
  ((n : ℝ≥0∞)⁻¹) • ∑ i ∈ Finset.range n, Measure.dirac (x i)

def empiricalMean (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, x i) / (n : ℝ)

def hLevel (T K n : ℕ) : ℝ :=
  max 0 (Real.log ((T : ℝ) / ((K : ℝ) * (n : ℝ)))) / (n : ℝ)

def switchThreshold (T K : ℕ) : ℕ :=
  Nat.floor (((T : ℝ) / (K : ℝ)) ^ ((1 : ℝ) / 5))

def kInf (Q : Measure ℝ) (x : ℝ) : ℝ≥0∞ :=
  sInf { d : ℝ≥0∞ | ∃ P : Measure ℝ,
    IsProbabilityMeasure P ∧ P (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
    x < ∫ y, y ∂P ∧ d = klDiv Q P }

def klUcbIndex (Q : Measure ℝ) (h : ℝ) : ℝ :=
  sSup { x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ kInf Q x ≤ ENNReal.ofReal h }

def mossIndex (m h : ℝ) : ℝ :=
  m + Real.sqrt (h / 2)

def klUcbSwitchIndex (T K : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  let h := hLevel T K n
  if n ≤ switchThreshold T K then
    klUcbIndex (empiricalLaw x n) h
  else
    mossIndex (empiricalMean x n) h

-- Maximize index, breaking ties by smallest arm label.
def wins {K : ℕ} (v : Fin K → ℝ) (a : Fin K) : Prop :=
  ∀ j : Fin K, v j < v a ∨ (v j = v a ∧ a ≤ j)

lemma exists_wins {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) :
    ∃ a : Fin K, wins v a := by
  classical
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
  let M : ℝ := Finset.univ.sup' hne v
  let S : Finset (Fin K) := Finset.univ.filter (fun j => v j = M)
  have hS : S.Nonempty := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne v
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
  refine ⟨S.min' hS, ?_⟩
  have hmem : S.min' hS ∈ S := Finset.min'_mem S hS
  have hval : v (S.min' hS) = M := (Finset.mem_filter.mp hmem).2
  intro j
  have hle : v j ≤ v (S.min' hS) := by
    rw [hval]
    exact Finset.le_sup' v (Finset.mem_univ j)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    apply Finset.min'_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.trans hval⟩

def select {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) : Fin K :=
  Classical.choose (exists_wins hK v)

lemma select_wins {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) :
    wins v (select hK v) :=
  Classical.choose_spec (exists_wins hK v)

lemma le_select_val {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) (j : Fin K) :
    v j ≤ v (select hK v) := by
  rcases select_wins hK v j with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

lemma select_eq_iff {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) (a : Fin K) :
    a = select hK v ↔ wins v a := by
  constructor
  · rintro rfl
    exact select_wins hK v
  · intro ha
    have hs := select_wins hK v a
    have ha' := ha (select hK v)
    rcases hs with h1 | ⟨_, h2⟩
    · rcases ha' with h3 | ⟨h3, _⟩ <;> linarith
    · rcases ha' with h3 | ⟨_, h4⟩
      · rcases select_wins hK v a with h5 | ⟨h5, _⟩ <;> linarith
      · exact le_antisymm h4 h2

def stepAction {K T : ℕ} (hK : 0 < K) (ω : RewardTape K T)
    (t : ℕ) (c : Fin K → ℕ) : Fin K :=
  if ht : t < K then ⟨t, ht⟩
  else select hK (fun a => klUcbSwitchIndex T K (rewardAt ω a) (c a))

def pullCounts {K T : ℕ} (hK : 0 < K) (ω : RewardTape K T) : ℕ → Fin K → ℕ
  | 0 => fun _ => 0
  | t + 1 => fun a =>
      let c := pullCounts hK ω t
      c a + if a = stepAction hK ω t c then 1 else 0

def chosenArm {K T : ℕ} (hK : 0 < K) (ω : RewardTape K T) (t : ℕ) : Fin K :=
  stepAction hK ω t (pullCounts hK ω t)

def expectedPulls {K : ℕ} (hK : 0 < K) (T : ℕ)
    (inst : BanditInstance K) (a : Fin K) : ℝ :=
  ∫ ω : RewardTape K T, (pullCounts hK ω T a : ℝ) ∂(rewardLaw inst T)

def pseudoRegret {K : ℕ} (hK : 0 < K) (T : ℕ) (inst : BanditInstance K) : ℝ :=
  ∑ a : Fin K, gap hK inst a * expectedPulls hK T inst a

def subUcbDenominator {K : ℕ} (hK : 0 < K) (T : ℕ) (inst : BanditInstance K) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin K => 0 < gap hK inst a),
    Real.log (T : ℝ) / gap hK inst a

-- Basic invariants of the pull-count recursion.

lemma pullCounts_sum {K T : ℕ} (hK : 0 < K) (ω : RewardTape K T) (t : ℕ) :
    ∑ a : Fin K, pullCounts hK ω t a = t := by
  induction t with
  | zero => simp [pullCounts]
  | succ t ih =>
    simp only [pullCounts, Finset.sum_add_distrib, ih, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]

lemma pullCounts_mono {K T : ℕ} (hK : 0 < K) (ω : RewardTape K T)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (a : Fin K) :
    pullCounts hK ω t₁ a ≤ pullCounts hK ω t₂ a := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    exact le_trans ih (Nat.le_add_right _ _)

lemma pullCounts_init {K T : ℕ} (hK : 0 < K) (ω : RewardTape K T)
    (t : ℕ) (ht : t ≤ K) (a : Fin K) :
    pullCounts hK ω t a = if a.val < t then 1 else 0 := by
  induction t with
  | zero => simp [pullCounts]
  | succ t ih =>
    have htK : t < K := Nat.lt_of_succ_le ht
    have hstep : stepAction hK ω t (pullCounts hK ω t) = ⟨t, htK⟩ := by
      simp [stepAction, htK]
    simp only [pullCounts, hstep, ih (Nat.le_of_succ_le ht)]
    by_cases hlt : a.val < t
    · have hne : a ≠ ⟨t, htK⟩ := by intro heq; subst heq; exact Nat.lt_irrefl _ hlt
      have hlt' : a.val < t + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hne, hlt']
    · by_cases heq : a.val = t
      · have ha : a = ⟨t, htK⟩ := Fin.ext heq
        have hlt' : a.val < t + 1 := by omega
        simp [ha]
      · have hne : a ≠ ⟨t, htK⟩ := by intro h; apply heq; exact congrArg Fin.val h
        have hlt' : ¬ a.val < t + 1 := by omega
        simp [hlt, hne, hlt']

lemma pullCounts_at_K {K T : ℕ} (hK : 0 < K) (ω : RewardTape K T) (a : Fin K) :
    pullCounts hK ω K a = 1 := by
  rw [pullCounts_init hK ω K le_rfl a, if_pos a.isLt]

lemma one_le_pullCounts_of_ge_K {K T : ℕ} (hK : 0 < K) (ω : RewardTape K T)
    {t : ℕ} (ht : K ≤ t) (a : Fin K) :
    1 ≤ pullCounts hK ω t a := by
  rw [← pullCounts_at_K hK ω a]
  exact pullCounts_mono hK ω ht a

lemma pullCounts_le_time {K T : ℕ} (hK : 0 < K) (ω : RewardTape K T)
    (t : ℕ) (a : Fin K) :
    pullCounts hK ω t a ≤ t := by
  calc pullCounts hK ω t a
      ≤ ∑ j : Fin K, pullCounts hK ω t j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    _ = t := pullCounts_sum hK ω t

-- Counterexample family for even K >= 4 and T = K^3.

def bitReward (b : Bool) : ℝ := if b then 1 else 0

def arm2Mean (K : ℕ) : ℝ := 1 / 2 - 1 / (4 * (K : ℝ))

def bernHalf : Measure ℝ :=
  ((2 : ℝ≥0∞)⁻¹) • Measure.dirac 0 + ((2 : ℝ≥0∞)⁻¹) • Measure.dirac 1

lemma arm2Mean_mem_Ico {K : ℕ} (hK : 4 ≤ K) :
    arm2Mean K ∈ Set.Ico (0 : ℝ) 1 := by
  have hKpos : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hpos : (0 : ℝ) < 1 / (4 * (K : ℝ)) := by positivity
  have hle : 1 / (4 * (K : ℝ)) ≤ 1 / 16 := by
    rw [one_div_le_one_div (by positivity) (by positivity)]
    linarith
  constructor <;> unfold arm2Mean <;> linarith

lemma arm2Mean_mem_Icc {K : ℕ} (hK : 4 ≤ K) :
    arm2Mean K ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ico_subset_Icc_self (arm2Mean_mem_Ico hK)

lemma bernHalf_isProb : IsProbabilityMeasure bernHalf := by
  constructor
  simp [bernHalf, ENNReal.inv_two_add_inv_two]

lemma bernHalf_supp01 : bernHalf (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  have h0 : (0 : ℝ) ∉ (Set.Icc (0 : ℝ) 1)ᶜ := by simp
  have h1 : (1 : ℝ) ∉ (Set.Icc (0 : ℝ) 1)ᶜ := by simp
  simp [bernHalf, Set.indicator_of_notMem, h0, h1]

lemma dirac_supp01 {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    Measure.dirac c (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  have hnc : c ∉ (Set.Icc (0 : ℝ) 1)ᶜ := by simp [hc]
  simp [Set.indicator_of_notMem, hnc]

lemma integral_bernHalf_id : ∫ x : ℝ, x ∂bernHalf = 1 / 2 := by
  have h0 : Integrable (fun x : ℝ => x) (((2 : ℝ≥0∞)⁻¹) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h1 : Integrable (fun x : ℝ => x) (((2 : ℝ≥0∞)⁻¹) • Measure.dirac 1) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [bernHalf, integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

def counterexampleInstance (K : ℕ) (hK : 4 ≤ K) : BanditInstance K where
  ν a :=
    if a.val = 0 then bernHalf
    else if a.val = 1 then Measure.dirac (arm2Mean K)
    else Measure.dirac 0
  isProb a := by
    split_ifs
    · exact bernHalf_isProb
    · infer_instance
    · infer_instance
  supp01 a := by
    split_ifs
    · exact bernHalf_supp01
    · exact dirac_supp01 (arm2Mean_mem_Icc hK)
    · exact dirac_supp01 (by norm_num)

lemma counterexample_armMean {K : ℕ} (hK : 4 ≤ K) (a : Fin K) :
    armMean (counterexampleInstance K hK) a =
      if a.val = 0 then 1 / 2
      else if a.val = 1 then arm2Mean K
      else 0 := by
  unfold armMean counterexampleInstance
  dsimp only
  split_ifs
  · exact integral_bernHalf_id
  · simp [integral_dirac]
  · simp [integral_dirac]

lemma counterexample_optMean {K : ℕ} (hK : 4 ≤ K) :
    optMean (by omega : 0 < K) (counterexampleInstance K hK) = 1 / 2 := by
  unfold optMean
  apply le_antisymm
  · apply Finset.sup'_le
    intro a _
    rw [counterexample_armMean hK a]
    have hKpos : (0 : ℝ) < 1 / (4 * (K : ℝ)) := by
      have : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
      positivity
    split_ifs
    · linarith
    · unfold arm2Mean; linarith
    · linarith
  · have h0 : armMean (counterexampleInstance K hK) ⟨0, by omega⟩ = 1 / 2 := by
      rw [counterexample_armMean hK]
      simp
    rw [← h0]
    exact Finset.le_sup' (armMean (counterexampleInstance K hK)) (Finset.mem_univ _)

lemma counterexample_gap {K : ℕ} (hK : 4 ≤ K) (a : Fin K) :
    gap (by omega : 0 < K) (counterexampleInstance K hK) a =
      if a.val = 0 then 0
      else if a.val = 1 then 1 / (4 * (K : ℝ))
      else 1 / 2 := by
  unfold gap
  rw [counterexample_optMean hK, counterexample_armMean hK a]
  split_ifs
  · ring
  · unfold arm2Mean; ring
  · ring

lemma counterexample_gap_nonneg {K : ℕ} (hK : 4 ≤ K) (a : Fin K) :
    0 ≤ gap (by omega : 0 < K) (counterexampleInstance K hK) a := by
  rw [counterexample_gap hK a]
  split_ifs
  · norm_num
  · have : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    positivity
  · norm_num

lemma counterexample_hasPositiveGap {K : ℕ} (hK : 4 ≤ K) :
    HasPositiveGap (by omega : 0 < K) (counterexampleInstance K hK) := by
  refine ⟨⟨1, by omega⟩, ?_⟩
  rw [counterexample_gap hK]
  simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
  have : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  positivity

-- Pillar 1: Switch threshold and collapse of Arm 1's exploration bonus at n_0 = K^2.

lemma switchThreshold_lt_sq {K : ℕ} (hK : 4 ≤ K) :
    switchThreshold (K ^ 3) K < K ^ 2 := by
  unfold switchThreshold
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hdiv : ((K ^ 3 : ℕ) : ℝ) / (K : ℝ) = (K : ℝ) ^ 2 := by
    push_cast
    field_simp [hKpos.ne']
  rw [hdiv]
  have hgt1 : (1 : ℝ) < (K : ℝ) ^ 2 := by
    have : (4 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith
  have hlt : ((K : ℝ) ^ 2) ^ ((1 : ℝ) / 5) < ((K : ℝ) ^ 2) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hgt1 (by norm_num)
  rw [Real.rpow_one] at hlt
  have hnonneg : (0 : ℝ) ≤ ((K : ℝ) ^ 2) ^ ((1 : ℝ) / 5) := by positivity
  rw [Nat.floor_lt hnonneg]
  exact_mod_cast hlt

lemma hLevel_at_sq {K : ℕ} (hK : 4 ≤ K) :
    hLevel (K ^ 3) K (K ^ 2) = 0 := by
  unfold hLevel
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hdiv : ((K ^ 3 : ℕ) : ℝ) / ((K : ℝ) * ((K ^ 2 : ℕ) : ℝ)) = 1 := by
    push_cast
    field_simp [hKpos.ne']
  rw [hdiv, Real.log_one]
  norm_num

lemma klUcbSwitchIndex_at_sq {K : ℕ} (hK : 4 ≤ K) (x : ℕ → ℝ) :
    klUcbSwitchIndex (K ^ 3) K x (K ^ 2) = empiricalMean x (K ^ 2) := by
  unfold klUcbSwitchIndex mossIndex
  have hnotle : ¬ K ^ 2 ≤ switchThreshold (K ^ 3) K :=
    not_le.mpr (switchThreshold_lt_sq hK)
  rw [if_neg hnotle, hLevel_at_sq hK]
  simp

-- Pillar 2: General K_inf dominance (Lemma 1) and Arm 2 index lower bound in both branches.

lemma integrable_id_of_supp01 (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQsupp : Q (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    Integrable (fun y : ℝ => y) Q := by
  refine Integrable.of_bound (continuous_id.aestronglyMeasurable) 1 ?_
  have hae : ∀ᵐ y ∂Q, y ∈ Set.Icc (0 : ℝ) 1 := by
    rwa [ae_iff]
  filter_upwards [hae] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
  exact hy.2

lemma integral_id_nonneg_of_supp01 (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQsupp : Q (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    0 ≤ ∫ y : ℝ, y ∂Q := by
  refine integral_nonneg_of_ae ?_
  have hae : ∀ᵐ y ∂Q, y ∈ Set.Icc (0 : ℝ) 1 := by
    rwa [ae_iff]
  filter_upwards [hae] with y hy
  exact hy.1

lemma klDiv_convex_combo_le (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let P := ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Measure.dirac (1 : ℝ)
    IsProbabilityMeasure P ∧ klDiv Q P ≤ ENNReal.ofReal (-Real.log (1 - ε)) := by
  intro P
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε1
  have hc0 : ENNReal.ofReal (1 - ε) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le.mpr h1mε]
  have hcTop : ENNReal.ofReal (1 - ε) ≠ ∞ := ENNReal.ofReal_ne_top
  have hPprob : IsProbabilityMeasure P := by
    constructor
    have hsum : ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε = 1 := by
      rw [← ENNReal.ofReal_add h1mε.le hε0.le]
      norm_num
    simp [P, hsum]
  haveI : IsProbabilityMeasure P := hPprob
  refine ⟨hPprob, ?_⟩
  have hle : ENNReal.ofReal (1 - ε) • Q ≤ P :=
    Measure.le_iff.mpr fun s _ => le_self_add
  have hQP : Q ≪ P := by
    intro s hs
    have h1 : ENNReal.ofReal (1 - ε) * Q s ≤ P s := hle s
    rw [hs, nonpos_iff_eq_zero, mul_eq_zero] at h1
    exact h1.resolve_left hc0
  have hrn1 : (ENNReal.ofReal (1 - ε) • Q).rnDeriv P ≤ᵐ[P] 1 :=
    Measure.rnDeriv_le_one_of_le hle
  have hrn2 : (ENNReal.ofReal (1 - ε) • Q).rnDeriv P =ᵐ[P]
      ENNReal.ofReal (1 - ε) • Q.rnDeriv P :=
    Measure.rnDeriv_smul_left_of_ne_top Q P hcTop
  have hrnP : ∀ᵐ x ∂P, Q.rnDeriv P x ≤ (ENNReal.ofReal (1 - ε))⁻¹ := by
    filter_upwards [hrn1, hrn2] with x hx1 hx2
    rw [hx2, Pi.smul_apply, smul_eq_mul] at hx1
    rw [ENNReal.le_inv_iff_mul_le]
    simpa [mul_comm] using hx1
  have hrnRealP : ∀ᵐ x ∂P, (Q.rnDeriv P x).toReal ∈ Set.Icc (0 : ℝ) (1 - ε)⁻¹ := by
    filter_upwards [hrnP] with x hx
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hinvTop : (ENNReal.ofReal (1 - ε))⁻¹ ≠ ∞ := by
      simp [ENNReal.inv_eq_top, hc0]
    have hto := ENNReal.toReal_mono hinvTop hx
    rwa [ENNReal.toReal_inv, ENNReal.toReal_ofReal h1mε.le] at hto
  have hint_klFun : Integrable (fun x => klFun (Q.rnDeriv P x).toReal) P := by
    obtain ⟨C, hC⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn
        (continuous_klFun.continuousOn (s := Set.Icc (0 : ℝ) (1 - ε)⁻¹))
    refine Integrable.of_bound
      ((continuous_klFun.measurable.comp (Measure.measurable_rnDeriv Q P).ennreal_toReal).aestronglyMeasurable)
      C ?_
    filter_upwards [hrnRealP] with x hx
    exact hC _ hx
  have hint_llr : Integrable (llr Q P) Q :=
    (integrable_klFun_rnDeriv_iff hQP).mp hint_klFun
  have hllr_le : ∀ᵐ x ∂Q, llr Q P x ≤ -Real.log (1 - ε) := by
    filter_upwards [hQP.ae_le hrnP, Measure.rnDeriv_pos hQP] with x hxle hxpos
    have hinvTop : (ENNReal.ofReal (1 - ε))⁻¹ ≠ ∞ := by
      simp [ENNReal.inv_eq_top, hc0]
    have hxneTop : Q.rnDeriv P x ≠ ∞ := ne_top_of_le_ne_top hinvTop hxle
    have hxtoPos : 0 < (Q.rnDeriv P x).toReal := ENNReal.toReal_pos hxpos.ne' hxneTop
    have hxtoLe : (Q.rnDeriv P x).toReal ≤ (1 - ε)⁻¹ := by
      have hto := ENNReal.toReal_mono hinvTop hxle
      rwa [ENNReal.toReal_inv, ENNReal.toReal_ofReal h1mε.le] at hto
    rw [llr_def]
    calc Real.log (Q.rnDeriv P x).toReal
        ≤ Real.log ((1 - ε)⁻¹) := Real.log_le_log hxtoPos hxtoLe
      _ = -Real.log (1 - ε) := Real.log_inv (1 - ε)
  have hint_le : ∫ x, llr Q P x ∂Q ≤ -Real.log (1 - ε) := by
    calc ∫ x, llr Q P x ∂Q
        ≤ ∫ _, (-Real.log (1 - ε)) ∂Q :=
          integral_mono_ae hint_llr (integrable_const _) hllr_le
      _ = -Real.log (1 - ε) := by simp
  rw [klDiv_of_ac_of_integrable hQP hint_llr]
  simp only [measureReal_univ_eq_one, add_sub_cancel_right]
  exact ENNReal.ofReal_le_ofReal hint_le

lemma kInf_self_eq_zero (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQsupp : Q (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hQm : ∫ y : ℝ, y ∂Q < 1) :
    kInf Q (∫ y : ℝ, y ∂Q) = 0 := by
  have hle_pos : ∀ r : ℝ, 0 < r → kInf Q (∫ y : ℝ, y ∂Q) ≤ ENNReal.ofReal r := by
    intro r hr
    let ε : ℝ := 1 - Real.exp (-r)
    have hexp_lt : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
    have hexp_pos : 0 < Real.exp (-r) := Real.exp_pos (-r)
    have hε0 : 0 < ε := by simp only [ε]; linarith
    have hε1 : ε < 1 := by simp only [ε]; linarith
    have h1mε : 1 - ε = Real.exp (-r) := by simp only [ε]; ring
    let P := ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Measure.dirac (1 : ℝ)
    obtain ⟨hPprob, hkl⟩ := klDiv_convex_combo_le Q hε0 hε1
    have hPsupp : P (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      have h1 : Measure.dirac (1 : ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
        dirac_supp01 (by norm_num)
      simp [P, hQsupp, h1]
    have hPmean : ∫ y : ℝ, y ∂Q < ∫ y : ℝ, y ∂P := by
      have hintQ : Integrable (fun y : ℝ => y) (ENNReal.ofReal (1 - ε) • Q) :=
        (integrable_id_of_supp01 Q hQsupp).smul_measure ENNReal.ofReal_ne_top
      have hintD : Integrable (fun y : ℝ => y) (ENNReal.ofReal ε • Measure.dirac (1 : ℝ)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      rw [show ∫ y : ℝ, y ∂P = (1 - ε) * (∫ y : ℝ, y ∂Q) + ε * 1 by
        simp only [P]
        rw [integral_add_measure hintQ hintD, integral_smul_measure, integral_smul_measure,
          integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1.le),
          ENNReal.toReal_ofReal hε0.le, smul_eq_mul, smul_eq_mul]]
      nlinarith
    have hmem : klDiv Q P ∈ { d : ℝ≥0∞ | ∃ P' : Measure ℝ,
        IsProbabilityMeasure P' ∧ P' (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
        ∫ y : ℝ, y ∂Q < ∫ y, y ∂P' ∧ d = klDiv Q P' } :=
      ⟨P, hPprob, hPsupp, hPmean, rfl⟩
    calc kInf Q (∫ y : ℝ, y ∂Q)
        ≤ klDiv Q P := csInf_le (OrderBot.bddBelow _) hmem
      _ ≤ ENNReal.ofReal (-Real.log (1 - ε)) := hkl
      _ = ENNReal.ofReal r := by rw [h1mε, Real.log_exp, neg_neg]
  by_contra hne
  by_cases htop : kInf Q (∫ y : ℝ, y ∂Q) = ∞
  · have h1 := hle_pos 1 one_pos
    rw [htop, top_le_iff] at h1
    exact ENNReal.ofReal_ne_top h1
  · have hpos : 0 < (kInf Q (∫ y : ℝ, y ∂Q)).toReal :=
      ENNReal.toReal_pos hne htop
    have hhalf := hle_pos ((kInf Q (∫ y : ℝ, y ∂Q)).toReal / 2) (half_pos hpos)
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhalf
    rw [ENNReal.toReal_ofReal (half_pos hpos).le] at hto
    linarith

lemma klUcbIndex_ge_mean (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQsupp : Q (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hQm : ∫ y : ℝ, y ∂Q < 1)
    {h : ℝ} :
    ∫ y : ℝ, y ∂Q ≤ klUcbIndex Q h := by
  unfold klUcbIndex
  have hm0 : 0 ≤ ∫ y : ℝ, y ∂Q := integral_id_nonneg_of_supp01 Q hQsupp
  have hmem : ∫ y : ℝ, y ∂Q ∈ { x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ kInf Q x ≤ ENNReal.ofReal h } := by
    refine ⟨⟨hm0, hQm.le⟩, ?_⟩
    rw [kInf_self_eq_zero Q hQsupp hQm]
    exact zero_le _
  have hbdd : BddAbove { x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ kInf Q x ≤ ENNReal.ofReal h } :=
    ⟨1, fun _ hx => hx.1.2⟩
  exact le_csSup hbdd hmem

lemma empiricalLaw_const {x : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) {m : ℝ}
    (hx : ∀ i < n, x i = m) :
    empiricalLaw x n = Measure.dirac m := by
  unfold empiricalLaw
  have hsum : ∑ i ∈ Finset.range n, Measure.dirac (x i) = (n : ℝ≥0∞) • Measure.dirac m := by
    calc ∑ i ∈ Finset.range n, Measure.dirac (x i)
        = ∑ _i ∈ Finset.range n, Measure.dirac m := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hx i (Finset.mem_range.mp hi)]
      _ = n • Measure.dirac m := by simp
      _ = (n : ℝ≥0∞) • Measure.dirac m := by
          ext s _
          simp
  rw [hsum, smul_smul, ENNReal.inv_mul_cancel (by positivity) (by simp), one_smul]

lemma empiricalMean_const {x : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) {m : ℝ}
    (hx : ∀ i < n, x i = m) :
    empiricalMean x n = m := by
  unfold empiricalMean
  have hsum : ∑ i ∈ Finset.range n, x i = (n : ℝ) * m := by
    calc ∑ i ∈ Finset.range n, x i
        = ∑ _i ∈ Finset.range n, m := by
          refine Finset.sum_congr rfl fun i hi => ?_
          exact hx i (Finset.mem_range.mp hi)
      _ = (n : ℝ) * m := by simp
  rw [hsum]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [hn0]

lemma klUcbSwitchIndex_const_ge (T K n : ℕ) (hn : 1 ≤ n) {m : ℝ}
    (hm : m ∈ Set.Ico (0 : ℝ) 1) {x : ℕ → ℝ} (hx : ∀ i < n, x i = m) :
    m ≤ klUcbSwitchIndex T K x n := by
  unfold klUcbSwitchIndex
  split_ifs
  · rw [empiricalLaw_const hn hx]
    have hdom := klUcbIndex_ge_mean (Measure.dirac m) (dirac_supp01 (Set.Ico_subset_Icc_self hm))
      (by simpa [integral_dirac] using hm.2) (h := hLevel T K n)
    simpa [integral_dirac] using hdom
  · unfold mossIndex
    rw [empiricalMean_const hn hx]
    linarith [Real.sqrt_nonneg (hLevel T K n / 2)]

-- Pillar 3: Deterministic trapping lemma on E ∩ G.

lemma trapping_pullCount_le {K : ℕ} (hK : 4 ≤ K) (ω : RewardTape K (K ^ 3))
    (hArm2 : ∀ t : Fin (K ^ 3), ω ⟨1, by omega⟩ t = arm2Mean K)
    (hBad : empiricalMean (rewardAt ω ⟨0, by omega⟩) (K ^ 2) < arm2Mean K) :
    ∀ t : ℕ, t ≤ K ^ 3 → pullCounts (by omega : 0 < K) ω t ⟨0, by omega⟩ ≤ K ^ 2 := by
  have hKpos : 0 < K := by omega
  let a0 : Fin K := ⟨0, hKpos⟩
  let a1 : Fin K := ⟨1, by omega⟩
  suffices ∀ t : ℕ, t ≤ K ^ 3 → pullCounts hKpos ω t a0 ≤ K ^ 2 from this
  intro t ht
  induction t with
  | zero =>
    simp [pullCounts]
  | succ t ih =>
    have ht_le : t ≤ K ^ 3 := Nat.le_of_succ_le ht
    have ht_lt : t < K ^ 3 := Nat.lt_of_succ_le ht
    have hc_le : pullCounts hKpos ω t a0 ≤ K ^ 2 := ih ht_le
    simp only [pullCounts]
    by_cases hlt : pullCounts hKpos ω t a0 < K ^ 2
    · split_ifs <;> omega
    · have hceq : pullCounts hKpos ω t a0 = K ^ 2 := le_antisymm hc_le (not_lt.mp hlt)
      have ht_ge_sq : K ^ 2 ≤ t := by
        rw [← hceq]
        exact pullCounts_le_time hKpos ω t a0
      have hK_le_sq : K ≤ K ^ 2 := by nlinarith
      have hnotltK : ¬ t < K := by omega
      have hstep : stepAction hKpos ω t (pullCounts hKpos ω t) =
          select hKpos (fun a => klUcbSwitchIndex (K ^ 3) K (rewardAt ω a) (pullCounts hKpos ω t a)) := by
        simp [stepAction, hnotltK]
      have hn1 : 1 ≤ pullCounts hKpos ω t a1 :=
        one_le_pullCounts_of_ge_K hKpos ω (le_trans hK_le_sq ht_ge_sq) a1
      have hc1_lt : pullCounts hKpos ω t a1 < K ^ 3 :=
        lt_of_le_of_lt (pullCounts_le_time hKpos ω t a1) ht_lt
      have hconst1 : ∀ i < pullCounts hKpos ω t a1, rewardAt ω a1 i = arm2Mean K := by
        intro i hi
        have hiT : i < K ^ 3 := lt_trans hi hc1_lt
        rw [rewardAt, dif_pos hiT]
        exact hArm2 ⟨i, hiT⟩
      have hU1 : arm2Mean K ≤
          klUcbSwitchIndex (K ^ 3) K (rewardAt ω a1) (pullCounts hKpos ω t a1) :=
        klUcbSwitchIndex_const_ge (K ^ 3) K (pullCounts hKpos ω t a1) hn1
          (arm2Mean_mem_Ico hK) hconst1
      have hU0 : klUcbSwitchIndex (K ^ 3) K (rewardAt ω a0) (pullCounts hKpos ω t a0) <
          arm2Mean K := by
        rw [hceq, klUcbSwitchIndex_at_sq hK]
        exact hBad
      have hne : a0 ≠ stepAction hKpos ω t (pullCounts hKpos ω t) := by
        intro heq
        have hle := le_select_val hKpos
          (fun a => klUcbSwitchIndex (K ^ 3) K (rewardAt ω a) (pullCounts hKpos ω t a)) a1
        rw [← hstep, ← heq] at hle
        linarith
      rw [if_neg hne, hceq]
      simp

lemma pointwise_regret_lower_bound {K : ℕ} (hK : 4 ≤ K) (ω : RewardTape K (K ^ 3))
    (hArm2 : ∀ t : Fin (K ^ 3), ω ⟨1, by omega⟩ t = arm2Mean K)
    (hBad : empiricalMean (rewardAt ω ⟨0, by omega⟩) (K ^ 2) < arm2Mean K) :
    (K : ℝ) * ((K : ℝ) - 1) / 4 ≤
      ∑ a : Fin K, gap (by omega : 0 < K) (counterexampleInstance K hK) a *
        (pullCounts (by omega : 0 < K) ω (K ^ 3) a : ℝ) := by
  let hKpos : 0 < K := by omega
  let a0 : Fin K := ⟨0, hKpos⟩
  have hN0 : pullCounts hKpos ω (K ^ 3) a0 ≤ K ^ 2 :=
    trapping_pullCount_le hK ω hArm2 hBad (K ^ 3) le_rfl
  have hsumN : ∑ a : Fin K, (pullCounts hKpos ω (K ^ 3) a : ℝ) = ((K ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast pullCounts_sum hKpos ω (K ^ 3)
  have hKposR : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hK4R : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hgap_ge : ∀ a ∈ Finset.univ.erase a0,
      1 / (4 * (K : ℝ)) ≤ gap hKpos (counterexampleInstance K hK) a := by
    intro a ha
    have hne : a ≠ a0 := Finset.ne_of_mem_erase ha
    have hval0 : a.val ≠ 0 := by intro h; apply hne; exact Fin.ext h
    rw [counterexample_gap hK a, if_neg hval0]
    split_ifs
    · exact le_rfl
    · have : (2 : ℝ) ≤ 4 * (K : ℝ) := by linarith
      rw [one_div_le_one_div (by positivity) (by positivity)]
      exact this
  have hgap0 : gap hKpos (counterexampleInstance K hK) a0 = 0 := by
    rw [counterexample_gap hK a0]
    simp [a0]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun a : Fin K => gap hKpos (counterexampleInstance K hK) a *
      (pullCounts hKpos ω (K ^ 3) a : ℝ))
    (Finset.mem_univ a0)
  have hsplitN := Finset.add_sum_erase Finset.univ
    (fun a : Fin K => (pullCounts hKpos ω (K ^ 3) a : ℝ))
    (Finset.mem_univ a0)
  have hsum_rest : ∑ a ∈ Finset.univ.erase a0, (pullCounts hKpos ω (K ^ 3) a : ℝ) =
      (K : ℝ) ^ 3 - (pullCounts hKpos ω (K ^ 3) a0 : ℝ) := by
    have : (pullCounts hKpos ω (K ^ 3) a0 : ℝ) +
        ∑ a ∈ Finset.univ.erase a0, (pullCounts hKpos ω (K ^ 3) a : ℝ) = (K : ℝ) ^ 3 := by
      rw [hsumN] at hsplitN
      simpa using hsplitN
    linarith
  have hN0R : (pullCounts hKpos ω (K ^ 3) a0 : ℝ) ≤ (K : ℝ) ^ 2 := by
    exact_mod_cast hN0
  calc (K : ℝ) * ((K : ℝ) - 1) / 4
      = 1 / (4 * (K : ℝ)) * ((K : ℝ) ^ 3 - (K : ℝ) ^ 2) := by
        field_simp [hKposR.ne']
    _ ≤ 1 / (4 * (K : ℝ)) * ((K : ℝ) ^ 3 - (pullCounts hKpos ω (K ^ 3) a0 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ∑ a ∈ Finset.univ.erase a0, 1 / (4 * (K : ℝ)) * (pullCounts hKpos ω (K ^ 3) a : ℝ) := by
        rw [← Finset.mul_sum, hsum_rest]
    _ ≤ ∑ a ∈ Finset.univ.erase a0,
          gap hKpos (counterexampleInstance K hK) a * (pullCounts hKpos ω (K ^ 3) a : ℝ) := by
        refine Finset.sum_le_sum fun a ha => ?_
        exact mul_le_mul_of_nonneg_right (hgap_ge a ha) (Nat.cast_nonneg _)
    _ = ∑ a : Fin K,
          gap hKpos (counterexampleInstance K hK) a * (pullCounts hKpos ω (K ^ 3) a : ℝ) := by
        dsimp only at hsplit
        rw [← hsplit, hgap0, zero_mul, zero_add]

-- Pillar 4: Elementary central-binomial bound (Lemma 3) and binomial tail > 1/8.

lemma central_binom_step (m : ℕ) :
    Nat.choose (2 * m + 2) (m + 1) * (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
  have h1 : (2 * m + 2) * Nat.choose (2 * m + 1) m =
      Nat.choose (2 * m + 2) (m + 1) * (m + 1) :=
    Nat.succ_mul_choose_eq (2 * m + 1) m
  have h2 : (2 * m + 1) * Nat.choose (2 * m) m =
      Nat.choose (2 * m + 1) (m + 1) * (m + 1) :=
    Nat.succ_mul_choose_eq (2 * m) m
  have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    have := Nat.choose_symm (n := 2 * m + 1) (k := m + 1) (by omega)
    simpa [show 2 * m + 1 - (m + 1) = m by omega] using this.symm
  rw [hsymm] at h2
  have h3 : Nat.choose (2 * m + 2) (m + 1) * (m + 1) * (m + 1) =
      2 * (2 * m + 1) * Nat.choose (2 * m) m * (m + 1) := by
    calc Nat.choose (2 * m + 2) (m + 1) * (m + 1) * (m + 1)
        = (2 * m + 2) * (Nat.choose (2 * m + 1) m * (m + 1)) := by
          rw [← h1]; ring
      _ = (2 * m + 2) * ((2 * m + 1) * Nat.choose (2 * m) m) := by
          rw [← h2]
      _ = 2 * (2 * m + 1) * Nat.choose (2 * m) m * (m + 1) := by ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) h3

lemma central_binom_sq_mul_le (m : ℕ) :
    (Nat.choose (2 * m) m) ^ 2 * (2 * m + 1) ≤ 4 ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := central_binom_step m
    have hquad : (2 * m + 1) * (2 * m + 3) ≤ (2 * m + 2) ^ 2 := by nlinarith
    have hmul : (Nat.choose (2 * m + 2) (m + 1)) ^ 2 * (2 * m + 3) * (m + 1) ^ 2 ≤
        4 ^ (2 * (m + 1)) * (m + 1) ^ 2 := by
      calc (Nat.choose (2 * m + 2) (m + 1)) ^ 2 * (2 * m + 3) * (m + 1) ^ 2
          = (Nat.choose (2 * m + 2) (m + 1) * (m + 1)) ^ 2 * (2 * m + 3) := by ring
        _ = (2 * (2 * m + 1) * Nat.choose (2 * m) m) ^ 2 * (2 * m + 3) := by rw [hstep]
        _ = 4 * ((2 * m + 1) * (2 * m + 3)) * ((Nat.choose (2 * m) m) ^ 2 * (2 * m + 1)) := by
            ring
        _ ≤ 4 * (2 * m + 2) ^ 2 * 4 ^ (2 * m) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hquad) ih
        _ = 4 ^ (2 * (m + 1)) * (m + 1) ^ 2 := by
            rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
            ring
    have hpos : 0 < (m + 1) ^ 2 := by positivity
    simpa [show 2 * (m + 1) = 2 * m + 2 by ring] using
      Nat.le_of_mul_le_mul_right hmul hpos

lemma central_binom_le_inv_sqrt (m : ℕ) :
    (Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m) ≤ 1 / Real.sqrt (2 * (m : ℝ) + 1) := by
  have h1 : (0 : ℝ) < Real.sqrt (2 * (m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
  rw [div_le_div_iff₀ h2 h1, one_mul]
  have hsq : ((Nat.choose (2 * m) m : ℝ) * Real.sqrt (2 * (m : ℝ) + 1)) ^ 2 ≤
      ((2 : ℝ) ^ (2 * m)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (2 * m) 2, pow_mul]
    norm_num
    exact_mod_cast central_binom_sq_mul_le m
  exact le_of_sq_le_sq hsq (by positivity)

def trueCount {n : ℕ} (p : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => p i = true)).card

lemma sum_bitReward_eq_trueCount {n : ℕ} (p : Fin n → Bool) :
    ∑ i : Fin n, bitReward (p i) = (trueCount p : ℝ) := by
  unfold bitReward trueCount
  simp [Finset.sum_boole]

lemma trueCount_not {n : ℕ} (p : Fin n → Bool) :
    trueCount (fun i => !(p i)) + trueCount p = n := by
  unfold trueCount
  dsimp only
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => (!p i) = true))
      (Finset.univ.filter (fun i : Fin n => p i = true)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    simp [h2] at h1
  have hunion : Finset.univ.filter (fun i : Fin n => (!p i) = true) ∪
      Finset.univ.filter (fun i : Fin n => p i = true) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases p i <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

lemma card_filter_trueCount (n k : ℕ) :
    (Finset.univ.filter (fun p : Fin n → Bool => trueCount p = k)).card = Nat.choose n k := by
  have hbij : (Finset.univ.filter (fun p : Fin n → Bool => trueCount p = k)).card =
      ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    refine Finset.card_bij
      (fun (p : Fin n → Bool) _ => Finset.univ.filter (fun i : Fin n => p i = true))
      ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hp.2⟩
    · intro p₁ _ p₂ _ heq
      funext i
      have hiff : p₁ i = true ↔ p₂ i = true := by
        dsimp only at heq
        have hm : i ∈ Finset.univ.filter (fun j : Fin n => p₁ j = true) ↔
            i ∈ Finset.univ.filter (fun j : Fin n => p₂ j = true) := by rw [heq]
        simpa using hm
      cases h1 : p₁ i <;> cases h2 : p₂ i <;> simp [h1, h2] at hiff ⊢
    · intro A hA
      rw [Finset.mem_powersetCard] at hA
      refine ⟨fun i => decide (i ∈ A), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold trueCount
        convert hA.2 using 2
        ext i
        simp
      · ext i
        simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma bad_prefix_fraction_gt_one_eighth {K : ℕ} (hK : 4 ≤ K) (hEven : Even K) :
    (1 / 8 : ℝ) <
      ((Finset.univ.filter (fun p : Fin (K ^ 2) → Bool =>
        (∑ i : Fin (K ^ 2), bitReward (p i)) / ((K ^ 2 : ℕ) : ℝ) < arm2Mean K)).card : ℝ) /
      (2 : ℝ) ^ (K ^ 2) := by
  obtain ⟨r, hr⟩ := hEven
  let s : ℕ := 2 * r ^ 2
  have hKsq : K ^ 2 = 2 * s := by
    dsimp only [s]
    rw [hr]
    ring
  have hs_ge : K / 4 ≤ s := by
    have h2r : 2 ≤ r := by omega
    have hdiv : K / 4 ≤ K := Nat.div_le_self K 4
    dsimp only [s]
    nlinarith
  have hpred : ∀ p : Fin (K ^ 2) → Bool,
      ((∑ i : Fin (K ^ 2), bitReward (p i)) / ((K ^ 2 : ℕ) : ℝ) < arm2Mean K) ↔
      4 * trueCount p + K < 4 * s := by
    intro p
    rw [sum_bitReward_eq_trueCount]
    unfold arm2Mean
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hKsqR : ((K ^ 2 : ℕ) : ℝ) = 2 * (s : ℝ) := by exact_mod_cast hKsq
    have hKsqPos : (0 : ℝ) < ((K ^ 2 : ℕ) : ℝ) := by positivity
    constructor
    · intro h
      have hmul : (trueCount p : ℝ) * (4 * (K : ℝ)) <
          (1 / 2 - 1 / (4 * (K : ℝ))) * ((K ^ 2 : ℕ) : ℝ) * (4 * (K : ℝ)) := by
        have h1 := (div_lt_iff₀ hKsqPos).mp h
        exact mul_lt_mul_of_pos_right h1 (by positivity)
      have hsimp : (1 / 2 - 1 / (4 * (K : ℝ))) * ((K ^ 2 : ℕ) : ℝ) * (4 * (K : ℝ)) =
          (2 * (K : ℝ) ^ 2 - (K : ℝ)) * (K : ℝ) := by
        push_cast
        field_simp [hKpos.ne']
        ring
      rw [hsimp] at hmul
      have hlin : (4 * (trueCount p : ℝ) + (K : ℝ)) * (K : ℝ) < (4 * (s : ℝ)) * (K : ℝ) := by
        have : (K : ℝ) ^ 2 = 2 * (s : ℝ) := by exact_mod_cast hKsq
        nlinarith
      have hreal : (4 * (trueCount p : ℝ) + (K : ℝ)) < 4 * (s : ℝ) :=
        lt_of_mul_lt_mul_right hlin hKpos.le
      exact_mod_cast hreal
    · intro h
      have hreal : (4 * (trueCount p : ℝ) + (K : ℝ)) < 4 * (s : ℝ) := by exact_mod_cast h
      rw [div_lt_iff₀ hKsqPos]
      have hKsq' : (K : ℝ) ^ 2 = 2 * (s : ℝ) := by exact_mod_cast hKsq
      have hmul : (trueCount p : ℝ) * (4 * (K : ℝ)) <
          (1 / 2 - 1 / (4 * (K : ℝ))) * ((K ^ 2 : ℕ) : ℝ) * (4 * (K : ℝ)) := by
        have : (1 / 2 - 1 / (4 * (K : ℝ))) * ((K ^ 2 : ℕ) : ℝ) * (4 * (K : ℝ)) =
            (4 * (s : ℝ) - (K : ℝ)) * (K : ℝ) := by
          push_cast
          field_simp [hKpos.ne']
          linarith
        rw [this]
        nlinarith
      exact lt_of_mul_lt_mul_right hmul (by positivity)
  let Bneg := Finset.univ.filter (fun p : Fin (K ^ 2) → Bool => 4 * trueCount p + K < 4 * s)
  let Bmid := Finset.univ.filter (fun p : Fin (K ^ 2) → Bool =>
    4 * s ≤ 4 * trueCount p + K ∧ 4 * trueCount p ≤ 4 * s + K)
  let Bpos := Finset.univ.filter (fun p : Fin (K ^ 2) → Bool => 4 * s + K < 4 * trueCount p)
  have hBneg_eq : Finset.univ.filter (fun p : Fin (K ^ 2) → Bool =>
      (∑ i : Fin (K ^ 2), bitReward (p i)) / ((K ^ 2 : ℕ) : ℝ) < arm2Mean K) = Bneg := by
    ext p
    simp only [Bneg, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hpred p
  rw [hBneg_eq]
  have hBneg_pos : Bneg.card = Bpos.card := by
    refine Finset.card_bij (fun (p : Fin (K ^ 2) → Bool) _ => fun i => !(p i)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      dsimp only
      have hnot := trueCount_not p
      exact ⟨Finset.mem_univ _, by omega⟩
    · intro p₁ _ p₂ _ heq
      funext i
      have hi : (!p₁ i) = (!p₂ i) := congrFun heq i
      cases h1 : p₁ i <;> cases h2 : p₂ i <;> simp [h1, h2] at hi ⊢
    · intro q hq
      rw [Finset.mem_filter] at hq
      refine ⟨fun i => !(q i), ?_, ?_⟩
      · rw [Finset.mem_filter]
        have hnot := trueCount_not q
        exact ⟨Finset.mem_univ _, by omega⟩
      · funext i
        simp
  have hpart : Bneg.card + Bmid.card + Bpos.card = 2 ^ (K ^ 2) := by
    have hd1 : Disjoint Bneg Bmid := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      omega
    have hd2 : Disjoint (Bneg ∪ Bmid) Bpos := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Bneg, Bmid, Bpos, Finset.mem_union, Finset.mem_filter] at hp1 hp2
      rcases hp1 with ⟨_, h1⟩ | ⟨_, h1, h2⟩ <;> omega
    have hunion : Bneg ∪ Bmid ∪ Bpos = Finset.univ := by
      ext p
      simp only [Bneg, Bmid, Bpos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hunion,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have htotal : 2 * Bneg.card + Bmid.card = 2 ^ (K ^ 2) := by omega
  have hBmid_sub : Bmid ⊆ (Finset.Icc (s - K / 4) (s + K / 4)).biUnion
      (fun k => Finset.univ.filter (fun p : Fin (K ^ 2) → Bool => trueCount p = k)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_biUnion]
    refine ⟨trueCount p, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩⟩
    rw [Finset.mem_Icc]
    omega
  have hBmid_card : Bmid.card ≤ (2 * (K / 4) + 1) * Nat.choose (2 * s) s := by
    calc Bmid.card
        ≤ ((Finset.Icc (s - K / 4) (s + K / 4)).biUnion
            (fun k => Finset.univ.filter (fun p : Fin (K ^ 2) → Bool => trueCount p = k))).card :=
          Finset.card_le_card hBmid_sub
      _ ≤ ∑ k ∈ Finset.Icc (s - K / 4) (s + K / 4),
            (Finset.univ.filter (fun p : Fin (K ^ 2) → Bool => trueCount p = k)).card :=
          Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.Icc (s - K / 4) (s + K / 4), Nat.choose (K ^ 2) k := by
          refine Finset.sum_congr rfl fun k _ => card_filter_trueCount (K ^ 2) k
      _ ≤ ∑ _k ∈ Finset.Icc (s - K / 4) (s + K / 4), Nat.choose (2 * s) s := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [hKsq]
          simpa [Nat.mul_div_cancel_left s (by norm_num : 0 < 2)] using
            Nat.choose_le_middle k (2 * s)
      _ = (Finset.Icc (s - K / 4) (s + K / 4)).card * Nat.choose (2 * s) s := by simp
      _ = (2 * (K / 4) + 1) * Nat.choose (2 * s) s := by
          rw [Nat.card_Icc]
          congr 1
          omega
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (K ^ 2) := by positivity
  have hmid_lt : (Bmid.card : ℝ) / (2 : ℝ) ^ (K ^ 2) < 3 / 4 := by
    have hK4R : (4 : ℝ) ≤ K := by exact_mod_cast hK
    have hKpos : (0 : ℝ) < K := by linarith
    have hdiv_le : 2 * ((K / 4 : ℕ) : ℝ) + 1 ≤ (K : ℝ) / 2 + 1 := by
      have hnat : 4 * (K / 4) ≤ K := Nat.mul_div_le K 4
      have hnatR : (4 : ℝ) * ((K / 4 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hnat
      linarith
    have hsqrt_gt : (K : ℝ) < Real.sqrt (2 * (s : ℝ) + 1) := by
      have h2s : 2 * (s : ℝ) = (K : ℝ) ^ 2 := by exact_mod_cast hKsq.symm
      rw [h2s]
      exact (Real.lt_sqrt hKpos.le).mpr (by linarith)
    have hBmidR : (Bmid.card : ℝ) ≤ ((2 * (K / 4) + 1 : ℕ) : ℝ) * (Nat.choose (2 * s) s : ℝ) := by
      exact_mod_cast hBmid_card
    calc (Bmid.card : ℝ) / (2 : ℝ) ^ (K ^ 2)
        ≤ (((2 * (K / 4) + 1 : ℕ) : ℝ) * (Nat.choose (2 * s) s : ℝ)) / (2 : ℝ) ^ (2 * s) := by
          rw [show (2 : ℝ) ^ (K ^ 2) = (2 : ℝ) ^ (2 * s) by rw [hKsq]]
          exact div_le_div_of_nonneg_right hBmidR (by positivity)
      _ = ((2 * (K / 4) + 1 : ℕ) : ℝ) * ((Nat.choose (2 * s) s : ℝ) / (2 : ℝ) ^ (2 * s)) := by
          ring
      _ ≤ ((K : ℝ) / 2 + 1) * (1 / Real.sqrt (2 * (s : ℝ) + 1)) := by
          refine mul_le_mul ?_ (central_binom_le_inv_sqrt s) (by positivity) (by positivity)
          push_cast
          exact hdiv_le
      _ = ((K : ℝ) / 2 + 1) / Real.sqrt (2 * (s : ℝ) + 1) := by ring
      _ < ((K : ℝ) / 2 + 1) / (K : ℝ) := by
          exact div_lt_div_of_pos_left (by positivity) hKpos hsqrt_gt
      _ = 1 / 2 + 1 / (K : ℝ) := by
          field_simp [hKpos.ne']
      _ ≤ 3 / 4 := by
          have : 1 / (K : ℝ) ≤ 1 / 4 := by
            rw [one_div_le_one_div hKpos (by positivity)]
            exact hK4R
          linarith
  have htotalR : 2 * ((Bneg.card : ℝ) / (2 : ℝ) ^ (K ^ 2)) +
      (Bmid.card : ℝ) / (2 : ℝ) ^ (K ^ 2) = 1 := by
    have hR : (2 * (Bneg.card : ℝ) + (Bmid.card : ℝ)) = (2 : ℝ) ^ (K ^ 2) := by
      exact_mod_cast htotal
    field_simp [h2pow_pos.ne']
    linarith
  linarith

-- Exact discrete representation of rewardLaw (counterexampleInstance K hK) T.

def embed (K T : ℕ) (b : Fin T → Bool) : RewardTape K T :=
  fun a t =>
    if a.val = 0 then bitReward (b t)
    else if a.val = 1 then arm2Mean K
    else 0

def discreteLaw (K T : ℕ) : Measure (RewardTape K T) :=
  ((2 ^ T : ℝ≥0∞)⁻¹) • ∑ b : Fin T → Bool, Measure.dirac (embed K T b)

lemma dirac_pi_univ {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)]
    (f : ∀ i, α i) (s : ∀ i, Set (α i)) (hs : ∀ i, MeasurableSet (s i)) :
    Measure.dirac f (Set.univ.pi s) = ∏ i : ι, Measure.dirac (f i) (s i) := by
  have hpi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  by_cases h : ∀ i, f i ∈ s i
  · have hf : f ∈ Set.univ.pi s := fun i _ => h i
    rw [Measure.dirac_apply' f hpi, Set.indicator_of_mem hf, Pi.one_apply]
    symm
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Measure.dirac_apply' (f i) (hs i), Set.indicator_of_mem (h i), Pi.one_apply]
  · push_neg at h
    obtain ⟨i₀, hi₀⟩ := h
    have hf : f ∉ Set.univ.pi s := fun hf => hi₀ (hf i₀ (Set.mem_univ _))
    rw [Measure.dirac_apply' f hpi, Set.indicator_of_notMem hf]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [Measure.dirac_apply' (f i₀) (hs i₀), Set.indicator_of_notMem hi₀]

lemma pi_dirac_const (T : ℕ) (c : ℝ) :
    Measure.pi (fun _ : Fin T => Measure.dirac c) = Measure.dirac (fun _ : Fin T => c) := by
  refine Measure.pi_eq fun s hs => ?_
  exact dirac_pi_univ (fun _ : Fin T => c) s hs

lemma pi_bernHalf (T : ℕ) :
    Measure.pi (fun _ : Fin T => bernHalf) =
      ((2 ^ T : ℝ≥0∞)⁻¹) • ∑ b : Fin T → Bool, Measure.dirac (fun t => bitReward (b t)) := by
  haveI : IsProbabilityMeasure bernHalf := bernHalf_isProb
  refine Measure.pi_eq fun s hs => ?_
  simp only [Measure.smul_apply, Measure.finset_sum_apply, smul_eq_mul]
  have h1 : ∑ b : Fin T → Bool, Measure.dirac (fun t => bitReward (b t)) (Set.univ.pi s) =
      ∏ t : Fin T, (Measure.dirac 0 (s t) + Measure.dirac 1 (s t)) := by
    calc ∑ b : Fin T → Bool, Measure.dirac (fun t => bitReward (b t)) (Set.univ.pi s)
        = ∑ b : Fin T → Bool, ∏ t : Fin T, Measure.dirac (bitReward (b t)) (s t) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          exact dirac_pi_univ (fun t => bitReward (b t)) s hs
      _ = ∏ t : Fin T, ∑ x : Bool, Measure.dirac (bitReward x) (s t) :=
          (Fintype.prod_sum (fun t x => Measure.dirac (bitReward x) (s t))).symm
      _ = ∏ t : Fin T, (Measure.dirac 0 (s t) + Measure.dirac 1 (s t)) := by
          refine Finset.prod_congr rfl fun t _ => ?_
          simp [bitReward, add_comm]
  rw [h1]
  have hpow : ((2 ^ T : ℝ≥0∞)⁻¹) = ∏ _t : Fin T, (2 : ℝ≥0∞)⁻¹ := by
    simp [ENNReal.inv_pow]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp [bernHalf, mul_add]

lemma rewardLaw_counterexample {K : ℕ} (hK : 4 ≤ K) (T : ℕ) :
    rewardLaw (counterexampleInstance K hK) T = discreteLaw K T := by
  unfold rewardLaw discreteLaw
  refine Measure.pi_eq fun s hs => ?_
  let a0 : Fin K := ⟨0, by omega⟩
  simp only [Measure.smul_apply, Measure.finset_sum_apply, smul_eq_mul]
  have hconst : ∀ a ∈ Finset.univ.erase a0, ∀ b : Fin T → Bool,
      embed K T b a = (if a.val = 1 then fun _ => arm2Mean K else fun _ => 0) := by
    intro a ha b
    have hne : a ≠ a0 := Finset.ne_of_mem_erase ha
    have hv0 : a.val ≠ 0 := by intro h; apply hne; exact Fin.ext h
    funext t
    simp only [embed, hv0, ↓reduceIte]
    split_ifs <;> rfl
  have hconst_pi : ∀ a ∈ Finset.univ.erase a0,
      Measure.pi (fun _ : Fin T => (counterexampleInstance K hK).ν a) (s a) =
        Measure.dirac (if a.val = 1 then fun _ => arm2Mean K else fun _ => 0) (s a) := by
    intro a ha
    have hne : a ≠ a0 := Finset.ne_of_mem_erase ha
    have hv0 : a.val ≠ 0 := by intro h; apply hne; exact Fin.ext h
    unfold counterexampleInstance
    dsimp only
    rw [if_neg hv0]
    split_ifs <;> rw [pi_dirac_const]
  have hsum : ∑ b : Fin T → Bool, Measure.dirac (embed K T b) (Set.univ.pi s) =
      (∑ b : Fin T → Bool, Measure.dirac (fun t => bitReward (b t)) (s a0)) *
        ∏ a ∈ Finset.univ.erase a0,
          Measure.dirac (if a.val = 1 then fun _ => arm2Mean K else fun _ => 0) (s a) := by
    calc ∑ b : Fin T → Bool, Measure.dirac (embed K T b) (Set.univ.pi s)
        = ∑ b : Fin T → Bool, ∏ a : Fin K, Measure.dirac (embed K T b a) (s a) := by
          refine Finset.sum_congr rfl fun b _ => dirac_pi_univ (embed K T b) s hs
      _ = ∑ b : Fin T → Bool,
            Measure.dirac (fun t => bitReward (b t)) (s a0) *
              ∏ a ∈ Finset.univ.erase a0,
                Measure.dirac (if a.val = 1 then fun _ => arm2Mean K else fun _ => 0) (s a) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.mul_prod_erase Finset.univ
            (fun a : Fin K => Measure.dirac (embed K T b a) (s a)) (Finset.mem_univ a0)]
          have ha0_eq : embed K T b a0 = fun t => bitReward (b t) := by
            funext t
            simp [embed, a0]
          rw [ha0_eq]
          congr 1
          refine Finset.prod_congr rfl fun a ha => ?_
          rw [hconst a ha b]
      _ = (∑ b : Fin T → Bool, Measure.dirac (fun t => bitReward (b t)) (s a0)) *
            ∏ a ∈ Finset.univ.erase a0,
              Measure.dirac (if a.val = 1 then fun _ => arm2Mean K else fun _ => 0) (s a) := by
          rw [Finset.sum_mul]
  rw [hsum, ← mul_assoc]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0)]
  congr 1
  · have hnu0 : (counterexampleInstance K hK).ν a0 = bernHalf := by
      simp [counterexampleInstance, a0]
    rw [hnu0, pi_bernHalf]
    simp
  · refine Finset.prod_congr rfl fun a ha => (hconst_pi a ha).symm

lemma integral_rewardLaw_counterexample {K : ℕ} (hK : 4 ≤ K) (T : ℕ)
    (f : RewardTape K T → ℝ) :
    ∫ ω, f ω ∂(rewardLaw (counterexampleInstance K hK) T) =
      (∑ b : Fin T → Bool, f (embed K T b)) / (2 : ℝ) ^ T := by
  rw [rewardLaw_counterexample hK T, discreteLaw, integral_smul_measure]
  have hint : ∀ b ∈ (Finset.univ : Finset (Fin T → Bool)),
      Integrable f (Measure.dirac (embed K T b)) :=
    fun b _ => integrable_dirac (by simp)
  rw [integral_finset_sum_measure hint]
  simp only [integral_dirac, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, inv_mul_eq_div]

lemma measure_rewardLaw_counterexample {K : ℕ} (hK : 4 ≤ K) (T : ℕ)
    (A : Set (RewardTape K T)) [DecidablePred (fun b : Fin T → Bool => embed K T b ∈ A)] :
    (rewardLaw (counterexampleInstance K hK) T A).toReal =
      ((Finset.univ.filter (fun b : Fin T → Bool => embed K T b ∈ A)).card : ℝ) / (2 : ℝ) ^ T := by
  rw [rewardLaw_counterexample hK T, discreteLaw]
  simp only [Measure.smul_apply, Measure.finset_sum_apply, smul_eq_mul]
  have hsum : ∑ b : Fin T → Bool, Measure.dirac (embed K T b) A =
      ((Finset.univ.filter (fun b : Fin T → Bool => embed K T b ∈ A)).card : ℝ≥0∞) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : embed K T b ∈ A
    · simp [h]
    · simp [h]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, ENNReal.toReal_natCast, inv_mul_eq_div]

-- Lifting the prefix fraction from Fin (K^2) → Bool to Fin (K^3) → Bool.

lemma filter_prefix_fraction {n T : ℕ} (hnT : n ≤ T)
    (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    ((Finset.univ.filter (fun b : Fin T → Bool =>
        P (fun i : Fin n => b ⟨i.val, lt_of_lt_of_le i.isLt hnT⟩))).card : ℝ) / (2 : ℝ) ^ T =
      ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ n := by
  have hadd : n + (T - n) = T := Nat.add_sub_of_le hnT
  let eFin : Fin n ⊕ Fin (T - n) ≃ Fin T := finSumFinEquiv.trans (finCongr hadd)
  let e : (Fin T → Bool) ≃ (Fin n → Bool) × (Fin (T - n) → Bool) :=
    (Equiv.arrowCongr eFin (Equiv.refl Bool)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have he_fst : ∀ (b : Fin T → Bool) (i : Fin n),
      (e b).1 i = b ⟨i.val, lt_of_lt_of_le i.isLt hnT⟩ := by
    intro b i
    rfl
  have hcard : (Finset.univ.filter (fun b : Fin T → Bool =>
      P (fun i : Fin n => b ⟨i.val, lt_of_lt_of_le i.isLt hnT⟩))).card =
      ((Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin (T - n) → Bool))).card := by
    refine Finset.card_bij (fun (b : Fin T → Bool) _ => e b) ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_filter] at hb
      rw [Finset.mem_product]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      exact hb.2
    · intro b₁ _ b₂ _ heq
      exact e.injective heq
    · intro pq hpq
      rw [Finset.mem_product, Finset.mem_filter] at hpq
      refine ⟨e.symm pq, ?_, e.apply_symm_apply pq⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : (fun i : Fin n => e.symm pq ⟨i.val, lt_of_lt_of_le i.isLt hnT⟩) = pq.1 := by
        funext i
        rw [← he_fst (e.symm pq) i, e.apply_symm_apply]
      rw [h1]
      exact hpq.1.2
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  have hpow : (2 : ℝ) ^ T = (2 : ℝ) ^ n * (2 : ℝ) ^ (T - n) := by
    rw [← pow_add, hadd]
  rw [hpow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (T - n) := by positivity
  field_simp [hpos.ne']

def badEvent (K : ℕ) (hK : 4 ≤ K) : Set (RewardTape K (K ^ 3)) :=
  { ω | empiricalMean (rewardAt ω ⟨0, by omega⟩) (K ^ 2) < arm2Mean K }

lemma embed_mem_badEvent_iff {K : ℕ} (hK : 4 ≤ K) (b : Fin (K ^ 3) → Bool) :
    embed K (K ^ 3) b ∈ badEvent K hK ↔
      (∑ i : Fin (K ^ 2), bitReward (b ⟨i.val, lt_of_lt_of_le i.isLt (by nlinarith)⟩)) /
        ((K ^ 2 : ℕ) : ℝ) < arm2Mean K := by
  have hle : K ^ 2 ≤ K ^ 3 := by nlinarith
  unfold badEvent empiricalMean
  simp only [Set.mem_setOf_eq]
  have hsum : ∑ i ∈ Finset.range (K ^ 2), rewardAt (embed K (K ^ 3) b) ⟨0, by omega⟩ i =
      ∑ i : Fin (K ^ 2), bitReward (b ⟨i.val, lt_of_lt_of_le i.isLt hle⟩) := by
    calc ∑ i ∈ Finset.range (K ^ 2), rewardAt (embed K (K ^ 3) b) ⟨0, by omega⟩ i
        = ∑ i ∈ Finset.range (K ^ 2),
            if h : i < K ^ 3 then bitReward (b ⟨i, h⟩) else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hiT : i < K ^ 3 := lt_of_lt_of_le (Finset.mem_range.mp hi) hle
          simp [rewardAt, embed, hiT]
      _ = ∑ i : Fin (K ^ 2),
            if h : i.val < K ^ 3 then bitReward (b ⟨i.val, h⟩) else 0 :=
          (Fin.sum_univ_eq_sum_range
            (fun i => if h : i < K ^ 3 then bitReward (b ⟨i, h⟩) else 0) (K ^ 2)).symm
      _ = ∑ i : Fin (K ^ 2), bitReward (b ⟨i.val, lt_of_lt_of_le i.isLt hle⟩) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dif_pos (lt_of_lt_of_le i.isLt hle)]
  rw [hsum]

lemma prob_badEvent_gt_one_eighth {K : ℕ} (hK : 4 ≤ K) (hEven : Even K) :
    (1 / 8 : ℝ) <
      (rewardLaw (counterexampleInstance K hK) (K ^ 3) (badEvent K hK)).toReal := by
  classical
  rw [measure_rewardLaw_counterexample hK (K ^ 3) (badEvent K hK)]
  have hle : K ^ 2 ≤ K ^ 3 := by nlinarith
  have hfilt : Finset.univ.filter (fun b : Fin (K ^ 3) → Bool => embed K (K ^ 3) b ∈ badEvent K hK) =
      Finset.univ.filter (fun b : Fin (K ^ 3) → Bool =>
        (∑ i : Fin (K ^ 2), bitReward (b ⟨i.val, lt_of_lt_of_le i.isLt hle⟩)) /
          ((K ^ 2 : ℕ) : ℝ) < arm2Mean K) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact embed_mem_badEvent_iff hK b
  rw [hfilt]
  rw [filter_prefix_fraction hle (fun p : Fin (K ^ 2) → Bool =>
    (∑ i : Fin (K ^ 2), bitReward (p i)) / ((K ^ 2 : ℕ) : ℝ) < arm2Mean K)]
  exact bad_prefix_fraction_gt_one_eighth hK hEven

-- Pillar 5: Expected regret lower bound, exact sub-UCB denominator, and unbounded ratio.

lemma regret_lower_bound {K : ℕ} (hK : 4 ≤ K) (hEven : Even K) :
    3 * (K : ℝ) ^ 2 / 128 <
      pseudoRegret (by omega : 0 < K) (K ^ 3) (counterexampleInstance K hK) := by
  classical
  let hKpos : 0 < K := by omega
  let inst := counterexampleInstance K hK
  let Ebool : Finset (Fin (K ^ 3) → Bool) :=
    Finset.univ.filter (fun b => embed K (K ^ 3) b ∈ badEvent K hK)
  have hprob : (1 / 8 : ℝ) < (Ebool.card : ℝ) / (2 : ℝ) ^ (K ^ 3) := by
    have h := prob_badEvent_gt_one_eighth hK hEven
    rwa [measure_rewardLaw_counterexample hK (K ^ 3) (badEvent K hK)] at h
  have hreg_eq : pseudoRegret hKpos (K ^ 3) inst =
      (∑ b : Fin (K ^ 3) → Bool,
        ∑ a : Fin K, gap hKpos inst a *
          (pullCounts hKpos (embed K (K ^ 3) b) (K ^ 3) a : ℝ)) / (2 : ℝ) ^ (K ^ 3) := by
    unfold pseudoRegret expectedPulls
    calc ∑ a : Fin K, gap hKpos inst a *
          ∫ ω, (pullCounts hKpos ω (K ^ 3) a : ℝ) ∂rewardLaw inst (K ^ 3)
        = ∑ a : Fin K, gap hKpos inst a *
            ((∑ b : Fin (K ^ 3) → Bool,
              (pullCounts hKpos (embed K (K ^ 3) b) (K ^ 3) a : ℝ)) / (2 : ℝ) ^ (K ^ 3)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp only [inst]
          rw [integral_rewardLaw_counterexample hK (K ^ 3)]
      _ = ∑ a : Fin K, (∑ b : Fin (K ^ 3) → Bool,
            gap hKpos inst a * (pullCounts hKpos (embed K (K ^ 3) b) (K ^ 3) a : ℝ)) /
            (2 : ℝ) ^ (K ^ 3) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← mul_div_assoc, Finset.mul_sum]
      _ = (∑ b : Fin (K ^ 3) → Bool,
            ∑ a : Fin K, gap hKpos inst a *
              (pullCounts hKpos (embed K (K ^ 3) b) (K ^ 3) a : ℝ)) / (2 : ℝ) ^ (K ^ 3) := by
          rw [← Finset.sum_div, Finset.sum_comm]
  rw [hreg_eq]
  have hinner_nonneg : ∀ b : Fin (K ^ 3) → Bool,
      0 ≤ ∑ a : Fin K, gap hKpos inst a *
        (pullCounts hKpos (embed K (K ^ 3) b) (K ^ 3) a : ℝ) := by
    intro b
    refine Finset.sum_nonneg fun a _ =>
      mul_nonneg (counterexample_gap_nonneg hK a) (Nat.cast_nonneg _)
  have hinner_bad : ∀ b ∈ Ebool,
      (K : ℝ) * ((K : ℝ) - 1) / 4 ≤
        ∑ a : Fin K, gap hKpos inst a *
          (pullCounts hKpos (embed K (K ^ 3) b) (K ^ 3) a : ℝ) := by
    intro b hb
    have hmem : embed K (K ^ 3) b ∈ badEvent K hK := (Finset.mem_filter.mp hb).2
    refine pointwise_regret_lower_bound hK (embed K (K ^ 3) b) ?_ hmem
    intro t
    simp [embed]
  have hsum_ge : (Ebool.card : ℝ) * ((K : ℝ) * ((K : ℝ) - 1) / 4) ≤
      ∑ b : Fin (K ^ 3) → Bool,
        ∑ a : Fin K, gap hKpos inst a *
          (pullCounts hKpos (embed K (K ^ 3) b) (K ^ 3) a : ℝ) := by
    calc (Ebool.card : ℝ) * ((K : ℝ) * ((K : ℝ) - 1) / 4)
        = ∑ _b ∈ Ebool, ((K : ℝ) * ((K : ℝ) - 1) / 4) := by simp
      _ ≤ ∑ b ∈ Ebool, ∑ a : Fin K, gap hKpos inst a *
            (pullCounts hKpos (embed K (K ^ 3) b) (K ^ 3) a : ℝ) :=
          Finset.sum_le_sum hinner_bad
      _ ≤ ∑ b : Fin (K ^ 3) → Bool, ∑ a : Fin K, gap hKpos inst a *
            (pullCounts hKpos (embed K (K ^ 3) b) (K ^ 3) a : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg hinner_nonneg
  have hK4R : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hKK1_pos : (0 : ℝ) < (K : ℝ) * ((K : ℝ) - 1) / 4 := by nlinarith
  calc 3 * (K : ℝ) ^ 2 / 128
      ≤ (1 / 8 : ℝ) * ((K : ℝ) * ((K : ℝ) - 1) / 4) := by nlinarith
    _ < ((Ebool.card : ℝ) / (2 : ℝ) ^ (K ^ 3)) * ((K : ℝ) * ((K : ℝ) - 1) / 4) :=
        mul_lt_mul_of_pos_right hprob hKK1_pos
    _ = ((Ebool.card : ℝ) * ((K : ℝ) * ((K : ℝ) - 1) / 4)) / (2 : ℝ) ^ (K ^ 3) := by ring
    _ ≤ (∑ b : Fin (K ^ 3) → Bool,
          ∑ a : Fin K, gap hKpos inst a *
            (pullCounts hKpos (embed K (K ^ 3) b) (K ^ 3) a : ℝ)) / (2 : ℝ) ^ (K ^ 3) :=
        div_le_div_of_nonneg_right hsum_ge (by positivity)

lemma subUcbDenominator_counterexample {K : ℕ} (hK : 4 ≤ K) :
    subUcbDenominator (by omega : 0 < K) (K ^ 3) (counterexampleInstance K hK) =
      (6 * (K : ℝ) - 4) * (3 * Real.log (K : ℝ)) := by
  let hKpos : 0 < K := by omega
  let a0 : Fin K := ⟨0, hKpos⟩
  let a1 : Fin K := ⟨1, by omega⟩
  have hKposR : (0 : ℝ) < K := by exact_mod_cast hKpos
  unfold subUcbDenominator
  have hfilt : Finset.univ.filter (fun a : Fin K =>
      0 < gap hKpos (counterexampleInstance K hK) a) = Finset.univ.erase a0 := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    rw [counterexample_gap hK a]
    by_cases hv0 : a.val = 0
    · have ha : a = a0 := Fin.ext hv0
      simp [ha, a0]
    · have ha : a ≠ a0 := by intro h; apply hv0; exact congrArg Fin.val h
      rw [if_neg hv0]
      refine iff_of_true ?_ ha
      split_ifs <;> positivity
  rw [hfilt]
  have ha1_mem : a1 ∈ Finset.univ.erase a0 := by
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h
    have : (1 : ℕ) = 0 := congrArg Fin.val h
    omega
  rw [← Finset.add_sum_erase _ _ ha1_mem]
  have hlog : Real.log ((K ^ 3 : ℕ) : ℝ) = 3 * Real.log (K : ℝ) := by
    push_cast
    rw [Real.log_pow]
    ring
  have hterm1 : Real.log ((K ^ 3 : ℕ) : ℝ) /
      gap hKpos (counterexampleInstance K hK) a1 =
      4 * (K : ℝ) * (3 * Real.log (K : ℝ)) := by
    rw [hlog, counterexample_gap hK a1]
    simp only [a1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
    field_simp [hKposR.ne']
  have hrest : ∑ a ∈ (Finset.univ.erase a0).erase a1,
      Real.log ((K ^ 3 : ℕ) : ℝ) / gap hKpos (counterexampleInstance K hK) a =
      2 * ((K : ℝ) - 2) * (3 * Real.log (K : ℝ)) := by
    have hconst : ∀ a ∈ (Finset.univ.erase a0).erase a1,
        Real.log ((K ^ 3 : ℕ) : ℝ) / gap hKpos (counterexampleInstance K hK) a =
        2 * (3 * Real.log (K : ℝ)) := by
      intro a ha
      have hne1 : a ≠ a1 := Finset.ne_of_mem_erase ha
      have hne0 : a ≠ a0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
      have hv0 : a.val ≠ 0 := by intro h; apply hne0; exact Fin.ext h
      have hv1 : a.val ≠ 1 := by intro h; apply hne1; exact Fin.ext h
      rw [hlog, counterexample_gap hK a, if_neg hv0, if_neg hv1]
      ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const]
    have hcard : ((Finset.univ.erase a0).erase a1).card = K - 2 := by
      rw [Finset.card_erase_of_mem ha1_mem, Finset.card_erase_of_mem (Finset.mem_univ a0),
        Finset.card_univ, Fintype.card_fin]
      omega
    rw [hcard, nsmul_eq_mul]
    have hsub : ((K - 2 : ℕ) : ℝ) = (K : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ K)]
      norm_num
    rw [hsub]
    ring
  rw [hterm1, hrest]
  ring

lemma subUcbDenominator_bounds {K : ℕ} (hK : 4 ≤ K) :
    0 < subUcbDenominator (by omega : 0 < K) (K ^ 3) (counterexampleInstance K hK) ∧
    subUcbDenominator (by omega : 0 < K) (K ^ 3) (counterexampleInstance K hK) <
      18 * (K : ℝ) * Real.log (K : ℝ) := by
  rw [subUcbDenominator_counterexample hK]
  have hKgt1 : (1 : ℝ) < K := by exact_mod_cast (by omega : 1 < K)
  have hlog_pos : 0 < Real.log (K : ℝ) := Real.log_pos hKgt1
  have hK4R : (4 : ℝ) ≤ K := by exact_mod_cast hK
  constructor
  · nlinarith
  · nlinarith

lemma ratio_lower_bound {K : ℕ} (hK : 4 ≤ K) (hEven : Even K) :
    Real.sqrt (K : ℝ) / 1536 <
      pseudoRegret (by omega : 0 < K) (K ^ 3) (counterexampleInstance K hK) /
      subUcbDenominator (by omega : 0 < K) (K ^ 3) (counterexampleInstance K hK) := by
  let hKpos : 0 < K := by omega
  have hKposR : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hKgt1 : (1 : ℝ) < K := by exact_mod_cast (by omega : 1 < K)
  have hlog_pos : 0 < Real.log (K : ℝ) := Real.log_pos hKgt1
  have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKposR
  have hreg := regret_lower_bound hK hEven
  obtain ⟨hden_pos, hden_lt⟩ := subUcbDenominator_bounds hK
  have hlog_lt : Real.log (K : ℝ) < 2 * Real.sqrt (K : ℝ) := by
    have h1 : Real.log (K : ℝ) = 2 * Real.log (Real.sqrt (K : ℝ)) := by
      have hsq : (Real.sqrt (K : ℝ)) ^ 2 = (K : ℝ) := Real.sq_sqrt hKposR.le
      calc Real.log (K : ℝ)
          = Real.log ((Real.sqrt (K : ℝ)) ^ 2) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt (K : ℝ)) := by rw [Real.log_pow]; ring
    have h2 : Real.log (Real.sqrt (K : ℝ)) ≤ Real.sqrt (K : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    linarith
  have hstep1 : (K : ℝ) / (768 * Real.log (K : ℝ)) <
      pseudoRegret hKpos (K ^ 3) (counterexampleInstance K hK) /
      subUcbDenominator hKpos (K ^ 3) (counterexampleInstance K hK) := by
    calc (K : ℝ) / (768 * Real.log (K : ℝ))
        = (3 * (K : ℝ) ^ 2 / 128) / (18 * (K : ℝ) * Real.log (K : ℝ)) := by
          field_simp [hKposR.ne', hlog_pos.ne']
          ring
      _ < (3 * (K : ℝ) ^ 2 / 128) /
            subUcbDenominator hKpos (K ^ 3) (counterexampleInstance K hK) :=
          div_lt_div_of_pos_left (by positivity) hden_pos hden_lt
      _ < pseudoRegret hKpos (K ^ 3) (counterexampleInstance K hK) /
            subUcbDenominator hKpos (K ^ 3) (counterexampleInstance K hK) :=
          div_lt_div_of_pos_right hreg hden_pos
  have hstep2 : Real.sqrt (K : ℝ) / 1536 < (K : ℝ) / (768 * Real.log (K : ℝ)) := by
    have hsq : (Real.sqrt (K : ℝ)) ^ 2 = (K : ℝ) := Real.sq_sqrt hKposR.le
    calc Real.sqrt (K : ℝ) / 1536
        = (Real.sqrt (K : ℝ)) ^ 2 / (768 * (2 * Real.sqrt (K : ℝ))) := by
          field_simp [hsqrt_pos.ne']
          ring
      _ = (K : ℝ) / (768 * (2 * Real.sqrt (K : ℝ))) := by rw [hsq]
      _ < (K : ℝ) / (768 * Real.log (K : ℝ)) := by
          apply div_lt_div_of_pos_left hKposR (by positivity)
          linarith
  exact lt_trans hstep2 hstep1

lemma exists_ratio_gt (M : ℝ) :
    ∃ (K T : ℕ) (hK : 2 ≤ K) (_hT : K ≤ T) (inst : BanditInstance K),
      HasPositiveGap (by omega : 0 < K) inst ∧
      0 < subUcbDenominator (by omega : 0 < K) T inst ∧
      M < pseudoRegret (by omega : 0 < K) T inst /
          subUcbDenominator (by omega : 0 < K) T inst := by
  let m : ℕ := max 2 (Nat.ceil (1536 * max M 0) + 1)
  let K : ℕ := 2 * m ^ 2
  have hm2 : 2 ≤ m := le_max_left _ _
  have hK4 : 4 ≤ K := by dsimp only [K]; nlinarith
  have hK2 : 2 ≤ K := by omega
  have hKT : K ≤ K ^ 3 := Nat.le_self_pow (by omega : 3 ≠ 0) K
  have hEven : Even K := ⟨m ^ 2, by dsimp only [K]; ring⟩
  refine ⟨K, K ^ 3, hK2, hKT, counterexampleInstance K hK4,
    counterexample_hasPositiveGap hK4, (subUcbDenominator_bounds hK4).1, ?_⟩
  have hm_gt : 1536 * max M 0 < (m : ℝ) := by
    have h1 : Nat.ceil (1536 * max M 0) + 1 ≤ m := le_max_right _ _
    have h2 : 1536 * max M 0 ≤ (Nat.ceil (1536 * max M 0) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (1536 * max M 0) : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast h1
    linarith
  have hsqrt_ge : (m : ℝ) ≤ Real.sqrt (K : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have : (K : ℝ) = 2 * (m : ℝ) ^ 2 := by
      dsimp only [K]
      push_cast
      ring
    rw [this]
    nlinarith
  have hM : M < Real.sqrt (K : ℝ) / 1536 := by
    have hle : M ≤ max M 0 := le_max_left M 0
    linarith
  exact lt_trans hM (ratio_lower_bound hK4 hEven)

lemma iSup_ratio_eq_top :
    (⨆ (K : ℕ) (hK : 2 ≤ K) (T : ℕ) (_hT : K ≤ T) (inst : BanditInstance K)
        (_hGap : HasPositiveGap (by omega : 0 < K) inst),
        ENNReal.ofReal
          (pseudoRegret (by omega : 0 < K) T inst /
            subUcbDenominator (by omega : 0 < K) T inst)) = ∞ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun b hb => ?_
  obtain ⟨K, T, hK, hT, inst, hGap, _, hgt⟩ := exists_ratio_gt b.toReal
  have hb_eq : b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb.ne).symm
  have hlt : b < ENNReal.ofReal
      (pseudoRegret (by omega : 0 < K) T inst /
        subUcbDenominator (by omega : 0 < K) T inst) := by
    rw [hb_eq]
    have hpos : 0 < pseudoRegret (by omega : 0 < K) T inst /
        subUcbDenominator (by omega : 0 < K) T inst :=
      lt_of_le_of_lt ENNReal.toReal_nonneg hgt
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hgt
  exact lt_of_lt_of_le hlt
    (le_iSup_of_le K (le_iSup_of_le hK (le_iSup_of_le T
      (le_iSup_of_le hT (le_iSup_of_le inst (le_iSup_of_le hGap le_rfl))))))

end

end FrontierRL.KLUCBSwitch468

namespace FrontierRL.KLUCBSwitch468.Certificate

open MeasureTheory
open scoped ENNReal

def admissibleFamily : Prop :=
  ∀ (K : ℕ) (hK : 4 ≤ K),
    K ≤ K ^ 3 ∧
    HasPositiveGap (by omega : 0 < K) (counterexampleInstance K hK) ∧
    optMean (by omega : 0 < K) (counterexampleInstance K hK) = 1 / 2 ∧
    ∀ a : Fin K,
      gap (by omega : 0 < K) (counterexampleInstance K hK) a =
        if a.val = 0 then 0
        else if a.val = 1 then 1 / (4 * (K : ℝ))
        else 1 / 2

theorem checkedAdmissibleFamily : admissibleFamily := by
  intro K hK
  exact ⟨Nat.le_self_pow (by omega : 3 ≠ 0) K, counterexample_hasPositiveGap hK,
    counterexample_optMean hK, counterexample_gap hK⟩

def switchCollapse : Prop :=
  ∀ (K : ℕ), 4 ≤ K →
    switchThreshold (K ^ 3) K < K ^ 2 ∧
    hLevel (K ^ 3) K (K ^ 2) = 0 ∧
    ∀ x : ℕ → ℝ, klUcbSwitchIndex (K ^ 3) K x (K ^ 2) = empiricalMean x (K ^ 2)

theorem checkedSwitchCollapse : switchCollapse := by
  intro K hK
  exact ⟨switchThreshold_lt_sq hK, hLevel_at_sq hK, klUcbSwitchIndex_at_sq hK⟩

def kInfDominance : Prop :=
  (∀ (Q : Measure ℝ) [IsProbabilityMeasure Q],
    Q (Set.Icc (0 : ℝ) 1)ᶜ = 0 →
    ∫ y : ℝ, y ∂Q < 1 →
    kInf Q (∫ y : ℝ, y ∂Q) = 0 ∧ ∀ h : ℝ, ∫ y : ℝ, y ∂Q ≤ klUcbIndex Q h) ∧
  (∀ (T K n : ℕ), 1 ≤ n → ∀ m ∈ Set.Ico (0 : ℝ) 1, ∀ x : ℕ → ℝ,
    (∀ i < n, x i = m) →
    empiricalLaw x n = Measure.dirac m ∧ m ≤ klUcbSwitchIndex T K x n)

theorem checkedKInfDominance : kInfDominance := by
  refine ⟨?_, ?_⟩
  · intro Q hQ hsupp hm
    exact ⟨kInf_self_eq_zero Q hsupp hm, fun h => klUcbIndex_ge_mean Q hsupp hm (h := h)⟩
  · intro T K n hn m hm x hx
    exact ⟨empiricalLaw_const hn hx, klUcbSwitchIndex_const_ge T K n hn hm hx⟩

def trapping : Prop :=
  ∀ (K : ℕ) (hK : 4 ≤ K) (ω : RewardTape K (K ^ 3)),
    (∀ t : Fin (K ^ 3), ω ⟨1, by omega⟩ t = arm2Mean K) →
    empiricalMean (rewardAt ω ⟨0, by omega⟩) (K ^ 2) < arm2Mean K →
    pullCounts (by omega : 0 < K) ω (K ^ 3) ⟨0, by omega⟩ ≤ K ^ 2 ∧
    (K : ℝ) * ((K : ℝ) - 1) / 4 ≤
      ∑ a : Fin K, gap (by omega : 0 < K) (counterexampleInstance K hK) a *
        (pullCounts (by omega : 0 < K) ω (K ^ 3) a : ℝ)

theorem checkedTrapping : trapping := by
  intro K hK ω hArm2 hBad
  exact ⟨trapping_pullCount_le hK ω hArm2 hBad (K ^ 3) le_rfl,
    pointwise_regret_lower_bound hK ω hArm2 hBad⟩

def centralBinomAndTail : Prop :=
  (∀ m : ℕ, (Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m) ≤
    1 / Real.sqrt (2 * (m : ℝ) + 1)) ∧
  (∀ (K : ℕ) (hK : 4 ≤ K), Even K →
    (1 / 8 : ℝ) <
      (rewardLaw (counterexampleInstance K hK) (K ^ 3) (badEvent K hK)).toReal)

theorem checkedCentralBinomAndTail : centralBinomAndTail :=
  ⟨central_binom_le_inv_sqrt, fun _ hK hEven => prob_badEvent_gt_one_eighth hK hEven⟩

def regretAndBenchmark : Prop :=
  ∀ (K : ℕ) (hK : 4 ≤ K), Even K →
    3 * (K : ℝ) ^ 2 / 128 <
      pseudoRegret (by omega : 0 < K) (K ^ 3) (counterexampleInstance K hK) ∧
    subUcbDenominator (by omega : 0 < K) (K ^ 3) (counterexampleInstance K hK) =
      (6 * (K : ℝ) - 4) * (3 * Real.log (K : ℝ)) ∧
    0 < subUcbDenominator (by omega : 0 < K) (K ^ 3) (counterexampleInstance K hK) ∧
    subUcbDenominator (by omega : 0 < K) (K ^ 3) (counterexampleInstance K hK) <
      18 * (K : ℝ) * Real.log (K : ℝ) ∧
    Real.sqrt (K : ℝ) / 1536 <
      pseudoRegret (by omega : 0 < K) (K ^ 3) (counterexampleInstance K hK) /
      subUcbDenominator (by omega : 0 < K) (K ^ 3) (counterexampleInstance K hK)

theorem checkedRegretAndBenchmark : regretAndBenchmark := by
  intro K hK hEven
  obtain ⟨hpos, hlt⟩ := subUcbDenominator_bounds hK
  exact ⟨regret_lower_bound hK hEven, subUcbDenominator_counterexample hK,
    hpos, hlt, ratio_lower_bound hK hEven⟩

def unboundedSubUcbRatio : Prop :=
  (∀ M : ℝ, ∃ (K T : ℕ) (hK : 2 ≤ K) (_hT : K ≤ T) (inst : BanditInstance K),
    HasPositiveGap (by omega : 0 < K) inst ∧
    0 < subUcbDenominator (by omega : 0 < K) T inst ∧
    M < pseudoRegret (by omega : 0 < K) T inst /
        subUcbDenominator (by omega : 0 < K) T inst) ∧
  (⨆ (K : ℕ) (hK : 2 ≤ K) (T : ℕ) (_hT : K ≤ T) (inst : BanditInstance K)
      (_hGap : HasPositiveGap (by omega : 0 < K) inst),
      ENNReal.ofReal
        (pseudoRegret (by omega : 0 < K) T inst /
          subUcbDenominator (by omega : 0 < K) T inst)) = ∞

theorem checkedUnboundedSubUcbRatio : unboundedSubUcbRatio :=
  ⟨exists_ratio_gt, iSup_ratio_eq_top⟩

end FrontierRL.KLUCBSwitch468.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.KLUCBSwitch468.Certificate.admissibleFamily := FrontierRL.KLUCBSwitch468.Certificate.checkedAdmissibleFamily
#print axioms FrontierRL.KLUCBSwitch468.Certificate.checkedAdmissibleFamily
example : FrontierRL.KLUCBSwitch468.Certificate.switchCollapse := FrontierRL.KLUCBSwitch468.Certificate.checkedSwitchCollapse
#print axioms FrontierRL.KLUCBSwitch468.Certificate.checkedSwitchCollapse
example : FrontierRL.KLUCBSwitch468.Certificate.kInfDominance := FrontierRL.KLUCBSwitch468.Certificate.checkedKInfDominance
#print axioms FrontierRL.KLUCBSwitch468.Certificate.checkedKInfDominance
example : FrontierRL.KLUCBSwitch468.Certificate.trapping := FrontierRL.KLUCBSwitch468.Certificate.checkedTrapping
#print axioms FrontierRL.KLUCBSwitch468.Certificate.checkedTrapping
example : FrontierRL.KLUCBSwitch468.Certificate.centralBinomAndTail := FrontierRL.KLUCBSwitch468.Certificate.checkedCentralBinomAndTail
#print axioms FrontierRL.KLUCBSwitch468.Certificate.checkedCentralBinomAndTail
example : FrontierRL.KLUCBSwitch468.Certificate.regretAndBenchmark := FrontierRL.KLUCBSwitch468.Certificate.checkedRegretAndBenchmark
#print axioms FrontierRL.KLUCBSwitch468.Certificate.checkedRegretAndBenchmark
example : FrontierRL.KLUCBSwitch468.Certificate.unboundedSubUcbRatio := FrontierRL.KLUCBSwitch468.Certificate.checkedUnboundedSubUcbRatio
#print axioms FrontierRL.KLUCBSwitch468.Certificate.checkedUnboundedSubUcbRatio

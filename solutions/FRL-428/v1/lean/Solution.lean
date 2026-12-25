import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

namespace FrontierRL.FRL428

-- Stage1_BanditModel
section Stage1_BanditModel

open MeasureTheory ProbabilityTheory Real

-- Core constants and exploration functions for the hybrid clock-count true-index policy.

noncomputable def psi : ℝ := Real.exp 2

noncomputable def logPlus (x : ℝ) : ℝ := max 1 (Real.log x)

noncomputable def gFun (x : ℝ) : ℝ := logPlus x + 4 * Real.log (1 + logPlus x)

noncomputable def fKT (K T t s : ℕ) : ℝ :=
  gFun (psi * (T : ℝ) / ((min t (K * s) : ℕ) : ℝ))

-- Canonical reward-tape probability space for K arms and horizon T.

abbrev Tape (K T : ℕ) : Type := (Fin K × Fin T) → ℝ

noncomputable def tapeMeasure (K T : ℕ) (μ : Fin K → ℝ) : Measure (Tape K T) :=
  Measure.pi (fun p : Fin K × Fin T => gaussianReal (μ p.1) 1)

instance instIsProbabilityMeasureTape (K T : ℕ) (μ : Fin K → ℝ) :
    IsProbabilityMeasure (tapeMeasure K T μ) := by
  unfold tapeMeasure
  infer_instance

-- Mean gaps, Sub-UCB weight, and asymptotic constant.

def maxMean {K : ℕ} (hK : 0 < K) (μ : Fin K → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ μ

def gap {K : ℕ} (hK : 0 < K) (μ : Fin K → ℝ) (i : Fin K) : ℝ :=
  maxMean hK μ - μ i

lemma le_maxMean {K : ℕ} (hK : 0 < K) (μ : Fin K → ℝ) (i : Fin K) :
    μ i ≤ maxMean hK μ :=
  Finset.le_sup' μ (Finset.mem_univ i)

lemma gap_nonneg {K : ℕ} (hK : 0 < K) (μ : Fin K → ℝ) (i : Fin K) :
    0 ≤ gap hK μ i :=
  sub_nonneg.mpr (le_maxMean hK μ i)

lemma exists_optimal_arm {K : ℕ} (hK : 0 < K) (μ : Fin K → ℝ) :
    ∃ i : Fin K, gap hK μ i = 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ μ
  exact ⟨i, by simp [gap, maxMean, hi]⟩

lemma maxMean_sub_const {K : ℕ} (hK : 0 < K) (μ : Fin K → ℝ) (c : ℝ) :
    maxMean hK (fun i => μ i - c) = maxMean hK μ - c := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun i _ => ?_)
    exact sub_le_sub_right (le_maxMean hK μ i) c
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ μ
    have h1 : μ i - c ≤ maxMean hK (fun j => μ j - c) :=
      le_maxMean hK (fun j => μ j - c) i
    simpa [maxMean, hi] using h1

lemma gap_sub_const {K : ℕ} (hK : 0 < K) (μ : Fin K → ℝ) (c : ℝ) (i : Fin K) :
    gap hK (fun j => μ j - c) i = gap hK μ i := by
  simp only [gap, maxMean_sub_const]
  ring

noncomputable def subUCBWeight {K : ℕ} (hK : 0 < K) (T : ℕ) (μ : Fin K → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin K => 0 < gap hK μ i),
    (gap hK μ i + Real.log (T : ℝ) / gap hK μ i)

noncomputable def asympConst {K : ℕ} (hK : 0 < K) (μ : Fin K → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin K => 0 < gap hK μ i),
    (2 : ℝ) / gap hK μ i

lemma subUCBWeight_nonneg {K : ℕ} (hK : 0 < K) {T : ℕ} (hT : 1 ≤ T) (μ : Fin K → ℝ) :
    0 ≤ subUCBWeight hK T μ := by
  apply Finset.sum_nonneg
  intro i hi
  have hgi : 0 < gap hK μ i := (Finset.mem_filter.mp hi).2
  have hlog : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT)
  exact add_nonneg (le_of_lt hgi) (div_nonneg hlog (le_of_lt hgi))

lemma subUCBWeight_sub_const {K : ℕ} (hK : 0 < K) (T : ℕ) (μ : Fin K → ℝ) (c : ℝ) :
    subUCBWeight hK T (fun i => μ i - c) = subUCBWeight hK T μ := by
  simp [subUCBWeight, gap_sub_const]

-- Fixed tie-breaking argmax (smallest arm label in Fin K).

noncomputable def argmaxAux (K : ℕ) (v : Fin K → ℝ) : (n : ℕ) → 0 < n → n ≤ K → Fin K
  | 0, hn, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, _ => ⟨0, by omega⟩
  | n + 2, _, _ =>
    let best := argmaxAux K v (n + 1) (by omega) (by omega)
    let cur : Fin K := ⟨n + 1, by omega⟩
    if v best < v cur then cur else best

noncomputable def argmaxFin {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) : Fin K :=
  argmaxAux K v K hK (le_refl K)

lemma argmaxAux_lt (K : ℕ) (v : Fin K → ℝ) :
    ∀ (n : ℕ) (hn : 0 < n) (hnK : n ≤ K), (argmaxAux K v n hn hnK).1 < n
  | 0, hn, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, _ => Nat.zero_lt_one
  | n + 2, _, hnK => by
    simp only [argmaxAux]
    split_ifs
    · simp
    · exact Nat.lt_trans (argmaxAux_lt K v (n + 1) (by omega) (by omega)) (Nat.lt_succ_self _)

lemma argmaxAux_ge (K : ℕ) (v : Fin K → ℝ) :
    ∀ (n : ℕ) (hn : 0 < n) (hnK : n ≤ K) (j : Fin K), j.1 < n →
      v j ≤ v (argmaxAux K v n hn hnK)
  | 0, hn, _, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, _, j, hj => by
    have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    simp [argmaxAux, hj0]
  | n + 2, _, hnK, j, hj => by
    simp only [argmaxAux]
    split_ifs with hlt
    · by_cases hj' : j.1 < n + 1
      · exact le_trans (argmaxAux_ge K v (n + 1) (by omega) (by omega) j hj') (le_of_lt hlt)
      · have hjeq : j = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp [hjeq]
    · by_cases hj' : j.1 < n + 1
      · exact argmaxAux_ge K v (n + 1) (by omega) (by omega) j hj'
      · have hjeq : j = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq]
        exact le_of_not_gt hlt

lemma argmaxAux_strict_lt (K : ℕ) (v : Fin K → ℝ) :
    ∀ (n : ℕ) (hn : 0 < n) (hnK : n ≤ K) (j : Fin K),
      j.1 < (argmaxAux K v n hn hnK).1 → v j < v (argmaxAux K v n hn hnK)
  | 0, hn, _, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, _, j, hj => by simp [argmaxAux] at hj
  | n + 2, _, hnK, j, hj => by
    simp only [argmaxAux] at hj ⊢
    split_ifs with hlt
    · simp only [hlt, ↓reduceIte] at hj
      exact lt_of_le_of_lt (argmaxAux_ge K v (n + 1) (by omega) (by omega) j hj) hlt
    · simp only [hlt, ↓reduceIte] at hj
      exact argmaxAux_strict_lt K v (n + 1) (by omega) (by omega) j hj

lemma argmaxFin_ge {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) (j : Fin K) :
    v j ≤ v (argmaxFin hK v) :=
  argmaxAux_ge K v K hK (le_refl K) j j.2

lemma argmaxFin_tie_break {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) (j : Fin K)
    (hj : j < argmaxFin hK v) : v j < v (argmaxFin hK v) :=
  argmaxAux_strict_lt K v K hK (le_refl K) j hj

lemma argmaxAux_shift (K : ℕ) (v : Fin K → ℝ) (c : ℝ) :
    ∀ (n : ℕ) (hn : 0 < n) (hnK : n ≤ K),
      argmaxAux K (fun i => v i - c) n hn hnK = argmaxAux K v n hn hnK
  | 0, hn, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, _ => rfl
  | n + 2, _, hnK => by
    simp only [argmaxAux, argmaxAux_shift K v c (n + 1) (by omega) (by omega)]
    have hiff : v (argmaxAux K v (n + 1) (by omega) (by omega)) - c < v ⟨n + 1, by omega⟩ - c ↔
        v (argmaxAux K v (n + 1) (by omega) (by omega)) < v ⟨n + 1, by omega⟩ :=
      sub_lt_sub_iff_right c
    simp [hiff]

lemma argmaxFin_shift {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) (c : ℝ) :
    argmaxFin hK (fun i => v i - c) = argmaxFin hK v :=
  argmaxAux_shift K v c K hK (le_refl K)

lemma measurable_eval_fin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {K : ℕ}
    (v : α → Fin K → β) (hv : ∀ i, Measurable (fun a => v a i))
    (f : α → Fin K) (hf : Measurable f) :
    Measurable (fun a => v a (f a)) := by
  intro s hs
  have heq : (fun a => v a (f a)) ⁻¹' s =
      ⋃ i : Fin K, (f ⁻¹' {i}) ∩ ((fun a => v a i) ⁻¹' s) := by
    ext a
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun i => (hf (measurableSet_singleton i)).inter (hv i hs)

lemma measurable_eval_countable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (v : ι → α → β) (hv : ∀ i, Measurable (v i))
    (f : α → ι) (hf : Measurable f) :
    Measurable (fun a => v (f a) a) := by
  intro s hs
  have heq : (fun a => v (f a) a) ⁻¹' s =
      ⋃ i : ι, (f ⁻¹' {i}) ∩ ((v i) ⁻¹' s) := by
    ext a
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun i => (hf (measurableSet_singleton i)).inter (hv i hs)

lemma measurable_argmaxAux {α : Type*} [MeasurableSpace α] (K : ℕ)
    (v : α → Fin K → ℝ) (hv : ∀ i, Measurable (fun a => v a i)) :
    ∀ (n : ℕ) (hn : 0 < n) (hnK : n ≤ K),
      Measurable (fun a => argmaxAux K (v a) n hn hnK)
  | 0, hn, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, _ => measurable_const
  | n + 2, _, hnK => by
    have hprev := measurable_argmaxAux K v hv (n + 1) (by omega) (by omega)
    have h1 : Measurable (fun a => v a (argmaxAux K (v a) (n + 1) (by omega) (by omega))) :=
      measurable_eval_fin v hv _ hprev
    have h2 : Measurable (fun a => v a ⟨n + 1, by omega⟩) := hv ⟨n + 1, by omega⟩
    exact Measurable.ite (measurableSet_lt h1 h2) measurable_const hprev

lemma measurable_argmaxFin {α : Type*} [MeasurableSpace α] {K : ℕ} (hK : 0 < K)
    (v : α → Fin K → ℝ) (hv : ∀ i, Measurable (fun a => v a i)) :
    Measurable (fun a => argmaxFin hK (v a)) :=
  measurable_argmaxAux K v hv K hK (le_refl K)

-- True-index policy class matching the problem specification verbatim.

structure ArmScore (K T : ℕ) where
  score : (i : Fin K) → (t : ℕ) → (s : ℕ) → (Fin s → ℝ) → ℝ
  measurable_score : ∀ (i : Fin K) (t s : ℕ), Measurable (score i t s)

def armObs {K T : ℕ} (ω : Tape K T) (i : Fin K) (s : ℕ) : Fin s → ℝ :=
  fun r => if h : r.1 < T then ω (i, ⟨r.1, h⟩) else 0

lemma measurable_armObs {K T : ℕ} (i : Fin K) (s : ℕ) :
    Measurable (fun ω : Tape K T => armObs ω i s) := by
  rw [measurable_pi_iff]
  intro r
  simp only [armObs]
  split_ifs with h
  · exact measurable_pi_apply ((i, ⟨r.1, h⟩) : Fin K × Fin T)
  · exact measurable_const

noncomputable def chooseArm {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (ω : Tape K T) (t : ℕ) (c : Fin K → ℕ) : Fin K :=
  if h : t < K then ⟨t, h⟩
  else argmaxFin hK (fun i => S.score i (t + 1) (c i) (armObs ω i (c i)))

noncomputable def counts {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (ω : Tape K T) : ℕ → (Fin K → ℕ)
  | 0 => fun _ => 0
  | t + 1 =>
    let c := counts S hK ω t
    let a := chooseArm S hK ω t c
    fun i => c i + if a = i then 1 else 0

noncomputable def action {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (ω : Tape K T) (t : ℕ) : Fin K :=
  chooseArm S hK ω t (counts S hK ω t)

noncomputable def seqReward {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (ω : Tape K T) (t : ℕ) : ℝ :=
  let a := action S hK ω t
  let s := counts S hK ω t a
  if h : s < T then ω (a, ⟨s, h⟩) else 0

-- Basic deterministic invariants of counts and actions.

lemma counts_zero {K T : ℕ} (S : ArmScore K T) (hK : 0 < K) (ω : Tape K T) (i : Fin K) :
    counts S hK ω 0 i = 0 := rfl

lemma counts_succ {K T : ℕ} (S : ArmScore K T) (hK : 0 < K) (ω : Tape K T) (t : ℕ) (i : Fin K) :
    counts S hK ω (t + 1) i = counts S hK ω t i + if action S hK ω t = i then 1 else 0 := rfl

lemma action_init {K T : ℕ} (S : ArmScore K T) (hK : 0 < K) (ω : Tape K T)
    {t : ℕ} (ht : t < K) :
    action S hK ω t = ⟨t, ht⟩ := by
  simp [action, chooseArm, ht]

lemma action_ge {K T : ℕ} (S : ArmScore K T) (hK : 0 < K) (ω : Tape K T)
    {t : ℕ} (ht : K ≤ t) (j : Fin K) :
    S.score j (t + 1) (counts S hK ω t j) (armObs ω j (counts S hK ω t j)) ≤
      S.score (action S hK ω t) (t + 1) (counts S hK ω t (action S hK ω t))
        (armObs ω (action S hK ω t) (counts S hK ω t (action S hK ω t))) := by
  have hnt : ¬ t < K := not_lt.mpr ht
  have ha : action S hK ω t =
      argmaxFin hK (fun i => S.score i (t + 1) (counts S hK ω t i) (armObs ω i (counts S hK ω t i))) := by
    simp [action, chooseArm, hnt]
  rw [ha]
  exact argmaxFin_ge hK (fun i => S.score i (t + 1) (counts S hK ω t i) (armObs ω i (counts S hK ω t i))) j

lemma action_tie_break {K T : ℕ} (S : ArmScore K T) (hK : 0 < K) (ω : Tape K T)
    {t : ℕ} (ht : K ≤ t) (j : Fin K) (hj : j < action S hK ω t) :
    S.score j (t + 1) (counts S hK ω t j) (armObs ω j (counts S hK ω t j)) <
      S.score (action S hK ω t) (t + 1) (counts S hK ω t (action S hK ω t))
        (armObs ω (action S hK ω t) (counts S hK ω t (action S hK ω t))) := by
  have hnt : ¬ t < K := not_lt.mpr ht
  have ha : action S hK ω t =
      argmaxFin hK (fun i => S.score i (t + 1) (counts S hK ω t i) (armObs ω i (counts S hK ω t i))) := by
    simp [action, chooseArm, hnt]
  rw [ha] at hj ⊢
  exact argmaxFin_tie_break hK (fun i => S.score i (t + 1) (counts S hK ω t i) (armObs ω i (counts S hK ω t i))) j hj

lemma counts_mono {K T : ℕ} (S : ArmScore K T) (hK : 0 < K) (ω : Tape K T)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (i : Fin K) :
    counts S hK ω t₁ i ≤ counts S hK ω t₂ i := by
  induction h with
  | refl => exact le_refl _
  | step _ ih =>
    rw [counts_succ]
    omega

lemma counts_eq_sum_indicator {K T : ℕ} (S : ArmScore K T) (hK : 0 < K) (ω : Tape K T)
    (t : ℕ) (i : Fin K) :
    counts S hK ω t i = ∑ u ∈ Finset.range t, if action S hK ω u = i then 1 else 0 := by
  induction t with
  | zero => simp [counts]
  | succ t ih =>
    rw [counts_succ, ih, Finset.sum_range_succ]

lemma sum_counts {K T : ℕ} (S : ArmScore K T) (hK : 0 < K) (ω : Tape K T) (t : ℕ) :
    ∑ i : Fin K, counts S hK ω t i = t := by
  induction t with
  | zero => simp [counts]
  | succ t ih =>
    simp only [counts_succ, Finset.sum_add_distrib, ih]
    simp

lemma counts_le_t {K T : ℕ} (S : ArmScore K T) (hK : 0 < K) (ω : Tape K T)
    (t : ℕ) (i : Fin K) :
    counts S hK ω t i ≤ t := by
  have h1 : counts S hK ω t i ≤ ∑ j : Fin K, counts S hK ω t j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rwa [sum_counts] at h1

lemma counts_init {K T : ℕ} (S : ArmScore K T) (hK : 0 < K) (ω : Tape K T)
    (i : Fin K) :
    counts S hK ω K i = 1 := by
  rw [counts_eq_sum_indicator]
  have h1 : ∑ u ∈ Finset.range K, (if action S hK ω u = i then 1 else 0) =
      ∑ u ∈ Finset.range K, (if u = i.1 then 1 else 0) := by
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have huK : u < K := Finset.mem_range.mp hu
    rw [action_init S hK ω huK]
    simp [Fin.ext_iff]
  rw [h1]
  simp [i.2]

lemma counts_pos_of_ge {K T : ℕ} (S : ArmScore K T) (hK : 0 < K) (ω : Tape K T)
    {t : ℕ} (ht : K ≤ t) (i : Fin K) :
    1 ≤ counts S hK ω t i := by
  calc 1 = counts S hK ω K i := (counts_init S hK ω i).symm
    _ ≤ counts S hK ω t i := counts_mono S hK ω ht i

lemma counts_le_sub_one {K T : ℕ} (S : ArmScore K T) (hK2 : 2 ≤ K) (ω : Tape K T)
    {t : ℕ} (ht : K ≤ t) (i : Fin K) :
    counts S (by omega : 0 < K) ω t i ≤ t - 1 := by
  have hK : 0 < K := by omega
  obtain ⟨j, hj⟩ : ∃ j : Fin K, j ≠ i := by
    by_cases hi : i.1 = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hj_pos : 1 ≤ counts S hK ω t j := counts_pos_of_ge S hK ω ht j
  have hsum : counts S hK ω t i + counts S hK ω t j ≤ ∑ k : Fin K, counts S hK ω t k := by
    have hpair : ({i, j} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => counts S hK ω t k)
      hpair (fun _ _ _ => Nat.zero_le _)
    rwa [Finset.sum_pair hj.symm] at hle
  rw [sum_counts] at hsum
  omega

-- Measurability of chooseArm, counts, action, and seqReward.

lemma measurable_chooseArm {K T : ℕ} (S : ArmScore K T) (hK : 0 < K) (t : ℕ) (c : Fin K → ℕ) :
    Measurable (fun ω : Tape K T => chooseArm S hK ω t c) := by
  unfold chooseArm
  split_ifs with h
  · exact measurable_const
  · refine measurable_argmaxFin hK _ (fun i => ?_)
    exact (S.measurable_score i (t + 1) (c i)).comp (measurable_armObs i (c i))

lemma measurable_counts {K T : ℕ} (S : ArmScore K T) (hK : 0 < K) (t : ℕ) :
    Measurable (fun ω : Tape K T => counts S hK ω t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hact : Measurable (fun ω : Tape K T => action S hK ω t) :=
      measurable_eval_countable (fun c ω => chooseArm S hK ω t c)
        (fun c => measurable_chooseArm S hK t c) _ ih
    rw [measurable_pi_iff]
    intro i
    have h1 : Measurable (fun ω : Tape K T => counts S hK ω t i) :=
      (measurable_pi_apply i).comp ih
    have h2 : Measurable (fun ω : Tape K T => if action S hK ω t = i then (1 : ℕ) else 0) :=
      Measurable.ite (hact (measurableSet_singleton i)) measurable_const measurable_const
    exact h1.add h2

lemma measurable_action {K T : ℕ} (S : ArmScore K T) (hK : 0 < K) (t : ℕ) :
    Measurable (fun ω : Tape K T => action S hK ω t) :=
  measurable_eval_countable (fun c ω => chooseArm S hK ω t c)
    (fun c => measurable_chooseArm S hK t c) _ (measurable_counts S hK t)

lemma measurable_counts_apply {K T : ℕ} (S : ArmScore K T) (hK : 0 < K) (t : ℕ) (i : Fin K) :
    Measurable (fun ω : Tape K T => counts S hK ω t i) :=
  (measurable_pi_apply i).comp (measurable_counts S hK t)

lemma measurable_seqReward {K T : ℕ} (S : ArmScore K T) (hK : 0 < K) (t : ℕ) :
    Measurable (fun ω : Tape K T => seqReward S hK ω t) := by
  unfold seqReward
  have ha := measurable_action S hK t
  have hs : Measurable (fun ω : Tape K T => counts S hK ω t (action S hK ω t)) :=
    measurable_eval_fin (fun ω i => counts S hK ω t i)
      (fun i => measurable_counts_apply S hK t i) _ ha
  have hp : Measurable (fun ω : Tape K T => (action S hK ω t, counts S hK ω t (action S hK ω t))) :=
    ha.prodMk hs
  refine measurable_eval_countable
    (fun (p : Fin K × ℕ) (ω : Tape K T) => if h : p.2 < T then ω (p.1, ⟨p.2, h⟩) else 0)
    (fun p => ?_) _ hp
  dsimp only
  split_ifs with h
  · exact measurable_pi_apply ((p.1, ⟨p.2, h⟩) : Fin K × Fin T)
  · exact measurable_const

-- Locality: changing an unobserved tape coordinate does not affect prior actions, counts, or rewards.

lemma armObs_eq_of_eq_lt {K T : ℕ} {ω ω' : Tape K T} {i : Fin K} {s : ℕ}
    (h : ∀ r : Fin T, r.1 < s → ω (i, r) = ω' (i, r)) :
    armObs ω i s = armObs ω' i s := by
  funext r
  simp only [armObs]
  split_ifs with hr
  · exact h ⟨r.1, hr⟩ r.2
  · rfl

lemma locality_of_counts_le {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (p₀ : Fin K × Fin T) {ω ω' : Tape K T} (hoff : ∀ p, p ≠ p₀ → ω p = ω' p)
    {t : ℕ} (hle : counts S hK ω t p₀.1 ≤ p₀.2.1) :
    (∀ u ≤ t, counts S hK ω u = counts S hK ω' u) ∧
    (∀ u ≤ t, action S hK ω u = action S hK ω' u) ∧
    (∀ u < t, seqReward S hK ω u = seqReward S hK ω' u) := by
  have hmain : ∀ u ≤ t, counts S hK ω u = counts S hK ω' u ∧ action S hK ω u = action S hK ω' u := by
    intro u
    induction u with
    | zero =>
      intro _
      refine ⟨rfl, ?_⟩
      simp [action, chooseArm, hK]
    | succ u ih =>
      intro hu
      have ⟨hcu, hau⟩ := ih (by omega)
      have hcsucc : counts S hK ω (u + 1) = counts S hK ω' (u + 1) := by
        funext i
        simp only [counts_succ, hcu, hau]
      refine ⟨hcsucc, ?_⟩
      unfold action chooseArm
      rw [hcsucc]
      split_ifs with huK
      · rfl
      · congr 1
        funext i
        have hobs : armObs ω i (counts S hK ω' (u + 1) i) = armObs ω' i (counts S hK ω' (u + 1) i) := by
          apply armObs_eq_of_eq_lt
          intro r hr
          apply hoff
          intro heq
          have hi : i = p₀.1 := congrArg Prod.fst heq
          have hr' : r = p₀.2 := congrArg Prod.snd heq
          rw [← hcsucc, hi, hr'] at hr
          have hmono := counts_mono S hK ω hu p₀.1
          omega
        rw [hobs]
  refine ⟨fun u hu => (hmain u hu).1, fun u hu => (hmain u hu).2, ?_⟩
  intro u hu
  have ⟨hcu, hau⟩ := hmain u (by omega)
  simp only [seqReward, hcu, hau]
  split_ifs with hs
  · apply hoff
    intro heq
    have ha : action S hK ω' u = p₀.1 := congrArg Prod.fst heq
    have hval : counts S hK ω' u (action S hK ω' u) = p₀.2.1 :=
      congrArg Fin.val (congrArg Prod.snd heq)
    have hstep : counts S hK ω (u + 1) p₀.1 = counts S hK ω u p₀.1 + 1 := by
      rw [counts_succ, hau, ha]
      simp
    have hmono := counts_mono S hK ω (show u + 1 ≤ t by omega) p₀.1
    rw [← hcu, ha] at hval
    omega
  · rfl

-- Regret and worst-case regret definitions matching question.json verbatim.

noncomputable def pathRegret {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ : Fin K → ℝ) (ω : Tape K T) : ℝ :=
  ∑ t : Fin T, gap hK μ (action S hK ω t.1)

noncomputable def regret {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ : Fin K → ℝ) : ℝ :=
  ∫ ω, pathRegret S hK μ ω ∂(tapeMeasure K T μ)

noncomputable def worstCaseRegret {K T : ℕ} (S : ArmScore K T) (hK : 0 < K) : ℝ :=
  sSup { r : ℝ | ∃ μ : Fin K → ℝ, (∀ i : Fin K, gap hK μ i ≤ 1) ∧ r = regret S hK μ }

lemma pathRegret_eq_sum_gap_counts {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ : Fin K → ℝ) (ω : Tape K T) :
    pathRegret S hK μ ω = ∑ i : Fin K, gap hK μ i * (counts S hK ω T i : ℝ) := by
  unfold pathRegret
  have h1 : ∀ t : Fin T, gap hK μ (action S hK ω t.1) =
      ∑ i : Fin K, if action S hK ω t.1 = i then gap hK μ i else 0 := by
    intro t
    simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [counts_eq_sum_indicator, Nat.cast_sum, Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun u => gap hK μ i * ((if action S hK ω u = i then 1 else 0 : ℕ) : ℝ))]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  split_ifs <;> simp

lemma measurable_pathRegret {K T : ℕ} (S : ArmScore K T) (hK : 0 < K) (μ : Fin K → ℝ) :
    Measurable (pathRegret S hK μ) := by
  unfold pathRegret
  exact Finset.measurable_sum _ (fun t _ =>
    measurable_of_finite (gap hK μ) |>.comp (measurable_action S hK t.1))

lemma integrable_counts_real {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ : Fin K → ℝ) (t : ℕ) (i : Fin K) :
    Integrable (fun ω : Tape K T => (counts S hK ω t i : ℝ)) (tapeMeasure K T μ) := by
  refine Integrable.of_bound (Measurable.aestronglyMeasurable
    (measurable_of_countable (Nat.cast : ℕ → ℝ) |>.comp (measurable_counts_apply S hK t i)))
    (t : ℝ) (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast counts_le_t S hK ω t i

lemma integrable_pathRegret {K T : ℕ} (S : ArmScore K T) (hK : 0 < K) (μ : Fin K → ℝ) :
    Integrable (pathRegret S hK μ) (tapeMeasure K T μ) := by
  have heq : pathRegret S hK μ = fun ω => ∑ i : Fin K, gap hK μ i * (counts S hK ω T i : ℝ) := by
    funext ω; exact pathRegret_eq_sum_gap_counts S hK μ ω
  rw [heq]
  exact integrable_finset_sum _ (fun i _ => (integrable_counts_real S hK μ T i).const_mul _)

lemma regret_eq_sum_gap_mul_expected_counts {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ : Fin K → ℝ) :
    regret S hK μ = ∑ i : Fin K, gap hK μ i * ∫ ω, (counts S hK ω T i : ℝ) ∂(tapeMeasure K T μ) := by
  unfold regret
  simp_rw [pathRegret_eq_sum_gap_counts]
  rw [integral_finset_sum _ (fun i _ => (integrable_counts_real S hK μ T i).const_mul _)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_const_mul]

lemma regret_nonneg {K T : ℕ} (S : ArmScore K T) (hK : 0 < K) (μ : Fin K → ℝ) :
    0 ≤ regret S hK μ := by
  unfold regret
  exact integral_nonneg (fun ω => Finset.sum_nonneg (fun t _ => gap_nonneg hK μ _))

lemma regret_eq_zero_of_all_gaps_zero {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ : Fin K → ℝ) (h0 : ∀ i : Fin K, gap hK μ i = 0) :
    regret S hK μ = 0 := by
  rw [regret_eq_sum_gap_mul_expected_counts]
  simp [h0]

-- The hybrid clock-and-count true-index policy.

noncomputable def empMeanObs {s : ℕ} (obs : Fin s → ℝ) : ℝ :=
  if s = 0 then 0 else (∑ r : Fin s, obs r) / (s : ℝ)

noncomputable def hybridScoreVal (K T : ℕ) (_i : Fin K) (t s : ℕ) (obs : Fin s → ℝ) : ℝ :=
  empMeanObs obs + Real.sqrt (2 / (s : ℝ) * fKT K T t s)

noncomputable def hybridScore (K T : ℕ) : ArmScore K T where
  score := hybridScoreVal K T
  measurable_score := fun _ t s => by
    unfold hybridScoreVal empMeanObs
    have hmean : Measurable (fun obs : Fin s → ℝ =>
        if s = 0 then (0 : ℝ) else (∑ r : Fin s, obs r) / (s : ℝ)) := by
      split_ifs
      · exact measurable_const
      · exact (Finset.measurable_sum _ (fun r _ => measurable_pi_apply r)).div_const _
    exact hmean.add measurable_const

-- Empirical mean and noise helper on the tape.

noncomputable def tapeEmpMean {K T : ℕ} (ω : Tape K T) (i : Fin K) (s : ℕ) : ℝ :=
  empMeanObs (armObs ω i s)

noncomputable def barEta {K T : ℕ} (μ : Fin K → ℝ) (ω : Tape K T) (i : Fin K) (s : ℕ) : ℝ :=
  tapeEmpMean ω i s - μ i

lemma hybridScoreVal_eq {K T : ℕ} (ω : Tape K T) (i : Fin K) (t s : ℕ) :
    (hybridScore K T).score i t s (armObs ω i s) =
      tapeEmpMean ω i s + Real.sqrt (2 / (s : ℝ) * fKT K T t s) := rfl

lemma empMeanObs_sub_const {s : ℕ} (hs : 0 < s) (obs : Fin s → ℝ) (c : ℝ) :
    empMeanObs (fun r => obs r - c) = empMeanObs obs - c := by
  have hs0 : s ≠ 0 := by omega
  have hsr : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs0
  simp only [empMeanObs, hs0, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hsr]

-- Shift invariance of the hybrid policy.

lemma hybrid_shift_counts_action {K T : ℕ} (hK : 0 < K)
    (ω : Tape K T) (c : ℝ) :
    ∀ t ≤ T,
      counts (hybridScore K T) hK (fun p => ω p - c) t = counts (hybridScore K T) hK ω t ∧
      (t < T → action (hybridScore K T) hK (fun p => ω p - c) t = action (hybridScore K T) hK ω t) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨rfl, fun _ => ?_⟩
    simp [action, chooseArm, hK]
  | succ t ih =>
    intro ht
    have ⟨hct, hat⟩ := ih (by omega)
    have hct1 : counts (hybridScore K T) hK (fun p => ω p - c) (t + 1) =
        counts (hybridScore K T) hK ω (t + 1) := by
      funext i
      simp only [counts_succ, hct, hat (by omega)]
    refine ⟨hct1, fun ht1 => ?_⟩
    unfold action chooseArm
    rw [hct1]
    split_ifs with hlt
    · rfl
    · have hge : K ≤ t + 1 := not_lt.mp hlt
      have hvec : (fun i => (hybridScore K T).score i (t + 1 + 1)
            (counts (hybridScore K T) hK ω (t + 1) i)
            (armObs (fun p => ω p - c) i (counts (hybridScore K T) hK ω (t + 1) i))) =
          (fun i => (hybridScore K T).score i (t + 1 + 1)
            (counts (hybridScore K T) hK ω (t + 1) i)
            (armObs ω i (counts (hybridScore K T) hK ω (t + 1) i)) - c) := by
        funext i
        have hpos : 0 < counts (hybridScore K T) hK ω (t + 1) i :=
          counts_pos_of_ge (hybridScore K T) hK ω hge i
        have hltT : counts (hybridScore K T) hK ω (t + 1) i < T :=
          lt_of_le_of_lt (counts_le_t (hybridScore K T) hK ω (t + 1) i) ht1
        have hobs : armObs (fun p => ω p - c) i (counts (hybridScore K T) hK ω (t + 1) i) =
            fun r => armObs ω i (counts (hybridScore K T) hK ω (t + 1) i) r - c := by
          funext r
          have hrT : r.1 < T := lt_trans r.2 hltT
          simp [armObs, hrT]
        change hybridScoreVal K T i (t + 1 + 1) (counts (hybridScore K T) hK ω (t + 1) i)
            (armObs (fun p => ω p - c) i (counts (hybridScore K T) hK ω (t + 1) i)) =
          hybridScoreVal K T i (t + 1 + 1) (counts (hybridScore K T) hK ω (t + 1) i)
            (armObs ω i (counts (hybridScore K T) hK ω (t + 1) i)) - c
        unfold hybridScoreVal
        rw [hobs, empMeanObs_sub_const hpos]
        ring
      rw [hvec, argmaxFin_shift]

lemma tapeMeasure_map_sub_const {K T : ℕ} (μ : Fin K → ℝ) (c : ℝ) :
    Measure.map (fun (ω : Tape K T) p => ω p - c) (tapeMeasure K T μ) =
      tapeMeasure K T (fun i => μ i - c) := by
  unfold tapeMeasure
  have hpi := Measure.pi_map_pi
    (μ := fun p : Fin K × Fin T => gaussianReal (μ p.1) 1)
    (f := fun (_ : Fin K × Fin T) (x : ℝ) => x + (-c))
    (fun _ => (measurable_id.add_const (-c)).aemeasurable)
  have hfeq : (fun (ω : Tape K T) p => ω p - c) = (fun (ω : Tape K T) p => ω p + (-c)) := by
    funext ω p; ring
  rw [hfeq, hpi]
  congr 1
  funext p
  rw [gaussianReal_map_add_const]
  congr 1

lemma regret_hybrid_shift {K T : ℕ} (hK : 0 < K) (μ : Fin K → ℝ) (c : ℝ) :
    regret (hybridScore K T) hK (fun i => μ i - c) = regret (hybridScore K T) hK μ := by
  unfold regret
  rw [← tapeMeasure_map_sub_const μ c]
  have hshift_meas : Measurable (fun (ω : Tape K T) p => ω p - c) := by
    rw [measurable_pi_iff]
    intro p
    exact (measurable_pi_apply (a := p) : Measurable (fun ω : Tape K T => ω p)).sub_const c
  rw [integral_map hshift_meas.aemeasurable
    (measurable_pathRegret (hybridScore K T) hK (fun i => μ i - c)).aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  unfold pathRegret
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [gap_sub_const, (hybrid_shift_counts_action hK ω c t.1 (le_of_lt t.2)).2 t.2]

end Stage1_BanditModel

-- Stage2_AnalyticBounds
section Stage2_AnalyticBounds

open Real Finset

-- Elementary Taylor bounds for exp x and exp (-x) giving fast exact numerical inequalities.

lemma exp_ge_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 6
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma exp_neg_le_quad {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let f : ℝ → ℝ := fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u)
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (-1 + u + Real.exp (-u)) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2) (-1 + u) u := by
      have ha : HasDerivAt (fun u : ℝ => (1 : ℝ) - u) (0 - 1) u := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
      have hb : HasDerivAt (fun u : ℝ => u ^ 2 / 2) ((2 * u ^ 1) / 2) u := (hasDerivAt_pow 2 u).div_const 2
      convert ha.add hb using 1; ring
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-u) * (-1)) u :=
      (hasDerivAt_id u).neg.exp
    convert h1.sub h2 using 1; ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun u _ => (hf_deriv u).continuousAt.continuousWithinAt
    · exact fun u _ => (hf_deriv u).differentiableAt.differentiableWithinAt
    · intro u _
      rw [(hf_deriv u).deriv]
      linarith [Real.add_one_le_exp (-u)]
  have h0 : f 0 ≤ f t := hmono (Set.left_mem_Ici) ht ht
  simp only [f] at h0
  norm_num at h0
  linarith

lemma exp_neg_ge_cubic {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
  let f : ℝ → ℝ := fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (1 - u + u ^ 2 / 2 - Real.exp (-u)) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-u) * (-1)) u :=
      (hasDerivAt_id u).neg.exp
    have h2 : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2 - u ^ 3 / 6) (-1 + u - u ^ 2 / 2) u := by
      have ha : HasDerivAt (fun u : ℝ => (1 : ℝ) - u) (0 - 1) u := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
      have hb : HasDerivAt (fun u : ℝ => u ^ 2 / 2) ((2 * u ^ 1) / 2) u := (hasDerivAt_pow 2 u).div_const 2
      have hc : HasDerivAt (fun u : ℝ => u ^ 3 / 6) ((3 * u ^ 2) / 6) u := (hasDerivAt_pow 3 u).div_const 6
      convert (ha.add hb).sub hc using 1; ring
    convert h1.sub h2 using 1; ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun u _ => (hf_deriv u).continuousAt.continuousWithinAt
    · exact fun u _ => (hf_deriv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hf_deriv u).deriv]
      have hu0 : 0 ≤ u := interior_subset hu
      linarith [exp_neg_le_quad hu0]
  have h0 : f 0 ≤ f t := hmono (Set.left_mem_Ici) ht ht
  simp only [f] at h0
  norm_num at h0
  linarith

lemma exp_one_gt_2713 : (2.713 : ℝ) < Real.exp 1 := by
  have h := exp_ge_taylor5 (by norm_num : (0 : ℝ) ≤ 1)
  linarith

lemma exp_one_lt_2725 : Real.exp 1 < (2.725 : ℝ) := by
  have h1 := exp_neg_ge_cubic (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have h2 : ((1 - (1 : ℝ) / 3 + ((1 : ℝ) / 3) ^ 2 / 2 - ((1 : ℝ) / 3) ^ 3 / 6) ^ (3 : ℕ)) ≤
      (Real.exp (-((1 : ℝ) / 3))) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) h1 3
  rw [← Real.exp_nat_mul] at h2
  have h3 : ((3 : ℕ) : ℝ) * (-((1 : ℝ) / 3)) = -1 := by norm_num
  rw [h3, Real.exp_neg] at h2
  have h4 : (1 / 2.725 : ℝ) < (1 - (1 : ℝ) / 3 + ((1 : ℝ) / 3) ^ 2 / 2 - ((1 : ℝ) / 3) ^ 3 / 6) ^ (3 : ℕ) := by
    norm_num
  have h5 : (2.725 : ℝ)⁻¹ < (Real.exp 1)⁻¹ := by linarith
  exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mp h5

lemma log_two_gt_069 : (0.69 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 := exp_neg_ge_cubic (by norm_num : (0 : ℝ) ≤ 0.345)
  have h2 : (1 - (0.345 : ℝ) + (0.345 : ℝ) ^ 2 / 2 - (0.345 : ℝ) ^ 3 / 6) ^ (2 : ℕ) ≤
      (Real.exp (-(0.345 : ℝ))) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) h1 2
  rw [← Real.exp_nat_mul] at h2
  have h3 : ((2 : ℕ) : ℝ) * (-(0.345 : ℝ)) = -0.69 := by norm_num
  rw [h3, Real.exp_neg] at h2
  have h4 : (2 : ℝ)⁻¹ < (1 - (0.345 : ℝ) + (0.345 : ℝ) ^ 2 / 2 - (0.345 : ℝ) ^ 3 / 6) ^ (2 : ℕ) := by
    norm_num
  have h5 : (2 : ℝ)⁻¹ < (Real.exp 0.69)⁻¹ := by linarith
  exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 0.69)).mp h5

lemma log_two_lt_070 : Real.log 2 < (0.70 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := exp_ge_taylor5 (by norm_num : (0 : ℝ) ≤ 0.70)
  linarith

lemma log_three_gt_109 : (1.09 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 := exp_neg_ge_cubic (by norm_num : (0 : ℝ) ≤ 1.09 / 3)
  have h2 : (1 - (1.09 : ℝ) / 3 + ((1.09 : ℝ) / 3) ^ 2 / 2 - ((1.09 : ℝ) / 3) ^ 3 / 6) ^ (3 : ℕ) ≤
      (Real.exp (-((1.09 : ℝ) / 3))) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) h1 3
  rw [← Real.exp_nat_mul] at h2
  have h3 : ((3 : ℕ) : ℝ) * (-((1.09 : ℝ) / 3)) = -1.09 := by norm_num
  rw [h3, Real.exp_neg] at h2
  have h4 : (3 : ℝ)⁻¹ < (1 - (1.09 : ℝ) / 3 + ((1.09 : ℝ) / 3) ^ 2 / 2 - ((1.09 : ℝ) / 3) ^ 3 / 6) ^ (3 : ℕ) := by
    norm_num
  have h5 : (3 : ℝ)⁻¹ < (Real.exp 1.09)⁻¹ := by linarith
  exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1.09)).mp h5

lemma log_14_5_lt_268 : Real.log 14.5 < (2.68 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := exp_ge_taylor5 (by norm_num : (0 : ℝ) ≤ 1.34)
  have h2 : (1 + (1.34 : ℝ) + (1.34 : ℝ) ^ 2 / 2 + (1.34 : ℝ) ^ 3 / 6 + (1.34 : ℝ) ^ 4 / 24 + (1.34 : ℝ) ^ 5 / 120) ^ (2 : ℕ) ≤
      (Real.exp 1.34) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) h1 2
  rw [← Real.exp_nat_mul] at h2
  have h3 : ((2 : ℕ) : ℝ) * (1.34 : ℝ) = 2.68 := by norm_num
  rw [h3] at h2
  have h4 : (14.5 : ℝ) < (1 + (1.34 : ℝ) + (1.34 : ℝ) ^ 2 / 2 + (1.34 : ℝ) ^ 3 / 6 + (1.34 : ℝ) ^ 4 / 24 + (1.34 : ℝ) ^ 5 / 120) ^ (2 : ℕ) := by
    norm_num
  linarith

-- Lemma 3.1(1): Continuity, monotonicity, and positivity of logPlus and gFun.

lemma one_le_logPlus (x : ℝ) : 1 ≤ logPlus x := le_max_left 1 _

lemma log_le_logPlus (x : ℝ) : Real.log x ≤ logPlus x := le_max_right 1 _

lemma logPlus_eq_log_of_ge_exp {x : ℝ} (hx : Real.exp 1 ≤ x) :
    logPlus x = Real.log x := by
  unfold logPlus
  apply max_eq_right
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hx

lemma logPlus_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    logPlus x ≤ logPlus y :=
  max_le_max_left 1 (Real.log_le_log hx hxy)

lemma gFun_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    gFun x ≤ gFun y := by
  unfold gFun
  have hlp := logPlus_mono hx hxy
  have hpos : 0 < 1 + logPlus x := by linarith [one_le_logPlus x]
  have hlog := Real.log_le_log hpos (by linarith : 1 + logPlus x ≤ 1 + logPlus y)
  linarith

lemma gFun_continuousOn : ContinuousOn gFun (Set.Ioi 0) := by
  have hmax : Continuous (fun y : ℝ => max (1 : ℝ) y) := continuous_const.max continuous_id
  have hlp : ContinuousOn logPlus (Set.Ioi 0) :=
    hmax.comp_continuousOn (Real.continuousOn_log.mono (fun x hx => ne_of_gt hx))
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 1 + logPlus x ≠ 0 := fun x _ => by
    linarith [one_le_logPlus x]
  exact hlp.add (continuousOn_const.mul ((Real.continuousOn_log.comp
    (continuousOn_const.add hlp) (fun x hx => hpos x hx))))

lemma gFun_ge_const (x : ℝ) : 1 + 4 * Real.log 2 ≤ gFun x := by
  unfold gFun
  have h1 : 1 ≤ logPlus x := one_le_logPlus x
  have h2 : Real.log 2 ≤ Real.log (1 + logPlus x) :=
    Real.log_le_log (by norm_num) (by linarith)
  linarith

lemma gFun_gt_376 (x : ℝ) : (3.76 : ℝ) < gFun x := by
  linarith [gFun_ge_const x, log_two_gt_069]

lemma gFun_pos (x : ℝ) : 0 < gFun x := by
  linarith [gFun_gt_376 x]

lemma one_le_gFun (x : ℝ) : 1 ≤ gFun x := by
  linarith [gFun_gt_376 x]

lemma fKT_eq_max {K T t s : ℕ} (ht : 0 < t) (hK : 0 < K) (hs : 0 < s) :
    fKT K T t s = max (gFun (psi * (T : ℝ) / (t : ℝ))) (gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) := by
  unfold fKT
  by_cases h : t ≤ K * s
  · rw [Nat.min_eq_left h]
    symm
    apply max_eq_left
    by_cases hT : T = 0
    · simp [hT]
    · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
      apply gFun_mono (div_pos (mul_pos (Real.exp_pos 2) hTpos) (Nat.cast_pos.mpr (Nat.mul_pos hK hs)))
      exact div_le_div_of_nonneg_left (le_of_lt (mul_pos (Real.exp_pos 2) hTpos))
        (Nat.cast_pos.mpr ht) (by exact_mod_cast h)
  · have h' : K * s ≤ t := le_of_not_ge h
    rw [Nat.min_eq_right h']
    symm
    apply max_eq_right
    by_cases hT : T = 0
    · simp [hT]
    · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
      apply gFun_mono (div_pos (mul_pos (Real.exp_pos 2) hTpos) (Nat.cast_pos.mpr ht))
      exact div_le_div_of_nonneg_left (le_of_lt (mul_pos (Real.exp_pos 2) hTpos))
        (Nat.cast_pos.mpr (Nat.mul_pos hK hs)) (by exact_mod_cast h')

-- Lemma 3.1(2): Linear upper bounds on gFun.

lemma gFun_le_five_logPlus (x : ℝ) : gFun x ≤ 5 * logPlus x := by
  unfold gFun
  have h1 : Real.log (1 + logPlus x) ≤ logPlus x := by
    have hpos : 0 < 1 + logPlus x := by linarith [one_le_logPlus x]
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  linarith

lemma one_add_gFun_le (x : ℝ) : 1 + gFun x ≤ 5 * (1 + logPlus x) := by
  linarith [gFun_le_five_logPlus x]

-- Lemma 3.1(3): gFun (psi * T) <= 20 * log T for T >= 2.

lemma gFun_psi_T_le {T : ℕ} (hT : 2 ≤ T) :
    gFun (psi * (T : ℝ)) ≤ 20 * Real.log (T : ℝ) := by
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hlogT : (0.69 : ℝ) < Real.log (T : ℝ) :=
    lt_of_lt_of_le log_two_gt_069 (Real.log_le_log (by norm_num) hT2)
  have hge : Real.exp 1 ≤ psi * (T : ℝ) := by
    unfold psi
    have he1 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
    nlinarith [Real.exp_pos 1]
  have hlp : logPlus (psi * (T : ℝ)) = 2 + Real.log (T : ℝ) := by
    rw [logPlus_eq_log_of_ge_exp hge, psi, Real.log_mul (ne_of_gt (Real.exp_pos 2)) (ne_of_gt hTpos),
      Real.log_exp]
  have h5 := gFun_le_five_logPlus (psi * (T : ℝ))
  rw [hlp] at h5
  linarith

-- Lemma 3.1(4): gFun v <= 4 * sqrt v for v >= 1.

lemma log_le_two_div_e_sqrt {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 2 / Real.exp 1 * Real.sqrt u := by
  have hsq : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have h1 : Real.log (Real.sqrt u / Real.exp 1) ≤ Real.sqrt u / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hsq (Real.exp_pos 1))
  rw [Real.log_div (ne_of_gt hsq) (ne_of_gt (Real.exp_pos 1)), Real.log_exp, Real.log_sqrt (le_of_lt hu)] at h1
  have hr : 2 / Real.exp 1 * Real.sqrt u = 2 * (Real.sqrt u / Real.exp 1) := by ring
  linarith

lemma gFun_le_four_sqrt {v : ℝ} (hv : 1 ≤ v) : gFun v ≤ 4 * Real.sqrt v := by
  have hvpos : 0 < v := by linarith
  by_cases hve : v ≤ Real.exp 1
  · have hlp : logPlus v = 1 := by
      unfold logPlus
      apply max_eq_left
      calc Real.log v ≤ Real.log (Real.exp 1) := Real.log_le_log hvpos hve
        _ = 1 := Real.log_exp 1
    have hg : gFun v = 1 + 4 * Real.log 2 := by
      unfold gFun; rw [hlp]; norm_num
    have hsq : 1 ≤ Real.sqrt v := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hv
    linarith [log_two_lt_070]
  · push_neg at hve
    have hlp : logPlus v = Real.log v := logPlus_eq_log_of_ge_exp (le_of_lt hve)
    have h5 := gFun_le_five_logPlus v
    rw [hlp] at h5
    have hlog := log_le_two_div_e_sqrt hvpos
    have hcoef : (5 : ℝ) * (2 / Real.exp 1) ≤ 4 := by
      have he : (2.713 : ℝ) < Real.exp 1 := exp_one_gt_2713
      have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      rw [mul_div_assoc', div_le_iff₀ hpos]
      linarith
    have hsqnn : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
    calc gFun v ≤ 5 * Real.log v := h5
      _ ≤ 5 * (2 / Real.exp 1 * Real.sqrt v) := by linarith
      _ = (5 * (2 / Real.exp 1)) * Real.sqrt v := by ring
      _ ≤ 4 * Real.sqrt v := mul_le_mul_of_nonneg_right hcoef hsqnn

-- Lemma 3.1(5): gFun (14.5 * u) <= 2 * gFun u for u >= exp 2.

lemma gFun_mul_14_5_le {u : ℝ} (hu : Real.exp 2 ≤ u) :
    gFun (14.5 * u) ≤ 2 * gFun u := by
  have hupos : 0 < u := lt_of_lt_of_le (Real.exp_pos 2) hu
  have he12 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  have hu1 : Real.exp 1 ≤ u := le_trans he12 hu
  have h14u : Real.exp 1 ≤ 14.5 * u := by linarith [Real.exp_pos 1]
  have hy : 2 ≤ Real.log u := by
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log u := Real.log_le_log (Real.exp_pos 2) hu
  have hlpu : logPlus u = Real.log u := logPlus_eq_log_of_ge_exp hu1
  have hlp14 : logPlus (14.5 * u) = Real.log 14.5 + Real.log u := by
    rw [logPlus_eq_log_of_ge_exp h14u, Real.log_mul (by norm_num) (ne_of_gt hupos)]
  have hdiff : Real.log (1 + Real.log 14.5 + Real.log u) - Real.log (1 + Real.log u) ≤
      Real.log 14.5 / 3 := by
    have hpos1 : 0 < 1 + Real.log u := by linarith
    have hpos2 : 0 < 1 + Real.log 14.5 + Real.log u := by
      have : 0 < Real.log 14.5 := Real.log_pos (by norm_num)
      linarith
    rw [← Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)]
    have hle := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
    have hfrac : (1 + Real.log 14.5 + Real.log u) / (1 + Real.log u) - 1 =
        Real.log 14.5 / (1 + Real.log u) := by
      field_simp [ne_of_gt hpos1]
      ring
    rw [hfrac] at hle
    have h3 : (3 : ℝ) ≤ 1 + Real.log u := by linarith
    have hlognn : 0 ≤ Real.log 14.5 := Real.log_nonneg (by norm_num)
    exact le_trans hle (div_le_div_of_nonneg_left hlognn (by norm_num) h3)
  have hgu_ge : 2 + 4 * Real.log 3 ≤ gFun u := by
    unfold gFun
    rw [hlpu]
    have h3 : Real.log 3 ≤ Real.log (1 + Real.log u) :=
      Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hgu_gt : (6.36 : ℝ) < gFun u := by linarith [hgu_ge, log_three_gt_109]
  unfold gFun at *
  rw [hlp14, hlpu] at *
  have h145 := log_14_5_lt_268
  have hadd : 1 + (Real.log 14.5 + Real.log u) = 1 + Real.log 14.5 + Real.log u := by ring
  rw [hadd]
  linarith

-- Lemma 3.1(6): x * log2Plus (1 / x^2) <= 2 for all x > 0.

noncomputable def log2Plus (y : ℝ) : ℝ := max 0 (Real.log y / Real.log 2)

lemma mul_log2Plus_inv_sq_le {x : ℝ} (hx : 0 < x) :
    x * log2Plus (1 / x ^ 2) ≤ 2 := by
  unfold log2Plus
  by_cases hx1 : 1 ≤ x
  · have hle : 1 / x ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos hx 2)]
      nlinarith
    have hlog : Real.log (1 / x ^ 2) ≤ 0 := Real.log_nonpos (by positivity) hle
    have hdiv : Real.log (1 / x ^ 2) / Real.log 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hlog (le_of_lt (Real.log_pos (by norm_num)))
    rw [max_eq_left hdiv]
    norm_num
  · push_neg at hx1
    have hgt : 1 < 1 / x ^ 2 := by
      rw [one_lt_div (pow_pos hx 2)]
      nlinarith
    have hlogpos : 0 < Real.log (1 / x ^ 2) / Real.log 2 :=
      div_pos (Real.log_pos hgt) (Real.log_pos (by norm_num))
    rw [max_eq_right (le_of_lt hlogpos)]
    have h1 : Real.log (1 / x ^ 2) = -2 * Real.log x := by
      rw [one_div, Real.log_inv, Real.log_pow]
      ring
    rw [h1]
    have hlog_neg : -Real.log x ≤ 1 / (Real.exp 1 * x) := by
      have hpos : 0 < 1 / (Real.exp 1 * x) := by positivity
      have hle := Real.log_le_sub_one_of_pos hpos
      rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hx),
        Real.log_exp] at hle
      rw [one_div]
      linarith
    have hmul : x * (-2 * Real.log x) ≤ 2 / Real.exp 1 := by
      have := mul_le_mul_of_nonneg_left hlog_neg (show (0 : ℝ) ≤ 2 * x by linarith)
      have hlhs : 2 * x * (-Real.log x) = x * (-2 * Real.log x) := by ring
      have hrhs : 2 * x * (1 / (Real.exp 1 * x)) = 2 / Real.exp 1 := by
        field_simp [ne_of_gt hx, ne_of_gt (Real.exp_pos 1)]
      linarith
    have hl2 : (0.69 : ℝ) < Real.log 2 := log_two_gt_069
    have he : (2.713 : ℝ) < Real.exp 1 := exp_one_gt_2713
    rw [mul_div_assoc', div_le_iff₀ (Real.log_pos (by norm_num))]
    have h2e : 2 / Real.exp 1 ≤ 2 * Real.log 2 := by
      rw [div_le_iff₀ (Real.exp_pos 1)]
      nlinarith
    linarith

-- Lemma 3.1(7): Explicit finite series upper bounds.

lemma sum_inv_two_pow_le (N : ℕ) :
    ∑ r ∈ Finset.range N, (1 : ℝ) / (2 : ℝ) ^ r ≤ 2 := by
  have h : ∑ r ∈ Finset.range N, ((1 : ℝ) / 2) ^ r = 2 * (1 - ((1 : ℝ) / 2) ^ N) := by
    rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
    ring
  have heq : (∑ r ∈ Finset.range N, (1 : ℝ) / (2 : ℝ) ^ r) =
      ∑ r ∈ Finset.range N, ((1 : ℝ) / 2) ^ r := by
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [one_div_pow]
  rw [heq, h]
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ N := by positivity
  linarith

lemma sum_r_div_two_pow_le (N : ℕ) :
    ∑ r ∈ Finset.range N, (r : ℝ) / (2 : ℝ) ^ r ≤ 2 := by
  have hclosed : ∀ n : ℕ, ∑ r ∈ Finset.range (n + 1), (r : ℝ) / (2 : ℝ) ^ r =
      2 - ((n : ℝ) + 2) / (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
      rw [hpow]
      have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [hne]
      ring
  cases N with
  | zero => norm_num
  | succ n =>
    rw [hclosed n]
    have hnn : (0 : ℝ) ≤ ((n : ℝ) + 2) / (2 : ℝ) ^ n := by positivity
    linarith

lemma sum_g_two_psi_four_pow_le (N : ℕ) :
    ∑ r ∈ Finset.range N, gFun (2 * psi * (4 : ℝ) ^ r) / (2 : ℝ) ^ r ≤ 41 := by
  have hterm : ∀ r : ℕ, gFun (2 * psi * (4 : ℝ) ^ r) / (2 : ℝ) ^ r ≤
      (10 + 5 * Real.log 2) * (1 / (2 : ℝ) ^ r) + (10 * Real.log 2) * ((r : ℝ) / (2 : ℝ) ^ r) := by
    intro r
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    have hge : Real.exp 1 ≤ 2 * psi * (4 : ℝ) ^ r := by
      unfold psi
      have he12 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
      nlinarith [Real.exp_pos 1]
    have hlp : logPlus (2 * psi * (4 : ℝ) ^ r) = 2 + Real.log 2 + 2 * (r : ℝ) * Real.log 2 := by
      rw [logPlus_eq_log_of_ge_exp hge, psi]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos 2)),
        Real.log_exp, Real.log_pow]
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]
        ring
      rw [hlog4]
      ring
    have h5 := gFun_le_five_logPlus (2 * psi * (4 : ℝ) ^ r)
    rw [hlp] at h5
    have hpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    rw [div_le_iff₀ hpos]
    have hrhs : ((10 + 5 * Real.log 2) * (1 / (2 : ℝ) ^ r) +
        (10 * Real.log 2) * ((r : ℝ) / (2 : ℝ) ^ r)) * (2 : ℝ) ^ r =
        10 + 5 * Real.log 2 + 10 * (r : ℝ) * Real.log 2 := by
      field_simp [ne_of_gt hpos]
    rw [hrhs]
    linarith
  calc ∑ r ∈ Finset.range N, gFun (2 * psi * (4 : ℝ) ^ r) / (2 : ℝ) ^ r
      ≤ ∑ r ∈ Finset.range N, ((10 + 5 * Real.log 2) * (1 / (2 : ℝ) ^ r) +
          (10 * Real.log 2) * ((r : ℝ) / (2 : ℝ) ^ r)) :=
        Finset.sum_le_sum (fun r _ => hterm r)
    _ = (10 + 5 * Real.log 2) * (∑ r ∈ Finset.range N, 1 / (2 : ℝ) ^ r) +
        (10 * Real.log 2) * (∑ r ∈ Finset.range N, (r : ℝ) / (2 : ℝ) ^ r) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (10 + 5 * Real.log 2) * 2 + (10 * Real.log 2) * 2 := by
        have h1 := sum_inv_two_pow_le N
        have h2 := sum_r_div_two_pow_le N
        have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        nlinarith
    _ ≤ 41 := by linarith [log_two_lt_070]

lemma sum_inv_three_add_q_log2_sq_le (N : ℕ) :
    ∑ q ∈ Finset.range N, (1 : ℝ) / (3 + (q : ℝ) * Real.log 2) ^ 2 ≤ 0.6 := by
  cases N with
  | zero => norm_num
  | succ m =>
    rw [Finset.sum_range_succ']
    have h0 : (1 : ℝ) / (3 + ((0 : ℕ) : ℝ) * Real.log 2) ^ 2 = 1 / 9 := by norm_num
    rw [h0]
    have htele : ∀ k : ℕ, (1 : ℝ) / (3 + ((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 ≤
        (1 / Real.log 2) * (1 / (3 + (k : ℝ) * Real.log 2) - 1 / (3 + ((k + 1 : ℕ) : ℝ) * Real.log 2)) := by
      intro k
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have ha : 0 < 3 + (k : ℝ) * Real.log 2 := by positivity
      have hb : 0 < 3 + ((k + 1 : ℕ) : ℝ) * Real.log 2 := by positivity
      have heq : (1 / Real.log 2) * (1 / (3 + (k : ℝ) * Real.log 2) - 1 / (3 + ((k + 1 : ℕ) : ℝ) * Real.log 2)) =
          1 / ((3 + (k : ℝ) * Real.log 2) * (3 + ((k + 1 : ℕ) : ℝ) * Real.log 2)) := by
        field_simp [ne_of_gt hl2, ne_of_gt ha, ne_of_gt hb]
        push_cast; ring
      rw [heq, one_div_le_one_div (pow_pos hb 2) (mul_pos ha hb)]
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (le_of_lt hb)
    have hsum : ∑ k ∈ Finset.range m, (1 : ℝ) / (3 + ((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 ≤
        1 / (3 * Real.log 2) := by
      calc ∑ k ∈ Finset.range m, (1 : ℝ) / (3 + ((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2
          ≤ ∑ k ∈ Finset.range m, (1 / Real.log 2) *
              (1 / (3 + (k : ℝ) * Real.log 2) - 1 / (3 + ((k + 1 : ℕ) : ℝ) * Real.log 2)) :=
            Finset.sum_le_sum (fun k _ => htele k)
        _ = (1 / Real.log 2) * ∑ k ∈ Finset.range m,
              (1 / (3 + (k : ℝ) * Real.log 2) - 1 / (3 + ((k + 1 : ℕ) : ℝ) * Real.log 2)) := by
            rw [← Finset.mul_sum]
        _ = (1 / Real.log 2) * (1 / 3 - 1 / (3 + (m : ℝ) * Real.log 2)) := by
            rw [Finset.sum_range_sub' (fun k => (1 : ℝ) / (3 + (k : ℝ) * Real.log 2)) m]
            simp
        _ ≤ (1 / Real.log 2) * (1 / 3) := by
            have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
            have : 0 ≤ 1 / (3 + (m : ℝ) * Real.log 2) := by positivity
            nlinarith [one_div_pos.mpr hl2]
        _ = 1 / (3 * Real.log 2) := by ring
    have hl2 : (0.69 : ℝ) < Real.log 2 := log_two_gt_069
    have hbound : 1 / (3 * Real.log 2) ≤ 1 / (3 * 0.69) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith

lemma sum_inv_two_add_q_log2_cube_le (N : ℕ) :
    ∑ q ∈ Finset.range N, (1 : ℝ) / (2 + (q : ℝ) * Real.log 2) ^ 3 ≤ 0.31 := by
  cases N with
  | zero => norm_num
  | succ m =>
    rw [Finset.sum_range_succ']
    have h0 : (1 : ℝ) / (2 + ((0 : ℕ) : ℝ) * Real.log 2) ^ 3 = 1 / 8 := by norm_num
    rw [h0]
    have htele : ∀ k : ℕ, (1 : ℝ) / (2 + ((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 3 ≤
        (1 / (2 * Real.log 2)) *
          (1 / (2 + (k : ℝ) * Real.log 2) ^ 2 - 1 / (2 + ((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2) := by
      intro k
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      set a := 2 + (k : ℝ) * Real.log 2
      set b := 2 + ((k + 1 : ℕ) : ℝ) * Real.log 2
      have ha : 0 < a := by positivity
      have hb : 0 < b := by positivity
      have hba : b - a = Real.log 2 := by simp only [a, b]; push_cast; ring
      have heq : (1 / (2 * Real.log 2)) * (1 / a ^ 2 - 1 / b ^ 2) =
          (a + b) / (2 * a ^ 2 * b ^ 2) := by
        have hba2 : b ^ 2 - a ^ 2 = (b - a) * (a + b) := by ring
        field_simp [ne_of_gt hl2, ne_of_gt ha, ne_of_gt hb]
        rw [hba2, hba]
      rw [heq, div_le_div_iff₀ (pow_pos hb 3) (by positivity)]
      have hab : a ≤ b := by linarith
      have hquad : 2 * a ^ 2 ≤ (a + b) * b := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hquad (sq_nonneg b)
      linarith [show (a + b) * b * b ^ 2 = (a + b) * b ^ 3 by ring,
                show 2 * a ^ 2 * b ^ 2 = 1 * (2 * a ^ 2 * b ^ 2) by ring]
    have hsum : ∑ k ∈ Finset.range m, (1 : ℝ) / (2 + ((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 3 ≤
        1 / (8 * Real.log 2) := by
      calc ∑ k ∈ Finset.range m, (1 : ℝ) / (2 + ((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 3
          ≤ ∑ k ∈ Finset.range m, (1 / (2 * Real.log 2)) *
              (1 / (2 + (k : ℝ) * Real.log 2) ^ 2 - 1 / (2 + ((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2) :=
            Finset.sum_le_sum (fun k _ => htele k)
        _ = (1 / (2 * Real.log 2)) * ∑ k ∈ Finset.range m,
              (1 / (2 + (k : ℝ) * Real.log 2) ^ 2 - 1 / (2 + ((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2) := by
            rw [← Finset.mul_sum]
        _ = (1 / (2 * Real.log 2)) * (1 / 4 - 1 / (2 + (m : ℝ) * Real.log 2) ^ 2) := by
            rw [Finset.sum_range_sub' (fun k => (1 : ℝ) / (2 + (k : ℝ) * Real.log 2) ^ 2) m]
            norm_num
        _ ≤ (1 / (2 * Real.log 2)) * (1 / 4) := by
            have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
            have : 0 ≤ 1 / (2 + (m : ℝ) * Real.log 2) ^ 2 := by positivity
            nlinarith [one_div_pos.mpr (show 0 < 2 * Real.log 2 by linarith)]
        _ = 1 / (8 * Real.log 2) := by ring
    have hl2 : (0.69 : ℝ) < Real.log 2 := log_two_gt_069
    have hbound : 1 / (8 * Real.log 2) ≤ 1 / (8 * 0.69) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith

lemma sum_exp_neg_two_pow_half_le (N : ℕ) :
    ∑ k ∈ Finset.range N, Real.exp (-((2 : ℝ) ^ ((k : ℝ) / 2))) ≤ 1 := by
  have hsqrt2 : (1.41 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hstep : ∀ m : ℕ, (2.8 : ℝ) + (m : ℝ) ≤ (2 : ℝ) ^ (((3 + m : ℕ) : ℝ) / 2) := by
    intro m
    induction m with
    | zero =>
      have h3 : (2 : ℝ) ^ (((3 + 0 : ℕ) : ℝ) / 2) = 2 * Real.sqrt 2 := by
        have h1 : (((3 + 0 : ℕ) : ℝ) / 2) = 1 + (1 : ℝ) / 2 := by norm_num
        rw [h1, Real.rpow_add (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
      rw [h3]
      norm_num
      linarith
    | succ m ih =>
      have hmul : (2 : ℝ) ^ (((3 + (m + 1) : ℕ) : ℝ) / 2) =
          Real.sqrt 2 * (2 : ℝ) ^ (((3 + m : ℕ) : ℝ) / 2) := by
        have h1 : (((3 + (m + 1) : ℕ) : ℝ) / 2) = (1 : ℝ) / 2 + ((3 + m : ℕ) : ℝ) / 2 := by
          push_cast; ring
        rw [h1, Real.rpow_add (by norm_num), Real.sqrt_eq_rpow]
      rw [hmul]
      have hge28 : (2.8 : ℝ) ≤ (2 : ℝ) ^ (((3 + m : ℕ) : ℝ) / 2) := by
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      push_cast at ih hge28 ⊢
      nlinarith
  have he1 : (2.713 : ℝ) < Real.exp 1 := exp_one_gt_2713
  have hexp_inv : Real.exp (-1) < (0.37 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hexp_s2 : Real.exp (-Real.sqrt 2) < (0.25 : ℝ) := by
    have h1 : Real.exp (-Real.sqrt 2) < Real.exp (-1.41) :=
      Real.exp_lt_exp.mpr (by linarith)
    have h2 : (4 : ℝ) < Real.exp 1.41 := by
      have := exp_ge_taylor5 (by norm_num : (0 : ℝ) ≤ 1.41)
      linarith
    have h3 : Real.exp (-1.41) < (0.25 : ℝ) := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1.41) (by norm_num)]
      linarith
    linarith
  have hexp_2 : Real.exp (-2) < (0.14 : ℝ) := by
    have h1 : Real.exp (-2) = (Real.exp (-1)) ^ (2 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    nlinarith [Real.exp_pos (-1)]
  have hexp_28 : Real.exp (-2.8) < (0.065 : ℝ) := by
    have h1 := exp_ge_taylor5 (by norm_num : (0 : ℝ) ≤ 1.4)
    have h2 : (1 + (1.4 : ℝ) + (1.4 : ℝ) ^ 2 / 2 + (1.4 : ℝ) ^ 3 / 6 + (1.4 : ℝ) ^ 4 / 24 + (1.4 : ℝ) ^ 5 / 120) ^ (2 : ℕ) ≤
        (Real.exp 1.4) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) h1 2
    rw [← Real.exp_nat_mul] at h2
    have h3 : ((2 : ℕ) : ℝ) * (1.4 : ℝ) = 2.8 := by norm_num
    rw [h3] at h2
    have h4 : (15.5 : ℝ) < (1 + (1.4 : ℝ) + (1.4 : ℝ) ^ 2 / 2 + (1.4 : ℝ) ^ 3 / 6 + (1.4 : ℝ) ^ 4 / 24 + (1.4 : ℝ) ^ 5 / 120) ^ (2 : ℕ) := by
      norm_num
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2.8) (by norm_num)]
    linarith
  set M := max N 3
  have hmono : ∑ k ∈ Finset.range N, Real.exp (-((2 : ℝ) ^ ((k : ℝ) / 2))) ≤
      ∑ k ∈ Finset.range M, Real.exp (-((2 : ℝ) ^ ((k : ℝ) / 2))) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left N 3))
      (fun _ _ _ => le_of_lt (Real.exp_pos _))
  have hsplit : ∑ k ∈ Finset.range M, Real.exp (-((2 : ℝ) ^ ((k : ℝ) / 2))) =
      ∑ k ∈ Finset.range 3, Real.exp (-((2 : ℝ) ^ ((k : ℝ) / 2))) +
      ∑ m ∈ Finset.range (M - 3), Real.exp (-((2 : ℝ) ^ (((3 + m : ℕ) : ℝ) / 2))) := by
    have hMeq : M = 3 + (M - 3) := by omega
    conv_lhs => rw [hMeq, Finset.sum_range_add]
  have hhead : ∑ k ∈ Finset.range 3, Real.exp (-((2 : ℝ) ^ ((k : ℝ) / 2))) =
      Real.exp (-1) + Real.exp (-Real.sqrt 2) + Real.exp (-2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (2 : ℝ) ^ (((0 : ℕ) : ℝ) / 2) = 1 := by norm_num
    have h1 : (2 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow]; norm_num
    have h2 : (2 : ℝ) ^ (((2 : ℕ) : ℝ) / 2) = 2 := by norm_num
    rw [h0, h1, h2]
  have htail : ∑ m ∈ Finset.range (M - 3), Real.exp (-((2 : ℝ) ^ (((3 + m : ℕ) : ℝ) / 2))) ≤
      Real.exp (-2.8) / (1 - Real.exp (-1)) := by
    have hterm : ∀ m ∈ Finset.range (M - 3),
        Real.exp (-((2 : ℝ) ^ (((3 + m : ℕ) : ℝ) / 2))) ≤ Real.exp (-2.8) * (Real.exp (-1)) ^ m := by
      intro m _
      calc Real.exp (-((2 : ℝ) ^ (((3 + m : ℕ) : ℝ) / 2)))
          ≤ Real.exp (-(2.8 + (m : ℝ))) := Real.exp_le_exp.mpr (by linarith [hstep m])
        _ = Real.exp (-2.8) * Real.exp (-((m : ℝ))) := by rw [← Real.exp_add]; ring_nf
        _ = Real.exp (-2.8) * (Real.exp (-1)) ^ m := by rw [← Real.exp_nat_mul]; ring_nf
    have hgeom : ∑ m ∈ Finset.range (M - 3), (Real.exp (-1)) ^ m ≤ 1 / (1 - Real.exp (-1)) := by
      rw [geom_sum_eq (ne_of_lt (by linarith : Real.exp (-1) < 1))]
      have hpos : 0 < 1 - Real.exp (-1) := by linarith
      have hnn : 0 ≤ (Real.exp (-1)) ^ (M - 3) := by positivity
      have ha : (Real.exp (-1)) ^ (M - 3) - 1 = -(1 - (Real.exp (-1)) ^ (M - 3)) := by ring
      have hb : Real.exp (-1) - 1 = -(1 - Real.exp (-1)) := by ring
      rw [ha, hb, neg_div_neg_eq]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
    calc ∑ m ∈ Finset.range (M - 3), Real.exp (-((2 : ℝ) ^ (((3 + m : ℕ) : ℝ) / 2)))
        ≤ ∑ m ∈ Finset.range (M - 3), Real.exp (-2.8) * (Real.exp (-1)) ^ m :=
          Finset.sum_le_sum hterm
      _ = Real.exp (-2.8) * ∑ m ∈ Finset.range (M - 3), (Real.exp (-1)) ^ m := by
          rw [← Finset.mul_sum]
      _ ≤ Real.exp (-2.8) * (1 / (1 - Real.exp (-1))) :=
          mul_le_mul_of_nonneg_left hgeom (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-2.8) / (1 - Real.exp (-1)) := by ring
  have hdiv : Real.exp (-2.8) / (1 - Real.exp (-1)) ≤ 0.065 / (1 - 0.37) :=
    div_le_div₀ (by norm_num) (le_of_lt hexp_28) (by norm_num) (by linarith)
  linarith

-- Lemma 3.1(8): Exponential sum bounds.

lemma sum_exp_neg_mul_le {α : ℝ} (hα : 0 < α) (N : ℕ) :
    ∑ s ∈ Finset.Icc 1 N, Real.exp (-(s : ℝ) * α) ≤ 1 / α := by
  have hshift : ∑ s ∈ Finset.Icc 1 N, Real.exp (-(s : ℝ) * α) =
      Real.exp (-α) * ∑ k ∈ Finset.range N, (Real.exp (-α)) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun s _ => s - 1) ?_ ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; dsimp only; omega
    · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; dsimp only at hab; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
    · intro s hs
      rw [Finset.mem_Icc] at hs
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
        rw [Nat.cast_sub hs.1]; simp
      rw [this]; ring
  rw [hshift]
  have hlt1 : Real.exp (-α) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  rw [geom_sum_eq (ne_of_lt hlt1)]
  have hpos : 0 < 1 - Real.exp (-α) := by linarith
  have hnn : 0 ≤ (Real.exp (-α)) ^ N := by positivity
  have h1 : Real.exp (-α) * (((Real.exp (-α)) ^ N - 1) / (Real.exp (-α) - 1)) ≤
      Real.exp (-α) / (1 - Real.exp (-α)) := by
    have ha : (Real.exp (-α)) ^ N - 1 = -(1 - (Real.exp (-α)) ^ N) := by ring
    have hb : Real.exp (-α) - 1 = -(1 - Real.exp (-α)) := by ring
    rw [ha, hb, neg_div_neg_eq, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by nlinarith [Real.exp_pos (-α)]) (le_of_lt hpos)
  have h2 : Real.exp (-α) / (1 - Real.exp (-α)) = 1 / (Real.exp α - 1) := by
    have hmul : Real.exp α * Real.exp (-α) = 1 := by rw [← Real.exp_add]; simp
    have hne : Real.exp α - 1 ≠ 0 := ne_of_gt (by linarith [Real.add_one_le_exp α])
    field_simp [ne_of_gt hpos, hne]
    nlinarith
  have h3 : 1 / (Real.exp α - 1) ≤ 1 / α :=
    one_div_le_one_div_of_le hα (by linarith [Real.add_one_le_exp α])
  linarith

lemma sum_two_pow_exp_le {α : ℝ} (hα : 0 < α) (N : ℕ) :
    ∑ j ∈ Finset.range N, (2 : ℝ) ^ (j + 1) * Real.exp (-((2 : ℝ) ^ j) * α / 4) ≤ 16 / α := by
  have hterm : ∀ j : ℕ, (2 : ℝ) ^ (j + 1) * Real.exp (-((2 : ℝ) ^ j) * α / 4) ≤
      (16 / α) * (Real.exp (-(if j = 0 then (0 : ℝ) else (2 : ℝ) ^ (j - 1)) * α / 4) -
        Real.exp (-((2 : ℝ) ^ j) * α / 4)) := by
    intro j
    set a : ℝ := if j = 0 then 0 else (2 : ℝ) ^ (j - 1)
    set b : ℝ := (2 : ℝ) ^ j
    have hba : 4 * (b - a) ≥ (2 : ℝ) ^ (j + 1) := by
      cases j with
      | zero => simp [a, b]; norm_num
      | succ m =>
        simp only [a, b, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have : (2 : ℝ) ^ (m + 2) = 4 * ((2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ m) := by ring
        linarith
    have hexp_diff : Real.exp (-a * α / 4) - Real.exp (-b * α / 4) ≥
        ((b - a) * α / 4) * Real.exp (-b * α / 4) := by
      have h1 : 1 + (b - a) * α / 4 ≤ Real.exp ((b - a) * α / 4) := by
        simpa [add_comm] using Real.add_one_le_exp ((b - a) * α / 4)
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-b * α / 4)))
      rw [← Real.exp_add] at h2
      have h3 : (b - a) * α / 4 + -b * α / 4 = -a * α / 4 := by ring
      rw [h3] at h2
      linarith
    have hmul := mul_le_mul_of_nonneg_left hexp_diff (show (0 : ℝ) ≤ 16 / α by positivity)
    have hsimp : (16 / α) * (((b - a) * α / 4) * Real.exp (-b * α / 4)) =
        (4 * (b - a)) * Real.exp (-b * α / 4) := by
      field_simp [ne_of_gt hα]
      ring
    rw [hsimp] at hmul
    have h4 := mul_le_mul_of_nonneg_right hba (le_of_lt (Real.exp_pos (-b * α / 4)))
    linarith
  calc ∑ j ∈ Finset.range N, (2 : ℝ) ^ (j + 1) * Real.exp (-((2 : ℝ) ^ j) * α / 4)
      ≤ ∑ j ∈ Finset.range N, (16 / α) *
          (Real.exp (-(if j = 0 then (0 : ℝ) else (2 : ℝ) ^ (j - 1)) * α / 4) -
            Real.exp (-((2 : ℝ) ^ j) * α / 4)) :=
        Finset.sum_le_sum (fun j _ => hterm j)
    _ = (16 / α) * ∑ j ∈ Finset.range N,
          (Real.exp (-(if j = 0 then (0 : ℝ) else (2 : ℝ) ^ (j - 1)) * α / 4) -
            Real.exp (-((2 : ℝ) ^ j) * α / 4)) := by
        rw [← Finset.mul_sum]
    _ = (16 / α) * (1 - Real.exp (-(if N = 0 then (0 : ℝ) else (2 : ℝ) ^ (N - 1)) * α / 4)) := by
        congr 1
        have htele := Finset.sum_range_sub'
          (fun j => Real.exp (-(if j = 0 then (0 : ℝ) else (2 : ℝ) ^ (j - 1)) * α / 4)) N
        have heq : (∑ j ∈ Finset.range N,
            (Real.exp (-(if j = 0 then (0 : ℝ) else (2 : ℝ) ^ (j - 1)) * α / 4) -
              Real.exp (-((2 : ℝ) ^ j) * α / 4))) =
            ∑ j ∈ Finset.range N,
            (Real.exp (-(if j = 0 then (0 : ℝ) else (2 : ℝ) ^ (j - 1)) * α / 4) -
              Real.exp (-(if j + 1 = 0 then (0 : ℝ) else (2 : ℝ) ^ (j + 1 - 1)) * α / 4)) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp
        rw [heq, htele]
        simp
    _ ≤ 16 / α := by
        have hpos : 0 < Real.exp (-(if N = 0 then (0 : ℝ) else (2 : ℝ) ^ (N - 1)) * α / 4) :=
          Real.exp_pos _
        have h16 : 0 < 16 / α := by positivity
        nlinarith

end Stage2_AnalyticBounds

-- Stage3_MartingaleCore
section Stage3_MartingaleCore

open MeasureTheory ProbabilityTheory Real Finset

-- Single-coordinate and per-arm factorization of the product Gaussian tape measure.

def DependsOnlyOff {K T : ℕ} {α : Type*} (p₀ : Fin K × Fin T) (f : Tape K T → α) : Prop :=
  ∀ ω ω' : Tape K T, (∀ p, p ≠ p₀ → ω p = ω' p) → f ω = f ω'

lemma lintegral_pi_subtype_singleton {K T : ℕ} (μ : Fin K → ℝ) (p₀ : Fin K × Fin T)
    (h : ℝ → ENNReal) (hh : Measurable h) :
    ∫⁻ x : ({p : Fin K × Fin T // p = p₀} → ℝ), h (x ⟨p₀, rfl⟩)
      ∂(Measure.pi (fun i : {p : Fin K × Fin T // p = p₀} => gaussianReal (μ i.1.1) 1)) =
    ∫⁻ y : ℝ, h y ∂(gaussianReal (μ p₀.1) 1) := by
  let ν := gaussianReal (μ p₀.1) 1
  let e : ℝ → ({p : Fin K × Fin T // p = p₀} → ℝ) := fun y _ => y
  have he_meas : Measurable e := by
    rw [measurable_pi_iff]
    intro _
    exact measurable_id
  have hpi : Measure.pi (fun i : {p : Fin K × Fin T // p = p₀} => gaussianReal (μ i.1.1) 1) =
      Measure.map e ν := by
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply he_meas (MeasurableSet.univ_pi hs)]
    have hpre : e ⁻¹' Set.univ.pi s = s ⟨p₀, rfl⟩ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, e]
      constructor
      · intro hy; exact hy ⟨p₀, rfl⟩
      · intro hy ⟨p, hp⟩; subst hp; exact hy
    rw [hpre]
    have huniv : (Finset.univ : Finset {p : Fin K × Fin T // p = p₀}) = {⟨p₀, rfl⟩} := by
      ext ⟨p, hp⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact hp
    rw [huniv, Finset.prod_singleton]
  have hcomp : Measurable (fun x : {p : Fin K × Fin T // p = p₀} → ℝ => h (x ⟨p₀, rfl⟩)) :=
    hh.comp (measurable_pi_apply (⟨p₀, rfl⟩ : {p : Fin K × Fin T // p = p₀}))
  rw [hpi, lintegral_map hcomp he_meas]

lemma lintegral_tape_dependsOnlyOff_mul {K T : ℕ} (μ : Fin K → ℝ) (p₀ : Fin K × Fin T)
    {F : Tape K T → ENNReal} (hFm : Measurable F) (hFoff : DependsOnlyOff p₀ F)
    {h : ℝ → ENNReal} (hhm : Measurable h) :
    ∫⁻ ω, F ω * h (ω p₀) ∂(tapeMeasure K T μ) =
      (∫⁻ ω, F ω ∂(tapeMeasure K T μ)) * (∫⁻ x, h x ∂(gaussianReal (μ p₀.1) 1)) := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin K × Fin T => ℝ) (fun p => p = p₀)
  let ν₁ := Measure.pi (fun i : {p : Fin K × Fin T // p = p₀} => gaussianReal (μ i.1.1) 1)
  let ν₂ := Measure.pi (fun i : {p : Fin K × Fin T // ¬ p = p₀} => gaussianReal (μ i.1.1) 1)
  have hmp : MeasurePreserving e (tapeMeasure K T μ) (ν₁.prod ν₂) := by
    unfold tapeMeasure
    convert measurePreserving_piEquivPiSubtypeProd (fun p : Fin K × Fin T => gaussianReal (μ p.1) 1)
      (fun p => p = p₀) using 1
    simp only [ν₁, ν₂]
    congr 1
    congr 1
    exact Subsingleton.elim _ _
  have hmp_symm : MeasurePreserving e.symm (ν₁.prod ν₂) (tapeMeasure K T μ) := hmp.symm
  let lift₂ : ({p : Fin K × Fin T // ¬ p = p₀} → ℝ) → Tape K T :=
    fun y p => if hp : p = p₀ then 0 else y ⟨p, hp⟩
  have hlift₂_meas : Measurable lift₂ := by
    rw [measurable_pi_iff]
    intro p
    dsimp only [lift₂]
    split_ifs with hp
    · exact measurable_const
    · exact measurable_pi_apply (⟨p, hp⟩ : {p : Fin K × Fin T // ¬ p = p₀})
  have hF_eq : ∀ z : ({p : Fin K × Fin T // p = p₀} → ℝ) × ({p : Fin K × Fin T // ¬ p = p₀} → ℝ),
      F (e.symm z) = F (lift₂ z.2) := by
    intro z
    apply hFoff
    intro p hp
    simp [e, lift₂, hp, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  have hh_eq : ∀ z : ({p : Fin K × Fin T // p = p₀} → ℝ) × ({p : Fin K × Fin T // ¬ p = p₀} → ℝ),
      h (e.symm z p₀) = h (z.1 ⟨p₀, rfl⟩) := by
    intro z
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  have hm_Fh : Measurable (fun ω : Tape K T => F ω * h (ω p₀)) :=
    hFm.mul (hhm.comp (measurable_pi_apply p₀))
  have hm_snd : Measurable (fun z : ({p : Fin K × Fin T // p = p₀} → ℝ) × ({p : Fin K × Fin T // ¬ p = p₀} → ℝ) =>
      F (lift₂ z.2)) :=
    (hFm.comp hlift₂_meas).comp measurable_snd
  have hm_eval : Measurable (fun x : {p : Fin K × Fin T // p = p₀} → ℝ => x ⟨p₀, rfl⟩) :=
    measurable_pi_apply (⟨p₀, rfl⟩ : {p : Fin K × Fin T // p = p₀})
  have hm_fst : Measurable (fun z : ({p : Fin K × Fin T // p = p₀} → ℝ) × ({p : Fin K × Fin T // ¬ p = p₀} → ℝ) =>
      h (z.1 ⟨p₀, rfl⟩)) :=
    (hhm.comp hm_eval).comp measurable_fst
  have hm_prod : Measurable (fun z : ({p : Fin K × Fin T // p = p₀} → ℝ) × ({p : Fin K × Fin T // ¬ p = p₀} → ℝ) =>
      F (lift₂ z.2) * h (z.1 ⟨p₀, rfl⟩)) := hm_snd.mul hm_fst
  have hm_Flift : Measurable (fun y : {p : Fin K × Fin T // ¬ p = p₀} → ℝ => F (lift₂ y)) :=
    hFm.comp hlift₂_meas
  have hm_hx : Measurable (fun x : {p : Fin K × Fin T // p = p₀} → ℝ => h (x ⟨p₀, rfl⟩)) :=
    hhm.comp (measurable_pi_apply (⟨p₀, rfl⟩ : {p : Fin K × Fin T // p = p₀}))
  have h1 : ∫⁻ ω, F ω * h (ω p₀) ∂(tapeMeasure K T μ) =
      (∫⁻ y, F (lift₂ y) ∂ν₂) * (∫⁻ x, h (x ⟨p₀, rfl⟩) ∂ν₁) := by
    rw [← hmp_symm.lintegral_comp hm_Fh]
    have hcomp : (fun z => F (e.symm z) * h (e.symm z p₀)) =
        (fun z => F (lift₂ z.2) * h (z.1 ⟨p₀, rfl⟩)) := by
      funext z; rw [hF_eq z, hh_eq z]
    rw [hcomp, lintegral_prod _ hm_prod.aemeasurable]
    simp_rw [lintegral_mul_const _ hm_Flift]
    rw [lintegral_const_mul _ hm_hx]
  have h2 : ∫⁻ ω, F ω ∂(tapeMeasure K T μ) = ∫⁻ y, F (lift₂ y) ∂ν₂ := by
    rw [← hmp_symm.lintegral_comp hFm]
    have hcomp : (fun z => F (e.symm z)) = (fun z => F (lift₂ z.2)) := by
      funext z; exact hF_eq z
    rw [hcomp, lintegral_prod _ hm_snd.aemeasurable]
    dsimp only
    rw [lintegral_const, show ν₁ Set.univ = 1 from measure_univ, mul_one]
  rw [h1, h2, lintegral_pi_subtype_singleton μ p₀ h hhm]

lemma lintegral_tape_prod_arms {K T : ℕ} (μ : Fin K → ℝ) (U : Finset (Fin K))
    (f : Fin K → (Fin T → ℝ) → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ ω, (∏ i ∈ U, f i (fun r => ω (i, r))) ∂(tapeMeasure K T μ) =
      ∏ i ∈ U, ∫⁻ ω, f i (fun r => ω (i, r)) ∂(tapeMeasure K T μ) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    simp [measure_univ]
  | insert i₀ U' hi₀ ih =>
    simp_rw [Finset.prod_insert hi₀]
    rw [← ih]
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin K × Fin T => ℝ) (fun p => p.1 = i₀)
    let ν₁ := Measure.pi (fun i : {p : Fin K × Fin T // p.1 = i₀} => gaussianReal (μ i.1.1) 1)
    let ν₂ := Measure.pi (fun i : {p : Fin K × Fin T // ¬ p.1 = i₀} => gaussianReal (μ i.1.1) 1)
    have hmp : MeasurePreserving e (tapeMeasure K T μ) (ν₁.prod ν₂) :=
      measurePreserving_piEquivPiSubtypeProd (fun p : Fin K × Fin T => gaussianReal (μ p.1) 1)
        (fun p => p.1 = i₀)
    have hmp_symm := hmp.symm
    let g₁ : ({p : Fin K × Fin T // p.1 = i₀} → ℝ) → ENNReal :=
      fun x => f i₀ (fun r => x ⟨(i₀, r), rfl⟩)
    let g₂ : ({p : Fin K × Fin T // ¬ p.1 = i₀} → ℝ) → ENNReal :=
      fun y => ∏ i ∈ U', f i (fun r => if h : i = i₀ then 0 else y ⟨(i, r), h⟩)
    have hg₁ : Measurable g₁ :=
      (hf i₀).comp (measurable_pi_lambda _ (fun r => measurable_pi_apply (⟨(i₀, r), rfl⟩ : {p : Fin K × Fin T // p.1 = i₀})))
    have hg₂ : Measurable g₂ := by
      refine Finset.measurable_prod U' (fun i _ => (hf i).comp (measurable_pi_lambda _ (fun r => ?_)))
      split_ifs with h
      · exact measurable_const
      · exact measurable_pi_apply (⟨(i, r), h⟩ : {p : Fin K × Fin T // ¬ p.1 = i₀})
    have hA : Measurable (fun ω : Tape K T => f i₀ (fun r => ω (i₀, r))) :=
      (hf i₀).comp (measurable_pi_lambda _ (fun r => measurable_pi_apply (i₀, r)))
    have hB : Measurable (fun ω : Tape K T => ∏ i ∈ U', f i (fun r => ω (i, r))) :=
      Finset.measurable_prod U' (fun i _ => (hf i).comp (measurable_pi_lambda _ (fun r => measurable_pi_apply (i, r))))
    have hm_g1g2 : Measurable (fun z : ({p : Fin K × Fin T // p.1 = i₀} → ℝ) × ({p : Fin K × Fin T // ¬ p.1 = i₀} → ℝ) =>
        g₁ z.1 * g₂ z.2) := (hg₁.comp measurable_fst).mul (hg₂.comp measurable_snd)
    have hm_g1 : Measurable (fun z : ({p : Fin K × Fin T // p.1 = i₀} → ℝ) × ({p : Fin K × Fin T // ¬ p.1 = i₀} → ℝ) =>
        g₁ z.1) := hg₁.comp measurable_fst
    have hm_g2 : Measurable (fun z : ({p : Fin K × Fin T // p.1 = i₀} → ℝ) × ({p : Fin K × Fin T // ¬ p.1 = i₀} → ℝ) =>
        g₂ z.2) := hg₂.comp measurable_snd
    have hcomp_prod : (fun z => f i₀ (fun r => e.symm z (i₀, r)) *
          ∏ i ∈ U', f i (fun r => e.symm z (i, r))) = fun z => g₁ z.1 * g₂ z.2 := by
      funext z
      congr 1
      · congr 1; funext r; simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
      · refine Finset.prod_congr rfl (fun i hi => ?_)
        have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
        congr 1; funext r; simp [e, hne, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    have hcomp₁ : (fun z => f i₀ (fun r => e.symm z (i₀, r))) = fun z => g₁ z.1 := by
      funext z; congr 1; funext r; simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    have hcomp₂ : (fun z => ∏ i ∈ U', f i (fun r => e.symm z (i, r))) = fun z => g₂ z.2 := by
      funext z
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
      congr 1; funext r; simp [e, hne, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    have hmain : ∫⁻ ω, f i₀ (fun r => ω (i₀, r)) * ∏ i ∈ U', f i (fun r => ω (i, r)) ∂(tapeMeasure K T μ) =
        (∫⁻ x, g₁ x ∂ν₁) * (∫⁻ y, g₂ y ∂ν₂) := by
      rw [← hmp_symm.lintegral_comp (hA.mul hB), hcomp_prod, lintegral_prod _ hm_g1g2.aemeasurable]
      simp_rw [lintegral_const_mul _ hg₂]
      rw [lintegral_mul_const _ hg₁]
    have hleft : ∫⁻ ω, f i₀ (fun r => ω (i₀, r)) ∂(tapeMeasure K T μ) = ∫⁻ x, g₁ x ∂ν₁ := by
      rw [← hmp_symm.lintegral_comp hA, hcomp₁, lintegral_prod _ hm_g1.aemeasurable]
      simp_rw [lintegral_const, show ν₂ Set.univ = 1 from measure_univ, mul_one]
    have hright : ∫⁻ ω, (∏ i ∈ U', f i (fun r => ω (i, r))) ∂(tapeMeasure K T μ) = ∫⁻ y, g₂ y ∂ν₂ := by
      rw [← hmp_symm.lintegral_comp hB, hcomp₂, lintegral_prod _ hm_g2.aemeasurable]
      dsimp only
      rw [lintegral_const, show ν₁ Set.univ = 1 from measure_univ, mul_one]
    rw [hmain, hleft, hright]

-- Gaussian exponential moment for lintegral.

lemma lintegral_exp_centered_gaussian (m lam : ℝ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (lam * (x - m) - lam ^ 2 / 2)) ∂(gaussianReal m 1) = 1 := by
  have hint_raw : Integrable (fun x : ℝ => Real.exp (lam * x)) (gaussianReal m 1) :=
    integrable_exp_mul_gaussianReal lam
  have hfactor : (fun x : ℝ => Real.exp (lam * (x - m) - lam ^ 2 / 2)) =
      fun x => Real.exp (-lam * m - lam ^ 2 / 2) * Real.exp (lam * x) := by
    funext x
    rw [← Real.exp_add]
    congr 1; ring
  have hint : Integrable (fun x : ℝ => Real.exp (lam * (x - m) - lam ^ 2 / 2)) (gaussianReal m 1) := by
    rw [hfactor]
    exact hint_raw.const_mul _
  have hmgf : ∫ x : ℝ, Real.exp (lam * x) ∂(gaussianReal m 1) = Real.exp (m * lam + lam ^ 2 / 2) := by
    have h := mgf_gaussianReal (p := gaussianReal m 1) (X := id) (μ := m) (v := 1)
      (by simp) lam
    simpa [mgf] using h
  have hboch : ∫ x : ℝ, Real.exp (lam * (x - m) - lam ^ 2 / 2) ∂(gaussianReal m 1) = 1 := by
    rw [hfactor, integral_const_mul, hmgf, ← Real.exp_add]
    have h0 : -lam * m - lam ^ 2 / 2 + (m * lam + lam ^ 2 / 2) = 0 := by ring
    rw [h0, Real.exp_zero]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ => le_of_lt (Real.exp_pos _)), hboch, ENNReal.ofReal_one]

-- Lemma 3.2: Gaussian Bandit Martingale and Ville's Inequality.

noncomputable def martM {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ : Fin K → ℝ) (G : Finset (Fin K)) (ω : Tape K T) (t : ℕ) : ℝ :=
  ∑ u ∈ Finset.range t, if action S hK ω u ∈ G then -(seqReward S hK ω u - μ (action S hK ω u)) else 0

noncomputable def martV {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (G : Finset (Fin K)) (ω : Tape K T) (t : ℕ) : ℝ :=
  ∑ u ∈ Finset.range t, if action S hK ω u ∈ G then (1 : ℝ) else 0

noncomputable def martZ {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ : Fin K → ℝ) (G : Finset (Fin K)) (lam : ℝ) (ω : Tape K T) (t : ℕ) : ℝ :=
  Real.exp (lam * martM S hK μ G ω t - lam ^ 2 / 2 * martV S hK G ω t)

lemma martV_eq_sum_counts {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (G : Finset (Fin K)) (ω : Tape K T) (t : ℕ) :
    martV S hK G ω t = ∑ g ∈ G, (counts S hK ω t g : ℝ) := by
  induction t with
  | zero => simp [martV, counts]
  | succ t ih =>
    rw [martV, Finset.sum_range_succ, ← martV, ih]
    simp_rw [counts_succ, Nat.cast_add, Finset.sum_add_distrib]
    congr 1
    by_cases h : action S hK ω t ∈ G
    · simp [h]
    · simp [h]

lemma measurable_martM {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ : Fin K → ℝ) (G : Finset (Fin K)) (t : ℕ) :
    Measurable (fun ω : Tape K T => martM S hK μ G ω t) := by
  unfold martM
  refine Finset.measurable_sum _ (fun u _ => ?_)
  have hact := measurable_action S hK u
  have hrew := measurable_seqReward S hK u
  have hmu : Measurable (fun ω : Tape K T => μ (action S hK ω u)) :=
    (measurable_of_finite μ).comp hact
  exact Measurable.ite (hact MeasurableSet.of_discrete) (hrew.sub hmu).neg measurable_const

lemma measurable_martV {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (G : Finset (Fin K)) (t : ℕ) :
    Measurable (fun ω : Tape K T => martV S hK G ω t) := by
  unfold martV
  refine Finset.measurable_sum _ (fun u _ => ?_)
  exact Measurable.ite ((measurable_action S hK u) MeasurableSet.of_discrete)
    measurable_const measurable_const

lemma measurable_martZ {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ : Fin K → ℝ) (G : Finset (Fin K)) (lam : ℝ) (t : ℕ) :
    Measurable (fun ω : Tape K T => martZ S hK μ G lam ω t) :=
  ((measurable_const.mul (measurable_martM S hK μ G t)).sub
    (measurable_const.mul (measurable_martV S hK G t))).exp

-- Stopped martingale process W_t for Ville's inequality on finite horizon t <= T.

noncomputable def stoppedMartW {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ : Fin K → ℝ) (G : Finset (Fin K)) (lam a : ℝ) (ω : Tape K T) : ℕ → ℝ
  | 0 => 1
  | t + 1 =>
    if ∃ u ≤ t, Real.exp a ≤ martZ S hK μ G lam ω u then
      stoppedMartW S hK μ G lam a ω t
    else
      martZ S hK μ G lam ω (t + 1)

lemma stoppedMartW_nonneg {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ : Fin K → ℝ) (G : Finset (Fin K)) (lam a : ℝ) (ω : Tape K T) (t : ℕ) :
    0 ≤ stoppedMartW S hK μ G lam a ω t := by
  induction t with
  | zero => simp [stoppedMartW]
  | succ t ih =>
    unfold stoppedMartW
    split_ifs
    · exact ih
    · exact le_of_lt (Real.exp_pos _)

lemma measurable_stoppedMartW {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ : Fin K → ℝ) (G : Finset (Fin K)) (lam a : ℝ) (t : ℕ) :
    Measurable (fun ω : Tape K T => stoppedMartW S hK μ G lam a ω t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    unfold stoppedMartW
    have hset : MeasurableSet {ω : Tape K T | ∃ u ≤ t, Real.exp a ≤ martZ S hK μ G lam ω u} := by
      have heq : {ω : Tape K T | ∃ u ≤ t, Real.exp a ≤ martZ S hK μ G lam ω u} =
          ⋃ u ∈ Finset.range (t + 1), {ω : Tape K T | Real.exp a ≤ martZ S hK μ G lam ω u} := by
        ext ω; simp [Nat.lt_succ_iff]
      rw [heq]
      exact Finset.measurableSet_biUnion _ (fun u _ =>
        measurableSet_le measurable_const (measurable_martZ S hK μ G lam u))
    exact Measurable.ite hset ih (measurable_martZ S hK μ G lam (t + 1))

lemma stoppedMartW_eq_martZ_of_not_hit {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ : Fin K → ℝ) (G : Finset (Fin K)) (lam a : ℝ) (ω : Tape K T) (t : ℕ)
    (hno : ∀ u < t, martZ S hK μ G lam ω u < Real.exp a) :
    stoppedMartW S hK μ G lam a ω t = martZ S hK μ G lam ω t := by
  cases t with
  | zero => simp [stoppedMartW, martZ, martM, martV]
  | succ t =>
    unfold stoppedMartW
    have hnot : ¬ ∃ u ≤ t, Real.exp a ≤ martZ S hK μ G lam ω u := by
      push_neg
      intro u hu
      exact hno u (by omega)
    simp [hnot]

lemma stoppedMartW_ge_of_hit {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ : Fin K → ℝ) (G : Finset (Fin K)) (lam a : ℝ) (ω : Tape K T)
    {t : ℕ} (h : ∃ u ≤ t, Real.exp a ≤ martZ S hK μ G lam ω u) :
    Real.exp a ≤ stoppedMartW S hK μ G lam a ω t := by
  induction t with
  | zero =>
    obtain ⟨u, hu, hle⟩ := h
    have hu0 : u = 0 := by omega
    subst hu0
    simpa [stoppedMartW, martZ, martM, martV] using hle
  | succ t ih =>
    unfold stoppedMartW
    by_cases hprev : ∃ u ≤ t, Real.exp a ≤ martZ S hK μ G lam ω u
    · simp only [hprev, ↓reduceIte]
      exact ih hprev
    · simp only [hprev, ↓reduceIte]
      obtain ⟨u, hu, hle⟩ := h
      have hu_eq : u = t + 1 := by
        by_contra hne
        exact hprev ⟨u, by omega, hle⟩
      rwa [← hu_eq]

lemma lintegral_stoppedMartW {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ : Fin K → ℝ) (G : Finset (Fin K)) (lam a : ℝ) :
    ∀ t ≤ T, ∫⁻ ω, ENNReal.ofReal (stoppedMartW S hK μ G lam a ω t) ∂(tapeMeasure K T μ) = 1 := by
  intro t
  induction t with
  | zero =>
    intro _
    simp [stoppedMartW, measure_univ]
  | succ t ih =>
    intro ht
    rw [← ih (by omega)]
    -- Split by the finite partition E_{i,s} = {action t = i ∧ counts t i = s.1}
    let Pset : Fin K × Fin T → Set (Tape K T) :=
      fun p => {ω | action S hK ω t = p.1 ∧ counts S hK ω t p.1 = p.2.1}
    have hPmeas : ∀ p, MeasurableSet (Pset p) := fun p =>
      ((measurable_action S hK t) (measurableSet_singleton p.1)).inter
        ((measurable_counts_apply S hK t p.1) (measurableSet_singleton p.2.1))
    have hcover : ∀ ω : Tape K T, ∃! p : Fin K × Fin T, ω ∈ Pset p := by
      intro ω
      have hs : counts S hK ω t (action S hK ω t) < T :=
        lt_of_le_of_lt (counts_le_t S hK ω t _) (by omega)
      refine ⟨(action S hK ω t, ⟨counts S hK ω t (action S hK ω t), hs⟩), ⟨rfl, rfl⟩, ?_⟩
      rintro ⟨i, s⟩ ⟨hi, hs'⟩
      exact Prod.ext hi.symm (Fin.ext (by simp [hi, hs']))
    have hpart_fn : ∀ (F : Tape K T → ENNReal),
        (fun ω => F ω) = fun ω => ∑ p : Fin K × Fin T, (Pset p).indicator F ω := by
      intro F
      funext ω
      obtain ⟨p₀, hp₀, huniq⟩ := hcover ω
      rw [Finset.sum_eq_single p₀]
      · simp [Set.indicator, hp₀]
      · intro p _ hpne
        have hnot : ω ∉ Pset p := fun hp => hpne (huniq p hp)
        simp [Set.indicator, hnot]
      · intro h; exact absurd (Finset.mem_univ p₀) h
    have hmW1 : Measurable (fun ω : Tape K T => ENNReal.ofReal (stoppedMartW S hK μ G lam a ω (t + 1))) :=
      ENNReal.measurable_ofReal.comp (measurable_stoppedMartW S hK μ G lam a (t + 1))
    have hmW0 : Measurable (fun ω : Tape K T => ENNReal.ofReal (stoppedMartW S hK μ G lam a ω t)) :=
      ENNReal.measurable_ofReal.comp (measurable_stoppedMartW S hK μ G lam a t)
    rw [hpart_fn (fun ω => ENNReal.ofReal (stoppedMartW S hK μ G lam a ω (t + 1))),
      hpart_fn (fun ω => ENNReal.ofReal (stoppedMartW S hK μ G lam a ω t))]
    rw [lintegral_finset_sum _ (fun p _ => hmW1.indicator (hPmeas p)),
      lintegral_finset_sum _ (fun p _ => hmW0.indicator (hPmeas p))]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    -- On Pset p, split further on whether the stopping condition already triggered by time t
    let Hit : Set (Tape K T) := {ω | ∃ u ≤ t, Real.exp a ≤ martZ S hK μ G lam ω u}
    have hHit_meas : MeasurableSet Hit := by
      have heq : Hit = ⋃ u ∈ Finset.range (t + 1), {ω : Tape K T | Real.exp a ≤ martZ S hK μ G lam ω u} := by
        ext ω; simp [Hit, Nat.lt_succ_iff]
      rw [heq]
      exact Finset.measurableSet_biUnion _ (fun u _ =>
        measurableSet_le measurable_const (measurable_martZ S hK μ G lam u))
    have hsplit : ∀ (F : Tape K T → ENNReal),
        (Pset p).indicator F = fun ω => (Pset p ∩ Hit).indicator F ω + (Pset p ∩ Hitᶜ).indicator F ω := by
      intro F; funext ω
      by_cases hp : ω ∈ Pset p <;> by_cases hh : ω ∈ Hit <;> simp [Set.indicator, hp, hh]
    rw [hsplit, hsplit,
      lintegral_add_left (hmW1.indicator ((hPmeas p).inter hHit_meas)),
      lintegral_add_left (hmW0.indicator ((hPmeas p).inter hHit_meas))]
    congr 1
    · refine lintegral_congr (fun ω => ?_)
      by_cases hmem : ω ∈ Pset p ∩ Hit
      · have hhit : ∃ u ≤ t, Real.exp a ≤ martZ S hK μ G lam ω u := hmem.2
        simp only [Set.indicator_of_mem hmem, stoppedMartW, hhit, ↓reduceIte]
      · simp [Set.indicator_of_notMem hmem]
    · -- On Pset p ∩ Hitᶜ, if p.1 ∉ G then W_{t+1} = W_t; if p.1 ∈ G then W_{t+1} = W_t * exp(-lam*(ω p - μ p.1) - lam^2/2)
      by_cases hpG : p.1 ∈ G
      · have hmul_eq : (Pset p ∩ Hitᶜ).indicator (fun ω => ENNReal.ofReal (stoppedMartW S hK μ G lam a ω (t + 1))) =
            fun ω => (Pset p ∩ Hitᶜ).indicator (fun ω => ENNReal.ofReal (stoppedMartW S hK μ G lam a ω t)) ω *
              ENNReal.ofReal (Real.exp ((-lam) * (ω p - μ p.1) - (-lam) ^ 2 / 2)) := by
          funext ω
          by_cases hmem : ω ∈ Pset p ∩ Hitᶜ
          · simp only [Set.indicator_of_mem hmem]
            have hnot : ¬ ∃ u ≤ t, Real.exp a ≤ martZ S hK μ G lam ω u := hmem.2
            have hW1 : stoppedMartW S hK μ G lam a ω (t + 1) = martZ S hK μ G lam ω (t + 1) := by
              simp [stoppedMartW, hnot]
            have hW0 : stoppedMartW S hK μ G lam a ω t = martZ S hK μ G lam ω t := by
              apply stoppedMartW_eq_martZ_of_not_hit
              intro u hu
              by_contra hge
              push_neg at hge
              exact hnot ⟨u, by omega, hge⟩
            have hZnn : 0 ≤ martZ S hK μ G lam ω t := le_of_lt (Real.exp_pos _)
            rw [hW1, hW0, ← ENNReal.ofReal_mul hZnn]
            congr 1
            unfold martZ
            rw [← Real.exp_add]
            congr 1
            have hM : martM S hK μ G ω (t + 1) = martM S hK μ G ω t + -(ω p - μ p.1) := by
              unfold martM
              rw [Finset.sum_range_succ, hmem.1.1, if_pos hpG]
              have hrew : seqReward S hK ω t = ω p := by
                unfold seqReward
                dsimp only
                rw [hmem.1.1, hmem.1.2]
                simp [p.2.2]
              rw [hrew]
            have hV : martV S hK G ω (t + 1) = martV S hK G ω t + 1 := by
              unfold martV
              rw [Finset.sum_range_succ, hmem.1.1, if_pos hpG]
            rw [hM, hV]
            ring
          · simp [Set.indicator_of_notMem hmem]
        rw [hmul_eq]
        -- Show the left factor DependsOnlyOff p
        have hdoff : DependsOnlyOff p
            ((Pset p ∩ Hitᶜ).indicator (fun ω => ENNReal.ofReal (stoppedMartW S hK μ G lam a ω t))) := by
          intro ω ω' hoff
          have haux : ∀ (ω₁ ω₂ : Tape K T), (∀ q, q ≠ p → ω₁ q = ω₂ q) → ω₁ ∈ Pset p →
              (∀ u ≤ t, counts S hK ω₁ u = counts S hK ω₂ u) ∧
              (∀ u ≤ t, action S hK ω₁ u = action S hK ω₂ u) ∧
              (∀ u < t, seqReward S hK ω₁ u = seqReward S hK ω₂ u) := by
            intro ω₁ ω₂ hq hp₁
            exact locality_of_counts_le S hK p hq (le_of_eq hp₁.2)
          have hmem_iff : ω ∈ Pset p ↔ ω' ∈ Pset p := by
            constructor
            · intro h1
              have ⟨hc, ha, _⟩ := haux ω ω' hoff h1
              exact ⟨(ha t (le_refl t)) ▸ h1.1, (hc t (le_refl t)) ▸ h1.2⟩
            · intro h2
              have hoff' : ∀ q, q ≠ p → ω' q = ω q := fun q hq => (hoff q hq).symm
              have ⟨hc, ha, _⟩ := haux ω' ω hoff' h2
              exact ⟨(ha t (le_refl t)) ▸ h2.1, (hc t (le_refl t)) ▸ h2.2⟩
          by_cases hp1 : ω ∈ Pset p
          · have hp2 : ω' ∈ Pset p := hmem_iff.mp hp1
            have ⟨_, ha, hr⟩ := haux ω ω' hoff hp1
            have hZeq : ∀ u ≤ t, martZ S hK μ G lam ω u = martZ S hK μ G lam ω' u := by
              intro u hu
              unfold martZ martM martV
              congr 1; congr 1
              · congr 1
                refine Finset.sum_congr rfl (fun v hv => ?_)
                have hvt : v < t := lt_of_lt_of_le (Finset.mem_range.mp hv) hu
                rw [ha v (le_of_lt hvt), hr v hvt]
              · congr 1
                refine Finset.sum_congr rfl (fun v hv => ?_)
                have hvt : v < t := lt_of_lt_of_le (Finset.mem_range.mp hv) hu
                rw [ha v (le_of_lt hvt)]
            have hWeq : ∀ u ≤ t, stoppedMartW S hK μ G lam a ω u = stoppedMartW S hK μ G lam a ω' u := by
              intro u
              induction u with
              | zero => intro _; rfl
              | succ u ihu =>
                intro hu
                unfold stoppedMartW
                have hiff : (∃ v ≤ u, Real.exp a ≤ martZ S hK μ G lam ω v) ↔
                    (∃ v ≤ u, Real.exp a ≤ martZ S hK μ G lam ω' v) := by
                  constructor <;> rintro ⟨v, hv, hle⟩
                  · exact ⟨v, hv, by rwa [← hZeq v (by omega)]⟩
                  · exact ⟨v, hv, by rwa [hZeq v (by omega)]⟩
                simp only [hiff, ihu (by omega), hZeq (u + 1) hu]
            have hHit_iff : ω ∈ Hit ↔ ω' ∈ Hit := by
              simp only [Hit, Set.mem_setOf_eq]
              constructor <;> rintro ⟨u, hu, hle⟩
              · exact ⟨u, hu, by rwa [← hZeq u hu]⟩
              · exact ⟨u, hu, by rwa [hZeq u hu]⟩
            by_cases hh : ω ∈ Hit
            · have hh' : ω' ∈ Hit := hHit_iff.mp hh
              simp [Set.indicator, hp1, hp2, hh, hh']
            · have hh' : ω' ∉ Hit := fun h => hh (hHit_iff.mpr h)
              simp [Set.indicator, hp1, hp2, hh, hh', hWeq t (le_refl t)]
          · have hp2 : ω' ∉ Pset p := fun h => hp1 (hmem_iff.mpr h)
            simp [Set.indicator, hp1, hp2]
        have hmeas_exp : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp ((-lam) * (x - μ p.1) - (-lam) ^ 2 / 2))) :=
          ENNReal.measurable_ofReal.comp (((measurable_const.mul (measurable_id.sub_const (μ p.1))).sub measurable_const).exp)
        rw [lintegral_tape_dependsOnlyOff_mul μ p
          (hmW0.indicator ((hPmeas p).inter hHit_meas.compl)) hdoff hmeas_exp]
        rw [lintegral_exp_centered_gaussian (μ p.1) (-lam), mul_one]
      · -- p.1 ∉ G: W_{t+1} = W_t pointwise on Pset p ∩ Hitᶜ
        refine lintegral_congr (fun ω => ?_)
        by_cases hmem : ω ∈ Pset p ∩ Hitᶜ
        · simp only [Set.indicator_of_mem hmem]
          have hnot : ¬ ∃ u ≤ t, Real.exp a ≤ martZ S hK μ G lam ω u := hmem.2
          have hW1 : stoppedMartW S hK μ G lam a ω (t + 1) = martZ S hK μ G lam ω (t + 1) := by
            simp [stoppedMartW, hnot]
          have hW0 : stoppedMartW S hK μ G lam a ω t = martZ S hK μ G lam ω t := by
            apply stoppedMartW_eq_martZ_of_not_hit
            intro u hu
            by_contra hge
            push_neg at hge
            exact hnot ⟨u, by omega, hge⟩
          rw [hW1, hW0]
          congr 1
          unfold martZ martM martV
          rw [Finset.sum_range_succ, Finset.sum_range_succ, hmem.1.1, if_neg hpG, if_neg hpG]
          ring_nf
        · simp [Set.indicator_of_notMem hmem]

theorem ville_bandit {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ : Fin K → ℝ) (G : Finset (Fin K)) (lam a : ℝ) :
    (tapeMeasure K T μ).real
      {ω | ∃ t ≤ T, a ≤ lam * martM S hK μ G ω t - lam ^ 2 / 2 * martV S hK G ω t} ≤
      Real.exp (-a) := by
  have hsub : {ω : Tape K T | ∃ t ≤ T, a ≤ lam * martM S hK μ G ω t - lam ^ 2 / 2 * martV S hK G ω t} ⊆
      {ω : Tape K T | ENNReal.ofReal (Real.exp a) ≤ ENNReal.ofReal (stoppedMartW S hK μ G lam a ω T)} := by
    intro ω ⟨t, ht, hle⟩
    apply ENNReal.ofReal_le_ofReal
    apply stoppedMartW_ge_of_hit
    exact ⟨t, ht, Real.exp_le_exp.mpr hle⟩
  have hmWT : Measurable (fun ω : Tape K T => ENNReal.ofReal (stoppedMartW S hK μ G lam a ω T)) :=
    ENNReal.measurable_ofReal.comp (measurable_stoppedMartW S hK μ G lam a T)
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := tapeMeasure K T μ) hmWT.aemeasurable
    (ENNReal.ofReal (Real.exp a))
  rw [lintegral_stoppedMartW S hK μ G lam a T (le_refl T)] at hmarkov
  have hmeas_le : tapeMeasure K T μ
      {ω | ∃ t ≤ T, a ≤ lam * martM S hK μ G ω t - lam ^ 2 / 2 * martV S hK G ω t} ≤
      ENNReal.ofReal (Real.exp (-a)) := by
    have h1 := le_trans (mul_le_mul_left' (measure_mono hsub) (ENNReal.ofReal (Real.exp a))) hmarkov
    have hpos : ENNReal.ofReal (Real.exp a) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos a))
    have htop : ENNReal.ofReal (Real.exp a) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos a)]
    calc tapeMeasure K T μ {ω | ∃ t ≤ T, a ≤ lam * martM S hK μ G ω t - lam ^ 2 / 2 * martV S hK G ω t}
        = (ENNReal.ofReal (Real.exp a))⁻¹ * (ENNReal.ofReal (Real.exp a) *
            tapeMeasure K T μ {ω | ∃ t ≤ T, a ≤ lam * martM S hK μ G ω t - lam ^ 2 / 2 * martV S hK G ω t}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hpos htop, one_mul]
      _ ≤ (ENNReal.ofReal (Real.exp a))⁻¹ * 1 := mul_le_mul_left' h1 _
      _ = (ENNReal.ofReal (Real.exp a))⁻¹ := mul_one _
  rw [Measure.real]
  calc (tapeMeasure K T μ {ω | ∃ t ≤ T, a ≤ lam * martM S hK μ G ω t - lam ^ 2 / 2 * martV S hK G ω t}).toReal
      ≤ (ENNReal.ofReal (Real.exp (-a))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
    _ = Real.exp (-a) := ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))

-- Lemma 3.3 (Bandit version): Single-Step Linear-Boundary Crossing Bound.

theorem linear_boundary_bandit {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ : Fin K → ℝ) (G : Finset (Fin K)) {b v₀ : ℝ} (hb : 0 < b) :
    (tapeMeasure K T μ).real
      {ω | ∃ t ≤ T, v₀ ≤ martV S hK G ω t ∧ b * martV S hK G ω t ≤ martM S hK μ G ω t} ≤
      Real.exp (-(b ^ 2 * v₀ / 2)) := by
  have hsub : {ω : Tape K T | ∃ t ≤ T, v₀ ≤ martV S hK G ω t ∧ b * martV S hK G ω t ≤ martM S hK μ G ω t} ⊆
      {ω : Tape K T | ∃ t ≤ T, b ^ 2 * v₀ / 2 ≤ b * martM S hK μ G ω t - b ^ 2 / 2 * martV S hK G ω t} := by
    intro ω ⟨t, ht, hv, hm⟩
    refine ⟨t, ht, ?_⟩
    nlinarith
  have hle : (tapeMeasure K T μ).real
      {ω | ∃ t ≤ T, v₀ ≤ martV S hK G ω t ∧ b * martV S hK G ω t ≤ martM S hK μ G ω t} ≤
      (tapeMeasure K T μ).real
      {ω | ∃ t ≤ T, b ^ 2 * v₀ / 2 ≤ b * martM S hK μ G ω t - b ^ 2 / 2 * martV S hK G ω t} :=
    measureReal_mono hsub
  exact le_trans hle (ville_bandit S hK μ G b (b ^ 2 * v₀ / 2))

-- Single-arm i.i.d. prefix-sum martingale and Ville's inequality.

noncomputable def armCenteredSum {K T : ℕ} (μ : Fin K → ℝ) (ω : Tape K T) (i : Fin K) (s : ℕ) : ℝ :=
  ∑ r ∈ Finset.range s, if h : r < T then ω (i, ⟨r, h⟩) - μ i else 0

lemma armCenteredSum_eq_mul_barEta {K T : ℕ} (μ : Fin K → ℝ) (ω : Tape K T) (i : Fin K)
    {s : ℕ} (hs : 1 ≤ s) (hsT : s ≤ T) :
    armCenteredSum μ ω i s = (s : ℝ) * barEta μ ω i s := by
  have hs0 : s ≠ 0 := by omega
  have hsr : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs0
  unfold armCenteredSum barEta tapeEmpMean empMeanObs
  simp only [hs0, ↓reduceIte]
  rw [mul_sub, mul_div_cancel₀ _ hsr]
  have hsum : (∑ r : Fin s, armObs ω i s r) = ∑ r ∈ Finset.range s, if h : r < T then ω (i, ⟨r, h⟩) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rfl
  rw [hsum]
  have hsub : ∑ r ∈ Finset.range s, (if h : r < T then ω (i, ⟨r, h⟩) - μ i else 0) =
      (∑ r ∈ Finset.range s, if h : r < T then ω (i, ⟨r, h⟩) else 0) - (s : ℝ) * μ i := by
    have h1 : ∑ r ∈ Finset.range s, (if h : r < T then ω (i, ⟨r, h⟩) - μ i else 0) =
        ∑ r ∈ Finset.range s, ((if h : r < T then ω (i, ⟨r, h⟩) else 0) - μ i) := by
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have hrT : r < T := lt_of_lt_of_le (Finset.mem_range.mp hr) hsT
      simp [hrT]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact hsub

lemma measurable_armCenteredSum {K T : ℕ} (μ : Fin K → ℝ) (i : Fin K) (s : ℕ) :
    Measurable (fun ω : Tape K T => armCenteredSum μ ω i s) := by
  unfold armCenteredSum
  refine Finset.measurable_sum _ (fun r _ => ?_)
  split_ifs with h
  · exact (measurable_pi_apply (a := ((i, ⟨r, h⟩) : Fin K × Fin T)) : Measurable (fun ω : Tape K T => ω (i, ⟨r, h⟩))).sub_const (μ i)
  · exact measurable_const

noncomputable def armMartZ {K T : ℕ} (μ : Fin K → ℝ) (i : Fin K) (lam : ℝ) (ω : Tape K T) (s : ℕ) : ℝ :=
  Real.exp (lam * armCenteredSum μ ω i s - lam ^ 2 / 2 * (s : ℝ))

noncomputable def stoppedArmW {K T : ℕ} (μ : Fin K → ℝ) (i : Fin K) (lam a : ℝ) (ω : Tape K T) : ℕ → ℝ
  | 0 => 1
  | s + 1 =>
    if ∃ u ≤ s, Real.exp a ≤ armMartZ μ i lam ω u then
      stoppedArmW μ i lam a ω s
    else
      armMartZ μ i lam ω (s + 1)

lemma measurable_armMartZ {K T : ℕ} (μ : Fin K → ℝ) (i : Fin K) (lam : ℝ) (s : ℕ) :
    Measurable (fun ω : Tape K T => armMartZ μ i lam ω s) :=
  ((measurable_const.mul (measurable_armCenteredSum μ i s)).sub measurable_const).exp

lemma measurable_stoppedArmW {K T : ℕ} (μ : Fin K → ℝ) (i : Fin K) (lam a : ℝ) (s : ℕ) :
    Measurable (fun ω : Tape K T => stoppedArmW μ i lam a ω s) := by
  induction s with
  | zero => exact measurable_const
  | succ s ih =>
    unfold stoppedArmW
    have hset : MeasurableSet {ω : Tape K T | ∃ u ≤ s, Real.exp a ≤ armMartZ μ i lam ω u} := by
      have heq : {ω : Tape K T | ∃ u ≤ s, Real.exp a ≤ armMartZ μ i lam ω u} =
          ⋃ u ∈ Finset.range (s + 1), {ω : Tape K T | Real.exp a ≤ armMartZ μ i lam ω u} := by
        ext ω; simp [Nat.lt_succ_iff]
      rw [heq]
      exact Finset.measurableSet_biUnion _ (fun u _ =>
        measurableSet_le measurable_const (measurable_armMartZ μ i lam u))
    exact Measurable.ite hset ih (measurable_armMartZ μ i lam (s + 1))

lemma stoppedArmW_ge_of_hit {K T : ℕ} (μ : Fin K → ℝ) (i : Fin K) (lam a : ℝ) (ω : Tape K T)
    {N : ℕ} (h : ∃ u ≤ N, Real.exp a ≤ armMartZ μ i lam ω u) :
    Real.exp a ≤ stoppedArmW μ i lam a ω N := by
  induction N with
  | zero =>
    obtain ⟨u, hu, hle⟩ := h
    have hu0 : u = 0 := by omega
    subst hu0
    simpa [stoppedArmW, armMartZ, armCenteredSum] using hle
  | succ N ih =>
    unfold stoppedArmW
    by_cases hprev : ∃ u ≤ N, Real.exp a ≤ armMartZ μ i lam ω u
    · simp only [hprev, ↓reduceIte]
      exact ih hprev
    · simp only [hprev, ↓reduceIte]
      obtain ⟨u, hu, hle⟩ := h
      have hu_eq : u = N + 1 := by
        by_contra hne
        exact hprev ⟨u, by omega, hle⟩
      rwa [← hu_eq]

lemma stoppedArmW_eq_armMartZ_of_not_hit {K T : ℕ} (μ : Fin K → ℝ) (i : Fin K) (lam a : ℝ) (ω : Tape K T)
    (s : ℕ) (hno : ∀ u < s, armMartZ μ i lam ω u < Real.exp a) :
    stoppedArmW μ i lam a ω s = armMartZ μ i lam ω s := by
  cases s with
  | zero => simp [stoppedArmW, armMartZ, armCenteredSum]
  | succ s =>
    unfold stoppedArmW
    have hnot : ¬ ∃ u ≤ s, Real.exp a ≤ armMartZ μ i lam ω u := by
      push_neg; intro u hu; exact hno u (by omega)
    simp [hnot]

lemma lintegral_stoppedArmW {K T : ℕ} (μ : Fin K → ℝ) (i : Fin K) (lam a : ℝ) :
    ∀ s ≤ T, ∫⁻ ω, ENNReal.ofReal (stoppedArmW μ i lam a ω s) ∂(tapeMeasure K T μ) = 1 := by
  intro s
  induction s with
  | zero =>
    intro _; simp [stoppedArmW, measure_univ]
  | succ s ih =>
    intro hs
    rw [← ih (by omega)]
    let p₀ : Fin K × Fin T := (i, ⟨s, by omega⟩)
    let Hit : Set (Tape K T) := {ω | ∃ u ≤ s, Real.exp a ≤ armMartZ μ i lam ω u}
    have hHit_meas : MeasurableSet Hit := by
      have heq : Hit = ⋃ u ∈ Finset.range (s + 1), {ω : Tape K T | Real.exp a ≤ armMartZ μ i lam ω u} := by
        ext ω; simp [Hit, Nat.lt_succ_iff]
      rw [heq]
      exact Finset.measurableSet_biUnion _ (fun u _ =>
        measurableSet_le measurable_const (measurable_armMartZ μ i lam u))
    have hmW1 : Measurable (fun ω : Tape K T => ENNReal.ofReal (stoppedArmW μ i lam a ω (s + 1))) :=
      ENNReal.measurable_ofReal.comp (measurable_stoppedArmW μ i lam a (s + 1))
    have hmW0 : Measurable (fun ω : Tape K T => ENNReal.ofReal (stoppedArmW μ i lam a ω s)) :=
      ENNReal.measurable_ofReal.comp (measurable_stoppedArmW μ i lam a s)
    have hsplit : ∀ (F : Tape K T → ENNReal),
        F = fun ω => Hit.indicator F ω + Hitᶜ.indicator F ω := by
      intro F; funext ω; by_cases hh : ω ∈ Hit <;> simp [Set.indicator, hh]
    rw [hsplit (fun ω => ENNReal.ofReal (stoppedArmW μ i lam a ω (s + 1))),
      hsplit (fun ω => ENNReal.ofReal (stoppedArmW μ i lam a ω s)),
      lintegral_add_left (hmW1.indicator hHit_meas),
      lintegral_add_left (hmW0.indicator hHit_meas)]
    congr 1
    · refine lintegral_congr (fun ω => ?_)
      by_cases hh : ω ∈ Hit
      · have hhit : ∃ u ≤ s, Real.exp a ≤ armMartZ μ i lam ω u := hh
        simp only [Set.indicator_of_mem hh, stoppedArmW, hhit, ↓reduceIte]
      · simp [Set.indicator_of_notMem hh]
    · have hmul : Hitᶜ.indicator (fun ω => ENNReal.ofReal (stoppedArmW μ i lam a ω (s + 1))) =
          fun ω => Hitᶜ.indicator (fun ω => ENNReal.ofReal (stoppedArmW μ i lam a ω s)) ω *
            ENNReal.ofReal (Real.exp (lam * (ω p₀ - μ i) - lam ^ 2 / 2)) := by
        funext ω
        by_cases hh : ω ∈ Hitᶜ
        · simp only [Set.indicator_of_mem hh]
          have hnot : ¬ ∃ u ≤ s, Real.exp a ≤ armMartZ μ i lam ω u := hh
          have hW1 : stoppedArmW μ i lam a ω (s + 1) = armMartZ μ i lam ω (s + 1) := by
            simp [stoppedArmW, hnot]
          have hW0 : stoppedArmW μ i lam a ω s = armMartZ μ i lam ω s := by
            apply stoppedArmW_eq_armMartZ_of_not_hit
            intro u hu; by_contra hge; push_neg at hge; exact hnot ⟨u, by omega, hge⟩
          have hZnn : 0 ≤ armMartZ μ i lam ω s := le_of_lt (Real.exp_pos _)
          rw [hW1, hW0, ← ENNReal.ofReal_mul hZnn]
          congr 1
          unfold armMartZ armCenteredSum
          rw [← Real.exp_add, Finset.sum_range_succ]
          have hsT : s < T := by omega
          simp only [hsT, ↓reduceDIte, Nat.cast_add, Nat.cast_one]
          congr 1; simp only [p₀]; ring
        · simp [Set.indicator_of_notMem hh]
      rw [hmul]
      have hdoff : DependsOnlyOff p₀ (Hitᶜ.indicator (fun ω => ENNReal.ofReal (stoppedArmW μ i lam a ω s))) := by
        intro ω ω' hoff
        have hZeq : ∀ u ≤ s, armMartZ μ i lam ω u = armMartZ μ i lam ω' u := by
          intro u hu
          unfold armMartZ armCenteredSum
          congr 1; congr 1; congr 1
          refine Finset.sum_congr rfl (fun r hr => ?_)
          have hrs : r < s := lt_of_lt_of_le (Finset.mem_range.mp hr) hu
          split_ifs with hrT
          · have hne : (i, (⟨r, hrT⟩ : Fin T)) ≠ p₀ := by
              intro h; have := congrArg Fin.val (congrArg Prod.snd h); dsimp [p₀] at this; omega
            rw [hoff _ hne]
          · rfl
        have hWeq : ∀ u ≤ s, stoppedArmW μ i lam a ω u = stoppedArmW μ i lam a ω' u := by
          intro u
          induction u with
          | zero => intro _; rfl
          | succ u ihu =>
            intro hu
            unfold stoppedArmW
            have hiff : (∃ v ≤ u, Real.exp a ≤ armMartZ μ i lam ω v) ↔
                (∃ v ≤ u, Real.exp a ≤ armMartZ μ i lam ω' v) := by
              constructor <;> rintro ⟨v, hv, hle⟩
              · exact ⟨v, hv, by rwa [← hZeq v (by omega)]⟩
              · exact ⟨v, hv, by rwa [hZeq v (by omega)]⟩
            simp only [hiff, ihu (by omega), hZeq (u + 1) hu]
        have hHit_iff : ω ∈ Hit ↔ ω' ∈ Hit := by
          simp only [Hit, Set.mem_setOf_eq]
          constructor <;> rintro ⟨u, hu, hle⟩
          · exact ⟨u, hu, by rwa [← hZeq u hu]⟩
          · exact ⟨u, hu, by rwa [hZeq u hu]⟩
        by_cases hh : ω ∈ Hit
        · simp [Set.indicator, hh, hHit_iff.mp hh]
        · have hh' : ω' ∉ Hit := fun h => hh (hHit_iff.mpr h)
          simp [Set.indicator, hh, hh', hWeq s (le_refl s)]
      have hmeas_exp : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (lam * (x - μ i) - lam ^ 2 / 2))) :=
        ENNReal.measurable_ofReal.comp (((measurable_const.mul (measurable_id.sub_const (μ i))).sub measurable_const).exp)
      rw [lintegral_tape_dependsOnlyOff_mul μ p₀ (hmW0.indicator hHit_meas.compl) hdoff hmeas_exp]
      change (∫⁻ ω, Hitᶜ.indicator (fun ω => ENNReal.ofReal (stoppedArmW μ i lam a ω s)) ω ∂tapeMeasure K T μ) *
          (∫⁻ x, ENNReal.ofReal (Real.exp (lam * (x - μ i) - lam ^ 2 / 2)) ∂gaussianReal (μ i) 1) = _
      rw [lintegral_exp_centered_gaussian (μ i) lam, mul_one]

theorem ville_arm_partial_sum {K T : ℕ} (μ : Fin K → ℝ) (i : Fin K)
    {N : ℕ} (hN : N ≤ T) (lam a : ℝ) :
    (tapeMeasure K T μ).real
      {ω | ∃ s ∈ Finset.Icc 1 N, a ≤ lam * armCenteredSum μ ω i s - lam ^ 2 / 2 * (s : ℝ)} ≤
      Real.exp (-a) := by
  have hsub : {ω : Tape K T | ∃ s ∈ Finset.Icc 1 N, a ≤ lam * armCenteredSum μ ω i s - lam ^ 2 / 2 * (s : ℝ)} ⊆
      {ω : Tape K T | ENNReal.ofReal (Real.exp a) ≤ ENNReal.ofReal (stoppedArmW μ i lam a ω N)} := by
    intro ω ⟨s, hs, hle⟩
    rw [Finset.mem_Icc] at hs
    apply ENNReal.ofReal_le_ofReal
    apply stoppedArmW_ge_of_hit
    exact ⟨s, hs.2, Real.exp_le_exp.mpr hle⟩
  have hmWN : Measurable (fun ω : Tape K T => ENNReal.ofReal (stoppedArmW μ i lam a ω N)) :=
    ENNReal.measurable_ofReal.comp (measurable_stoppedArmW μ i lam a N)
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := tapeMeasure K T μ) hmWN.aemeasurable
    (ENNReal.ofReal (Real.exp a))
  rw [lintegral_stoppedArmW μ i lam a N hN] at hmarkov
  have hmeas_le : tapeMeasure K T μ
      {ω | ∃ s ∈ Finset.Icc 1 N, a ≤ lam * armCenteredSum μ ω i s - lam ^ 2 / 2 * (s : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-a)) := by
    have h1 := le_trans (mul_le_mul_left' (measure_mono hsub) (ENNReal.ofReal (Real.exp a))) hmarkov
    have hpos : ENNReal.ofReal (Real.exp a) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos a))
    have htop : ENNReal.ofReal (Real.exp a) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos a)]
    calc tapeMeasure K T μ {ω | ∃ s ∈ Finset.Icc 1 N, a ≤ lam * armCenteredSum μ ω i s - lam ^ 2 / 2 * (s : ℝ)}
        = (ENNReal.ofReal (Real.exp a))⁻¹ * (ENNReal.ofReal (Real.exp a) *
            tapeMeasure K T μ {ω | ∃ s ∈ Finset.Icc 1 N, a ≤ lam * armCenteredSum μ ω i s - lam ^ 2 / 2 * (s : ℝ)}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hpos htop, one_mul]
      _ ≤ (ENNReal.ofReal (Real.exp a))⁻¹ * 1 := mul_le_mul_left' h1 _
      _ = (ENNReal.ofReal (Real.exp a))⁻¹ := mul_one _
  rw [Measure.real]
  calc (tapeMeasure K T μ {ω | ∃ s ∈ Finset.Icc 1 N, a ≤ lam * armCenteredSum μ ω i s - lam ^ 2 / 2 * (s : ℝ)}).toReal
      ≤ (ENNReal.ofReal (Real.exp (-a))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
    _ = Real.exp (-a) := ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))

-- Lemma 3.3 (Single-arm versions) and single-sample Gaussian tail bound.

theorem linear_boundary_arm_pos {K T : ℕ} (μ : Fin K → ℝ) (i : Fin K)
    {N : ℕ} (hN : N ≤ T) {b u : ℝ} (hb : 0 < b) :
    (tapeMeasure K T μ).real
      {ω | ∃ s ∈ Finset.Icc 1 N, u ≤ (s : ℝ) ∧ b * (s : ℝ) ≤ armCenteredSum μ ω i s} ≤
      Real.exp (-(b ^ 2 * u / 2)) := by
  have hsub : {ω : Tape K T | ∃ s ∈ Finset.Icc 1 N, u ≤ (s : ℝ) ∧ b * (s : ℝ) ≤ armCenteredSum μ ω i s} ⊆
      {ω : Tape K T | ∃ s ∈ Finset.Icc 1 N, b ^ 2 * u / 2 ≤ b * armCenteredSum μ ω i s - b ^ 2 / 2 * (s : ℝ)} := by
    intro ω ⟨s, hs, hsu, hsm⟩
    exact ⟨s, hs, by nlinarith⟩
  exact le_trans (measureReal_mono hsub) (ville_arm_partial_sum μ i hN b (b ^ 2 * u / 2))

theorem linear_boundary_arm_neg {K T : ℕ} (μ : Fin K → ℝ) (i : Fin K)
    {N : ℕ} (hN : N ≤ T) {b u : ℝ} (hb : 0 < b) :
    (tapeMeasure K T μ).real
      {ω | ∃ s ∈ Finset.Icc 1 N, u ≤ (s : ℝ) ∧ b * (s : ℝ) ≤ -armCenteredSum μ ω i s} ≤
      Real.exp (-(b ^ 2 * u / 2)) := by
  have hsub : {ω : Tape K T | ∃ s ∈ Finset.Icc 1 N, u ≤ (s : ℝ) ∧ b * (s : ℝ) ≤ -armCenteredSum μ ω i s} ⊆
      {ω : Tape K T | ∃ s ∈ Finset.Icc 1 N, b ^ 2 * u / 2 ≤ (-b) * armCenteredSum μ ω i s - (-b) ^ 2 / 2 * (s : ℝ)} := by
    intro ω ⟨s, hs, hsu, hsm⟩
    exact ⟨s, hs, by nlinarith⟩
  exact le_trans (measureReal_mono hsub) (ville_arm_partial_sum μ i hN (-b) (b ^ 2 * u / 2))

theorem gaussian_mean_tail {K T : ℕ} (μ : Fin K → ℝ) (i : Fin K)
    {s : ℕ} (hs1 : 1 ≤ s) (hsT : s ≤ T) {c : ℝ} (hc : 0 < c) :
    (tapeMeasure K T μ).real {ω | c ≤ barEta μ ω i s} ≤
      Real.exp (-((s : ℝ) * c ^ 2 / 2)) := by
  have hsub : {ω : Tape K T | c ≤ barEta μ ω i s} ⊆
      {ω : Tape K T | ∃ r ∈ Finset.Icc 1 s, (s : ℝ) ≤ (r : ℝ) ∧ c * (r : ℝ) ≤ armCenteredSum μ ω i r} := by
    intro ω hω
    dsimp only [Set.mem_setOf_eq] at hω ⊢
    refine ⟨s, Finset.mem_Icc.mpr ⟨hs1, le_refl s⟩, le_refl _, ?_⟩
    rw [armCenteredSum_eq_mul_barEta μ ω i hs1 hsT]
    have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    nlinarith
  have h := le_trans (measureReal_mono hsub) (linear_boundary_arm_pos μ i hsT hc)
  simpa [mul_comm] using h

private lemma peeling_exp_algebra {a aj β L x : ℝ}
    (ha : 1 ≤ a) (haj : a ≤ aj) (hβ : 0 < β) (hL : 1 ≤ L) (hx : 0 ≤ x)
    (hβ_half : (1 : ℝ) / 2 ≤ β⁻¹) (hβ_sub : 1 - 1 / L ≤ β⁻¹) :
    a * x ^ 2 / 4 + x * Real.sqrt (a * L / 2) + L - 1 ≤
      (aj * x + Real.sqrt (2 * aj * L)) ^ 2 / (2 * β * aj) := by
  have haj_pos : 0 < aj := by linarith
  have hsq_eq : (Real.sqrt (2 * aj * L)) ^ 2 = 2 * aj * L := Real.sq_sqrt (by positivity)
  have hexpand : (aj * x + Real.sqrt (2 * aj * L)) ^ 2 / (2 * β * aj) =
      β⁻¹ * (aj * x ^ 2 / 2 + x * Real.sqrt (2 * aj * L) + L) := by
    have hneβ : β ≠ 0 := ne_of_gt hβ
    have hneaj : aj ≠ 0 := ne_of_gt haj_pos
    have hyj2 : (aj * x + Real.sqrt (2 * aj * L)) ^ 2 =
        aj ^ 2 * x ^ 2 + 2 * aj * x * Real.sqrt (2 * aj * L) + 2 * aj * L := by
      nlinarith [hsq_eq]
    rw [hyj2]
    field_simp [hneβ, hneaj]
  rw [hexpand]
  have h1 : a * x ^ 2 / 4 ≤ β⁻¹ * (aj * x ^ 2 / 2) := by
    have hax : a * x ^ 2 / 2 ≤ aj * x ^ 2 / 2 := by nlinarith [sq_nonneg x]
    calc a * x ^ 2 / 4 = (1 / 2) * (a * x ^ 2 / 2) := by ring
      _ ≤ β⁻¹ * (a * x ^ 2 / 2) := mul_le_mul_of_nonneg_right hβ_half (by positivity)
      _ ≤ β⁻¹ * (aj * x ^ 2 / 2) := mul_le_mul_of_nonneg_left hax (by positivity)
  have h2 : x * Real.sqrt (a * L / 2) ≤ β⁻¹ * (x * Real.sqrt (2 * aj * L)) := by
    have hsq2 : Real.sqrt (a * L / 2) ≤ (1 / 2) * Real.sqrt (2 * aj * L) := by
      have h4eq : (2 : ℝ) * Real.sqrt (a * L / 2) = Real.sqrt (4 * (a * L / 2)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        have : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]
      have h4le : Real.sqrt (4 * (a * L / 2)) ≤ Real.sqrt (2 * aj * L) :=
        Real.sqrt_le_sqrt (by nlinarith)
      linarith
    calc x * Real.sqrt (a * L / 2)
        ≤ x * ((1 / 2) * Real.sqrt (2 * aj * L)) := mul_le_mul_of_nonneg_left hsq2 hx
      _ = (1 / 2) * (x * Real.sqrt (2 * aj * L)) := by ring
      _ ≤ β⁻¹ * (x * Real.sqrt (2 * aj * L)) :=
        mul_le_mul_of_nonneg_right hβ_half (by positivity)
  have h3 : L - 1 ≤ β⁻¹ * L := by
    have hmul := mul_le_mul_of_nonneg_right hβ_sub (show 0 ≤ L by linarith)
    have hLne : L ≠ 0 := by linarith
    have : (1 - 1 / L) * L = L - 1 := by field_simp [hLne]
    linarith
  linarith

-- Lemma 3.4: Sharpened Dyadic Peeling Lemma (for -armCenteredSum, i.e. lower tail of arm i).

theorem sharpened_dyadic_peeling {K T : ℕ} (μ : Fin K → ℝ) (i : Fin K)
    {a L x : ℝ} (ha : 1 ≤ a) (hL : 1 ≤ L) (hx : 0 ≤ x) :
    (tapeMeasure K T μ).real
      {ω | ∃ s ∈ Finset.Icc 1 T, a ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * a ∧
        (s : ℝ) * x + Real.sqrt (2 * (s : ℝ) * L) < -armCenteredSum μ ω i s} ≤
      Real.exp 1 * (1 + L) * Real.exp (-L) *
        Real.exp (-(a * x ^ 2 / 4 + x * Real.sqrt (a * L / 2))) := by
  set m : ℕ := Nat.ceil L
  have hm_ge_L : L ≤ (m : ℝ) := Nat.le_ceil L
  have hm_pos : 1 ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) := le_trans hL hm_ge_L
    exact_mod_cast this
  have hm_le : (m : ℝ) ≤ 1 + L := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ L by linarith)
    linarith
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set β : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (m : ℝ))
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos (by norm_num) _
  have hβ_pow : β ^ m = 2 := by
    simp only [β]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [one_div_mul_cancel (ne_of_gt hm_rpos), Real.rpow_one]
  have hβ_inv_ge_half : (1 : ℝ) / 2 ≤ β⁻¹ := by
    rw [one_div, inv_le_inv₀ (by norm_num) hβ_pos]
    calc β = (2 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := rfl
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [div_le_one hm_rpos]; exact_mod_cast hm_pos
      _ = 2 := Real.rpow_one 2
  have hβ_inv_ge_sub : 1 - 1 / L ≤ β⁻¹ := by
    have hlogβ : β⁻¹ = Real.exp (-(Real.log 2 / (m : ℝ))) := by
      simp only [β]
      rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_neg]
      congr 1; ring
    rw [hlogβ]
    have h1 := Real.add_one_le_exp (-(Real.log 2 / (m : ℝ)))
    have h2 : Real.log 2 / (m : ℝ) ≤ 1 / L := by
      have hl2 : Real.log 2 ≤ 1 := by linarith [log_two_lt_070]
      have hLpos : 0 < L := by linarith
      calc Real.log 2 / (m : ℝ) ≤ 1 / (m : ℝ) := div_le_div_of_nonneg_right hl2 (le_of_lt hm_rpos)
        _ ≤ 1 / L := one_div_le_one_div_of_le hLpos hm_ge_L
    linarith
  let subEvent : ℕ → Set (Tape K T) := fun j =>
    {ω | ∃ s ∈ Finset.Icc 1 T, a * β ^ j ≤ (s : ℝ) ∧ (s : ℝ) ≤ a * β ^ (j + 1) ∧
      (s : ℝ) * x + Real.sqrt (2 * (s : ℝ) * L) < -armCenteredSum μ ω i s}
  have hcover : {ω : Tape K T | ∃ s ∈ Finset.Icc 1 T, a ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * a ∧
      (s : ℝ) * x + Real.sqrt (2 * (s : ℝ) * L) < -armCenteredSum μ ω i s} ⊆
      ⋃ j ∈ Finset.range m, subEvent j := by
    intro ω ⟨s, hs, hsa, hs2a, hcross⟩
    -- Prove by induction on m that any s in [a, a * β^m] lies in some [a * β^j, a * β^(j+1)]
    have hmem : ∀ n : ℕ, 1 ≤ n → a ≤ (s : ℝ) → (s : ℝ) ≤ a * β ^ n →
        ∃ j ∈ Finset.range n, a * β ^ j ≤ (s : ℝ) ∧ (s : ℝ) ≤ a * β ^ (j + 1) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ihn =>
        intro hlow hhigh
        cases n with
        | zero =>
          exact ⟨0, Finset.mem_range.mpr (by omega), by simpa using hlow, by simpa using hhigh⟩
        | succ k =>
          by_cases hmid : (s : ℝ) ≤ a * β ^ (k + 1)
          · obtain ⟨j, hj, h1, h2⟩ := ihn (by omega) hlow hmid
            exact ⟨j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), h1, h2⟩
          · push_neg at hmid
            exact ⟨k + 1, Finset.mem_range.mpr (by omega), le_of_lt hmid, hhigh⟩
    obtain ⟨j, hj, h1, h2⟩ := hmem m hm_pos hsa (by rw [hβ_pow]; linarith)
    exact Set.mem_biUnion hj ⟨s, hs, h1, h2, hcross⟩
  have hunion : (tapeMeasure K T μ).real (⋃ j ∈ Finset.range m, subEvent j) ≤
      ∑ j ∈ Finset.range m, (tapeMeasure K T μ).real (subEvent j) :=
    measureReal_biUnion_finset_le _ _
  have hblock : ∀ j ∈ Finset.range m,
      (tapeMeasure K T μ).real (subEvent j) ≤
        Real.exp 1 * Real.exp (-L) * Real.exp (-(a * x ^ 2 / 4 + x * Real.sqrt (a * L / 2))) := by
    intro j _
    set aj : ℝ := a * β ^ j
    have hβ_ge1 : 1 ≤ β := by
      simp only [β]
      exact Real.one_le_rpow (by norm_num) (by positivity)
    have haj_ge_a : a ≤ aj := by
      have : (1 : ℝ) ≤ β ^ j := one_le_pow₀ hβ_ge1
      nlinarith
    have haj_pos : 0 < aj := by linarith
    set yj : ℝ := aj * x + Real.sqrt (2 * aj * L)
    have hyj_pos : 0 < yj := by
      have hsq : 0 < Real.sqrt (2 * aj * L) := Real.sqrt_pos.mpr (by positivity)
      have hax : 0 ≤ aj * x := by positivity
      linarith
    set lam : ℝ := yj / (β * aj)
    have hlam_pos : 0 < lam := div_pos hyj_pos (mul_pos hβ_pos haj_pos)
    set Nj : ℕ := min T (Nat.floor (β * aj))
    have hNj_le_T : Nj ≤ T := Nat.min_le_left _ _
    have hsub_j : subEvent j ⊆
        {ω : Tape K T | ∃ s ∈ Finset.Icc 1 Nj,
          yj ^ 2 / (2 * β * aj) ≤ (-lam) * armCenteredSum μ ω i s - (-lam) ^ 2 / 2 * (s : ℝ)} := by
      intro ω ⟨s, hs, hs1, hs2, hcross⟩
      rw [Finset.mem_Icc] at hs
      have hs_le_baj : (s : ℝ) ≤ β * aj := by
        have : a * β ^ (j + 1) = β * aj := by simp only [aj]; ring
        linarith
      have hs_le_floor : s ≤ Nat.floor (β * aj) := Nat.le_floor hs_le_baj
      refine ⟨s, Finset.mem_Icc.mpr ⟨hs.1, le_min hs.2 hs_le_floor⟩, ?_⟩
      have hsq_le : Real.sqrt (2 * aj * L) ≤ Real.sqrt (2 * (s : ℝ) * L) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have hyj_lt : yj < -armCenteredSum μ ω i s := by
        have h1 : aj * x ≤ (s : ℝ) * x := mul_le_mul_of_nonneg_right hs1 hx
        linarith
      have hval1 : lam * yj ≤ (-lam) * armCenteredSum μ ω i s := by
        have : (-lam) * armCenteredSum μ ω i s = lam * (-armCenteredSum μ ω i s) := by ring
        rw [this]
        exact le_of_lt (mul_lt_mul_of_pos_left hyj_lt hlam_pos)
      have hval2 : (-lam) ^ 2 / 2 * (s : ℝ) ≤ lam ^ 2 / 2 * (β * aj) := by
        have hnn : 0 ≤ lam ^ 2 / 2 := by positivity
        have : (-lam) ^ 2 / 2 = lam ^ 2 / 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hs_le_baj hnn
      have hident : lam * yj - lam ^ 2 / 2 * (β * aj) = yj ^ 2 / (2 * β * aj) := by
        simp only [lam]
        have hne : β * aj ≠ 0 := ne_of_gt (mul_pos hβ_pos haj_pos)
        field_simp [hne]
        ring
      linarith
    have hville := le_trans (measureReal_mono hsub_j)
      (ville_arm_partial_sum μ i hNj_le_T (-lam) (yj ^ 2 / (2 * β * aj)))
    have hexp_ge : a * x ^ 2 / 4 + x * Real.sqrt (a * L / 2) + L - 1 ≤ yj ^ 2 / (2 * β * aj) :=
      peeling_exp_algebra ha haj_ge_a hβ_pos hL hx hβ_inv_ge_half hβ_inv_ge_sub
    calc (tapeMeasure K T μ).real (subEvent j)
        ≤ Real.exp (-(yj ^ 2 / (2 * β * aj))) := hville
      _ ≤ Real.exp (-(a * x ^ 2 / 4 + x * Real.sqrt (a * L / 2) + L - 1)) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1 * Real.exp (-L) * Real.exp (-(a * x ^ 2 / 4 + x * Real.sqrt (a * L / 2))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
  calc (tapeMeasure K T μ).real
        {ω | ∃ s ∈ Finset.Icc 1 T, a ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * a ∧
          (s : ℝ) * x + Real.sqrt (2 * (s : ℝ) * L) < -armCenteredSum μ ω i s}
      ≤ (tapeMeasure K T μ).real (⋃ j ∈ Finset.range m, subEvent j) := measureReal_mono hcover
    _ ≤ ∑ j ∈ Finset.range m, (tapeMeasure K T μ).real (subEvent j) := hunion
    _ ≤ ∑ _j ∈ Finset.range m, (Real.exp 1 * Real.exp (-L) *
          Real.exp (-(a * x ^ 2 / 4 + x * Real.sqrt (a * L / 2)))) :=
        Finset.sum_le_sum hblock
    _ = (m : ℝ) * (Real.exp 1 * Real.exp (-L) *
          Real.exp (-(a * x ^ 2 / 4 + x * Real.sqrt (a * L / 2)))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (1 + L) * (Real.exp 1 * Real.exp (-L) *
          Real.exp (-(a * x ^ 2 / 4 + x * Real.sqrt (a * L / 2)))) :=
        mul_le_mul_of_nonneg_right hm_le (by positivity)
    _ = Real.exp 1 * (1 + L) * Real.exp (-L) *
          Real.exp (-(a * x ^ 2 / 4 + x * Real.sqrt (a * L / 2))) := by ring

-- Lemma 3.5: Last-exceedance time E_tilde and its exponential moment bound.

noncomputable def lastExceedArm (T : ℕ) (m Δ : ℝ) (obs : Fin T → ℝ) : ℕ :=
  ((Finset.Icc 1 T).filter (fun s =>
    Δ / 4 ≤ (∑ r : Fin s, if h : r.1 < T then obs ⟨r.1, h⟩ else 0) / (s : ℝ) - m)).sup id

noncomputable def lastExceed {K T : ℕ} (μ : Fin K → ℝ) (i : Fin K) (Δ : ℝ) (ω : Tape K T) : ℕ :=
  lastExceedArm T (μ i) Δ (fun r => ω (i, r))

lemma lastExceed_eq_sup {K T : ℕ} (μ : Fin K → ℝ) (i : Fin K) (Δ : ℝ) (ω : Tape K T) :
    lastExceed μ i Δ ω = ((Finset.Icc 1 T).filter (fun s => Δ / 4 ≤ barEta μ ω i s)).sup id := by
  unfold lastExceed lastExceedArm
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor <;> rintro ⟨⟨hs1, hsT⟩, hle⟩ <;> refine ⟨⟨hs1, hsT⟩, ?_⟩
  · have hs0 : s ≠ 0 := by omega
    simpa [barEta, tapeEmpMean, empMeanObs, armObs, hs0] using hle
  · have hs0 : s ≠ 0 := by omega
    simpa [barEta, tapeEmpMean, empMeanObs, armObs, hs0] using hle

lemma lastExceed_le_T {K T : ℕ} (μ : Fin K → ℝ) (i : Fin K) (Δ : ℝ) (ω : Tape K T) :
    lastExceed μ i Δ ω ≤ T := by
  rw [lastExceed_eq_sup, Finset.sup_le_iff]
  intro s hs
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2

lemma sum_indicator_barEta_le_lastExceed {K T : ℕ} (μ : Fin K → ℝ) (i : Fin K) (Δ : ℝ) (ω : Tape K T) :
    (∑ s ∈ Finset.Icc 1 T, if Δ / 4 ≤ barEta μ ω i s then (1 : ℕ) else 0) ≤ lastExceed μ i Δ ω := by
  rw [lastExceed_eq_sup]
  have h1 : (∑ s ∈ Finset.Icc 1 T, if Δ / 4 ≤ barEta μ ω i s then (1 : ℕ) else 0) =
      ((Finset.Icc 1 T).filter (fun s => Δ / 4 ≤ barEta μ ω i s)).card := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
  rw [h1]
  set F := (Finset.Icc 1 T).filter (fun s => Δ / 4 ≤ barEta μ ω i s)
  have hsub : F ⊆ Finset.Icc 1 (F.sup id) := by
    intro s hs
    rw [Finset.mem_Icc]
    exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1, Finset.le_sup (f := id) hs⟩
  calc F.card ≤ (Finset.Icc 1 (F.sup id)).card := Finset.card_le_card hsub
    _ = F.sup id := by rw [Nat.card_Icc]; omega

lemma measurable_lastExceedArm (T : ℕ) (m Δ : ℝ) :
    Measurable (lastExceedArm T m Δ) := by
  -- Express as Finset.sup of measurable functions into ℕ
  have heq : lastExceedArm T m Δ = fun obs =>
      (Finset.Icc 1 T).sup (fun s =>
        if Δ / 4 ≤ (∑ r : Fin s, if h : r.1 < T then obs ⟨r.1, h⟩ else 0) / (s : ℝ) - m then s else 0) := by
    funext obs
    unfold lastExceedArm
    apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro s hs
      rw [Finset.mem_filter] at hs
      have hle := Finset.le_sup (f := fun s =>
        if Δ / 4 ≤ (∑ r : Fin s, if h : r.1 < T then obs ⟨r.1, h⟩ else 0) / (s : ℝ) - m then s else 0) hs.1
      simpa [hs.2] using hle
    · rw [Finset.sup_le_iff]
      intro s hs
      split_ifs with hcond
      · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hs, hcond⟩)
      · exact Nat.zero_le _
  rw [heq]
  induction (Finset.Icc 1 T) using Finset.induction_on with
  | empty => exact measurable_const
  | insert s F _ ih =>
    simp_rw [Finset.sup_insert]
    have hs_meas : Measurable (fun obs : Fin T → ℝ =>
        if Δ / 4 ≤ (∑ r : Fin s, if h : r.1 < T then obs ⟨r.1, h⟩ else 0) / (s : ℝ) - m then s else 0) := by
      have hsum : Measurable (fun obs : Fin T → ℝ =>
          (∑ r : Fin s, if h : r.1 < T then obs ⟨r.1, h⟩ else 0) / (s : ℝ) - m) := by
        refine ((Finset.measurable_sum _ (fun r _ => ?_)).div_const _).sub_const _
        split_ifs with h
        · exact measurable_pi_apply (⟨r.1, h⟩ : Fin T)
        · exact measurable_const
      exact Measurable.ite (measurableSet_le measurable_const hsum) measurable_const measurable_const
    exact hs_meas.sup ih

lemma mgf_lastExceed {K T : ℕ} (μ : Fin K → ℝ) (i : Fin K)
    {Δ θ : ℝ} (hΔ : 0 < Δ) (hθpos : 0 < θ) (hθle : θ ≤ Δ ^ 2 / 64) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (lastExceed μ i Δ ω : ℝ))) ∂(tapeMeasure K T μ) ≤
      ENNReal.ofReal (Real.exp (64 * θ / Δ ^ 2)) := by
  -- Discrete telescoping identity for bounded integer E <= T:
  -- exp(θ * E) = 1 + ∑_{k=1}^T (exp(θ*k) - exp(θ*(k-1))) * 1_{k <= E}
  have htele : ∀ ω : Tape K T,
      Real.exp (θ * (lastExceed μ i Δ ω : ℝ)) =
        1 + ∑ k ∈ Finset.Icc 1 T,
          if k ≤ lastExceed μ i Δ ω then
            Real.exp (θ * (k : ℝ)) - Real.exp (θ * ((k - 1 : ℕ) : ℝ))
          else 0 := by
    intro ω
    set E := lastExceed μ i Δ ω
    have hET : E ≤ T := lastExceed_le_T μ i Δ ω
    have hsplit : ∑ k ∈ Finset.Icc 1 T,
        (if k ≤ E then Real.exp (θ * (k : ℝ)) - Real.exp (θ * ((k - 1 : ℕ) : ℝ)) else 0) =
        ∑ k ∈ Finset.Icc 1 E, (Real.exp (θ * (k : ℝ)) - Real.exp (θ * ((k - 1 : ℕ) : ℝ))) := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hsplit]
    have hrange : ∑ k ∈ Finset.Icc 1 E, (Real.exp (θ * (k : ℝ)) - Real.exp (θ * ((k - 1 : ℕ) : ℝ))) =
        ∑ k ∈ Finset.range E, (Real.exp (θ * ((k + 1 : ℕ) : ℝ)) - Real.exp (θ * (k : ℝ))) := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; dsimp only; omega
      · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; dsimp only at hab; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro k hk; rw [Finset.mem_Icc] at hk
        have : k - 1 + 1 = k := by omega
        rw [this]
    rw [hrange, Finset.sum_range_sub (fun k => Real.exp (θ * (k : ℝ))) E]
    simp
  have hterm_nn : ∀ k ∈ Finset.Icc 1 T,
      0 ≤ Real.exp (θ * (k : ℝ)) - Real.exp (θ * ((k - 1 : ℕ) : ℝ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have : θ * ((k - 1 : ℕ) : ℝ) ≤ θ * (k : ℝ) := mul_le_mul_of_nonneg_left hle (le_of_lt hθpos)
    linarith [Real.exp_le_exp.mpr this]
  have hmeas_E : Measurable (lastExceed μ i Δ) :=
    (measurable_lastExceedArm T (μ i) Δ).comp
      (measurable_pi_lambda _ (fun r => measurable_pi_apply (i, r)))
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (lastExceed μ i Δ ω : ℝ))) ∂(tapeMeasure K T μ) =
      ENNReal.ofReal (1 + ∑ k ∈ Finset.Icc 1 T,
        (Real.exp (θ * (k : ℝ)) - Real.exp (θ * ((k - 1 : ℕ) : ℝ))) *
          (tapeMeasure K T μ).real {ω | k ≤ lastExceed μ i Δ ω}) := by
    simp_rw [htele]
    have hofReal : ∀ ω : Tape K T,
        ENNReal.ofReal (1 + ∑ k ∈ Finset.Icc 1 T,
          if k ≤ lastExceed μ i Δ ω then
            Real.exp (θ * (k : ℝ)) - Real.exp (θ * ((k - 1 : ℕ) : ℝ)) else 0) =
        1 + ∑ k ∈ Finset.Icc 1 T,
          {ω : Tape K T | k ≤ lastExceed μ i Δ ω}.indicator
            (fun _ => ENNReal.ofReal (Real.exp (θ * (k : ℝ)) - Real.exp (θ * ((k - 1 : ℕ) : ℝ)))) ω := by
      intro ω
      rw [ENNReal.ofReal_add (by norm_num) (Finset.sum_nonneg (fun k hk => by
        split_ifs
        · exact hterm_nn k hk
        · exact le_refl 0)), ENNReal.ofReal_one,
        ENNReal.ofReal_sum_of_nonneg (fun k hk => by
          split_ifs
          · exact hterm_nn k hk
          · exact le_refl 0)]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases hkE : k ≤ lastExceed μ i Δ ω
      · simp [Set.indicator, hkE]
      · simp [Set.indicator, hkE]
    simp_rw [hofReal]
    have hterm_meas : ∀ k ∈ Finset.Icc 1 T,
        Measurable ({ω : Tape K T | k ≤ lastExceed μ i Δ ω}.indicator
          (fun _ => ENNReal.ofReal (Real.exp (θ * (k : ℝ)) - Real.exp (θ * ((k - 1 : ℕ) : ℝ))))) :=
      fun k _ => measurable_const.indicator (measurableSet_le measurable_const hmeas_E)
    rw [lintegral_add_left measurable_const, lintegral_const, show tapeMeasure K T μ Set.univ = 1 from measure_univ,
      mul_one, lintegral_finset_sum _ hterm_meas]
    rw [ENNReal.ofReal_add (by norm_num) (Finset.sum_nonneg (fun k hk =>
      mul_nonneg (hterm_nn k hk) measureReal_nonneg)), ENNReal.ofReal_one,
      ENNReal.ofReal_sum_of_nonneg (fun k hk => mul_nonneg (hterm_nn k hk) measureReal_nonneg)]
    congr 1
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [lintegral_indicator_const (measurableSet_le measurable_const hmeas_E),
      ENNReal.ofReal_mul (hterm_nn k hk), Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hlint]
  apply ENNReal.ofReal_le_ofReal
  -- Bound each tail probability P(k <= E) <= exp(-Δ^2 * k / 32)
  have htail : ∀ k ∈ Finset.Icc 1 T,
      (tapeMeasure K T μ).real {ω | k ≤ lastExceed μ i Δ ω} ≤
        Real.exp (-((Δ / 4) ^ 2 * (k : ℝ) / 2)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hsub : {ω : Tape K T | k ≤ lastExceed μ i Δ ω} ⊆
        {ω : Tape K T | ∃ s ∈ Finset.Icc 1 T, (k : ℝ) ≤ (s : ℝ) ∧ (Δ / 4) * (s : ℝ) ≤ armCenteredSum μ ω i s} := by
      intro ω hω
      dsimp only [Set.mem_setOf_eq] at hω ⊢
      rw [lastExceed_eq_sup] at hω
      have hne : ((Finset.Icc 1 T).filter (fun s => Δ / 4 ≤ barEta μ ω i s)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp] at hω
        simp at hω
        omega
      obtain ⟨s, hs, hseq⟩ := Finset.exists_mem_eq_sup _ hne id
      have hsF := Finset.mem_filter.mp hs
      have hsIcc := Finset.mem_Icc.mp hsF.1
      refine ⟨s, hsF.1, by exact_mod_cast (hseq ▸ hω), ?_⟩
      rw [armCenteredSum_eq_mul_barEta μ ω i hsIcc.1 hsIcc.2]
      have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
      nlinarith [hsF.2]
    exact le_trans (measureReal_mono hsub)
      (linear_boundary_arm_pos μ i (le_refl T) (by linarith))
  have hdiff_le : ∀ k ∈ Finset.Icc 1 T,
      Real.exp (θ * (k : ℝ)) - Real.exp (θ * ((k - 1 : ℕ) : ℝ)) ≤ θ * Real.exp (θ * (k : ℝ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk.1]; simp
    rw [hksub]
    have h1 : Real.exp (θ * ((k : ℝ) - 1)) = Real.exp (θ * (k : ℝ)) * Real.exp (-θ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1]
    have h2 : 1 - θ ≤ Real.exp (-θ) := by linarith [Real.add_one_le_exp (-θ)]
    nlinarith [Real.exp_pos (θ * (k : ℝ))]
  set α : ℝ := Δ ^ 2 / 32 - θ
  have hα_ge : Δ ^ 2 / 64 ≤ α := by simp only [α]; linarith
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_ge
  have hsum_le : ∑ k ∈ Finset.Icc 1 T,
      (Real.exp (θ * (k : ℝ)) - Real.exp (θ * ((k - 1 : ℕ) : ℝ))) *
        (tapeMeasure K T μ).real {ω | k ≤ lastExceed μ i Δ ω} ≤ 64 * θ / Δ ^ 2 := by
    calc ∑ k ∈ Finset.Icc 1 T,
          (Real.exp (θ * (k : ℝ)) - Real.exp (θ * ((k - 1 : ℕ) : ℝ))) *
            (tapeMeasure K T μ).real {ω | k ≤ lastExceed μ i Δ ω}
        ≤ ∑ k ∈ Finset.Icc 1 T, (θ * Real.exp (θ * (k : ℝ))) * Real.exp (-((Δ / 4) ^ 2 * (k : ℝ) / 2)) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          exact mul_le_mul (hdiff_le k hk) (htail k hk) measureReal_nonneg (by positivity)
      _ = θ * ∑ k ∈ Finset.Icc 1 T, Real.exp (-(k : ℝ) * α) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [mul_assoc, ← Real.exp_add]
          congr 2; simp only [α]; ring
      _ ≤ θ * (1 / α) := mul_le_mul_of_nonneg_left (sum_exp_neg_mul_le hα_pos T) (le_of_lt hθpos)
      _ ≤ θ * (1 / (Δ ^ 2 / 64)) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hα_ge) (le_of_lt hθpos)
      _ = 64 * θ / Δ ^ 2 := by ring
  calc 1 + ∑ k ∈ Finset.Icc 1 T,
        (Real.exp (θ * (k : ℝ)) - Real.exp (θ * ((k - 1 : ℕ) : ℝ))) *
          (tapeMeasure K T μ).real {ω | k ≤ lastExceed μ i Δ ω}
      ≤ 1 + 64 * θ / Δ ^ 2 := by linarith
    _ ≤ Real.exp (64 * θ / Δ ^ 2) := by simpa [add_comm] using Real.add_one_le_exp (64 * θ / Δ ^ 2)

end Stage3_MartingaleCore

-- Stage4_Minimax
section Stage4_Minimax

open MeasureTheory ProbabilityTheory Real Finset

lemma psi_pos : 0 < psi := Real.exp_pos 2

lemma fKT_pos (K T t s : ℕ) : 0 < fKT K T t s := gFun_pos _

-- Optimal arm count-based lower bound Y_{i*} and its measurability.

noncomputable def optLowerBound (K T : ℕ) (hT : 1 ≤ T) (iStar : Fin K) (ω : Tape K T) : ℝ :=
  (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hT⟩⟩
    (fun s => tapeEmpMean ω iStar s + Real.sqrt (2 / (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))))

lemma measurable_tapeEmpMean {K T : ℕ} (i : Fin K) (s : ℕ) :
    Measurable (fun ω : Tape K T => tapeEmpMean ω i s) := by
  unfold tapeEmpMean empMeanObs
  split_ifs
  · exact measurable_const
  · exact (Finset.measurable_sum _ (fun r _ =>
      (measurable_pi_apply r).comp (measurable_armObs i s))).div_const _

lemma measurable_finset_inf' {α β : Type*} [MeasurableSpace α] [DecidableEq β]
    (F : Finset β) (hF : F.Nonempty) (f : β → α → ℝ) (hf : ∀ b ∈ F, Measurable (f b)) :
    Measurable (fun a => F.inf' hF (fun b => f b a)) := by
  induction F using Finset.induction_on with
  | empty => exact absurd hF Finset.not_nonempty_empty
  | insert b s hbs ih =>
    by_cases hs : s.Nonempty
    · have heq : (fun a => (insert b s).inf' hF (fun c => f c a)) =
          fun a => min (f b a) (s.inf' hs (fun c => f c a)) := by
        funext a
        exact Finset.inf'_insert hs (fun c => f c a)
      rw [heq]
      exact (hf b (Finset.mem_insert_self b s)).min
        (ih hs (fun c hc => hf c (Finset.mem_insert_of_mem hc)))
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      have heq : (fun a => (insert b (∅ : Finset β)).inf' hF (fun c => f c a)) = f b := by
        funext a; simp
      rw [heq]
      exact hf b (Finset.mem_insert_self b ∅)

lemma measurable_optLowerBound (K T : ℕ) (hT : 1 ≤ T) (iStar : Fin K) :
    Measurable (optLowerBound K T hT iStar) := by
  unfold optLowerBound
  exact measurable_finset_inf' _ _
    (fun s ω => tapeEmpMean ω iStar s + Real.sqrt (2 / (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))))
    (fun s _ => (measurable_tapeEmpMean iStar s).add measurable_const)

lemma optLowerBound_le_hybridScore {K T : ℕ} (hK : 0 < K)
    (iStar : Fin K) (ω : Tape K T) {t : ℕ} (htK : K ≤ t) (htT : t < T) :
    optLowerBound K T (by omega) iStar ω ≤
      (hybridScore K T).score iStar (t + 1)
        (counts (hybridScore K T) hK ω t iStar)
        (armObs ω iStar (counts (hybridScore K T) hK ω t iStar)) := by
  set s := counts (hybridScore K T) hK ω t iStar
  have hs1 : 1 ≤ s := counts_pos_of_ge (hybridScore K T) hK ω htK iStar
  have hsT : s ≤ T := le_trans (counts_le_t (hybridScore K T) hK ω t iStar) (le_of_lt htT)
  have h1 : optLowerBound K T (by omega) iStar ω ≤
      tapeEmpMean ω iStar s + Real.sqrt (2 / (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) :=
    Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hs1, hsT⟩)
  rw [hybridScoreVal_eq]
  have hf_ge : gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)) ≤ fKT K T (t + 1) s := by
    rw [fKT_eq_max (Nat.succ_pos t) hK (by omega)]
    exact le_max_right _ _
  have hsq : Real.sqrt (2 / (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) ≤
      Real.sqrt (2 / (s : ℝ) * fKT K T (t + 1) s) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hf_ge (by positivity))
  linarith

-- Lemma 4.1: Uniform tail bound for -optLowerBound.

theorem tail_neg_optLowerBound {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (μ : Fin K → ℝ) (iStar : Fin K) (hopt : μ iStar = 0) {ε : ℝ} (hε : 0 < ε) :
    (tapeMeasure K T μ).real {ω | ε < -optLowerBound K T (by omega) iStar ω} ≤
      32 * (K : ℝ) / ((T : ℝ) * ε ^ 2) := by
  have hT1 : 1 ≤ T := by omega
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hpsi_pos : 0 < psi := psi_pos
  have hev : {ω : Tape K T | ε < -optLowerBound K T hT1 iStar ω} ⊆
      {ω : Tape K T | ∃ s ∈ Finset.Icc 1 T,
        (s : ℝ) * ε + Real.sqrt (2 * (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) <
          -armCenteredSum μ ω iStar s} := by
    intro ω hω
    dsimp only [Set.mem_setOf_eq] at hω ⊢
    have hlt : optLowerBound K T hT1 iStar ω < -ε := by linarith
    unfold optLowerBound at hlt
    rw [Finset.inf'_lt_iff] at hlt
    obtain ⟨s, hs, hslt⟩ := hlt
    have hsIcc := Finset.mem_Icc.mp hs
    have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    refine ⟨s, hs, ?_⟩
    have hsum : armCenteredSum μ ω iStar s = (s : ℝ) * tapeEmpMean ω iStar s := by
      have h := armCenteredSum_eq_mul_barEta μ ω iStar hsIcc.1 hsIcc.2
      simpa [barEta, hopt] using h
    have hsq_eq : (s : ℝ) * Real.sqrt (2 / (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) =
        Real.sqrt (2 * (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) := by
      have hsq_s : Real.sqrt ((s : ℝ) ^ 2) = (s : ℝ) := Real.sqrt_sq (le_of_lt hspos)
      calc (s : ℝ) * Real.sqrt (2 / (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)))
          = Real.sqrt ((s : ℝ) ^ 2) * Real.sqrt (2 / (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) := by
            rw [hsq_s]
        _ = Real.sqrt ((s : ℝ) ^ 2 * (2 / (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)))) :=
            (Real.sqrt_mul (sq_nonneg (s : ℝ)) _).symm
        _ = Real.sqrt (2 * (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) := by
            congr 1; field_simp [ne_of_gt hspos]
    rw [hsum]
    have hmul := mul_lt_mul_of_pos_left hslt hspos
    linarith [hsq_eq]
  set s0 : ℕ := T / K
  have hs0_pos : 1 ≤ s0 := Nat.div_pos hT (by omega)
  set J : ℕ := Nat.log 2 s0 + 1
  let B : ℕ → Set (Tape K T) := fun j =>
    {ω | ∃ s ∈ Finset.Icc 1 T, ((2 : ℝ) ^ j) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * ((2 : ℝ) ^ j) ∧
      (s : ℝ) * ε + Real.sqrt (2 * (s : ℝ) * gFun (psi * (T : ℝ) / ((K * 2 ^ (j + 1) : ℕ) : ℝ))) <
        -armCenteredSum μ ω iStar s}
  let R2 : Set (Tape K T) :=
    {ω | ∃ s ∈ Finset.Icc 1 T, (T : ℝ) / (K : ℝ) ≤ (s : ℝ) ∧ ε * (s : ℝ) ≤ -armCenteredSum μ ω iStar s}
  have hsplit : {ω : Tape K T | ∃ s ∈ Finset.Icc 1 T,
      (s : ℝ) * ε + Real.sqrt (2 * (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) <
        -armCenteredSum μ ω iStar s} ⊆ (⋃ j ∈ Finset.range J, B j) ∪ R2 := by
    intro ω ⟨s, hs, hcross⟩
    have hsIcc := Finset.mem_Icc.mp hs
    by_cases hs_le : s ≤ s0
    · left
      set j := Nat.log 2 s
      have hjJ : j ∈ Finset.range J := by
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Nat.log_mono_right hs_le)
      refine Set.mem_biUnion hjJ ⟨s, hs, ?_, ?_, ?_⟩
      · exact_mod_cast Nat.pow_log_le_self 2 (by omega : s ≠ 0)
      · have hlt : s < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
        have : (s : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast le_of_lt hlt
        simpa [pow_succ, mul_comm] using this
      · have hs_le_pow : s ≤ 2 ^ (j + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) s)
        have hg_le : gFun (psi * (T : ℝ) / ((K * 2 ^ (j + 1) : ℕ) : ℝ)) ≤
            gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)) := by
          apply gFun_mono (div_pos (mul_pos hpsi_pos hTpos) (by positivity))
          apply div_le_div_of_nonneg_left (le_of_lt (mul_pos hpsi_pos hTpos))
            (by exact_mod_cast Nat.mul_pos (by omega) hsIcc.1)
          exact_mod_cast Nat.mul_le_mul_left K hs_le_pow
        have hsq_le : Real.sqrt (2 * (s : ℝ) * gFun (psi * (T : ℝ) / ((K * 2 ^ (j + 1) : ℕ) : ℝ))) ≤
            Real.sqrt (2 * (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg_le (by positivity))
        linarith
    · right
      push_neg at hs_le
      refine ⟨s, hs, ?_, ?_⟩
      · have hTK : T < K * s := by
          have h1 := Nat.lt_mul_div_succ T (by omega : 0 < K)
          have h2 : K * (T / K + 1) ≤ K * s := Nat.mul_le_mul_left K hs_le
          omega
        rw [div_le_iff₀ hKpos]
        have : (T : ℝ) ≤ (K : ℝ) * (s : ℝ) := by exact_mod_cast le_of_lt hTK
        linarith
      · have hsqnn : 0 ≤ Real.sqrt (2 * (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) :=
          Real.sqrt_nonneg _
        linarith
  have hB_bound : ∀ j ∈ Finset.range J,
      (tapeMeasure K T μ).real (B j) ≤
        (5 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ))) *
          ((2 : ℝ) ^ (j + 1) * Real.exp (-((2 : ℝ) ^ j) * ε ^ 2 / 4)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj_le : j ≤ Nat.log 2 s0 := by omega
    have h2j_le : 2 ^ j ≤ s0 := le_trans (Nat.pow_le_pow_right (by norm_num) hj_le)
      (Nat.pow_log_le_self 2 (by omega : s0 ≠ 0))
    have hK2j : K * 2 ^ (j + 1) ≤ 2 * T := by
      have hKs0 : K * s0 ≤ T := Nat.mul_div_le T K
      calc K * 2 ^ (j + 1) = 2 * (K * 2 ^ j) := by ring
        _ ≤ 2 * (K * s0) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left K h2j_le)
        _ ≤ 2 * T := Nat.mul_le_mul_left 2 hKs0
    set arg : ℝ := psi * (T : ℝ) / ((K * 2 ^ (j + 1) : ℕ) : ℝ)
    have harg_ge : Real.exp 1 ≤ arg := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt_2713]
      have hden_pos : (0 : ℝ) < ((K * 2 ^ (j + 1) : ℕ) : ℝ) := by positivity
      have hden_le : ((K * 2 ^ (j + 1) : ℕ) : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast hK2j
      rw [show arg = psi * (T : ℝ) / ((K * 2 ^ (j + 1) : ℕ) : ℝ) from rfl, le_div_iff₀ hden_pos]
      have hpsi : psi = Real.exp 1 * Real.exp 1 := by unfold psi; rw [← Real.exp_add]; norm_num
      rw [hpsi]
      have h1 : Real.exp 1 * ((K * 2 ^ (j + 1) : ℕ) : ℝ) ≤ Real.exp 1 * (2 * (T : ℝ)) :=
        mul_le_mul_of_nonneg_left hden_le (le_of_lt (Real.exp_pos 1))
      have h2 : Real.exp 1 * (2 * (T : ℝ)) ≤ Real.exp 1 * (Real.exp 1 * (T : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he1 (le_of_lt hTpos)) (le_of_lt (Real.exp_pos 1))
      linarith
    set Lj : ℝ := gFun arg
    have hpeel := sharpened_dyadic_peeling (T := T) μ iStar (a := (2 : ℝ) ^ j) (L := Lj) (x := ε)
      (one_le_pow₀ (by norm_num)) (one_le_gFun arg) (le_of_lt hε)
    have hdrop : Real.exp (-((2 : ℝ) ^ j * ε ^ 2 / 4 + ε * Real.sqrt ((2 : ℝ) ^ j * Lj / 2))) ≤
        Real.exp (-((2 : ℝ) ^ j) * ε ^ 2 / 4) := by
      apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ ε * Real.sqrt ((2 : ℝ) ^ j * Lj / 2) := by positivity
      linarith
    have hlp : logPlus arg = Real.log arg := logPlus_eq_log_of_ge_exp harg_ge
    have hlog_ge : 1 ≤ Real.log arg := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log arg := Real.log_le_log (Real.exp_pos 1) harg_ge
    have h1L : 1 + Lj ≤ 5 * (1 + Real.log arg) := by
      have := one_add_gFun_le arg
      rwa [hlp] at this
    have hexpL : Real.exp (-Lj) = arg⁻¹ * ((1 + Real.log arg) ^ (4 : ℕ))⁻¹ := by
      have harg_pos : 0 < arg := lt_of_lt_of_le (Real.exp_pos 1) harg_ge
      have h1pos : 0 < 1 + Real.log arg := by linarith
      simp only [Lj, gFun, hlp]
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log harg_pos, Real.exp_neg]
      congr 2
      rw [show (4 : ℝ) * Real.log (1 + Real.log arg) = Real.log ((1 + Real.log arg) ^ (4 : ℕ)) by
        rw [Real.log_pow]; norm_num]
      exact Real.exp_log (pow_pos h1pos 4)
    have hcoef : Real.exp 1 * (1 + Lj) * Real.exp (-Lj) ≤
        5 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ)) * (2 : ℝ) ^ (j + 1) := by
      have h1pos : 0 < 1 + Real.log arg := by linarith
      have h1ge : 1 ≤ 1 + Real.log arg := by linarith
      have hpow_le : (1 + Real.log arg) * ((1 + Real.log arg) ^ (4 : ℕ))⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ (pow_pos h1pos 4)]
        have : (1 + Real.log arg) ^ (1 : ℕ) ≤ (1 + Real.log arg) ^ (4 : ℕ) :=
          pow_le_pow_right₀ h1ge (by norm_num)
        simpa using this
      have hinv : arg⁻¹ = ((K : ℝ) * (2 : ℝ) ^ (j + 1)) / (psi * (T : ℝ)) := by
        simp only [arg, inv_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have harg_pos : 0 < arg := lt_of_lt_of_le (Real.exp_pos 1) harg_ge
      calc Real.exp 1 * (1 + Lj) * Real.exp (-Lj)
          ≤ Real.exp 1 * (5 * (1 + Real.log arg)) * (arg⁻¹ * ((1 + Real.log arg) ^ (4 : ℕ))⁻¹) := by
            rw [← hexpL]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1L (le_of_lt (Real.exp_pos 1)))
              (le_of_lt (Real.exp_pos _))
        _ = 5 * Real.exp 1 * arg⁻¹ * ((1 + Real.log arg) * ((1 + Real.log arg) ^ (4 : ℕ))⁻¹) := by ring
        _ ≤ 5 * Real.exp 1 * arg⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = 5 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ)) * (2 : ℝ) ^ (j + 1) := by
            rw [mul_one, hinv]; ring
    have hLj_nn : 0 ≤ 1 + Lj := by linarith [one_le_gFun arg]
    calc (tapeMeasure K T μ).real (B j)
        ≤ Real.exp 1 * (1 + Lj) * Real.exp (-Lj) *
            Real.exp (-((2 : ℝ) ^ j * ε ^ 2 / 4 + ε * Real.sqrt ((2 : ℝ) ^ j * Lj / 2))) := hpeel
      _ ≤ Real.exp 1 * (1 + Lj) * Real.exp (-Lj) * Real.exp (-((2 : ℝ) ^ j) * ε ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left hdrop (by positivity)
      _ ≤ (5 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ)) * (2 : ℝ) ^ (j + 1)) *
            Real.exp (-((2 : ℝ) ^ j) * ε ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right hcoef (le_of_lt (Real.exp_pos _))
      _ = (5 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ))) *
            ((2 : ℝ) ^ (j + 1) * Real.exp (-((2 : ℝ) ^ j) * ε ^ 2 / 4)) := by ring
  have hR1 : (tapeMeasure K T μ).real (⋃ j ∈ Finset.range J, B j) ≤
      (80 / Real.exp 1) * (K : ℝ) / ((T : ℝ) * ε ^ 2) := by
    calc (tapeMeasure K T μ).real (⋃ j ∈ Finset.range J, B j)
        ≤ ∑ j ∈ Finset.range J, (tapeMeasure K T μ).real (B j) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ Finset.range J, (5 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ))) *
            ((2 : ℝ) ^ (j + 1) * Real.exp (-((2 : ℝ) ^ j) * ε ^ 2 / 4)) := Finset.sum_le_sum hB_bound
      _ = (5 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ))) *
            ∑ j ∈ Finset.range J, (2 : ℝ) ^ (j + 1) * Real.exp (-((2 : ℝ) ^ j) * ε ^ 2 / 4) := by
          rw [← Finset.mul_sum]
      _ ≤ (5 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ))) * (16 / ε ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_two_pow_exp_le (pow_pos hε 2) J) (by positivity)
      _ = (80 / Real.exp 1) * (K : ℝ) / ((T : ℝ) * ε ^ 2) := by
          have hpsi : psi = Real.exp 1 * Real.exp 1 := by unfold psi; rw [← Real.exp_add]; norm_num
          rw [hpsi]
          field_simp [ne_of_gt (Real.exp_pos 1), ne_of_gt hTpos, ne_of_gt hε]
          ring
  have hR2 : (tapeMeasure K T μ).real R2 ≤ 2 * (K : ℝ) / ((T : ℝ) * ε ^ 2) := by
    have hlin := linear_boundary_arm_neg μ iStar (le_refl T) hε (u := (T : ℝ) / (K : ℝ))
    set z : ℝ := ε ^ 2 * ((T : ℝ) / (K : ℝ)) / 2
    have hzpos : 0 < z := by positivity
    have hexp_inv : Real.exp (-z) ≤ 1 / z := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos z) hzpos]
      linarith [Real.add_one_le_exp z]
    have h1z : 1 / z = 2 * (K : ℝ) / ((T : ℝ) * ε ^ 2) := by
      simp only [z]; field_simp [ne_of_gt hKpos, ne_of_gt hTpos, ne_of_gt hε]
    exact le_trans hlin (h1z ▸ hexp_inv)
  have hconst : 80 / Real.exp 1 + 2 ≤ 32 := by
    have he := exp_one_gt_2713
    have hdiv : 80 / Real.exp 1 ≤ 80 / 2.713 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt he)
    linarith
  have hcomb : (tapeMeasure K T μ).real ((⋃ j ∈ Finset.range J, B j) ∪ R2) ≤
      (tapeMeasure K T μ).real (⋃ j ∈ Finset.range J, B j) + (tapeMeasure K T μ).real R2 :=
    measureReal_union_le _ _
  calc (tapeMeasure K T μ).real {ω | ε < -optLowerBound K T hT1 iStar ω}
      ≤ (tapeMeasure K T μ).real ((⋃ j ∈ Finset.range J, B j) ∪ R2) :=
        measureReal_mono (Set.Subset.trans hev hsplit)
    _ ≤ (80 / Real.exp 1) * (K : ℝ) / ((T : ℝ) * ε ^ 2) + 2 * (K : ℝ) / ((T : ℝ) * ε ^ 2) := by
        linarith [hcomb, hR1, hR2]
    _ = (80 / Real.exp 1 + 2) * ((K : ℝ) / ((T : ℝ) * ε ^ 2)) := by ring
    _ ≤ 32 * ((K : ℝ) / ((T : ℝ) * ε ^ 2)) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = 32 * (K : ℝ) / ((T : ℝ) * ε ^ 2) := by ring

-- Helper: lintegral of 1 / t^2 on (Δ₀, ∞) is at most 1 / Δ₀.

lemma lintegral_inv_sq_Ioi {Δ₀ : ℝ} (hΔ : 0 < Δ₀) :
    ∫⁻ t in Set.Ioi Δ₀, ENNReal.ofReal (1 / t ^ 2) ∂volume ≤ ENNReal.ofReal (1 / Δ₀) := by
  have hunion : Set.Ioi Δ₀ = ⋃ n : ℕ, Set.Ioc Δ₀ (Δ₀ + (n : ℝ)) := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_gt (t - Δ₀)
      exact ⟨n, ht, by linarith⟩
    · rintro ⟨_, ht, _⟩; exact ht
  have hmono : Monotone (fun n : ℕ => (Set.Ioc Δ₀ (Δ₀ + (n : ℝ))).indicator (fun t : ℝ => ENNReal.ofReal (1 / t ^ 2))) := by
    intro m n hmn t
    by_cases ht : t ∈ Set.Ioc Δ₀ (Δ₀ + (m : ℝ))
    · have ht' : t ∈ Set.Ioc Δ₀ (Δ₀ + (n : ℝ)) :=
        ⟨ht.1, le_trans ht.2 (by linarith [show (m : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hmn])⟩
      simp [Set.indicator_of_mem ht, Set.indicator_of_mem ht']
    · simp [Set.indicator_of_notMem ht]
  have hsup : (Set.Ioi Δ₀).indicator (fun t : ℝ => ENNReal.ofReal (1 / t ^ 2)) =
      fun t => ⨆ n : ℕ, (Set.Ioc Δ₀ (Δ₀ + (n : ℝ))).indicator (fun t : ℝ => ENNReal.ofReal (1 / t ^ 2)) t := by
    funext t
    by_cases ht : t ∈ Set.Ioi Δ₀
    · rw [Set.indicator_of_mem ht]
      rw [hunion, Set.mem_iUnion] at ht
      obtain ⟨n₀, hn₀⟩ := ht
      apply le_antisymm
      · exact le_iSup_of_le n₀ (by simp [Set.indicator_of_mem hn₀])
      · refine iSup_le (fun n => ?_)
        by_cases htn : t ∈ Set.Ioc Δ₀ (Δ₀ + (n : ℝ))
        · simp [Set.indicator_of_mem htn]
        · simp [Set.indicator_of_notMem htn]
    · rw [Set.indicator_of_notMem ht]
      symm
      change (⨆ n : ℕ, (Set.Ioc Δ₀ (Δ₀ + (n : ℝ))).indicator (fun t : ℝ => ENNReal.ofReal (1 / t ^ 2)) t) = ⊥
      rw [iSup_eq_bot]
      intro n
      have htn : t ∉ Set.Ioc Δ₀ (Δ₀ + (n : ℝ)) := fun h => ht h.1
      simp [Set.indicator_of_notMem htn]
  have hmeas_ind : ∀ n : ℕ, Measurable ((Set.Ioc Δ₀ (Δ₀ + (n : ℝ))).indicator (fun t : ℝ => ENNReal.ofReal (1 / t ^ 2))) :=
    fun n => (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_id.pow_const 2))).indicator measurableSet_Ioc
  rw [← lintegral_indicator measurableSet_Ioi, hsup, lintegral_iSup hmeas_ind hmono]
  refine iSup_le (fun n => ?_)
  rw [lintegral_indicator measurableSet_Ioc]
  set b : ℝ := Δ₀ + (n : ℝ)
  have hle : Δ₀ ≤ b := by simp only [b]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcont : ContinuousOn (fun t : ℝ => 1 / t ^ 2) (Set.uIcc Δ₀ b) := by
    rw [Set.uIcc_of_le hle]
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hΔ ht.1
    exact (continuousAt_const.div (continuousAt_id.pow 2) (ne_of_gt (pow_pos htpos 2))).continuousWithinAt
  have hint_ivl : IntervalIntegrable (fun t : ℝ => 1 / t ^ 2) volume Δ₀ b :=
    hcont.intervalIntegrable
  have hint_set : IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Set.Ioc Δ₀ b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hint_ivl
  have hderiv : ∀ t ∈ Set.uIcc Δ₀ b, HasDerivAt (fun x : ℝ => -(x⁻¹)) (1 / t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    have htne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hΔ ht.1)
    convert (hasDerivAt_inv htne).neg using 1
    ring
  have hftc : ∫ t in Δ₀..b, 1 / t ^ 2 = -(b⁻¹) - -(Δ₀⁻¹) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ivl
  rw [← ofReal_integral_eq_lintegral_ofReal hint_set (Filter.Eventually.of_forall fun _ => by positivity),
    ← intervalIntegral.integral_of_le hle, hftc]
  apply ENNReal.ofReal_le_ofReal
  have hbpos : 0 < b := lt_of_lt_of_le hΔ hle
  have hbinv : 0 < b⁻¹ := inv_pos.mpr hbpos
  rw [one_div]
  linarith

-- Step 4.2: Layer-cake bound for truncated (-optLowerBound).

lemma lintegral_truncated_neg_optLowerBound {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (μ : Fin K → ℝ) (iStar : Fin K) (hopt : μ iStar = 0) :
    ENNReal.ofReal (2 * (T : ℝ)) *
      ∫⁻ ω, ENNReal.ofReal (if Real.sqrt ((K : ℝ) / (T : ℝ)) < -optLowerBound K T (by omega) iStar ω
        then -optLowerBound K T (by omega) iStar ω else 0) ∂(tapeMeasure K T μ) ≤
      ENNReal.ofReal (128 * Real.sqrt ((K : ℝ) * (T : ℝ))) := by
  have hT1 : 1 ≤ T := by omega
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  set Δ₀ : ℝ := Real.sqrt ((K : ℝ) / (T : ℝ))
  have hΔ₀_pos : 0 < Δ₀ := Real.sqrt_pos.mpr (div_pos hKpos hTpos)
  set f : Tape K T → ℝ := fun ω =>
    if Δ₀ < -optLowerBound K T hT1 iStar ω then -optLowerBound K T hT1 iStar ω else 0
  have hf_nn : 0 ≤ᵐ[tapeMeasure K T μ] f := Filter.Eventually.of_forall (fun ω => by
    dsimp only [Pi.zero_apply, f]; split_ifs with h <;> linarith)
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_optLowerBound K T hT1 iStar).neg)
      (measurable_optLowerBound K T hT1 iStar).neg measurable_const
  rw [lintegral_eq_lintegral_meas_lt (tapeMeasure K T μ) hf_nn hf_meas.aemeasurable]
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 Δ₀ ∪ Set.Ioi Δ₀ := (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hΔ₀_pos)).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) Δ₀) (Set.Ioi Δ₀) :=
    Set.disjoint_left.mpr (fun _ h1 h2 => not_lt.mpr h1.2 h2)
  rw [hunion, lintegral_union measurableSet_Ioi hdisj]
  have hpart1 : ∫⁻ t in Set.Ioc 0 Δ₀, tapeMeasure K T μ {ω | t < f ω} ≤
      ENNReal.ofReal (32 * (K : ℝ) / ((T : ℝ) * Δ₀)) := by
    have hle : ∀ t ∈ Set.Ioc (0 : ℝ) Δ₀,
        tapeMeasure K T μ {ω | t < f ω} ≤ ENNReal.ofReal (32 * (K : ℝ) / ((T : ℝ) * Δ₀ ^ 2)) := by
      intro t ht
      have hsub : {ω : Tape K T | t < f ω} ⊆ {ω : Tape K T | Δ₀ < -optLowerBound K T hT1 iStar ω} := by
        intro ω hω
        dsimp only [Set.mem_setOf_eq, f] at hω ⊢
        split_ifs at hω with h
        · exact h
        · linarith [ht.1]
      calc tapeMeasure K T μ {ω | t < f ω}
          ≤ tapeMeasure K T μ {ω | Δ₀ < -optLowerBound K T hT1 iStar ω} := measure_mono hsub
        _ = ENNReal.ofReal ((tapeMeasure K T μ).real {ω | Δ₀ < -optLowerBound K T hT1 iStar ω}) := by
            rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ ≤ ENNReal.ofReal (32 * (K : ℝ) / ((T : ℝ) * Δ₀ ^ 2)) :=
            ENNReal.ofReal_le_ofReal (tail_neg_optLowerBound hK hT μ iStar hopt hΔ₀_pos)
    calc ∫⁻ t in Set.Ioc 0 Δ₀, tapeMeasure K T μ {ω | t < f ω}
        ≤ ∫⁻ _t in Set.Ioc 0 Δ₀, ENNReal.ofReal (32 * (K : ℝ) / ((T : ℝ) * Δ₀ ^ 2)) :=
          setLIntegral_mono' measurableSet_Ioc hle
      _ = ENNReal.ofReal (32 * (K : ℝ) / ((T : ℝ) * Δ₀ ^ 2)) * volume (Set.Ioc 0 Δ₀) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal (32 * (K : ℝ) / ((T : ℝ) * Δ₀ ^ 2)) * ENNReal.ofReal Δ₀ := by
          rw [Real.volume_Ioc, sub_zero]
      _ = ENNReal.ofReal (32 * (K : ℝ) / ((T : ℝ) * Δ₀)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [ne_of_gt hTpos, ne_of_gt hΔ₀_pos]
  have hpart2 : ∫⁻ t in Set.Ioi Δ₀, tapeMeasure K T μ {ω | t < f ω} ≤
      ENNReal.ofReal (32 * (K : ℝ) / ((T : ℝ) * Δ₀)) := by
    have hle : ∀ t ∈ Set.Ioi Δ₀,
        tapeMeasure K T μ {ω | t < f ω} ≤
          ENNReal.ofReal (32 * (K : ℝ) / (T : ℝ)) * ENNReal.ofReal (1 / t ^ 2) := by
      intro t ht
      have htpos : 0 < t := lt_trans hΔ₀_pos ht
      have hsub : {ω : Tape K T | t < f ω} ⊆ {ω : Tape K T | t < -optLowerBound K T hT1 iStar ω} := by
        intro ω hω
        dsimp only [Set.mem_setOf_eq, f] at hω ⊢
        split_ifs at hω with h
        · exact hω
        · linarith
      calc tapeMeasure K T μ {ω | t < f ω}
          ≤ tapeMeasure K T μ {ω | t < -optLowerBound K T hT1 iStar ω} := measure_mono hsub
        _ = ENNReal.ofReal ((tapeMeasure K T μ).real {ω | t < -optLowerBound K T hT1 iStar ω}) := by
            rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ ≤ ENNReal.ofReal (32 * (K : ℝ) / ((T : ℝ) * t ^ 2)) :=
            ENNReal.ofReal_le_ofReal (tail_neg_optLowerBound hK hT μ iStar hopt htpos)
        _ = ENNReal.ofReal (32 * (K : ℝ) / (T : ℝ)) * ENNReal.ofReal (1 / t ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    calc ∫⁻ t in Set.Ioi Δ₀, tapeMeasure K T μ {ω | t < f ω}
        ≤ ∫⁻ t in Set.Ioi Δ₀, ENNReal.ofReal (32 * (K : ℝ) / (T : ℝ)) * ENNReal.ofReal (1 / t ^ 2) :=
          setLIntegral_mono' measurableSet_Ioi hle
      _ = ENNReal.ofReal (32 * (K : ℝ) / (T : ℝ)) * ∫⁻ t in Set.Ioi Δ₀, ENNReal.ofReal (1 / t ^ 2) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_id.pow_const 2)))
      _ ≤ ENNReal.ofReal (32 * (K : ℝ) / (T : ℝ)) * ENNReal.ofReal (1 / Δ₀) :=
          mul_le_mul_left' (lintegral_inv_sq_Ioi hΔ₀_pos) _
      _ = ENNReal.ofReal (32 * (K : ℝ) / ((T : ℝ) * Δ₀)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hsum : (∫⁻ t in Set.Ioc 0 Δ₀, tapeMeasure K T μ {ω | t < f ω}) +
      (∫⁻ t in Set.Ioi Δ₀, tapeMeasure K T μ {ω | t < f ω}) ≤
      ENNReal.ofReal (64 * (K : ℝ) / ((T : ℝ) * Δ₀)) := by
    calc (∫⁻ t in Set.Ioc 0 Δ₀, tapeMeasure K T μ {ω | t < f ω}) +
          (∫⁻ t in Set.Ioi Δ₀, tapeMeasure K T μ {ω | t < f ω})
        ≤ ENNReal.ofReal (32 * (K : ℝ) / ((T : ℝ) * Δ₀)) + ENNReal.ofReal (32 * (K : ℝ) / ((T : ℝ) * Δ₀)) :=
          add_le_add hpart1 hpart2
      _ = ENNReal.ofReal (64 * (K : ℝ) / ((T : ℝ) * Δ₀)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  calc ENNReal.ofReal (2 * (T : ℝ)) *
        ((∫⁻ t in Set.Ioc 0 Δ₀, tapeMeasure K T μ {ω | t < f ω}) +
          (∫⁻ t in Set.Ioi Δ₀, tapeMeasure K T μ {ω | t < f ω}))
      ≤ ENNReal.ofReal (2 * (T : ℝ)) * ENNReal.ofReal (64 * (K : ℝ) / ((T : ℝ) * Δ₀)) :=
        mul_le_mul_left' hsum _
    _ = ENNReal.ofReal (128 * Real.sqrt ((K : ℝ) * (T : ℝ))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hsqrt : (K : ℝ) / Δ₀ = Real.sqrt ((K : ℝ) * (T : ℝ)) := by
          simp only [Δ₀, Real.sqrt_div (le_of_lt hKpos)]
          have hsqK : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt (le_of_lt hKpos)
          rw [div_div_eq_mul_div, Real.sqrt_mul (le_of_lt hKpos)]
          field_simp [ne_of_gt (Real.sqrt_pos.mpr hKpos)]
          nlinarith [hsqK]
        calc 2 * (T : ℝ) * (64 * (K : ℝ) / ((T : ℝ) * Δ₀))
            = 128 * ((K : ℝ) / Δ₀) := by field_simp [ne_of_gt hTpos, ne_of_gt hΔ₀_pos]; ring
          _ = 128 * Real.sqrt ((K : ℝ) * (T : ℝ)) := by rw [hsqrt]

-- Deterministic counting helper: injective map from rounds playing arm i to counts in [1, T].

lemma sum_rounds_arm_le_sum_counts {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (ω : Tape K T) (i : Fin K) (P : ℕ → Prop) [DecidablePred P] :
    (∑ t ∈ Finset.Ico K T, if action S hK ω t = i ∧ P (counts S hK ω t i) then (1 : ℕ) else 0) ≤
      ∑ s ∈ Finset.Icc 1 T, if P s then (1 : ℕ) else 0 := by
  have h1 : ∀ (F : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q],
      (∑ x ∈ F, if Q x then (1 : ℕ) else 0) = (F.filter Q).card := by
    intro F Q _
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
  rw [h1, h1]
  refine Finset.card_le_card_of_injOn (fun t => counts S hK ω t i) ?_ ?_
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ht
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨counts_pos_of_ge S hK ω ht.1.1 i, le_trans (counts_le_t S hK ω t i) (le_of_lt ht.1.2)⟩, ht.2.2⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hstep : counts S hK ω (t₁ + 1) i = counts S hK ω t₁ i + 1 := by
        rw [counts_succ, if_pos ht₁.2.1]
      have hmono := counts_mono S hK ω (show t₁ + 1 ≤ t₂ by omega) i
      omega
    · have hstep : counts S hK ω (t₂ + 1) i = counts S hK ω t₂ i + 1 := by
        rw [counts_succ, if_pos ht₂.2.1]
      have hmono := counts_mono S hK ω (show t₂ + 1 ≤ t₁ by omega) i
      omega

-- Step 4.3(b): Deterministic count-bonus bound.

lemma count_bonus_bound {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (Δ : ℝ) (hΔ : 2 * Real.sqrt ((K : ℝ) / (T : ℝ)) < Δ) :
    (∑ s ∈ Finset.Icc 1 T, if (s : ℝ) * Δ ^ 2 < 32 * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)) then (1 : ℕ) else 0 : ℕ) * Δ ≤
      349 * Real.sqrt ((T : ℝ) / (K : ℝ)) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hΔpos : 0 < Δ := lt_of_le_of_lt (by positivity) hΔ
  have hpsi_pos : 0 < psi := psi_pos
  have hbound : ∀ s ∈ Finset.Icc 1 T,
      (s : ℝ) * Δ ^ 2 < 32 * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)) →
      (s : ℝ) * Δ ≤ 128 * Real.exp 1 * Real.sqrt ((T : ℝ) / (K : ℝ)) := by
    intro s hs hlt
    set y : ℝ := (s : ℝ) * Δ ^ 2
    set v : ℝ := psi * (T : ℝ) * Δ ^ 2 / (K : ℝ)
    have hv_gt : 4 * psi < v := by
      have hsq : 4 * ((K : ℝ) / (T : ℝ)) < Δ ^ 2 := by
        have h1 : (2 * Real.sqrt ((K : ℝ) / (T : ℝ))) ^ 2 < Δ ^ 2 := by nlinarith [Real.sqrt_nonneg ((K : ℝ) / (T : ℝ))]
        have h2 : (2 * Real.sqrt ((K : ℝ) / (T : ℝ))) ^ 2 = 4 * ((K : ℝ) / (T : ℝ)) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        linarith
      simp only [v]
      rw [lt_div_iff₀ hKpos]
      have := mul_lt_mul_of_pos_left hsq (mul_pos hpsi_pos hTpos)
      have hcancel : psi * (T : ℝ) * (4 * ((K : ℝ) / (T : ℝ))) = 4 * psi * (K : ℝ) := by
        field_simp [ne_of_gt hTpos]
      linarith
    have hv1 : 1 ≤ v := by
      have : (1 : ℝ) < psi := by unfold psi; rw [Real.one_lt_exp_iff]; norm_num
      linarith
    by_cases hy1 : y ≤ 1
    · have h1 : (s : ℝ) * Δ ≤ 1 / Δ := by
        rw [le_div_iff₀ hΔpos]
        have : (s : ℝ) * Δ * Δ = y := by simp only [y]; ring
        linarith
      have h2 : 1 / Δ ≤ (1 / 2) * Real.sqrt ((T : ℝ) / (K : ℝ)) := by
        rw [div_le_iff₀ hΔpos]
        have hprod : Real.sqrt ((T : ℝ) / (K : ℝ)) * Real.sqrt ((K : ℝ) / (T : ℝ)) = 1 := by
          rw [← Real.sqrt_mul (by positivity)]
          have : (T : ℝ) / (K : ℝ) * ((K : ℝ) / (T : ℝ)) = 1 := by
            field_simp [ne_of_gt hKpos, ne_of_gt hTpos]
          rw [this, Real.sqrt_one]
        nlinarith [Real.sqrt_nonneg ((T : ℝ) / (K : ℝ))]
      have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt_2713]
      nlinarith [Real.sqrt_nonneg ((T : ℝ) / (K : ℝ))]
    · push_neg at hy1
      have harg : psi * (T : ℝ) / ((K * s : ℕ) : ℝ) = v / y := by
        simp only [v, y, Nat.cast_mul]
        have hsne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hs).1; omega)
        field_simp [ne_of_gt hKpos, ne_of_gt hΔpos, hsne]
      have hvy_le : v / y ≤ v := div_le_self (by linarith) (le_of_lt hy1)
      have hg_le : gFun (v / y) ≤ 4 * Real.sqrt v :=
        le_trans (gFun_mono (by positivity) hvy_le) (gFun_le_four_sqrt hv1)
      rw [harg] at hlt
      have hy_le : y ≤ 128 * Real.sqrt v := by linarith
      have hsqrt_v : Real.sqrt v = Real.exp 1 * Real.sqrt ((T : ℝ) / (K : ℝ)) * Δ := by
        have hveq : v = (Real.exp 1) ^ 2 * ((T : ℝ) / (K : ℝ)) * Δ ^ 2 := by
          simp only [v, psi]
          rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
          ring
        rw [hveq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (le_of_lt (Real.exp_pos 1)), Real.sqrt_sq (le_of_lt hΔpos)]
      rw [hsqrt_v] at hy_le
      have hy_eq : y = ((s : ℝ) * Δ) * Δ := by simp only [y]; ring
      rw [hy_eq] at hy_le
      nlinarith
  set F : Finset ℕ := (Finset.Icc 1 T).filter (fun s : ℕ =>
    (s : ℝ) * Δ ^ 2 < 32 * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)))
  have hcard_eq : (∑ s ∈ Finset.Icc 1 T, if (s : ℝ) * Δ ^ 2 < 32 * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)) then (1 : ℕ) else 0) = F.card := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
  rw [hcard_eq]
  by_cases hne : F.Nonempty
  · obtain ⟨smax, hsmax, hsup⟩ := Finset.exists_mem_eq_sup F hne id
    have hcard_le : F.card ≤ smax := by
      have hsub : F ⊆ Finset.Icc 1 smax := by
        intro s hs
        rw [Finset.mem_Icc]
        have hs1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
        have hsle : s ≤ smax := by
          have h1 : s ≤ F.sup id := Finset.le_sup (f := id) hs
          simpa [hsup] using h1
        exact ⟨hs1, hsle⟩
      calc F.card ≤ (Finset.Icc 1 smax).card := Finset.card_le_card hsub
        _ = smax := by rw [Nat.card_Icc]; omega
    have hsm_mem := Finset.mem_filter.mp hsmax
    have hsm_bd := hbound smax hsm_mem.1 hsm_mem.2
    have hcard_r : (F.card : ℝ) * Δ ≤ (smax : ℝ) * Δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (le_of_lt hΔpos)
    have he := exp_one_lt_2725
    have h349 : 128 * Real.exp 1 ≤ 349 := by linarith
    calc (F.card : ℝ) * Δ ≤ 128 * Real.exp 1 * Real.sqrt ((T : ℝ) / (K : ℝ)) := le_trans hcard_r hsm_bd
      _ ≤ 349 * Real.sqrt ((T : ℝ) / (K : ℝ)) :=
        mul_le_mul_of_nonneg_right h349 (Real.sqrt_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity

-- Step 4.3(c): Discrete last-pull sum inequality for a single dyadic shell r.

lemma discrete_last_pull_shell_bound {K T : ℕ} (S : ArmScore K T) (hK : 2 ≤ K) (hT : K ≤ T)
    (ω : Tape K T) (r : ℕ) (H : Finset (Fin K))
    (n : Fin K → ℕ)
    (hn_def : ∀ i ∈ H, n i = ∑ t ∈ Finset.Ico K T,
      if action S (by omega) ω t = i ∧
        (counts S (by omega) ω t i : ℝ) < 32 / ((2 : ℝ) ^ (r + 1) * Real.sqrt ((K : ℝ) / (T : ℝ))) ^ 2 *
          gFun (psi * (T : ℝ) / ((t + 1 : ℕ) : ℝ))
      then 1 else 0) :
    ((∑ i ∈ H, n i : ℕ) : ℝ) ≤ (16 * (T : ℝ) / (4 : ℝ) ^ r) * gFun (2 * psi * (4 : ℝ) ^ r) := by
  have hK0 : 0 < K := by omega
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK0
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hpsi_pos : 0 < psi := psi_pos
  set Δ₀ : ℝ := Real.sqrt ((K : ℝ) / (T : ℝ))
  have hΔ₀_sq : Δ₀ ^ 2 = (K : ℝ) / (T : ℝ) := Real.sq_sqrt (by positivity)
  set active := H.filter (fun i => 0 < n i)
  have hsum_active : ∑ i ∈ H, n i = ∑ i ∈ active, n i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun i hi hnot => ?_)
    simp only [active, Finset.mem_filter, hi, true_and, not_lt, Nat.le_zero] at hnot
    exact hnot
  rw [hsum_active]
  let counted : Fin K → Finset ℕ := fun i =>
    (Finset.Ico K T).filter (fun t => action S hK0 ω t = i ∧
      (counts S hK0 ω t i : ℝ) < 32 / ((2 : ℝ) ^ (r + 1) * Δ₀) ^ 2 *
        gFun (psi * (T : ℝ) / ((t + 1 : ℕ) : ℝ)))
  have hcard_counted : ∀ i ∈ H, (counted i).card = n i := by
    intro i hi
    rw [hn_def i hi, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
  let lastRound : Fin K → ℕ := fun i => (counted i).sup id
  have hlast_mem : ∀ i ∈ active, lastRound i ∈ counted i := by
    intro i hi
    have hiH := (Finset.mem_filter.mp hi).1
    have hpos : 0 < (counted i).card := by rw [hcard_counted i hiH]; exact (Finset.mem_filter.mp hi).2
    obtain ⟨t, ht, hteq⟩ := Finset.exists_mem_eq_sup (counted i) (Finset.card_pos.mp hpos) id
    rwa [show lastRound i = t from hteq]
  have hlast_inj : Set.InjOn lastRound (active : Set (Fin K)) := by
    intro i hi j hj heq
    have hmi := Finset.mem_filter.mp (hlast_mem i hi)
    have hmj := Finset.mem_filter.mp (hlast_mem j hj)
    have h1 : action S hK0 ω (lastRound i) = i := hmi.2.1
    have h2 : action S hK0 ω (lastRound j) = j := hmj.2.1
    rw [heq] at h1
    exact h1.symm.trans h2
  have hni_le_last : ∀ i ∈ active, n i ≤ counts S hK0 ω (lastRound i) i := by
    intro i hi_act
    have hiH := (Finset.mem_filter.mp hi_act).1
    set tmax := lastRound i
    rw [← hcard_counted i hiH]
    have hcard_lt : ((counted i).erase tmax).card = (counted i).card - 1 :=
      Finset.card_erase_of_mem (hlast_mem i hi_act)
    have hlt_sub : (counted i).erase tmax ⊆ (Finset.Ico K tmax).filter (fun t => action S hK0 ω t = i) := by
      intro t ht
      have hter := Finset.mem_erase.mp ht
      have htf := Finset.mem_filter.mp hter.2
      have htle : t ≤ tmax := Finset.le_sup (f := id) hter.2
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨(Finset.mem_Ico.mp htf.1).1, lt_of_le_of_ne htle hter.1⟩, htf.2.1⟩
    have hcnt_tmax : counts S hK0 ω tmax i =
        1 + ((Finset.Ico K tmax).filter (fun t => action S hK0 ω t = i)).card := by
      have htK : K ≤ tmax := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hlast_mem i hi_act)).1).1
      rw [counts_eq_sum_indicator]
      have hun : Finset.range tmax = Finset.range K ∪ Finset.Ico K tmax := by
        ext u; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range K) (Finset.Ico K tmax) :=
        Finset.disjoint_left.mpr (fun u h1 h2 => by
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)
      rw [hun, Finset.sum_union hdisj, ← counts_eq_sum_indicator, counts_init,
        Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
    have hcard_pos : 1 ≤ (counted i).card := by
      rw [hcard_counted i hiH]; exact (Finset.mem_filter.mp hi_act).2
    have hle := Finset.card_le_card hlt_sub
    omega
  have hsum_h : ∀ (F : Finset (Fin K)), F ⊆ active →
      ∑ m ∈ Finset.Icc 1 (∑ i ∈ F, n i), (1 : ℝ) / gFun (psi * (T : ℝ) / (m : ℝ)) ≤
        (F.card : ℝ) * (32 / ((2 : ℝ) ^ (r + 1) * Δ₀) ^ 2) := by
    intro F
    induction F using Finset.strongInduction with
    | H F ih =>
      intro hFsub
      by_cases hemp : F = ∅
      · subst hemp; simp
      · have hne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        obtain ⟨imax, himax, hmax⟩ := Finset.exists_mem_eq_sup F hne lastRound
        set F' := F.erase imax
        have hF'_ssub : F' ⊂ F := Finset.erase_ssubset himax
        have hF'_sub : F' ⊆ active := Finset.Subset.trans (Finset.erase_subset _ _) hFsub
        have hih := ih F' hF'_ssub hF'_sub
        set Qprev := ∑ i ∈ F', n i
        set Qcur := ∑ i ∈ F, n i
        have hQeq : Qcur = Qprev + n imax := by
          simp only [Qcur, Qprev, F']
          rw [← Finset.add_sum_erase _ _ himax, add_comm]
        have hsplit_Icc : ∑ m ∈ Finset.Icc 1 Qcur, (1 : ℝ) / gFun (psi * (T : ℝ) / (m : ℝ)) =
            (∑ m ∈ Finset.Icc 1 Qprev, (1 : ℝ) / gFun (psi * (T : ℝ) / (m : ℝ))) +
            (∑ m ∈ Finset.Ioc Qprev Qcur, (1 : ℝ) / gFun (psi * (T : ℝ) / (m : ℝ))) := by
          have hdisj : Disjoint (Finset.Icc 1 Qprev) (Finset.Ioc Qprev Qcur) :=
            Finset.disjoint_left.mpr (fun m h1 h2 => by
              rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega)
          have hun : Finset.Icc 1 Qprev ∪ Finset.Ioc Qprev Qcur = Finset.Icc 1 Qcur := by
            ext m; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
          rw [← Finset.sum_union hdisj, hun]
        rw [hsplit_Icc]
        set tmax := lastRound imax
        have himax_act : imax ∈ active := hFsub himax
        have htmax_mem := Finset.mem_filter.mp (hlast_mem imax himax_act)
        have hQ_le_tmax : Qcur ≤ tmax := by
          have hni_le : ∀ i ∈ F, n i ≤ counts S hK0 ω tmax i := by
            intro i hi
            have hi_act : i ∈ active := hFsub hi
            by_cases hieq : i = imax
            · rw [hieq]; exact hni_le_last imax himax_act
            · have hiH := (Finset.mem_filter.mp hi_act).1
              rw [← hcard_counted i hiH]
              have hlt_tmax : lastRound i < tmax := by
                have hle : lastRound i ≤ tmax := hmax ▸ Finset.le_sup (f := lastRound) hi
                have hne : lastRound i ≠ tmax := fun h => hieq (hlast_inj hi_act himax_act h)
                omega
              have hsub_i : counted i ⊆ (Finset.range tmax).filter (fun t => action S hK0 ω t = i) := by
                intro t ht
                have htf := Finset.mem_filter.mp ht
                have htle : t ≤ lastRound i := Finset.le_sup (f := id) ht
                rw [Finset.mem_filter, Finset.mem_range]
                exact ⟨lt_of_le_of_lt htle hlt_tmax, htf.2.1⟩
              rw [counts_eq_sum_indicator, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
                add_zero, smul_eq_mul, mul_one]
              exact Finset.card_le_card hsub_i
          calc Qcur = ∑ i ∈ F, n i := rfl
            _ ≤ ∑ i ∈ F, counts S hK0 ω tmax i := Finset.sum_le_sum hni_le
            _ ≤ ∑ i : Fin K, counts S hK0 ω tmax i :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) (fun _ _ _ => Nat.zero_le _)
            _ = tmax := sum_counts S hK0 ω tmax
        have hstep_sum : ∑ m ∈ Finset.Ioc Qprev Qcur, (1 : ℝ) / gFun (psi * (T : ℝ) / (m : ℝ)) ≤
            32 / ((2 : ℝ) ^ (r + 1) * Δ₀) ^ 2 := by
          have himax_pos : 0 < n imax := (Finset.mem_filter.mp himax_act).2
          have hQcur_pos : 0 < Qcur := by omega
          have hterm_le : ∀ m ∈ Finset.Ioc Qprev Qcur,
              (1 : ℝ) / gFun (psi * (T : ℝ) / (m : ℝ)) ≤
                (1 : ℝ) / gFun (psi * (T : ℝ) / (Qcur : ℝ)) := by
            intro m hm
            rw [Finset.mem_Ioc] at hm
            have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
            apply one_div_le_one_div_of_le (gFun_pos _)
            apply gFun_mono (div_pos (mul_pos hpsi_pos hTpos) (Nat.cast_pos.mpr hQcur_pos))
            exact div_le_div_of_nonneg_left (le_of_lt (mul_pos hpsi_pos hTpos)) hmpos (by exact_mod_cast hm.2)
          have hnimax_le : (n imax : ℝ) ≤ (counts S hK0 ω tmax imax : ℝ) :=
            Nat.cast_le.mpr (hni_le_last imax himax_act)
          have hg_mono : gFun (psi * (T : ℝ) / ((tmax + 1 : ℕ) : ℝ)) ≤
              gFun (psi * (T : ℝ) / (Qcur : ℝ)) := by
            apply gFun_mono (div_pos (mul_pos hpsi_pos hTpos) (Nat.cast_pos.mpr (Nat.succ_pos tmax)))
            exact div_le_div_of_nonneg_left (le_of_lt (mul_pos hpsi_pos hTpos))
              (Nat.cast_pos.mpr hQcur_pos) (by exact_mod_cast Nat.le_succ_of_le hQ_le_tmax)
          have hnimax_lt : (n imax : ℝ) ≤ 32 / ((2 : ℝ) ^ (r + 1) * Δ₀) ^ 2 *
              gFun (psi * (T : ℝ) / (Qcur : ℝ)) := by
            have hlt := htmax_mem.2.2
            have h1 := mul_le_mul_of_nonneg_left hg_mono
              (show 0 ≤ 32 / ((2 : ℝ) ^ (r + 1) * Δ₀) ^ 2 by positivity)
            linarith
          calc ∑ m ∈ Finset.Ioc Qprev Qcur, (1 : ℝ) / gFun (psi * (T : ℝ) / (m : ℝ))
              ≤ ∑ _m ∈ Finset.Ioc Qprev Qcur, (1 : ℝ) / gFun (psi * (T : ℝ) / (Qcur : ℝ)) :=
                Finset.sum_le_sum hterm_le
            _ = (n imax : ℝ) / gFun (psi * (T : ℝ) / (Qcur : ℝ)) := by
                rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
                have hsub : Qcur - Qprev = n imax := by omega
                rw [hsub]; ring
            _ ≤ 32 / ((2 : ℝ) ^ (r + 1) * Δ₀) ^ 2 := by
                rw [div_le_iff₀ (gFun_pos _)]
                exact hnimax_lt
        have hcardF : (F.card : ℝ) = (F'.card : ℝ) + 1 := by
          have : F.card = F'.card + 1 := (Finset.card_erase_add_one himax).symm
          exact_mod_cast this
        rw [hcardF]
        linarith
  set Q : ℕ := ∑ i ∈ active, n i
  by_cases hQ0 : Q = 0
  · rw [hQ0, Nat.cast_zero]
    exact mul_nonneg (by positivity) (le_of_lt (gFun_pos _))
  · have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ0
    have hQ_rpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQpos
    have hupper : ∑ m ∈ Finset.Icc 1 Q, (1 : ℝ) / gFun (psi * (T : ℝ) / (m : ℝ)) ≤
        8 * (T : ℝ) / (4 : ℝ) ^ r := by
      have h1 := hsum_h active (Finset.Subset.refl _)
      have hcardK : (active.card : ℝ) ≤ (K : ℝ) := by
        have : active.card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_le_card (Finset.subset_univ _)
        simpa using (Nat.cast_le (α := ℝ)).mpr this
      calc ∑ m ∈ Finset.Icc 1 Q, (1 : ℝ) / gFun (psi * (T : ℝ) / (m : ℝ))
          ≤ (active.card : ℝ) * (32 / ((2 : ℝ) ^ (r + 1) * Δ₀) ^ 2) := h1
        _ ≤ (K : ℝ) * (32 / ((2 : ℝ) ^ (r + 1) * Δ₀) ^ 2) :=
            mul_le_mul_of_nonneg_right hcardK (by positivity)
        _ = 8 * (T : ℝ) / (4 : ℝ) ^ r := by
            rw [mul_pow, hΔ₀_sq]
            have h2pow : ((2 : ℝ) ^ (r + 1)) ^ 2 = 4 * (4 : ℝ) ^ r := by
              have hstep : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by ring
              calc ((2 : ℝ) ^ (r + 1)) ^ 2 = (2 * (2 : ℝ) ^ r) ^ 2 := by rw [hstep]
                _ = 4 * ((2 : ℝ) ^ r) ^ 2 := by ring
                _ = 4 * ((2 : ℝ) ^ 2) ^ r := by rw [← pow_mul, mul_comm r 2, pow_mul]
                _ = 4 * (4 : ℝ) ^ r := by norm_num
            rw [h2pow]
            field_simp [ne_of_gt hKpos, ne_of_gt hTpos, show (4 : ℝ) ^ r ≠ 0 by positivity]
            ring
    have hlower : (Q : ℝ) / (2 * gFun (2 * psi * (T : ℝ) / (Q : ℝ))) ≤
        ∑ m ∈ Finset.Icc 1 Q, (1 : ℝ) / gFun (psi * (T : ℝ) / (m : ℝ)) := by
      have hsub : Finset.Ioc (Q / 2) Q ⊆ Finset.Icc 1 Q := by
        intro m hm; rw [Finset.mem_Ioc] at hm; rw [Finset.mem_Icc]; omega
      have hterm : ∀ m ∈ Finset.Ioc (Q / 2) Q,
          (1 : ℝ) / gFun (2 * psi * (T : ℝ) / (Q : ℝ)) ≤
            (1 : ℝ) / gFun (psi * (T : ℝ) / (m : ℝ)) := by
        intro m hm
        rw [Finset.mem_Ioc] at hm
        have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        have hQ2m : Q ≤ 2 * m := by omega
        apply one_div_le_one_div_of_le (gFun_pos _)
        apply gFun_mono (div_pos (mul_pos hpsi_pos hTpos) hmpos)
        rw [div_le_div_iff₀ hmpos hQ_rpos]
        have hQ2m_r : (Q : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hQ2m
        have hpsiT : 0 < psi * (T : ℝ) := mul_pos hpsi_pos hTpos
        have := mul_le_mul_of_nonneg_left hQ2m_r (le_of_lt hpsiT)
        linarith
      have hcard_ge : (Q : ℝ) / 2 ≤ ((Q - Q / 2 : ℕ) : ℝ) := by
        have h2 : Q ≤ 2 * (Q - Q / 2) := by omega
        have : (Q : ℝ) ≤ 2 * ((Q - Q / 2 : ℕ) : ℝ) := by exact_mod_cast h2
        linarith
      calc (Q : ℝ) / (2 * gFun (2 * psi * (T : ℝ) / (Q : ℝ)))
          = ((Q : ℝ) / 2) * (1 / gFun (2 * psi * (T : ℝ) / (Q : ℝ))) := by ring
        _ ≤ ((Q - Q / 2 : ℕ) : ℝ) * (1 / gFun (2 * psi * (T : ℝ) / (Q : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_ge (div_nonneg (by norm_num) (le_of_lt (gFun_pos _)))
        _ = ∑ _m ∈ Finset.Ioc (Q / 2) Q, (1 : ℝ) / gFun (2 * psi * (T : ℝ) / (Q : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.Ioc (Q / 2) Q, (1 : ℝ) / gFun (psi * (T : ℝ) / (m : ℝ)) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ m ∈ Finset.Icc 1 Q, (1 : ℝ) / gFun (psi * (T : ℝ) / (m : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => div_nonneg (by norm_num) (le_of_lt (gFun_pos _)))
    have hboot : (Q : ℝ) / (T : ℝ) ≤ (16 / (4 : ℝ) ^ r) * gFun (2 * psi * (T : ℝ) / (Q : ℝ)) := by
      have h1 : (Q : ℝ) / (2 * gFun (2 * psi * (T : ℝ) / (Q : ℝ))) ≤ 8 * (T : ℝ) / (4 : ℝ) ^ r :=
        le_trans hlower hupper
      rw [div_le_iff₀ (mul_pos (by norm_num) (gFun_pos _))] at h1
      rw [div_le_iff₀ hTpos]
      have hring : 8 * (T : ℝ) / (4 : ℝ) ^ r * (2 * gFun (2 * psi * (T : ℝ) / (Q : ℝ))) =
          16 / (4 : ℝ) ^ r * gFun (2 * psi * (T : ℝ) / (Q : ℝ)) * (T : ℝ) := by ring
      linarith
    by_contra hgt
    push_neg at hgt
    have hg1 : 1 < 16 * gFun (2 * psi * (4 : ℝ) ^ r) := by linarith [one_le_gFun (2 * psi * (4 : ℝ) ^ r)]
    have harg_lt : 2 * psi * (T : ℝ) / (Q : ℝ) ≤ 2 * psi * (4 : ℝ) ^ r := by
      rw [div_le_iff₀ hQ_rpos]
      have h1 : (T : ℝ) / (4 : ℝ) ^ r ≤ (Q : ℝ) := by
        have hring : (16 * (T : ℝ) / (4 : ℝ) ^ r) * gFun (2 * psi * (4 : ℝ) ^ r) =
            (16 * gFun (2 * psi * (4 : ℝ) ^ r)) * ((T : ℝ) / (4 : ℝ) ^ r) := by ring
        rw [hring] at hgt
        nlinarith [div_pos hTpos (show (0 : ℝ) < (4 : ℝ) ^ r by positivity)]
      have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * psi * (4 : ℝ) ^ r by positivity)
      have hsimp : 2 * psi * (4 : ℝ) ^ r * ((T : ℝ) / (4 : ℝ) ^ r) = 2 * psi * (T : ℝ) := by
        field_simp [show (4 : ℝ) ^ r ≠ 0 by positivity]
      linarith
    have hg_le := gFun_mono (div_pos (mul_pos (mul_pos (by norm_num) hpsi_pos) hTpos) hQ_rpos) harg_lt
    have hcontra : (Q : ℝ) ≤ (16 * (T : ℝ) / (4 : ℝ) ^ r) * gFun (2 * psi * (4 : ℝ) ^ r) := by
      have h1 := (div_le_iff₀ hTpos).mp hboot
      have h2 : (16 / (4 : ℝ) ^ r) * gFun (2 * psi * (T : ℝ) / (Q : ℝ)) * (T : ℝ) ≤
          (16 / (4 : ℝ) ^ r) * gFun (2 * psi * (4 : ℝ) ^ r) * (T : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_le (by positivity)) (le_of_lt hTpos)
      have hring : (16 / (4 : ℝ) ^ r) * gFun (2 * psi * (4 : ℝ) ^ r) * (T : ℝ) =
          (16 * (T : ℝ) / (4 : ℝ) ^ r) * gFun (2 * psi * (4 : ℝ) ^ r) := by ring
      linarith
    linarith

-- Helper 1a for Theorem 1(1): deterministic clock-bonus dyadic shell bound <= 2624 * sqrt(K * T).

private lemma minimax_clock_shell_bound {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (μ : Fin K → ℝ) (hgap : ∀ i : Fin K, gap (by omega) μ i ≤ 1)
    (ω : Tape K T) :
    let hK0 : 0 < K := by omega
    let Δ₀ : ℝ := Real.sqrt ((K : ℝ) / (T : ℝ))
    ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i),
      gap hK0 μ i * ∑ t ∈ Finset.Ico K T,
        (if action (hybridScore K T) hK0 ω t = i ∧
          (counts (hybridScore K T) hK0 ω t i : ℝ) < 32 / (gap hK0 μ i) ^ 2 * gFun (psi * (T : ℝ) / ((t + 1 : ℕ) : ℝ))
        then (1 : ℝ) else 0) ≤
      2624 * Real.sqrt ((K : ℝ) * (T : ℝ)) := by
  intro hK0 Δ₀
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK0
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hΔ₀_pos : 0 < Δ₀ := Real.sqrt_pos.mpr (div_pos hKpos hTpos)
  set S := hybridScore K T
  have hTΔ : (T : ℝ) * Δ₀ = Real.sqrt ((K : ℝ) * (T : ℝ)) := by
    simp only [Δ₀, Real.sqrt_div (le_of_lt hKpos), Real.sqrt_mul (le_of_lt hKpos)]
    have hsqT : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt (le_of_lt hTpos)
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hTpos)]
    nlinarith [hsqT]
  obtain ⟨R, hR⟩ : ∃ R : ℕ, 1 ≤ (2 : ℝ) ^ (R + 1) * Δ₀ := by
    obtain ⟨R, hR⟩ := exists_nat_gt (1 / Δ₀)
    refine ⟨R, ?_⟩
    have h1 : (R : ℝ) < (2 : ℝ) ^ (R + 1) := by
      have : R < 2 ^ (R + 1) := lt_trans Nat.lt_two_pow_self
        (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self R))
      exact_mod_cast this
    rw [div_lt_iff₀ hΔ₀_pos] at hR
    nlinarith
  let shell : ℕ → Finset (Fin K) := fun r =>
    Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ (r + 1) * Δ₀ < gap hK0 μ i ∧
      gap hK0 μ i ≤ (2 : ℝ) ^ (r + 2) * Δ₀)
  have hdisj : ∀ r₁ ∈ Finset.range R, ∀ r₂ ∈ Finset.range R, r₁ ≠ r₂ → Disjoint (shell r₁) (shell r₂) := by
    intro r₁ _ r₂ _ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2 : ℝ) ^ (r₁ + 2) ≤ (2 : ℝ) ^ (r₂ + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    · have hpow : (2 : ℝ) ^ (r₂ + 2) ≤ (2 : ℝ) ^ (r₁ + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
  have hcover_sub : Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i) ⊆
      (Finset.range R).biUnion shell := by
    intro i hi
    have hgt := (Finset.mem_filter.mp hi).2
    have hle1 := hgap i
    have hgen : ∀ n : ℕ, gap hK0 μ i ≤ (2 : ℝ) ^ (n + 1) * Δ₀ → 2 * Δ₀ < gap hK0 μ i →
        ∃ r < n, (2 : ℝ) ^ (r + 1) * Δ₀ < gap hK0 μ i ∧ gap hK0 μ i ≤ (2 : ℝ) ^ (r + 2) * Δ₀ := by
      intro n
      induction n with
      | zero => intro h1 h2; simp at h1; linarith
      | succ m ihm =>
        intro h1 h2
        by_cases hmid : gap hK0 μ i ≤ (2 : ℝ) ^ (m + 1) * Δ₀
        · obtain ⟨r, hr, h1', h2'⟩ := ihm hmid h2
          exact ⟨r, Nat.lt_succ_of_lt hr, h1', h2'⟩
        · push_neg at hmid
          exact ⟨m, Nat.lt_succ_self m, hmid, h1⟩
    obtain ⟨r, hrR, h1, h2⟩ := hgen R (le_trans hle1 hR) hgt
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hrR, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩⟩
  calc ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i),
        gap hK0 μ i * ∑ t ∈ Finset.Ico K T,
          (if action S hK0 ω t = i ∧
            (counts S hK0 ω t i : ℝ) < 32 / (gap hK0 μ i) ^ 2 * gFun (psi * (T : ℝ) / ((t + 1 : ℕ) : ℝ))
          then (1 : ℝ) else 0)
      ≤ ∑ i ∈ (Finset.range R).biUnion shell,
          gap hK0 μ i * ∑ t ∈ Finset.Ico K T,
            (if action S hK0 ω t = i ∧
              (counts S hK0 ω t i : ℝ) < 32 / (gap hK0 μ i) ^ 2 * gFun (psi * (T : ℝ) / ((t + 1 : ℕ) : ℝ))
            then (1 : ℝ) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover_sub (fun i _ _ =>
          mul_nonneg (gap_nonneg hK0 μ i) (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
    _ = ∑ r ∈ Finset.range R, ∑ i ∈ shell r,
          gap hK0 μ i * ∑ t ∈ Finset.Ico K T,
            (if action S hK0 ω t = i ∧
              (counts S hK0 ω t i : ℝ) < 32 / (gap hK0 μ i) ^ 2 * gFun (psi * (T : ℝ) / ((t + 1 : ℕ) : ℝ))
            then (1 : ℝ) else 0) := Finset.sum_biUnion hdisj
    _ ≤ ∑ r ∈ Finset.range R, (2 : ℝ) ^ (r + 2) * Δ₀ *
          ((16 * (T : ℝ) / (4 : ℝ) ^ r) * gFun (2 * psi * (4 : ℝ) ^ r)) := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        let nr : Fin K → ℕ := fun i => ∑ t ∈ Finset.Ico K T,
          if action S hK0 ω t = i ∧
            (counts S hK0 ω t i : ℝ) < 32 / ((2 : ℝ) ^ (r + 1) * Δ₀) ^ 2 *
              gFun (psi * (T : ℝ) / ((t + 1 : ℕ) : ℝ))
          then 1 else 0
        have hshell_le : ∑ i ∈ shell r,
            gap hK0 μ i * ∑ t ∈ Finset.Ico K T,
              (if action S hK0 ω t = i ∧
                (counts S hK0 ω t i : ℝ) < 32 / (gap hK0 μ i) ^ 2 * gFun (psi * (T : ℝ) / ((t + 1 : ℕ) : ℝ))
              then (1 : ℝ) else 0) ≤
            (2 : ℝ) ^ (r + 2) * Δ₀ * ((∑ i ∈ shell r, nr i : ℕ) : ℝ) := by
          rw [Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hi_bounds := (Finset.mem_filter.mp hi).2
          have hcnt_le : (∑ t ∈ Finset.Ico K T,
              if action S hK0 ω t = i ∧
                (counts S hK0 ω t i : ℝ) < 32 / (gap hK0 μ i) ^ 2 * gFun (psi * (T : ℝ) / ((t + 1 : ℕ) : ℝ))
              then (1 : ℝ) else 0) ≤ (nr i : ℝ) := by
            simp only [nr, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
            refine Finset.sum_le_sum (fun t _ => ?_)
            split_ifs with h1 h2
            · exact le_refl 1
            · exfalso; apply h2
              refine ⟨h1.1, lt_of_lt_of_le h1.2 ?_⟩
              apply mul_le_mul_of_nonneg_right _ (le_of_lt (gFun_pos _))
              apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
              exact pow_le_pow_left₀ (by positivity) (le_of_lt hi_bounds.1) 2
            · norm_num
            · exact le_refl 0
          exact mul_le_mul hi_bounds.2 hcnt_le
            (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) (by positivity)
        exact le_trans hshell_le (mul_le_mul_of_nonneg_left
          (discrete_last_pull_shell_bound S hK hT ω r (shell r) nr (fun _ _ => rfl)) (by positivity))
    _ = 64 * Real.sqrt ((K : ℝ) * (T : ℝ)) *
          ∑ r ∈ Finset.range R, gFun (2 * psi * (4 : ℝ) ^ r) / (2 : ℝ) ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        have h4r : (4 : ℝ) ^ r = (2 : ℝ) ^ r * (2 : ℝ) ^ r := by rw [← mul_pow]; norm_num
        have h2r2 : (2 : ℝ) ^ (r + 2) = 4 * (2 : ℝ) ^ r := by ring
        rw [h2r2, h4r]
        have h2ne : (2 : ℝ) ^ r ≠ 0 := by positivity
        calc 4 * (2 : ℝ) ^ r * Δ₀ * (16 * (T : ℝ) / ((2 : ℝ) ^ r * (2 : ℝ) ^ r) * gFun (2 * psi * ((2 : ℝ) ^ r * (2 : ℝ) ^ r)))
            = 64 * ((T : ℝ) * Δ₀) * (gFun (2 * psi * ((2 : ℝ) ^ r * (2 : ℝ) ^ r)) / (2 : ℝ) ^ r) := by
              field_simp [h2ne]; ring
          _ = 64 * Real.sqrt ((K : ℝ) * (T : ℝ)) * (gFun (2 * psi * ((2 : ℝ) ^ r * (2 : ℝ) ^ r)) / (2 : ℝ) ^ r) := by
              rw [hTΔ]
    _ ≤ 64 * Real.sqrt ((K : ℝ) * (T : ℝ)) * 41 :=
        mul_le_mul_of_nonneg_left (sum_g_two_psi_four_pow_le R) (by positivity)
    _ = 2624 * Real.sqrt ((K : ℝ) * (T : ℝ)) := by ring

-- Helper 1b for Theorem 1(1): deterministic pathwise bound for shifted μ'.

private lemma minimax_path_bound {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (μ : Fin K → ℝ) (hgap : ∀ i : Fin K, gap (by omega) μ i ≤ 1)
    (iStar : Fin K)
    (ω : Tape K T) :
    let hK0 : 0 < K := by omega
    let hT1 : 1 ≤ T := by omega
    let μ' : Fin K → ℝ := fun i => μ i - maxMean hK0 μ
    let Δ₀ : ℝ := Real.sqrt ((K : ℝ) / (T : ℝ))
    pathRegret (hybridScore K T) hK0 μ' ω ≤
      (1 + 2 + 349 + 2624) * Real.sqrt ((K : ℝ) * (T : ℝ)) +
      2 * (T : ℝ) * (if Δ₀ < -optLowerBound K T hT1 iStar ω then -optLowerBound K T hT1 iStar ω else 0) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i),
        gap hK0 μ i * ∑ s ∈ Finset.Icc 1 T, if gap hK0 μ i / 4 < barEta μ' ω i s then (1 : ℝ) else 0 := by
  intro hK0 hT1 μ' Δ₀
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK0
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hΔ₀_pos : 0 < Δ₀ := Real.sqrt_pos.mpr (div_pos hKpos hTpos)
  have hgap' : ∀ i : Fin K, gap hK0 μ' i = gap hK0 μ i := fun i => gap_sub_const hK0 μ _ i
  have hμ'_eq : ∀ i : Fin K, μ' i = -gap hK0 μ i := fun i => by simp only [μ', gap]; ring
  set S := hybridScore K T
  set Ytrunc : ℝ := if Δ₀ < -optLowerBound K T hT1 iStar ω then -optLowerBound K T hT1 iStar ω else 0
  unfold pathRegret
  have hsplit_T : ∑ t : Fin T, gap hK0 μ' (action S hK0 ω t.1) =
      (∑ t ∈ Finset.range K, gap hK0 μ' (action S hK0 ω t)) +
      (∑ t ∈ Finset.Ico K T, gap hK0 μ' (action S hK0 ω t)) := by
    rw [Fin.sum_univ_eq_sum_range (fun t => gap hK0 μ' (action S hK0 ω t))]
    have hun : Finset.range T = Finset.range K ∪ Finset.Ico K T := by
      ext u; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range K) (Finset.Ico K T) :=
      Finset.disjoint_left.mpr (fun u h1 h2 => by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)
    rw [hun, Finset.sum_union hdisj]
  rw [hsplit_T]
  have hinit : ∑ t ∈ Finset.range K, gap hK0 μ' (action S hK0 ω t) ≤
      Real.sqrt ((K : ℝ) * (T : ℝ)) := by
    calc ∑ t ∈ Finset.range K, gap hK0 μ' (action S hK0 ω t)
        ≤ ∑ _t ∈ Finset.range K, (1 : ℝ) :=
          Finset.sum_le_sum (fun t _ => by rw [hgap']; exact hgap _)
      _ = (K : ℝ) := by simp
      _ ≤ Real.sqrt ((K : ℝ) * (T : ℝ)) := by
          conv_lhs => rw [← Real.sqrt_sq (le_of_lt hKpos)]
          exact Real.sqrt_le_sqrt (by nlinarith [show (K : ℝ) ≤ (T : ℝ) from Nat.cast_le.mpr hT])
  set D : ℝ := max Δ₀ (max 0 (-optLowerBound K T hT1 iStar ω))
  have h2D : 2 * D ≤ 2 * Δ₀ + 2 * Ytrunc := by
    simp only [D, Ytrunc]
    by_cases h : Δ₀ < -optLowerBound K T hT1 iStar ω
    · rw [if_pos h, max_eq_right (le_of_lt (lt_trans hΔ₀_pos h)), max_eq_right (le_of_lt h)]
      linarith
    · push_neg at h
      rw [if_neg (not_lt.mpr h)]
      have : max 0 (-optLowerBound K T hT1 iStar ω) ≤ Δ₀ := max_le (le_of_lt hΔ₀_pos) h
      rw [max_eq_left this]; linarith
  have hpost_split : ∑ t ∈ Finset.Ico K T, gap hK0 μ' (action S hK0 ω t) ≤
      2 * (T : ℝ) * Δ₀ + 2 * (T : ℝ) * Ytrunc +
      ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i),
        gap hK0 μ i * ∑ t ∈ Finset.Ico K T,
          if action S hK0 ω t = i ∧
            -(gap hK0 μ i / 2) < S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
          then (1 : ℝ) else 0 := by
    have hterm : ∀ t ∈ Finset.Ico K T, gap hK0 μ' (action S hK0 ω t) ≤
        2 * D + ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i),
          if action S hK0 ω t = i ∧
            -(gap hK0 μ i / 2) < S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
          then gap hK0 μ i else 0 := by
      intro t ht
      rw [hgap']
      set i := action S hK0 ω t
      by_cases hle : gap hK0 μ i ≤ 2 * D
      · have hnn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin K => 2 * Δ₀ < gap hK0 μ j),
            if i = j ∧ -(gap hK0 μ j / 2) < S.score j (t + 1) (counts S hK0 ω t j) (armObs ω j (counts S hK0 ω t j))
            then gap hK0 μ j else 0 :=
          Finset.sum_nonneg (fun j _ => by split_ifs; exact gap_nonneg hK0 μ j; exact le_refl 0)
        linarith
      · push_neg at hle
        have hi_gt : 2 * Δ₀ < gap hK0 μ i :=
          lt_of_le_of_lt (by linarith [le_max_left Δ₀ (max 0 (-optLowerBound K T hT1 iStar ω))]) hle
        have htIco := Finset.mem_Ico.mp ht
        have hsc_ge : S.score iStar (t + 1) (counts S hK0 ω t iStar) (armObs ω iStar (counts S hK0 ω t iStar)) ≤
            S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i)) :=
          action_ge S hK0 ω htIco.1 iStar
        have hopt_ge := optLowerBound_le_hybridScore hK0 iStar ω htIco.1 htIco.2
        have hnegD : -D ≤ optLowerBound K T hT1 iStar ω := by
          have : -optLowerBound K T hT1 iStar ω ≤ D :=
            le_trans (le_max_right 0 _) (le_max_right Δ₀ _)
          linarith
        have hsc_gt : -(gap hK0 μ i / 2) < S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i)) := by
          linarith
        have hi_mem : i ∈ Finset.univ.filter (fun j : Fin K => 2 * Δ₀ < gap hK0 μ j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_gt⟩
        have hsingle : gap hK0 μ i ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin K => 2 * Δ₀ < gap hK0 μ j),
            if i = j ∧ -(gap hK0 μ j / 2) < S.score j (t + 1) (counts S hK0 ω t j) (armObs ω j (counts S hK0 ω t j))
            then gap hK0 μ j else 0 := by
          have hle_sum := Finset.single_le_sum (f := fun j =>
            if i = j ∧ -(gap hK0 μ j / 2) < S.score j (t + 1) (counts S hK0 ω t j) (armObs ω j (counts S hK0 ω t j))
            then gap hK0 μ j else 0)
            (fun j _ => by dsimp only; split_ifs; exact gap_nonneg hK0 μ j; exact le_refl 0) hi_mem
          simpa [hsc_gt] using hle_sum
        have hDnn : 0 ≤ D := le_trans (le_of_lt hΔ₀_pos) (le_max_left _ _)
        linarith
    calc ∑ t ∈ Finset.Ico K T, gap hK0 μ' (action S hK0 ω t)
        ≤ ∑ t ∈ Finset.Ico K T, (2 * D + ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i),
            if action S hK0 ω t = i ∧
              -(gap hK0 μ i / 2) < S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
            then gap hK0 μ i else 0) := Finset.sum_le_sum hterm
      _ = ((Finset.Ico K T).card : ℝ) * (2 * D) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i),
            gap hK0 μ i * ∑ t ∈ Finset.Ico K T,
              if action S hK0 ω t = i ∧
                -(gap hK0 μ i / 2) < S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
              then (1 : ℝ) else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          split_ifs <;> ring
      _ ≤ (T : ℝ) * (2 * Δ₀ + 2 * Ytrunc) + _ := by
          apply add_le_add_right
          have hcard : ((Finset.Ico K T).card : ℝ) ≤ (T : ℝ) := by
            rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le T K
          have hDnn : 0 ≤ 2 * D := by linarith [le_max_left Δ₀ (max 0 (-optLowerBound K T hT1 iStar ω))]
          calc ((Finset.Ico K T).card : ℝ) * (2 * D)
              ≤ (T : ℝ) * (2 * D) := mul_le_mul_of_nonneg_right hcard hDnn
            _ ≤ (T : ℝ) * (2 * Δ₀ + 2 * Ytrunc) := mul_le_mul_of_nonneg_left h2D (le_of_lt hTpos)
      _ = 2 * (T : ℝ) * Δ₀ + 2 * (T : ℝ) * Ytrunc + _ := by ring
  have h2TΔ₀ : 2 * (T : ℝ) * Δ₀ = 2 * Real.sqrt ((K : ℝ) * (T : ℝ)) := by
    simp only [Δ₀, Real.sqrt_div (le_of_lt hKpos), Real.sqrt_mul (le_of_lt hKpos)]
    have hsqT : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt (le_of_lt hTpos)
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hTpos)]
    nlinarith [hsqT]
  have habc : ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i),
        gap hK0 μ i * ∑ t ∈ Finset.Ico K T,
          (if action S hK0 ω t = i ∧
            -(gap hK0 μ i / 2) < S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
          then (1 : ℝ) else 0) ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i),
        gap hK0 μ i * ∑ s ∈ Finset.Icc 1 T, if gap hK0 μ i / 4 < barEta μ' ω i s then (1 : ℝ) else 0) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i),
        gap hK0 μ i * ∑ s ∈ Finset.Icc 1 T,
          if (s : ℝ) * (gap hK0 μ i) ^ 2 < 32 * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)) then (1 : ℝ) else 0) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i),
        gap hK0 μ i * ∑ t ∈ Finset.Ico K T,
          if action S hK0 ω t = i ∧
            (counts S hK0 ω t i : ℝ) < 32 / (gap hK0 μ i) ^ 2 * gFun (psi * (T : ℝ) / ((t + 1 : ℕ) : ℝ))
          then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hΔi_pos : 0 < gap hK0 μ i := lt_trans (by linarith) (Finset.mem_filter.mp hi).2
    rw [← mul_add, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hΔi_pos)
    have hpt : ∑ t ∈ Finset.Ico K T,
        (if action S hK0 ω t = i ∧
          -(gap hK0 μ i / 2) < S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
        then (1 : ℝ) else 0) ≤
        (∑ t ∈ Finset.Ico K T, if action S hK0 ω t = i ∧ gap hK0 μ i / 4 < barEta μ' ω i (counts S hK0 ω t i) then (1 : ℝ) else 0) +
        (∑ t ∈ Finset.Ico K T, if action S hK0 ω t = i ∧
          (counts S hK0 ω t i : ℝ) * (gap hK0 μ i) ^ 2 < 32 * gFun (psi * (T : ℝ) / ((K * counts S hK0 ω t i : ℕ) : ℝ))
        then (1 : ℝ) else 0) +
        (∑ t ∈ Finset.Ico K T, if action S hK0 ω t = i ∧
          (counts S hK0 ω t i : ℝ) < 32 / (gap hK0 μ i) ^ 2 * gFun (psi * (T : ℝ) / ((t + 1 : ℕ) : ℝ))
        then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun t ht => ?_)
      by_cases hcond : action S hK0 ω t = i ∧
          -(gap hK0 μ i / 2) < S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
      · rw [if_pos hcond]
        set s := counts S hK0 ω t i
        have hs1 : 1 ≤ s := counts_pos_of_ge S hK0 ω (Finset.mem_Ico.mp ht).1 i
        have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
        have hsc : S.score i (t + 1) s (armObs ω i s) =
            -gap hK0 μ i + barEta μ' ω i s + Real.sqrt (2 / (s : ℝ) * fKT K T (t + 1) s) := by
          rw [hybridScoreVal_eq]; unfold barEta; rw [hμ'_eq i]; ring
        have hsum_gt : gap hK0 μ i / 2 < barEta μ' ω i s + Real.sqrt (2 / (s : ℝ) * fKT K T (t + 1) s) := by
          linarith [hcond.2, hsc]
        by_cases ha : gap hK0 μ i / 4 < barEta μ' ω i s
        · have h1 : (if action S hK0 ω t = i ∧ gap hK0 μ i / 4 < barEta μ' ω i s then (1 : ℝ) else 0) = 1 :=
            if_pos ⟨hcond.1, ha⟩
          have h2 : (0 : ℝ) ≤ if action S hK0 ω t = i ∧
              (s : ℝ) * (gap hK0 μ i) ^ 2 < 32 * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)) then 1 else 0 := by
            split_ifs <;> norm_num
          have h3 : (0 : ℝ) ≤ if action S hK0 ω t = i ∧
              (s : ℝ) < 32 / (gap hK0 μ i) ^ 2 * gFun (psi * (T : ℝ) / ((t + 1 : ℕ) : ℝ)) then 1 else 0 := by
            split_ifs <;> norm_num
          linarith
        · have hbon : gap hK0 μ i / 4 < Real.sqrt (2 / (s : ℝ) * fKT K T (t + 1) s) := by linarith
          have hsq : (gap hK0 μ i / 4) ^ 2 < 2 / (s : ℝ) * fKT K T (t + 1) s := by
            have h1 := pow_lt_pow_left₀ hbon (by positivity) (by norm_num : 2 ≠ 0)
            rwa [Real.sq_sqrt (mul_nonneg (by positivity) (le_of_lt (fKT_pos K T (t + 1) s)))] at h1
          rw [fKT_eq_max (Nat.succ_pos t) hK0 (by omega)] at hsq
          rcases max_choice (gFun (psi * (T : ℝ) / ((t + 1 : ℕ) : ℝ)))
              (gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) with hmax_c | hmax_b
          · rw [hmax_c] at hsq
            have hc : (s : ℝ) < 32 / (gap hK0 μ i) ^ 2 * gFun (psi * (T : ℝ) / ((t + 1 : ℕ) : ℝ)) := by
              have h1 : (gap hK0 μ i) ^ 2 / 16 < 2 / (s : ℝ) * gFun (psi * (T : ℝ) / ((t + 1 : ℕ) : ℝ)) := by
                nlinarith
              have h2 := mul_lt_mul_of_pos_left h1 hspos
              have h3 : (s : ℝ) * (2 / (s : ℝ) * gFun (psi * (T : ℝ) / ((t + 1 : ℕ) : ℝ))) =
                  2 * gFun (psi * (T : ℝ) / ((t + 1 : ℕ) : ℝ)) := by
                field_simp [ne_of_gt hspos]
              rw [h3] at h2
              rw [div_mul_eq_mul_div, lt_div_iff₀ (pow_pos hΔi_pos 2)]
              linarith
            have h3 : (if action S hK0 ω t = i ∧
                (s : ℝ) < 32 / (gap hK0 μ i) ^ 2 * gFun (psi * (T : ℝ) / ((t + 1 : ℕ) : ℝ)) then (1 : ℝ) else 0) = 1 :=
              if_pos ⟨hcond.1, hc⟩
            have h1 : (0 : ℝ) ≤ if action S hK0 ω t = i ∧ gap hK0 μ i / 4 < barEta μ' ω i s then 1 else 0 := by
              split_ifs <;> norm_num
            have h2 : (0 : ℝ) ≤ if action S hK0 ω t = i ∧
                (s : ℝ) * (gap hK0 μ i) ^ 2 < 32 * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)) then 1 else 0 := by
              split_ifs <;> norm_num
            linarith
          · rw [hmax_b] at hsq
            have hb : (s : ℝ) * (gap hK0 μ i) ^ 2 < 32 * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)) := by
              have h1 : (gap hK0 μ i) ^ 2 / 16 < 2 / (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)) := by
                nlinarith
              have h2 := mul_lt_mul_of_pos_left h1 hspos
              have h3 : (s : ℝ) * (2 / (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) =
                  2 * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)) := by
                field_simp [ne_of_gt hspos]
              rw [h3] at h2
              linarith
            have h2 : (if action S hK0 ω t = i ∧
                (s : ℝ) * (gap hK0 μ i) ^ 2 < 32 * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)) then (1 : ℝ) else 0) = 1 :=
              if_pos ⟨hcond.1, hb⟩
            have h1 : (0 : ℝ) ≤ if action S hK0 ω t = i ∧ gap hK0 μ i / 4 < barEta μ' ω i s then 1 else 0 := by
              split_ifs <;> norm_num
            have h3 : (0 : ℝ) ≤ if action S hK0 ω t = i ∧
                (s : ℝ) < 32 / (gap hK0 μ i) ^ 2 * gFun (psi * (T : ℝ) / ((t + 1 : ℕ) : ℝ)) then 1 else 0 := by
              split_ifs <;> norm_num
            linarith
      · rw [if_neg hcond]
        have h1 : (0 : ℝ) ≤ if action S hK0 ω t = i ∧ gap hK0 μ i / 4 < barEta μ' ω i (counts S hK0 ω t i) then 1 else 0 := by
          split_ifs <;> norm_num
        have h2 : (0 : ℝ) ≤ if action S hK0 ω t = i ∧
            (counts S hK0 ω t i : ℝ) * (gap hK0 μ i) ^ 2 < 32 * gFun (psi * (T : ℝ) / ((K * counts S hK0 ω t i : ℕ) : ℝ)) then 1 else 0 := by
          split_ifs <;> norm_num
        have h3 : (0 : ℝ) ≤ if action S hK0 ω t = i ∧
            (counts S hK0 ω t i : ℝ) < 32 / (gap hK0 μ i) ^ 2 * gFun (psi * (T : ℝ) / ((t + 1 : ℕ) : ℝ)) then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
    have hA_le : (∑ t ∈ Finset.Ico K T, if action S hK0 ω t = i ∧ gap hK0 μ i / 4 < barEta μ' ω i (counts S hK0 ω t i) then (1 : ℝ) else 0) ≤
        ∑ s ∈ Finset.Icc 1 T, if gap hK0 μ i / 4 < barEta μ' ω i s then (1 : ℝ) else 0 := by
      have hnat := sum_rounds_arm_le_sum_counts S hK0 ω i (fun s => gap hK0 μ i / 4 < barEta μ' ω i s)
      have hcast : ((∑ t ∈ Finset.Ico K T, if action S hK0 ω t = i ∧ gap hK0 μ i / 4 < barEta μ' ω i (counts S hK0 ω t i) then (1 : ℕ) else 0 : ℕ) : ℝ) ≤
          ((∑ s ∈ Finset.Icc 1 T, if gap hK0 μ i / 4 < barEta μ' ω i s then (1 : ℕ) else 0 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa using hcast
    have hB_le : (∑ t ∈ Finset.Ico K T, if action S hK0 ω t = i ∧
        (counts S hK0 ω t i : ℝ) * (gap hK0 μ i) ^ 2 < 32 * gFun (psi * (T : ℝ) / ((K * counts S hK0 ω t i : ℕ) : ℝ))
        then (1 : ℝ) else 0) ≤
        ∑ s ∈ Finset.Icc 1 T, if (s : ℝ) * (gap hK0 μ i) ^ 2 < 32 * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)) then (1 : ℝ) else 0 := by
      have hnat := sum_rounds_arm_le_sum_counts S hK0 ω i
        (fun s => (s : ℝ) * (gap hK0 μ i) ^ 2 < 32 * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)))
      have hcast : ((∑ t ∈ Finset.Ico K T, if action S hK0 ω t = i ∧
          (counts S hK0 ω t i : ℝ) * (gap hK0 μ i) ^ 2 < 32 * gFun (psi * (T : ℝ) / ((K * counts S hK0 ω t i : ℕ) : ℝ))
          then (1 : ℕ) else 0 : ℕ) : ℝ) ≤
          ((∑ s ∈ Finset.Icc 1 T, if (s : ℝ) * (gap hK0 μ i) ^ 2 < 32 * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))
          then (1 : ℕ) else 0 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      simpa using hcast
    linarith
  have hB_tot : ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i),
      gap hK0 μ i * ∑ s ∈ Finset.Icc 1 T,
        (if (s : ℝ) * (gap hK0 μ i) ^ 2 < 32 * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)) then (1 : ℝ) else 0) ≤
      349 * Real.sqrt ((K : ℝ) * (T : ℝ)) := by
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i),
          gap hK0 μ i * ∑ s ∈ Finset.Icc 1 T,
            (if (s : ℝ) * (gap hK0 μ i) ^ 2 < 32 * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)) then (1 : ℝ) else 0)
        ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i),
            349 * Real.sqrt ((T : ℝ) / (K : ℝ)) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hbd := count_bonus_bound hK hT (gap hK0 μ i) (Finset.mem_filter.mp hi).2
          have hcast : ((∑ s ∈ Finset.Icc 1 T, if (s : ℝ) * (gap hK0 μ i) ^ 2 <
              32 * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)) then (1 : ℕ) else 0 : ℕ) : ℝ) =
              ∑ s ∈ Finset.Icc 1 T, if (s : ℝ) * (gap hK0 μ i) ^ 2 <
                32 * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)) then (1 : ℝ) else 0 := by
            simp
          rw [hcast, mul_comm] at hbd
          exact hbd
      _ ≤ (K : ℝ) * (349 * Real.sqrt ((T : ℝ) / (K : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hle : (Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i)).card ≤ K := by
            have h1 := Finset.card_le_card (Finset.filter_subset (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i) Finset.univ)
            simpa using h1
          exact_mod_cast hle
      _ = 349 * Real.sqrt ((K : ℝ) * (T : ℝ)) := by
          have hsqK : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt (le_of_lt hKpos)
          have hne : Real.sqrt (K : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hKpos)
          rw [Real.sqrt_div (le_of_lt hTpos), Real.sqrt_mul (le_of_lt hKpos)]
          calc (K : ℝ) * (349 * (Real.sqrt (T : ℝ) / Real.sqrt (K : ℝ)))
              = 349 * ((Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ)) * (Real.sqrt (T : ℝ) / Real.sqrt (K : ℝ))) := by
                rw [hsqK]; ring
            _ = 349 * (Real.sqrt (K : ℝ) * Real.sqrt (T : ℝ)) := by
                field_simp [hne]
  have hC_tot := minimax_clock_shell_bound hK hT μ hgap ω
  linarith only [hinit, hpost_split, h2TΔ₀, habc, hB_tot, hC_tot]

-- Helper 2 for Theorem 1(1): lintegral of empirical-deviation sum <= 16 * sqrt(K * T).

private lemma minimax_subA_lintegral {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (μ : Fin K → ℝ) :
    let hK0 : 0 < K := by omega
    let μ' : Fin K → ℝ := fun i => μ i - maxMean hK0 μ
    let Δ₀ : ℝ := Real.sqrt ((K : ℝ) / (T : ℝ))
    ∫⁻ ω, ENNReal.ofReal
      (∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i),
        gap hK0 μ i * ∑ s ∈ Finset.Icc 1 T, if gap hK0 μ i / 4 < barEta μ' ω i s then (1 : ℝ) else 0)
      ∂(tapeMeasure K T μ') ≤
      ENNReal.ofReal (16 * Real.sqrt ((K : ℝ) * (T : ℝ))) := by
  intro hK0 μ' Δ₀
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK0
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hΔ₀_pos : 0 < Δ₀ := Real.sqrt_pos.mpr (div_pos hKpos hTpos)
  have hsubA_eq : ∀ ω : Tape K T,
      ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i),
        gap hK0 μ i * ∑ s ∈ Finset.Icc 1 T, if gap hK0 μ i / 4 < barEta μ' ω i s then (1 : ℝ) else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i),
        ENNReal.ofReal (gap hK0 μ i) *
          ∑ s ∈ Finset.Icc 1 T, {ω : Tape K T | gap hK0 μ i / 4 < barEta μ' ω i s}.indicator 1 ω := by
    intro ω
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (gap_nonneg hK0 μ i)
      (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ENNReal.ofReal_mul (gap_nonneg hK0 μ i),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split_ifs <;> norm_num)]
    congr 1
    refine Finset.sum_congr rfl (fun s _ => ?_)
    by_cases h : gap hK0 μ i / 4 < barEta μ' ω i s <;> simp [Set.indicator, h]
  simp_rw [hsubA_eq]
  have hmeas_ind : ∀ (i : Fin K) (s : ℕ),
      Measurable ({ω : Tape K T | gap hK0 μ i / 4 < barEta μ' ω i s}.indicator (1 : Tape K T → ENNReal)) := by
    intro i s
    have hm : Measurable (fun ω : Tape K T => barEta μ' ω i s) :=
      (measurable_tapeEmpMean i s).sub_const _
    exact measurable_const.indicator (measurableSet_lt measurable_const hm)
  rw [lintegral_finset_sum _ (fun i _ => measurable_const.mul (Finset.measurable_sum _ (fun s _ => hmeas_ind i s)))]
  have hterm_le : ∀ i ∈ Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i),
      ∫⁻ ω, ENNReal.ofReal (gap hK0 μ i) *
        ∑ s ∈ Finset.Icc 1 T, {ω : Tape K T | gap hK0 μ i / 4 < barEta μ' ω i s}.indicator 1 ω ∂(tapeMeasure K T μ') ≤
      ENNReal.ofReal (16 * Real.sqrt ((T : ℝ) / (K : ℝ))) := by
    intro i hi
    have hΔi_gt : 2 * Δ₀ < gap hK0 μ i := (Finset.mem_filter.mp hi).2
    have hΔi_pos : 0 < gap hK0 μ i := lt_trans (by linarith) hΔi_gt
    rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun s _ => hmeas_ind i s)),
      lintegral_finset_sum _ (fun s _ => hmeas_ind i s)]
    have hsum_le : ∑ s ∈ Finset.Icc 1 T,
        ∫⁻ ω, {ω : Tape K T | gap hK0 μ i / 4 < barEta μ' ω i s}.indicator 1 ω ∂(tapeMeasure K T μ') ≤
        ENNReal.ofReal (32 / (gap hK0 μ i) ^ 2) := by
      have hstep : ∀ s ∈ Finset.Icc 1 T,
          ∫⁻ ω, {ω : Tape K T | gap hK0 μ i / 4 < barEta μ' ω i s}.indicator 1 ω ∂(tapeMeasure K T μ') ≤
          ENNReal.ofReal (Real.exp (-((s : ℝ) * ((gap hK0 μ i) ^ 2 / 32)))) := by
        intro s hs
        have hsIcc := Finset.mem_Icc.mp hs
        have hm : Measurable (fun ω : Tape K T => barEta μ' ω i s) :=
          (measurable_tapeEmpMean i s).sub_const _
        rw [lintegral_indicator_one (measurableSet_lt measurable_const hm)]
        have hsub : {ω : Tape K T | gap hK0 μ i / 4 < barEta μ' ω i s} ⊆
            {ω : Tape K T | gap hK0 μ i / 4 ≤ barEta μ' ω i s} := fun _ h => le_of_lt (show gap hK0 μ i / 4 < barEta μ' _ i s from h)
        calc tapeMeasure K T μ' {ω | gap hK0 μ i / 4 < barEta μ' ω i s}
            ≤ tapeMeasure K T μ' {ω | gap hK0 μ i / 4 ≤ barEta μ' ω i s} := measure_mono hsub
          _ = ENNReal.ofReal ((tapeMeasure K T μ').real {ω | gap hK0 μ i / 4 ≤ barEta μ' ω i s}) := by
              rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          _ ≤ ENNReal.ofReal (Real.exp (-((s : ℝ) * (gap hK0 μ i / 4) ^ 2 / 2))) :=
              ENNReal.ofReal_le_ofReal (gaussian_mean_tail μ' i hsIcc.1 hsIcc.2 (by linarith))
          _ = ENNReal.ofReal (Real.exp (-((s : ℝ) * ((gap hK0 μ i) ^ 2 / 32)))) := by
              congr 2; ring
      calc ∑ s ∈ Finset.Icc 1 T, _
          ≤ ∑ s ∈ Finset.Icc 1 T, ENNReal.ofReal (Real.exp (-((s : ℝ) * ((gap hK0 μ i) ^ 2 / 32)))) :=
            Finset.sum_le_sum hstep
        _ = ENNReal.ofReal (∑ s ∈ Finset.Icc 1 T, Real.exp (-(s : ℝ) * ((gap hK0 μ i) ^ 2 / 32))) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_of_lt (Real.exp_pos _))]
            refine Finset.sum_congr rfl (fun s _ => ?_); congr 2; ring
        _ ≤ ENNReal.ofReal (1 / ((gap hK0 μ i) ^ 2 / 32)) :=
            ENNReal.ofReal_le_ofReal (sum_exp_neg_mul_le (by positivity) T)
        _ = ENNReal.ofReal (32 / (gap hK0 μ i) ^ 2) := by congr 1; ring
    calc ENNReal.ofReal (gap hK0 μ i) * ∑ s ∈ Finset.Icc 1 T, _
        ≤ ENNReal.ofReal (gap hK0 μ i) * ENNReal.ofReal (32 / (gap hK0 μ i) ^ 2) :=
          mul_le_mul_left' hsum_le _
      _ = ENNReal.ofReal (32 / gap hK0 μ i) := by
          rw [← ENNReal.ofReal_mul (le_of_lt hΔi_pos)]
          congr 1; field_simp [ne_of_gt hΔi_pos]
      _ ≤ ENNReal.ofReal (16 * Real.sqrt ((T : ℝ) / (K : ℝ))) := by
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ hΔi_pos]
          have hprod : Real.sqrt ((T : ℝ) / (K : ℝ)) * Δ₀ = 1 := by
            rw [show Δ₀ = Real.sqrt ((K : ℝ) / (T : ℝ)) from rfl, ← Real.sqrt_mul (by positivity)]
            have : (T : ℝ) / (K : ℝ) * ((K : ℝ) / (T : ℝ)) = 1 := by
              field_simp [ne_of_gt hKpos, ne_of_gt hTpos]
            rw [this, Real.sqrt_one]
          nlinarith [Real.sqrt_nonneg ((T : ℝ) / (K : ℝ))]
  calc ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i), _
      ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i),
          ENNReal.ofReal (16 * Real.sqrt ((T : ℝ) / (K : ℝ))) := Finset.sum_le_sum hterm_le
    _ = ENNReal.ofReal (((Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i)).card : ℝ) *
          (16 * Real.sqrt ((T : ℝ) / (K : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (16 * Real.sqrt ((K : ℝ) * (T : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        have hcardK : ((Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i)).card : ℝ) ≤ (K : ℝ) := by
          have h1 := Finset.card_le_card (Finset.filter_subset (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i) Finset.univ)
          have h2 : (Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i)).card ≤ K := by simpa using h1
          exact_mod_cast h2
        have hsq : (K : ℝ) * (16 * Real.sqrt ((T : ℝ) / (K : ℝ))) = 16 * Real.sqrt ((K : ℝ) * (T : ℝ)) := by
          rw [Real.sqrt_div (le_of_lt hTpos), Real.sqrt_mul (le_of_lt hKpos)]
          have hsqK : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt (le_of_lt hKpos)
          field_simp [ne_of_gt (Real.sqrt_pos.mpr hKpos)]
          nlinarith [hsqK]
        nlinarith [Real.sqrt_nonneg ((T : ℝ) / (K : ℝ))]

-- Main Theorem 1(1): Minimax Optimality (R_T(μ) <= 3120 * sqrt(K * T)).

theorem minimax_regret_bound {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (μ : Fin K → ℝ) (hgap : ∀ i : Fin K, gap (by omega) μ i ≤ 1) :
    regret (hybridScore K T) (by omega) μ ≤ 3120 * Real.sqrt ((K : ℝ) * (T : ℝ)) := by
  have hK0 : 0 < K := by omega
  have hT1 : 1 ≤ T := by omega
  let μ' : Fin K → ℝ := fun i => μ i - maxMean hK0 μ
  rw [← regret_hybrid_shift hK0 μ (maxMean hK0 μ)]
  obtain ⟨iStar, hiStar_gap⟩ := exists_optimal_arm hK0 μ
  have hiStar_opt : μ' iStar = 0 := by simp only [μ', gap] at hiStar_gap ⊢; linarith
  set Δ₀ : ℝ := Real.sqrt ((K : ℝ) / (T : ℝ))
  have hΔ₀_pos : 0 < Δ₀ := Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hK0) (Nat.cast_pos.mpr (by omega)))
  let Ytrunc : Tape K T → ℝ := fun ω =>
    if Δ₀ < -optLowerBound K T hT1 iStar ω then -optLowerBound K T hT1 iStar ω else 0
  let subA : Tape K T → ℝ := fun ω =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 * Δ₀ < gap hK0 μ i),
      gap hK0 μ i * ∑ s ∈ Finset.Icc 1 T, if gap hK0 μ i / 4 < barEta μ' ω i s then (1 : ℝ) else 0
  have hYtrunc_meas : Measurable (fun ω : Tape K T => ENNReal.ofReal (Ytrunc ω)) :=
    ENNReal.measurable_ofReal.comp (Measurable.ite
      (measurableSet_lt measurable_const (measurable_optLowerBound K T hT1 iStar).neg)
      (measurable_optLowerBound K T hT1 iStar).neg measurable_const)
  have hpt_ofReal : ∀ ω : Tape K T,
      ENNReal.ofReal (pathRegret (hybridScore K T) hK0 μ' ω) ≤
        ENNReal.ofReal ((1 + 2 + 349 + 2624) * Real.sqrt ((K : ℝ) * (T : ℝ))) +
        ENNReal.ofReal (2 * (T : ℝ)) * ENNReal.ofReal (Ytrunc ω) +
        ENNReal.ofReal (subA ω) := by
    intro ω
    have hYnn : 0 ≤ Ytrunc ω := by simp only [Ytrunc]; split_ifs with h <;> linarith
    have hAnn : 0 ≤ subA ω := Finset.sum_nonneg (fun i _ => mul_nonneg (gap_nonneg hK0 μ i)
      (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
    calc ENNReal.ofReal (pathRegret (hybridScore K T) hK0 μ' ω)
        ≤ ENNReal.ofReal ((1 + 2 + 349 + 2624) * Real.sqrt ((K : ℝ) * (T : ℝ)) +
            2 * (T : ℝ) * Ytrunc ω + subA ω) :=
          ENNReal.ofReal_le_ofReal (minimax_path_bound hK hT μ hgap iStar ω)
      _ = ENNReal.ofReal ((1 + 2 + 349 + 2624) * Real.sqrt ((K : ℝ) * (T : ℝ))) +
          ENNReal.ofReal (2 * (T : ℝ)) * ENNReal.ofReal (Ytrunc ω) +
          ENNReal.ofReal (subA ω) := by
          rw [ENNReal.ofReal_add (by positivity) hAnn,
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (p := 2 * (T : ℝ)) (by positivity)]
  have hY_bd := lintegral_truncated_neg_optLowerBound hK hT μ' iStar hiStar_opt
  have hsubA_bd := minimax_subA_lintegral hK hT μ
  have hlint_regret : ∫⁻ ω, ENNReal.ofReal (pathRegret (hybridScore K T) hK0 μ' ω) ∂(tapeMeasure K T μ') ≤
      ENNReal.ofReal (3120 * Real.sqrt ((K : ℝ) * (T : ℝ))) := by
    calc ∫⁻ ω, ENNReal.ofReal (pathRegret (hybridScore K T) hK0 μ' ω) ∂(tapeMeasure K T μ')
        ≤ ∫⁻ ω, (ENNReal.ofReal ((1 + 2 + 349 + 2624) * Real.sqrt ((K : ℝ) * (T : ℝ))) +
            ENNReal.ofReal (2 * (T : ℝ)) * ENNReal.ofReal (Ytrunc ω) +
            ENNReal.ofReal (subA ω)) ∂(tapeMeasure K T μ') := lintegral_mono hpt_ofReal
      _ = ENNReal.ofReal ((1 + 2 + 349 + 2624) * Real.sqrt ((K : ℝ) * (T : ℝ))) +
          ENNReal.ofReal (2 * (T : ℝ)) * ∫⁻ ω, ENNReal.ofReal (Ytrunc ω) ∂(tapeMeasure K T μ') +
          ∫⁻ ω, ENNReal.ofReal (subA ω) ∂(tapeMeasure K T μ') := by
          rw [lintegral_add_left (measurable_const.add (measurable_const.mul hYtrunc_meas)),
            lintegral_add_left measurable_const, lintegral_const,
            show tapeMeasure K T μ' Set.univ = 1 from measure_univ, mul_one,
            lintegral_const_mul _ hYtrunc_meas]
      _ ≤ ENNReal.ofReal ((1 + 2 + 349 + 2624) * Real.sqrt ((K : ℝ) * (T : ℝ))) +
          ENNReal.ofReal (128 * Real.sqrt ((K : ℝ) * (T : ℝ))) +
          ENNReal.ofReal (16 * Real.sqrt ((K : ℝ) * (T : ℝ))) :=
          add_le_add (add_le_add_left hY_bd _) hsubA_bd
      _ = ENNReal.ofReal (3120 * Real.sqrt ((K : ℝ) * (T : ℝ))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hint := integrable_pathRegret (hybridScore K T) hK0 μ'
  have hnn : 0 ≤ᵐ[tapeMeasure K T μ'] pathRegret (hybridScore K T) hK0 μ' :=
    Filter.Eventually.of_forall (fun ω => Finset.sum_nonneg (fun _ _ => gap_nonneg hK0 μ' _))
  unfold regret
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact hlint_regret

theorem worstCaseRegret_bound {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T) :
    worstCaseRegret (hybridScore K T) (by omega) ≤ 3120 * Real.sqrt ((K : ℝ) * (T : ℝ)) := by
  unfold worstCaseRegret
  apply csSup_le
  · refine ⟨regret (hybridScore K T) (by omega) (fun _ => 0), fun _ => 0, ?_, rfl⟩
    intro i
    have h0 : gap (by omega : 0 < K) (fun _ => (0 : ℝ)) i = 0 := by
      simp [gap, maxMean]
    linarith
  · rintro r ⟨μ, hgap, rfl⟩
    exact minimax_regret_bound hK hT μ hgap

end Stage4_Minimax

-- Stage5_SubUCB
section Stage5_SubUCB

open MeasureTheory ProbabilityTheory Real Finset

-- Universal constants for Theorem 1(2) (Uniform Finite-Time Sub-UCB).

def subCg : ℝ := 20
def subCB : ℝ := 512
def subM0 : ℝ := 2672669
def subC2 : ℝ := 1100000000

-- Global maximum index and nested stopping times (0-indexed rounds t in [K, T), value T = never triggered).

noncomputable def maxIdx {K T : ℕ} (hK : 0 < K) (ω : Tape K T) (t : ℕ) : ℝ :=
  (hybridScore K T).score (action (hybridScore K T) hK ω t) (t + 1)
    (counts (hybridScore K T) hK ω t (action (hybridScore K T) hK ω t))
    (armObs ω (action (hybridScore K T) hK ω t)
      (counts (hybridScore K T) hK ω t (action (hybridScore K T) hK ω t)))

lemma score_le_maxIdx {K T : ℕ} (hK : 0 < K) (ω : Tape K T) {t : ℕ} (ht : K ≤ t) (j : Fin K) :
    (hybridScore K T).score j (t + 1)
      (counts (hybridScore K T) hK ω t j)
      (armObs ω j (counts (hybridScore K T) hK ω t j)) ≤ maxIdx hK ω t :=
  action_ge (hybridScore K T) hK ω ht j

lemma measurable_maxIdx {K T : ℕ} (hK : 0 < K) (t : ℕ) :
    Measurable (fun ω : Tape K T => maxIdx hK ω t) := by
  unfold maxIdx
  have hact := measurable_action (hybridScore K T) hK t
  have hcnt := measurable_counts (hybridScore K T) hK t
  refine measurable_eval_countable
    (fun (p : Fin K × (Fin K → ℕ)) (ω : Tape K T) =>
      (hybridScore K T).score p.1 (t + 1) (p.2 p.1) (armObs ω p.1 (p.2 p.1)))
    (fun p => ((hybridScore K T).measurable_score p.1 (t + 1) (p.2 p.1)).comp
      (measurable_armObs p.1 (p.2 p.1)))
    (fun ω => (action (hybridScore K T) hK ω t, counts (hybridScore K T) hK ω t))
    (hact.prodMk hcnt)

noncomputable def sigmaStop {K T : ℕ} (hK : 0 < K) (Δ₀ : ℝ) (q : ℕ) (ω : Tape K T) : ℕ :=
  let F := (Finset.Ico K T).filter (fun t => maxIdx hK ω t < -((2 : ℝ) ^ (q + 1) * Δ₀))
  if h : F.Nonempty then F.min' h else T

lemma sigmaStop_le_T {K T : ℕ} (hK : 0 < K) (Δ₀ : ℝ) (q : ℕ) (ω : Tape K T) :
    sigmaStop hK Δ₀ q ω ≤ T := by
  unfold sigmaStop
  dsimp only
  split_ifs with h
  · exact le_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).2
  · exact le_refl T

lemma sigmaStop_lt_T_iff {K T : ℕ} (hK : 0 < K) (Δ₀ : ℝ) (q : ℕ) (ω : Tape K T) :
    sigmaStop hK Δ₀ q ω < T ↔
      ∃ t ∈ Finset.Ico K T, maxIdx hK ω t < -((2 : ℝ) ^ (q + 1) * Δ₀) := by
  unfold sigmaStop
  dsimp only
  split_ifs with h
  · constructor
    · intro _
      have hm := Finset.mem_filter.mp (Finset.min'_mem _ h)
      exact ⟨_, hm.1, hm.2⟩
    · intro _
      exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).2
  · constructor
    · intro hlt; exact absurd hlt (lt_irrefl T)
    · rintro ⟨t, ht, hmax⟩
      exact absurd ⟨t, Finset.mem_filter.mpr ⟨ht, hmax⟩⟩ h

lemma measurableSet_sigmaStop_lt {K T : ℕ} (hK : 0 < K) (Δ₀ : ℝ) (q : ℕ) :
    MeasurableSet {ω : Tape K T | sigmaStop hK Δ₀ q ω < T} := by
  have heq : {ω : Tape K T | sigmaStop hK Δ₀ q ω < T} =
      ⋃ t ∈ Finset.Ico K T, {ω : Tape K T | maxIdx hK ω t < -((2 : ℝ) ^ (q + 1) * Δ₀)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, sigmaStop_lt_T_iff, exists_prop]
  rw [heq]
  exact Finset.measurableSet_biUnion _ (fun t _ =>
    measurableSet_lt (measurable_maxIdx hK t) measurable_const)

lemma sigmaStop_ge_K_of_lt {K T : ℕ} (hK : 0 < K) (Δ₀ : ℝ) (q : ℕ) (ω : Tape K T)
    (hlt : sigmaStop hK Δ₀ q ω < T) : K ≤ sigmaStop hK Δ₀ q ω := by
  unfold sigmaStop at hlt ⊢
  dsimp only at hlt ⊢
  split_ifs at hlt ⊢ with h
  · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).1
  · exact absurd hlt (lt_irrefl T)

lemma maxIdx_lt_at_sigmaStop {K T : ℕ} (hK : 0 < K) (Δ₀ : ℝ) (q : ℕ) (ω : Tape K T)
    (hlt : sigmaStop hK Δ₀ q ω < T) :
    maxIdx hK ω (sigmaStop hK Δ₀ q ω) < -((2 : ℝ) ^ (q + 1) * Δ₀) := by
  unfold sigmaStop at hlt ⊢
  dsimp only at hlt ⊢
  split_ifs at hlt ⊢ with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · exact absurd hlt (lt_irrefl T)

lemma maxIdx_ge_before_sigmaStop {K T : ℕ} (hK : 0 < K) (Δ₀ : ℝ) (q : ℕ) (ω : Tape K T)
    {u : ℕ} (huK : K ≤ u) (hu : u < sigmaStop hK Δ₀ q ω) :
    -((2 : ℝ) ^ (q + 1) * Δ₀) ≤ maxIdx hK ω u := by
  by_contra hlt
  push_neg at hlt
  have huT : u < T := lt_of_lt_of_le hu (sigmaStop_le_T hK Δ₀ q ω)
  have hu_mem : u ∈ (Finset.Ico K T).filter (fun t => maxIdx hK ω t < -((2 : ℝ) ^ (q + 1) * Δ₀)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨huK, huT⟩, hlt⟩
  have hne : ((Finset.Ico K T).filter (fun t => maxIdx hK ω t < -((2 : ℝ) ^ (q + 1) * Δ₀))).Nonempty :=
    ⟨u, hu_mem⟩
  have hle : sigmaStop hK Δ₀ q ω ≤ u := by
    unfold sigmaStop; dsimp only; rw [dif_pos hne]
    exact Finset.min'_le _ u hu_mem
  omega

lemma sigmaStop_mono {K T : ℕ} (hK : 0 < K) {Δ₀ : ℝ} (hΔ : 0 ≤ Δ₀)
    {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) (ω : Tape K T) :
    sigmaStop hK Δ₀ q₁ ω ≤ sigmaStop hK Δ₀ q₂ ω := by
  by_cases h2 : sigmaStop hK Δ₀ q₂ ω < T
  · have hK2 : K ≤ sigmaStop hK Δ₀ q₂ ω := sigmaStop_ge_K_of_lt hK Δ₀ q₂ ω h2
    have hlt2 := maxIdx_lt_at_sigmaStop hK Δ₀ q₂ ω h2
    have hpow : (2 : ℝ) ^ (q₁ + 1) * Δ₀ ≤ (2 : ℝ) ^ (q₂ + 1) * Δ₀ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hΔ
    have hlt1 : maxIdx hK ω (sigmaStop hK Δ₀ q₂ ω) < -((2 : ℝ) ^ (q₁ + 1) * Δ₀) := by linarith
    have hmem : sigmaStop hK Δ₀ q₂ ω ∈
        (Finset.Ico K T).filter (fun t => maxIdx hK ω t < -((2 : ℝ) ^ (q₁ + 1) * Δ₀)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hK2, h2⟩, hlt1⟩
    unfold sigmaStop; dsimp only; rw [dif_pos ⟨_, hmem⟩]
    exact Finset.min'_le _ _ hmem
  · push_neg at h2
    exact le_trans (sigmaStop_le_T hK Δ₀ q₁ ω) h2

-- Level sets G_q, M_q, B_q and shells S_q.

noncomputable def shellSub {K : ℕ} (hK : 0 < K) (μ : Fin K → ℝ) (Δ₀ : ℝ) (q : ℕ) : Finset (Fin K) :=
  Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ (q + 2) * Δ₀ < gap hK μ i ∧ gap hK μ i ≤ (2 : ℝ) ^ (q + 3) * Δ₀)

noncomputable def groupG {K : ℕ} (hK : 0 < K) (μ : Fin K → ℝ) (Δ₀ : ℝ) (q : ℕ) : Finset (Fin K) :=
  Finset.univ.filter (fun i : Fin K => gap hK μ i ≤ (2 : ℝ) ^ q * Δ₀)

noncomputable def groupM {K : ℕ} (hK : 0 < K) (μ : Fin K → ℝ) (Δ₀ : ℝ) (q : ℕ) : Finset (Fin K) :=
  Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ q * Δ₀ < gap hK μ i ∧ gap hK μ i ≤ (2 : ℝ) ^ (q + 2) * Δ₀)

noncomputable def groupB {K : ℕ} (hK : 0 < K) (μ : Fin K → ℝ) (Δ₀ : ℝ) (q : ℕ) : Finset (Fin K) :=
  Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ (q + 2) * Δ₀ < gap hK μ i)

noncomputable def countA {K : ℕ} (hK : 0 < K) (μ : Fin K → ℝ) (Δ₀ : ℝ) (q : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ q * Δ₀ < gap hK μ i)).card

noncomputable def sumD {K : ℕ} (hK : 0 < K) (μ : Fin K → ℝ) (Δ₀ : ℝ) (q : ℕ) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ q * Δ₀ < gap hK μ i),
    1 / (gap hK μ i) ^ 2) + 1 / ((2 : ℝ) ^ q * Δ₀) ^ 2

noncomputable def setPullSum {K T : ℕ} (hK : 0 < K) (U : Finset (Fin K)) (t : ℕ) (ω : Tape K T) : ℝ :=
  ∑ j ∈ U, (counts (hybridScore K T) hK ω t j : ℝ)

lemma setPullSum_partition {K T : ℕ} (hK : 0 < K) (μ : Fin K → ℝ) (Δ₀ : ℝ) (q t : ℕ) (ω : Tape K T) :
    setPullSum hK (groupG hK μ Δ₀ q) t ω + setPullSum hK (groupM hK μ Δ₀ q) t ω +
      setPullSum hK (groupB hK μ Δ₀ q) t ω = (t : ℝ) := by
  have h12 : Disjoint (groupG hK μ Δ₀ q) (groupM hK μ Δ₀ q) :=
    Finset.disjoint_left.mpr (fun i h1 h2 => by
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2.1
      linarith)
  have h123 : Disjoint (groupG hK μ Δ₀ q ∪ groupM hK μ Δ₀ q) (groupB hK μ Δ₀ q) :=
    Finset.disjoint_left.mpr (fun i h12 h3 => by
      have c := (Finset.mem_filter.mp h3).2
      have hpow : (2 : ℝ) ^ q * Δ₀ ≤ (2 : ℝ) ^ (q + 2) * Δ₀ ∨ (2 : ℝ) ^ (q + 2) * Δ₀ < (2 : ℝ) ^ q * Δ₀ :=
        le_or_gt _ _
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have a := (Finset.mem_filter.mp h1).2
        have hgap_nn := gap_nonneg hK μ i
        have hΔnn : 0 ≤ Δ₀ ∨ Δ₀ < 0 := le_or_gt 0 Δ₀
        rcases hΔnn with hd | hd
        · have : (2 : ℝ) ^ q * Δ₀ ≤ (2 : ℝ) ^ (q + 2) * Δ₀ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hd
          linarith
        · have : (2 : ℝ) ^ q * Δ₀ < 0 := mul_neg_of_pos_of_neg (by positivity) hd
          linarith
      · have b := (Finset.mem_filter.mp h2).2.2
        linarith)
  have hun : groupG hK μ Δ₀ q ∪ groupM hK μ Δ₀ q ∪ groupB hK μ Δ₀ q = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, groupG, groupM, groupB, Finset.mem_filter, true_and]
    by_cases h1 : gap hK μ i ≤ (2 : ℝ) ^ q * Δ₀
    · left; left; exact h1
    · push_neg at h1
      by_cases h2 : gap hK μ i ≤ (2 : ℝ) ^ (q + 2) * Δ₀
      · left; right; exact ⟨h1, h2⟩
      · right; exact lt_of_not_ge h2
  unfold setPullSum
  rw [← Finset.sum_union h12, ← Finset.sum_union h123, hun, ← Nat.cast_sum, sum_counts]

-- Lemma 5.1: Existence and properties of the deterministic clock budget B_q*.

structure BudgetData (T : ℕ) (A : ℕ) (D Δ₀ W : ℝ) (q : ℕ) where
  B : ℝ
  hB_eq : B = (A : ℝ) + subCB * D * gFun (psi * (T : ℝ) / (2 * B))
  hB_ge_one : 1 ≤ B
  hB_le_hi : B ≤ (T : ℝ) / (29 * (2 : ℝ) ^ q)
  hB_le_W : B ≤ (1 + 9 * subCB * subCg) * W / ((2 : ℝ) ^ q * Δ₀)
  hA_le_gap : (A : ℝ) ≤ W / ((2 : ℝ) ^ q * Δ₀)
  hA_le_sqrt : (A : ℝ) ≤ W / (2 * Real.sqrt (Real.log (T : ℝ)))
  hD_le : D ≤ 9 * W / ((2 : ℝ) ^ q * Δ₀ * Real.log (T : ℝ))
  hLtilde_ge : 2 + (q : ℝ) * Real.log 2 ≤ gFun (psi * (T : ℝ) / (29 * B))
  hL_le_two_Ltilde : gFun (psi * (T : ℝ) / (2 * B)) ≤ 2 * gFun (psi * (T : ℝ) / (29 * B))

private lemma exists_budget_root {T : ℕ} (hTpos : (0 : ℝ) < T) {Aq Dq Bhi : ℝ}
    (hBhi_ge1 : 1 ≤ Bhi) (hF1 : 1 - (Aq + subCB * Dq * gFun (psi * (T : ℝ) / (2 * 1))) ≤ 0)
    (hFhi : 0 ≤ Bhi - (Aq + subCB * Dq * gFun (psi * (T : ℝ) / (2 * Bhi)))) :
    ∃ B ∈ Set.Icc (1 : ℝ) Bhi, B = Aq + subCB * Dq * gFun (psi * (T : ℝ) / (2 * B)) := by
  let F : ℝ → ℝ := fun B => B - (Aq + subCB * Dq * gFun (psi * (T : ℝ) / (2 * B)))
  have hF_cont : ContinuousOn F (Set.Icc 1 Bhi) := by
    have hdiv : ContinuousOn (fun B : ℝ => psi * (T : ℝ) / (2 * B)) (Set.Icc 1 Bhi) :=
      continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        (fun B hB => ne_of_gt (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) hB.1)))
    have hmaps : Set.MapsTo (fun B : ℝ => psi * (T : ℝ) / (2 * B)) (Set.Icc 1 Bhi) (Set.Ioi 0) :=
      fun B hB => div_pos (mul_pos psi_pos hTpos) (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) hB.1))
    have hg_cont : ContinuousOn (fun B : ℝ => gFun (psi * (T : ℝ) / (2 * B))) (Set.Icc 1 Bhi) :=
      gFun_continuousOn.comp hdiv hmaps
    exact continuousOn_id.sub (continuousOn_const.add (continuousOn_const.mul hg_cont))
  obtain ⟨B, hB_mem, hFB⟩ := intermediate_value_Icc hBhi_ge1 hF_cont ⟨hF1, hFhi⟩
  exact ⟨B, hB_mem, by dsimp only [F] at hFB; linarith only [hFB]⟩

lemma exists_budget {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (μ : Fin K → ℝ) {r0 qMax q : ℕ}
    (hr0_le : r0 ≤ q) (hq_le : q ≤ qMax)
    (hWpos : 0 < subUCBWeight (by omega) T μ)
    (hr0_ne : (shellSub (by omega) μ (subM0 * subUCBWeight (by omega) T μ / (T : ℝ)) r0).Nonempty)
    (hqMax_ne : (shellSub (by omega) μ (subM0 * subUCBWeight (by omega) T μ / (T : ℝ)) qMax).Nonempty) :
    Nonempty (BudgetData T
      (countA (by omega) μ (subM0 * subUCBWeight (by omega) T μ / (T : ℝ)) q)
      (sumD (by omega) μ (subM0 * subUCBWeight (by omega) T μ / (T : ℝ)) q)
      (subM0 * subUCBWeight (by omega) T μ / (T : ℝ))
      (subUCBWeight (by omega) T μ) q) := by
  have hK0 : 0 < K := by omega
  have hT2 : 2 ≤ T := by omega
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  set W : ℝ := subUCBWeight hK0 T μ
  set Δ₀ : ℝ := subM0 * W / (T : ℝ)
  have hM0_pos : (0 : ℝ) < subM0 := by unfold subM0; norm_num
  have hΔ₀_pos : 0 < Δ₀ := by positivity
  have h2qΔ_pos : 0 < (2 : ℝ) ^ q * Δ₀ := by positivity
  set Aq := countA hK0 μ Δ₀ q
  set Dq := sumD hK0 μ Δ₀ q
  -- (1) Bounds on Aq and Dq
  have hA_le_gap : (Aq : ℝ) ≤ W / ((2 : ℝ) ^ q * Δ₀) := by
    have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ q * Δ₀ < gap hK0 μ i), (1 : ℝ) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ i),
          (gap hK0 μ i + Real.log (T : ℝ) / gap hK0 μ i) / ((2 : ℝ) ^ q * Δ₀) := by
      have hsub : Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ q * Δ₀ < gap hK0 μ i) ⊆
          Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ i) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_trans h2qΔ_pos (Finset.mem_filter.mp hi).2⟩
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ q * Δ₀ < gap hK0 μ i), (1 : ℝ)
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ q * Δ₀ < gap hK0 μ i),
              (gap hK0 μ i + Real.log (T : ℝ) / gap hK0 μ i) / ((2 : ℝ) ^ q * Δ₀) := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hgi : (2 : ℝ) ^ q * Δ₀ < gap hK0 μ i := (Finset.mem_filter.mp hi).2
            have hgi_pos : 0 < gap hK0 μ i := lt_trans h2qΔ_pos hgi
            rw [le_div_iff₀ h2qΔ_pos]
            have : 0 ≤ Real.log (T : ℝ) / gap hK0 μ i := div_nonneg (le_of_lt hlogT_pos) (le_of_lt hgi_pos)
            linarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => by
            have hgi_pos : 0 < gap hK0 μ i := (Finset.mem_filter.mp hi).2
            exact div_nonneg (add_nonneg (le_of_lt hgi_pos) (div_nonneg (le_of_lt hlogT_pos) (le_of_lt hgi_pos)))
              (le_of_lt h2qΔ_pos))
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div] at hsum
    exact hsum
  have hA_le_sqrt : (Aq : ℝ) ≤ W / (2 * Real.sqrt (Real.log (T : ℝ))) := by
    have hden_pos : 0 < 2 * Real.sqrt (Real.log (T : ℝ)) := by positivity
    have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ q * Δ₀ < gap hK0 μ i), (1 : ℝ) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ i),
          (gap hK0 μ i + Real.log (T : ℝ) / gap hK0 μ i) / (2 * Real.sqrt (Real.log (T : ℝ))) := by
      have hsub : Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ q * Δ₀ < gap hK0 μ i) ⊆
          Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ i) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_trans h2qΔ_pos (Finset.mem_filter.mp hi).2⟩
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ q * Δ₀ < gap hK0 μ i), (1 : ℝ)
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ q * Δ₀ < gap hK0 μ i),
              (gap hK0 μ i + Real.log (T : ℝ) / gap hK0 μ i) / (2 * Real.sqrt (Real.log (T : ℝ))) := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hgi_pos : 0 < gap hK0 μ i := lt_trans h2qΔ_pos (Finset.mem_filter.mp hi).2
            rw [le_div_iff₀ hden_pos, one_mul]
            have hsq : 0 ≤ (gap hK0 μ i - Real.sqrt (Real.log (T : ℝ))) ^ 2 := sq_nonneg _
            have hsqL : Real.sqrt (Real.log (T : ℝ)) ^ 2 = Real.log (T : ℝ) := Real.sq_sqrt (le_of_lt hlogT_pos)
            have h1 : 2 * Real.sqrt (Real.log (T : ℝ)) * gap hK0 μ i ≤ gap hK0 μ i ^ 2 + Real.log (T : ℝ) := by
              nlinarith [hsq, hsqL]
            have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hgi_pos)
            have hlhs : 2 * Real.sqrt (Real.log (T : ℝ)) * gap hK0 μ i / gap hK0 μ i =
                2 * Real.sqrt (Real.log (T : ℝ)) := by field_simp [ne_of_gt hgi_pos]
            have hrhs : (gap hK0 μ i ^ 2 + Real.log (T : ℝ)) / gap hK0 μ i =
                gap hK0 μ i + Real.log (T : ℝ) / gap hK0 μ i := by field_simp [ne_of_gt hgi_pos]
            linarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => by
            have hgi_pos : 0 < gap hK0 μ i := (Finset.mem_filter.mp hi).2
            exact div_nonneg (add_nonneg (le_of_lt hgi_pos) (div_nonneg (le_of_lt hlogT_pos) (le_of_lt hgi_pos)))
              (le_of_lt hden_pos))
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div] at hsum
    exact hsum
  have hD_le : Dq ≤ 9 * W / ((2 : ℝ) ^ q * Δ₀ * Real.log (T : ℝ)) := by
    have hpart1 : ∑ i ∈ Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ q * Δ₀ < gap hK0 μ i),
        1 / (gap hK0 μ i) ^ 2 ≤ W / ((2 : ℝ) ^ q * Δ₀ * Real.log (T : ℝ)) := by
      have hsub : Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ q * Δ₀ < gap hK0 μ i) ⊆
          Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ i) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_trans h2qΔ_pos (Finset.mem_filter.mp hi).2⟩
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ q * Δ₀ < gap hK0 μ i), 1 / (gap hK0 μ i) ^ 2
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ q * Δ₀ < gap hK0 μ i),
              (gap hK0 μ i + Real.log (T : ℝ) / gap hK0 μ i) / ((2 : ℝ) ^ q * Δ₀ * Real.log (T : ℝ)) := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hgi : (2 : ℝ) ^ q * Δ₀ < gap hK0 μ i := (Finset.mem_filter.mp hi).2
            have hgi_pos : 0 < gap hK0 μ i := lt_trans h2qΔ_pos hgi
            rw [div_le_div_iff₀ (pow_pos hgi_pos 2) (mul_pos h2qΔ_pos hlogT_pos)]
            have hcancel : (Real.log (T : ℝ) / gap hK0 μ i) * (gap hK0 μ i) ^ 2 = Real.log (T : ℝ) * gap hK0 μ i := by
              field_simp [ne_of_gt hgi_pos]
            nlinarith [sq_nonneg (gap hK0 μ i), hcancel]
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ i),
              (gap hK0 μ i + Real.log (T : ℝ) / gap hK0 μ i) / ((2 : ℝ) ^ q * Δ₀ * Real.log (T : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => by
              have hgi_pos : 0 < gap hK0 μ i := (Finset.mem_filter.mp hi).2
              exact div_nonneg (add_nonneg (le_of_lt hgi_pos) (div_nonneg (le_of_lt hlogT_pos) (le_of_lt hgi_pos)))
                (le_of_lt (mul_pos h2qΔ_pos hlogT_pos)))
        _ = W / ((2 : ℝ) ^ q * Δ₀ * Real.log (T : ℝ)) := by rw [← Finset.sum_div]; rfl
    have hpart2 : 1 / ((2 : ℝ) ^ q * Δ₀) ^ 2 ≤ 8 * W / ((2 : ℝ) ^ q * Δ₀ * Real.log (T : ℝ)) := by
      obtain ⟨jstar, hjstar⟩ := hr0_ne
      have hj_bounds := (Finset.mem_filter.mp hjstar).2
      have hj_pos : 0 < gap hK0 μ jstar := lt_trans (by positivity) hj_bounds.1
      have hj_le : gap hK0 μ jstar ≤ 8 * ((2 : ℝ) ^ q * Δ₀) := by
        have hpow : (2 : ℝ) ^ (r0 + 3) ≤ 8 * (2 : ℝ) ^ q := by
          calc (2 : ℝ) ^ (r0 + 3) = 8 * (2 : ℝ) ^ r0 := by ring
            _ ≤ 8 * (2 : ℝ) ^ q := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hr0_le) (by norm_num)
        nlinarith [hj_bounds.2]
      have hW_ge : Real.log (T : ℝ) / gap hK0 μ jstar ≤ W := by
        have hj_mem : jstar ∈ Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ jstar, hj_pos⟩
        have hle := Finset.single_le_sum (f := fun i => gap hK0 μ i + Real.log (T : ℝ) / gap hK0 μ i)
          (fun i hi => by
            have hg := (Finset.mem_filter.mp hi).2
            exact add_nonneg (le_of_lt hg) (div_nonneg (le_of_lt hlogT_pos) (le_of_lt hg))) hj_mem
        have hle' : gap hK0 μ jstar + Real.log (T : ℝ) / gap hK0 μ jstar ≤ W := hle
        linarith
      have hW_ge2 : Real.log (T : ℝ) / (8 * ((2 : ℝ) ^ q * Δ₀)) ≤ W :=
        le_trans (div_le_div_of_nonneg_left (le_of_lt hlogT_pos) hj_pos hj_le) hW_ge
      rw [div_le_div_iff₀ (pow_pos h2qΔ_pos 2) (mul_pos h2qΔ_pos hlogT_pos)]
      have hmul := (div_le_iff₀ (show 0 < 8 * ((2 : ℝ) ^ q * Δ₀) by positivity)).mp hW_ge2
      nlinarith [h2qΔ_pos]
    simp only [Dq, sumD]
    have hring : W / ((2 : ℝ) ^ q * Δ₀ * Real.log (T : ℝ)) + 8 * W / ((2 : ℝ) ^ q * Δ₀ * Real.log (T : ℝ)) =
        9 * W / ((2 : ℝ) ^ q * Δ₀ * Real.log (T : ℝ)) := by ring
    linarith
  -- (2) Aq >= 1, so B_hi = T / (29 * 2^q) >= 1
  have hA_ge1 : 1 ≤ Aq := by
    obtain ⟨j2, hj2⟩ := hqMax_ne
    have hj_gt := (Finset.mem_filter.mp hj2).2.1
    have hpow : (2 : ℝ) ^ q * Δ₀ < gap hK0 μ j2 := by
      have hp : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ (qMax + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    have hj_mem : j2 ∈ Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ q * Δ₀ < gap hK0 μ i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j2, hpow⟩
    exact Finset.card_pos.mpr ⟨j2, hj_mem⟩
  set Bhi : ℝ := (T : ℝ) / (29 * (2 : ℝ) ^ q)
  have hBhi_eq : Bhi = (1 + 9 * subCB * subCg) * W / ((2 : ℝ) ^ q * Δ₀) := by
    simp only [Bhi, Δ₀, subCB, subCg, subM0]
    field_simp [ne_of_gt hWpos, ne_of_gt hTpos, show (2 : ℝ) ^ q ≠ 0 by positivity]
    ring
  have hBhi_ge1 : 1 ≤ Bhi := by
    rw [hBhi_eq]
    have hA1 : (1 : ℝ) ≤ (Aq : ℝ) := by exact_mod_cast hA_ge1
    have hcoef : (1 : ℝ) ≤ 1 + 9 * subCB * subCg := by unfold subCB subCg; norm_num
    have hW_ge : 1 ≤ W / ((2 : ℝ) ^ q * Δ₀) := le_trans hA1 hA_le_gap
    have hmul : 1 * (W / ((2 : ℝ) ^ q * Δ₀)) ≤ (1 + 9 * subCB * subCg) * (W / ((2 : ℝ) ^ q * Δ₀)) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    have hring : (1 + 9 * subCB * subCg) * (W / ((2 : ℝ) ^ q * Δ₀)) =
        (1 + 9 * subCB * subCg) * W / ((2 : ℝ) ^ q * Δ₀) := by ring
    linarith
  -- Apply IVT to F(B) = B - (Aq + C_B * Dq * gFun(psi * T / (2 * B))) on [1, Bhi]
  have hF1 : 1 - ((Aq : ℝ) + subCB * Dq * gFun (psi * (T : ℝ) / (2 * 1))) ≤ 0 := by
    have hA1 : (1 : ℝ) ≤ (Aq : ℝ) := by exact_mod_cast hA_ge1
    have hDq_pos : 0 < Dq := by
      simp only [Dq, sumD]
      have h1 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ q * Δ₀ < gap hK0 μ i), 1 / (gap hK0 μ i) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      have h2 : 0 < 1 / ((2 : ℝ) ^ q * Δ₀) ^ 2 := by positivity
      linarith
    have hCB_pos : (0 : ℝ) < subCB := by unfold subCB; norm_num
    have hg_pos : 0 < gFun (psi * (T : ℝ) / (2 * 1)) := gFun_pos _
    have hprod : 0 < subCB * Dq * gFun (psi * (T : ℝ) / (2 * 1)) :=
      mul_pos (mul_pos hCB_pos hDq_pos) hg_pos
    linarith only [hA1, hprod]
  have hFhi : 0 ≤ Bhi - ((Aq : ℝ) + subCB * Dq * gFun (psi * (T : ℝ) / (2 * Bhi))) := by
    have harg_le : psi * (T : ℝ) / (2 * Bhi) ≤ psi * (T : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      have hpsiT : 0 < psi * (T : ℝ) := mul_pos psi_pos hTpos
      nlinarith
    have hg_le : gFun (psi * (T : ℝ) / (2 * Bhi)) ≤ subCg * Real.log (T : ℝ) := by
      calc gFun (psi * (T : ℝ) / (2 * Bhi))
          ≤ gFun (psi * (T : ℝ)) := gFun_mono (div_pos (mul_pos psi_pos hTpos) (by linarith)) harg_le
        _ ≤ 20 * Real.log (T : ℝ) := gFun_psi_T_le hT2
        _ = subCg * Real.log (T : ℝ) := rfl
    have hCB_nn : (0 : ℝ) ≤ subCB := by unfold subCB; norm_num
    have hDq_nn : 0 ≤ Dq := add_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    have hterm : subCB * Dq * gFun (psi * (T : ℝ) / (2 * Bhi)) ≤
        9 * subCB * subCg * W / ((2 : ℝ) ^ q * Δ₀) := by
      calc subCB * Dq * gFun (psi * (T : ℝ) / (2 * Bhi))
          ≤ subCB * (9 * W / ((2 : ℝ) ^ q * Δ₀ * Real.log (T : ℝ))) * (subCg * Real.log (T : ℝ)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hD_le hCB_nn) hg_le
              (le_of_lt (gFun_pos _)) (by positivity)
        _ = 9 * subCB * subCg * W / ((2 : ℝ) ^ q * Δ₀) := by
            field_simp [ne_of_gt h2qΔ_pos, ne_of_gt hlogT_pos]
    have hsum : W / ((2 : ℝ) ^ q * Δ₀) + 9 * subCB * subCg * W / ((2 : ℝ) ^ q * Δ₀) =
        (1 + 9 * subCB * subCg) * W / ((2 : ℝ) ^ q * Δ₀) := by ring
    linarith only [hBhi_eq, hA_le_gap, hterm, hsum]
  obtain ⟨B, hB_mem, hB_eq⟩ := exists_budget_root hTpos hBhi_ge1 hF1 hFhi
  have hB_pos : 0 < B := by linarith only [hB_mem.1]
  have harg_ge : psi * (2 : ℝ) ^ q ≤ psi * (T : ℝ) / (29 * B) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 29 * B * (2 : ℝ) ^ q ≤ (T : ℝ) := by
      have h2 := (le_div_iff₀ (show (0 : ℝ) < 29 * (2 : ℝ) ^ q by positivity)).mp hB_mem.2
      linarith only [h2]
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt psi_pos)
    linarith only [h2, show psi * (29 * B * (2 : ℝ) ^ q) = psi * (2 : ℝ) ^ q * (29 * B) by ring]
  have harg_ge_exp2 : Real.exp 2 ≤ psi * (T : ℝ) / (29 * B) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
    have h2 : Real.exp 2 ≤ psi * (2 : ℝ) ^ q := by
      unfold psi; nlinarith only [h1, Real.exp_pos 2]
    exact le_trans h2 harg_ge
  have hLtilde_ge : 2 + (q : ℝ) * Real.log 2 ≤ gFun (psi * (T : ℝ) / (29 * B)) := by
    have hlog_ge : 2 + (q : ℝ) * Real.log 2 ≤ Real.log (psi * (T : ℝ) / (29 * B)) := by
      have h1 : 2 + (q : ℝ) * Real.log 2 = Real.log (psi * (2 : ℝ) ^ q) := by
        rw [psi, Real.log_mul (ne_of_gt (Real.exp_pos 2)) (by positivity), Real.log_exp, Real.log_pow]
      rw [h1]
      exact Real.log_le_log (mul_pos psi_pos (by positivity)) harg_ge
    unfold gFun
    have hlp : Real.log (psi * (T : ℝ) / (29 * B)) ≤ logPlus (psi * (T : ℝ) / (29 * B)) := log_le_logPlus _
    have h4nn : 0 ≤ 4 * Real.log (1 + logPlus (psi * (T : ℝ) / (29 * B))) :=
      mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [one_le_logPlus (psi * (T : ℝ) / (29 * B))]))
    linarith only [hlog_ge, hlp, h4nn]
  have hL_le_two_Ltilde : gFun (psi * (T : ℝ) / (2 * B)) ≤ 2 * gFun (psi * (T : ℝ) / (29 * B)) := by
    have h145 : psi * (T : ℝ) / (2 * B) = 14.5 * (psi * (T : ℝ) / (29 * B)) := by
      field_simp [ne_of_gt hB_pos]; ring
    rw [h145]
    exact gFun_mul_14_5_le harg_ge_exp2
  have hB_le_W : B ≤ (1 + 9 * subCB * subCg) * W / ((2 : ℝ) ^ q * Δ₀) := by
    linarith only [hB_mem.2, hBhi_eq]
  exact ⟨⟨B, hB_eq, hB_mem.1, hB_mem.2, hB_le_W, hA_le_gap, hA_le_sqrt, hD_le,
    hLtilde_ge, hL_le_two_Ltilde⟩⟩

-- Lemma 5.2: High-gap pull-count overflow bound.

lemma high_gap_overflow_bound {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (μ : Fin K → ℝ) (hμ_eq : ∀ i, μ i = -gap (by omega) μ i)
    {Δ₀ W : ℝ} (hΔ₀_pos : 0 < Δ₀) (q : ℕ)
    (bd : BudgetData T (countA (by omega) μ Δ₀ q) (sumD (by omega) μ Δ₀ q) Δ₀ W q)
    (U : Finset (Fin K))
    (hU : ∀ j ∈ U, (2 : ℝ) ^ q * Δ₀ < gap (by omega) μ j)
    (stop : Tape K T → ℕ)
    (hstop_le : ∀ ω, stop ω ≤ T)
    (hstop_cond : ∀ ω u, K ≤ u → u < stop ω → action (hybridScore K T) (by omega) ω u ∈ U →
      -(gap (by omega) μ (action (hybridScore K T) (by omega) ω u) / 2) ≤
        (hybridScore K T).score (action (hybridScore K T) (by omega) ω u) (u + 1)
          (counts (hybridScore K T) (by omega) ω u (action (hybridScore K T) (by omega) ω u))
          (armObs ω (action (hybridScore K T) (by omega) ω u)
            (counts (hybridScore K T) (by omega) ω u (action (hybridScore K T) (by omega) ω u)))) :
    (tapeMeasure K T μ).real {ω | 7 * bd.B < setPullSum (by omega) U (stop ω) ω} ≤
      1 / (psi ^ 4 * (16 : ℝ) ^ q) := by
  have hK0 : 0 < K := by omega
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK0
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hB_pos : 0 < bd.B := by linarith [bd.hB_ge_one]
  set S := hybridScore K T
  set Lq : ℝ := gFun (psi * (T : ℝ) / (2 * bd.B))
  have hU_sub_A : U ⊆ Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ q * Δ₀ < gap hK0 μ i) :=
    fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hU j hj⟩
  -- Deterministic 4-class decomposition: setPullSum <= 6 * B + ∑_{j ∈ U} lastExceed j
  have hdet : ∀ ω : Tape K T,
      setPullSum hK0 U (stop ω) ω ≤ 6 * bd.B + ∑ j ∈ U, (lastExceed μ j (gap hK0 μ j) ω : ℝ) := by
    intro ω
    have hsplit_u : setPullSum hK0 U (stop ω) ω =
        ∑ u ∈ Finset.range (stop ω), if action S hK0 ω u ∈ U then (1 : ℝ) else 0 := by
      unfold setPullSum
      simp_rw [counts_eq_sum_indicator, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      change (∑ j ∈ U, if action S hK0 ω u = j then (1 : ℝ) else 0) =
        if action S hK0 ω u ∈ U then (1 : ℝ) else 0
      by_cases h : action S hK0 ω u ∈ U <;> simp [h]
    rw [hsplit_u]
    -- Partition u ∈ range (stop ω) into: (1) u < K, (2) K <= u and u + 1 <= 2*B, (3) K <= u and N_j <= 2*B/K, (4) rest
    have h4 : ∑ u ∈ Finset.range (stop ω), (if action S hK0 ω u ∈ U then (1 : ℝ) else 0) ≤
        (∑ u ∈ Finset.range (min (stop ω) K), if action S hK0 ω u ∈ U then (1 : ℝ) else 0) +
        (∑ u ∈ Finset.Ico K (stop ω), if action S hK0 ω u ∈ U ∧ ((u + 1 : ℕ) : ℝ) ≤ 2 * bd.B then (1 : ℝ) else 0) +
        (∑ u ∈ Finset.Ico K (stop ω), if action S hK0 ω u ∈ U ∧ (counts S hK0 ω u (action S hK0 ω u) : ℝ) ≤ 2 * bd.B / (K : ℝ) then (1 : ℝ) else 0) +
        (∑ u ∈ Finset.Ico K (stop ω), if action S hK0 ω u ∈ U ∧ 2 * bd.B < ((u + 1 : ℕ) : ℝ) ∧
          2 * bd.B / (K : ℝ) < (counts S hK0 ω u (action S hK0 ω u) : ℝ) then (1 : ℝ) else 0) := by
      have hun : Finset.range (stop ω) = Finset.range (min (stop ω) K) ∪ Finset.Ico K (stop ω) := by
        ext u; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (min (stop ω) K)) (Finset.Ico K (stop ω)) :=
        Finset.disjoint_left.mpr (fun u h1 h2 => by
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)
      rw [hun, Finset.sum_union hdisj, add_assoc, add_assoc]
      apply add_le_add_left
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun u _ => ?_)
      by_cases hmem : action S hK0 ω u ∈ U
      · rw [if_pos hmem]
        by_cases h1 : ((u + 1 : ℕ) : ℝ) ≤ 2 * bd.B
        · have ht1 : (if action S hK0 ω u ∈ U ∧ ((u + 1 : ℕ) : ℝ) ≤ 2 * bd.B then (1 : ℝ) else 0) = 1 :=
            if_pos ⟨hmem, h1⟩
          have ht2 : (0 : ℝ) ≤ if action S hK0 ω u ∈ U ∧ (counts S hK0 ω u (action S hK0 ω u) : ℝ) ≤ 2 * bd.B / (K : ℝ) then 1 else 0 := by
            split_ifs <;> norm_num
          have ht3 : (0 : ℝ) ≤ if action S hK0 ω u ∈ U ∧ 2 * bd.B < ((u + 1 : ℕ) : ℝ) ∧ 2 * bd.B / (K : ℝ) < (counts S hK0 ω u (action S hK0 ω u) : ℝ) then 1 else 0 := by
            split_ifs <;> norm_num
          linarith only [ht1, ht2, ht3]
        · push_neg at h1
          by_cases h2 : (counts S hK0 ω u (action S hK0 ω u) : ℝ) ≤ 2 * bd.B / (K : ℝ)
          · have ht1 : (0 : ℝ) ≤ if action S hK0 ω u ∈ U ∧ ((u + 1 : ℕ) : ℝ) ≤ 2 * bd.B then 1 else 0 := by
              split_ifs <;> norm_num
            have ht2 : (if action S hK0 ω u ∈ U ∧ (counts S hK0 ω u (action S hK0 ω u) : ℝ) ≤ 2 * bd.B / (K : ℝ) then (1 : ℝ) else 0) = 1 :=
              if_pos ⟨hmem, h2⟩
            have ht3 : (0 : ℝ) ≤ if action S hK0 ω u ∈ U ∧ 2 * bd.B < ((u + 1 : ℕ) : ℝ) ∧ 2 * bd.B / (K : ℝ) < (counts S hK0 ω u (action S hK0 ω u) : ℝ) then 1 else 0 := by
              split_ifs <;> norm_num
            linarith only [ht1, ht2, ht3]
          · push_neg at h2
            have ht1 : (0 : ℝ) ≤ if action S hK0 ω u ∈ U ∧ ((u + 1 : ℕ) : ℝ) ≤ 2 * bd.B then 1 else 0 := by
              split_ifs <;> norm_num
            have ht2 : (0 : ℝ) ≤ if action S hK0 ω u ∈ U ∧ (counts S hK0 ω u (action S hK0 ω u) : ℝ) ≤ 2 * bd.B / (K : ℝ) then 1 else 0 := by
              split_ifs <;> norm_num
            have ht3 : (if action S hK0 ω u ∈ U ∧ 2 * bd.B < ((u + 1 : ℕ) : ℝ) ∧ 2 * bd.B / (K : ℝ) < (counts S hK0 ω u (action S hK0 ω u) : ℝ) then (1 : ℝ) else 0) = 1 :=
              if_pos ⟨hmem, h1, h2⟩
            linarith only [ht1, ht2, ht3]
      · simp [hmem]
    -- Class 1 <= |U| <= A_q <= B
    have hc1 : ∑ u ∈ Finset.range (min (stop ω) K), (if action S hK0 ω u ∈ U then (1 : ℝ) else 0) ≤ bd.B := by
      have hsub : Finset.range (min (stop ω) K) ⊆ Finset.range K := Finset.range_mono (Nat.min_le_right _ _)
      have hle1 : ∑ u ∈ Finset.range (min (stop ω) K), (if action S hK0 ω u ∈ U then (1 : ℝ) else 0) ≤
          ∑ u ∈ Finset.range K, (if action S hK0 ω u ∈ U then (1 : ℝ) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by split_ifs <;> norm_num)
      have hinit : ∑ u ∈ Finset.range K, (if action S hK0 ω u ∈ U then (1 : ℝ) else 0) = (U.card : ℝ) := by
        rw [← Fin.sum_univ_eq_sum_range (fun u => if action S hK0 ω u ∈ U then (1 : ℝ) else 0)]
        have hact : ∀ i : Fin K, action S hK0 ω i.1 = i := fun i => action_init S hK0 ω i.2
        simp_rw [hact]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
        congr 1; congr 1; ext i; simp
      have hU_le_A : (U.card : ℝ) ≤ (countA hK0 μ Δ₀ q : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hU_sub_A)
      have hA_le_B : (countA hK0 μ Δ₀ q : ℝ) ≤ bd.B := by
        rw [bd.hB_eq]
        have hDq_nn : 0 ≤ sumD hK0 μ Δ₀ q := add_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
        have hCB_nn : (0 : ℝ) ≤ subCB := by unfold subCB; norm_num
        linarith [mul_nonneg (mul_nonneg hCB_nn hDq_nn) (le_of_lt (gFun_pos (psi * (T : ℝ) / (2 * bd.B))))]
      linarith
    -- Class 2 <= 2 * B
    have hc2 : ∑ u ∈ Finset.Ico K (stop ω),
        (if action S hK0 ω u ∈ U ∧ ((u + 1 : ℕ) : ℝ) ≤ 2 * bd.B then (1 : ℝ) else 0) ≤ 2 * bd.B := by
      have hle : ∑ u ∈ Finset.Ico K (stop ω),
          (if action S hK0 ω u ∈ U ∧ ((u + 1 : ℕ) : ℝ) ≤ 2 * bd.B then (1 : ℝ) else 0) ≤
          (((Finset.Ico K (stop ω)).filter (fun u => ((u + 1 : ℕ) : ℝ) ≤ 2 * bd.B)).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
        exact_mod_cast Finset.card_le_card (fun u hu => by
          have := Finset.mem_filter.mp hu; exact Finset.mem_filter.mpr ⟨this.1, this.2.2⟩)
      have hcard_le : ((Finset.Ico K (stop ω)).filter (fun u => ((u + 1 : ℕ) : ℝ) ≤ 2 * bd.B)).card ≤
          Nat.floor (2 * bd.B) := by
        have hsub : (Finset.Ico K (stop ω)).filter (fun u => ((u + 1 : ℕ) : ℝ) ≤ 2 * bd.B) ⊆
            Finset.range (Nat.floor (2 * bd.B)) := by
          intro u hu
          have hle_r := (Finset.mem_filter.mp hu).2
          have hle_n : u + 1 ≤ Nat.floor (2 * bd.B) := Nat.le_floor hle_r
          rw [Finset.mem_range]; omega
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have hfl : (Nat.floor (2 * bd.B) : ℝ) ≤ 2 * bd.B := Nat.floor_le (by positivity)
      exact le_trans hle (le_trans (Nat.cast_le.mpr hcard_le) hfl)
    -- Class 3 <= 2 * B
    have hc3 : ∑ u ∈ Finset.Ico K (stop ω),
        (if action S hK0 ω u ∈ U ∧ (counts S hK0 ω u (action S hK0 ω u) : ℝ) ≤ 2 * bd.B / (K : ℝ) then (1 : ℝ) else 0) ≤
        2 * bd.B := by
      have hswap : ∑ u ∈ Finset.Ico K (stop ω),
          (if action S hK0 ω u ∈ U ∧ (counts S hK0 ω u (action S hK0 ω u) : ℝ) ≤ 2 * bd.B / (K : ℝ) then (1 : ℝ) else 0) =
          ∑ j ∈ U, ∑ u ∈ Finset.Ico K (stop ω),
            if action S hK0 ω u = j ∧ (counts S hK0 ω u j : ℝ) ≤ 2 * bd.B / (K : ℝ) then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        by_cases hmem : action S hK0 ω u ∈ U
        · rw [Finset.sum_eq_single (action S hK0 ω u)]
          · simp [hmem]
          · intro j _ hne; simp [hne.symm]
          · intro h; exact absurd hmem h
        · simp only [hmem, false_and, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero (fun j hj => ?_)
          have hne : action S hK0 ω u ≠ j := fun heq => hmem (heq ▸ hj)
          simp [hne]
      rw [hswap]
      have hper : ∀ j ∈ U, (∑ u ∈ Finset.Ico K (stop ω),
          if action S hK0 ω u = j ∧ (counts S hK0 ω u j : ℝ) ≤ 2 * bd.B / (K : ℝ) then (1 : ℝ) else 0) ≤
          2 * bd.B / (K : ℝ) := by
        intro j _
        have hsub_T : Finset.Ico K (stop ω) ⊆ Finset.Ico K T :=
          Finset.Ico_subset_Ico_right (hstop_le ω)
        have h1 : (∑ u ∈ Finset.Ico K (stop ω),
            if action S hK0 ω u = j ∧ (counts S hK0 ω u j : ℝ) ≤ 2 * bd.B / (K : ℝ) then (1 : ℝ) else 0) ≤
            (∑ u ∈ Finset.Ico K T,
              if action S hK0 ω u = j ∧ (counts S hK0 ω u j : ℝ) ≤ 2 * bd.B / (K : ℝ) then (1 : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_T (fun _ _ _ => by split_ifs <;> norm_num)
        have hnat := sum_rounds_arm_le_sum_counts S hK0 ω j (fun s => (s : ℝ) ≤ 2 * bd.B / (K : ℝ))
        have h2 : (∑ u ∈ Finset.Ico K T,
            if action S hK0 ω u = j ∧ (counts S hK0 ω u j : ℝ) ≤ 2 * bd.B / (K : ℝ) then (1 : ℝ) else 0) ≤
            (∑ s ∈ Finset.Icc 1 T, if (s : ℝ) ≤ 2 * bd.B / (K : ℝ) then (1 : ℝ) else 0) := by
          have hcast : ((∑ u ∈ Finset.Ico K T,
              if action S hK0 ω u = j ∧ (counts S hK0 ω u j : ℝ) ≤ 2 * bd.B / (K : ℝ) then (1 : ℕ) else 0 : ℕ) : ℝ) ≤
              ((∑ s ∈ Finset.Icc 1 T, if (s : ℝ) ≤ 2 * bd.B / (K : ℝ) then (1 : ℕ) else 0 : ℕ) : ℝ) :=
            Nat.cast_le.mpr hnat
          simpa using hcast
        have h3 : (∑ s ∈ Finset.Icc 1 T, if (s : ℝ) ≤ 2 * bd.B / (K : ℝ) then (1 : ℝ) else 0) ≤
            2 * bd.B / (K : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
          have hsub : (Finset.Icc 1 T).filter (fun s : ℕ => (s : ℝ) ≤ 2 * bd.B / (K : ℝ)) ⊆
              Finset.Icc 1 (Nat.floor (2 * bd.B / (K : ℝ))) := by
            intro s hs
            have hsm := Finset.mem_filter.mp hs
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hsm.1).1, Nat.le_floor hsm.2⟩
          have hc : ((Finset.Icc 1 T).filter (fun s : ℕ => (s : ℝ) ≤ 2 * bd.B / (K : ℝ))).card ≤
              Nat.floor (2 * bd.B / (K : ℝ)) := by
            have h := Finset.card_le_card hsub; rw [Nat.card_Icc] at h; omega
          exact le_trans (Nat.cast_le.mpr hc) (Nat.floor_le (by positivity))
        linarith
      calc ∑ j ∈ U, _ ≤ ∑ _j ∈ U, (2 * bd.B / (K : ℝ)) := Finset.sum_le_sum hper
        _ = (U.card : ℝ) * (2 * bd.B / (K : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K : ℝ) * (2 * bd.B / (K : ℝ)) := by
            have hle : U.card ≤ K := by
              have h := Finset.card_le_card (Finset.subset_univ U)
              simpa using h
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)
        _ = 2 * bd.B := by field_simp [ne_of_gt hKpos]
    -- Class 4 <= B + ∑_{j ∈ U} lastExceed j
    have hc4 : ∑ u ∈ Finset.Ico K (stop ω),
        (if action S hK0 ω u ∈ U ∧ 2 * bd.B < ((u + 1 : ℕ) : ℝ) ∧
          2 * bd.B / (K : ℝ) < (counts S hK0 ω u (action S hK0 ω u) : ℝ) then (1 : ℝ) else 0) ≤
        bd.B + ∑ j ∈ U, (lastExceed μ j (gap hK0 μ j) ω : ℝ) := by
      have hswap : ∑ u ∈ Finset.Ico K (stop ω),
          (if action S hK0 ω u ∈ U ∧ 2 * bd.B < ((u + 1 : ℕ) : ℝ) ∧
            2 * bd.B / (K : ℝ) < (counts S hK0 ω u (action S hK0 ω u) : ℝ) then (1 : ℝ) else 0) =
          ∑ j ∈ U, ∑ u ∈ Finset.Ico K (stop ω),
            if action S hK0 ω u = j ∧ 2 * bd.B < ((u + 1 : ℕ) : ℝ) ∧
              2 * bd.B / (K : ℝ) < (counts S hK0 ω u j : ℝ) then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        by_cases hmem : action S hK0 ω u ∈ U
        · rw [Finset.sum_eq_single (action S hK0 ω u)]
          · simp [hmem]
          · intro j _ hne; simp [hne.symm]
          · intro h; exact absurd hmem h
        · simp only [hmem, false_and, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero (fun j hj => ?_)
          have hne : action S hK0 ω u ≠ j := fun heq => hmem (heq ▸ hj)
          simp [hne]
      rw [hswap]
      have hper : ∀ j ∈ U, (∑ u ∈ Finset.Ico K (stop ω),
          if action S hK0 ω u = j ∧ 2 * bd.B < ((u + 1 : ℕ) : ℝ) ∧
            2 * bd.B / (K : ℝ) < (counts S hK0 ω u j : ℝ) then (1 : ℝ) else 0) ≤
          32 * Lq / (gap hK0 μ j) ^ 2 + (lastExceed μ j (gap hK0 μ j) ω : ℝ) := by
        intro j hj
        have hΔj_pos : 0 < gap hK0 μ j := lt_trans (by positivity) (hU j hj)
        have hpt_u : ∀ u ∈ Finset.Ico K (stop ω),
            (if action S hK0 ω u = j ∧ 2 * bd.B < ((u + 1 : ℕ) : ℝ) ∧
              2 * bd.B / (K : ℝ) < (counts S hK0 ω u j : ℝ) then (1 : ℝ) else 0) ≤
            (if action S hK0 ω u = j ∧ (counts S hK0 ω u j : ℝ) ≤ 32 * Lq / (gap hK0 μ j) ^ 2 then (1 : ℝ) else 0) +
            (if action S hK0 ω u = j ∧ gap hK0 μ j / 4 ≤ barEta μ ω j (counts S hK0 ω u j) then (1 : ℝ) else 0) := by
          intro u hu
          by_cases hc : action S hK0 ω u = j ∧ 2 * bd.B < ((u + 1 : ℕ) : ℝ) ∧
              2 * bd.B / (K : ℝ) < (counts S hK0 ω u j : ℝ)
          · rw [if_pos hc]
            have huIco := Finset.mem_Ico.mp hu
            set s := counts S hK0 ω u j
            have hs1 : 1 ≤ s := counts_pos_of_ge S hK0 ω huIco.1 j
            have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
            have hcond := hstop_cond ω u huIco.1 huIco.2 (hc.1.symm ▸ hj)
            rw [hc.1] at hcond
            rw [hybridScoreVal_eq] at hcond
            have hf_le : fKT K T (u + 1) s ≤ Lq := by
              rw [fKT_eq_max (Nat.succ_pos u) hK0 (by omega)]
              have hKs : 2 * bd.B < ((K * s : ℕ) : ℝ) := by
                rw [Nat.cast_mul]
                have := (div_lt_iff₀ hKpos).mp hc.2.2
                linarith
              apply max_le
              · apply gFun_mono (div_pos (mul_pos psi_pos hTpos) (Nat.cast_pos.mpr (Nat.succ_pos u)))
                exact div_le_div_of_nonneg_left (le_of_lt (mul_pos psi_pos hTpos)) (by positivity) (le_of_lt hc.2.1)
              · apply gFun_mono (div_pos (mul_pos psi_pos hTpos) (by positivity))
                exact div_le_div_of_nonneg_left (le_of_lt (mul_pos psi_pos hTpos)) (by positivity) (le_of_lt hKs)
            have hbar : gap hK0 μ j / 2 ≤ barEta μ ω j s + Real.sqrt (2 / (s : ℝ) * Lq) := by
              have hsq_le : Real.sqrt (2 / (s : ℝ) * fKT K T (u + 1) s) ≤ Real.sqrt (2 / (s : ℝ) * Lq) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hf_le (by positivity))
              unfold barEta; rw [hμ_eq j] at *; linarith
            by_cases hs_small : (s : ℝ) ≤ 32 * Lq / (gap hK0 μ j) ^ 2
            · rw [if_pos ⟨hc.1, hs_small⟩]; split_ifs <;> norm_num
            · push_neg at hs_small
              have hbon_lt : Real.sqrt (2 / (s : ℝ) * Lq) < gap hK0 μ j / 4 := by
                rw [Real.sqrt_lt' (by linarith)]
                have h1 : 32 * Lq < (s : ℝ) * (gap hK0 μ j) ^ 2 := by
                  have := (div_lt_iff₀ (pow_pos hΔj_pos 2)).mp hs_small
                  linarith
                have h2 : 2 / (s : ℝ) * Lq < (gap hK0 μ j) ^ 2 / 16 := by
                  rw [div_mul_eq_mul_div, div_lt_iff₀ hspos]
                  linarith
                linarith [show (gap hK0 μ j / 4) ^ 2 = (gap hK0 μ j) ^ 2 / 16 by ring]
              have hbe : gap hK0 μ j / 4 ≤ barEta μ ω j s := by linarith
              have ht1 : (0 : ℝ) ≤ if action S hK0 ω u = j ∧ (s : ℝ) ≤ 32 * Lq / (gap hK0 μ j) ^ 2 then 1 else 0 := by
                split_ifs <;> norm_num
              have ht2 : (if action S hK0 ω u = j ∧ gap hK0 μ j / 4 ≤ barEta μ ω j s then (1 : ℝ) else 0) = 1 :=
                if_pos ⟨hc.1, hbe⟩
              linarith only [ht1, ht2]
          · rw [if_neg hc]; split_ifs <;> norm_num
        have hsub_T : Finset.Ico K (stop ω) ⊆ Finset.Ico K T := Finset.Ico_subset_Ico_right (hstop_le ω)
        have hsum1 : (∑ u ∈ Finset.Ico K (stop ω),
            if action S hK0 ω u = j ∧ (counts S hK0 ω u j : ℝ) ≤ 32 * Lq / (gap hK0 μ j) ^ 2 then (1 : ℝ) else 0) ≤
            32 * Lq / (gap hK0 μ j) ^ 2 := by
          have h1 : _ ≤ ∑ u ∈ Finset.Ico K T,
              if action S hK0 ω u = j ∧ (counts S hK0 ω u j : ℝ) ≤ 32 * Lq / (gap hK0 μ j) ^ 2 then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_T (fun _ _ _ => by split_ifs <;> norm_num)
          have hnat := sum_rounds_arm_le_sum_counts S hK0 ω j (fun s => (s : ℝ) ≤ 32 * Lq / (gap hK0 μ j) ^ 2)
          have h2 : (∑ u ∈ Finset.Ico K T,
              if action S hK0 ω u = j ∧ (counts S hK0 ω u j : ℝ) ≤ 32 * Lq / (gap hK0 μ j) ^ 2 then (1 : ℝ) else 0) ≤
              ∑ s ∈ Finset.Icc 1 T, if (s : ℝ) ≤ 32 * Lq / (gap hK0 μ j) ^ 2 then (1 : ℝ) else 0 := by
            have hcast : ((∑ u ∈ Finset.Ico K T,
                if action S hK0 ω u = j ∧ (counts S hK0 ω u j : ℝ) ≤ 32 * Lq / (gap hK0 μ j) ^ 2 then (1 : ℕ) else 0 : ℕ) : ℝ) ≤
                ((∑ s ∈ Finset.Icc 1 T, if (s : ℝ) ≤ 32 * Lq / (gap hK0 μ j) ^ 2 then (1 : ℕ) else 0 : ℕ) : ℝ) :=
              Nat.cast_le.mpr hnat
            simpa using hcast
          have h3 : (∑ s ∈ Finset.Icc 1 T, if (s : ℝ) ≤ 32 * Lq / (gap hK0 μ j) ^ 2 then (1 : ℝ) else 0) ≤
              32 * Lq / (gap hK0 μ j) ^ 2 := by
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
            have hsub : (Finset.Icc 1 T).filter (fun s : ℕ => (s : ℝ) ≤ 32 * Lq / (gap hK0 μ j) ^ 2) ⊆
                Finset.Icc 1 (Nat.floor (32 * Lq / (gap hK0 μ j) ^ 2)) := by
              intro s hs
              have hsm := Finset.mem_filter.mp hs
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hsm.1).1, Nat.le_floor hsm.2⟩
            have hc : ((Finset.Icc 1 T).filter (fun s : ℕ => (s : ℝ) ≤ 32 * Lq / (gap hK0 μ j) ^ 2)).card ≤
                Nat.floor (32 * Lq / (gap hK0 μ j) ^ 2) := by
              have h := Finset.card_le_card hsub; rw [Nat.card_Icc] at h; omega
            exact le_trans (Nat.cast_le.mpr hc) (Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (le_of_lt (gFun_pos _))) (by positivity)))
          linarith
        have hsum2 : (∑ u ∈ Finset.Ico K (stop ω),
            if action S hK0 ω u = j ∧ gap hK0 μ j / 4 ≤ barEta μ ω j (counts S hK0 ω u j) then (1 : ℝ) else 0) ≤
            (lastExceed μ j (gap hK0 μ j) ω : ℝ) := by
          have h1 : _ ≤ ∑ u ∈ Finset.Ico K T,
              if action S hK0 ω u = j ∧ gap hK0 μ j / 4 ≤ barEta μ ω j (counts S hK0 ω u j) then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_T (fun _ _ _ => by split_ifs <;> norm_num)
          have hnat1 := sum_rounds_arm_le_sum_counts S hK0 ω j (fun s => gap hK0 μ j / 4 ≤ barEta μ ω j s)
          have hnat2 := sum_indicator_barEta_le_lastExceed μ j (gap hK0 μ j) ω
          have hcast : ((∑ u ∈ Finset.Ico K T,
              if action S hK0 ω u = j ∧ gap hK0 μ j / 4 ≤ barEta μ ω j (counts S hK0 ω u j) then (1 : ℕ) else 0 : ℕ) : ℝ) ≤
              (lastExceed μ j (gap hK0 μ j) ω : ℝ) := Nat.cast_le.mpr (le_trans hnat1 hnat2)
          have hcast' : (∑ u ∈ Finset.Ico K T,
              if action S hK0 ω u = j ∧ gap hK0 μ j / 4 ≤ barEta μ ω j (counts S hK0 ω u j) then (1 : ℝ) else 0) ≤
              (lastExceed μ j (gap hK0 μ j) ω : ℝ) := by simpa using hcast
          linarith
        calc ∑ u ∈ Finset.Ico K (stop ω), _
            ≤ (∑ u ∈ Finset.Ico K (stop ω),
                if action S hK0 ω u = j ∧ (counts S hK0 ω u j : ℝ) ≤ 32 * Lq / (gap hK0 μ j) ^ 2 then (1 : ℝ) else 0) +
              (∑ u ∈ Finset.Ico K (stop ω),
                if action S hK0 ω u = j ∧ gap hK0 μ j / 4 ≤ barEta μ ω j (counts S hK0 ω u j) then (1 : ℝ) else 0) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hpt_u
          _ ≤ 32 * Lq / (gap hK0 μ j) ^ 2 + (lastExceed μ j (gap hK0 μ j) ω : ℝ) := add_le_add hsum1 hsum2
      have h32_le_B : ∑ j ∈ U, 32 * Lq / (gap hK0 μ j) ^ 2 ≤ bd.B := by
        have hsub_sum : ∑ j ∈ U, 1 / (gap hK0 μ j) ^ 2 ≤ sumD hK0 μ Δ₀ q := by
          unfold sumD
          have h1 : ∑ j ∈ U, 1 / (gap hK0 μ j) ^ 2 ≤
              ∑ j ∈ Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ q * Δ₀ < gap hK0 μ i), 1 / (gap hK0 μ j) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hU_sub_A (fun _ _ _ => by positivity)
          have h2 : 0 ≤ 1 / ((2 : ℝ) ^ q * Δ₀) ^ 2 := by positivity
          linarith
        have hmul : ∑ j ∈ U, 32 * Lq / (gap hK0 μ j) ^ 2 = 32 * Lq * ∑ j ∈ U, 1 / (gap hK0 μ j) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [hmul]
        have hA_nn : (0 : ℝ) ≤ (countA hK0 μ Δ₀ q : ℝ) := Nat.cast_nonneg _
        have hCB : (32 : ℝ) ≤ subCB := by unfold subCB; norm_num
        have hLq_pos : 0 < Lq := gFun_pos _
        have hD_nn : 0 ≤ sumD hK0 μ Δ₀ q := add_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
        have hBeq : bd.B = (countA hK0 μ Δ₀ q : ℝ) + subCB * sumD hK0 μ Δ₀ q * Lq := bd.hB_eq
        have hU_nn : 0 ≤ ∑ j ∈ U, 1 / (gap hK0 μ j) ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
        have h1 : 32 * Lq * ∑ j ∈ U, 1 / (gap hK0 μ j) ^ 2 ≤ subCB * sumD hK0 μ Δ₀ q * Lq := by
          calc 32 * Lq * ∑ j ∈ U, 1 / (gap hK0 μ j) ^ 2
              = (32 * ∑ j ∈ U, 1 / (gap hK0 μ j) ^ 2) * Lq := by ring
            _ ≤ (subCB * sumD hK0 μ Δ₀ q) * Lq :=
                mul_le_mul_of_nonneg_right (mul_le_mul hCB hsub_sum hU_nn (by linarith only [hCB])) (le_of_lt hLq_pos)
        linarith only [h1, hA_nn, hBeq]
      calc ∑ j ∈ U, _
          ≤ ∑ j ∈ U, (32 * Lq / (gap hK0 μ j) ^ 2 + (lastExceed μ j (gap hK0 μ j) ω : ℝ)) :=
            Finset.sum_le_sum hper
        _ = (∑ j ∈ U, 32 * Lq / (gap hK0 μ j) ^ 2) + ∑ j ∈ U, (lastExceed μ j (gap hK0 μ j) ω : ℝ) :=
            Finset.sum_add_distrib
        _ ≤ bd.B + ∑ j ∈ U, (lastExceed μ j (gap hK0 μ j) ω : ℝ) := add_le_add_right h32_le_B _
    linarith
  -- Chernoff bound with θ = (2^q * Δ₀)^2 / 64 using lintegral_tape_prod_arms + mgf_lastExceed
  set θ : ℝ := ((2 : ℝ) ^ q * Δ₀) ^ 2 / 64
  have hθ_pos : 0 < θ := by positivity
  have hsub_ev : {ω : Tape K T | 7 * bd.B < setPullSum hK0 U (stop ω) ω} ⊆
      {ω : Tape K T | ENNReal.ofReal (Real.exp (θ * bd.B)) ≤
        ∏ j ∈ U, ENNReal.ofReal (Real.exp (θ * (lastExceed μ j (gap hK0 μ j) ω : ℝ)))} := by
    intro ω hω
    dsimp only [Set.mem_setOf_eq] at hω ⊢
    have hsum_gt : bd.B < ∑ j ∈ U, (lastExceed μ j (gap hK0 μ j) ω : ℝ) := by linarith [hdet ω]
    have hprod_eq : ∏ j ∈ U, ENNReal.ofReal (Real.exp (θ * (lastExceed μ j (gap hK0 μ j) ω : ℝ))) =
        ENNReal.ofReal (Real.exp (θ * ∑ j ∈ U, (lastExceed μ j (gap hK0 μ j) ω : ℝ))) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)),
        ← Real.exp_sum, Finset.mul_sum]
    rw [hprod_eq]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hsum_gt) (le_of_lt hθ_pos)))
  let fArm : Fin K → (Fin T → ℝ) → ENNReal := fun j obs =>
    ENNReal.ofReal (Real.exp (θ * (lastExceedArm T (μ j) (gap hK0 μ j) obs : ℝ)))
  have hfArm_meas : ∀ j, Measurable (fArm j) := fun j =>
    ENNReal.measurable_ofReal.comp ((measurable_const.mul
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_lastExceedArm T (μ j) (gap hK0 μ j)))).exp)
  have hprod_meas : Measurable (fun ω : Tape K T =>
      ∏ j ∈ U, ENNReal.ofReal (Real.exp (θ * (lastExceed μ j (gap hK0 μ j) ω : ℝ)))) :=
    Finset.measurable_prod U (fun j _ => (hfArm_meas j).comp
      (measurable_pi_lambda _ (fun r => measurable_pi_apply (j, r))))
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := tapeMeasure K T μ) hprod_meas.aemeasurable
    (ENNReal.ofReal (Real.exp (θ * bd.B)))
  have hlint_prod : ∫⁻ ω, (∏ j ∈ U, ENNReal.ofReal (Real.exp (θ * (lastExceed μ j (gap hK0 μ j) ω : ℝ))))
      ∂(tapeMeasure K T μ) ≤
      ENNReal.ofReal (Real.exp (64 * θ * ∑ j ∈ U, 1 / (gap hK0 μ j) ^ 2)) := by
    have heq : (fun ω : Tape K T => ∏ j ∈ U, ENNReal.ofReal (Real.exp (θ * (lastExceed μ j (gap hK0 μ j) ω : ℝ)))) =
        fun ω => ∏ j ∈ U, fArm j (fun r => ω (j, r)) := rfl
    rw [heq, lintegral_tape_prod_arms μ U fArm hfArm_meas]
    have hper : ∀ j ∈ U, ∫⁻ ω, fArm j (fun r => ω (j, r)) ∂(tapeMeasure K T μ) ≤
        ENNReal.ofReal (Real.exp (64 * θ / (gap hK0 μ j) ^ 2)) := by
      intro j hj
      have hΔj_gt : (2 : ℝ) ^ q * Δ₀ < gap hK0 μ j := hU j hj
      have hΔj_pos : 0 < gap hK0 μ j := lt_trans (by positivity) hΔj_gt
      have hθ_le : θ ≤ (gap hK0 μ j) ^ 2 / 64 := by
        simp only [θ]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (le_of_lt hΔj_gt) 2) (by norm_num)
      exact mgf_lastExceed μ j hΔj_pos hθ_pos hθ_le
    calc ∏ j ∈ U, ∫⁻ ω, fArm j (fun r => ω (j, r)) ∂(tapeMeasure K T μ)
        ≤ ∏ j ∈ U, ENNReal.ofReal (Real.exp (64 * θ / (gap hK0 μ j) ^ 2)) := Finset.prod_le_prod' hper
      _ = ENNReal.ofReal (Real.exp (64 * θ * ∑ j ∈ U, 1 / (gap hK0 μ j) ^ 2)) := by
          rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)),
            ← Real.exp_sum, Finset.mul_sum]
          congr 2; refine Finset.sum_congr rfl (fun j _ => by ring)
  have hexp_le : 64 * θ * (∑ j ∈ U, 1 / (gap hK0 μ j) ^ 2) - θ * bd.B ≤ -(4 * Lq) := by
    have hsub_sum : ∑ j ∈ U, 1 / (gap hK0 μ j) ^ 2 ≤ sumD hK0 μ Δ₀ q := by
      unfold sumD
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => 1 / (gap hK0 μ j) ^ 2) hU_sub_A (fun _ _ _ => by positivity)
      linarith [show 0 ≤ 1 / ((2 : ℝ) ^ q * Δ₀) ^ 2 by positivity]
    have hB_ge_512D : 512 * sumD hK0 μ Δ₀ q * Lq ≤ bd.B := by
      rw [bd.hB_eq]; unfold subCB; linarith [show (0 : ℝ) ≤ (countA hK0 μ Δ₀ q : ℝ) from Nat.cast_nonneg _]
    have hLq1 : 1 ≤ Lq := one_le_gFun _
    have hD_nn : 0 ≤ sumD hK0 μ Δ₀ q := add_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    have h64_le : 64 * ∑ j ∈ U, 1 / (gap hK0 μ j) ^ 2 ≤ bd.B / 2 := by nlinarith
    have hD_ge_inv : 1 / ((2 : ℝ) ^ q * Δ₀) ^ 2 ≤ sumD hK0 μ Δ₀ q := by
      unfold sumD; linarith [Finset.sum_nonneg (s := Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ q * Δ₀ < gap hK0 μ i))
        (f := fun i => 1 / (gap hK0 μ i) ^ 2) (fun _ _ => by positivity)]
    have hB_ge_inv : 512 * Lq / ((2 : ℝ) ^ q * Δ₀) ^ 2 ≤ bd.B := by
      have h1 := mul_le_mul_of_nonneg_left hD_ge_inv (show (0 : ℝ) ≤ 512 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ Lq by linarith)
      have hring : 512 * (1 / ((2 : ℝ) ^ q * Δ₀) ^ 2) * Lq = 512 * Lq / ((2 : ℝ) ^ q * Δ₀) ^ 2 := by ring
      linarith
    have hhalf_ge : 4 * Lq ≤ θ * bd.B / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hB_ge_inv (show (0 : ℝ) ≤ θ / 2 by positivity)
      have hsimp : θ / 2 * (512 * Lq / ((2 : ℝ) ^ q * Δ₀) ^ 2) = 4 * Lq := by
        simp only [θ]; field_simp [show ((2 : ℝ) ^ q * Δ₀) ^ 2 ≠ 0 by positivity]; ring
      linarith
    nlinarith
  have hLq_ge : 2 + (q : ℝ) * Real.log 2 ≤ Lq := by
    have h1 : psi * (T : ℝ) / (29 * bd.B) ≤ psi * (T : ℝ) / (2 * bd.B) :=
      div_le_div_of_nonneg_left (le_of_lt (mul_pos psi_pos hTpos)) (by positivity) (by linarith)
    exact le_trans bd.hLtilde_ge (gFun_mono (div_pos (mul_pos psi_pos hTpos) (by positivity)) h1)
  have hexp4 : Real.exp (-(4 * Lq)) ≤ 1 / (psi ^ 4 * (16 : ℝ) ^ q) := by
    have h1 : Real.exp (-(4 * Lq)) ≤ Real.exp (-(4 * (2 + (q : ℝ) * Real.log 2))) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(4 * (2 + (q : ℝ) * Real.log 2))) = 1 / (psi ^ 4 * (16 : ℝ) ^ q) := by
      rw [Real.exp_neg, one_div]
      congr 1
      have hexp_add : Real.exp (4 * (2 + (q : ℝ) * Real.log 2)) =
          Real.exp (4 * 2) * Real.exp ((q : ℝ) * (4 * Real.log 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_add]
      congr 1
      · unfold psi; rw [← Real.exp_nat_mul]; norm_num
      · have h16 : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; ring
        rw [← h16, ← Real.log_pow, Real.exp_log (by positivity)]
    linarith
  have hmeas_le : tapeMeasure K T μ {ω | 7 * bd.B < setPullSum hK0 U (stop ω) ω} ≤
      ENNReal.ofReal (Real.exp (-(4 * Lq))) := by
    have h1 := le_trans (mul_le_mul_left' (measure_mono hsub_ev) (ENNReal.ofReal (Real.exp (θ * bd.B))))
      (le_trans hmarkov hlint_prod)
    have hpos : ENNReal.ofReal (Real.exp (θ * bd.B)) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
    have htop : ENNReal.ofReal (Real.exp (θ * bd.B)) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc tapeMeasure K T μ {ω | 7 * bd.B < setPullSum hK0 U (stop ω) ω}
        = (ENNReal.ofReal (Real.exp (θ * bd.B)))⁻¹ *
            (ENNReal.ofReal (Real.exp (θ * bd.B)) *
              tapeMeasure K T μ {ω | 7 * bd.B < setPullSum hK0 U (stop ω) ω}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hpos htop, one_mul]
      _ ≤ (ENNReal.ofReal (Real.exp (θ * bd.B)))⁻¹ *
            ENNReal.ofReal (Real.exp (64 * θ * ∑ j ∈ U, 1 / (gap hK0 μ j) ^ 2)) :=
          mul_le_mul_left' h1 _
      _ = ENNReal.ofReal (Real.exp (64 * θ * ∑ j ∈ U, 1 / (gap hK0 μ j) ^ 2 - θ * bd.B)) := by
          rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
            ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), ← Real.exp_add]
          congr 2; ring
      _ ≤ ENNReal.ofReal (Real.exp (-(4 * Lq))) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp_le)
  rw [Measure.real]
  calc (tapeMeasure K T μ {ω | 7 * bd.B < setPullSum hK0 U (stop ω) ω}).toReal
      ≤ (ENNReal.ofReal (Real.exp (-(4 * Lq)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
    _ = Real.exp (-(4 * Lq)) := ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))
    _ ≤ 1 / (psi ^ 4 * (16 : ℝ) ^ q) := hexp4

-- Lemma 5.3: 1-Dimensional Martingale Bound for S_{G_q}.

lemma martingale_group_bound {K T : ℕ} (hK : 2 ≤ K) (_hT : K ≤ T)
    (μ : Fin K → ℝ) (hμ_eq : ∀ i, μ i = -gap (by omega) μ i)
    {Δ₀ v₀ : ℝ} (hΔ₀_pos : 0 < Δ₀) (q : ℕ) :
    (tapeMeasure K T μ).real
      {ω | sigmaStop (by omega) Δ₀ q ω < T ∧
        v₀ < setPullSum (by omega) (groupG (by omega) μ Δ₀ q) (sigmaStop (by omega) Δ₀ q ω) ω} ≤
      Real.exp (-((2 : ℝ) ^ q * Δ₀) ^ 2 * v₀ / 2) := by
  have hK0 : 0 < K := by omega
  set S := hybridScore K T
  set G := groupG hK0 μ Δ₀ q
  have hsub : {ω : Tape K T | sigmaStop hK0 Δ₀ q ω < T ∧ v₀ < setPullSum hK0 G (sigmaStop hK0 Δ₀ q ω) ω} ⊆
      {ω : Tape K T | ∃ t ≤ T, v₀ ≤ martV S hK0 G ω t ∧
        ((2 : ℝ) ^ q * Δ₀) * martV S hK0 G ω t ≤ martM S hK0 μ G ω t} := by
    intro ω ⟨hlt, hv⟩
    set t := sigmaStop hK0 Δ₀ q ω
    have htT : t ≤ T := le_of_lt hlt
    have htK : K ≤ t := sigmaStop_ge_K_of_lt hK0 Δ₀ q ω hlt
    have hmax_lt : maxIdx hK0 ω t < -((2 : ℝ) ^ (q + 1) * Δ₀) := maxIdx_lt_at_sigmaStop hK0 Δ₀ q ω hlt
    refine ⟨t, htT, ?_, ?_⟩
    · rw [martV_eq_sum_counts]; exact le_of_lt hv
    · -- Express martM S hK0 μ G ω t = -∑_{g ∈ G} counts t g * barEta μ ω g (counts t g)
      have hM_eq : martM S hK0 μ G ω t =
          ∑ g ∈ G, -((counts S hK0 ω t g : ℝ) * barEta μ ω g (counts S hK0 ω t g)) := by
        have hstep : ∀ n ≤ T, martM S hK0 μ G ω n =
            ∑ g ∈ G, -(armCenteredSum μ ω g (counts S hK0 ω n g)) := by
          intro n
          induction n with
          | zero => intro _; simp [martM, counts, armCenteredSum]
          | succ n ihn =>
            intro hn
            rw [martM, Finset.sum_range_succ, ← martM, ihn (by omega)]
            set a := action S hK0 ω n
            have hcnt_a : counts S hK0 ω n a < T :=
              lt_of_le_of_lt (counts_le_t S hK0 ω n a) (by omega)
            have hrew : seqReward S hK0 ω n = ω (a, ⟨counts S hK0 ω n a, hcnt_a⟩) := by
              unfold seqReward; dsimp only; simp [a, hcnt_a]
            by_cases haG : a ∈ G
            · rw [if_pos haG, hrew]
              have hdiff : ∀ g ∈ G,
                  -(armCenteredSum μ ω g (counts S hK0 ω (n + 1) g)) =
                    -(armCenteredSum μ ω g (counts S hK0 ω n g)) +
                      if a = g then -(ω (a, ⟨counts S hK0 ω n a, hcnt_a⟩) - μ a) else 0 := by
                intro g _
                have ha_eq : action S hK0 ω n = a := rfl
                rw [counts_succ, ha_eq]
                by_cases hag : a = g
                · subst hag
                  rw [if_pos rfl, if_pos rfl]
                  simp only [armCenteredSum, Finset.sum_range_succ, hcnt_a, ↓reduceDIte]
                  ring
                · rw [if_neg hag, add_zero, if_neg hag, add_zero]
              rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_eq_single a]
              · simp
              · intro g _ hga; simp [hga.symm]
              · intro h; exact absurd haG h
            · rw [if_neg haG, add_zero]
              refine Finset.sum_congr rfl (fun g hg => ?_)
              have hne : a ≠ g := fun h => haG (h ▸ hg)
              rw [counts_succ, if_neg hne, add_zero]
        rw [hstep t htT]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        have hg1 : 1 ≤ counts S hK0 ω t g := counts_pos_of_ge S hK0 ω htK g
        have hgT : counts S hK0 ω t g ≤ T := le_trans (counts_le_t S hK0 ω t g) htT
        rw [armCenteredSum_eq_mul_barEta μ ω g hg1 hgT]
      rw [hM_eq, martV_eq_sum_counts, Finset.mul_sum]
      refine Finset.sum_le_sum (fun g hg => ?_)
      have hg_gap : gap hK0 μ g ≤ (2 : ℝ) ^ q * Δ₀ := (Finset.mem_filter.mp hg).2
      have hsc_le : S.score g (t + 1) (counts S hK0 ω t g) (armObs ω g (counts S hK0 ω t g)) <
          -((2 : ℝ) ^ (q + 1) * Δ₀) :=
        lt_of_le_of_lt (score_le_maxIdx hK0 ω htK g) hmax_lt
      rw [hybridScoreVal_eq] at hsc_le
      have hbon_nn : 0 ≤ Real.sqrt (2 / (counts S hK0 ω t g : ℝ) * fKT K T (t + 1) (counts S hK0 ω t g)) :=
        Real.sqrt_nonneg _
      have hbe_lt : -barEta μ ω g (counts S hK0 ω t g) ≥ (2 : ℝ) ^ q * Δ₀ := by
        unfold barEta
        rw [hμ_eq g]
        have hpow : (2 : ℝ) ^ (q + 1) * Δ₀ = 2 * ((2 : ℝ) ^ q * Δ₀) := by ring
        linarith
      have hcnt_nn : (0 : ℝ) ≤ (counts S hK0 ω t g : ℝ) := Nat.cast_nonneg _
      nlinarith
  have hlin := linear_boundary_bandit S hK0 μ G (b := (2 : ℝ) ^ q * Δ₀) (v₀ := v₀) (by positivity)
  have hring : -(((2 : ℝ) ^ q * Δ₀) ^ 2 * v₀ / 2) = -((2 : ℝ) ^ q * Δ₀) ^ 2 * v₀ / 2 := by ring
  rw [← hring]
  exact le_trans (measureReal_mono hsub) hlin

-- Helper: Clean-clock failure bound (Lemma 5.4) split into Range 1 and Range 2.

private lemma exp_sum_gamma_bound {T : ℕ} (hT : 2 ≤ T) (J2 : ℕ) {aMin x Ltilde : ℝ}
    (hJ2 : (J2 : ℝ) ≤ Real.log (T : ℝ) / Real.log 2)
    (haMin : 0 < aMin) (hx : 0 < x) (hLt : 1 ≤ Ltilde) :
    ∑ j ∈ Finset.range (J2 + 1),
      Real.exp (-((2 : ℝ) ^ ((j : ℝ) / 2)) * (x * Real.sqrt (aMin * Ltilde / 2))) ≤
      2 + log2Plus (min (T : ℝ) (2 / (aMin * x ^ 2 * Ltilde))) := by
  set u0 : ℝ := x * Real.sqrt (aMin * Ltilde / 2)
  have hu0_pos : 0 < u0 := by positivity
  have hu0_sq : u0 ^ 2 = aMin * x ^ 2 * Ltilde / 2 := by
    simp only [u0, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ aMin * Ltilde / 2)]; ring
  have hinv_u0 : 1 / u0 ^ 2 = 2 / (aMin * x ^ 2 * Ltilde) := by
    rw [hu0_sq]; field_simp [ne_of_gt haMin, ne_of_gt hx, show Ltilde ≠ 0 by linarith]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hu1 : 1 ≤ u0
  · have hterm : ∀ j ∈ Finset.range (J2 + 1),
        Real.exp (-((2 : ℝ) ^ ((j : ℝ) / 2)) * u0) ≤ Real.exp (-((2 : ℝ) ^ ((j : ℝ) / 2))) := by
      intro j _
      apply Real.exp_le_exp.mpr
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
      nlinarith
    have h1 := le_trans (Finset.sum_le_sum hterm) (sum_exp_neg_two_pow_half_le (J2 + 1))
    have hnn : 0 ≤ log2Plus (min (T : ℝ) (2 / (aMin * x ^ 2 * Ltilde))) := le_max_left 0 _
    linarith
  · push_neg at hu1
    have hgt1 : 1 < 1 / u0 ^ 2 := by rw [one_lt_div (pow_pos hu0_pos 2)]; nlinarith
    set Lstar : ℝ := Real.log (1 / u0 ^ 2) / Real.log 2
    have hLstar_pos : 0 < Lstar := div_pos (Real.log_pos hgt1) hlog2_pos
    set jstar : ℕ := Nat.ceil Lstar
    have hjstar_ge : Lstar ≤ (jstar : ℝ) := Nat.le_ceil Lstar
    have hjstar_le : (jstar : ℝ) ≤ Lstar + 1 := le_of_lt (Nat.ceil_lt_add_one (le_of_lt hLstar_pos))
    set splitIdx : ℕ := min (J2 + 1) jstar
    have hsplit_sum : ∑ j ∈ Finset.range (J2 + 1), Real.exp (-((2 : ℝ) ^ ((j : ℝ) / 2)) * u0) =
        (∑ j ∈ Finset.range splitIdx, Real.exp (-((2 : ℝ) ^ ((j : ℝ) / 2)) * u0)) +
        (∑ k ∈ Finset.range (J2 + 1 - splitIdx),
          Real.exp (-((2 : ℝ) ^ (((splitIdx + k : ℕ) : ℝ) / 2)) * u0)) := by
      have heq : J2 + 1 = splitIdx + (J2 + 1 - splitIdx) := by omega
      conv_lhs => rw [heq, Finset.sum_range_add]
    rw [hsplit_sum]
    have hhead : ∑ j ∈ Finset.range splitIdx, Real.exp (-((2 : ℝ) ^ ((j : ℝ) / 2)) * u0) ≤
        1 + log2Plus (min (T : ℝ) (2 / (aMin * x ^ 2 * Ltilde))) := by
      have h1 : ∑ j ∈ Finset.range splitIdx, Real.exp (-((2 : ℝ) ^ ((j : ℝ) / 2)) * u0) ≤ (splitIdx : ℝ) := by
        calc ∑ j ∈ Finset.range splitIdx, Real.exp (-((2 : ℝ) ^ ((j : ℝ) / 2)) * u0)
            ≤ ∑ _j ∈ Finset.range splitIdx, (1 : ℝ) := Finset.sum_le_sum (fun j _ => by
              rw [Real.exp_le_one_iff]
              have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) / 2) := le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
              nlinarith)
          _ = (splitIdx : ℝ) := by simp
      have h2 : (splitIdx : ℝ) ≤ 1 + min (Real.log (T : ℝ) / Real.log 2) Lstar := by
        rw [add_min]
        apply le_min
        · have : (splitIdx : ℝ) ≤ (J2 : ℝ) + 1 := by exact_mod_cast Nat.min_le_left (J2 + 1) jstar
          linarith
        · have : (splitIdx : ℝ) ≤ (jstar : ℝ) := by exact_mod_cast Nat.min_le_right (J2 + 1) jstar
          linarith
      have hmin_eq : min (Real.log (T : ℝ) / Real.log 2) Lstar =
          Real.log (min (T : ℝ) (2 / (aMin * x ^ 2 * Ltilde))) / Real.log 2 := by
        rw [← hinv_u0]
        simp only [Lstar]
        by_cases hcmp : (T : ℝ) ≤ 1 / u0 ^ 2
        · rw [min_eq_left hcmp, min_eq_left (div_le_div_of_nonneg_right
            (Real.log_le_log (Nat.cast_pos.mpr (by omega)) hcmp) (le_of_lt hlog2_pos))]
        · push_neg at hcmp
          rw [min_eq_right (le_of_lt hcmp), min_eq_right (div_le_div_of_nonneg_right
            (Real.log_le_log (by positivity) (le_of_lt hcmp)) (le_of_lt hlog2_pos))]
      rw [hmin_eq] at h2
      have hle_lp : Real.log (min (T : ℝ) (2 / (aMin * x ^ 2 * Ltilde))) / Real.log 2 ≤
          log2Plus (min (T : ℝ) (2 / (aMin * x ^ 2 * Ltilde))) := le_max_right 0 _
      linarith
    have htail : ∑ k ∈ Finset.range (J2 + 1 - splitIdx),
        Real.exp (-((2 : ℝ) ^ (((splitIdx + k : ℕ) : ℝ) / 2)) * u0) ≤ 1 := by
      by_cases hrem : J2 + 1 ≤ jstar
      · have h0 : J2 + 1 - splitIdx = 0 := by simp only [splitIdx]; omega
        rw [h0]; simp
      · have hsp : splitIdx = jstar := by simp only [splitIdx]; omega
        rw [hsp]
        have hterm : ∀ k ∈ Finset.range (J2 + 1 - jstar),
            Real.exp (-((2 : ℝ) ^ (((jstar + k : ℕ) : ℝ) / 2)) * u0) ≤
              Real.exp (-((2 : ℝ) ^ ((k : ℝ) / 2))) := by
          intro k _
          apply Real.exp_le_exp.mpr
          have hmul : (2 : ℝ) ^ (((jstar + k : ℕ) : ℝ) / 2) =
              (2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ ((jstar : ℝ) / 2) := by
            have : (((jstar + k : ℕ) : ℝ) / 2) = (k : ℝ) / 2 + (jstar : ℝ) / 2 := by push_cast; ring
            rw [this, Real.rpow_add (by norm_num)]
          rw [hmul]
          have hge1 : 1 ≤ (2 : ℝ) ^ ((jstar : ℝ) / 2) * u0 := by
            have hpow_ge : 1 / u0 ≤ (2 : ℝ) ^ ((jstar : ℝ) / 2) := by
              have h1 : (2 : ℝ) ^ (Lstar / 2) = 1 / u0 := by
                rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
                have hexp : Real.log 2 * (Lstar / 2) = Real.log (1 / u0) := by
                  simp only [Lstar]
                  have hlog : Real.log (1 / u0 ^ 2) = 2 * Real.log (1 / u0) := by
                    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]; ring
                  rw [hlog]; field_simp [ne_of_gt hlog2_pos]
                rw [hexp, Real.exp_log (by positivity)]
              rw [← h1]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            have := mul_le_mul_of_nonneg_right hpow_ge (le_of_lt hu0_pos)
            rwa [one_div_mul_cancel (ne_of_gt hu0_pos)] at this
          have hkp : (0 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
          nlinarith
        exact le_trans (Finset.sum_le_sum hterm) (sum_exp_neg_two_pow_half_le (J2 + 1 - jstar))
    linarith

private lemma clean_clock_range1_bound {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (μ : Fin K → ℝ) (iStar : Fin K)
    {Δ₀ W : ℝ} (hΔ₀_pos : 0 < Δ₀) (hW_pos : 0 < W) (q : ℕ)
    (bd : BudgetData T (countA (by omega) μ Δ₀ q) (sumD (by omega) μ Δ₀ q) Δ₀ W q) :
    let x : ℝ := (2 : ℝ) ^ (q + 1) * Δ₀
    let sStar : ℝ := 29 * bd.B / (K : ℝ)
    let R1 : Set (Tape K T) := {ω | ∃ s ∈ Finset.Icc 1 T, (s : ℝ) ≤ sStar ∧
      (s : ℝ) * x + Real.sqrt (2 * (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) <
        -armCenteredSum μ ω iStar s}
    (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (tapeMeasure K T μ).real R1 ≤
      160 * subM0 / (Real.exp 1 * (2 + (q : ℝ) * Real.log 2) ^ 3) * W := by
  intro x sStar R1
  have hK0 : 0 < K := by omega
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK0
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hB_pos : 0 < bd.B := by linarith [bd.hB_ge_one]
  have hx_pos : 0 < x := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2ql_pos : 0 < 2 + (q : ℝ) * Real.log 2 := by positivity
  by_cases hsStar1 : sStar < 1
  · have hemp : R1 = ∅ := by
      ext ω; simp only [R1, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro s hs hle _
      have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hs).1
      linarith
    rw [hemp, measureReal_empty, mul_zero]
    have hM0_pos : (0 : ℝ) < subM0 := by unfold subM0; norm_num
    positivity
  · push_neg at hsStar1
    set J1 : ℕ := Nat.log 2 (Nat.floor sStar) + 1
    let B1 : ℕ → Set (Tape K T) := fun j =>
      {ω | ∃ s ∈ Finset.Icc 1 T, (2 : ℝ) ^ j ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * (2 : ℝ) ^ j ∧
        (s : ℝ) * x + Real.sqrt (2 * (s : ℝ) * gFun (psi * (T : ℝ) / ((K * 2 ^ (j + 1) : ℕ) : ℝ))) <
          -armCenteredSum μ ω iStar s}
    have hR1_cov : R1 ⊆ ⋃ j ∈ Finset.range J1, B1 j := by
      intro ω ⟨s, hs, hss, hcross⟩
      have hsIcc := Finset.mem_Icc.mp hs
      have hs_fl : s ≤ Nat.floor sStar := Nat.le_floor hss
      set j := Nat.log 2 s
      have hjJ1 : j ∈ Finset.range J1 :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hs_fl))
      refine Set.mem_biUnion hjJ1 ⟨s, hs, ?_, ?_, ?_⟩
      · exact_mod_cast Nat.pow_log_le_self 2 (by omega : s ≠ 0)
      · have hlt : s < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
        have : (s : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast le_of_lt hlt
        simpa [pow_succ, mul_comm] using this
      · have hs_le_pow : s ≤ 2 ^ (j + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) s)
        have hKs_pos : (0 : ℝ) < ((K * s : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hK0 hsIcc.1
        have hK2_pos : (0 : ℝ) < ((K * 2 ^ (j + 1) : ℕ) : ℝ) := by positivity
        have hK_le : ((K * s : ℕ) : ℝ) ≤ ((K * 2 ^ (j + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left K hs_le_pow
        have hg_le := gFun_mono (div_pos (mul_pos psi_pos hTpos) hK2_pos)
          (div_le_div_of_nonneg_left (le_of_lt (mul_pos psi_pos hTpos)) hKs_pos hK_le)
        have hsq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg_le (by positivity : 0 ≤ 2 * (s : ℝ)))
        linarith
    have hfl_pos : 1 ≤ Nat.floor sStar := Nat.le_floor (by simpa using hsStar1)
    have hB1_bd : ∀ j ∈ Finset.range J1,
        (tapeMeasure K T μ).real (B1 j) ≤
          (5 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ) * (2 + (q : ℝ) * Real.log 2) ^ 3)) * (2 : ℝ) ^ (j + 1) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have h2j_le : (2 : ℝ) ^ j ≤ sStar := by
        have h1 : 2 ^ j ≤ Nat.floor sStar := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          (Nat.pow_log_le_self 2 (by omega : Nat.floor sStar ≠ 0))
        exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
      have hK2j_le : ((K * 2 ^ (j + 1) : ℕ) : ℝ) ≤ 58 * bd.B := by
        have h1 : (K : ℝ) * sStar = 29 * bd.B := by simp only [sStar]; field_simp [ne_of_gt hKpos]
        push_cast; have : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by ring
        rw [this]; nlinarith
      set arg : ℝ := psi * (T : ℝ) / ((K * 2 ^ (j + 1) : ℕ) : ℝ)
      have harg_ge : Real.exp 1 * (2 : ℝ) ^ q ≤ arg := by
        have hden_pos : (0 : ℝ) < ((K * 2 ^ (j + 1) : ℕ) : ℝ) := by positivity
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt_2713]
        have h1 : 58 * bd.B * (2 : ℝ) ^ q ≤ 2 * (T : ℝ) := by
          have := (le_div_iff₀ (show (0 : ℝ) < 29 * (2 : ℝ) ^ q by positivity)).mp bd.hB_le_hi
          linarith
        have hpsi : psi = Real.exp 1 * Real.exp 1 := by unfold psi; rw [← Real.exp_add]; norm_num
        rw [show arg = psi * (T : ℝ) / ((K * 2 ^ (j + 1) : ℕ) : ℝ) from rfl, le_div_iff₀ hden_pos, hpsi]
        have h2 : ((K * 2 ^ (j + 1) : ℕ) : ℝ) * (2 : ℝ) ^ q ≤ 2 * (T : ℝ) := by
          have := mul_le_mul_of_nonneg_right hK2j_le (show (0 : ℝ) ≤ (2 : ℝ) ^ q by positivity)
          linarith
        have h3 : Real.exp 1 * ((K * 2 ^ (j + 1) : ℕ) : ℝ) * (2 : ℝ) ^ q ≤ Real.exp 1 * (2 * (T : ℝ)) := by
          have := mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos 1))
          linarith
        have h4 : Real.exp 1 * (2 * (T : ℝ)) ≤ Real.exp 1 * Real.exp 1 * (T : ℝ) := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he1 (le_of_lt hTpos)) (le_of_lt (Real.exp_pos 1))
          linarith
        linarith
      have harg_ge_e : Real.exp 1 ≤ arg := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
        nlinarith [Real.exp_pos 1]
      have hlog_ge : 1 + (q : ℝ) * Real.log 2 ≤ Real.log arg := by
        have h1 : 1 + (q : ℝ) * Real.log 2 = Real.log (Real.exp 1 * (2 : ℝ) ^ q) := by
          rw [Real.log_mul (ne_of_gt (Real.exp_pos 1)) (by positivity), Real.log_exp, Real.log_pow]
        rw [h1]
        exact Real.log_le_log (mul_pos (Real.exp_pos 1) (by positivity)) harg_ge
      set Lj : ℝ := gFun arg
      have hpeel := sharpened_dyadic_peeling (T := T) μ iStar (a := (2 : ℝ) ^ j) (L := Lj) (x := x)
        (one_le_pow₀ (by norm_num)) (one_le_gFun arg) (le_of_lt hx_pos)
      have hdrop : Real.exp (-((2 : ℝ) ^ j * x ^ 2 / 4 + x * Real.sqrt ((2 : ℝ) ^ j * Lj / 2))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have h1 : 0 ≤ (2 : ℝ) ^ j * x ^ 2 / 4 := by positivity
        have h2 : 0 ≤ x * Real.sqrt ((2 : ℝ) ^ j * Lj / 2) := by positivity
        linarith
      have hlp : logPlus arg = Real.log arg := logPlus_eq_log_of_ge_exp harg_ge_e
      have h1L : 1 + Lj ≤ 5 * (1 + Real.log arg) := by
        have := one_add_gFun_le arg; rwa [hlp] at this
      have harg_pos : 0 < arg := lt_of_lt_of_le (Real.exp_pos 1) harg_ge_e
      have h1pos : 0 < 1 + Real.log arg := by linarith [show 0 ≤ (q : ℝ) * Real.log 2 by positivity]
      have hexpL : Real.exp (-Lj) = arg⁻¹ * ((1 + Real.log arg) ^ (4 : ℕ))⁻¹ := by
        simp only [Lj, gFun, hlp]
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log harg_pos, Real.exp_neg]
        congr 2
        rw [show (4 : ℝ) * Real.log (1 + Real.log arg) = Real.log ((1 + Real.log arg) ^ (4 : ℕ)) by
          rw [Real.log_pow]; norm_num]
        exact Real.exp_log (pow_pos h1pos 4)
      have hpow_le : (1 + Real.log arg) * ((1 + Real.log arg) ^ (4 : ℕ))⁻¹ ≤
          1 / (2 + (q : ℝ) * Real.log 2) ^ 3 := by
        have h1 : (1 + Real.log arg) * ((1 + Real.log arg) ^ (4 : ℕ))⁻¹ = 1 / (1 + Real.log arg) ^ 3 := by
          field_simp [ne_of_gt h1pos]
        rw [h1]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith) 3)
      have hinv : arg⁻¹ = ((K : ℝ) * (2 : ℝ) ^ (j + 1)) / (psi * (T : ℝ)) := by
        simp only [arg, inv_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hLj_nn : 0 ≤ 1 + Lj := by linarith [one_le_gFun arg]
      calc (tapeMeasure K T μ).real (B1 j)
          ≤ Real.exp 1 * (1 + Lj) * Real.exp (-Lj) * 1 :=
            le_trans hpeel (mul_le_mul_of_nonneg_left hdrop (by positivity))
        _ = Real.exp 1 * (1 + Lj) * Real.exp (-Lj) := mul_one _
        _ ≤ Real.exp 1 * (5 * (1 + Real.log arg)) * (arg⁻¹ * ((1 + Real.log arg) ^ (4 : ℕ))⁻¹) := by
            rw [← hexpL]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1L (le_of_lt (Real.exp_pos 1)))
              (le_of_lt (Real.exp_pos _))
        _ = 5 * Real.exp 1 * arg⁻¹ * ((1 + Real.log arg) * ((1 + Real.log arg) ^ (4 : ℕ))⁻¹) := by ring
        _ ≤ 5 * Real.exp 1 * arg⁻¹ * (1 / (2 + (q : ℝ) * Real.log 2) ^ 3) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (5 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ) * (2 + (q : ℝ) * Real.log 2) ^ 3)) * (2 : ℝ) ^ (j + 1) := by
            rw [hinv]
            field_simp [ne_of_gt psi_pos, ne_of_gt hTpos, ne_of_gt h2ql_pos]
    have hgeom_2 : ∑ j ∈ Finset.range J1, (2 : ℝ) ^ (j + 1) ≤ 4 * sStar := by
      have hsum : ∑ j ∈ Finset.range J1, (2 : ℝ) ^ (j + 1) = 2 * ((2 : ℝ) ^ J1 - 1) := by
        have h1 : ∑ j ∈ Finset.range J1, (2 : ℝ) ^ (j + 1) = 2 * ∑ j ∈ Finset.range J1, (2 : ℝ) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [h1, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
        ring
      rw [hsum]
      have hpow : (2 : ℝ) ^ J1 ≤ 2 * sStar := by
        have h1 : 2 ^ J1 = 2 * 2 ^ (Nat.log 2 (Nat.floor sStar)) := by simp only [J1]; ring
        have h2 : 2 ^ (Nat.log 2 (Nat.floor sStar)) ≤ Nat.floor sStar :=
          Nat.pow_log_le_self 2 (by omega)
        have h2r : (2 : ℝ) ^ (Nat.log 2 (Nat.floor sStar)) ≤ (Nat.floor sStar : ℝ) := by
          have := Nat.cast_le (α := ℝ).mpr h2; simpa using this
        have h3 : (Nat.floor sStar : ℝ) ≤ sStar := Nat.floor_le (by positivity)
        have h1r : (2 : ℝ) ^ J1 = 2 * (2 : ℝ) ^ (Nat.log 2 (Nat.floor sStar)) := by
          have := congrArg (Nat.cast (R := ℝ)) h1; simpa using this
        linarith
      linarith
    have hR1_prob : (tapeMeasure K T μ).real R1 ≤
        580 * Real.exp 1 * bd.B / (psi * (T : ℝ) * (2 + (q : ℝ) * Real.log 2) ^ 3) := by
      calc (tapeMeasure K T μ).real R1
          ≤ (tapeMeasure K T μ).real (⋃ j ∈ Finset.range J1, B1 j) := measureReal_mono hR1_cov
        _ ≤ ∑ j ∈ Finset.range J1, (tapeMeasure K T μ).real (B1 j) := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ j ∈ Finset.range J1,
              (5 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ) * (2 + (q : ℝ) * Real.log 2) ^ 3)) * (2 : ℝ) ^ (j + 1) :=
            Finset.sum_le_sum hB1_bd
        _ = (5 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ) * (2 + (q : ℝ) * Real.log 2) ^ 3)) *
              ∑ j ∈ Finset.range J1, (2 : ℝ) ^ (j + 1) := by rw [← Finset.mul_sum]
        _ ≤ (5 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ) * (2 + (q : ℝ) * Real.log 2) ^ 3)) * (4 * sStar) :=
            mul_le_mul_of_nonneg_left hgeom_2 (div_nonneg (by positivity)
              (mul_nonneg (mul_nonneg (le_of_lt psi_pos) (le_of_lt hTpos)) (pow_nonneg (le_of_lt h2ql_pos) 3)))
        _ = 580 * Real.exp 1 * bd.B / (psi * (T : ℝ) * (2 + (q : ℝ) * Real.log 2) ^ 3) := by
            simp only [sStar]
            field_simp [ne_of_gt hKpos, ne_of_gt psi_pos, ne_of_gt hTpos, ne_of_gt h2ql_pos]
            ring
    have h2qB : (2 : ℝ) ^ q * Δ₀ * bd.B ≤ subM0 / 29 * W := by
      have h1 := (le_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ q * Δ₀ by positivity)).mp bd.hB_le_W
      have hM0_eq : 1 + 9 * subCB * subCg = subM0 / 29 := by unfold subCB subCg subM0; norm_num
      rw [hM0_eq] at h1
      linarith
    calc (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (tapeMeasure K T μ).real R1
        ≤ (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) *
            (580 * Real.exp 1 * bd.B / (psi * (T : ℝ) * (2 + (q : ℝ) * Real.log 2) ^ 3)) :=
          mul_le_mul_of_nonneg_left hR1_prob (by positivity)
      _ = (8 * 580 / (Real.exp 1 * (2 + (q : ℝ) * Real.log 2) ^ 3)) * ((2 : ℝ) ^ q * Δ₀ * bd.B) := by
          have hpsi : psi = Real.exp 1 * Real.exp 1 := by unfold psi; rw [← Real.exp_add]; norm_num
          rw [hpsi]
          have h2q3 : (2 : ℝ) ^ (q + 3) = 8 * (2 : ℝ) ^ q := by ring
          rw [h2q3]
          field_simp [ne_of_gt (Real.exp_pos 1), ne_of_gt hTpos, ne_of_gt h2ql_pos]
      _ ≤ (8 * 580 / (Real.exp 1 * (2 + (q : ℝ) * Real.log 2) ^ 3)) * (subM0 / 29 * W) :=
          mul_le_mul_of_nonneg_left h2qB (div_nonneg (by positivity)
            (mul_nonneg (le_of_lt (Real.exp_pos 1)) (pow_nonneg (le_of_lt h2ql_pos) 3)))
      _ = 160 * subM0 / (Real.exp 1 * (2 + (q : ℝ) * Real.log 2) ^ 3) * W := by ring

private lemma clean_clock_range2_prob {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (μ : Fin K → ℝ) (iStar : Fin K)
    {Δ₀ W : ℝ} (hΔ₀_pos : 0 < Δ₀) (q : ℕ)
    (bd : BudgetData T (countA (by omega) μ Δ₀ q) (sumD (by omega) μ Δ₀ q) Δ₀ W q) :
    let x : ℝ := (2 : ℝ) ^ (q + 1) * Δ₀
    let Ltilde : ℝ := gFun (psi * (T : ℝ) / (29 * bd.B))
    let B29 : ℝ := 29 * bd.B
    let aMin : ℝ := max 1 (B29 / (K : ℝ))
    let R2 : Set (Tape K T) := {ω | ∃ s ∈ Finset.Icc 1 T, aMin ≤ (s : ℝ) ∧ (s : ℝ) ≤ B29 ∧
      (s : ℝ) * x + Real.sqrt (2 * (s : ℝ) * Ltilde) < -armCenteredSum μ ω iStar s}
    let yq : ℝ := Real.log (psi * (T : ℝ) / B29)
    let Γ : ℝ := 2 + log2Plus (min (T : ℝ) (2 / (aMin * x ^ 2 * Ltilde)))
    (tapeMeasure K T μ).real R2 ≤
      5 * Real.exp 1 * B29 / (psi * (T : ℝ) * (1 + yq) ^ 3) * Γ := by
  intro x Ltilde B29 aMin R2 yq Γ
  have hK0 : 0 < K := by omega
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK0
  have hT2 : 2 ≤ T := by omega
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hB_pos : 0 < bd.B := by linarith [bd.hB_ge_one]
  have hx_pos : 0 < x := by positivity
  set sStar : ℝ := B29 / (K : ℝ)
  have hB29_ge1 : 1 ≤ B29 := by simp only [B29]; linarith [bd.hB_ge_one]
  have haMin_ge1 : 1 ≤ aMin := le_max_left 1 sStar
  have haMin_le_B29 : aMin ≤ B29 := max_le hB29_ge1 (div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ K)))
  set ratio : ℝ := B29 / aMin
  have hratio_ge1 : 1 ≤ ratio := (one_le_div (by linarith)).mpr haMin_le_B29
  have hratio_le_T : ratio ≤ (T : ℝ) := by
    have ha_ge : sStar ≤ aMin := le_max_right 1 sStar
    have hsStar_pos : 0 < sStar := by positivity
    calc ratio = B29 / aMin := rfl
      _ ≤ B29 / sStar := div_le_div_of_nonneg_left (by positivity) hsStar_pos ha_ge
      _ = (K : ℝ) := by simp only [sStar]; field_simp [ne_of_gt hKpos, show B29 ≠ 0 by linarith]
      _ ≤ (T : ℝ) := Nat.cast_le.mpr hT
  set J2 : ℕ := Nat.floor (Real.log ratio / Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ2_le : (J2 : ℝ) ≤ Real.log (T : ℝ) / Real.log 2 :=
    le_trans (Nat.floor_le (div_nonneg (Real.log_nonneg hratio_ge1) (le_of_lt hlog2_pos)))
      (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hratio_le_T) (le_of_lt hlog2_pos))
  let B2 : ℕ → Set (Tape K T) := fun j =>
    {ω | ∃ s ∈ Finset.Icc 1 T, aMin * (2 : ℝ) ^ j ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * (aMin * (2 : ℝ) ^ j) ∧
      (s : ℝ) * x + Real.sqrt (2 * (s : ℝ) * Ltilde) < -armCenteredSum μ ω iStar s}
  have hR2_cov : R2 ⊆ ⋃ j ∈ Finset.range (J2 + 1), B2 j := by
    intro ω ⟨s, hs, hsa, hsB, hcross⟩
    have hsr_ge1 : 1 ≤ (s : ℝ) / aMin := (one_le_div (by linarith)).mpr hsa
    have hsr_le : (s : ℝ) / aMin ≤ ratio := div_le_div_of_nonneg_right hsB (by linarith)
    set j : ℕ := Nat.floor (Real.log ((s : ℝ) / aMin) / Real.log 2)
    have hj_le_J2 : j ≤ J2 := Nat.floor_mono
      (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hsr_le) (le_of_lt hlog2_pos))
    refine Set.mem_biUnion (Finset.mem_range.mpr (by omega : j < J2 + 1)) ⟨s, hs, ?_, ?_, hcross⟩
    · have hle := Nat.floor_le (div_nonneg (Real.log_nonneg hsr_ge1) (le_of_lt hlog2_pos))
      have hpow : (2 : ℝ) ^ j ≤ (s : ℝ) / aMin := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        rw [← Real.exp_log (show (0 : ℝ) < (s : ℝ) / aMin by linarith)]
        apply Real.exp_le_exp.mpr
        have := (le_div_iff₀ hlog2_pos).mp hle
        linarith
      exact (le_div_iff₀ (show 0 < aMin by linarith)).mp hpow |> fun h => by linarith
    · have hlt : Real.log ((s : ℝ) / aMin) / Real.log 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hpow : (s : ℝ) / aMin ≤ (2 : ℝ) ^ (j + 1) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        rw [← Real.exp_log (show (0 : ℝ) < (s : ℝ) / aMin by linarith)]
        apply Real.exp_le_exp.mpr
        have := (div_lt_iff₀ hlog2_pos).mp hlt
        push_cast; linarith
      have := (div_le_iff₀ (show 0 < aMin by linarith)).mp hpow
      have h2j : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by ring
      rw [h2j] at this
      linarith only [this]
  have harg_ge_exp2 : Real.exp 2 ≤ psi * (T : ℝ) / B29 := by
    have h1 : 29 * bd.B * (2 : ℝ) ^ q ≤ (T : ℝ) := by
      have := (le_div_iff₀ (show (0 : ℝ) < 29 * (2 : ℝ) ^ q by positivity)).mp bd.hB_le_hi; linarith
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
    have h29 : 29 * bd.B ≤ (T : ℝ) := by nlinarith only [h1, h2, hB_pos]
    rw [le_div_iff₀ (by positivity)]
    simp only [B29]; unfold psi; nlinarith only [Real.exp_pos 2, h29]
  have hyq_ge : 2 + (q : ℝ) * Real.log 2 ≤ yq := by
    have h1 : psi * (2 : ℝ) ^ q ≤ psi * (T : ℝ) / B29 := by
      rw [le_div_iff₀ (by positivity)]
      have h2 := (le_div_iff₀ (show (0 : ℝ) < 29 * (2 : ℝ) ^ q by positivity)).mp bd.hB_le_hi
      simp only [B29]
      have := mul_le_mul_of_nonneg_left (show bd.B * (29 * (2 : ℝ) ^ q) ≤ (T : ℝ) from h2) (le_of_lt psi_pos)
      linarith
    have h2 : 2 + (q : ℝ) * Real.log 2 = Real.log (psi * (2 : ℝ) ^ q) := by
      rw [psi, Real.log_mul (ne_of_gt (Real.exp_pos 2)) (by positivity), Real.log_exp, Real.log_pow]
    rw [h2]
    exact Real.log_le_log (mul_pos psi_pos (by positivity)) h1
  have h1yq_pos : 0 < 1 + yq := by linarith [show 0 ≤ (q : ℝ) * Real.log 2 by positivity]
  have hpref : Real.exp 1 * (1 + Ltilde) * Real.exp (-Ltilde) ≤
      5 * Real.exp 1 * B29 / (psi * (T : ℝ) * (1 + yq) ^ 3) := by
    have harg_ge_e : Real.exp 1 ≤ psi * (T : ℝ) / B29 :=
      le_trans (Real.exp_le_exp.mpr (by norm_num)) harg_ge_exp2
    have hlp : logPlus (psi * (T : ℝ) / B29) = yq := logPlus_eq_log_of_ge_exp harg_ge_e
    have h1L : 1 + Ltilde ≤ 5 * (1 + yq) := by
      have := one_add_gFun_le (psi * (T : ℝ) / B29); rwa [hlp] at this
    have hexpL : Real.exp (-Ltilde) = (psi * (T : ℝ) / B29)⁻¹ * ((1 + yq) ^ (4 : ℕ))⁻¹ := by
      have hLt_eq : Ltilde = gFun (psi * (T : ℝ) / B29) := rfl
      rw [hLt_eq, gFun, hlp, neg_add, Real.exp_add, Real.exp_neg,
        Real.exp_log (div_pos (mul_pos psi_pos hTpos) (by positivity)), Real.exp_neg]
      congr 2
      rw [show (4 : ℝ) * Real.log (1 + yq) = Real.log ((1 + yq) ^ (4 : ℕ)) by rw [Real.log_pow]; norm_num]
      exact Real.exp_log (pow_pos h1yq_pos 4)
    have hpow_eq : (1 + yq) * ((1 + yq) ^ (4 : ℕ))⁻¹ = 1 / (1 + yq) ^ 3 := by
      field_simp [ne_of_gt h1yq_pos]
    calc Real.exp 1 * (1 + Ltilde) * Real.exp (-Ltilde)
        ≤ Real.exp 1 * (5 * (1 + yq)) * ((psi * (T : ℝ) / B29)⁻¹ * ((1 + yq) ^ (4 : ℕ))⁻¹) := by
          rw [← hexpL]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1L (le_of_lt (Real.exp_pos 1)))
            (le_of_lt (Real.exp_pos _))
      _ = 5 * Real.exp 1 * (psi * (T : ℝ) / B29)⁻¹ * ((1 + yq) * ((1 + yq) ^ (4 : ℕ))⁻¹) := by ring
      _ = 5 * Real.exp 1 * B29 / (psi * (T : ℝ) * (1 + yq) ^ 3) := by
          rw [hpow_eq, inv_div]
          field_simp [ne_of_gt psi_pos, ne_of_gt hTpos, ne_of_gt h1yq_pos]
  have hB2_bd : ∀ j ∈ Finset.range (J2 + 1),
      (tapeMeasure K T μ).real (B2 j) ≤
        (5 * Real.exp 1 * B29 / (psi * (T : ℝ) * (1 + yq) ^ 3)) *
          Real.exp (-((2 : ℝ) ^ ((j : ℝ) / 2)) * (x * Real.sqrt (aMin * Ltilde / 2))) := by
    intro j _
    have haj : 1 ≤ aMin * (2 : ℝ) ^ j := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); nlinarith
    have hpeel := sharpened_dyadic_peeling (T := T) μ iStar (a := aMin * (2 : ℝ) ^ j) (L := Ltilde) (x := x)
      haj (one_le_gFun _) (le_of_lt hx_pos)
    have hsq_eq : Real.sqrt (aMin * (2 : ℝ) ^ j * Ltilde / 2) =
        (2 : ℝ) ^ ((j : ℝ) / 2) * Real.sqrt (aMin * Ltilde / 2) := by
      have h1 : aMin * (2 : ℝ) ^ j * Ltilde / 2 = (2 : ℝ) ^ j * (aMin * Ltilde / 2) := by ring
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2; ring
    have hdrop : Real.exp (-(aMin * (2 : ℝ) ^ j * x ^ 2 / 4 + x * Real.sqrt (aMin * (2 : ℝ) ^ j * Ltilde / 2))) ≤
        Real.exp (-((2 : ℝ) ^ ((j : ℝ) / 2)) * (x * Real.sqrt (aMin * Ltilde / 2))) := by
      apply Real.exp_le_exp.mpr
      rw [hsq_eq]
      have hnn : 0 ≤ aMin * (2 : ℝ) ^ j * x ^ 2 / 4 := by positivity
      linarith
    have hLt_nn : 0 ≤ 1 + Ltilde := by linarith [one_le_gFun (psi * (T : ℝ) / B29)]
    exact le_trans hpeel (le_trans (mul_le_mul_of_nonneg_left hdrop (by positivity))
      (mul_le_mul_of_nonneg_right hpref (le_of_lt (Real.exp_pos _))))
  have hΓ_nn : 0 ≤ Γ := by
    have hlp_nn : 0 ≤ log2Plus (min (T : ℝ) (2 / (aMin * x ^ 2 * Ltilde))) := le_max_left 0 _
    linarith only [hlp_nn]
  have hR2_prob : (tapeMeasure K T μ).real R2 ≤
      5 * Real.exp 1 * B29 / (psi * (T : ℝ) * (1 + yq) ^ 3) * Γ := by
    have hcoef_nn : 0 ≤ 5 * Real.exp 1 * B29 / (psi * (T : ℝ) * (1 + yq) ^ 3) :=
      div_nonneg (by positivity) (mul_nonneg (mul_nonneg (le_of_lt psi_pos) (le_of_lt hTpos)) (pow_nonneg (le_of_lt h1yq_pos) 3))
    calc (tapeMeasure K T μ).real R2
        ≤ (tapeMeasure K T μ).real (⋃ j ∈ Finset.range (J2 + 1), B2 j) := measureReal_mono hR2_cov
      _ ≤ ∑ j ∈ Finset.range (J2 + 1), (tapeMeasure K T μ).real (B2 j) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ Finset.range (J2 + 1), (5 * Real.exp 1 * B29 / (psi * (T : ℝ) * (1 + yq) ^ 3)) *
            Real.exp (-((2 : ℝ) ^ ((j : ℝ) / 2)) * (x * Real.sqrt (aMin * Ltilde / 2))) :=
          Finset.sum_le_sum hB2_bd
      _ = (5 * Real.exp 1 * B29 / (psi * (T : ℝ) * (1 + yq) ^ 3)) *
            ∑ j ∈ Finset.range (J2 + 1),
              Real.exp (-((2 : ℝ) ^ ((j : ℝ) / 2)) * (x * Real.sqrt (aMin * Ltilde / 2))) := by
          rw [← Finset.mul_sum]
      _ ≤ (5 * Real.exp 1 * B29 / (psi * (T : ℝ) * (1 + yq) ^ 3)) * Γ :=
          mul_le_mul_of_nonneg_left
            (exp_sum_gamma_bound hT2 J2 hJ2_le (by linarith) hx_pos (one_le_gFun _)) hcoef_nn
  exact hR2_prob

private lemma clean_clock_range2_bound {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (μ : Fin K → ℝ) (iStar : Fin K)
    {Δ₀ W : ℝ} (hΔ₀_pos : 0 < Δ₀) (hW_pos : 0 < W) (q : ℕ)
    (bd : BudgetData T (countA (by omega) μ Δ₀ q) (sumD (by omega) μ Δ₀ q) Δ₀ W q) :
    let x : ℝ := (2 : ℝ) ^ (q + 1) * Δ₀
    let Ltilde : ℝ := gFun (psi * (T : ℝ) / (29 * bd.B))
    let B29 : ℝ := 29 * bd.B
    let aMin : ℝ := max 1 (B29 / (K : ℝ))
    let R2 : Set (Tape K T) := {ω | ∃ s ∈ Finset.Icc 1 T, aMin ≤ (s : ℝ) ∧ (s : ℝ) ≤ B29 ∧
      (s : ℝ) * x + Real.sqrt (2 * (s : ℝ) * Ltilde) < -armCenteredSum μ ω iStar s}
    (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (tapeMeasure K T μ).real R2 ≤
      580 * (900 * subCB + 6) / (Real.exp 1 * (3 + (q : ℝ) * Real.log 2) ^ 2) * W := by
  intro x Ltilde B29 aMin R2
  have hK0 : 0 < K := by omega
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK0
  have hT2 : 2 ≤ T := by omega
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hB_pos : 0 < bd.B := by linarith [bd.hB_ge_one]
  have hx_pos : 0 < x := by positivity
  set sStar : ℝ := B29 / (K : ℝ)
  have hB29_ge1 : 1 ≤ B29 := by simp only [B29]; linarith [bd.hB_ge_one]
  have haMin_ge1 : 1 ≤ aMin := le_max_left 1 sStar
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set yq : ℝ := Real.log (psi * (T : ℝ) / B29)
  have harg_ge_exp2 : Real.exp 2 ≤ psi * (T : ℝ) / B29 := by
    have h1 : 29 * bd.B * (2 : ℝ) ^ q ≤ (T : ℝ) := by
      have := (le_div_iff₀ (show (0 : ℝ) < 29 * (2 : ℝ) ^ q by positivity)).mp bd.hB_le_hi; linarith
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
    have h29 : 29 * bd.B ≤ (T : ℝ) := by nlinarith only [h1, h2, hB_pos]
    rw [le_div_iff₀ (by positivity)]
    simp only [B29]; unfold psi; nlinarith only [Real.exp_pos 2, h29]
  have hyq_ge : 2 + (q : ℝ) * Real.log 2 ≤ yq := by
    have h1 : psi * (2 : ℝ) ^ q ≤ psi * (T : ℝ) / B29 := by
      rw [le_div_iff₀ (by positivity)]
      have h2 := (le_div_iff₀ (show (0 : ℝ) < 29 * (2 : ℝ) ^ q by positivity)).mp bd.hB_le_hi
      simp only [B29]
      have := mul_le_mul_of_nonneg_left (show bd.B * (29 * (2 : ℝ) ^ q) ≤ (T : ℝ) from h2) (le_of_lt psi_pos)
      linarith
    have h2 : 2 + (q : ℝ) * Real.log 2 = Real.log (psi * (2 : ℝ) ^ q) := by
      rw [psi, Real.log_mul (ne_of_gt (Real.exp_pos 2)) (by positivity), Real.log_exp, Real.log_pow]
    rw [h2]
    exact Real.log_le_log (mul_pos psi_pos (by positivity)) h1
  have h1yq_pos : 0 < 1 + yq := by linarith [show 0 ≤ (q : ℝ) * Real.log 2 by positivity]
  set Γ : ℝ := 2 + log2Plus (min (T : ℝ) (2 / (aMin * x ^ 2 * Ltilde)))
  have hΓ_nn : 0 ≤ Γ := by
    have hlp_nn : 0 ≤ log2Plus (min (T : ℝ) (2 / (aMin * x ^ 2 * Ltilde))) := le_max_left 0 _
    linarith only [hlp_nn]
  have hR2_prob : (tapeMeasure K T μ).real R2 ≤
      5 * Real.exp 1 * B29 / (psi * (T : ℝ) * (1 + yq) ^ 3) * Γ :=
    clean_clock_range2_prob hK hT μ iStar hΔ₀_pos q bd
  have h3ql_pos : 0 < 3 + (q : ℝ) * Real.log 2 := by positivity
  have htermD : x * subCB * sumD hK0 μ Δ₀ q * gFun (psi * (T : ℝ) / (2 * bd.B)) * Γ / (1 + yq) ^ 3 ≤
      900 * subCB * W / (3 + (q : ℝ) * Real.log 2) ^ 2 := by
    have hlogT_gt : (0.69 : ℝ) < Real.log (T : ℝ) :=
      lt_of_lt_of_le log_two_gt_069 (Real.log_le_log (by norm_num) (by exact_mod_cast hT2))
    have hΓ_le_5logT : Γ ≤ 5 * Real.log (T : ℝ) := by
      have hlp_le : log2Plus (min (T : ℝ) (2 / (aMin * x ^ 2 * Ltilde))) ≤ Real.log (T : ℝ) / Real.log 2 := by
        unfold log2Plus
        apply max_le (div_nonneg (by linarith) (le_of_lt hlog2_pos))
        apply div_le_div_of_nonneg_right _ (le_of_lt hlog2_pos)
        have hden_pos : 0 < aMin * x ^ 2 * Ltilde :=
          mul_pos (mul_pos (by linarith) (pow_pos hx_pos 2)) (gFun_pos _)
        exact Real.log_le_log (lt_min hTpos (div_pos (by norm_num) hden_pos)) (min_le_left _ _)
      have hdiv : Real.log (T : ℝ) / Real.log 2 ≤ Real.log (T : ℝ) / 0.69 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) (le_of_lt log_two_gt_069)
      have h2le : (2 : ℝ) + Real.log (T : ℝ) / 0.69 ≤ 5 * Real.log (T : ℝ) := by
        have hmul : (0.69 : ℝ) * (2 + Real.log (T : ℝ) / 0.69) = 1.38 + Real.log (T : ℝ) := by ring
        linarith only [hlogT_gt, hmul]
      linarith only [hlp_le, hdiv, h2le]
    have hxD : x * sumD hK0 μ Δ₀ q ≤ 18 * W / Real.log (T : ℝ) := by
      have hx2 : x = 2 * ((2 : ℝ) ^ q * Δ₀) := by simp only [x]; ring
      rw [hx2]
      have h1 := mul_le_mul_of_nonneg_left bd.hD_le (show (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ q * Δ₀) by positivity)
      have hsimp : 2 * ((2 : ℝ) ^ q * Δ₀) * (9 * W / ((2 : ℝ) ^ q * Δ₀ * Real.log (T : ℝ))) =
          18 * W / Real.log (T : ℝ) := by
        field_simp [show (2 : ℝ) ^ q * Δ₀ ≠ 0 by positivity, show Real.log (T : ℝ) ≠ 0 by linarith]; ring
      linarith only [h1, hsimp]
    have hLq_le : gFun (psi * (T : ℝ) / (2 * bd.B)) ≤ 10 * (1 + yq) := by
      have h1 := bd.hL_le_two_Ltilde
      have h2 := gFun_le_five_logPlus (psi * (T : ℝ) / B29)
      have harg_ge_e : Real.exp 1 ≤ psi * (T : ℝ) / B29 :=
        le_trans (Real.exp_le_exp.mpr (by norm_num)) harg_ge_exp2
      rw [logPlus_eq_log_of_ge_exp harg_ge_e] at h2
      linarith only [h1, h2]
    have hCB_nn : (0 : ℝ) ≤ subCB := by unfold subCB; norm_num
    have hnum : x * subCB * sumD hK0 μ Δ₀ q * gFun (psi * (T : ℝ) / (2 * bd.B)) * Γ ≤
        900 * subCB * W * (1 + yq) := by
      have h1 : x * subCB * sumD hK0 μ Δ₀ q ≤ subCB * (18 * W / Real.log (T : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hxD hCB_nn; linarith only [this]
      have h2 : gFun (psi * (T : ℝ) / (2 * bd.B)) * Γ ≤ 10 * (1 + yq) * (5 * Real.log (T : ℝ)) :=
        mul_le_mul hLq_le hΓ_le_5logT hΓ_nn (by positivity)
      have h3 := mul_le_mul h1 h2 (mul_nonneg (le_of_lt (gFun_pos _)) hΓ_nn)
        (mul_nonneg hCB_nn (div_nonneg (by positivity) (by linarith)))
      have hsimp : subCB * (18 * W / Real.log (T : ℝ)) * (10 * (1 + yq) * (5 * Real.log (T : ℝ))) =
          900 * subCB * W * (1 + yq) := by
        field_simp [show Real.log (T : ℝ) ≠ 0 by linarith]; ring
      linarith only [h3, hsimp]
    calc x * subCB * sumD hK0 μ Δ₀ q * gFun (psi * (T : ℝ) / (2 * bd.B)) * Γ / (1 + yq) ^ 3
        ≤ 900 * subCB * W * (1 + yq) / (1 + yq) ^ 3 :=
          div_le_div_of_nonneg_right hnum (pow_nonneg (le_of_lt h1yq_pos) 3)
      _ = 900 * subCB * W / (1 + yq) ^ 2 := by
          field_simp [ne_of_gt h1yq_pos]
      _ ≤ 900 * subCB * W / (3 + (q : ℝ) * Real.log 2) ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hCB_nn) (le_of_lt hW_pos))
            (pow_pos h3ql_pos 2) (pow_le_pow_left₀ (le_of_lt h3ql_pos) (by linarith only [hyq_ge]) 2)
  have htermA : x * (countA hK0 μ Δ₀ q : ℝ) * Γ / (1 + yq) ^ 3 ≤
      6 * W / (3 + (q : ℝ) * Real.log 2) ^ 2 := by
    have hden_pos : 0 < aMin * x ^ 2 * Ltilde :=
      mul_pos (mul_pos (by linarith) (pow_pos hx_pos 2)) (gFun_pos _)
    have harg_le : 2 / (aMin * x ^ 2 * Ltilde) ≤ (psi * (T : ℝ) / B29) * (1 / x ^ 2) := by
      have h1 : (2 : ℝ) ≤ psi := by
        unfold psi
        have := exp_one_gt_2713
        have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [this, he2]
      have h2 : sStar ≤ aMin := le_max_right 1 sStar
      have h3 : (1 : ℝ) ≤ Ltilde := one_le_gFun _
      have h4 : (K : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT
      have hden_ge : B29 / (T : ℝ) ≤ aMin * Ltilde := by
        have : B29 / (T : ℝ) ≤ sStar := div_le_div_of_nonneg_left (by positivity) hKpos h4
        nlinarith only [this, h2, h3, haMin_ge1]
      rw [mul_one_div, div_le_div_iff₀ hden_pos (pow_pos hx_pos 2)]
      have h6 : B29 ≤ (T : ℝ) * (aMin * Ltilde) := by
        have h6a := (div_le_iff₀ hTpos).mp hden_ge
        linarith only [h6a, show aMin * Ltilde * (T : ℝ) = (T : ℝ) * (aMin * Ltilde) by ring]
      have h5 : 2 * B29 * x ^ 2 ≤ psi * (T : ℝ) * (aMin * x ^ 2 * Ltilde) := by
        have h6' : 2 * B29 ≤ psi * ((T : ℝ) * (aMin * Ltilde)) := by nlinarith only [h1, h6, hB29_ge1]
        have := mul_le_mul_of_nonneg_right h6' (le_of_lt (pow_pos hx_pos 2))
        linarith only [this, show psi * ((T : ℝ) * (aMin * Ltilde)) * x ^ 2 = psi * (T : ℝ) * (aMin * x ^ 2 * Ltilde) by ring]
      have hring : psi * (T : ℝ) / B29 * (aMin * x ^ 2 * Ltilde) =
          (psi * (T : ℝ) * (aMin * x ^ 2 * Ltilde)) / B29 := by ring
      rw [hring, le_div_iff₀ (by positivity)]
      linarith only [h5]
    have hΓ_le_A : Γ ≤ 2 * (1 + yq) + log2Plus (1 / x ^ 2) := by
      have hyq_pos : 0 < yq := by linarith only [hyq_ge, show (0 : ℝ) ≤ (q : ℝ) * Real.log 2 by positivity]
      have hlog_le : log2Plus (min (T : ℝ) (2 / (aMin * x ^ 2 * Ltilde))) ≤
          yq / Real.log 2 + log2Plus (1 / x ^ 2) := by
        unfold log2Plus
        apply max_le (add_nonneg (div_nonneg (le_of_lt hyq_pos) (le_of_lt hlog2_pos)) (le_max_left 0 _))
        have h1 : Real.log (min (T : ℝ) (2 / (aMin * x ^ 2 * Ltilde))) ≤
            Real.log ((psi * (T : ℝ) / B29) * (1 / x ^ 2)) :=
          Real.log_le_log (lt_min hTpos (div_pos (by norm_num) hden_pos)) (le_trans (min_le_right _ _) harg_le)
        rw [Real.log_mul (ne_of_gt (div_pos (mul_pos psi_pos hTpos) (by positivity))) (by positivity)] at h1
        have h2 : Real.log (min (T : ℝ) (2 / (aMin * x ^ 2 * Ltilde))) / Real.log 2 ≤
            yq / Real.log 2 + Real.log (1 / x ^ 2) / Real.log 2 := by
          rw [← add_div]; exact div_le_div_of_nonneg_right h1 (le_of_lt hlog2_pos)
        linarith only [h2, le_max_right (0 : ℝ) (Real.log (1 / x ^ 2) / Real.log 2)]
      have hinv2 : yq / Real.log 2 ≤ 2 * yq := by
        have h1 : yq / Real.log 2 ≤ yq / 0.69 :=
          div_le_div_of_nonneg_left (le_of_lt hyq_pos) (by norm_num) (le_of_lt log_two_gt_069)
        have h2 : yq / 0.69 = (100 / 69 : ℝ) * yq := by ring
        linarith only [h1, h2, hyq_pos]
      linarith only [hlog_le, hinv2]
    have hxA : x * (countA hK0 μ Δ₀ q : ℝ) ≤ 2 * W := by
      have hx2 : x = 2 * ((2 : ℝ) ^ q * Δ₀) := by simp only [x]; ring
      rw [hx2]
      have h1 := (le_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ q * Δ₀ by positivity)).mp bd.hA_le_gap
      linarith only [h1]
    have hA_le_W : (countA hK0 μ Δ₀ q : ℝ) ≤ W := by
      have hlogT_gt : (0.69 : ℝ) < Real.log (T : ℝ) :=
        lt_of_lt_of_le log_two_gt_069 (Real.log_le_log (by norm_num) (by exact_mod_cast hT2))
      have hsq : 1 ≤ 2 * Real.sqrt (Real.log (T : ℝ)) := by
        have : (0.5 : ℝ) ≤ Real.sqrt (Real.log (T : ℝ)) := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith only [hlogT_gt]
        linarith only [this]
      exact le_trans bd.hA_le_sqrt (div_le_self (le_of_lt hW_pos) hsq)
    have hnum : x * (countA hK0 μ Δ₀ q : ℝ) * Γ ≤ 6 * W * (1 + yq) := by
      have h1 : x * (countA hK0 μ Δ₀ q : ℝ) * Γ ≤
          x * (countA hK0 μ Δ₀ q : ℝ) * (2 * (1 + yq)) +
          (countA hK0 μ Δ₀ q : ℝ) * (x * log2Plus (1 / x ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hΓ_le_A (show 0 ≤ x * (countA hK0 μ Δ₀ q : ℝ) by positivity)
        linarith only [this]
      have h2 : x * (countA hK0 μ Δ₀ q : ℝ) * (2 * (1 + yq)) ≤ 4 * W * (1 + yq) := by
        have := mul_le_mul_of_nonneg_right hxA (show 0 ≤ 2 * (1 + yq) by linarith only [h1yq_pos])
        linarith only [this]
      have h3 : (countA hK0 μ Δ₀ q : ℝ) * (x * log2Plus (1 / x ^ 2)) ≤ 2 * W := by
        have hm := mul_le_mul hA_le_W (mul_log2Plus_inv_sq_le hx_pos)
          (mul_nonneg (le_of_lt hx_pos) (le_max_left 0 _)) (le_of_lt hW_pos)
        linarith only [hm]
      have h1ge : (1 : ℝ) ≤ 1 + yq := by linarith only [hyq_ge, show (0 : ℝ) ≤ (q : ℝ) * Real.log 2 by positivity]
      have h3' : 2 * W ≤ 2 * W * (1 + yq) := by nlinarith only [hW_pos, h1ge]
      linarith only [h1, h2, h3, h3']
    calc x * (countA hK0 μ Δ₀ q : ℝ) * Γ / (1 + yq) ^ 3
        ≤ 6 * W * (1 + yq) / (1 + yq) ^ 3 := div_le_div_of_nonneg_right hnum (pow_nonneg (le_of_lt h1yq_pos) 3)
      _ = 6 * W / (1 + yq) ^ 2 := by field_simp [ne_of_gt h1yq_pos]
      _ ≤ 6 * W / (3 + (q : ℝ) * Real.log 2) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos h3ql_pos 2)
            (pow_le_pow_left₀ (le_of_lt h3ql_pos) (by linarith only [hyq_ge]) 2)
  calc (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (tapeMeasure K T μ).real R2
      ≤ (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) *
          (5 * Real.exp 1 * B29 / (psi * (T : ℝ) * (1 + yq) ^ 3) * Γ) :=
        mul_le_mul_of_nonneg_left hR2_prob (by positivity)
    _ = (580 / Real.exp 1) * (x * bd.B * Γ / (1 + yq) ^ 3) := by
        have hpsi : psi = Real.exp 1 * Real.exp 1 := by unfold psi; rw [← Real.exp_add]; norm_num
        have h4x : (2 : ℝ) ^ (q + 3) * Δ₀ = 4 * x := by simp only [x]; ring
        rw [hpsi, h4x]
        simp only [B29]
        field_simp [ne_of_gt (Real.exp_pos 1), ne_of_gt hTpos, ne_of_gt h1yq_pos]
        ring
    _ = (580 / Real.exp 1) *
          (x * (countA hK0 μ Δ₀ q : ℝ) * Γ / (1 + yq) ^ 3 +
            x * subCB * sumD hK0 μ Δ₀ q * gFun (psi * (T : ℝ) / (2 * bd.B)) * Γ / (1 + yq) ^ 3) := by
        conv_lhs => rw [bd.hB_eq]
        ring
    _ ≤ (580 / Real.exp 1) * (6 * W / (3 + (q : ℝ) * Real.log 2) ^ 2 +
          900 * subCB * W / (3 + (q : ℝ) * Real.log 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add htermA htermD) (by positivity)
    _ = 580 * (900 * subCB + 6) / (Real.exp 1 * (3 + (q : ℝ) * Real.log 2) ^ 2) * W := by
        field_simp [ne_of_gt (Real.exp_pos 1), ne_of_gt h3ql_pos]; ring

lemma clean_clock_failure_bound {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (μ : Fin K → ℝ) (_hμ_eq : ∀ i, μ i = -gap (by omega) μ i)
    (iStar : Fin K) (hopt : μ iStar = 0)
    {Δ₀ W : ℝ} (hΔ₀_pos : 0 < Δ₀) (hW_pos : 0 < W) (_hΔ₀_eq : Δ₀ = subM0 * W / (T : ℝ)) (q : ℕ)
    (bd : BudgetData T (countA (by omega) μ Δ₀ q) (sumD (by omega) μ Δ₀ q) Δ₀ W q) :
    (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) *
      (tapeMeasure K T μ).real
        {ω | sigmaStop (by omega) Δ₀ q ω < T ∧
          setPullSum (by omega) (groupB (by omega) μ Δ₀ q) (sigmaStop (by omega) Δ₀ q ω) ω ≤ 7 * bd.B ∧
          setPullSum (by omega) (groupM (by omega) μ Δ₀ q) (sigmaStop (by omega) Δ₀ q ω) ω ≤ 7 * bd.B ∧
          setPullSum (by omega) (groupG (by omega) μ Δ₀ q) (sigmaStop (by omega) Δ₀ q ω) ω ≤ 14 * bd.B} ≤
      (160 * subM0 / (Real.exp 1 * (2 + (q : ℝ) * Real.log 2) ^ 3) +
        580 * (900 * subCB + 6) / (Real.exp 1 * (3 + (q : ℝ) * Real.log 2) ^ 2)) * W := by
  have hK0 : 0 < K := by omega
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hB_pos : 0 < bd.B := by linarith [bd.hB_ge_one]
  set x : ℝ := (2 : ℝ) ^ (q + 1) * Δ₀
  set Ltilde : ℝ := gFun (psi * (T : ℝ) / (29 * bd.B))
  set B29 : ℝ := 29 * bd.B
  set sStar : ℝ := B29 / (K : ℝ)
  set aMin : ℝ := max 1 sStar
  have hsub_cross :
      {ω : Tape K T | sigmaStop hK0 Δ₀ q ω < T ∧
        setPullSum hK0 (groupB hK0 μ Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω ≤ 7 * bd.B ∧
        setPullSum hK0 (groupM hK0 μ Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω ≤ 7 * bd.B ∧
        setPullSum hK0 (groupG hK0 μ Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω ≤ 14 * bd.B} ⊆
      {ω : Tape K T | ∃ s ∈ Finset.Icc 1 T, (s : ℝ) ≤ B29 ∧
        (s : ℝ) * x + Real.sqrt (2 * (s : ℝ) * max Ltilde (gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)))) <
          -armCenteredSum μ ω iStar s} := by
    intro ω ⟨hlt, hB, hM, hG⟩
    set t := sigmaStop hK0 Δ₀ q ω
    have htK : K ≤ t := sigmaStop_ge_K_of_lt hK0 Δ₀ q ω hlt
    have ht_le : (t : ℝ) ≤ 28 * bd.B := by
      have hpart := setPullSum_partition hK0 μ Δ₀ q t ω
      linarith
    have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ B29 := by
      push_cast; simp only [B29]; linarith [bd.hB_ge_one]
    set s := counts (hybridScore K T) hK0 ω t iStar
    have hs1 : 1 ≤ s := counts_pos_of_ge (hybridScore K T) hK0 ω htK iStar
    have hsT : s ≤ T := le_trans (counts_le_t (hybridScore K T) hK0 ω t iStar) (le_of_lt hlt)
    have hs_le_B29 : (s : ℝ) ≤ B29 := by
      have hst : (s : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (counts_le_t (hybridScore K T) hK0 ω t iStar)
      linarith [bd.hB_ge_one]
    have hsc_lt : (hybridScore K T).score iStar (t + 1) s (armObs ω iStar s) < -x :=
      lt_of_le_of_lt (score_le_maxIdx hK0 ω htK iStar) (maxIdx_lt_at_sigmaStop hK0 Δ₀ q ω hlt)
    rw [hybridScoreVal_eq] at hsc_lt
    have hf_ge : max Ltilde (gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) ≤ fKT K T (t + 1) s := by
      rw [fKT_eq_max (Nat.succ_pos t) hK0 (by omega)]
      apply max_le_max_right
      apply gFun_mono (div_pos (mul_pos psi_pos hTpos) (by positivity))
      exact div_le_div_of_nonneg_left (le_of_lt (mul_pos psi_pos hTpos)) (Nat.cast_pos.mpr (Nat.succ_pos t)) ht1_le
    refine ⟨s, Finset.mem_Icc.mpr ⟨hs1, hsT⟩, hs_le_B29, ?_⟩
    have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have hsum : armCenteredSum μ ω iStar s = (s : ℝ) * tapeEmpMean ω iStar s := by
      have h := armCenteredSum_eq_mul_barEta μ ω iStar hs1 hsT
      simpa [barEta, hopt] using h
    have hsq_le : Real.sqrt (2 / (s : ℝ) * max Ltilde (gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)))) ≤
        Real.sqrt (2 / (s : ℝ) * fKT K T (t + 1) s) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hf_ge (by positivity))
    have hsq_eq : (s : ℝ) * Real.sqrt (2 / (s : ℝ) * max Ltilde (gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)))) =
        Real.sqrt (2 * (s : ℝ) * max Ltilde (gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)))) := by
      have hsq_s : Real.sqrt ((s : ℝ) ^ 2) = (s : ℝ) := Real.sqrt_sq (le_of_lt hspos)
      calc (s : ℝ) * Real.sqrt (2 / (s : ℝ) * max Ltilde (gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))))
          = Real.sqrt ((s : ℝ) ^ 2) * Real.sqrt (2 / (s : ℝ) * max Ltilde (gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)))) := by
            rw [hsq_s]
        _ = Real.sqrt ((s : ℝ) ^ 2 * (2 / (s : ℝ) * max Ltilde (gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))))) :=
            (Real.sqrt_mul (sq_nonneg (s : ℝ)) _).symm
        _ = Real.sqrt (2 * (s : ℝ) * max Ltilde (gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)))) := by
            congr 1; field_simp [ne_of_gt hspos]
    rw [hsum]
    have hmul := mul_lt_mul_of_pos_left (lt_of_le_of_lt (add_le_add_left hsq_le _) hsc_lt) hspos
    linarith [hsq_eq]
  let R1 : Set (Tape K T) := {ω | ∃ s ∈ Finset.Icc 1 T, (s : ℝ) ≤ sStar ∧
    (s : ℝ) * x + Real.sqrt (2 * (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) <
      -armCenteredSum μ ω iStar s}
  let R2 : Set (Tape K T) := {ω | ∃ s ∈ Finset.Icc 1 T, aMin ≤ (s : ℝ) ∧ (s : ℝ) ≤ B29 ∧
    (s : ℝ) * x + Real.sqrt (2 * (s : ℝ) * Ltilde) < -armCenteredSum μ ω iStar s}
  have hsplit12 : {ω : Tape K T | ∃ s ∈ Finset.Icc 1 T, (s : ℝ) ≤ B29 ∧
      (s : ℝ) * x + Real.sqrt (2 * (s : ℝ) * max Ltilde (gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)))) <
        -armCenteredSum μ ω iStar s} ⊆ R1 ∪ R2 := by
    intro ω ⟨s, hs, hsB, hcross⟩
    by_cases hs_le : (s : ℝ) ≤ sStar
    · left
      refine ⟨s, hs, hs_le, ?_⟩
      have hsq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (le_max_right Ltilde (gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)))) (by positivity : 0 ≤ 2 * (s : ℝ)))
      linarith
    · right
      push_neg at hs_le
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hs).1
      refine ⟨s, hs, max_le hs1 (le_of_lt hs_le), hsB, ?_⟩
      have hsq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (le_max_left Ltilde (gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)))) (by positivity : 0 ≤ 2 * (s : ℝ)))
      linarith
  have hR1_bound := clean_clock_range1_bound hK hT μ iStar hΔ₀_pos hW_pos q bd
  have hR2_bound := clean_clock_range2_bound hK hT μ iStar hΔ₀_pos hW_pos q bd
  have hprob_le : (tapeMeasure K T μ).real
      {ω | sigmaStop hK0 Δ₀ q ω < T ∧
        setPullSum hK0 (groupB hK0 μ Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω ≤ 7 * bd.B ∧
        setPullSum hK0 (groupM hK0 μ Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω ≤ 7 * bd.B ∧
        setPullSum hK0 (groupG hK0 μ Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω ≤ 14 * bd.B} ≤
      (tapeMeasure K T μ).real R1 + (tapeMeasure K T μ).real R2 :=
    le_trans (measureReal_mono (Set.Subset.trans hsub_cross hsplit12)) (measureReal_union_le R1 R2)
  have hmul := mul_le_mul_of_nonneg_left hprob_le (show (0 : ℝ) ≤ (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) by positivity)
  linarith only [hmul, hR1_bound, hR2_bound]

-- Helper: Good-event term (5.2) <= 687 * W.

private lemma subUCB_good_event_lintegral {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (μ : Fin K → ℝ) (hμ_eq : ∀ i, μ i = -gap (by omega) μ i) (Δ₀ : ℝ) :
    let hK0 : 0 < K := by omega
    ∫⁻ ω, ENNReal.ofReal
      (∑ i ∈ Finset.univ.filter (fun i : Fin K => 4 * Δ₀ < gap hK0 μ i),
        gap hK0 μ i * ∑ t ∈ Finset.Ico K T,
          if action (hybridScore K T) hK0 ω t = i ∧
            -(gap hK0 μ i / 2) ≤ (hybridScore K T).score i (t + 1)
              (counts (hybridScore K T) hK0 ω t i) (armObs ω i (counts (hybridScore K T) hK0 ω t i))
          then (1 : ℝ) else 0)
      ∂(tapeMeasure K T μ) ≤
      ENNReal.ofReal (687 * subUCBWeight hK0 T μ) := by
  intro hK0
  have hT2 : 2 ≤ T := by omega
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hlogT_gt : (0.69 : ℝ) < Real.log (T : ℝ) :=
    lt_of_lt_of_le log_two_gt_069 (Real.log_le_log (by norm_num) (by exact_mod_cast hT2))
  set S := hybridScore K T
  -- Upper bound each arm i by ∑_{s=1}^T 1_{barEta + sqrt(2*g(psi*T)/s) >= Δ_i / 2}
  have hpt : ∀ ω : Tape K T,
      ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i : Fin K => 4 * Δ₀ < gap hK0 μ i),
        gap hK0 μ i * ∑ t ∈ Finset.Ico K T,
          if action S hK0 ω t = i ∧
            -(gap hK0 μ i / 2) ≤ S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
          then (1 : ℝ) else 0) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ i),
        ENNReal.ofReal (gap hK0 μ i) *
          (ENNReal.ofReal (32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2) +
            ∑ s ∈ Finset.Icc 1 T, {ω : Tape K T | gap hK0 μ i / 4 ≤ barEta μ ω i s}.indicator 1 ω) := by
    intro ω
    have hle1 : (∑ i ∈ Finset.univ.filter (fun i : Fin K => 4 * Δ₀ < gap hK0 μ i),
        gap hK0 μ i * ∑ t ∈ Finset.Ico K T,
          if action S hK0 ω t = i ∧
            -(gap hK0 μ i / 2) ≤ S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
          then (1 : ℝ) else 0) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ i),
          gap hK0 μ i * (32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2 +
            ∑ s ∈ Finset.Icc 1 T, if gap hK0 μ i / 4 ≤ barEta μ ω i s then (1 : ℝ) else 0) := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ i),
          gap hK0 μ i * (∑ t ∈ Finset.Ico K T,
            if action S hK0 ω t = i ∧
              -(gap hK0 μ i / 2) ≤ S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
            then (1 : ℝ) else 0) ≤
          gap hK0 μ i * (32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2 +
            ∑ s ∈ Finset.Icc 1 T, if gap hK0 μ i / 4 ≤ barEta μ ω i s then (1 : ℝ) else 0) := by
        intro i hi
        have hΔi_pos : 0 < gap hK0 μ i := (Finset.mem_filter.mp hi).2
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hΔi_pos)
        have hround : ∑ t ∈ Finset.Ico K T,
            (if action S hK0 ω t = i ∧
              -(gap hK0 μ i / 2) ≤ S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
            then (1 : ℝ) else 0) ≤
            (∑ t ∈ Finset.Ico K T,
              if action S hK0 ω t = i ∧ (counts S hK0 ω t i : ℝ) ≤ 32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2
              then (1 : ℝ) else 0) +
            (∑ t ∈ Finset.Ico K T,
              if action S hK0 ω t = i ∧ gap hK0 μ i / 4 ≤ barEta μ ω i (counts S hK0 ω t i)
              then (1 : ℝ) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum (fun t ht => ?_)
          by_cases hc : action S hK0 ω t = i ∧
              -(gap hK0 μ i / 2) ≤ S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
          · rw [if_pos hc]
            set s := counts S hK0 ω t i
            have hs1 : 1 ≤ s := counts_pos_of_ge S hK0 ω (Finset.mem_Ico.mp ht).1 i
            have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
            have hf_le : fKT K T (t + 1) s ≤ gFun (psi * (T : ℝ)) := by
              unfold fKT
              have hmin : 1 ≤ min (t + 1) (K * s) := le_min (Nat.succ_pos t) (Nat.mul_pos hK0 (by omega))
              apply gFun_mono (div_pos (mul_pos psi_pos hTpos) (Nat.cast_pos.mpr (by omega)))
              exact div_le_self (le_of_lt (mul_pos psi_pos hTpos)) (by exact_mod_cast hmin)
            have hsc := hc.2
            rw [hybridScoreVal_eq] at hsc
            have hsq_le : Real.sqrt (2 / (s : ℝ) * fKT K T (t + 1) s) ≤
                Real.sqrt (2 / (s : ℝ) * gFun (psi * (T : ℝ))) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hf_le (by positivity))
            have hbar : gap hK0 μ i / 2 ≤ barEta μ ω i s + Real.sqrt (2 / (s : ℝ) * gFun (psi * (T : ℝ))) := by
              unfold barEta; rw [hμ_eq i] at *; linarith
            by_cases hs_le : (s : ℝ) ≤ 32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2
            · rw [if_pos ⟨hc.1, hs_le⟩]; split_ifs <;> norm_num
            · push_neg at hs_le
              have hbon : Real.sqrt (2 / (s : ℝ) * gFun (psi * (T : ℝ))) < gap hK0 μ i / 4 := by
                rw [Real.sqrt_lt' (by linarith)]
                have h1 : 32 * gFun (psi * (T : ℝ)) < (s : ℝ) * (gap hK0 μ i) ^ 2 := by
                  have := (div_lt_iff₀ (pow_pos hΔi_pos 2)).mp hs_le; linarith
                have h2 : 2 / (s : ℝ) * gFun (psi * (T : ℝ)) < (gap hK0 μ i) ^ 2 / 16 := by
                  rw [div_mul_eq_mul_div, div_lt_iff₀ hspos]; linarith
                linarith [show (gap hK0 μ i / 4) ^ 2 = (gap hK0 μ i) ^ 2 / 16 by ring]
              have ht1 : (0 : ℝ) ≤ if action S hK0 ω t = i ∧ (s : ℝ) ≤ 32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2 then 1 else 0 := by
                split_ifs <;> norm_num
              have ht2 : (if action S hK0 ω t = i ∧ gap hK0 μ i / 4 ≤ barEta μ ω i s then (1 : ℝ) else 0) = 1 :=
                if_pos ⟨hc.1, by linarith⟩
              linarith only [ht1, ht2]
          · rw [if_neg hc]; split_ifs <;> norm_num
        have h1 : (∑ t ∈ Finset.Ico K T,
            if action S hK0 ω t = i ∧ (counts S hK0 ω t i : ℝ) ≤ 32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2
            then (1 : ℝ) else 0) ≤ 32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2 := by
          have hnat := sum_rounds_arm_le_sum_counts S hK0 ω i (fun s => (s : ℝ) ≤ 32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2)
          have hcast : (∑ t ∈ Finset.Ico K T,
              if action S hK0 ω t = i ∧ (counts S hK0 ω t i : ℝ) ≤ 32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2
              then (1 : ℝ) else 0) ≤
              ∑ s ∈ Finset.Icc 1 T, if (s : ℝ) ≤ 32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2 then (1 : ℝ) else 0 := by
            have := Nat.cast_le (α := ℝ).mpr hnat; simpa using this
          have hfl : (∑ s ∈ Finset.Icc 1 T, if (s : ℝ) ≤ 32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2 then (1 : ℝ) else 0) ≤
              32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2 := by
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
            have hsub : (Finset.Icc 1 T).filter (fun s : ℕ => (s : ℝ) ≤ 32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2) ⊆
                Finset.Icc 1 (Nat.floor (32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2)) := by
              intro s hs; have hsm := Finset.mem_filter.mp hs
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hsm.1).1, Nat.le_floor hsm.2⟩
            have hc : ((Finset.Icc 1 T).filter (fun s : ℕ => (s : ℝ) ≤ 32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2)).card ≤
                Nat.floor (32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2) := by
              have h := Finset.card_le_card hsub; rw [Nat.card_Icc] at h; omega
            exact le_trans (Nat.cast_le.mpr hc) (Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (le_of_lt (gFun_pos _))) (by positivity)))
          linarith
        have h2 : (∑ t ∈ Finset.Ico K T,
            if action S hK0 ω t = i ∧ gap hK0 μ i / 4 ≤ barEta μ ω i (counts S hK0 ω t i) then (1 : ℝ) else 0) ≤
            ∑ s ∈ Finset.Icc 1 T, if gap hK0 μ i / 4 ≤ barEta μ ω i s then (1 : ℝ) else 0 := by
          have hnat := sum_rounds_arm_le_sum_counts S hK0 ω i (fun s => gap hK0 μ i / 4 ≤ barEta μ ω i s)
          have := Nat.cast_le (α := ℝ).mpr hnat; simpa using this
        linarith
      -- Terms with gap = 0 contribute 0!
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin K => 4 * Δ₀ < gap hK0 μ i),
          gap hK0 μ i * ∑ t ∈ Finset.Ico K T,
            (if action S hK0 ω t = i ∧
              -(gap hK0 μ i / 2) ≤ S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
            then (1 : ℝ) else 0) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ i),
            gap hK0 μ i * ∑ t ∈ Finset.Ico K T,
              (if action S hK0 ω t = i ∧
                -(gap hK0 μ i / 2) ≤ S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
              then (1 : ℝ) else 0) := by
        calc _ ≤ ∑ i : Fin K, gap hK0 μ i * ∑ t ∈ Finset.Ico K T,
                (if action S hK0 ω t = i ∧
                  -(gap hK0 μ i / 2) ≤ S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
                then (1 : ℝ) else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun i _ _ => mul_nonneg (gap_nonneg hK0 μ i) (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
          _ = ∑ i ∈ Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ i), _ := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hnot => ?_)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
              have h0 : gap hK0 μ i = 0 := le_antisymm hnot (gap_nonneg hK0 μ i)
              simp [h0]
      exact le_trans hzero (Finset.sum_le_sum hterm)
    calc ENNReal.ofReal _ ≤ ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ i),
            gap hK0 μ i * (32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2 +
              ∑ s ∈ Finset.Icc 1 T, if gap hK0 μ i / 4 ≤ barEta μ ω i s then (1 : ℝ) else 0)) :=
          ENNReal.ofReal_le_ofReal hle1
      _ = _ := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => by
            have hgi := (Finset.mem_filter.mp hi).2
            exact mul_nonneg (le_of_lt hgi) (add_nonneg (div_nonneg (mul_nonneg (by norm_num) (le_of_lt (gFun_pos _))) (by positivity))
              (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))))]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have hgi := (Finset.mem_filter.mp hi).2
          rw [ENNReal.ofReal_mul (le_of_lt hgi),
            ENNReal.ofReal_add (div_nonneg (mul_nonneg (by norm_num) (le_of_lt (gFun_pos _))) (by positivity))
              (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split_ifs <;> norm_num)]
          congr 2
          refine Finset.sum_congr rfl (fun s _ => ?_)
          by_cases h : gap hK0 μ i / 4 ≤ barEta μ ω i s <;> simp [Set.indicator, h]
  have hmeas_ind : ∀ (i : Fin K) (s : ℕ),
      Measurable ({ω : Tape K T | gap hK0 μ i / 4 ≤ barEta μ ω i s}.indicator (1 : Tape K T → ENNReal)) := by
    intro i s
    exact measurable_const.indicator (measurableSet_le measurable_const ((measurable_tapeEmpMean i s).sub_const _))
  calc ∫⁻ ω, ENNReal.ofReal _ ∂(tapeMeasure K T μ)
      ≤ ∫⁻ ω, ∑ i ∈ Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ i),
          ENNReal.ofReal (gap hK0 μ i) *
            (ENNReal.ofReal (32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2) +
              ∑ s ∈ Finset.Icc 1 T, {ω : Tape K T | gap hK0 μ i / 4 ≤ barEta μ ω i s}.indicator 1 ω)
          ∂(tapeMeasure K T μ) := lintegral_mono hpt
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ i),
          ENNReal.ofReal (gap hK0 μ i) *
            (ENNReal.ofReal (32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2) +
              ∑ s ∈ Finset.Icc 1 T, tapeMeasure K T μ {ω | gap hK0 μ i / 4 ≤ barEta μ ω i s}) := by
        rw [lintegral_finset_sum _ (fun i _ => measurable_const.mul (measurable_const.add (Finset.measurable_sum _ (fun s _ => hmeas_ind i s))))]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [lintegral_const_mul _ (measurable_const.add (Finset.measurable_sum _ (fun s _ => hmeas_ind i s))),
          lintegral_add_left measurable_const, lintegral_const,
          show tapeMeasure K T μ Set.univ = 1 from measure_univ, mul_one,
          lintegral_finset_sum _ (fun s _ => hmeas_ind i s)]
        congr 2
        refine Finset.sum_congr rfl (fun s _ => ?_)
        exact lintegral_indicator_one (measurableSet_le measurable_const ((measurable_tapeEmpMean i s).sub_const _))
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ i),
          ENNReal.ofReal (687 * (gap hK0 μ i + Real.log (T : ℝ) / gap hK0 μ i)) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hgi : 0 < gap hK0 μ i := (Finset.mem_filter.mp hi).2
        have hsum_tail : ∑ s ∈ Finset.Icc 1 T, tapeMeasure K T μ {ω | gap hK0 μ i / 4 ≤ barEta μ ω i s} ≤
            ENNReal.ofReal (32 / (gap hK0 μ i) ^ 2) := by
          have hstep : ∀ s ∈ Finset.Icc 1 T,
              tapeMeasure K T μ {ω | gap hK0 μ i / 4 ≤ barEta μ ω i s} ≤
                ENNReal.ofReal (Real.exp (-(s : ℝ) * ((gap hK0 μ i) ^ 2 / 32))) := by
            intro s hs
            have hsIcc := Finset.mem_Icc.mp hs
            rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
            apply ENNReal.ofReal_le_ofReal
            have h := gaussian_mean_tail μ i hsIcc.1 hsIcc.2 (c := gap hK0 μ i / 4) (by linarith)
            calc (tapeMeasure K T μ).real {ω | gap hK0 μ i / 4 ≤ barEta μ ω i s}
                ≤ Real.exp (-((s : ℝ) * (gap hK0 μ i / 4) ^ 2 / 2)) := h
              _ = Real.exp (-(s : ℝ) * ((gap hK0 μ i) ^ 2 / 32)) := by congr 1; ring
          calc ∑ s ∈ Finset.Icc 1 T, _ ≤ ∑ s ∈ Finset.Icc 1 T, ENNReal.ofReal (Real.exp (-(s : ℝ) * ((gap hK0 μ i) ^ 2 / 32))) :=
                Finset.sum_le_sum hstep
            _ = ENNReal.ofReal (∑ s ∈ Finset.Icc 1 T, Real.exp (-(s : ℝ) * ((gap hK0 μ i) ^ 2 / 32))) :=
                (ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_of_lt (Real.exp_pos _))).symm
            _ ≤ ENNReal.ofReal (1 / ((gap hK0 μ i) ^ 2 / 32)) :=
                ENNReal.ofReal_le_ofReal (sum_exp_neg_mul_le (by positivity) T)
            _ = ENNReal.ofReal (32 / (gap hK0 μ i) ^ 2) := by congr 1; ring
        calc ENNReal.ofReal (gap hK0 μ i) *
              (ENNReal.ofReal (32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2) +
                ∑ s ∈ Finset.Icc 1 T, tapeMeasure K T μ {ω | gap hK0 μ i / 4 ≤ barEta μ ω i s})
            ≤ ENNReal.ofReal (gap hK0 μ i) *
                (ENNReal.ofReal (32 * gFun (psi * (T : ℝ)) / (gap hK0 μ i) ^ 2) + ENNReal.ofReal (32 / (gap hK0 μ i) ^ 2)) :=
              mul_le_mul_left' (add_le_add_left hsum_tail _) _
          _ = ENNReal.ofReal ((32 * gFun (psi * (T : ℝ)) + 32) / gap hK0 μ i) := by
              rw [← ENNReal.ofReal_add (div_nonneg (mul_nonneg (by norm_num) (le_of_lt (gFun_pos _))) (by positivity)) (by positivity),
                ← ENNReal.ofReal_mul (le_of_lt hgi)]
              congr 1; field_simp [ne_of_gt hgi]
          _ ≤ ENNReal.ofReal (687 * (gap hK0 μ i + Real.log (T : ℝ) / gap hK0 μ i)) := by
              apply ENNReal.ofReal_le_ofReal
              have hg20 : gFun (psi * (T : ℝ)) ≤ 20 * Real.log (T : ℝ) := gFun_psi_T_le hT2
              have hnum : 32 * gFun (psi * (T : ℝ)) + 32 ≤ 687 * Real.log (T : ℝ) := by linarith
              have hdiv : (32 * gFun (psi * (T : ℝ)) + 32) / gap hK0 μ i ≤ 687 * (Real.log (T : ℝ) / gap hK0 μ i) := by
                rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hnum (le_of_lt hgi)
              linarith
    _ = ENNReal.ofReal (687 * subUCBWeight hK0 T μ) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => by
          have hgi := (Finset.mem_filter.mp hi).2
          exact mul_nonneg (by norm_num) (add_nonneg (le_of_lt hgi) (div_nonneg (by linarith) (le_of_lt hgi))))]
        congr 1; unfold subUCBWeight; rw [Finset.mul_sum]

private lemma subUCB_domino_general_level {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (μ' : Fin K → ℝ) (hμ'_eq : ∀ i, μ' i = -gap (by omega) μ' i)
    {Δ₀ W : ℝ} (hΔ₀_pos : 0 < Δ₀)
    {r0 qMax q : ℕ} (hq : q ∈ Finset.Icc r0 qMax) (hq4 : 4 ≤ q) (hq_r02 : r0 + 2 ≤ q)
    (Bdata : ∀ p, p ∈ Finset.Icc r0 qMax → BudgetData T (countA (by omega) μ' Δ₀ p) (sumD (by omega) μ' Δ₀ p) Δ₀ W p)
    (Ebase : ∀ p, p ∈ Finset.Icc r0 qMax → Set (Tape K T))
    (hEbase_eq : ∀ p hp, Ebase p hp =
      {ω | 7 * (Bdata p hp).B < setPullSum (by omega) (groupB (by omega) μ' Δ₀ p) (sigmaStop (by omega) Δ₀ p ω) ω} ∪
      {ω | sigmaStop (by omega) Δ₀ p ω < T ∧
        setPullSum (by omega) (groupB (by omega) μ' Δ₀ p) (sigmaStop (by omega) Δ₀ p ω) ω ≤ 7 * (Bdata p hp).B ∧
        setPullSum (by omega) (groupM (by omega) μ' Δ₀ p) (sigmaStop (by omega) Δ₀ p ω) ω ≤ 7 * (Bdata p hp).B ∧
        setPullSum (by omega) (groupG (by omega) μ' Δ₀ p) (sigmaStop (by omega) Δ₀ p ω) ω ≤ 14 * (Bdata p hp).B} ∪
      {ω | sigmaStop (by omega) Δ₀ p ω < T ∧
        14 * (Bdata p hp).B < setPullSum (by omega) (groupG (by omega) μ' Δ₀ p) (sigmaStop (by omega) Δ₀ p ω) ω}) :
    let hK0 : 0 < K := by omega
    let hqm2_mem : q - 2 ∈ Finset.Icc r0 qMax := Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hq).2; omega⟩
    (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (tapeMeasure K T μ').real {ω | sigmaStop hK0 Δ₀ q ω < T} ≤
      (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (tapeMeasure K T μ').real (Ebase q hq) +
      4 * ((2 : ℝ) ^ ((q - 2) + 3) * Δ₀ * (T : ℝ) * (tapeMeasure K T μ').real (Ebase (q - 2) hqm2_mem)) +
      2 * ((2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q))) := by
  intro hK0 hqm2_mem
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  set S := hybridScore K T
  let E4 : Set (Tape K T) := {ω | 7 * (Bdata q hq).B < setPullSum hK0 (groupM hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ (q - 2) ω) ω}
  let E5 : Set (Tape K T) := {ω | sigmaStop hK0 Δ₀ q ω < T ∧
    7 * (Bdata (q - 2) hqm2_mem).B < setPullSum hK0 (groupM hK0 μ' Δ₀ (q - 2)) (sigmaStop hK0 Δ₀ (q - 2) ω) ω}
  have hsub : {ω : Tape K T | sigmaStop hK0 Δ₀ q ω < T} ⊆
      Ebase q hq ∪ E4 ∪ E5 ∪ Ebase (q - 2) hqm2_mem := by
    intro ω hlt
    by_cases hb : ω ∈ Ebase q hq
    · exact Or.inl (Or.inl (Or.inl hb))
    · by_cases h4 : ω ∈ E4
      · exact Or.inl (Or.inl (Or.inr h4))
      · have hb' := hb; rw [hEbase_eq q hq] at hb'
        have h1 : setPullSum hK0 (groupB hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω ≤ 7 * (Bdata q hq).B :=
          not_lt.mp (fun h => hb' (Or.inl (Or.inl h)))
        have h3 : setPullSum hK0 (groupG hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω ≤ 14 * (Bdata q hq).B :=
          not_lt.mp (fun h => hb' (Or.inr ⟨hlt, h⟩))
        have hMgt : 7 * (Bdata q hq).B < setPullSum hK0 (groupM hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω := by
          by_contra hMle; push_neg at hMle; exact hb' (Or.inl (Or.inr ⟨hlt, h1, hMle, h3⟩))
        have hMle_prev : setPullSum hK0 (groupM hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ (q - 2) ω) ω ≤ 7 * (Bdata q hq).B :=
          not_lt.mp h4
        have hsig_prev_lt : sigmaStop hK0 Δ₀ (q - 2) ω < T := by
          by_contra hge; push_neg at hge
          have heq : sigmaStop hK0 Δ₀ (q - 2) ω = T := le_antisymm (sigmaStop_le_T hK0 Δ₀ (q - 2) ω) hge
          have hmono_M : setPullSum hK0 (groupM hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω ≤
              setPullSum hK0 (groupM hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ (q - 2) ω) ω := by
            unfold setPullSum
            refine Finset.sum_le_sum (fun j _ => Nat.cast_le.mpr (counts_mono S hK0 ω ?_ j))
            rw [heq]; exact le_of_lt hlt
          linarith only [hMgt, hMle_prev, hmono_M]
        by_cases h5 : 7 * (Bdata (q - 2) hqm2_mem).B <
            setPullSum hK0 (groupM hK0 μ' Δ₀ (q - 2)) (sigmaStop hK0 Δ₀ (q - 2) ω) ω
        · exact Or.inl (Or.inr ⟨hlt, h5⟩)
        · push_neg at h5
          right
          rw [hEbase_eq (q - 2) hqm2_mem]
          by_cases hp1 : 7 * (Bdata (q - 2) hqm2_mem).B <
              setPullSum hK0 (groupB hK0 μ' Δ₀ (q - 2)) (sigmaStop hK0 Δ₀ (q - 2) ω) ω
          · exact Or.inl (Or.inl hp1)
          · push_neg at hp1
            by_cases hp3 : 14 * (Bdata (q - 2) hqm2_mem).B <
                setPullSum hK0 (groupG hK0 μ' Δ₀ (q - 2)) (sigmaStop hK0 Δ₀ (q - 2) ω) ω
            · exact Or.inr ⟨hsig_prev_lt, hp3⟩
            · push_neg at hp3
              exact Or.inl (Or.inr ⟨hsig_prev_lt, hp1, h5, hp3⟩)
  have hE4_bd : (tapeMeasure K T μ').real E4 ≤ 1 / (psi ^ 4 * (16 : ℝ) ^ q) := by
    refine high_gap_overflow_bound hK hT μ' hμ'_eq hΔ₀_pos q (Bdata q hq) (groupM hK0 μ' Δ₀ q)
      (fun j hj => (Finset.mem_filter.mp hj).2.1)
      (sigmaStop hK0 Δ₀ (q - 2)) (sigmaStop_le_T hK0 Δ₀ (q - 2)) ?_
    intro ω u huK hult huM
    have hmax := maxIdx_ge_before_sigmaStop hK0 Δ₀ (q - 2) ω huK hult
    have hgt_q := (Finset.mem_filter.mp huM).2.1
    have hpow : (2 : ℝ) ^ q = 2 * (2 : ℝ) ^ ((q - 2) + 1) := by
      calc (2 : ℝ) ^ q = (2 : ℝ) ^ (((q - 2) + 1) + 1) := by congr 1; omega
        _ = 2 * (2 : ℝ) ^ ((q - 2) + 1) := by ring
    change -(gap hK0 μ' (action S hK0 ω u) / 2) ≤ maxIdx hK0 ω u
    nlinarith only [hmax, hgt_q, hpow, hΔ₀_pos]
  have hE5_bd : (tapeMeasure K T μ').real E5 ≤ 1 / (psi ^ 4 * (16 : ℝ) ^ q) := by
    have hsub5 : E5 ⊆ {ω : Tape K T | sigmaStop hK0 Δ₀ q ω < T ∧
        7 * (Bdata (q - 2) hqm2_mem).B < setPullSum hK0 (groupG hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω} := by
      intro ω ⟨hlt, hgt⟩
      refine ⟨hlt, lt_of_lt_of_le hgt ?_⟩
      have hMsubG : groupM hK0 μ' Δ₀ (q - 2) ⊆ groupG hK0 μ' Δ₀ q := by
        intro j hj
        have hle := (Finset.mem_filter.mp hj).2.2
        have heq : q - 2 + 2 = q := by omega
        rw [heq] at hle
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩
      have hsig_mono := sigmaStop_mono hK0 (le_of_lt hΔ₀_pos) (show q - 2 ≤ q by omega) ω
      unfold setPullSum
      calc ∑ j ∈ groupM hK0 μ' Δ₀ (q - 2), (counts S hK0 ω (sigmaStop hK0 Δ₀ (q - 2) ω) j : ℝ)
          ≤ ∑ j ∈ groupM hK0 μ' Δ₀ (q - 2), (counts S hK0 ω (sigmaStop hK0 Δ₀ q ω) j : ℝ) :=
            Finset.sum_le_sum (fun j _ => Nat.cast_le.mpr (counts_mono S hK0 ω hsig_mono j))
        _ ≤ ∑ j ∈ groupG hK0 μ' Δ₀ q, (counts S hK0 ω (sigmaStop hK0 Δ₀ q ω) j : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hMsubG (fun _ _ _ => Nat.cast_nonneg _)
    have hmg := le_trans (measureReal_mono hsub5)
      (martingale_group_bound hK hT μ' hμ'_eq hΔ₀_pos q (v₀ := 7 * (Bdata (q - 2) hqm2_mem).B))
    have hLq_ge : 2 + (q : ℝ) * Real.log 2 ≤ gFun (psi * (T : ℝ) / (2 * (Bdata (q - 2) hqm2_mem).B)) := by
      have hB_le := (Bdata (q - 2) hqm2_mem).hB_le_hi
      have harg_ge : psi * (2 : ℝ) ^ q ≤ psi * (T : ℝ) / (2 * (Bdata (q - 2) hqm2_mem).B) := by
        rw [le_div_iff₀ (by linarith [(Bdata (q - 2) hqm2_mem).hB_ge_one])]
        have h1 : (Bdata (q - 2) hqm2_mem).B * (29 * (2 : ℝ) ^ (q - 2)) ≤ (T : ℝ) :=
          (le_div_iff₀ (show (0 : ℝ) < 29 * (2 : ℝ) ^ (q - 2) by positivity)).mp hB_le
        have hpow4 : (2 : ℝ) ^ q = 4 * (2 : ℝ) ^ (q - 2) := by
          calc (2 : ℝ) ^ q = (2 : ℝ) ^ ((q - 2) + 2) := by congr 1; omega
            _ = 4 * (2 : ℝ) ^ (q - 2) := by ring
        rw [hpow4]
        have h2 : 8 * (Bdata (q - 2) hqm2_mem).B * (2 : ℝ) ^ (q - 2) ≤ (T : ℝ) := by
          have hBnn : 0 ≤ (Bdata (q - 2) hqm2_mem).B := by linarith [(Bdata (q - 2) hqm2_mem).hB_ge_one]
          have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (q - 2) := by positivity
          nlinarith only [h1, hBnn, h2nn]
        have := mul_le_mul_of_nonneg_left h2 (le_of_lt psi_pos)
        linarith only [this, show psi * (8 * (Bdata (q - 2) hqm2_mem).B * (2 : ℝ) ^ (q - 2)) =
          psi * (4 * (2 : ℝ) ^ (q - 2)) * (2 * (Bdata (q - 2) hqm2_mem).B) by ring]
      have hlog_ge : 2 + (q : ℝ) * Real.log 2 ≤ Real.log (psi * (T : ℝ) / (2 * (Bdata (q - 2) hqm2_mem).B)) := by
        have h1 : 2 + (q : ℝ) * Real.log 2 = Real.log (psi * (2 : ℝ) ^ q) := by
          rw [psi, Real.log_mul (ne_of_gt (Real.exp_pos 2)) (by positivity), Real.log_exp, Real.log_pow]
        rw [h1]; exact Real.log_le_log (mul_pos psi_pos (by positivity)) harg_ge
      unfold gFun
      have h4nn : 0 ≤ 4 * Real.log (1 + logPlus (psi * (T : ℝ) / (2 * (Bdata (q - 2) hqm2_mem).B))) :=
        mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [one_le_logPlus (psi * (T : ℝ) / (2 * (Bdata (q - 2) hqm2_mem).B))]))
      linarith only [hlog_ge, h4nn, log_le_logPlus (psi * (T : ℝ) / (2 * (Bdata (q - 2) hqm2_mem).B))]
    have hB_ge : 512 * gFun (psi * (T : ℝ) / (2 * (Bdata (q - 2) hqm2_mem).B)) / ((2 : ℝ) ^ (q - 2) * Δ₀) ^ 2 ≤
        (Bdata (q - 2) hqm2_mem).B := by
      have hD_ge : 1 / ((2 : ℝ) ^ (q - 2) * Δ₀) ^ 2 ≤ sumD hK0 μ' Δ₀ (q - 2) := by
        unfold sumD; linarith [Finset.sum_nonneg (s := Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ (q - 2) * Δ₀ < gap hK0 μ' i))
          (f := fun i => 1 / (gap hK0 μ' i) ^ 2) (fun _ _ => by positivity)]
      have hBeq : (Bdata (q - 2) hqm2_mem).B = (countA hK0 μ' Δ₀ (q - 2) : ℝ) +
          512 * sumD hK0 μ' Δ₀ (q - 2) * gFun (psi * (T : ℝ) / (2 * (Bdata (q - 2) hqm2_mem).B)) :=
        (Bdata (q - 2) hqm2_mem).hB_eq
      have h1 := mul_le_mul_of_nonneg_left hD_ge (show (0 : ℝ) ≤ 512 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (gFun_pos (psi * (T : ℝ) / (2 * (Bdata (q - 2) hqm2_mem).B))))
      have hA_nn : (0 : ℝ) ≤ (countA hK0 μ' Δ₀ (q - 2) : ℝ) := Nat.cast_nonneg _
      have hring : 512 * (1 / ((2 : ℝ) ^ (q - 2) * Δ₀) ^ 2) * gFun (psi * (T : ℝ) / (2 * (Bdata (q - 2) hqm2_mem).B)) =
          512 * gFun (psi * (T : ℝ) / (2 * (Bdata (q - 2) hqm2_mem).B)) / ((2 : ℝ) ^ (q - 2) * Δ₀) ^ 2 := by ring
      linarith only [hBeq, h2, hA_nn, hring]
    have hexp_ge : 4 * (2 + (q : ℝ) * Real.log 2) ≤
        ((2 : ℝ) ^ q * Δ₀) ^ 2 * (7 * (Bdata (q - 2) hqm2_mem).B) / 2 := by
      have hpow4 : ((2 : ℝ) ^ q * Δ₀) ^ 2 = 16 * ((2 : ℝ) ^ (q - 2) * Δ₀) ^ 2 := by
        calc ((2 : ℝ) ^ q * Δ₀) ^ 2 = ((2 : ℝ) ^ ((q - 2) + 2) * Δ₀) ^ 2 := by congr 3; omega
          _ = 16 * ((2 : ℝ) ^ (q - 2) * Δ₀) ^ 2 := by ring
      rw [hpow4]
      have h1 := mul_le_mul_of_nonneg_left hB_ge (show (0 : ℝ) ≤ ((2 : ℝ) ^ (q - 2) * Δ₀) ^ 2 by positivity)
      have hcancel : ((2 : ℝ) ^ (q - 2) * Δ₀) ^ 2 * (512 * gFun (psi * (T : ℝ) / (2 * (Bdata (q - 2) hqm2_mem).B)) / ((2 : ℝ) ^ (q - 2) * Δ₀) ^ 2) =
          512 * gFun (psi * (T : ℝ) / (2 * (Bdata (q - 2) hqm2_mem).B)) := by
        field_simp [show ((2 : ℝ) ^ (q - 2) * Δ₀) ^ 2 ≠ 0 by positivity]
      have hqnn : (0 : ℝ) ≤ (q : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg q) (le_of_lt (Real.log_pos (by norm_num)))
      linarith only [h1, hcancel, hLq_ge, hqnn]
    have h2 : Real.exp (-(4 * (2 + (q : ℝ) * Real.log 2))) = 1 / (psi ^ 4 * (16 : ℝ) ^ q) := by
      rw [Real.exp_neg, one_div]; congr 1
      have ha : Real.exp (4 * (2 + (q : ℝ) * Real.log 2)) =
          Real.exp (4 * 2) * Real.exp ((q : ℝ) * (4 * Real.log 2)) := by rw [← Real.exp_add]; congr 1; ring
      rw [ha]; congr 1
      · unfold psi; rw [← Real.exp_nat_mul]; norm_num
      · have h16 : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; ring
        rw [← h16, ← Real.log_pow, Real.exp_log (by positivity)]
    have hneg : -((2 : ℝ) ^ q * Δ₀) ^ 2 * (7 * (Bdata (q - 2) hqm2_mem).B) / 2 ≤ -(4 * (2 + (q : ℝ) * Real.log 2)) := by
      linarith only [hexp_ge]
    exact le_trans hmg (h2 ▸ Real.exp_le_exp.mpr hneg)
  have hun := le_trans (measureReal_mono (μ := tapeMeasure K T μ') hsub (measure_ne_top _ _))
    (le_trans (measureReal_union_le _ _)
      (add_le_add_right (le_trans (measureReal_union_le _ _)
        (add_le_add_right (measureReal_union_le _ _) _)) _))
  have hmul := mul_le_mul_of_nonneg_left hun (show (0 : ℝ) ≤ (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) by positivity)
  have h4m := mul_le_mul_of_nonneg_left hE4_bd (show (0 : ℝ) ≤ (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) by positivity)
  have h5m := mul_le_mul_of_nonneg_left hE5_bd (show (0 : ℝ) ≤ (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) by positivity)
  have hpow4 : (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) = 4 * ((2 : ℝ) ^ ((q - 2) + 3) * Δ₀ * (T : ℝ)) := by
    calc (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) = (2 : ℝ) ^ (((q - 2) + 3) + 2) * Δ₀ * (T : ℝ) := by congr 3; omega
      _ = 4 * ((2 : ℝ) ^ ((q - 2) + 3) * Δ₀ * (T : ℝ)) := by ring
  have hpow4_m : (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (tapeMeasure K T μ').real (Ebase (q - 2) hqm2_mem) =
      4 * ((2 : ℝ) ^ ((q - 2) + 3) * Δ₀ * (T : ℝ) * (tapeMeasure K T μ').real (Ebase (q - 2) hqm2_mem)) := by
    rw [hpow4]; ring
  linarith only [hmul, h4m, h5m, hpow4_m]

private lemma subUCB_ebase_sum_bound {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (μ' : Fin K → ℝ) (hμ'_eq : ∀ i, μ' i = -gap (by omega) μ' i)
    (iStar : Fin K) (hiStar_opt : μ' iStar = 0)
    (hW_pos : 0 < subUCBWeight (by omega) T μ')
    {r0 qMax : ℕ}
    (Bdata : ∀ q, q ∈ Finset.Icc r0 qMax →
      BudgetData T (countA (by omega) μ' (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q)
        (sumD (by omega) μ' (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q)
        (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) (subUCBWeight (by omega) T μ') q)
    (Ebase : ∀ q, q ∈ Finset.Icc r0 qMax → Set (Tape K T))
    (hEbase_eq : ∀ q hq, Ebase q hq =
      {ω | 7 * (Bdata q hq).B < setPullSum (by omega) (groupB (by omega) μ' (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q)
        (sigmaStop (by omega) (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q ω) ω} ∪
      {ω | sigmaStop (by omega) (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q ω < T ∧
        setPullSum (by omega) (groupB (by omega) μ' (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q)
          (sigmaStop (by omega) (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q ω) ω ≤ 7 * (Bdata q hq).B ∧
        setPullSum (by omega) (groupM (by omega) μ' (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q)
          (sigmaStop (by omega) (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q ω) ω ≤ 7 * (Bdata q hq).B ∧
        setPullSum (by omega) (groupG (by omega) μ' (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q)
          (sigmaStop (by omega) (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q ω) ω ≤ 14 * (Bdata q hq).B} ∪
      {ω | sigmaStop (by omega) (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q ω < T ∧
        14 * (Bdata q hq).B < setPullSum (by omega) (groupG (by omega) μ' (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q)
          (sigmaStop (by omega) (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q ω) ω}) :
    (∑ q ∈ Finset.Icc r0 qMax, (2 : ℝ) ^ (q + 3) * (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) * (T : ℝ) *
      (1 / (psi ^ 4 * (16 : ℝ) ^ q)) ≤ 8500 * subUCBWeight (by omega) T μ') ∧
    (∑ q ∈ Finset.Icc r0 qMax, (2 : ℝ) ^ (q + 3) * (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) * (T : ℝ) *
      (if hq : q ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase q hq) else 0) ≤
      109020000 * subUCBWeight (by omega) T μ') := by
  have hK0 : 0 < K := by omega
  let W : ℝ := subUCBWeight hK0 T μ'
  let Δ₀ : ℝ := subM0 * W / (T : ℝ)
  let E1 : ∀ q, q ∈ Finset.Icc r0 qMax → Set (Tape K T) := fun q hq =>
    {ω | 7 * (Bdata q hq).B < setPullSum hK0 (groupB hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω}
  let E2 : ∀ q, q ∈ Finset.Icc r0 qMax → Set (Tape K T) := fun q hq =>
    {ω | sigmaStop hK0 Δ₀ q ω < T ∧
      setPullSum hK0 (groupB hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω ≤ 7 * (Bdata q hq).B ∧
      setPullSum hK0 (groupM hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω ≤ 7 * (Bdata q hq).B ∧
      setPullSum hK0 (groupG hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω ≤ 14 * (Bdata q hq).B}
  let E3 : ∀ q, q ∈ Finset.Icc r0 qMax → Set (Tape K T) := fun q hq =>
    {ω | sigmaStop hK0 Δ₀ q ω < T ∧
      14 * (Bdata q hq).B < setPullSum hK0 (groupG hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω}
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hM0_pos : (0 : ℝ) < subM0 := by unfold subM0; norm_num
  have hΔ₀_pos : 0 < Δ₀ := by positivity
  set S := hybridScore K T
  -- Bound E1, E3 at every level q
  have hE1_bd : ∀ q (hq : q ∈ Finset.Icc r0 qMax),
      (tapeMeasure K T μ').real (E1 q hq) ≤ 1 / (psi ^ 4 * (16 : ℝ) ^ q) := by
    intro q hq
    refine high_gap_overflow_bound hK hT μ' hμ'_eq hΔ₀_pos q (Bdata q hq) (groupB hK0 μ' Δ₀ q)
      (fun j hj => by
        have hgt := (Finset.mem_filter.mp hj).2
        have hpow : (2 : ℝ) ^ q * Δ₀ ≤ (2 : ℝ) ^ (q + 2) * Δ₀ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (le_of_lt hΔ₀_pos)
        linarith)
      (sigmaStop hK0 Δ₀ q) (sigmaStop_le_T hK0 Δ₀ q) ?_
    intro ω u huK hult huB
    have hmax := maxIdx_ge_before_sigmaStop hK0 Δ₀ q ω huK hult
    have hgt := (Finset.mem_filter.mp huB).2
    have hpow : (2 : ℝ) ^ (q + 2) * Δ₀ = 2 * ((2 : ℝ) ^ (q + 1) * Δ₀) := by ring
    change -(gap hK0 μ' (action S hK0 ω u) / 2) ≤ maxIdx hK0 ω u
    linarith
  have hE3_bd : ∀ q (hq : q ∈ Finset.Icc r0 qMax),
      (tapeMeasure K T μ').real (E3 q hq) ≤ 1 / (psi ^ 4 * (16 : ℝ) ^ q) := by
    intro q hq
    have hmg := martingale_group_bound hK hT μ' hμ'_eq hΔ₀_pos q (v₀ := 14 * (Bdata q hq).B)
    have hLq_ge : 2 + (q : ℝ) * Real.log 2 ≤ gFun (psi * (T : ℝ) / (2 * (Bdata q hq).B)) :=
      le_trans (Bdata q hq).hLtilde_ge (gFun_mono (div_pos (mul_pos psi_pos hTpos) (by linarith [(Bdata q hq).hB_ge_one]))
        (div_le_div_of_nonneg_left (le_of_lt (mul_pos psi_pos hTpos)) (by linarith [(Bdata q hq).hB_ge_one])
          (by linarith [(Bdata q hq).hB_ge_one])))
    have hB_ge : 512 * gFun (psi * (T : ℝ) / (2 * (Bdata q hq).B)) / ((2 : ℝ) ^ q * Δ₀) ^ 2 ≤ (Bdata q hq).B := by
      have hD_ge : 1 / ((2 : ℝ) ^ q * Δ₀) ^ 2 ≤ sumD hK0 μ' Δ₀ q := by
        unfold sumD; linarith [Finset.sum_nonneg (s := Finset.univ.filter (fun i : Fin K => (2 : ℝ) ^ q * Δ₀ < gap hK0 μ' i))
          (f := fun i => 1 / (gap hK0 μ' i) ^ 2) (fun _ _ => by positivity)]
      have hBeq : (Bdata q hq).B = (countA hK0 μ' Δ₀ q : ℝ) + 512 * sumD hK0 μ' Δ₀ q * gFun (psi * (T : ℝ) / (2 * (Bdata q hq).B)) :=
        (Bdata q hq).hB_eq
      have h1 := mul_le_mul_of_nonneg_left hD_ge (show (0 : ℝ) ≤ 512 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (gFun_pos (psi * (T : ℝ) / (2 * (Bdata q hq).B))))
      have hA_nn : (0 : ℝ) ≤ (countA hK0 μ' Δ₀ q : ℝ) := Nat.cast_nonneg _
      have hring : 512 * (1 / ((2 : ℝ) ^ q * Δ₀) ^ 2) * gFun (psi * (T : ℝ) / (2 * (Bdata q hq).B)) =
          512 * gFun (psi * (T : ℝ) / (2 * (Bdata q hq).B)) / ((2 : ℝ) ^ q * Δ₀) ^ 2 := by ring
      linarith only [hBeq, h2, hA_nn, hring]
    have hexp_le : 4 * (2 + (q : ℝ) * Real.log 2) ≤ ((2 : ℝ) ^ q * Δ₀) ^ 2 * (14 * (Bdata q hq).B) / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hB_ge (show (0 : ℝ) ≤ ((2 : ℝ) ^ q * Δ₀) ^ 2 by positivity)
      have hcancel : ((2 : ℝ) ^ q * Δ₀) ^ 2 * (512 * gFun (psi * (T : ℝ) / (2 * (Bdata q hq).B)) / ((2 : ℝ) ^ q * Δ₀) ^ 2) =
          512 * gFun (psi * (T : ℝ) / (2 * (Bdata q hq).B)) := by
        field_simp [show ((2 : ℝ) ^ q * Δ₀) ^ 2 ≠ 0 by positivity]
      have hqnn : (0 : ℝ) ≤ (q : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg q) (le_of_lt (Real.log_pos (by norm_num)))
      linarith only [h1, hcancel, hLq_ge, hqnn]
    have h2 : Real.exp (-(4 * (2 + (q : ℝ) * Real.log 2))) = 1 / (psi ^ 4 * (16 : ℝ) ^ q) := by
      rw [Real.exp_neg, one_div]; congr 1
      have ha : Real.exp (4 * (2 + (q : ℝ) * Real.log 2)) =
          Real.exp (4 * 2) * Real.exp ((q : ℝ) * (4 * Real.log 2)) := by rw [← Real.exp_add]; congr 1; ring
      rw [ha]; congr 1
      · unfold psi; rw [← Real.exp_nat_mul]; norm_num
      · have h16 : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; ring
        rw [← h16, ← Real.log_pow, Real.exp_log (by positivity)]
    have hneg : -((2 : ℝ) ^ q * Δ₀) ^ 2 * (14 * (Bdata q hq).B) / 2 ≤ -(4 * (2 + (q : ℝ) * Real.log 2)) := by
      linarith only [hexp_le]
    exact le_trans hmg (h2 ▸ Real.exp_le_exp.mpr hneg)
  -- Sum of 8 * 2^q * M0 * W / (psi^4 * 16^q) <= 17000 / 2 * W
  have hgeom8 : ∀ N : ℕ, ∑ q ∈ Finset.range N, (2 : ℝ) ^ q / (16 : ℝ) ^ q ≤ 8 / 7 := by
    intro N
    have hterm : ∀ q : ℕ, (2 : ℝ) ^ q / (16 : ℝ) ^ q = ((1 : ℝ) / 8) ^ q := by
      intro q; rw [← div_pow]; norm_num
    simp_rw [hterm]
    rw [geom_sum_eq (by norm_num : (1 : ℝ) / 8 ≠ 1)]
    have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 8) ^ N := by positivity
    have heq : (((1 : ℝ) / 8) ^ N - 1) / ((1 : ℝ) / 8 - 1) = (8 / 7) * (1 - ((1 : ℝ) / 8) ^ N) := by ring
    linarith only [heq, hnn]
  have hpsi4_gt : (2900 : ℝ) < psi ^ 4 := by
    have he := exp_one_gt_2713
    have hpsi : psi = Real.exp 1 * Real.exp 1 := by unfold psi; rw [← Real.exp_add]; norm_num
    rw [hpsi]
    have h1 : (7.36 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
    have h2 : (7.36 : ℝ) ^ 4 < (Real.exp 1 * Real.exp 1) ^ 4 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    linarith [show (2900 : ℝ) < (7.36 : ℝ) ^ 4 by norm_num]
  have hsum_single_16 : ∑ q ∈ Finset.Icc r0 qMax, (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q)) ≤
      8500 * W := by
    have hsub : Finset.Icc r0 qMax ⊆ Finset.range (qMax + 1) := by
      intro q hq; rw [Finset.mem_range]; exact Nat.lt_succ_of_le (Finset.mem_Icc.mp hq).2
    calc ∑ q ∈ Finset.Icc r0 qMax, (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q))
        ≤ ∑ q ∈ Finset.range (qMax + 1), (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = (8 * subM0 * W / psi ^ 4) * ∑ q ∈ Finset.range (qMax + 1), (2 : ℝ) ^ q / (16 : ℝ) ^ q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          have hΔT : Δ₀ * (T : ℝ) = subM0 * W := by simp only [Δ₀]; field_simp [ne_of_gt hTpos]
          have h2q3 : (2 : ℝ) ^ (q + 3) = 8 * (2 : ℝ) ^ q := by ring
          have hre : (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q)) =
              8 * (2 : ℝ) ^ q * (Δ₀ * (T : ℝ)) * (1 / (psi ^ 4 * (16 : ℝ) ^ q)) := by rw [h2q3]; ring
          rw [hre, hΔT]; ring
      _ ≤ (8 * subM0 * W / psi ^ 4) * (8 / 7) :=
          mul_le_mul_of_nonneg_left (hgeom8 (qMax + 1)) (by positivity)
      _ ≤ (8 * subM0 * W / 2900) * (8 / 7) := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_of_lt hpsi4_gt)
      _ ≤ 8500 * W := by unfold subM0; nlinarith
  -- Sum of Ebase over Icc r0 qMax <= 109020000 * W
  have hsum_Ebase : ∑ q ∈ Finset.Icc r0 qMax, (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) *
      (if hq : q ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase q hq) else 0) ≤
      109020000 * W := by
    have hper : ∀ q ∈ Finset.Icc r0 qMax,
        (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) *
          (if hq : q ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase q hq) else 0) ≤
        2 * ((2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q))) +
        (160 * subM0 / Real.exp 1 * W) * (1 / (2 + (q : ℝ) * Real.log 2) ^ 3) +
        (580 * (900 * subCB + 6) / Real.exp 1 * W) * (1 / (3 + (q : ℝ) * Real.log 2) ^ 2) := by
      intro q hq
      rw [dif_pos hq]
      have hun : (tapeMeasure K T μ').real (Ebase q hq) ≤
          (tapeMeasure K T μ').real (E1 q hq) + (tapeMeasure K T μ').real (E2 q hq) + (tapeMeasure K T μ').real (E3 q hq) := by
        have hEq : Ebase q hq = E1 q hq ∪ E2 q hq ∪ E3 q hq := hEbase_eq q hq
        rw [hEq]
        exact le_trans (measureReal_union_le _ _) (add_le_add_right (measureReal_union_le _ _) _)
      have h1 := hE1_bd q hq
      have h2 := clean_clock_failure_bound hK hT μ' hμ'_eq iStar hiStar_opt hΔ₀_pos hW_pos rfl q (Bdata q hq)
      have h3 := hE3_bd q hq
      have hmul := mul_le_mul_of_nonneg_left hun (show (0 : ℝ) ≤ (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) by positivity)
      have h1m := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) by positivity)
      have h3m := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) by positivity)
      have hring2 : (160 * subM0 / (Real.exp 1 * (2 + (q : ℝ) * Real.log 2) ^ 3) +
            580 * (900 * subCB + 6) / (Real.exp 1 * (3 + (q : ℝ) * Real.log 2) ^ 2)) * W =
          (160 * subM0 / Real.exp 1 * W) * (1 / (2 + (q : ℝ) * Real.log 2) ^ 3) +
          (580 * (900 * subCB + 6) / Real.exp 1 * W) * (1 / (3 + (q : ℝ) * Real.log 2) ^ 2) := by
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        field_simp [ne_of_gt (Real.exp_pos 1), show (2 + (q : ℝ) * Real.log 2) ≠ 0 by positivity,
          show (3 + (q : ℝ) * Real.log 2) ≠ 0 by positivity]
      linarith only [hmul, h1m, h2, h3m, hring2]
    have hsub : Finset.Icc r0 qMax ⊆ Finset.range (qMax + 1) := by
      intro q hq; rw [Finset.mem_range]; exact Nat.lt_succ_of_le (Finset.mem_Icc.mp hq).2
    have hsum1 : ∑ q ∈ Finset.Icc r0 qMax, (1 : ℝ) / (2 + (q : ℝ) * Real.log 2) ^ 3 ≤ 0.31 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
        (sum_inv_two_add_q_log2_cube_le (qMax + 1))
    have hsum2 : ∑ q ∈ Finset.Icc r0 qMax, (1 : ℝ) / (3 + (q : ℝ) * Real.log 2) ^ 2 ≤ 0.6 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
        (sum_inv_three_add_q_log2_sq_le (qMax + 1))
    calc ∑ q ∈ Finset.Icc r0 qMax, _
        ≤ ∑ q ∈ Finset.Icc r0 qMax,
            (2 * ((2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q))) +
            (160 * subM0 / Real.exp 1 * W) * (1 / (2 + (q : ℝ) * Real.log 2) ^ 3) +
            (580 * (900 * subCB + 6) / Real.exp 1 * W) * (1 / (3 + (q : ℝ) * Real.log 2) ^ 2)) :=
          Finset.sum_le_sum hper
      _ = 2 * (∑ q ∈ Finset.Icc r0 qMax, (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q))) +
          (160 * subM0 / Real.exp 1 * W) * (∑ q ∈ Finset.Icc r0 qMax, 1 / (2 + (q : ℝ) * Real.log 2) ^ 3) +
          (580 * (900 * subCB + 6) / Real.exp 1 * W) * (∑ q ∈ Finset.Icc r0 qMax, 1 / (3 + (q : ℝ) * Real.log 2) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (8500 * W) + (160 * subM0 / Real.exp 1 * W) * 0.31 +
          (580 * (900 * subCB + 6) / Real.exp 1 * W) * 0.6 := by
          have ha := mul_le_mul_of_nonneg_left hsum1 (show 0 ≤ 160 * subM0 / Real.exp 1 * W by positivity)
          have hb := mul_le_mul_of_nonneg_left hsum2 (show 0 ≤ 580 * (900 * subCB + 6) / Real.exp 1 * W by unfold subCB; positivity)
          linarith
      _ ≤ 109020000 * W := by
          have he := exp_one_gt_2713
          have h1 : 160 * subM0 / Real.exp 1 ≤ 160 * subM0 / 2.713 :=
            div_le_div_of_nonneg_left (by unfold subM0; norm_num) (by norm_num) (le_of_lt he)
          have h2 : 580 * (900 * subCB + 6) / Real.exp 1 ≤ 580 * (900 * subCB + 6) / 2.713 :=
            div_le_div_of_nonneg_left (by unfold subCB; norm_num) (by norm_num) (le_of_lt he)
          unfold subM0 subCB at *
          nlinarith
  exact ⟨hsum_single_16, hsum_Ebase⟩

private lemma subUCB_domino_per_q {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (μ' : Fin K → ℝ) (hμ'_eq : ∀ i, μ' i = -gap (by omega) μ' i)
    (hW_pos : 0 < subUCBWeight (by omega) T μ')
    {r0 qMax : ℕ} (hr0_le_qMax : r0 ≤ qMax)
    (hno_below_r0 : ∀ i : Fin K, 4 * (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) < gap (by omega) μ' i →
      (2 : ℝ) ^ (r0 + 2) * (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) < gap (by omega) μ' i)
    (Bdata : ∀ q, q ∈ Finset.Icc r0 qMax →
      BudgetData T (countA (by omega) μ' (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q)
        (sumD (by omega) μ' (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q)
        (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) (subUCBWeight (by omega) T μ') q)
    (Ebase : ∀ q, q ∈ Finset.Icc r0 qMax → Set (Tape K T))
    (hEbase_eq : ∀ q hq, Ebase q hq =
      {ω | 7 * (Bdata q hq).B < setPullSum (by omega) (groupB (by omega) μ' (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q)
        (sigmaStop (by omega) (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q ω) ω} ∪
      {ω | sigmaStop (by omega) (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q ω < T ∧
        setPullSum (by omega) (groupB (by omega) μ' (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q)
          (sigmaStop (by omega) (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q ω) ω ≤ 7 * (Bdata q hq).B ∧
        setPullSum (by omega) (groupM (by omega) μ' (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q)
          (sigmaStop (by omega) (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q ω) ω ≤ 7 * (Bdata q hq).B ∧
        setPullSum (by omega) (groupG (by omega) μ' (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q)
          (sigmaStop (by omega) (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q ω) ω ≤ 14 * (Bdata q hq).B} ∪
      {ω | sigmaStop (by omega) (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q ω < T ∧
        14 * (Bdata q hq).B < setPullSum (by omega) (groupG (by omega) μ' (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q)
          (sigmaStop (by omega) (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) q ω) ω}) :
    let hK0 : 0 < K := by omega
    let W : ℝ := subUCBWeight hK0 T μ'
    let Δ₀ : ℝ := subM0 * W / (T : ℝ)
    ∀ q ∈ Finset.Icc r0 qMax,
      (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (tapeMeasure K T μ').real {ω | sigmaStop hK0 Δ₀ q ω < T} ≤
      (if q ≤ 3 then (2 : ℝ) ^ (q + 3) * subM0 * W else 0) +
      (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (if hq : q ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase q hq) else 0) +
      (if hq1 : q = r0 + 1 ∧ 2 ≤ r0 then
          2 * ((2 : ℝ) ^ (r0 + 3) * Δ₀ * (T : ℝ) * (if hr : r0 ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase r0 hr) else 0)) +
          (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q))
        else 0) +
      (if hq2 : 4 ≤ q ∧ r0 + 2 ≤ q then
          4 * ((2 : ℝ) ^ ((q - 2) + 3) * Δ₀ * (T : ℝ) * (if hp : q - 2 ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase (q - 2) hp) else 0)) +
          2 * ((2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q)))
        else 0) := by
  intro hK0 W Δ₀
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hM0_pos : (0 : ℝ) < subM0 := by unfold subM0; norm_num
  have hΔ₀_pos : 0 < Δ₀ := by positivity
  set S := hybridScore K T
  have hper_q : ∀ q ∈ Finset.Icc r0 qMax,
      (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (tapeMeasure K T μ').real {ω | sigmaStop hK0 Δ₀ q ω < T} ≤
      (if q ≤ 3 then (2 : ℝ) ^ (q + 3) * subM0 * W else 0) +
      (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (if hq : q ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase q hq) else 0) +
      (if hq1 : q = r0 + 1 ∧ 2 ≤ r0 then
          2 * ((2 : ℝ) ^ (r0 + 3) * Δ₀ * (T : ℝ) * (if hr : r0 ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase r0 hr) else 0)) +
          (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q))
        else 0) +
      (if hq2 : 4 ≤ q ∧ r0 + 2 ≤ q then
          4 * ((2 : ℝ) ^ ((q - 2) + 3) * Δ₀ * (T : ℝ) * (if hp : q - 2 ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase (q - 2) hp) else 0)) +
          2 * ((2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q)))
        else 0) := by
    intro q hq
    have hqIcc := Finset.mem_Icc.mp hq
    have hΔT : Δ₀ * (T : ℝ) = subM0 * W := by simp only [Δ₀]; field_simp [ne_of_gt hTpos]
    have hnn_base : 0 ≤ (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) *
        (if hq' : q ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase q hq') else 0) := by
      rw [dif_pos hq]; exact mul_nonneg (by positivity) measureReal_nonneg
    have hnn_r1 : 0 ≤ (if hq1 : q = r0 + 1 ∧ 2 ≤ r0 then
        2 * ((2 : ℝ) ^ (r0 + 3) * Δ₀ * (T : ℝ) * (if hr : r0 ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase r0 hr) else 0)) +
        (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q)) else 0) := by
      by_cases h1 : q = r0 + 1 ∧ 2 ≤ r0
      · rw [dif_pos h1]
        have hr_nn : 0 ≤ (if hr : r0 ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase r0 hr) else 0) := by
          by_cases hr : r0 ∈ Finset.Icc r0 qMax
          · rw [dif_pos hr]; exact measureReal_nonneg
          · rw [dif_neg hr]
        exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by positivity) hr_nn)) (by positivity)
      · rw [dif_neg h1]
    have hnn_r2 : 0 ≤ (if hq2 : 4 ≤ q ∧ r0 + 2 ≤ q then
        4 * ((2 : ℝ) ^ ((q - 2) + 3) * Δ₀ * (T : ℝ) * (if hp : q - 2 ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase (q - 2) hp) else 0)) +
        2 * ((2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q))) else 0) := by
      by_cases h2 : 4 ≤ q ∧ r0 + 2 ≤ q
      · rw [dif_pos h2]
        have hp_nn : 0 ≤ (if hp : q - 2 ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase (q - 2) hp) else 0) := by
          by_cases hp : q - 2 ∈ Finset.Icc r0 qMax
          · rw [dif_pos hp]; exact measureReal_nonneg
          · rw [dif_neg hp]
        exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by positivity) hp_nn)) (by positivity)
      · rw [dif_neg h2]
    by_cases hlow : q ≤ 3
    · rw [if_pos hlow]
      have hp1 : (tapeMeasure K T μ').real {ω | sigmaStop hK0 Δ₀ q ω < T} ≤ 1 := by
        rw [Measure.real]
        have hle : tapeMeasure K T μ' {ω | sigmaStop hK0 Δ₀ q ω < T} ≤ 1 :=
          (measure_mono (Set.subset_univ _)).trans (le_of_eq measure_univ)
        have htr := ENNReal.toReal_mono ENNReal.one_ne_top hle
        rwa [ENNReal.toReal_one] at htr
      have h1 : (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (tapeMeasure K T μ').real {ω | sigmaStop hK0 Δ₀ q ω < T} ≤
          (2 : ℝ) ^ (q + 3) * subM0 * W := by
        have hm := mul_le_mul_of_nonneg_left hp1 (show (0 : ℝ) ≤ (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) by positivity)
        have heq : (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) = (2 : ℝ) ^ (q + 3) * subM0 * W := by
          rw [mul_assoc, hΔT]; ring
        linarith only [hm, heq]
      linarith only [h1, hnn_base, hnn_r1, hnn_r2]
    · push_neg at hlow
      -- q >= 4
      have hq4 : 4 ≤ q := by omega
      by_cases hqr0 : q = r0
      · -- Boundary level q = r0 >= 4: M_{r0} = ∅ so {sigmaStop r0 < T} ⊆ Ebase r0
        have hM_empty : groupM hK0 μ' Δ₀ q = ∅ := by
          ext i
          simp only [groupM, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
          intro hgt hle
          have hgt4 : 4 * Δ₀ < gap hK0 μ' i := by
            have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ q := by
              have : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
              linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
            nlinarith
          have hno := hno_below_r0 i hgt4
          rw [← hqr0] at hno
          linarith
        have hsub : {ω : Tape K T | sigmaStop hK0 Δ₀ q ω < T} ⊆ Ebase q hq := by
          intro ω hlt
          by_cases h1 : 7 * (Bdata q hq).B < setPullSum hK0 (groupB hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω
          · rw [hEbase_eq q hq]; exact Or.inl (Or.inl h1)
          · push_neg at h1
            by_cases h3 : 14 * (Bdata q hq).B < setPullSum hK0 (groupG hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω
            · rw [hEbase_eq q hq]; exact Or.inr ⟨hlt, h3⟩
            · push_neg at h3
              rw [hEbase_eq q hq]; refine Or.inl (Or.inr ⟨hlt, h1, ?_, h3⟩)
              change setPullSum hK0 (groupM hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω ≤ 7 * (Bdata q hq).B
              simp only [setPullSum, hM_empty, Finset.sum_empty]
              linarith [(Bdata q hq).hB_ge_one]
        have hm := mul_le_mul_of_nonneg_left (measureReal_mono (μ := tapeMeasure K T μ') hsub (measure_ne_top _ _))
          (show (0 : ℝ) ≤ (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) by positivity)
        have hnn0 : (0 : ℝ) ≤ if q ≤ 3 then (2 : ℝ) ^ (q + 3) * subM0 * W else 0 := by
          split_ifs <;> positivity
        rw [dif_pos hq]
        linarith only [hm, hnn0, hnn_r1, hnn_r2]
      · by_cases hqr1 : q = r0 + 1
        · -- Boundary level q = r0 + 1 >= 4, so r0 >= 3 >= 2
          have hr0_2 : 2 ≤ r0 := by omega
          have hr0_mem : r0 ∈ Finset.Icc r0 qMax := Finset.mem_Icc.mpr ⟨le_refl r0, hr0_le_qMax⟩
          have hM_r0_empty : groupM hK0 μ' Δ₀ r0 = ∅ := by
            ext i
            simp only [groupM, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
            intro hgt hle
            have hgt4 : 4 * Δ₀ < gap hK0 μ' i := by
              have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ r0 := by
                have : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ r0 := pow_le_pow_right₀ (by norm_num) (by omega)
                linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
              nlinarith
            linarith [hno_below_r0 i hgt4]
          -- {sigmaStop q < T} ⊆ Ebase q ∪ {S_{M_q}(sigmaStop r0) > 7 B_q*} ∪ Ebase r0
          let E4b : Set (Tape K T) := {ω | 7 * (Bdata q hq).B < setPullSum hK0 (groupM hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ r0 ω) ω}
          have hsub : {ω : Tape K T | sigmaStop hK0 Δ₀ q ω < T} ⊆ Ebase q hq ∪ E4b ∪ Ebase r0 hr0_mem := by
            intro ω hlt
            by_cases hb : ω ∈ Ebase q hq
            · exact Or.inl (Or.inl hb)
            · by_cases h4b : ω ∈ E4b
              · exact Or.inl (Or.inr h4b)
              · right
                -- Must have S_{M_q}(sigmaStop q) > 7 B_q* while S_{M_q}(sigmaStop r0) <= 7 B_q*, so sigmaStop r0 < sigmaStop q < T
                have hb' := hb; rw [hEbase_eq q hq] at hb'
                have h1 : setPullSum hK0 (groupB hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω ≤ 7 * (Bdata q hq).B :=
                  not_lt.mp (fun h => hb' (Or.inl (Or.inl h)))
                have h3 : setPullSum hK0 (groupG hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω ≤ 14 * (Bdata q hq).B :=
                  not_lt.mp (fun h => hb' (Or.inr ⟨hlt, h⟩))
                have hMgt : 7 * (Bdata q hq).B < setPullSum hK0 (groupM hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω := by
                  by_contra hMle; push_neg at hMle; exact hb' (Or.inl (Or.inr ⟨hlt, h1, hMle, h3⟩))
                have hMle_r0 : setPullSum hK0 (groupM hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ r0 ω) ω ≤ 7 * (Bdata q hq).B :=
                  not_lt.mp h4b
                have hsig_r0_lt : sigmaStop hK0 Δ₀ r0 ω < T := by
                  by_contra hge
                  push_neg at hge
                  have heq_r0 : sigmaStop hK0 Δ₀ r0 ω = T := le_antisymm (sigmaStop_le_T hK0 Δ₀ r0 ω) hge
                  have hmono_M : setPullSum hK0 (groupM hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω ≤
                      setPullSum hK0 (groupM hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ r0 ω) ω := by
                    unfold setPullSum
                    refine Finset.sum_le_sum (fun j _ => Nat.cast_le.mpr (counts_mono S hK0 ω ?_ j))
                    rw [heq_r0]; exact le_of_lt hlt
                  linarith
                -- Since M_{r0} = ∅ and sigmaStop r0 < T, ω ∈ Ebase r0
                by_cases hr1 : 7 * (Bdata r0 hr0_mem).B < setPullSum hK0 (groupB hK0 μ' Δ₀ r0) (sigmaStop hK0 Δ₀ r0 ω) ω
                · rw [hEbase_eq r0 hr0_mem]; exact Or.inl (Or.inl hr1)
                · push_neg at hr1
                  by_cases hr3 : 14 * (Bdata r0 hr0_mem).B < setPullSum hK0 (groupG hK0 μ' Δ₀ r0) (sigmaStop hK0 Δ₀ r0 ω) ω
                  · rw [hEbase_eq r0 hr0_mem]; exact Or.inr ⟨hsig_r0_lt, hr3⟩
                  · push_neg at hr3
                    rw [hEbase_eq r0 hr0_mem]; refine Or.inl (Or.inr ⟨hsig_r0_lt, hr1, ?_, hr3⟩)
                    change setPullSum hK0 (groupM hK0 μ' Δ₀ r0) (sigmaStop hK0 Δ₀ r0 ω) ω ≤ 7 * (Bdata r0 hr0_mem).B
                    simp only [setPullSum, hM_r0_empty, Finset.sum_empty]
                    linarith [(Bdata r0 hr0_mem).hB_ge_one]
          -- Bound P(E4b) <= 1 / (psi^4 * 16^q) by Lemma 5.2 (since M_{r0+1} ⊆ B_{r0})
          have hE4b_bd : (tapeMeasure K T μ').real E4b ≤ 1 / (psi ^ 4 * (16 : ℝ) ^ q) := by
            refine high_gap_overflow_bound hK hT μ' hμ'_eq hΔ₀_pos q (Bdata q hq) (groupM hK0 μ' Δ₀ q)
              (fun j hj => (Finset.mem_filter.mp hj).2.1)
              (sigmaStop hK0 Δ₀ r0) (sigmaStop_le_T hK0 Δ₀ r0) ?_
            intro ω u huK hult huM
            have hmax := maxIdx_ge_before_sigmaStop hK0 Δ₀ r0 ω huK hult
            have hgt_q := (Finset.mem_filter.mp huM).2.1
            have hgt4 : 4 * Δ₀ < gap hK0 μ' (action S hK0 ω u) := by
              have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ q := by
                have : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
                linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
              nlinarith
            have hgt_r0 := hno_below_r0 _ hgt4
            have hpow : (2 : ℝ) ^ (r0 + 2) * Δ₀ = 2 * ((2 : ℝ) ^ (r0 + 1) * Δ₀) := by ring
            change -(gap hK0 μ' (action S hK0 ω u) / 2) ≤ maxIdx hK0 ω u
            linarith
          have hun := le_trans (measureReal_mono (μ := tapeMeasure K T μ') hsub (measure_ne_top _ _))
            (le_trans (measureReal_union_le _ _) (add_le_add_right (measureReal_union_le _ _) _))
          have hmul := mul_le_mul_of_nonneg_left hun (show (0 : ℝ) ≤ (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) by positivity)
          have h4bm := mul_le_mul_of_nonneg_left hE4b_bd (show (0 : ℝ) ≤ (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) by positivity)
          have hpow2 : (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) = 2 * ((2 : ℝ) ^ (r0 + 3) * Δ₀ * (T : ℝ)) := by
            rw [hqr1]; ring
          have hpow2_m : (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (tapeMeasure K T μ').real (Ebase r0 hr0_mem) =
              2 * ((2 : ℝ) ^ (r0 + 3) * Δ₀ * (T : ℝ) * (tapeMeasure K T μ').real (Ebase r0 hr0_mem)) := by
            rw [hpow2]; ring
          have hnn0 : (0 : ℝ) ≤ if q ≤ 3 then (2 : ℝ) ^ (q + 3) * subM0 * W else 0 := by split_ifs <;> positivity
          rw [dif_pos hq, dif_pos ⟨hqr1, hr0_2⟩, dif_pos hr0_mem]
          linarith only [hmul, h4bm, hpow2_m, hnn0, hnn_r2]
        · -- General level q >= max(4, r0 + 2): 2-step domino reduction!
          have hq_r02 : r0 + 2 ≤ q := by omega
          have hqm2_mem : q - 2 ∈ Finset.Icc r0 qMax := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hgen : (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (tapeMeasure K T μ').real {ω | sigmaStop hK0 Δ₀ q ω < T} ≤
              (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (tapeMeasure K T μ').real (Ebase q hq) +
              4 * ((2 : ℝ) ^ ((q - 2) + 3) * Δ₀ * (T : ℝ) * (tapeMeasure K T μ').real (Ebase (q - 2) hqm2_mem)) +
              2 * ((2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q))) :=
            subUCB_domino_general_level hK hT μ' hμ'_eq hΔ₀_pos hq hq4 hq_r02 Bdata Ebase hEbase_eq
          have hnn0 : (0 : ℝ) ≤ if q ≤ 3 then (2 : ℝ) ^ (q + 3) * subM0 * W else 0 := by split_ifs <;> positivity
          rw [dif_pos hq, dif_neg (fun h => hqr1 h.1), dif_pos ⟨hq4, hq_r02⟩, dif_pos hqm2_mem]
          linarith only [hgen, hnn0]
  exact hper_q

-- Helper: Step 5.4 stopping-time domino sum bound.

private lemma subUCB_domino_sum_bound {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (μ' : Fin K → ℝ) (hμ'_eq : ∀ i, μ' i = -gap (by omega) μ' i)
    (iStar : Fin K) (hiStar_opt : μ' iStar = 0)
    (hW_pos : 0 < subUCBWeight (by omega) T μ')
    {r0 qMax : ℕ} (hr0_le_qMax : r0 ≤ qMax)
    (hr0_ne : (shellSub (by omega) μ' (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) r0).Nonempty)
    (hqMax_ne : (shellSub (by omega) μ' (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) qMax).Nonempty)
    (hno_below_r0 : ∀ i : Fin K, 4 * (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) < gap (by omega) μ' i →
      (2 : ℝ) ^ (r0 + 2) * (subM0 * subUCBWeight (by omega) T μ' / (T : ℝ)) < gap (by omega) μ' i) :
    let hK0 : 0 < K := by omega
    let W : ℝ := subUCBWeight hK0 T μ'
    let Δ₀ : ℝ := subM0 * W / (T : ℝ)
    ∑ q ∈ Finset.Icc r0 qMax, (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) *
      (tapeMeasure K T μ').real {ω | sigmaStop hK0 Δ₀ q ω < T} ≤
      (120 * subM0 + 7 * 109020000 + 3 * 8500) * W := by
  intro hK0 W Δ₀
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hM0_pos : (0 : ℝ) < subM0 := by unfold subM0; norm_num
  have hΔ₀_pos : 0 < Δ₀ := by positivity
  set S := hybridScore K T
  -- Step 5.4: Bound the stopping-time sum ∑_{q ∈ Icc r0 qMax} 2^(q+3) * Δ₀ * T * P(sigma_q < T)
  have hbd_all : ∀ q ∈ Finset.Icc r0 qMax,
      Nonempty (BudgetData T (countA hK0 μ' Δ₀ q) (sumD hK0 μ' Δ₀ q) Δ₀ W q) := fun q hq =>
    exists_budget hK hT μ' (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2 hW_pos hr0_ne hqMax_ne
  -- Choose a budget function Bdata q for q ∈ Icc r0 qMax
  let Bdata : ∀ q, q ∈ Finset.Icc r0 qMax → BudgetData T (countA hK0 μ' Δ₀ q) (sumD hK0 μ' Δ₀ q) Δ₀ W q :=
    fun q hq => Classical.choice (hbd_all q hq)
  let E1 : ∀ q, q ∈ Finset.Icc r0 qMax → Set (Tape K T) := fun q hq =>
    {ω | 7 * (Bdata q hq).B < setPullSum hK0 (groupB hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω}
  let E2 : ∀ q, q ∈ Finset.Icc r0 qMax → Set (Tape K T) := fun q hq =>
    {ω | sigmaStop hK0 Δ₀ q ω < T ∧
      setPullSum hK0 (groupB hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω ≤ 7 * (Bdata q hq).B ∧
      setPullSum hK0 (groupM hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω ≤ 7 * (Bdata q hq).B ∧
      setPullSum hK0 (groupG hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω ≤ 14 * (Bdata q hq).B}
  let E3 : ∀ q, q ∈ Finset.Icc r0 qMax → Set (Tape K T) := fun q hq =>
    {ω | sigmaStop hK0 Δ₀ q ω < T ∧
      14 * (Bdata q hq).B < setPullSum hK0 (groupG hK0 μ' Δ₀ q) (sigmaStop hK0 Δ₀ q ω) ω}
  let Ebase : ∀ q, q ∈ Finset.Icc r0 qMax → Set (Tape K T) := fun q hq =>
    E1 q hq ∪ E2 q hq ∪ E3 q hq
  have ⟨hsum_single_16_raw, hsum_Ebase_raw⟩ := subUCB_ebase_sum_bound hK hT μ' hμ'_eq iStar hiStar_opt hW_pos Bdata Ebase (fun _ _ => rfl)
  have hsum_single_16 : ∑ q ∈ Finset.Icc r0 qMax, (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q)) ≤ 8500 * W :=
    hsum_single_16_raw
  have hsum_Ebase : ∑ q ∈ Finset.Icc r0 qMax, (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) *
      (if hq : q ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase q hq) else 0) ≤ 109020000 * W :=
    hsum_Ebase_raw
  -- Exhaustive 3-regime bound on ∑_{q ∈ Icc r0 qMax} 2^(q+3) * Δ₀ * T * P(sigmaStop q < T)
  have hsum_sigma : ∑ q ∈ Finset.Icc r0 qMax, (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) *
      (tapeMeasure K T μ').real {ω | sigmaStop hK0 Δ₀ q ω < T} ≤
      (120 * subM0 + 7 * 109020000 + 3 * 8500) * W := by
    have hper_q := subUCB_domino_per_q hK hT μ' hμ'_eq hW_pos hr0_le_qMax hno_below_r0 Bdata Ebase (fun _ _ => rfl)
    -- Sum hper_q over q ∈ Icc r0 qMax
    have hsum1 : ∑ q ∈ Finset.Icc r0 qMax, (if q ≤ 3 then (2 : ℝ) ^ (q + 3) * subM0 * W else 0) ≤ 120 * subM0 * W := by
      have hsub : (Finset.Icc r0 qMax).filter (fun q => q ≤ 3) ⊆ Finset.range 4 := by
        intro q hq; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hq).2; omega
      calc ∑ q ∈ Finset.Icc r0 qMax, (if q ≤ 3 then (2 : ℝ) ^ (q + 3) * subM0 * W else 0)
          = ∑ q ∈ (Finset.Icc r0 qMax).filter (fun q => q ≤ 3), (2 : ℝ) ^ (q + 3) * subM0 * W := by
            rw [Finset.sum_filter]
        _ ≤ ∑ q ∈ Finset.range 4, (2 : ℝ) ^ (q + 3) * subM0 * W :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = 120 * subM0 * W := by
            simp [Finset.sum_range_succ]; ring
    have hsum3 : ∑ q ∈ Finset.Icc r0 qMax,
        (if hq1 : q = r0 + 1 ∧ 2 ≤ r0 then
          2 * ((2 : ℝ) ^ (r0 + 3) * Δ₀ * (T : ℝ) * (if hr : r0 ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase r0 hr) else 0)) +
          (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q))
        else 0) ≤ 2 * (109020000 * W) + 8500 * W := by
      have ha : ∑ q ∈ Finset.Icc r0 qMax,
          (if q = r0 + 1 ∧ 2 ≤ r0 then
            2 * ((2 : ℝ) ^ (r0 + 3) * Δ₀ * (T : ℝ) * (if hr : r0 ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase r0 hr) else 0))
          else 0) ≤ 2 * (109020000 * W) := by
        by_cases hmem : r0 + 1 ∈ Finset.Icc r0 qMax
        · rw [Finset.sum_eq_single (r0 + 1)]
          · by_cases hr2 : 2 ≤ r0
            · rw [if_pos ⟨rfl, hr2⟩]
              have hr0_mem : r0 ∈ Finset.Icc r0 qMax := Finset.mem_Icc.mpr ⟨le_refl r0, hr0_le_qMax⟩
              have hsingle := Finset.single_le_sum
                (s := Finset.Icc r0 qMax)
                (f := fun p => (2 : ℝ) ^ (p + 3) * Δ₀ * (T : ℝ) *
                  (if hp : p ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase p hp) else 0))
                (fun p _ => by
                  dsimp only
                  by_cases hp : p ∈ Finset.Icc r0 qMax
                  · rw [dif_pos hp]; exact mul_nonneg (by positivity) measureReal_nonneg
                  · rw [dif_neg hp]; exact mul_nonneg (by positivity) (le_refl 0))
                hr0_mem
              dsimp only at hsingle
              linarith only [hsingle, hsum_Ebase]
            · rw [if_neg (by tauto)]; positivity
          · intro q _ hne; rw [if_neg (by tauto)]
          · intro h; exact absurd hmem h
        · have h0 : ∑ q ∈ Finset.Icc r0 qMax,
              (if q = r0 + 1 ∧ 2 ≤ r0 then
                2 * ((2 : ℝ) ^ (r0 + 3) * Δ₀ * (T : ℝ) * (if hr : r0 ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase r0 hr) else 0))
              else 0) = 0 := Finset.sum_eq_zero (fun q hq => if_neg (fun ⟨heq, _⟩ => hmem (heq ▸ hq)))
          rw [h0]; positivity
      have hb : ∑ q ∈ Finset.Icc r0 qMax,
          (if q = r0 + 1 ∧ 2 ≤ r0 then (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q)) else 0) ≤
          8500 * W := by
        calc _ ≤ ∑ q ∈ Finset.Icc r0 qMax, (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q)) :=
              Finset.sum_le_sum (fun q _ => by split_ifs; exact le_refl _; positivity)
          _ ≤ 8500 * W := hsum_single_16
      have hsplit : ∑ q ∈ Finset.Icc r0 qMax,
          (if hq1 : q = r0 + 1 ∧ 2 ≤ r0 then
            2 * ((2 : ℝ) ^ (r0 + 3) * Δ₀ * (T : ℝ) * (if hr : r0 ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase r0 hr) else 0)) +
            (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q))
          else 0) =
          (∑ q ∈ Finset.Icc r0 qMax,
            if q = r0 + 1 ∧ 2 ≤ r0 then
              2 * ((2 : ℝ) ^ (r0 + 3) * Δ₀ * (T : ℝ) * (if hr : r0 ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase r0 hr) else 0))
            else 0) +
          (∑ q ∈ Finset.Icc r0 qMax,
            if q = r0 + 1 ∧ 2 ≤ r0 then (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q)) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun q _ => by split_ifs <;> ring)
      linarith only [ha, hb, hsplit]
    have hsum4 : ∑ q ∈ Finset.Icc r0 qMax,
        (if hq2 : 4 ≤ q ∧ r0 + 2 ≤ q then
          4 * ((2 : ℝ) ^ ((q - 2) + 3) * Δ₀ * (T : ℝ) * (if hp : q - 2 ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase (q - 2) hp) else 0)) +
          2 * ((2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q)))
        else 0) ≤ 4 * (109020000 * W) + 2 * (8500 * W) := by
      have ha : ∑ q ∈ Finset.Icc r0 qMax,
          (if 4 ≤ q ∧ r0 + 2 ≤ q then
            4 * ((2 : ℝ) ^ ((q - 2) + 3) * Δ₀ * (T : ℝ) * (if hp : q - 2 ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase (q - 2) hp) else 0))
          else 0) ≤ 4 * (109020000 * W) := by
        rw [← Finset.sum_filter]
        have hbij : ∑ q ∈ (Finset.Icc r0 qMax).filter (fun q => 4 ≤ q ∧ r0 + 2 ≤ q),
            4 * ((2 : ℝ) ^ ((q - 2) + 3) * Δ₀ * (T : ℝ) * (if hp : q - 2 ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase (q - 2) hp) else 0)) ≤
            4 * ∑ p ∈ Finset.Icc r0 qMax, (2 : ℝ) ^ (p + 3) * Δ₀ * (T : ℝ) *
              (if hp : p ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase p hp) else 0) := by
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have himg : ((Finset.Icc r0 qMax).filter (fun q => 4 ≤ q ∧ r0 + 2 ≤ q)).image (fun q => q - 2) ⊆ Finset.Icc r0 qMax := by
            intro p hp
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
            have hqf := Finset.mem_filter.mp hq
            have hqIcc := Finset.mem_Icc.mp hqf.1
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hinj : Set.InjOn (fun q : ℕ => q - 2) (((Finset.Icc r0 qMax).filter (fun q => 4 ≤ q ∧ r0 + 2 ≤ q)) : Set ℕ) := by
            intro a ha b hb hab
            have haf := (Finset.mem_filter.mp ha).2
            have hbf := (Finset.mem_filter.mp hb).2
            dsimp only at hab; omega
          let fE : ℕ → ℝ := fun p => (2 : ℝ) ^ (p + 3) * Δ₀ * (T : ℝ) *
            (if hp : p ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase p hp) else 0)
          calc ∑ q ∈ (Finset.Icc r0 qMax).filter (fun q => 4 ≤ q ∧ r0 + 2 ≤ q), fE (q - 2)
              = ∑ p ∈ ((Finset.Icc r0 qMax).filter (fun q => 4 ≤ q ∧ r0 + 2 ≤ q)).image (fun q => q - 2), fE p :=
                (Finset.sum_image (f := fE) (fun a ha b hb hab => hinj ha hb hab)).symm
            _ ≤ ∑ p ∈ Finset.Icc r0 qMax, fE p :=
                Finset.sum_le_sum_of_subset_of_nonneg himg (fun p _ _ => by
                  dsimp only [fE]
                  by_cases hp : p ∈ Finset.Icc r0 qMax
                  · rw [dif_pos hp]; exact mul_nonneg (by positivity) measureReal_nonneg
                  · rw [dif_neg hp]; exact mul_nonneg (by positivity) (le_refl 0))
        exact le_trans hbij (mul_le_mul_of_nonneg_left hsum_Ebase (by norm_num))
      have hb : ∑ q ∈ Finset.Icc r0 qMax,
          (if 4 ≤ q ∧ r0 + 2 ≤ q then 2 * ((2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q))) else 0) ≤
          2 * (8500 * W) := by
        calc _ ≤ ∑ q ∈ Finset.Icc r0 qMax, 2 * ((2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q))) :=
              Finset.sum_le_sum (fun q _ => by split_ifs; exact le_refl _; positivity)
          _ = 2 * ∑ q ∈ Finset.Icc r0 qMax, (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q)) := by
              rw [← Finset.mul_sum]
          _ ≤ 2 * (8500 * W) := mul_le_mul_of_nonneg_left hsum_single_16 (by norm_num)
      have hsplit : ∑ q ∈ Finset.Icc r0 qMax,
          (if hq2 : 4 ≤ q ∧ r0 + 2 ≤ q then
            4 * ((2 : ℝ) ^ ((q - 2) + 3) * Δ₀ * (T : ℝ) * (if hp : q - 2 ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase (q - 2) hp) else 0)) +
            2 * ((2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q)))
          else 0) =
          (∑ q ∈ Finset.Icc r0 qMax,
            if 4 ≤ q ∧ r0 + 2 ≤ q then
              4 * ((2 : ℝ) ^ ((q - 2) + 3) * Δ₀ * (T : ℝ) * (if hp : q - 2 ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase (q - 2) hp) else 0))
            else 0) +
          (∑ q ∈ Finset.Icc r0 qMax,
            if 4 ≤ q ∧ r0 + 2 ≤ q then 2 * ((2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q))) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun q _ => by split_ifs <;> ring)
      linarith only [ha, hb, hsplit]
    calc ∑ q ∈ Finset.Icc r0 qMax, _
        ≤ ∑ q ∈ Finset.Icc r0 qMax,
            ((if q ≤ 3 then (2 : ℝ) ^ (q + 3) * subM0 * W else 0) +
            (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (if hq : q ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase q hq) else 0) +
            (if hq1 : q = r0 + 1 ∧ 2 ≤ r0 then
                2 * ((2 : ℝ) ^ (r0 + 3) * Δ₀ * (T : ℝ) * (if hr : r0 ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase r0 hr) else 0)) +
                (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q))
              else 0) +
            (if hq2 : 4 ≤ q ∧ r0 + 2 ≤ q then
                4 * ((2 : ℝ) ^ ((q - 2) + 3) * Δ₀ * (T : ℝ) * (if hp : q - 2 ∈ Finset.Icc r0 qMax then (tapeMeasure K T μ').real (Ebase (q - 2) hp) else 0)) +
                2 * ((2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (1 / (psi ^ 4 * (16 : ℝ) ^ q)))
              else 0)) := Finset.sum_le_sum hper_q
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ 120 * subM0 * W + 109020000 * W + (2 * (109020000 * W) + 8500 * W) +
            (4 * (109020000 * W) + 2 * (8500 * W)) :=
          add_le_add (add_le_add (add_le_add hsum1 hsum_Ebase) hsum3) hsum4
      _ = (120 * subM0 + 7 * 109020000 + 3 * 8500) * W := by ring
  exact hsum_sigma

-- Main Theorem 1(2): Uniform Finite-Time Sub-UCB Bound (R_T(μ) <= 1.1e9 * W).

theorem subUCB_regret_bound {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T) (μ : Fin K → ℝ) :
    regret (hybridScore K T) (by omega) μ ≤ subC2 * subUCBWeight (by omega) T μ := by
  have hK0 : 0 < K := by omega
  have hT2 : 2 ≤ T := by omega
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  -- WLOG shift μ so maxMean = 0
  let μ' : Fin K → ℝ := fun i => μ i - maxMean hK0 μ
  rw [← regret_hybrid_shift hK0 μ (maxMean hK0 μ), ← subUCBWeight_sub_const hK0 T μ (maxMean hK0 μ)]
  have hμ'_eq : ∀ i : Fin K, μ' i = -gap hK0 μ' i := fun i => by
    rw [gap_sub_const]; simp only [μ', gap]; ring
  obtain ⟨iStar, hiStar_gap⟩ := exists_optimal_arm hK0 μ'
  have hiStar_opt : μ' iStar = 0 := by rw [hμ'_eq, hiStar_gap, neg_zero]
  set S := hybridScore K T
  set W : ℝ := subUCBWeight hK0 T μ'
  -- Case 1: all gaps are 0
  by_cases hall0 : ∀ i : Fin K, gap hK0 μ' i = 0
  · rw [regret_eq_zero_of_all_gaps_zero S hK0 μ' hall0]
    exact mul_nonneg (by unfold subC2; norm_num) (subUCBWeight_nonneg hK0 (by omega) μ')
  push_neg at hall0
  obtain ⟨iPos, hiPos⟩ := hall0
  have hiPos_gt : 0 < gap hK0 μ' iPos := lt_of_le_of_ne (gap_nonneg hK0 μ' iPos) hiPos.symm
  have hW_pos : 0 < W := by
    have hmem : iPos ∈ Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ' i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ iPos, hiPos_gt⟩
    have hlogT : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
    have hle := Finset.single_le_sum (f := fun i => gap hK0 μ' i + Real.log (T : ℝ) / gap hK0 μ' i)
      (fun i hi => by
        have hg := (Finset.mem_filter.mp hi).2
        exact add_nonneg (le_of_lt hg) (div_nonneg hlogT (le_of_lt hg))) hmem
    have hle' : gap hK0 μ' iPos + Real.log (T : ℝ) / gap hK0 μ' iPos ≤ W := hle
    have hdiv : 0 ≤ Real.log (T : ℝ) / gap hK0 μ' iPos := div_nonneg hlogT (le_of_lt hiPos_gt)
    linarith
  set Δ₀ : ℝ := subM0 * W / (T : ℝ)
  have hM0_pos : (0 : ℝ) < subM0 := by unfold subM0; norm_num
  have hΔ₀_pos : 0 < Δ₀ := by positivity
  -- Case 2: all gaps <= 4 * Δ₀
  by_cases hsmall : ∀ i : Fin K, gap hK0 μ' i ≤ 4 * Δ₀
  · have hpath : ∀ ω : Tape K T, pathRegret S hK0 μ' ω ≤ (1 + 4 * subM0) * W := by
      intro ω
      unfold pathRegret
      rw [Fin.sum_univ_eq_sum_range (fun t => gap hK0 μ' (action S hK0 ω t))]
      have hun : Finset.range T = Finset.range K ∪ Finset.Ico K T := by
        ext u; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range K) (Finset.Ico K T) :=
        Finset.disjoint_left.mpr (fun u h1 h2 => by
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)
      rw [hun, Finset.sum_union hdisj]
      have hinit : ∑ t ∈ Finset.range K, gap hK0 μ' (action S hK0 ω t) ≤ W := by
        rw [← Fin.sum_univ_eq_sum_range (fun t => gap hK0 μ' (action S hK0 ω t))]
        have hact : ∀ i : Fin K, action S hK0 ω i.1 = i := fun i => action_init S hK0 ω i.2
        simp_rw [hact]
        have hlogT : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
        calc ∑ i : Fin K, gap hK0 μ' i
            = ∑ i ∈ Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ' i), gap hK0 μ' i := by
              symm; refine Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hnot => ?_)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
              exact le_antisymm hnot (gap_nonneg hK0 μ' i)
          _ ≤ W := Finset.sum_le_sum (fun i hi => by
              have hg := (Finset.mem_filter.mp hi).2
              linarith [div_nonneg hlogT (le_of_lt hg)])
      have hpost : ∑ t ∈ Finset.Ico K T, gap hK0 μ' (action S hK0 ω t) ≤ 4 * subM0 * W := by
        calc ∑ t ∈ Finset.Ico K T, gap hK0 μ' (action S hK0 ω t)
            ≤ ∑ _t ∈ Finset.Ico K T, (4 * Δ₀) := Finset.sum_le_sum (fun t _ => hsmall _)
          _ = ((Finset.Ico K T).card : ℝ) * (4 * Δ₀) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (T : ℝ) * (4 * Δ₀) := by
              have hcard : ((Finset.Ico K T).card : ℝ) ≤ (T : ℝ) := by
                rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le T K
              exact mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 4 * subM0 * W := by simp only [Δ₀]; field_simp [ne_of_gt hTpos]
      linarith
    calc regret S hK0 μ' = ∫ ω, pathRegret S hK0 μ' ω ∂(tapeMeasure K T μ') := rfl
      _ ≤ ∫ _ω, ((1 + 4 * subM0) * W) ∂(tapeMeasure K T μ') :=
          integral_mono (integrable_pathRegret S hK0 μ') (integrable_const _) hpath
      _ = (1 + 4 * subM0) * W := by simp
      _ ≤ subC2 * W := mul_le_mul_of_nonneg_right (by unfold subM0 subC2; norm_num) (le_of_lt hW_pos)
  -- Case 3: nonempty high-gap set {i : Δ_i > 4 * Δ₀}
  push_neg at hsmall
  obtain ⟨iHigh, hiHigh⟩ := hsmall
  -- Find Qtop such that all gaps <= 2^(Qtop + 3) * Δ₀
  obtain ⟨Qtop, hQtop⟩ : ∃ Qtop : ℕ, ∀ i : Fin K, gap hK0 μ' i ≤ (2 : ℝ) ^ (Qtop + 3) * Δ₀ := by
    set gmax : ℝ := Finset.univ.sup' ⟨⟨0, hK0⟩, Finset.mem_univ _⟩ (gap hK0 μ')
    obtain ⟨N, hN⟩ := exists_nat_gt (gmax / Δ₀)
    refine ⟨N, fun i => ?_⟩
    have hgi : gap hK0 μ' i ≤ gmax := Finset.le_sup' (gap hK0 μ') (Finset.mem_univ i)
    have hpow : (N : ℝ) < (2 : ℝ) ^ (N + 3) := by
      have : N < 2 ^ (N + 3) := lt_trans Nat.lt_two_pow_self
        (Nat.pow_lt_pow_right (by norm_num) (by omega))
      exact_mod_cast this
    have h1 := (div_lt_iff₀ hΔ₀_pos).mp hN
    nlinarith
  set neShells : Finset ℕ := (Finset.range (Qtop + 1)).filter (fun q => (shellSub hK0 μ' Δ₀ q).Nonempty)
  have hcover_high : ∀ i : Fin K, 4 * Δ₀ < gap hK0 μ' i → ∃ q ∈ neShells, i ∈ shellSub hK0 μ' Δ₀ q := by
    intro i hgt
    have hgen : ∀ n : ℕ, gap hK0 μ' i ≤ (2 : ℝ) ^ (n + 2) * Δ₀ → 4 * Δ₀ < gap hK0 μ' i →
        ∃ q < n, i ∈ shellSub hK0 μ' Δ₀ q := by
      intro n
      induction n with
      | zero => intro h1 h2; norm_num at h1; linarith
      | succ m ihm =>
        intro h1 h2
        by_cases hmid : gap hK0 μ' i ≤ (2 : ℝ) ^ (m + 2) * Δ₀
        · obtain ⟨q, hqm, hmem⟩ := ihm hmid h2
          exact ⟨q, Nat.lt_succ_of_lt hqm, hmem⟩
        · push_neg at hmid
          exact ⟨m, Nat.lt_succ_self m, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmid, h1⟩⟩
    obtain ⟨q, hqlt, hmem⟩ := hgen (Qtop + 1) (by simpa [Nat.add_assoc] using hQtop i) hgt
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqlt, ⟨i, hmem⟩⟩, hmem⟩
  have hneShells_ne : neShells.Nonempty := by
    obtain ⟨q, hq, _⟩ := hcover_high iHigh hiHigh
    exact ⟨q, hq⟩
  set r0 : ℕ := neShells.min' hneShells_ne
  set qMax : ℕ := neShells.max' hneShells_ne
  have hr0_ne : (shellSub hK0 μ' Δ₀ r0).Nonempty :=
    (Finset.mem_filter.mp (Finset.min'_mem neShells hneShells_ne)).2
  have hqMax_ne : (shellSub hK0 μ' Δ₀ qMax).Nonempty :=
    (Finset.mem_filter.mp (Finset.max'_mem neShells hneShells_ne)).2
  have hr0_le_qMax : r0 ≤ qMax := Finset.min'_le neShells qMax (Finset.max'_mem neShells hneShells_ne)
  have hno_below_r0 : ∀ i : Fin K, 4 * Δ₀ < gap hK0 μ' i → (2 : ℝ) ^ (r0 + 2) * Δ₀ < gap hK0 μ' i := by
    intro i hi
    obtain ⟨q, hq, hmem⟩ := hcover_high i hi
    have hr0_le_q : r0 ≤ q := Finset.min'_le _ q hq
    have hpow : (2 : ℝ) ^ (r0 + 2) ≤ (2 : ℝ) ^ (q + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hgt := (Finset.mem_filter.mp hmem).2.1
    nlinarith
  -- Step 5.1: Pathwise decomposition (5.1)
  have hpath51 : ∀ ω : Tape K T,
      pathRegret S hK0 μ' ω ≤
        (1 + 4 * subM0) * W +
        (∑ i ∈ Finset.univ.filter (fun i : Fin K => 4 * Δ₀ < gap hK0 μ' i),
          gap hK0 μ' i * ∑ t ∈ Finset.Ico K T,
            if action S hK0 ω t = i ∧
              -(gap hK0 μ' i / 2) ≤ S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
            then (1 : ℝ) else 0) +
        ∑ q ∈ Finset.Icc r0 qMax,
          if sigmaStop hK0 Δ₀ q ω < T then (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) else 0 := by
    intro ω
    unfold pathRegret
    rw [Fin.sum_univ_eq_sum_range (fun t => gap hK0 μ' (action S hK0 ω t))]
    have hun : Finset.range T = Finset.range K ∪ Finset.Ico K T := by
      ext u; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range K) (Finset.Ico K T) :=
      Finset.disjoint_left.mpr (fun u h1 h2 => by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)
    rw [hun, Finset.sum_union hdisj]
    have hinit : ∑ t ∈ Finset.range K, gap hK0 μ' (action S hK0 ω t) ≤ W := by
      rw [← Fin.sum_univ_eq_sum_range (fun t => gap hK0 μ' (action S hK0 ω t))]
      have hact : ∀ i : Fin K, action S hK0 ω i.1 = i := fun i => action_init S hK0 ω i.2
      simp_rw [hact]
      have hlogT : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
      calc ∑ i : Fin K, gap hK0 μ' i
          = ∑ i ∈ Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ' i), gap hK0 μ' i := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hnot => ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            exact le_antisymm hnot (gap_nonneg hK0 μ' i)
        _ ≤ W := Finset.sum_le_sum (fun i hi => by
            have hg := (Finset.mem_filter.mp hi).2
            linarith [div_nonneg hlogT (le_of_lt hg)])
    have hpost_term : ∀ t ∈ Finset.Ico K T, gap hK0 μ' (action S hK0 ω t) ≤
        4 * Δ₀ +
        (∑ i ∈ Finset.univ.filter (fun i : Fin K => 4 * Δ₀ < gap hK0 μ' i),
          if action S hK0 ω t = i ∧
            -(gap hK0 μ' i / 2) ≤ S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
          then gap hK0 μ' i else 0) +
        ∑ q ∈ Finset.Icc r0 qMax, if sigmaStop hK0 Δ₀ q ω < T then (2 : ℝ) ^ (q + 3) * Δ₀ else 0 := by
      intro t ht
      set i := action S hK0 ω t
      have hnn1 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin K => 4 * Δ₀ < gap hK0 μ' j),
          if i = j ∧ -(gap hK0 μ' j / 2) ≤ S.score j (t + 1) (counts S hK0 ω t j) (armObs ω j (counts S hK0 ω t j))
          then gap hK0 μ' j else 0 :=
        Finset.sum_nonneg (fun j _ => by split_ifs; exact gap_nonneg hK0 μ' j; exact le_refl 0)
      have hnn2 : 0 ≤ ∑ q ∈ Finset.Icc r0 qMax, if sigmaStop hK0 Δ₀ q ω < T then (2 : ℝ) ^ (q + 3) * Δ₀ else 0 :=
        Finset.sum_nonneg (fun q _ => by split_ifs; positivity; exact le_refl 0)
      by_cases hle4 : gap hK0 μ' i ≤ 4 * Δ₀
      · linarith
      · push_neg at hle4
        obtain ⟨q, hq_mem, hi_sh⟩ := hcover_high i hle4
        have hq_Icc : q ∈ Finset.Icc r0 qMax :=
          Finset.mem_Icc.mpr ⟨Finset.min'_le _ q hq_mem, Finset.le_max' _ q hq_mem⟩
        have hi_bounds := (Finset.mem_filter.mp hi_sh).2
        by_cases ht_lt : t < sigmaStop hK0 Δ₀ q ω
        · have htK : K ≤ t := (Finset.mem_Ico.mp ht).1
          have hmax_ge := maxIdx_ge_before_sigmaStop hK0 Δ₀ q ω htK ht_lt
          have hsc_ge : -(gap hK0 μ' i / 2) ≤ S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i)) := by
            have hpow : (2 : ℝ) ^ (q + 2) * Δ₀ = 2 * ((2 : ℝ) ^ (q + 1) * Δ₀) := by ring
            have hmeq : maxIdx hK0 ω t = S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i)) := rfl
            linarith
          have hsingle := Finset.single_le_sum
            (s := Finset.univ.filter (fun j : Fin K => 4 * Δ₀ < gap hK0 μ' j))
            (f := fun j =>
              if i = j ∧ -(gap hK0 μ' j / 2) ≤ S.score j (t + 1) (counts S hK0 ω t j) (armObs ω j (counts S hK0 ω t j))
              then gap hK0 μ' j else 0)
            (fun j _ => by dsimp only; split_ifs; exact gap_nonneg hK0 μ' j; exact le_refl 0)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle4⟩)
          dsimp only at hsingle
          rw [if_pos ⟨rfl, hsc_ge⟩] at hsingle
          linarith only [hsingle, hnn1, hnn2, hΔ₀_pos]
        · push_neg at ht_lt
          have hsig_lt : sigmaStop hK0 Δ₀ q ω < T := lt_of_le_of_lt ht_lt (Finset.mem_Ico.mp ht).2
          have hsingle := Finset.single_le_sum
            (f := fun p => if sigmaStop hK0 Δ₀ p ω < T then (2 : ℝ) ^ (p + 3) * Δ₀ else 0)
            (fun p _ => by dsimp only; split_ifs; positivity; exact le_refl 0) hq_Icc
          dsimp only at hsingle
          rw [if_pos hsig_lt] at hsingle
          linarith only [hsingle, hi_bounds.2, hnn1, hΔ₀_pos]
    have hpost_sum : ∑ t ∈ Finset.Ico K T, gap hK0 μ' (action S hK0 ω t) ≤
        4 * subM0 * W +
        (∑ i ∈ Finset.univ.filter (fun i : Fin K => 4 * Δ₀ < gap hK0 μ' i),
          gap hK0 μ' i * ∑ t ∈ Finset.Ico K T,
            if action S hK0 ω t = i ∧
              -(gap hK0 μ' i / 2) ≤ S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
            then (1 : ℝ) else 0) +
        ∑ q ∈ Finset.Icc r0 qMax,
          if sigmaStop hK0 Δ₀ q ω < T then (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) else 0 := by
      calc ∑ t ∈ Finset.Ico K T, gap hK0 μ' (action S hK0 ω t)
          ≤ ∑ t ∈ Finset.Ico K T, (4 * Δ₀ +
              (∑ i ∈ Finset.univ.filter (fun i : Fin K => 4 * Δ₀ < gap hK0 μ' i),
                if action S hK0 ω t = i ∧
                  -(gap hK0 μ' i / 2) ≤ S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
                then gap hK0 μ' i else 0) +
              ∑ q ∈ Finset.Icc r0 qMax, if sigmaStop hK0 Δ₀ q ω < T then (2 : ℝ) ^ (q + 3) * Δ₀ else 0) :=
            Finset.sum_le_sum hpost_term
        _ = ((Finset.Ico K T).card : ℝ) * (4 * Δ₀) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin K => 4 * Δ₀ < gap hK0 μ' i),
              gap hK0 μ' i * ∑ t ∈ Finset.Ico K T,
                if action S hK0 ω t = i ∧
                  -(gap hK0 μ' i / 2) ≤ S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
                then (1 : ℝ) else 0) +
            ∑ q ∈ Finset.Icc r0 qMax,
              ((Finset.Ico K T).card : ℝ) * (if sigmaStop hK0 Δ₀ q ω < T then (2 : ℝ) ^ (q + 3) * Δ₀ else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            congr 1
            · congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun t _ => by split_ifs <;> ring)
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun q _ => by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ 4 * subM0 * W + _ + ∑ q ∈ Finset.Icc r0 qMax,
              if sigmaStop hK0 Δ₀ q ω < T then (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) else 0 := by
            have hcard : ((Finset.Ico K T).card : ℝ) ≤ (T : ℝ) := by
              rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le T K
            have h1 : ((Finset.Ico K T).card : ℝ) * (4 * Δ₀) ≤ 4 * subM0 * W := by
              calc ((Finset.Ico K T).card : ℝ) * (4 * Δ₀) ≤ (T : ℝ) * (4 * Δ₀) :=
                    mul_le_mul_of_nonneg_right hcard (by positivity)
                _ = 4 * subM0 * W := by simp only [Δ₀]; field_simp [ne_of_gt hTpos]
            have h2 : ∑ q ∈ Finset.Icc r0 qMax,
                ((Finset.Ico K T).card : ℝ) * (if sigmaStop hK0 Δ₀ q ω < T then (2 : ℝ) ^ (q + 3) * Δ₀ else 0) ≤
                ∑ q ∈ Finset.Icc r0 qMax,
                  if sigmaStop hK0 Δ₀ q ω < T then (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) else 0 := by
              refine Finset.sum_le_sum (fun q _ => ?_)
              split_ifs
              · have := mul_le_mul_of_nonneg_right hcard (show (0 : ℝ) ≤ (2 : ℝ) ^ (q + 3) * Δ₀ by positivity)
                linarith
              · simp
            linarith
    linarith
  have hsum_sigma := subUCB_domino_sum_bound hK hT μ' hμ'_eq iStar hiStar_opt hW_pos hr0_le_qMax hr0_ne hqMax_ne hno_below_r0
  -- Assemble via lintegral of pathRegret (5.1)
  have hgood_lint := subUCB_good_event_lintegral hK hT μ' hμ'_eq Δ₀
  have hsigma_lint : ∫⁻ ω, ENNReal.ofReal
      (∑ q ∈ Finset.Icc r0 qMax, if sigmaStop hK0 Δ₀ q ω < T then (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) else 0)
      ∂(tapeMeasure K T μ') ≤
      ENNReal.ofReal ((120 * subM0 + 7 * 109020000 + 3 * 8500) * W) := by
    have hof : ∀ ω : Tape K T,
        ENNReal.ofReal (∑ q ∈ Finset.Icc r0 qMax, if sigmaStop hK0 Δ₀ q ω < T then (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) else 0) =
        ∑ q ∈ Finset.Icc r0 qMax,
          {ω : Tape K T | sigmaStop hK0 Δ₀ q ω < T}.indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ))) ω := by
      intro ω
      rw [ENNReal.ofReal_sum_of_nonneg (fun q _ => by split_ifs; positivity; exact le_refl 0)]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      by_cases h : sigmaStop hK0 Δ₀ q ω < T <;> simp [Set.indicator, h]
    simp_rw [hof]
    rw [lintegral_finset_sum _ (fun q _ => measurable_const.indicator (measurableSet_sigmaStop_lt hK0 Δ₀ q))]
    have hcalc : ∑ q ∈ Finset.Icc r0 qMax,
        ∫⁻ ω, {ω : Tape K T | sigmaStop hK0 Δ₀ q ω < T}.indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ))) ω
          ∂(tapeMeasure K T μ') =
        ENNReal.ofReal (∑ q ∈ Finset.Icc r0 qMax,
          (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) * (tapeMeasure K T μ').real {ω | sigmaStop hK0 Δ₀ q ω < T}) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun q _ => mul_nonneg (by positivity) measureReal_nonneg)]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [lintegral_indicator_const (measurableSet_sigmaStop_lt hK0 Δ₀ q), Measure.real]
      conv_rhs =>
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (measure_ne_top (tapeMeasure K T μ') _)]
    rw [hcalc]
    exact ENNReal.ofReal_le_ofReal hsum_sigma
  have hmeas_good : Measurable (fun ω : Tape K T => ENNReal.ofReal
      (∑ i ∈ Finset.univ.filter (fun i : Fin K => 4 * Δ₀ < gap hK0 μ' i),
        gap hK0 μ' i * ∑ t ∈ Finset.Ico K T,
          if action S hK0 ω t = i ∧
            -(gap hK0 μ' i / 2) ≤ S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
          then (1 : ℝ) else 0)) := by
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ (fun i _ =>
      measurable_const.mul (Finset.measurable_sum _ (fun t _ => ?_))))
    have hact := measurable_action S hK0 t
    have hsc : Measurable (fun ω : Tape K T => S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))) :=
      measurable_eval_countable (fun (s : ℕ) (ω : Tape K T) => S.score i (t + 1) s (armObs ω i s))
        (fun s => (S.measurable_score i (t + 1) s).comp (measurable_armObs i s))
        (fun ω => counts S hK0 ω t i) (measurable_counts_apply S hK0 t i)
    exact Measurable.ite ((hact (measurableSet_singleton i)).inter (measurableSet_le measurable_const hsc))
      measurable_const measurable_const
  have hlint_total : ∫⁻ ω, ENNReal.ofReal (pathRegret S hK0 μ' ω) ∂(tapeMeasure K T μ') ≤
      ENNReal.ofReal (subC2 * W) := by
    have hpt_of : ∀ ω : Tape K T,
        ENNReal.ofReal (pathRegret S hK0 μ' ω) ≤
          ENNReal.ofReal ((1 + 4 * subM0) * W) +
          ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i : Fin K => 4 * Δ₀ < gap hK0 μ' i),
            gap hK0 μ' i * ∑ t ∈ Finset.Ico K T,
              if action S hK0 ω t = i ∧
                -(gap hK0 μ' i / 2) ≤ S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
              then (1 : ℝ) else 0) +
          ENNReal.ofReal (∑ q ∈ Finset.Icc r0 qMax,
            if sigmaStop hK0 Δ₀ q ω < T then (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) else 0) := by
      intro ω
      have hnn1 : 0 ≤ (1 + 4 * subM0) * W := by positivity
      have hnn2 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin K => 4 * Δ₀ < gap hK0 μ' i),
          gap hK0 μ' i * ∑ t ∈ Finset.Ico K T,
            if action S hK0 ω t = i ∧
              -(gap hK0 μ' i / 2) ≤ S.score i (t + 1) (counts S hK0 ω t i) (armObs ω i (counts S hK0 ω t i))
            then (1 : ℝ) else 0 :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (gap_nonneg hK0 μ' i)
          (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
      have hnn3 : 0 ≤ ∑ q ∈ Finset.Icc r0 qMax,
          if sigmaStop hK0 Δ₀ q ω < T then (2 : ℝ) ^ (q + 3) * Δ₀ * (T : ℝ) else 0 :=
        Finset.sum_nonneg (fun q _ => by split_ifs; positivity; exact le_refl 0)
      calc ENNReal.ofReal (pathRegret S hK0 μ' ω)
          ≤ ENNReal.ofReal _ := ENNReal.ofReal_le_ofReal (hpath51 ω)
        _ = _ := by rw [ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3, ENNReal.ofReal_add hnn1 hnn2]
    calc ∫⁻ ω, ENNReal.ofReal (pathRegret S hK0 μ' ω) ∂(tapeMeasure K T μ')
        ≤ ∫⁻ ω, _ ∂(tapeMeasure K T μ') := lintegral_mono hpt_of
      _ = ENNReal.ofReal ((1 + 4 * subM0) * W) +
          (∫⁻ ω, ENNReal.ofReal _ ∂(tapeMeasure K T μ')) +
          (∫⁻ ω, ENNReal.ofReal _ ∂(tapeMeasure K T μ')) := by
          rw [lintegral_add_left (measurable_const.add hmeas_good),
            lintegral_add_left measurable_const, lintegral_const,
            show tapeMeasure K T μ' Set.univ = 1 from measure_univ, mul_one]
      _ ≤ ENNReal.ofReal ((1 + 4 * subM0) * W) + ENNReal.ofReal (687 * W) +
          ENNReal.ofReal ((120 * subM0 + 7 * 109020000 + 3 * 8500) * W) :=
          add_le_add (add_le_add_left hgood_lint _) hsigma_lint
      _ = ENNReal.ofReal ((1 + 4 * subM0 + 687 + (120 * subM0 + 7 * 109020000 + 3 * 8500)) * W) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (subC2 * W) := by
          apply ENNReal.ofReal_le_ofReal
          unfold subM0 subC2
          nlinarith
  have hint := integrable_pathRegret S hK0 μ'
  have hnn : 0 ≤ᵐ[tapeMeasure K T μ'] pathRegret S hK0 μ' :=
    Filter.Eventually.of_forall (fun ω => Finset.sum_nonneg (fun _ _ => gap_nonneg hK0 μ' _))
  unfold regret
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by unfold subC2; norm_num) (le_of_lt hW_pos)),
    ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact hlint_total

end Stage5_SubUCB

-- Stage6_AsymptoticOptimality
section Stage6_AsymptoticOptimality

open MeasureTheory ProbabilityTheory Real Finset

-- Step 6.1: Analytic helpers and asymptotic tail bound T * P(-Y_{i*} > ε) -> 0.

private lemma eight_log_le_sqrt {u : ℝ} (hu : Real.exp 10 ≤ u) :
    8 * Real.log u ≤ Real.sqrt u := by
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 10) hu
  set y : ℝ := Real.log u
  have hy10 : 10 ≤ y := by
    have := Real.log_le_log (Real.exp_pos 10) hu
    rwa [Real.log_exp] at this
  set x : ℝ := y / 2
  have hx5 : 5 ≤ x := by simp only [x]; linarith
  have hsqrt : Real.sqrt u = Real.exp x := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_log hu_pos, ← Real.exp_mul]
    congr 1; simp only [x, y]; ring
  rw [hsqrt]
  have ht := exp_ge_taylor5 (show 0 ≤ x by linarith)
  have hx2 : 5 * x ≤ x ^ 2 := by nlinarith
  have hx3 : 25 * x ≤ x ^ 3 := by nlinarith
  have hx4 : 125 * x ≤ x ^ 4 := by nlinarith
  have hx5' : 625 * x ≤ x ^ 5 := by nlinarith
  have hy_eq : y = 2 * x := by simp only [x]; ring
  linarith

private lemma four_psi_log_le_half_u {u : ℝ} (hu : Real.exp 10 ≤ u) :
    4 * psi * Real.log u ≤ u / 2 := by
  have h1 := eight_log_le_sqrt hu
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 10) hu
  have hsqrt_ge : Real.exp 5 ≤ Real.sqrt u := by
    rw [Real.le_sqrt (le_of_lt (Real.exp_pos 5)) (le_of_lt hu_pos)]
    have : Real.exp 5 ^ 2 = Real.exp 10 := by rw [sq, ← Real.exp_add]; norm_num
    linarith
  have he5 : (90 : ℝ) ≤ Real.exp 5 := by
    have ht := exp_ge_taylor5 (show (0 : ℝ) ≤ 5 by norm_num)
    norm_num at ht; linarith
  have hpsi_le : psi ≤ 8 := by
    unfold psi
    have h := exp_one_lt_2725
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (le_of_lt hu_pos)
  have h2 : 8 * psi * Real.log u ≤ psi * Real.sqrt u := by
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt psi_pos)
    linarith
  have h3 : psi * Real.sqrt u ≤ u := by
    have hsqrt_nn : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
    have hpsi_le_sq : psi ≤ Real.sqrt u := by linarith
    have := mul_le_mul_of_nonneg_right hpsi_le_sq hsqrt_nn
    linarith
  linarith

private lemma tail_asymp_R1a {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (μ : Fin K → ℝ) (iStar : Fin K) {ε : ℝ} (hε : 0 < ε)
    (hu_ge10 : Real.exp 10 ≤ psi * (T : ℝ) * ε ^ 2 / (K : ℝ))
    (hu_ge_eps : Real.exp (ε ^ 2 / 4) ≤ psi * (T : ℝ) * ε ^ 2 / (K : ℝ)) :
    let u : ℝ := psi * (T : ℝ) * ε ^ 2 / (K : ℝ)
    let j1 : ℕ := Nat.log 2 (Nat.floor (4 * Real.log u / ε ^ 2)) + 1
    let Blk : ℕ → Set (Tape K T) := fun j =>
      {ω | ∃ s ∈ Finset.Icc 1 T, (2 : ℝ) ^ j ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * (2 : ℝ) ^ j ∧
        (s : ℝ) * ε + Real.sqrt (2 * (s : ℝ) * gFun (psi * (T : ℝ) / ((K * 2 ^ (j + 1) : ℕ) : ℝ))) <
          -armCenteredSum μ ω iStar s}
    (tapeMeasure K T μ).real (⋃ j ∈ Finset.range j1, Blk j) ≤
      80 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ) * ε ^ 2 * (1 + Real.log u / 2) ^ 3) := by
  intro u j1 Blk
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 10) hu_ge10
  have hlogu_ge10 : 10 ≤ Real.log u := by
    have := Real.log_le_log (Real.exp_pos 10) hu_ge10; rwa [Real.log_exp] at this
  have hlogu_ge_eps : ε ^ 2 / 4 ≤ Real.log u := by
    have := Real.log_le_log (Real.exp_pos _) hu_ge_eps; rwa [Real.log_exp] at this
  set s1 : ℝ := 4 * Real.log u / ε ^ 2
  have hs1_ge1 : 1 ≤ s1 := by
    rw [show s1 = 4 * Real.log u / ε ^ 2 from rfl, one_le_div (pow_pos hε 2)]; linarith
  have hfl_s1_pos : 1 ≤ Nat.floor s1 := Nat.le_floor (by simpa using hs1_ge1)
  have h2j1_le : (2 : ℝ) ^ j1 ≤ 2 * s1 := by
    have h1 : 2 ^ j1 = 2 * 2 ^ (Nat.log 2 (Nat.floor s1)) := by simp only [j1, s1]; ring
    have h2 : 2 ^ (Nat.log 2 (Nat.floor s1)) ≤ Nat.floor s1 := Nat.pow_log_le_self 2 (by omega)
    have h2r : (2 : ℝ) ^ (Nat.log 2 (Nat.floor s1)) ≤ (Nat.floor s1 : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr h2; simpa using this
    have h3 : (Nat.floor s1 : ℝ) ≤ s1 := Nat.floor_le (by positivity)
    have h1r : (2 : ℝ) ^ j1 = 2 * (2 : ℝ) ^ (Nat.log 2 (Nat.floor s1)) := by
      have := congrArg (Nat.cast (R := ℝ)) h1; simpa using this
    linarith
  have h1log_pos : 0 < 1 + Real.log u / 2 := by linarith
  have hBlk1a : ∀ j ∈ Finset.range j1,
      (tapeMeasure K T μ).real (Blk j) ≤
        (5 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ) * (1 + Real.log u / 2) ^ 3)) *
          ((2 : ℝ) ^ (j + 1) * Real.exp (-((2 : ℝ) ^ j) * ε ^ 2 / 4)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    set arg : ℝ := psi * (T : ℝ) / ((K * 2 ^ (j + 1) : ℕ) : ℝ)
    have harg_ge_sqrt : Real.sqrt u ≤ arg := by
      have h2j1_pow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ j1 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hK2_le : ((K * 2 ^ (j + 1) : ℕ) : ℝ) ≤ 2 * (K : ℝ) * s1 := by
        push_cast; nlinarith only [hKpos, h2j1_pow, h2j1_le]
      have hden_eq : 2 * (K : ℝ) * s1 = 8 * psi * (T : ℝ) * Real.log u / u := by
        simp only [s1, u]; field_simp [ne_of_gt hKpos, ne_of_gt hε, ne_of_gt psi_pos, ne_of_gt hTpos]; ring
      have h1 : u / (8 * Real.log u) ≤ arg := by
        have h2 : psi * (T : ℝ) / (2 * (K : ℝ) * s1) ≤ arg :=
          div_le_div_of_nonneg_left (le_of_lt (mul_pos psi_pos hTpos)) (by positivity) hK2_le
        have h3 : psi * (T : ℝ) / (2 * (K : ℝ) * s1) = u / (8 * Real.log u) := by
          rw [hden_eq]; field_simp [ne_of_gt psi_pos, ne_of_gt hTpos, show Real.log u ≠ 0 by linarith, ne_of_gt hu_pos]
        linarith
      have h2 : Real.sqrt u ≤ u / (8 * Real.log u) := by
        rw [le_div_iff₀ (by linarith)]
        have hsq := Real.mul_self_sqrt (le_of_lt hu_pos)
        have h8 := eight_log_le_sqrt hu_ge10
        have := mul_le_mul_of_nonneg_left h8 (Real.sqrt_nonneg u)
        linarith
      exact le_trans h2 h1
    have harg_ge_e : Real.exp 1 ≤ arg := by
      have hsq : Real.exp 5 ≤ Real.sqrt u := by
        rw [Real.le_sqrt (le_of_lt (Real.exp_pos 5)) (le_of_lt hu_pos)]
        have : Real.exp 5 ^ 2 = Real.exp 10 := by rw [sq, ← Real.exp_add]; norm_num
        linarith
      exact le_trans (Real.exp_le_exp.mpr (by norm_num)) (le_trans hsq harg_ge_sqrt)
    have hlog_ge : Real.log u / 2 ≤ Real.log arg := by
      have h1 : Real.log (Real.sqrt u) = Real.log u / 2 := by rw [Real.log_sqrt (le_of_lt hu_pos)]
      rw [← h1]; exact Real.log_le_log (Real.sqrt_pos.mpr hu_pos) harg_ge_sqrt
    set Lj : ℝ := gFun arg
    have hpeel := sharpened_dyadic_peeling (T := T) μ iStar (a := (2 : ℝ) ^ j) (L := Lj) (x := ε)
      (one_le_pow₀ (by norm_num)) (one_le_gFun arg) (le_of_lt hε)
    have hdrop : Real.exp (-((2 : ℝ) ^ j * ε ^ 2 / 4 + ε * Real.sqrt ((2 : ℝ) ^ j * Lj / 2))) ≤
        Real.exp (-((2 : ℝ) ^ j) * ε ^ 2 / 4) := by
      apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ ε * Real.sqrt ((2 : ℝ) ^ j * Lj / 2) := by positivity
      linarith
    have hlp : logPlus arg = Real.log arg := logPlus_eq_log_of_ge_exp harg_ge_e
    have h1L : 1 + Lj ≤ 5 * (1 + Real.log arg) := by have := one_add_gFun_le arg; rwa [hlp] at this
    have harg_pos : 0 < arg := lt_of_lt_of_le (Real.exp_pos 1) harg_ge_e
    have h1pos : 0 < 1 + Real.log arg := by linarith
    have hexpL : Real.exp (-Lj) = arg⁻¹ * ((1 + Real.log arg) ^ (4 : ℕ))⁻¹ := by
      simp only [Lj, gFun, hlp]
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log harg_pos, Real.exp_neg]
      congr 2
      rw [show (4 : ℝ) * Real.log (1 + Real.log arg) = Real.log ((1 + Real.log arg) ^ (4 : ℕ)) by
        rw [Real.log_pow]; norm_num]
      exact Real.exp_log (pow_pos h1pos 4)
    have hpow_le : (1 + Real.log arg) * ((1 + Real.log arg) ^ (4 : ℕ))⁻¹ ≤ 1 / (1 + Real.log u / 2) ^ 3 := by
      have h1 : (1 + Real.log arg) * ((1 + Real.log arg) ^ (4 : ℕ))⁻¹ = 1 / (1 + Real.log arg) ^ 3 := by
        field_simp [ne_of_gt h1pos]
      rw [h1]
      exact one_div_le_one_div_of_le (pow_pos h1log_pos 3) (pow_le_pow_left₀ (le_of_lt h1log_pos) (by linarith) 3)
    have hinv : arg⁻¹ = ((K : ℝ) * (2 : ℝ) ^ (j + 1)) / (psi * (T : ℝ)) := by
      simp only [arg, inv_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hLj_nn : 0 ≤ 1 + Lj := by linarith [one_le_gFun arg]
    calc (tapeMeasure K T μ).real (Blk j)
        ≤ Real.exp 1 * (1 + Lj) * Real.exp (-Lj) * Real.exp (-((2 : ℝ) ^ j) * ε ^ 2 / 4) :=
          le_trans hpeel (mul_le_mul_of_nonneg_left hdrop (by positivity))
      _ ≤ Real.exp 1 * (5 * (1 + Real.log arg)) * (arg⁻¹ * ((1 + Real.log arg) ^ (4 : ℕ))⁻¹) *
            Real.exp (-((2 : ℝ) ^ j) * ε ^ 2 / 4) := by
          rw [← hexpL]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1L (le_of_lt (Real.exp_pos 1))) (le_of_lt (Real.exp_pos _)))
            (le_of_lt (Real.exp_pos _))
      _ = 5 * Real.exp 1 * arg⁻¹ * ((1 + Real.log arg) * ((1 + Real.log arg) ^ (4 : ℕ))⁻¹) *
            Real.exp (-((2 : ℝ) ^ j) * ε ^ 2 / 4) := by ring
      _ ≤ 5 * Real.exp 1 * arg⁻¹ * (1 / (1 + Real.log u / 2) ^ 3) *
            Real.exp (-((2 : ℝ) ^ j) * ε ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (le_of_lt (Real.exp_pos _))
      _ = (5 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ) * (1 + Real.log u / 2) ^ 3)) *
            ((2 : ℝ) ^ (j + 1) * Real.exp (-((2 : ℝ) ^ j) * ε ^ 2 / 4)) := by
          rw [hinv]; field_simp [ne_of_gt psi_pos, ne_of_gt hTpos, ne_of_gt h1log_pos]
  have hcoef_nn : 0 ≤ 5 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ) * (1 + Real.log u / 2) ^ 3) :=
    div_nonneg (by positivity) (mul_nonneg (mul_nonneg (le_of_lt psi_pos) (le_of_lt hTpos)) (pow_nonneg (le_of_lt h1log_pos) 3))
  calc (tapeMeasure K T μ).real (⋃ j ∈ Finset.range j1, Blk j)
      ≤ ∑ j ∈ Finset.range j1, (tapeMeasure K T μ).real (Blk j) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range j1, (5 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ) * (1 + Real.log u / 2) ^ 3)) *
          ((2 : ℝ) ^ (j + 1) * Real.exp (-((2 : ℝ) ^ j) * ε ^ 2 / 4)) := Finset.sum_le_sum hBlk1a
    _ = (5 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ) * (1 + Real.log u / 2) ^ 3)) *
          ∑ j ∈ Finset.range j1, (2 : ℝ) ^ (j + 1) * Real.exp (-((2 : ℝ) ^ j) * ε ^ 2 / 4) := by rw [← Finset.mul_sum]
    _ ≤ (5 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ) * (1 + Real.log u / 2) ^ 3)) * (16 / ε ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_two_pow_exp_le (pow_pos hε 2) j1) hcoef_nn
    _ = 80 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ) * ε ^ 2 * (1 + Real.log u / 2) ^ 3) := by
        field_simp [ne_of_gt psi_pos, ne_of_gt hTpos, ne_of_gt hε, ne_of_gt h1log_pos]; ring

private lemma tail_asymp_R1b {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (μ : Fin K → ℝ) (iStar : Fin K) {ε : ℝ} (hε : 0 < ε)
    (hu_ge10 : Real.exp 10 ≤ psi * (T : ℝ) * ε ^ 2 / (K : ℝ))
    (hu_ge_eps : Real.exp (ε ^ 2 / 4) ≤ psi * (T : ℝ) * ε ^ 2 / (K : ℝ)) :
    let u : ℝ := psi * (T : ℝ) * ε ^ 2 / (K : ℝ)
    let j1 : ℕ := Nat.log 2 (Nat.floor (4 * Real.log u / ε ^ 2)) + 1
    let Jtop : ℕ := Nat.log 2 (T / K) + 1
    let Blk : ℕ → Set (Tape K T) := fun j =>
      {ω | ∃ s ∈ Finset.Icc 1 T, (2 : ℝ) ^ j ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * (2 : ℝ) ^ j ∧
        (s : ℝ) * ε + Real.sqrt (2 * (s : ℝ) * gFun (psi * (T : ℝ) / ((K * 2 ^ (j + 1) : ℕ) : ℝ))) <
          -armCenteredSum μ ω iStar s}
    (tapeMeasure K T μ).real (⋃ j ∈ Finset.Ico j1 Jtop, Blk j) ≤
      160 * Real.exp 1 * (K : ℝ) * Real.log u / (psi * (T : ℝ) * ε ^ 2 * u) := by
  intro u j1 Jtop Blk
  have hK0 : 0 < K := by omega
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 10) hu_ge10
  have hlogu_ge10 : 10 ≤ Real.log u := by
    have := Real.log_le_log (Real.exp_pos 10) hu_ge10; rwa [Real.log_exp] at this
  have hlogu_pos : 0 < Real.log u := by linarith
  have hlogu_ge_eps : ε ^ 2 / 4 ≤ Real.log u := by
    have := Real.log_le_log (Real.exp_pos _) hu_ge_eps; rwa [Real.log_exp] at this
  set s1 : ℝ := 4 * Real.log u / ε ^ 2
  have hs1_ge1 : 1 ≤ s1 := by
    rw [show s1 = 4 * Real.log u / ε ^ 2 from rfl, one_le_div (pow_pos hε 2)]; linarith
  have hfl_s1_pos : 1 ≤ Nat.floor s1 := Nat.le_floor (by simpa using hs1_ge1)
  have h2j1_gt : s1 < (2 : ℝ) ^ j1 := by
    have hlt : Nat.floor s1 < 2 ^ j1 := Nat.lt_pow_succ_log_self (by norm_num) (Nat.floor s1)
    have h1 : s1 < (Nat.floor s1 : ℝ) + 1 := Nat.lt_floor_add_one s1
    have h2 : (Nat.floor s1 : ℝ) + 1 ≤ ((2 ^ j1 : ℕ) : ℝ) := by exact_mod_cast hlt
    simpa using lt_of_lt_of_le h1 h2
  have h2j1_le : (2 : ℝ) ^ j1 ≤ 2 * s1 := by
    have h1 : 2 ^ j1 = 2 * 2 ^ (Nat.log 2 (Nat.floor s1)) := by simp only [j1, s1]; ring
    have h2 : 2 ^ (Nat.log 2 (Nat.floor s1)) ≤ Nat.floor s1 := Nat.pow_log_le_self 2 (by omega)
    have h2r : (2 : ℝ) ^ (Nat.log 2 (Nat.floor s1)) ≤ (Nat.floor s1 : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr h2; simpa using this
    have h3 : (Nat.floor s1 : ℝ) ≤ s1 := Nat.floor_le (by positivity)
    have h1r : (2 : ℝ) ^ j1 = 2 * (2 : ℝ) ^ (Nat.log 2 (Nat.floor s1)) := by
      have := congrArg (Nat.cast (R := ℝ)) h1; simpa using this
    linarith
  set s0 : ℕ := T / K
  have hs0_pos : 1 ≤ s0 := Nat.div_pos hT hK0
  have hBlk1b : ∀ j ∈ Finset.Ico j1 Jtop,
      (tapeMeasure K T μ).real (Blk j) ≤
        (20 * Real.exp 1 * (K : ℝ) * s1 / (psi * (T : ℝ) * u)) * (2 / u) ^ (j - j1) := by
    intro j hj
    have hjIco := Finset.mem_Ico.mp hj
    set k : ℕ := j - j1
    have hjk : j = j1 + k := by omega
    set arg : ℝ := psi * (T : ℝ) / ((K * 2 ^ (j + 1) : ℕ) : ℝ)
    have h2j_le_s0 : 2 ^ j ≤ s0 := le_trans (Nat.pow_le_pow_right (by norm_num) (show j ≤ Nat.log 2 s0 by dsimp only [s0, Jtop] at *; omega))
      (Nat.pow_log_le_self 2 (by omega : s0 ≠ 0))
    have hK2j_le_2T : ((K * 2 ^ (j + 1) : ℕ) : ℝ) ≤ 2 * (T : ℝ) := by
      have h1 : K * 2 ^ j ≤ T := le_trans (Nat.mul_le_mul_left K h2j_le_s0) (Nat.mul_div_le T K)
      have h2 : K * 2 ^ (j + 1) = 2 * (K * 2 ^ j) := by ring
      exact_mod_cast (show K * 2 ^ (j + 1) ≤ 2 * T by omega)
    have harg_ge_e : Real.exp 1 ≤ arg := by
      have hden_pos : (0 : ℝ) < ((K * 2 ^ (j + 1) : ℕ) : ℝ) := by positivity
      rw [show arg = psi * (T : ℝ) / ((K * 2 ^ (j + 1) : ℕ) : ℝ) from rfl, le_div_iff₀ hden_pos]
      have hpsi : psi = Real.exp 1 * Real.exp 1 := by unfold psi; rw [← Real.exp_add]; norm_num
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt_2713]
      rw [hpsi]
      have h1 := mul_le_mul_of_nonneg_left hK2j_le_2T (le_of_lt (Real.exp_pos 1))
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he2 (le_of_lt hTpos)) (le_of_lt (Real.exp_pos 1))
      linarith only [h1, h2]
    set Lj : ℝ := gFun arg
    have hpeel := sharpened_dyadic_peeling (T := T) μ iStar (a := (2 : ℝ) ^ j) (L := Lj) (x := ε)
      (one_le_pow₀ (by norm_num)) (one_le_gFun arg) (le_of_lt hε)
    have hlp : logPlus arg = Real.log arg := logPlus_eq_log_of_ge_exp harg_ge_e
    have h1L : 1 + Lj ≤ 5 * (1 + Real.log arg) := by have := one_add_gFun_le arg; rwa [hlp] at this
    have harg_pos : 0 < arg := lt_of_lt_of_le (Real.exp_pos 1) harg_ge_e
    have hlog_ge1 : 1 ≤ Real.log arg := by
      have := Real.log_le_log (Real.exp_pos 1) harg_ge_e; rwa [Real.log_exp] at this
    have h1pos : 0 < 1 + Real.log arg := by linarith
    have hexpL : Real.exp (-Lj) = arg⁻¹ * ((1 + Real.log arg) ^ (4 : ℕ))⁻¹ := by
      simp only [Lj, gFun, hlp]
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log harg_pos, Real.exp_neg]
      congr 2
      rw [show (4 : ℝ) * Real.log (1 + Real.log arg) = Real.log ((1 + Real.log arg) ^ (4 : ℕ)) by
        rw [Real.log_pow]; norm_num]
      exact Real.exp_log (pow_pos h1pos 4)
    have hpow_le1 : (1 + Real.log arg) * ((1 + Real.log arg) ^ (4 : ℕ))⁻¹ ≤ 1 := by
      have h1 : (1 + Real.log arg) * ((1 + Real.log arg) ^ (4 : ℕ))⁻¹ = 1 / (1 + Real.log arg) ^ 3 := by
        field_simp [ne_of_gt h1pos]
      rw [h1, div_le_one (pow_pos h1pos 3)]
      exact one_le_pow₀ (by linarith)
    have h2j_exp : Real.exp (-((2 : ℝ) ^ j * ε ^ 2 / 4 + ε * Real.sqrt ((2 : ℝ) ^ j * Lj / 2))) ≤
        (1 / u) * (1 / u) ^ k := by
      have h2k_ge : (1 : ℝ) + (k : ℝ) ≤ (2 : ℝ) ^ k := by
        have : 1 + k ≤ 2 ^ k := by
          induction k with
          | zero => norm_num
          | succ m ihm =>
              have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
              omega
        exact_mod_cast this
      have h2j_ge : (2 : ℝ) ^ k * s1 ≤ (2 : ℝ) ^ j := by
        rw [hjk, pow_add, mul_comm ((2 : ℝ) ^ j1)]; exact mul_le_mul_of_nonneg_left (le_of_lt h2j1_gt) (by positivity)
      have hexp_ge : (1 + (k : ℝ)) * Real.log u ≤ (2 : ℝ) ^ j * ε ^ 2 / 4 := by
        have h1 : s1 * ε ^ 2 / 4 = Real.log u := by simp only [s1]; field_simp [ne_of_gt hε]
        have h2a := mul_le_mul_of_nonneg_right h2j_ge (show 0 ≤ ε ^ 2 / 4 by positivity)
        have h2b : (2 : ℝ) ^ k * s1 * (ε ^ 2 / 4) = (2 : ℝ) ^ k * Real.log u := by rw [← h1]; ring
        have h2c : (2 : ℝ) ^ j * (ε ^ 2 / 4) = (2 : ℝ) ^ j * ε ^ 2 / 4 := by ring
        have h3 := mul_le_mul_of_nonneg_right h2k_ge (le_of_lt hlogu_pos)
        linarith only [h2a, h2b, h2c, h3]
      have hnn : 0 ≤ ε * Real.sqrt ((2 : ℝ) ^ j * Lj / 2) := by positivity
      have hle_exp : Real.exp (-((2 : ℝ) ^ j * ε ^ 2 / 4 + ε * Real.sqrt ((2 : ℝ) ^ j * Lj / 2))) ≤
          Real.exp (-((1 + (k : ℝ)) * Real.log u)) :=
        Real.exp_le_exp.mpr (by linarith only [hexp_ge, hnn])
      have heq_u : Real.exp (-((1 + (k : ℝ)) * Real.log u)) = (1 / u) * (1 / u) ^ k := by
        rw [show -((1 + (k : ℝ)) * Real.log u) = -(Real.log u) + -((k : ℝ) * Real.log u) by ring,
          Real.exp_add, Real.exp_neg, Real.exp_log hu_pos, one_div]
        congr 1
        rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hu_pos k), inv_pow]
      linarith only [hle_exp, heq_u]
    have h2j1_ub : (2 : ℝ) ^ (j + 1) ≤ 4 * (2 : ℝ) ^ k * s1 := by
      rw [hjk, show j1 + k + 1 = j1 + (k + 1) by omega, pow_add]
      have hpow2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
      rw [hpow2]
      have hm := mul_le_mul_of_nonneg_right h2j1_le (show (0 : ℝ) ≤ 2 * (2 : ℝ) ^ k by positivity)
      linarith only [hm]
    have hinv : arg⁻¹ = ((K : ℝ) * (2 : ℝ) ^ (j + 1)) / (psi * (T : ℝ)) := by
      simp only [arg, inv_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hLj_nn : 0 ≤ 1 + Lj := by linarith [one_le_gFun arg]
    calc (tapeMeasure K T μ).real (Blk j)
        ≤ Real.exp 1 * (1 + Lj) * Real.exp (-Lj) * ((1 / u) * (1 / u) ^ k) :=
          le_trans hpeel (mul_le_mul_of_nonneg_left h2j_exp (by positivity))
      _ ≤ Real.exp 1 * (5 * (1 + Real.log arg)) * (arg⁻¹ * ((1 + Real.log arg) ^ (4 : ℕ))⁻¹) *
            ((1 / u) * (1 / u) ^ k) := by
          rw [← hexpL]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1L (le_of_lt (Real.exp_pos 1))) (le_of_lt (Real.exp_pos _)))
            (by positivity)
      _ = 5 * Real.exp 1 * arg⁻¹ * ((1 + Real.log arg) * ((1 + Real.log arg) ^ (4 : ℕ))⁻¹) *
            ((1 / u) * (1 / u) ^ k) := by ring
      _ ≤ 5 * Real.exp 1 * arg⁻¹ * 1 * ((1 / u) * (1 / u) ^ k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le1 (by positivity)) (by positivity)
      _ = (5 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ) * u)) * ((2 : ℝ) ^ (j + 1) * (1 / u) ^ k) := by
          rw [hinv]; field_simp [ne_of_gt psi_pos, ne_of_gt hTpos, ne_of_gt hu_pos]
      _ ≤ (5 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ) * u)) * ((4 * (2 : ℝ) ^ k * s1) * (1 / u) ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2j1_ub (by positivity))
            (div_nonneg (by positivity) (mul_nonneg (mul_nonneg (le_of_lt psi_pos) (le_of_lt hTpos)) (le_of_lt hu_pos)))
      _ = (20 * Real.exp 1 * (K : ℝ) * s1 / (psi * (T : ℝ) * u)) * (2 / u) ^ k := by
          rw [div_pow, one_pow, div_pow]; ring
  have hu_ge4 : 4 ≤ u := by
    have ht := exp_ge_taylor5 (show (0 : ℝ) ≤ 10 by norm_num)
    norm_num at ht; linarith
  have hgeom : ∑ j ∈ Finset.Ico j1 Jtop, (2 / u) ^ (j - j1) ≤ 2 := by
    have himg : (Finset.Ico j1 Jtop).image (fun j => j - j1) ⊆ Finset.range (Jtop - j1) := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      have := Finset.mem_Ico.mp hj; rw [Finset.mem_range]; omega
    have hinj : Set.InjOn (fun j : ℕ => j - j1) ((Finset.Ico j1 Jtop) : Set ℕ) := by
      intro a ha b hb hab
      have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; dsimp only at hab; omega
    have h1 : ∑ j ∈ Finset.Ico j1 Jtop, (2 / u) ^ (j - j1) ≤ ∑ k ∈ Finset.range (Jtop - j1), (2 / u) ^ k := by
      rw [← Finset.sum_image (f := fun k => (2 / u) ^ k) (fun a ha b hb hab => hinj ha hb hab)]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
    have h2 : ∑ k ∈ Finset.range (Jtop - j1), (2 / u) ^ k ≤ ∑ k ∈ Finset.range (Jtop - j1), (1 / 2 : ℝ) ^ k :=
      Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ (by positivity) (by rw [div_le_div_iff₀ hu_pos (by norm_num)]; linarith) k)
    have h3 : ∑ k ∈ Finset.range (Jtop - j1), (1 / 2 : ℝ) ^ k ≤ 2 := by
      have := sum_inv_two_pow_le (Jtop - j1); simpa [one_div, inv_pow] using this
    linarith only [h1, h2, h3]
  have hcoef_nn : 0 ≤ 20 * Real.exp 1 * (K : ℝ) * s1 / (psi * (T : ℝ) * u) :=
    div_nonneg (by positivity) (mul_nonneg (mul_nonneg (le_of_lt psi_pos) (le_of_lt hTpos)) (le_of_lt hu_pos))
  calc (tapeMeasure K T μ).real (⋃ j ∈ Finset.Ico j1 Jtop, Blk j)
      ≤ ∑ j ∈ Finset.Ico j1 Jtop, (tapeMeasure K T μ).real (Blk j) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.Ico j1 Jtop, (20 * Real.exp 1 * (K : ℝ) * s1 / (psi * (T : ℝ) * u)) * (2 / u) ^ (j - j1) :=
        Finset.sum_le_sum hBlk1b
    _ = (20 * Real.exp 1 * (K : ℝ) * s1 / (psi * (T : ℝ) * u)) * ∑ j ∈ Finset.Ico j1 Jtop, (2 / u) ^ (j - j1) := by
        rw [← Finset.mul_sum]
    _ ≤ (20 * Real.exp 1 * (K : ℝ) * s1 / (psi * (T : ℝ) * u)) * 2 :=
        mul_le_mul_of_nonneg_left hgeom hcoef_nn
    _ = 160 * Real.exp 1 * (K : ℝ) * Real.log u / (psi * (T : ℝ) * ε ^ 2 * u) := by
        simp only [s1]; field_simp [ne_of_gt psi_pos, ne_of_gt hTpos, ne_of_gt hε, ne_of_gt hu_pos]; ring

private lemma tail_neg_optLowerBound_asymp_bound {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (μ : Fin K → ℝ) (iStar : Fin K) (hopt : μ iStar = 0) {ε : ℝ} (hε : 0 < ε)
    (hu_ge10 : Real.exp 10 ≤ psi * (T : ℝ) * ε ^ 2 / (K : ℝ))
    (hu_ge_eps : Real.exp (ε ^ 2 / 4) ≤ psi * (T : ℝ) * ε ^ 2 / (K : ℝ)) :
    (T : ℝ) * (tapeMeasure K T μ).real {ω | ε < -optLowerBound K T (by omega) iStar ω} ≤
      80 * Real.exp 1 * (K : ℝ) / (psi * ε ^ 2 * (1 + Real.log (psi * (T : ℝ) * ε ^ 2 / (K : ℝ)) / 2) ^ 3) +
      160 * Real.exp 1 * (K : ℝ) * Real.log (psi * (T : ℝ) * ε ^ 2 / (K : ℝ)) /
        (psi * ε ^ 2 * (psi * (T : ℝ) * ε ^ 2 / (K : ℝ))) +
      (T : ℝ) * Real.exp (-((T : ℝ) * ε ^ 2 / (2 * (K : ℝ)))) := by
  have hK0 : 0 < K := by omega
  have hT1 : 1 ≤ T := by omega
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK0
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  set u : ℝ := psi * (T : ℝ) * ε ^ 2 / (K : ℝ)
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 10) hu_ge10
  have hlogu_ge10 : 10 ≤ Real.log u := by
    have := Real.log_le_log (Real.exp_pos 10) hu_ge10; rwa [Real.log_exp] at this
  have h1log_pos : 0 < 1 + Real.log u / 2 := by linarith
  set j1 : ℕ := Nat.log 2 (Nat.floor (4 * Real.log u / ε ^ 2)) + 1
  set s0 : ℕ := T / K
  set Jtop : ℕ := Nat.log 2 s0 + 1
  let Blk : ℕ → Set (Tape K T) := fun j =>
    {ω | ∃ s ∈ Finset.Icc 1 T, (2 : ℝ) ^ j ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * (2 : ℝ) ^ j ∧
      (s : ℝ) * ε + Real.sqrt (2 * (s : ℝ) * gFun (psi * (T : ℝ) / ((K * 2 ^ (j + 1) : ℕ) : ℝ))) <
        -armCenteredSum μ ω iStar s}
  let R1a : Set (Tape K T) := ⋃ j ∈ Finset.range j1, Blk j
  let R1b : Set (Tape K T) := ⋃ j ∈ Finset.Ico j1 Jtop, Blk j
  let R2 : Set (Tape K T) :=
    {ω | ∃ s ∈ Finset.Icc 1 T, (T : ℝ) / (K : ℝ) ≤ (s : ℝ) ∧ ε * (s : ℝ) ≤ -armCenteredSum μ ω iStar s}
  have hev : {ω : Tape K T | ε < -optLowerBound K T hT1 iStar ω} ⊆ R1a ∪ R1b ∪ R2 := by
    intro ω hω
    dsimp only [Set.mem_setOf_eq] at hω
    have hlt : optLowerBound K T hT1 iStar ω < -ε := by linarith
    unfold optLowerBound at hlt
    rw [Finset.inf'_lt_iff] at hlt
    obtain ⟨s, hs, hslt⟩ := hlt
    have hsIcc := Finset.mem_Icc.mp hs
    have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have hcross : (s : ℝ) * ε + Real.sqrt (2 * (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) <
        -armCenteredSum μ ω iStar s := by
      have hsum : armCenteredSum μ ω iStar s = (s : ℝ) * tapeEmpMean ω iStar s := by
        have h := armCenteredSum_eq_mul_barEta μ ω iStar hsIcc.1 hsIcc.2
        simpa [barEta, hopt] using h
      have hsq_eq : (s : ℝ) * Real.sqrt (2 / (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) =
          Real.sqrt (2 * (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) := by
        have hsq_s : Real.sqrt ((s : ℝ) ^ 2) = (s : ℝ) := Real.sqrt_sq (le_of_lt hspos)
        calc (s : ℝ) * Real.sqrt (2 / (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)))
            = Real.sqrt ((s : ℝ) ^ 2) * Real.sqrt (2 / (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) := by rw [hsq_s]
          _ = Real.sqrt ((s : ℝ) ^ 2 * (2 / (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ)))) :=
              (Real.sqrt_mul (sq_nonneg (s : ℝ)) _).symm
          _ = Real.sqrt (2 * (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) := by
              congr 1; field_simp [ne_of_gt hspos]
      rw [hsum]
      have hmul := mul_lt_mul_of_pos_left hslt hspos
      linarith [hsq_eq]
    by_cases hsTK : (T : ℝ) / (K : ℝ) ≤ (s : ℝ)
    · right
      refine ⟨s, hs, hsTK, ?_⟩
      have hsq : 0 ≤ Real.sqrt (2 * (s : ℝ) * gFun (psi * (T : ℝ) / ((K * s : ℕ) : ℝ))) := Real.sqrt_nonneg _
      linarith
    · push_neg at hsTK
      have hs_le_s0 : s ≤ s0 := by
        have h1 : K * s < T := by
          have := (lt_div_iff₀ hKpos).mp hsTK
          have : ((K * s : ℕ) : ℝ) < (T : ℝ) := by push_cast; linarith
          exact_mod_cast this
        exact (Nat.le_div_iff_mul_le hK0).mpr (by rw [mul_comm]; omega)
      set j : ℕ := Nat.log 2 s
      have hj_lt_Jtop : j < Jtop := Nat.lt_succ_of_le (Nat.log_mono_right hs_le_s0)
      have hblk : ω ∈ Blk j := by
        refine ⟨s, hs, ?_, ?_, ?_⟩
        · exact_mod_cast Nat.pow_log_le_self 2 (by omega : s ≠ 0)
        · have hlt2 : s < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
          have : (s : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast le_of_lt hlt2
          simpa [pow_succ, mul_comm] using this
        · have hs_le_pow : s ≤ 2 ^ (j + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) s)
          have hKs_pos : (0 : ℝ) < ((K * s : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hK0 hsIcc.1
          have hK2_pos : (0 : ℝ) < ((K * 2 ^ (j + 1) : ℕ) : ℝ) := by positivity
          have hK_le : ((K * s : ℕ) : ℝ) ≤ ((K * 2 ^ (j + 1) : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_left K hs_le_pow
          have hg_le := gFun_mono (div_pos (mul_pos psi_pos hTpos) hK2_pos)
            (div_le_div_of_nonneg_left (le_of_lt (mul_pos psi_pos hTpos)) hKs_pos hK_le)
          have hsq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg_le (by positivity : 0 ≤ 2 * (s : ℝ)))
          linarith
      by_cases hjj1 : j < j1
      · exact Or.inl (Or.inl (Set.mem_biUnion (Finset.mem_range.mpr hjj1) hblk))
      · exact Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_Ico.mpr ⟨by omega, hj_lt_Jtop⟩) hblk))
  have hR1a : (tapeMeasure K T μ).real R1a ≤
      80 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ) * ε ^ 2 * (1 + Real.log u / 2) ^ 3) :=
    tail_asymp_R1a hK hT μ iStar hε hu_ge10 hu_ge_eps
  have hR1b : (tapeMeasure K T μ).real R1b ≤
      160 * Real.exp 1 * (K : ℝ) * Real.log u / (psi * (T : ℝ) * ε ^ 2 * u) :=
    tail_asymp_R1b hK hT μ iStar hε hu_ge10 hu_ge_eps
  have hR2 : (tapeMeasure K T μ).real R2 ≤ Real.exp (-((T : ℝ) * ε ^ 2 / (2 * (K : ℝ)))) := by
    have h := linear_boundary_arm_neg (T := T) μ iStar (le_refl T) (u := (T : ℝ) / (K : ℝ)) hε
    have heq : -(ε ^ 2 * ((T : ℝ) / (K : ℝ)) / 2) = -((T : ℝ) * ε ^ 2 / (2 * (K : ℝ))) := by ring
    rwa [heq] at h
  have hprob : (tapeMeasure K T μ).real {ω | ε < -optLowerBound K T hT1 iStar ω} ≤
      (tapeMeasure K T μ).real R1a + (tapeMeasure K T μ).real R1b + (tapeMeasure K T μ).real R2 :=
    le_trans (measureReal_mono hev)
      (le_trans (measureReal_union_le _ _) (add_le_add_right (measureReal_union_le _ _) _))
  have hmul := mul_le_mul_of_nonneg_left hprob (le_of_lt hTpos)
  have hT_R1a : (T : ℝ) * (tapeMeasure K T μ).real R1a ≤
      80 * Real.exp 1 * (K : ℝ) / (psi * ε ^ 2 * (1 + Real.log u / 2) ^ 3) := by
    calc (T : ℝ) * (tapeMeasure K T μ).real R1a
        ≤ (T : ℝ) * (80 * Real.exp 1 * (K : ℝ) / (psi * (T : ℝ) * ε ^ 2 * (1 + Real.log u / 2) ^ 3)) :=
          mul_le_mul_of_nonneg_left hR1a (le_of_lt hTpos)
      _ = 80 * Real.exp 1 * (K : ℝ) / (psi * ε ^ 2 * (1 + Real.log u / 2) ^ 3) := by
          field_simp [ne_of_gt psi_pos, ne_of_gt hTpos, ne_of_gt hε, ne_of_gt h1log_pos]
  have hT_R1b : (T : ℝ) * (tapeMeasure K T μ).real R1b ≤
      160 * Real.exp 1 * (K : ℝ) * Real.log u / (psi * ε ^ 2 * u) := by
    calc (T : ℝ) * (tapeMeasure K T μ).real R1b
        ≤ (T : ℝ) * (160 * Real.exp 1 * (K : ℝ) * Real.log u / (psi * (T : ℝ) * ε ^ 2 * u)) :=
          mul_le_mul_of_nonneg_left hR1b (le_of_lt hTpos)
      _ = 160 * Real.exp 1 * (K : ℝ) * Real.log u / (psi * ε ^ 2 * u) := by
          field_simp [ne_of_gt psi_pos, ne_of_gt hTpos, ne_of_gt hε, ne_of_gt hu_pos]
  have hT_R2 := mul_le_mul_of_nonneg_left hR2 (le_of_lt hTpos)
  linarith only [hmul, hT_R1a, hT_R1b, hT_R2]

private lemma tail_neg_optLowerBound_eventually_small {K : ℕ} (hK : 2 ≤ K)
    (μ : Fin K → ℝ) (iStar : Fin K) (hopt : μ iStar = 0) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ T₀ : ℕ, K ≤ T₀ ∧ ∀ (T : ℕ) (hKT : K ≤ T), T₀ ≤ T →
      (T : ℝ) * (tapeMeasure K T μ).real {ω | ε < -optLowerBound K T (by omega) iStar ω} ≤ η := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hpe2 : 0 < psi * ε ^ 2 := mul_pos psi_pos (pow_pos hε 2)
  set Ca : ℝ := 80 * Real.exp 1 * (K : ℝ) / (psi * ε ^ 2)
  set Cb : ℝ := 20 * Real.exp 1 * (K : ℝ) / (psi * ε ^ 2)
  set Cc : ℝ := 8 * (K : ℝ) ^ 2 / ε ^ 4
  have hCa_pos : 0 < Ca := div_pos (by positivity) hpe2
  have hCb_pos : 0 < Cb := div_pos (by positivity) hpe2
  have hCc_pos : 0 < Cc := by positivity
  set M1 : ℝ := max (Real.exp 10) (Real.exp (ε ^ 2 / 4))
  set M2 : ℝ := Real.exp (2 * (3 * Ca / η))
  set M3 : ℝ := (3 * Cb / η) ^ 2
  set M_u : ℝ := max M1 (max M2 M3)
  set T_req : ℝ := max (K : ℝ) (max ((K : ℝ) * M_u / (psi * ε ^ 2)) (3 * Cc / η))
  obtain ⟨T₀, hT₀_gt⟩ := exists_nat_gt T_req
  have hK_le_T₀ : K ≤ T₀ := by
    have : (K : ℝ) < (T₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hT₀_gt
    exact_mod_cast le_of_lt this
  refine ⟨T₀, hK_le_T₀, fun T hKT hT => ?_⟩
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT_gt : T_req < (T : ℝ) := lt_of_lt_of_le hT₀_gt (Nat.cast_le.mpr hT)
  set u : ℝ := psi * (T : ℝ) * ε ^ 2 / (K : ℝ)
  have hu_ge_Mu : M_u ≤ u := by
    have h1 : (K : ℝ) * M_u / (psi * ε ^ 2) ≤ (T : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hT_gt)
    have h2 := (div_le_iff₀ hpe2).mp h1
    rw [show u = psi * (T : ℝ) * ε ^ 2 / (K : ℝ) from rfl, le_div_iff₀ hKpos]
    linarith only [h2, show (T : ℝ) * (psi * ε ^ 2) = psi * (T : ℝ) * ε ^ 2 by ring,
      show M_u * (K : ℝ) = (K : ℝ) * M_u by ring]
  have hu_ge10 : Real.exp 10 ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu_ge_Mu
  have hu_ge_eps : Real.exp (ε ^ 2 / 4) ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu_ge_Mu
  have hu_ge_M2 : M2 ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu_ge_Mu
  have hu_ge_M3 : M3 ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu_ge_Mu
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 10) hu_ge10
  have hbd := tail_neg_optLowerBound_asymp_bound hK hKT μ iStar hopt hε hu_ge10 hu_ge_eps
  have h1 : 80 * Real.exp 1 * (K : ℝ) / (psi * ε ^ 2 * (1 + Real.log u / 2) ^ 3) ≤ η / 3 := by
    have hlog_ge : 2 * (3 * Ca / η) ≤ Real.log u := by
      have := Real.log_le_log (Real.exp_pos _) hu_ge_M2; rwa [Real.log_exp] at this
    have hden_ge : 3 * Ca / η ≤ 1 + Real.log u / 2 := by linarith
    have h1ge : 1 ≤ 1 + Real.log u / 2 := by
      have := Real.log_le_log (Real.exp_pos 10) hu_ge10; rw [Real.log_exp] at this; linarith
    have hcube_ge : 3 * Ca / η ≤ (1 + Real.log u / 2) ^ 3 := by
      have hsq2 : 1 ≤ (1 + Real.log u / 2) ^ 2 := by nlinarith only [h1ge]
      have hsq : (1 + Real.log u / 2) ≤ (1 + Real.log u / 2) ^ 3 := by nlinarith only [h1ge, hsq2]
      linarith only [hden_ge, hsq]
    have heq : 80 * Real.exp 1 * (K : ℝ) / (psi * ε ^ 2 * (1 + Real.log u / 2) ^ 3) =
        Ca / (1 + Real.log u / 2) ^ 3 := by
      simp only [Ca]; field_simp [ne_of_gt psi_pos, ne_of_gt hε, show 1 + Real.log u / 2 ≠ 0 by linarith]
    rw [heq, div_le_iff₀ (pow_pos (by linarith) 3)]
    have hm := mul_le_mul_of_nonneg_left hcube_ge (show 0 ≤ η / 3 by positivity)
    have hsimp : η / 3 * (3 * Ca / η) = Ca := by field_simp [ne_of_gt hη]
    linarith only [hm, hsimp]
  have h2 : 160 * Real.exp 1 * (K : ℝ) * Real.log u / (psi * ε ^ 2 * u) ≤ η / 3 := by
    have h8 := eight_log_le_sqrt hu_ge10
    have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hsq_ge : 3 * Cb / η ≤ Real.sqrt u := by
      rw [Real.le_sqrt (by positivity) (le_of_lt hu_pos)]; exact hu_ge_M3
    have hfrac : Real.log u / u ≤ 1 / (8 * Real.sqrt u) := by
      rw [div_le_div_iff₀ hu_pos (by positivity)]
      have hss := Real.mul_self_sqrt (le_of_lt hu_pos)
      have hm := mul_le_mul_of_nonneg_right h8 (le_of_lt hsq_pos)
      linarith only [hss, hm]
    have heq : 160 * Real.exp 1 * (K : ℝ) * Real.log u / (psi * ε ^ 2 * u) =
        8 * Cb * (Real.log u / u) := by
      simp only [Cb]; field_simp [ne_of_gt psi_pos, ne_of_gt hε, ne_of_gt hu_pos]; ring
    rw [heq]
    calc 8 * Cb * (Real.log u / u)
        ≤ 8 * Cb * (1 / (8 * Real.sqrt u)) := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = Cb / Real.sqrt u := by field_simp [ne_of_gt hsq_pos]
      _ ≤ η / 3 := by
          rw [div_le_iff₀ hsq_pos]
          have hm := mul_le_mul_of_nonneg_left hsq_ge (show 0 ≤ η / 3 by positivity)
          have hsimp : η / 3 * (3 * Cb / η) = Cb := by field_simp [ne_of_gt hη]
          linarith only [hm, hsimp]
  have h3 : (T : ℝ) * Real.exp (-((T : ℝ) * ε ^ 2 / (2 * (K : ℝ)))) ≤ η / 3 := by
    set z : ℝ := (T : ℝ) * ε ^ 2 / (2 * (K : ℝ))
    have hz_pos : 0 < z := by positivity
    have hexp_ge : z ^ 2 / 2 ≤ Real.exp z := by
      have ht := exp_ge_taylor5 (le_of_lt hz_pos)
      have hnn : 0 ≤ 1 + z + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 := by positivity
      linarith only [ht, hnn]
    have hinv : Real.exp (-z) ≤ 2 / z ^ 2 := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos z) (pow_pos hz_pos 2)]
      linarith only [hexp_ge]
    have hT_ge : 3 * Cc / η ≤ (T : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hT_gt)
    calc (T : ℝ) * Real.exp (-z)
        ≤ (T : ℝ) * (2 / z ^ 2) := mul_le_mul_of_nonneg_left hinv (le_of_lt hTpos)
      _ = Cc / (T : ℝ) := by
          simp only [Cc, z]; field_simp [ne_of_gt hTpos, ne_of_gt hε, ne_of_gt hKpos]; ring
      _ ≤ η / 3 := by
          rw [div_le_iff₀ hTpos]
          have hm := mul_le_mul_of_nonneg_left hT_ge (show 0 ≤ η / 3 by positivity)
          have hsimp : η / 3 * (3 * Cc / η) = Cc := by field_simp [ne_of_gt hη]
          linarith only [hm, hsimp]
  linarith only [hbd, h1, h2, h3]

-- Helper: Finite-T upper bound for Step 6.1 given lam ∈ (0, 1/4).

private lemma asymp_regret_finite_bound {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (μ' : Fin K → ℝ) (hμ'_eq : ∀ i, μ' i = -gap (by omega) μ' i)
    (iStar : Fin K)
    (hSub_ne : (Finset.univ.filter (fun i : Fin K => 0 < gap (by omega) μ' i)).Nonempty)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt : lam < 1 / 2) :
    let hK0 : 0 < K := by omega
    let Sub : Finset (Fin K) := Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ' i)
    let Δmin : ℝ := Sub.inf' hSub_ne (gap hK0 μ')
    let Δmax : ℝ := Sub.sup' hSub_ne (gap hK0 μ')
    regret (hybridScore K T) hK0 μ' ≤
      (T : ℝ) * Δmax * (tapeMeasure K T μ').real {ω | lam * Δmin < -optLowerBound K T (by omega) iStar ω} +
      gFun (psi * (T : ℝ)) * (asympConst hK0 μ' / (1 - 2 * lam) ^ 2) +
      ∑ i ∈ Sub, (gap hK0 μ' i + 2 / (lam ^ 2 * gap hK0 μ' i)) := by
  intro hK0 Sub Δmin Δmax
  have hT1_nat : 1 ≤ T := by omega
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have h1m2l_pos : 0 < 1 - 2 * lam := by linarith
  have hΔmax_pos : 0 < Δmax := by
    obtain ⟨i0, hi0⟩ := hSub_ne
    exact lt_of_lt_of_le (Finset.mem_filter.mp hi0).2 (Finset.le_sup' (gap hK0 μ') hi0)
  set ε : ℝ := lam * Δmin
  set S := hybridScore K T
  set Bconst : ℝ := ∑ i ∈ Sub, (gap hK0 μ' i + 2 / (lam ^ 2 * gap hK0 μ' i))
  set Dcoef : ℝ := asympConst hK0 μ' / (1 - 2 * lam) ^ 2
  have hBconst_nn : 0 ≤ Bconst :=
    Finset.sum_nonneg (fun i hi => by
      have hg := (Finset.mem_filter.mp hi).2
      exact add_nonneg (le_of_lt hg) (div_nonneg (by norm_num) (by positivity)))
  have hDcoef_nn : 0 ≤ Dcoef := by
    apply div_nonneg _ (pow_nonneg (le_of_lt h1m2l_pos) 2)
    exact Finset.sum_nonneg (fun i hi => div_nonneg (by norm_num) (le_of_lt (Finset.mem_filter.mp hi).2))
  have hpt : ∀ ω : Tape K T,
      pathRegret S hK0 μ' ω ≤
        (if ε < -optLowerBound K T hT1_nat iStar ω then (T : ℝ) * Δmax else 0) +
        ∑ i ∈ Sub, gap hK0 μ' i *
          (1 + 2 * gFun (psi * (T : ℝ)) / ((1 - 2 * lam) ^ 2 * (gap hK0 μ' i) ^ 2) +
            ∑ s ∈ Finset.Icc 1 T, if lam * gap hK0 μ' i ≤ barEta μ' ω i s then (1 : ℝ) else 0) := by
    intro ω
    have hnn_sum : 0 ≤ ∑ i ∈ Sub, gap hK0 μ' i *
        (1 + 2 * gFun (psi * (T : ℝ)) / ((1 - 2 * lam) ^ 2 * (gap hK0 μ' i) ^ 2) +
          ∑ s ∈ Finset.Icc 1 T, if lam * gap hK0 μ' i ≤ barEta μ' ω i s then (1 : ℝ) else 0) :=
      Finset.sum_nonneg (fun i hi => by
        have hg := (Finset.mem_filter.mp hi).2
        exact mul_nonneg (le_of_lt hg) (add_nonneg (add_nonneg (by norm_num)
          (div_nonneg (mul_nonneg (by norm_num) (le_of_lt (gFun_pos _))) (by positivity)))
          (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))))
    by_cases hbad : ε < -optLowerBound K T hT1_nat iStar ω
    · rw [if_pos hbad]
      have hpr : pathRegret S hK0 μ' ω ≤ (T : ℝ) * Δmax := by
        unfold pathRegret
        calc ∑ t : Fin T, gap hK0 μ' (action S hK0 ω t.1)
            ≤ ∑ _t : Fin T, Δmax := Finset.sum_le_sum (fun t _ => by
              by_cases hp : 0 < gap hK0 μ' (action S hK0 ω t.1)
              · exact Finset.le_sup' (gap hK0 μ') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
              · have : gap hK0 μ' (action S hK0 ω t.1) = 0 := le_antisymm (not_lt.mp hp) (gap_nonneg hK0 μ' _)
                linarith)
          _ = (T : ℝ) * Δmax := by simp
      linarith only [hpr, hnn_sum]
    · rw [if_neg hbad, zero_add]
      push_neg at hbad
      rw [pathRegret_eq_sum_gap_counts]
      have hsub_eq : ∑ i : Fin K, gap hK0 μ' i * (counts S hK0 ω T i : ℝ) =
          ∑ i ∈ Sub, gap hK0 μ' i * (counts S hK0 ω T i : ℝ) := by
        symm
        refine Finset.sum_subset (s₁ := Sub) (s₂ := Finset.univ) (Finset.filter_subset _ _) (fun i _ hnot => ?_)
        simp only [Sub, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have : gap hK0 μ' i = 0 := le_antisymm hnot (gap_nonneg hK0 μ' i)
        simp [this]
      rw [hsub_eq]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hgi : 0 < gap hK0 μ' i := (Finset.mem_filter.mp hi).2
      have hgi_ge : Δmin ≤ gap hK0 μ' i := Finset.inf'_le (gap hK0 μ') hi
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hgi)
      have hcnt_split : (counts S hK0 ω T i : ℝ) = 1 +
          ∑ t ∈ Finset.Ico K T, if action S hK0 ω t = i then (1 : ℝ) else 0 := by
        rw [counts_eq_sum_indicator, Nat.cast_sum]
        have hun : Finset.range T = Finset.range K ∪ Finset.Ico K T := by
          ext u; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range K) (Finset.Ico K T) :=
          Finset.disjoint_left.mpr (fun u h1 h2 => by rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)
        rw [hun, Finset.sum_union hdisj]
        congr 1
        · rw [← Fin.sum_univ_eq_sum_range (fun u => ((if action S hK0 ω u = i then 1 else 0 : ℕ) : ℝ))]
          have hact : ∀ j : Fin K, action S hK0 ω j.1 = j := fun j => action_init S hK0 ω j.2
          simp_rw [hact]; simp
        · refine Finset.sum_congr rfl (fun t _ => by split_ifs <;> simp)
      rw [hcnt_split]
      set si : ℝ := 2 * gFun (psi * (T : ℝ)) / ((1 - 2 * lam) ^ 2 * (gap hK0 μ' i) ^ 2)
      have hpt_t : ∀ t ∈ Finset.Ico K T,
          (if action S hK0 ω t = i then (1 : ℝ) else 0) ≤
          (if action S hK0 ω t = i ∧ (counts S hK0 ω t i : ℝ) ≤ si then (1 : ℝ) else 0) +
          (if action S hK0 ω t = i ∧ lam * gap hK0 μ' i ≤ barEta μ' ω i (counts S hK0 ω t i) then (1 : ℝ) else 0) := by
        intro t ht
        have htIco := Finset.mem_Ico.mp ht
        by_cases hact : action S hK0 ω t = i
        · rw [if_pos hact]
          set s := counts S hK0 ω t i
          have hs1 : 1 ≤ s := counts_pos_of_ge S hK0 ω htIco.1 i
          have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
          by_cases hs_le : (s : ℝ) ≤ si
          · have h1 : (if action S hK0 ω t = i ∧ (s : ℝ) ≤ si then (1 : ℝ) else 0) = 1 := if_pos ⟨hact, hs_le⟩
            have h2 : (0 : ℝ) ≤ if action S hK0 ω t = i ∧ lam * gap hK0 μ' i ≤ barEta μ' ω i s then 1 else 0 := by
              split_ifs <;> norm_num
            linarith only [h1, h2]
          · push_neg at hs_le
            have hsc_ge : -ε ≤ S.score i (t + 1) s (armObs ω i s) := by
              have h1 := optLowerBound_le_hybridScore hK0 iStar ω htIco.1 htIco.2
              have h2 : S.score iStar (t + 1) (counts S hK0 ω t iStar) (armObs ω iStar (counts S hK0 ω t iStar)) ≤
                  S.score i (t + 1) s (armObs ω i s) := by
                have h3 := action_ge S hK0 ω htIco.1 iStar
                rw [hact] at h3; exact h3
              linarith only [hbad, h1, h2]
            rw [hybridScoreVal_eq] at hsc_ge
            have hf_le : fKT K T (t + 1) s ≤ gFun (psi * (T : ℝ)) := by
              rw [fKT_eq_max (Nat.succ_pos t) hK0 (by omega)]
              apply max_le
              · exact gFun_mono (div_pos (mul_pos psi_pos hTpos) (by positivity))
                  (div_le_self (le_of_lt (mul_pos psi_pos hTpos)) (by exact_mod_cast Nat.succ_pos t))
              · exact gFun_mono (div_pos (mul_pos psi_pos hTpos) (by positivity))
                  (div_le_self (le_of_lt (mul_pos psi_pos hTpos)) (by exact_mod_cast Nat.mul_pos hK0 hs1))
            have hbon_lt : Real.sqrt (2 / (s : ℝ) * fKT K T (t + 1) s) < (1 - 2 * lam) * gap hK0 μ' i := by
              have hsq_le : Real.sqrt (2 / (s : ℝ) * fKT K T (t + 1) s) ≤ Real.sqrt (2 / (s : ℝ) * gFun (psi * (T : ℝ))) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hf_le (by positivity))
              have hlt : Real.sqrt (2 / (s : ℝ) * gFun (psi * (T : ℝ))) < (1 - 2 * lam) * gap hK0 μ' i := by
                rw [Real.sqrt_lt' (mul_pos h1m2l_pos hgi)]
                have h1 := (div_lt_iff₀ (mul_pos (pow_pos h1m2l_pos 2) (pow_pos hgi 2))).mp hs_le
                rw [div_mul_eq_mul_div, div_lt_iff₀ hspos]
                linarith only [h1, show ((1 - 2 * lam) * gap hK0 μ' i) ^ 2 * (s : ℝ) = (s : ℝ) * ((1 - 2 * lam) ^ 2 * (gap hK0 μ' i) ^ 2) by ring]
              linarith only [hsq_le, hlt]
            have hbar : lam * gap hK0 μ' i ≤ barEta μ' ω i s := by
              have hε_le : ε ≤ lam * gap hK0 μ' i := mul_le_mul_of_nonneg_left hgi_ge (le_of_lt hlam_pos)
              unfold barEta; rw [hμ'_eq i]; linarith only [hsc_ge, hbon_lt, hε_le]
            have h1 : (0 : ℝ) ≤ if action S hK0 ω t = i ∧ (s : ℝ) ≤ si then 1 else 0 := by split_ifs <;> norm_num
            have h2 : (if action S hK0 ω t = i ∧ lam * gap hK0 μ' i ≤ barEta μ' ω i s then (1 : ℝ) else 0) = 1 :=
              if_pos ⟨hact, hbar⟩
            linarith only [h1, h2]
        · rw [if_neg hact]; split_ifs <;> norm_num
      have hsum1 : (∑ t ∈ Finset.Ico K T, if action S hK0 ω t = i ∧ (counts S hK0 ω t i : ℝ) ≤ si then (1 : ℝ) else 0) ≤ si := by
        have hnat := sum_rounds_arm_le_sum_counts S hK0 ω i (fun s => (s : ℝ) ≤ si)
        have hcast : (∑ t ∈ Finset.Ico K T, if action S hK0 ω t = i ∧ (counts S hK0 ω t i : ℝ) ≤ si then (1 : ℝ) else 0) ≤
            ∑ s ∈ Finset.Icc 1 T, if (s : ℝ) ≤ si then (1 : ℝ) else 0 := by
          have := Nat.cast_le (α := ℝ).mpr hnat; simpa using this
        have hfl : (∑ s ∈ Finset.Icc 1 T, if (s : ℝ) ≤ si then (1 : ℝ) else 0) ≤ si := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
          have hsub : (Finset.Icc 1 T).filter (fun s : ℕ => (s : ℝ) ≤ si) ⊆ Finset.Icc 1 (Nat.floor si) := by
            intro s hs; have hsm := Finset.mem_filter.mp hs
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hsm.1).1, Nat.le_floor hsm.2⟩
          have hc : ((Finset.Icc 1 T).filter (fun s : ℕ => (s : ℝ) ≤ si)).card ≤ Nat.floor si := by
            have h := Finset.card_le_card hsub; rw [Nat.card_Icc] at h; omega
          exact le_trans (Nat.cast_le.mpr hc) (Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (le_of_lt (gFun_pos _))) (by positivity)))
        linarith only [hcast, hfl]
      have hsum2 : (∑ t ∈ Finset.Ico K T, if action S hK0 ω t = i ∧ lam * gap hK0 μ' i ≤ barEta μ' ω i (counts S hK0 ω t i) then (1 : ℝ) else 0) ≤
          ∑ s ∈ Finset.Icc 1 T, if lam * gap hK0 μ' i ≤ barEta μ' ω i s then (1 : ℝ) else 0 := by
        have hnat := sum_rounds_arm_le_sum_counts S hK0 ω i (fun s => lam * gap hK0 μ' i ≤ barEta μ' ω i s)
        have := Nat.cast_le (α := ℝ).mpr hnat; simpa using this
      have hcomb := Finset.sum_le_sum hpt_t
      rw [Finset.sum_add_distrib] at hcomb
      linarith only [hcomb, hsum1, hsum2]
  have hmeas_bad : MeasurableSet {ω : Tape K T | ε < -optLowerBound K T hT1_nat iStar ω} :=
    measurableSet_lt measurable_const (measurable_optLowerBound K T hT1_nat iStar).neg
  have hmeas_ind : ∀ (i : Fin K) (s : ℕ),
      Measurable ({ω : Tape K T | lam * gap hK0 μ' i ≤ barEta μ' ω i s}.indicator (1 : Tape K T → ENNReal)) := fun i s =>
    measurable_const.indicator (measurableSet_le measurable_const ((measurable_tapeEmpMean i s).sub_const _))
  have hof_pt : ∀ ω : Tape K T,
      ENNReal.ofReal (pathRegret S hK0 μ' ω) ≤
        {ω : Tape K T | ε < -optLowerBound K T hT1_nat iStar ω}.indicator (fun _ => ENNReal.ofReal ((T : ℝ) * Δmax)) ω +
        ∑ i ∈ Sub, ENNReal.ofReal (gap hK0 μ' i) *
          (ENNReal.ofReal (1 + 2 * gFun (psi * (T : ℝ)) / ((1 - 2 * lam) ^ 2 * (gap hK0 μ' i) ^ 2)) +
            ∑ s ∈ Finset.Icc 1 T, {ω : Tape K T | lam * gap hK0 μ' i ≤ barEta μ' ω i s}.indicator 1 ω) := by
    intro ω
    have h1 := ENNReal.ofReal_le_ofReal (hpt ω)
    have hnn1 : 0 ≤ if ε < -optLowerBound K T hT1_nat iStar ω then (T : ℝ) * Δmax else 0 := by
      split_ifs; positivity; exact le_refl 0
    have hnn2 : 0 ≤ ∑ i ∈ Sub, gap hK0 μ' i *
        (1 + 2 * gFun (psi * (T : ℝ)) / ((1 - 2 * lam) ^ 2 * (gap hK0 μ' i) ^ 2) +
          ∑ s ∈ Finset.Icc 1 T, if lam * gap hK0 μ' i ≤ barEta μ' ω i s then (1 : ℝ) else 0) :=
      Finset.sum_nonneg (fun i hi => by
        have hg := (Finset.mem_filter.mp hi).2
        exact mul_nonneg (le_of_lt hg) (add_nonneg (add_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) (le_of_lt (gFun_pos _))) (by positivity)))
          (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))))
    rw [ENNReal.ofReal_add hnn1 hnn2, ENNReal.ofReal_sum_of_nonneg (fun i hi => by
      have hg := (Finset.mem_filter.mp hi).2
      exact mul_nonneg (le_of_lt hg) (add_nonneg (add_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) (le_of_lt (gFun_pos _))) (by positivity)))
        (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))))] at h1
    refine le_trans h1 (add_le_add ?_ ?_)
    · by_cases h : ε < -optLowerBound K T hT1_nat iStar ω <;> simp [Set.indicator, h]
    · refine Finset.sum_le_sum (fun i hi => ?_)
      have hg := (Finset.mem_filter.mp hi).2
      rw [ENNReal.ofReal_mul (le_of_lt hg),
        ENNReal.ofReal_add (add_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) (le_of_lt (gFun_pos _))) (by positivity)))
          (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split_ifs <;> norm_num)]
      refine mul_le_mul_left' (add_le_add_left (Finset.sum_le_sum (fun s _ => ?_)) _) _
      by_cases h : lam * gap hK0 μ' i ≤ barEta μ' ω i s <;> simp [Set.indicator, h]
  have hlint_bd : ∫⁻ ω, ENNReal.ofReal (pathRegret S hK0 μ' ω) ∂(tapeMeasure K T μ') ≤
      ENNReal.ofReal ((T : ℝ) * Δmax * (tapeMeasure K T μ').real {ω | ε < -optLowerBound K T hT1_nat iStar ω} +
        gFun (psi * (T : ℝ)) * Dcoef + Bconst) := by
    calc ∫⁻ ω, ENNReal.ofReal (pathRegret S hK0 μ' ω) ∂(tapeMeasure K T μ')
        ≤ ∫⁻ ω, _ ∂(tapeMeasure K T μ') := lintegral_mono hof_pt
      _ = ENNReal.ofReal ((T : ℝ) * Δmax * (tapeMeasure K T μ').real {ω | ε < -optLowerBound K T hT1_nat iStar ω}) +
          ∑ i ∈ Sub, ENNReal.ofReal (gap hK0 μ' i) *
            (ENNReal.ofReal (1 + 2 * gFun (psi * (T : ℝ)) / ((1 - 2 * lam) ^ 2 * (gap hK0 μ' i) ^ 2)) +
              ∑ s ∈ Finset.Icc 1 T, tapeMeasure K T μ' {ω | lam * gap hK0 μ' i ≤ barEta μ' ω i s}) := by
          rw [lintegral_add_left (measurable_const.indicator hmeas_bad),
            lintegral_indicator_const hmeas_bad,
            lintegral_finset_sum _ (fun i _ => measurable_const.mul (measurable_const.add (Finset.measurable_sum _ (fun s _ => hmeas_ind i s))))]
          congr 1
          · rw [Measure.real]
            conv_rhs => rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (measure_ne_top _ _)]
          · refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [lintegral_const_mul _ (measurable_const.add (Finset.measurable_sum _ (fun s _ => hmeas_ind i s))),
              lintegral_add_left measurable_const, lintegral_const,
              show tapeMeasure K T μ' Set.univ = 1 from measure_univ, mul_one,
              lintegral_finset_sum _ (fun s _ => hmeas_ind i s)]
            congr 2
            refine Finset.sum_congr rfl (fun s _ => ?_)
            exact lintegral_indicator_one (measurableSet_le measurable_const ((measurable_tapeEmpMean i s).sub_const _))
      _ ≤ ENNReal.ofReal ((T : ℝ) * Δmax * (tapeMeasure K T μ').real {ω | ε < -optLowerBound K T hT1_nat iStar ω}) +
          ∑ i ∈ Sub, ENNReal.ofReal (gap hK0 μ' i *
            (1 + 2 * gFun (psi * (T : ℝ)) / ((1 - 2 * lam) ^ 2 * (gap hK0 μ' i) ^ 2) + 2 / (lam ^ 2 * (gap hK0 μ' i) ^ 2))) := by
          refine add_le_add_left (Finset.sum_le_sum (fun i hi => ?_)) _
          have hgi : 0 < gap hK0 μ' i := (Finset.mem_filter.mp hi).2
          have htail_i : ∑ s ∈ Finset.Icc 1 T, tapeMeasure K T μ' {ω | lam * gap hK0 μ' i ≤ barEta μ' ω i s} ≤
              ENNReal.ofReal (2 / (lam ^ 2 * (gap hK0 μ' i) ^ 2)) := by
            have hstep : ∀ s ∈ Finset.Icc 1 T,
                tapeMeasure K T μ' {ω | lam * gap hK0 μ' i ≤ barEta μ' ω i s} ≤
                  ENNReal.ofReal (Real.exp (-(s : ℝ) * (lam ^ 2 * (gap hK0 μ' i) ^ 2 / 2))) := by
              intro s hs
              have hsIcc := Finset.mem_Icc.mp hs
              rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
              apply ENNReal.ofReal_le_ofReal
              have h := gaussian_mean_tail μ' i hsIcc.1 hsIcc.2 (c := lam * gap hK0 μ' i) (mul_pos hlam_pos hgi)
              calc (tapeMeasure K T μ').real {ω | lam * gap hK0 μ' i ≤ barEta μ' ω i s}
                  ≤ Real.exp (-((s : ℝ) * (lam * gap hK0 μ' i) ^ 2 / 2)) := h
                _ = Real.exp (-(s : ℝ) * (lam ^ 2 * (gap hK0 μ' i) ^ 2 / 2)) := by congr 1; ring
            calc ∑ s ∈ Finset.Icc 1 T, _
                ≤ ∑ s ∈ Finset.Icc 1 T, ENNReal.ofReal (Real.exp (-(s : ℝ) * (lam ^ 2 * (gap hK0 μ' i) ^ 2 / 2))) :=
                  Finset.sum_le_sum hstep
              _ = ENNReal.ofReal (∑ s ∈ Finset.Icc 1 T, Real.exp (-(s : ℝ) * (lam ^ 2 * (gap hK0 μ' i) ^ 2 / 2))) :=
                  (ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_of_lt (Real.exp_pos _))).symm
              _ ≤ ENNReal.ofReal (1 / (lam ^ 2 * (gap hK0 μ' i) ^ 2 / 2)) :=
                  ENNReal.ofReal_le_ofReal (sum_exp_neg_mul_le (by positivity) T)
              _ = ENNReal.ofReal (2 / (lam ^ 2 * (gap hK0 μ' i) ^ 2)) := by congr 1; ring
          calc ENNReal.ofReal (gap hK0 μ' i) *
                (ENNReal.ofReal (1 + 2 * gFun (psi * (T : ℝ)) / ((1 - 2 * lam) ^ 2 * (gap hK0 μ' i) ^ 2)) +
                  ∑ s ∈ Finset.Icc 1 T, tapeMeasure K T μ' {ω | lam * gap hK0 μ' i ≤ barEta μ' ω i s})
              ≤ ENNReal.ofReal (gap hK0 μ' i) *
                  (ENNReal.ofReal (1 + 2 * gFun (psi * (T : ℝ)) / ((1 - 2 * lam) ^ 2 * (gap hK0 μ' i) ^ 2)) +
                    ENNReal.ofReal (2 / (lam ^ 2 * (gap hK0 μ' i) ^ 2))) :=
                mul_le_mul_left' (add_le_add_left htail_i _) _
            _ = ENNReal.ofReal (gap hK0 μ' i *
                  (1 + 2 * gFun (psi * (T : ℝ)) / ((1 - 2 * lam) ^ 2 * (gap hK0 μ' i) ^ 2) +
                    2 / (lam ^ 2 * (gap hK0 μ' i) ^ 2))) := by
                rw [← ENNReal.ofReal_add (add_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) (le_of_lt (gFun_pos _))) (by positivity))) (by positivity),
                  ← ENNReal.ofReal_mul (le_of_lt hgi)]
      _ = ENNReal.ofReal ((T : ℝ) * Δmax * (tapeMeasure K T μ').real {ω | ε < -optLowerBound K T hT1_nat iStar ω} +
            gFun (psi * (T : ℝ)) * Dcoef + Bconst) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => by
            have hgi := (Finset.mem_filter.mp hi).2
            exact mul_nonneg (le_of_lt hgi) (add_nonneg (add_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) (le_of_lt (gFun_pos _))) (by positivity))) (by positivity))),
            ← ENNReal.ofReal_add (mul_nonneg (by positivity) measureReal_nonneg)
              (Finset.sum_nonneg (fun i hi => by
                have hgi := (Finset.mem_filter.mp hi).2
                exact mul_nonneg (le_of_lt hgi) (add_nonneg (add_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) (le_of_lt (gFun_pos _))) (by positivity))) (by positivity))))]
          congr 1
          have hsum_split : ∑ i ∈ Sub, gap hK0 μ' i *
              (1 + 2 * gFun (psi * (T : ℝ)) / ((1 - 2 * lam) ^ 2 * (gap hK0 μ' i) ^ 2) +
                2 / (lam ^ 2 * (gap hK0 μ' i) ^ 2)) = gFun (psi * (T : ℝ)) * Dcoef + Bconst := by
            have hterm : ∀ i ∈ Sub, gap hK0 μ' i *
                (1 + 2 * gFun (psi * (T : ℝ)) / ((1 - 2 * lam) ^ 2 * (gap hK0 μ' i) ^ 2) +
                  2 / (lam ^ 2 * (gap hK0 μ' i) ^ 2)) =
                (gFun (psi * (T : ℝ)) / (1 - 2 * lam) ^ 2) * (2 / gap hK0 μ' i) +
                (gap hK0 μ' i + 2 / (lam ^ 2 * gap hK0 μ' i)) := by
              intro i hi
              have hgi := (Finset.mem_filter.mp hi).2
              field_simp [ne_of_gt hgi, ne_of_gt h1m2l_pos, ne_of_gt hlam_pos]; ring
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
            have hCeq : ∑ i ∈ Sub, (2 : ℝ) / gap hK0 μ' i = asympConst hK0 μ' := rfl
            rw [hCeq]
            simp only [Dcoef, Bconst]; ring
          rw [hsum_split]; ring
  have hint := integrable_pathRegret S hK0 μ'
  have hnn : 0 ≤ᵐ[tapeMeasure K T μ'] pathRegret S hK0 μ' :=
    Filter.Eventually.of_forall (fun ω => Finset.sum_nonneg (fun _ _ => gap_nonneg hK0 μ' _))
  unfold regret
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg (mul_nonneg (by positivity) measureReal_nonneg)
    (mul_nonneg (le_of_lt (gFun_pos _)) hDcoef_nn)) hBconst_nn),
    ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact hlint_bd

-- Helper: asymptotic bound on gFun(psi * T) * Dcoef / log T.

private lemma asymp_gFun_term_le {T : ℕ} (hT1 : 1 ≤ T) {C Dcoef η : ℝ}
    (hDcoef_pos : 0 < Dcoef) (hη : 0 < η) (hD_le : Dcoef ≤ C + η / 4)
    (hlogT_ge9 : 9 ≤ Real.log (T : ℝ)) (hlogT_sq : (80 * Dcoef / η) ^ 2 ≤ Real.log (T : ℝ)) :
    gFun (psi * (T : ℝ)) * Dcoef / Real.log (T : ℝ) ≤ C + η / 2 := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith only [hlogT_ge9]
  have harg_ge_e : Real.exp 1 ≤ psi * (T : ℝ) := by
    unfold psi
    have h1 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
    have h2 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
    nlinarith [Real.exp_pos 2]
  have hlog_psiT : Real.log (psi * (T : ℝ)) = 2 + Real.log (T : ℝ) := by
    rw [psi, Real.log_mul (ne_of_gt (Real.exp_pos 2)) (ne_of_gt hTpos), Real.log_exp]
  have hg_eq : gFun (psi * (T : ℝ)) = 2 + Real.log (T : ℝ) + 4 * Real.log (3 + Real.log (T : ℝ)) := by
    unfold gFun; rw [logPlus_eq_log_of_ge_exp harg_ge_e, hlog_psiT]
    rw [show (1 : ℝ) + (2 + Real.log (T : ℝ)) = 3 + Real.log (T : ℝ) by ring]
  have hlog_sqrt : Real.log (3 + Real.log (T : ℝ)) ≤ 2 * Real.sqrt (3 + Real.log (T : ℝ)) := by
    have h3p : 0 < 3 + Real.log (T : ℝ) := by linarith only [hlogT_ge9]
    have h1 : Real.log (Real.sqrt (3 + Real.log (T : ℝ))) ≤ Real.sqrt (3 + Real.log (T : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h3p)
    rw [Real.log_sqrt (le_of_lt h3p)] at h1; linarith only [h1]
  have hsq3 : Real.sqrt (3 + Real.log (T : ℝ)) ≤ 2 * Real.sqrt (Real.log (T : ℝ)) := by
    have h4 : 3 + Real.log (T : ℝ) ≤ 4 * Real.log (T : ℝ) := by linarith only [hlogT_ge9]
    calc Real.sqrt (3 + Real.log (T : ℝ)) ≤ Real.sqrt (4 * Real.log (T : ℝ)) := Real.sqrt_le_sqrt h4
      _ = 2 * Real.sqrt (Real.log (T : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hg_ub : gFun (psi * (T : ℝ)) ≤ Real.log (T : ℝ) + 20 * Real.sqrt (Real.log (T : ℝ)) := by
    have h2_le : (2 : ℝ) ≤ 4 * Real.sqrt (Real.log (T : ℝ)) := by
      have : (3 : ℝ) ≤ Real.sqrt (Real.log (T : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (le_of_lt hlogT_pos)]; linarith only [hlogT_ge9]
      linarith only [this]
    linarith only [hg_eq, hlog_sqrt, hsq3, h2_le]
  have hsq_ge : 80 * Dcoef / η ≤ Real.sqrt (Real.log (T : ℝ)) := by
    rw [Real.le_sqrt (by positivity) (le_of_lt hlogT_pos)]; exact hlogT_sq
  have hfrac_le : 20 * Real.sqrt (Real.log (T : ℝ)) * Dcoef / Real.log (T : ℝ) ≤ η / 4 := by
    have hsq_pos : 0 < Real.sqrt (Real.log (T : ℝ)) := Real.sqrt_pos.mpr hlogT_pos
    have heq : 20 * Real.sqrt (Real.log (T : ℝ)) * Dcoef / Real.log (T : ℝ) =
        20 * Dcoef / Real.sqrt (Real.log (T : ℝ)) := by
      have hsq := Real.mul_self_sqrt (le_of_lt hlogT_pos)
      rw [div_eq_div_iff (ne_of_gt hlogT_pos) (ne_of_gt hsq_pos)]
      calc 20 * Real.sqrt (Real.log (T : ℝ)) * Dcoef * Real.sqrt (Real.log (T : ℝ))
          = 20 * Dcoef * (Real.sqrt (Real.log (T : ℝ)) * Real.sqrt (Real.log (T : ℝ))) := by ring
        _ = 20 * Dcoef * Real.log (T : ℝ) := by rw [hsq]
    rw [heq, div_le_iff₀ hsq_pos]
    have hm := mul_le_mul_of_nonneg_left hsq_ge (show 0 ≤ η / 4 by positivity)
    have hsimp : η / 4 * (80 * Dcoef / η) = 20 * Dcoef := by field_simp [ne_of_gt hη]; ring
    linarith only [hm, hsimp]
  calc gFun (psi * (T : ℝ)) * Dcoef / Real.log (T : ℝ)
      ≤ (Real.log (T : ℝ) + 20 * Real.sqrt (Real.log (T : ℝ))) * Dcoef / Real.log (T : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hg_ub (le_of_lt hDcoef_pos)) (le_of_lt hlogT_pos)
    _ = Dcoef + 20 * Real.sqrt (Real.log (T : ℝ)) * Dcoef / Real.log (T : ℝ) := by
        rw [add_mul, add_div, mul_div_cancel_left₀ _ (ne_of_gt hlogT_pos)]
    _ ≤ (C + η / 4) + η / 4 := add_le_add hD_le hfrac_le
    _ = C + η / 2 := by ring

-- Step 6.1 assembly: asymptotic upper bound on R_T(μ) / log T.

lemma asymp_regret_upper_bound {K : ℕ} (hK : 2 ≤ K) (μ : Fin K → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ T₀ : ℕ, K ≤ T₀ ∧ ∀ T ≥ T₀,
      regret (hybridScore K T) (by omega) μ / Real.log (T : ℝ) ≤ asympConst (by omega) μ + η := by
  have hK0 : 0 < K := by omega
  let μ' : Fin K → ℝ := fun i => μ i - maxMean hK0 μ
  have hshift_c : asympConst hK0 μ' = asympConst hK0 μ := by
    unfold asympConst; dsimp only [μ']; simp_rw [gap_sub_const]
  have hμ'_eq : ∀ i : Fin K, μ' i = -gap hK0 μ' i := fun i => by
    dsimp only [μ']; rw [gap_sub_const]; simp only [gap]; ring
  obtain ⟨iStar, hiStar_gap⟩ := exists_optimal_arm hK0 μ'
  have hiStar_opt : μ' iStar = 0 := by rw [hμ'_eq, hiStar_gap, neg_zero]
  set Sub : Finset (Fin K) := Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ' i)
  by_cases hSub_empty : Sub = ∅
  · refine ⟨K, le_refl K, fun T _ => ?_⟩
    have hall0 : ∀ i : Fin K, gap hK0 μ' i = 0 := by
      intro i
      by_contra hne
      have hpos : 0 < gap hK0 μ' i := lt_of_le_of_ne (gap_nonneg hK0 μ' i) (Ne.symm hne)
      have hmem : i ∈ Sub := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
      rw [hSub_empty] at hmem; exact Finset.notMem_empty i hmem
    rw [← regret_hybrid_shift hK0 μ (maxMean hK0 μ), regret_eq_zero_of_all_gaps_zero _ hK0 μ' hall0, zero_div]
    rw [← hshift_c]; unfold asympConst
    have h0 : ∑ i ∈ Sub, (2 : ℝ) / gap hK0 μ' i = 0 := by rw [hSub_empty]; exact Finset.sum_empty
    change 0 ≤ (∑ i ∈ Sub, (2 : ℝ) / gap hK0 μ' i) + η
    linarith only [h0, hη]
  have hSub_ne : Sub.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSub_empty
  set Δmin : ℝ := Sub.inf' hSub_ne (gap hK0 μ')
  set Δmax : ℝ := Sub.sup' hSub_ne (gap hK0 μ')
  have hΔmin_pos : 0 < Δmin := by
    obtain ⟨i0, hi0, heq⟩ := Finset.exists_mem_eq_inf' hSub_ne (gap hK0 μ')
    rw [show Δmin = gap hK0 μ' i0 from heq]; exact (Finset.mem_filter.mp hi0).2
  have hΔmax_pos : 0 < Δmax := by
    obtain ⟨i0, hi0⟩ := hSub_ne
    exact lt_of_lt_of_le (Finset.mem_filter.mp hi0).2 (Finset.le_sup' (gap hK0 μ') hi0)
  set C : ℝ := asympConst hK0 μ'
  have hC_pos : 0 < C := by
    obtain ⟨i0, hi0⟩ := hSub_ne
    have hgi0 : 0 < gap hK0 μ' i0 := (Finset.mem_filter.mp hi0).2
    have hle := Finset.single_le_sum (s := Sub) (f := fun i => (2 : ℝ) / gap hK0 μ' i)
      (fun i hi => div_nonneg (by norm_num) (le_of_lt (Finset.mem_filter.mp hi).2)) hi0
    have hle' : (2 : ℝ) / gap hK0 μ' i0 ≤ C := hle
    exact lt_of_lt_of_le (div_pos (by norm_num) hgi0) hle'
  set lam : ℝ := min (1 / 8) (η / (32 * C))
  have hlam_pos : 0 < lam := lt_min (by norm_num) (by positivity)
  have hlam_le : lam ≤ 1 / 8 := min_le_left _ _
  have h1m2l_ge : (3 : ℝ) / 4 ≤ 1 - 2 * lam := by linarith only [hlam_le]
  have h1m2l_pos : 0 < 1 - 2 * lam := by linarith only [h1m2l_ge]
  have hlam_C : (1 / (1 - 2 * lam) ^ 2 - 1) * C ≤ η / 4 := by
    have hdiff : 1 / (1 - 2 * lam) ^ 2 - 1 ≤ 8 * lam := by
      have h1 : 1 / (1 - 2 * lam) ^ 2 - 1 = (4 * lam - 4 * lam ^ 2) / (1 - 2 * lam) ^ 2 := by
        field_simp [ne_of_gt h1m2l_pos]; ring
      rw [h1, div_le_iff₀ (pow_pos h1m2l_pos 2)]
      nlinarith only [hlam_pos, hlam_le, sq_nonneg lam]
    have h2 : 8 * lam * C ≤ η / 4 := by
      have hle : lam ≤ η / (32 * C) := min_le_right _ _
      have hm := (le_div_iff₀ (show 0 < 32 * C by positivity)).mp hle
      linarith only [hm]
    have := mul_le_mul_of_nonneg_right hdiff (le_of_lt hC_pos)
    linarith only [this, h2]
  set ε : ℝ := lam * Δmin
  have hε_pos : 0 < ε := mul_pos hlam_pos hΔmin_pos
  set Bconst : ℝ := ∑ i ∈ Sub, (gap hK0 μ' i + 2 / (lam ^ 2 * gap hK0 μ' i))
  obtain ⟨T1, hKT1, htail1⟩ := tail_neg_optLowerBound_eventually_small hK μ' iStar hiStar_opt hε_pos
    (show 0 < η * 0.69 / (4 * Δmax) by positivity)
  set Dcoef : ℝ := C / (1 - 2 * lam) ^ 2
  have hDcoef_pos : 0 < Dcoef := div_pos hC_pos (pow_pos h1m2l_pos 2)
  have hD_le : Dcoef ≤ C + η / 4 := by
    have heq : Dcoef - C = (1 / (1 - 2 * lam) ^ 2 - 1) * C := by simp only [Dcoef]; ring
    linarith only [heq, hlam_C]
  set Lreq : ℝ := max 9 (max (4 * (Bconst + 1) / η) ((80 * Dcoef / η) ^ 2))
  obtain ⟨T2, hT2_gt⟩ := exists_nat_gt (Real.exp Lreq)
  set T₀ : ℕ := max T1 T2
  refine ⟨T₀, le_trans hKT1 (le_max_left T1 T2), fun T hT => ?_⟩
  have hKT : K ≤ T := le_trans (le_trans hKT1 (le_max_left T1 T2)) hT
  have hT2_le : T2 ≤ T := le_trans (le_max_right T1 T2) hT
  have hT1_le : T1 ≤ T := le_trans (le_max_left T1 T2) hT
  have hlogT_ge : Lreq ≤ Real.log (T : ℝ) := by
    have h1 : Real.exp Lreq ≤ (T : ℝ) := le_trans (le_of_lt hT2_gt) (Nat.cast_le.mpr hT2_le)
    have h2 := Real.log_le_log (Real.exp_pos Lreq) h1
    rwa [Real.log_exp] at h2
  have hlogT_ge9 : 9 ≤ Real.log (T : ℝ) := le_trans (le_max_left _ _) hlogT_ge
  have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith only [hlogT_ge9]
  have hreg_bd : regret (hybridScore K T) hK0 μ' ≤
      (T : ℝ) * Δmax * (tapeMeasure K T μ').real {ω | ε < -optLowerBound K T (by omega) iStar ω} +
      gFun (psi * (T : ℝ)) * Dcoef + Bconst :=
    asymp_regret_finite_bound hK hKT μ' hμ'_eq iStar hSub_ne hlam_pos (by linarith only [hlam_le])
  rw [← regret_hybrid_shift hK0 μ (maxMean hK0 μ), ← hshift_c]
  have hp1 : (T : ℝ) * Δmax * (tapeMeasure K T μ').real {ω | ε < -optLowerBound K T (by omega) iStar ω} / Real.log (T : ℝ) ≤ η / 4 := by
    have htb := htail1 T hKT hT1_le
    have h1 : (T : ℝ) * Δmax * (tapeMeasure K T μ').real {ω | ε < -optLowerBound K T (by omega) iStar ω} ≤ η * 0.69 / 4 := by
      have hm := mul_le_mul_of_nonneg_left htb (le_of_lt hΔmax_pos)
      have hsimp : Δmax * (η * 0.69 / (4 * Δmax)) = η * 0.69 / 4 := by field_simp [ne_of_gt hΔmax_pos]
      have hrew : (T : ℝ) * Δmax * (tapeMeasure K T μ').real {ω | ε < -optLowerBound K T (by omega) iStar ω} =
        Δmax * ((T : ℝ) * (tapeMeasure K T μ').real {ω | ε < -optLowerBound K T (by omega) iStar ω}) := by ring
      linarith only [hm, hsimp, hrew]
    rw [div_le_iff₀ hlogT_pos]
    nlinarith only [h1, hlogT_ge9, hη]
  have hp2 : gFun (psi * (T : ℝ)) * Dcoef / Real.log (T : ℝ) ≤ C + η / 2 :=
    asymp_gFun_term_le (by omega) hDcoef_pos hη hD_le hlogT_ge9
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogT_ge)
  have hp3 : Bconst / Real.log (T : ℝ) ≤ η / 4 := by
    rw [div_le_iff₀ hlogT_pos]
    have hge : 4 * (Bconst + 1) / η ≤ Real.log (T : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogT_ge
    have hm := mul_le_mul_of_nonneg_left hge (show 0 ≤ η / 4 by positivity)
    have hsimp : η / 4 * (4 * (Bconst + 1) / η) = Bconst + 1 := by field_simp [ne_of_gt hη]
    linarith only [hm, hsimp]
  have hdiv := div_le_div_of_nonneg_right hreg_bd (le_of_lt hlogT_pos)
  rw [add_div, add_div] at hdiv
  linarith only [hdiv, hp1, hp2, hp3]

-- Step 6.2: Self-contained asymptotic lower bound (including ties among optimal arms).

private def DependsOnlyOnTraj {K T : ℕ} (S : ArmScore K T) (hK : 0 < K) (t : ℕ)
    (F : Tape K T → ENNReal) : Prop :=
  ∀ ω ω' : Tape K T,
    (∀ (a : Fin K) (r : Fin T), r.1 < counts S hK ω t a → ω (a, r) = ω' (a, r)) →
    F ω = F ω'

private lemma traj_agree_counts_action {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    {t : ℕ} {ω ω' : Tape K T}
    (hagree : ∀ (a : Fin K) (r : Fin T), r.1 < counts S hK ω t a → ω (a, r) = ω' (a, r)) :
    (∀ u ≤ t, counts S hK ω u = counts S hK ω' u) ∧
    (∀ u ≤ t, action S hK ω u = action S hK ω' u) ∧
    (∀ u < t, seqReward S hK ω u = seqReward S hK ω' u) := by
  have hmain : ∀ u ≤ t, counts S hK ω u = counts S hK ω' u ∧ action S hK ω u = action S hK ω' u := by
    intro u
    induction u with
    | zero =>
      intro _; refine ⟨rfl, ?_⟩; simp [action, chooseArm, hK]
    | succ u ih =>
      intro hu
      have ⟨hcu, hau⟩ := ih (by omega)
      have hcsucc : counts S hK ω (u + 1) = counts S hK ω' (u + 1) := by
        funext a; simp only [counts_succ, hcu, hau]
      refine ⟨hcsucc, ?_⟩
      unfold action chooseArm
      rw [hcsucc]
      split_ifs with huK
      · rfl
      · congr 1
        funext a
        have hobs : armObs ω a (counts S hK ω' (u + 1) a) = armObs ω' a (counts S hK ω' (u + 1) a) := by
          apply armObs_eq_of_eq_lt
          intro r hr
          apply hagree a r
          have hmono := counts_mono S hK ω hu a
          rw [← hcsucc] at hr; omega
        rw [hobs]
  refine ⟨fun u hu => (hmain u hu).1, fun u hu => (hmain u hu).2, ?_⟩
  intro u hu
  have ⟨hcu, hau⟩ := hmain u (by omega)
  simp only [seqReward, hcu, hau]
  split_ifs with hs
  · apply hagree (action S hK ω' u) ⟨counts S hK ω' u (action S hK ω' u), hs⟩
    change counts S hK ω' u (action S hK ω' u) < counts S hK ω t (action S hK ω' u)
    have hstep : counts S hK ω (u + 1) (action S hK ω' u) = counts S hK ω u (action S hK ω' u) + 1 := by
      rw [counts_succ, hau]; simp
    have hmono := counts_mono S hK ω (show u + 1 ≤ t by omega) (action S hK ω' u)
    rw [← hcu]; omega
  · rfl

private lemma lintegral_gaussianReal_change_of_measure (a b : ℝ)
    {φ : ℝ → ENNReal} (hφ : Measurable φ) :
    ∫⁻ x, φ x ∂(gaussianReal a 1) =
      ∫⁻ x, φ x * ENNReal.ofReal (Real.exp ((a - b) * (x - a) + (a - b) ^ 2 / 2)) ∂(gaussianReal b 1) := by
  have h1ne : (1 : NNReal) ≠ 0 := by norm_num
  rw [gaussianReal_of_var_ne_zero a h1ne, gaussianReal_of_var_ne_zero b h1ne]
  have hmeas_rhs : Measurable (fun x : ℝ => φ x * ENNReal.ofReal (Real.exp ((a - b) * (x - a) + (a - b) ^ 2 / 2))) :=
    hφ.mul (ENNReal.measurable_ofReal.comp
      (((measurable_const.mul (measurable_id.sub_const a)).add measurable_const).exp))
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF a 1) hφ,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF b 1) hmeas_rhs]
  refine lintegral_congr (fun x => ?_)
  have hpdf : gaussianPDF a 1 x =
      gaussianPDF b 1 x * ENNReal.ofReal (Real.exp ((a - b) * (x - a) + (a - b) ^ 2 / 2)) := by
    simp only [gaussianPDF_def, gaussianPDFReal_def, NNReal.coe_one]
    rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (le_of_lt (Real.exp_pos _)))]
    congr 1
    conv_rhs => rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  dsimp only [Pi.mul_apply]
  rw [hpdf]; ring

private lemma lintegral_tape_single_coord {K T : ℕ} (μ : Fin K → ℝ) (p₀ : Fin K × Fin T)
    {F : Tape K T → ENNReal} (hFm : Measurable F) :
    ∫⁻ ω, F ω ∂(tapeMeasure K T μ) =
      ∫⁻ ω, (∫⁻ x, F (Function.update ω p₀ x) ∂(gaussianReal (μ p₀.1) 1)) ∂(tapeMeasure K T μ) := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin K × Fin T => ℝ) (fun p => p = p₀)
  let ν₁ := Measure.pi (fun i : {p : Fin K × Fin T // p = p₀} => gaussianReal (μ i.1.1) 1)
  let ν₂ := Measure.pi (fun i : {p : Fin K × Fin T // ¬ p = p₀} => gaussianReal (μ i.1.1) 1)
  have hmp : MeasurePreserving e (tapeMeasure K T μ) (ν₁.prod ν₂) := by
    unfold tapeMeasure
    convert measurePreserving_piEquivPiSubtypeProd (fun p : Fin K × Fin T => gaussianReal (μ p.1) 1)
      (fun p => p = p₀) using 1
    simp only [ν₁, ν₂]; congr 1; congr 1; exact Subsingleton.elim _ _
  have hmp_symm : MeasurePreserving e.symm (ν₁.prod ν₂) (tapeMeasure K T μ) := hmp.symm
  let lift₂ : ({p : Fin K × Fin T // ¬ p = p₀} → ℝ) → Tape K T :=
    fun y p => if hp : p = p₀ then 0 else y ⟨p, hp⟩
  have hlift₂_meas : Measurable lift₂ := by
    rw [measurable_pi_iff]; intro p; dsimp only [lift₂]
    split_ifs with hp
    · exact measurable_const
    · exact measurable_pi_apply (⟨p, hp⟩ : {p : Fin K × Fin T // ¬ p = p₀})
  have hupd_meas : Measurable (fun p : Tape K T × ℝ => Function.update p.1 p₀ p.2) := by
    rw [measurable_pi_iff]; intro q
    by_cases hq : q = p₀
    · subst hq; simp only [Function.update_self]; exact measurable_snd
    · simp only [Function.update_of_ne hq]; exact (measurable_pi_apply q).comp measurable_fst
  have hG_meas : Measurable (fun ω : Tape K T => ∫⁻ x, F (Function.update ω p₀ x) ∂(gaussianReal (μ p₀.1) 1)) :=
    (hFm.comp hupd_meas).lintegral_prod_right'
  have hG_off : DependsOnlyOff p₀ (fun ω : Tape K T => ∫⁻ x, F (Function.update ω p₀ x) ∂(gaussianReal (μ p₀.1) 1)) := by
    intro ω ω' hoff
    refine lintegral_congr (fun x => ?_)
    congr 1; funext p
    by_cases hp : p = p₀
    · subst hp; simp
    · simp [hp, hoff p hp]
  have h1 : ∫⁻ ω, F ω ∂(tapeMeasure K T μ) =
      ∫⁻ y, (∫⁻ x, F (Function.update (lift₂ y) p₀ x) ∂(gaussianReal (μ p₀.1) 1)) ∂ν₂ := by
    have hm_esymm : Measurable (fun z : ({p : Fin K × Fin T // p = p₀} → ℝ) × ({p : Fin K × Fin T // ¬ p = p₀} → ℝ) =>
        F (e.symm z)) := hFm.comp e.symm.measurable
    rw [← hmp_symm.lintegral_comp hFm, lintegral_prod_symm _ hm_esymm.aemeasurable]
    refine lintegral_congr (fun y => ?_)
    have hcomp : (fun x : {p : Fin K × Fin T // p = p₀} → ℝ => F (e.symm (x, y))) =
        (fun x => F (Function.update (lift₂ y) p₀ (x ⟨p₀, rfl⟩))) := by
      funext x; congr 1; funext p
      by_cases hp : p = p₀
      · subst hp; simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
      · simp [e, lift₂, hp, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    rw [hcomp]
    have hfx_meas : Measurable (fun z : ℝ => F (Function.update (lift₂ y) p₀ z)) :=
      hFm.comp (hupd_meas.comp (measurable_const.prodMk measurable_id))
    exact lintegral_pi_subtype_singleton μ p₀ _ hfx_meas
  have h2 : ∫⁻ ω, (∫⁻ x, F (Function.update ω p₀ x) ∂(gaussianReal (μ p₀.1) 1)) ∂(tapeMeasure K T μ) =
      ∫⁻ y, (∫⁻ x, F (Function.update (lift₂ y) p₀ x) ∂(gaussianReal (μ p₀.1) 1)) ∂ν₂ := by
    rw [← hmp_symm.lintegral_comp hG_meas]
    have heq : (fun z : ({p : Fin K × Fin T // p = p₀} → ℝ) × ({p : Fin K × Fin T // ¬ p = p₀} → ℝ) =>
        ∫⁻ x, F (Function.update (e.symm z) p₀ x) ∂(gaussianReal (μ p₀.1) 1)) =
        (fun z => ∫⁻ x, F (Function.update (lift₂ z.2) p₀ x) ∂(gaussianReal (μ p₀.1) 1)) := by
      funext z; apply hG_off; intro p hp; simp [e, lift₂, hp, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    have hm_snd : Measurable (fun z : ({p : Fin K × Fin T // p = p₀} → ℝ) × ({p : Fin K × Fin T // ¬ p = p₀} → ℝ) =>
        ∫⁻ x, F (Function.update (lift₂ z.2) p₀ x) ∂(gaussianReal (μ p₀.1) 1)) :=
      (hG_meas.comp hlift₂_meas).comp measurable_snd
    rw [heq, lintegral_prod _ hm_snd.aemeasurable]
    dsimp only
    rw [lintegral_const, show ν₁ Set.univ = 1 from measure_univ, mul_one]
  rw [h1, h2]

noncomputable def stepLogLR {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ μ' : Fin K → ℝ) (i : Fin K) (ω : Tape K T) (u : ℕ) : ℝ :=
  if action S hK ω u = i then
    (μ i - μ' i) * (seqReward S hK ω u - μ i) + (μ i - μ' i) ^ 2 / 2
  else 0

noncomputable def logLR {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ μ' : Fin K → ℝ) (i : Fin K) (ω : Tape K T) (t : ℕ) : ℝ :=
  ∑ u ∈ Finset.range t, stepLogLR S hK μ μ' i ω u

private lemma measurable_stepLogLR {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ μ' : Fin K → ℝ) (i : Fin K) (u : ℕ) :
    Measurable (fun ω : Tape K T => stepLogLR S hK μ μ' i ω u) := by
  unfold stepLogLR
  exact Measurable.ite ((measurable_action S hK u) (measurableSet_singleton i))
    ((measurable_const.mul ((measurable_seqReward S hK u).sub_const _)).add measurable_const)
    measurable_const

private lemma measurable_logLR {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ μ' : Fin K → ℝ) (i : Fin K) (t : ℕ) :
    Measurable (fun ω : Tape K T => logLR S hK μ μ' i ω t) :=
  Finset.measurable_sum _ (fun u _ => measurable_stepLogLR S hK μ μ' i u)

private lemma lintegral_traj_change_of_measure {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ μ' : Fin K → ℝ) (i : Fin K) (hdiff : ∀ j : Fin K, j ≠ i → μ j = μ' j) :
    ∀ t ≤ T, ∀ {F : Tape K T → ENNReal}, Measurable F → DependsOnlyOnTraj S hK t F →
      ∫⁻ ω, F ω ∂(tapeMeasure K T μ) =
        ∫⁻ ω, F ω * ENNReal.ofReal (Real.exp (logLR S hK μ μ' i ω t)) ∂(tapeMeasure K T μ') := by
  intro t
  induction t with
  | zero =>
    intro _ F _ hFtraj
    have hconst : ∀ ω : Tape K T, F ω = F 0 := fun ω => hFtraj ω 0 (fun a r hr => by simp [counts_zero] at hr)
    simp_rw [hconst, logLR, Finset.range_zero, Finset.sum_empty, Real.exp_zero, ENNReal.ofReal_one, mul_one]
    rw [lintegral_const, lintegral_const, show tapeMeasure K T μ Set.univ = 1 from measure_univ,
      show tapeMeasure K T μ' Set.univ = 1 from measure_univ]
  | succ t iht =>
    intro htT F hFm hFtraj
    classical
    let Pset : (Fin K × Fin T) → Set (Tape K T) := fun p =>
      {ω | action S hK ω t = p.1 ∧ counts S hK ω t p.1 = p.2.1}
    have hPset_meas : ∀ p : Fin K × Fin T, MeasurableSet (Pset p) := fun p =>
      ((measurable_action S hK t) (measurableSet_singleton p.1)).inter
        ((measurable_counts_apply S hK t p.1) (measurableSet_singleton p.2.1))
    have hpart : ∀ (ω : Tape K T) (f : Tape K T → ENNReal),
        f ω = ∑ p : Fin K × Fin T, (Pset p).indicator f ω := by
      intro ω f
      have hcnt : counts S hK ω t (action S hK ω t) < T :=
        lt_of_le_of_lt (counts_le_t S hK ω t _) (by omega)
      let p₀ : Fin K × Fin T := (action S hK ω t, ⟨counts S hK ω t (action S hK ω t), hcnt⟩)
      rw [Finset.sum_eq_single p₀]
      · simp [Pset, p₀]
      · intro p _ hne
        have hnot : ω ∉ Pset p := by
          intro hp; apply hne
          exact Prod.ext hp.1.symm (Fin.ext (by dsimp only [p₀]; rw [hp.1]; exact hp.2.symm))
        simp [Set.indicator_of_notMem hnot]
      · intro h; exact absurd (Finset.mem_univ p₀) h
    have hm_exp : Measurable (fun ω : Tape K T => ENNReal.ofReal (Real.exp (logLR S hK μ μ' i ω (t + 1)))) :=
      ENNReal.measurable_ofReal.comp ((measurable_logLR S hK μ μ' i (t + 1)).exp)
    rw [lintegral_congr (fun ω => hpart ω F),
      lintegral_congr (fun ω => hpart ω (fun ω => F ω * ENNReal.ofReal (Real.exp (logLR S hK μ μ' i ω (t + 1))))),
      lintegral_finset_sum _ (fun p _ => hFm.indicator (hPset_meas p)),
      lintegral_finset_sum _ (fun p _ => (hFm.mul hm_exp).indicator (hPset_meas p))]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hupd_meas : Measurable (fun q : Tape K T × ℝ => Function.update q.1 p q.2) := by
      rw [measurable_pi_iff]; intro q
      by_cases hq : q = p
      · subst hq; simp only [Function.update_self]; exact measurable_snd
      · simp only [Function.update_of_ne hq]; exact (measurable_pi_apply q).comp measurable_fst
    let G : Tape K T → ENNReal := fun ω =>
      ∫⁻ x, (Pset p).indicator F (Function.update ω p x) ∂(gaussianReal (μ p.1) 1)
    have hG_meas : Measurable G :=
      ((hFm.indicator (hPset_meas p)).comp hupd_meas).lintegral_prod_right'
    have hG_traj : DependsOnlyOnTraj S hK t G := by
      intro ω ω' hagree
      have ⟨hc, ha, _⟩ := traj_agree_counts_action S hK hagree
      refine lintegral_congr (fun x => ?_)
      have hiff : Function.update ω p x ∈ Pset p ↔ Function.update ω' p x ∈ Pset p := by
        have hloc : ∀ (ω₁ : Tape K T), Function.update ω₁ p x ∈ Pset p ↔ ω₁ ∈ Pset p := by
          intro ω₁
          constructor
          · intro hp
            have ⟨hc1, ha1, _⟩ := locality_of_counts_le S hK p
              (ω := Function.update ω₁ p x) (ω' := ω₁) (fun q hq => Function.update_of_ne hq _ _)
              (le_of_eq hp.2)
            exact ⟨(ha1 t (le_refl t)) ▸ hp.1, (hc1 t (le_refl t)) ▸ hp.2⟩
          · intro hp
            have ⟨hc1, ha1, _⟩ := locality_of_counts_le S hK p
              (ω := ω₁) (ω' := Function.update ω₁ p x) (fun q hq => (Function.update_of_ne hq _ _).symm)
              (le_of_eq hp.2)
            exact ⟨(ha1 t (le_refl t)) ▸ hp.1, (hc1 t (le_refl t)) ▸ hp.2⟩
        rw [hloc, hloc]
        simp only [Pset, Set.mem_setOf_eq, hc t (le_refl t), ha t (le_refl t)]
      by_cases hp : Function.update ω p x ∈ Pset p
      · have hp' : Function.update ω' p x ∈ Pset p := hiff.mp hp
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp']
        apply hFtraj
        intro a r hr
        have hloc1 := locality_of_counts_le S hK p
          (ω := Function.update ω p x) (ω' := ω) (fun q hq => Function.update_of_ne hq _ _) (le_of_eq hp.2)
        have hct_eq : counts S hK (Function.update ω p x) t = counts S hK ω t := hloc1.1 t (le_refl t)
        have hat_eq : action S hK (Function.update ω p x) t = p.1 := hp.1
        rw [counts_succ, hat_eq, hct_eq] at hr
        by_cases hqr : (a, r) = p
        · rw [hqr]; simp
        · rw [Function.update_of_ne hqr, Function.update_of_ne hqr]
          apply hagree a r
          by_cases hap : p.1 = a
          · subst hap
            rw [if_pos rfl] at hr
            have hne_r : r.1 ≠ p.2.1 := fun heq => hqr (Prod.ext rfl (Fin.ext heq))
            have hcp : counts S hK ω t p.1 = p.2.1 := hct_eq ▸ hp.2
            omega
          · rw [if_neg hap, add_zero] at hr; exact hr
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (fun h => hp (hiff.mpr h))]
    rw [lintegral_tape_single_coord μ p (hFm.indicator (hPset_meas p))]
    change ∫⁻ ω, G ω ∂(tapeMeasure K T μ) = _
    rw [iht (by omega) hG_meas hG_traj]
    rw [lintegral_tape_single_coord μ' p ((hFm.mul hm_exp).indicator (hPset_meas p))]
    refine lintegral_congr (fun ω => ?_)
    have hfx_meas : Measurable (fun x : ℝ => (Pset p).indicator F (Function.update ω p x)) :=
      (hFm.indicator (hPset_meas p)).comp (hupd_meas.comp (measurable_const.prodMk measurable_id))
    have h1d : G ω = ∫⁻ x, (Pset p).indicator F (Function.update ω p x) *
        ENNReal.ofReal (Real.exp (if p.1 = i then (μ i - μ' i) * (x - μ i) + (μ i - μ' i) ^ 2 / 2 else 0))
        ∂(gaussianReal (μ' p.1) 1) := by
      dsimp only [G]
      by_cases hpi : p.1 = i
      · simp_rw [if_pos hpi]; rw [hpi]
        exact lintegral_gaussianReal_change_of_measure (μ i) (μ' i) hfx_meas
      · simp_rw [if_neg hpi, Real.exp_zero, ENNReal.ofReal_one, mul_one]
        rw [hdiff p.1 hpi]
    have hstep_meas : Measurable (fun x : ℝ =>
        (Pset p).indicator F (Function.update ω p x) *
          ENNReal.ofReal (Real.exp (if p.1 = i then (μ i - μ' i) * (x - μ i) + (μ i - μ' i) ^ 2 / 2 else 0))) := by
      by_cases hpi : p.1 = i
      · simp_rw [if_pos hpi]
        exact hfx_meas.mul (ENNReal.measurable_ofReal.comp
          (((measurable_const.mul (measurable_id.sub_const _)).add measurable_const).exp))
      · simp_rw [if_neg hpi]; exact hfx_meas.mul measurable_const
    rw [h1d, ← lintegral_mul_const _ hstep_meas]
    refine lintegral_congr (fun x => ?_)
    by_cases hmem : Function.update ω p x ∈ Pset p
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      have hloc := locality_of_counts_le S hK p
        (ω := Function.update ω p x) (ω' := ω) (fun q hq => Function.update_of_ne hq _ _) (le_of_eq hmem.2)
      have hlogt : logLR S hK μ μ' i (Function.update ω p x) t = logLR S hK μ μ' i ω t := by
        unfold logLR stepLogLR
        refine Finset.sum_congr rfl (fun u hu => ?_)
        have hut : u < t := Finset.mem_range.mp hu
        rw [hloc.2.1 u (le_of_lt hut), hloc.2.2 u hut]
      have hstept : stepLogLR S hK μ μ' i (Function.update ω p x) t =
          if p.1 = i then (μ i - μ' i) * (x - μ i) + (μ i - μ' i) ^ 2 / 2 else 0 := by
        unfold stepLogLR
        rw [hmem.1]
        split_ifs with hpi
        · subst hpi
          have hrew : seqReward S hK (Function.update ω p x) t = x := by
            unfold seqReward; dsimp only; rw [hmem.1, hmem.2]; simp [p.2.2]
          rw [hrew]
        · rfl
      have hlogsucc : logLR S hK μ μ' i (Function.update ω p x) (t + 1) =
          logLR S hK μ μ' i ω t + stepLogLR S hK μ μ' i (Function.update ω p x) t := by
        show ∑ u ∈ Finset.range (t + 1), stepLogLR S hK μ μ' i (Function.update ω p x) u =
          logLR S hK μ μ' i ω t + stepLogLR S hK μ μ' i (Function.update ω p x) t
        rw [Finset.sum_range_succ]
        exact congrArg (· + _) hlogt
      rw [hlogsucc, hstept, Real.exp_add, ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
      ring
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, zero_mul, zero_mul]

private lemma integrable_coord_sub {K T : ℕ} (μ : Fin K → ℝ) (p : Fin K × Fin T) :
    Integrable (fun ω : Tape K T => ω p - μ p.1) (tapeMeasure K T μ) := by
  have hmeas : Measurable (fun ω : Tape K T => ω p - μ p.1) := (measurable_pi_apply p).sub_const _
  have hfin : HasFiniteIntegral (fun ω : Tape K T => ω p - μ p.1) (tapeMeasure K T μ) := by
    unfold HasFiniteIntegral
    have hpt : ∀ ω : Tape K T, ‖ω p - μ p.1‖ₑ ≤ ENNReal.ofReal (Real.exp (ω p - μ p.1)) + ENNReal.ofReal (Real.exp (-(ω p - μ p.1))) := by
      intro ω
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_add (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))]
      apply ENNReal.ofReal_le_ofReal
      have h1 := Real.add_one_le_exp (ω p - μ p.1)
      have h2 := Real.add_one_le_exp (-(ω p - μ p.1))
      rw [abs_le]; constructor <;> linarith [Real.exp_pos (ω p - μ p.1), Real.exp_pos (-(ω p - μ p.1))]
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    have hm1 : Measurable (fun ω : Tape K T => ENNReal.ofReal (Real.exp (ω p - μ p.1))) :=
      ENNReal.measurable_ofReal.comp hmeas.exp
    rw [lintegral_add_left hm1]
    have hlt_lam : ∀ c : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (c * (ω p - μ p.1))) ∂(tapeMeasure K T μ) < ⊤ := by
      intro c
      let h1d : ℝ → ENNReal := fun x => ENNReal.ofReal (Real.exp (c * (x - μ p.1) - c ^ 2 / 2))
      have hh1d : Measurable h1d :=
        ENNReal.measurable_ofReal.comp (((measurable_const.mul (measurable_id.sub_const _)).sub measurable_const).exp)
      have hmw : Measurable (fun ω : Tape K T => (1 : ENNReal) * h1d (ω p)) :=
        measurable_const.mul (hh1d.comp (measurable_pi_apply p))
      have heq : (fun ω : Tape K T => ENNReal.ofReal (Real.exp (c * (ω p - μ p.1)))) =
          (fun ω => ((1 : ENNReal) * h1d (ω p)) * ENNReal.ofReal (Real.exp (c ^ 2 / 2))) := by
        funext ω; simp only [h1d, one_mul]
        rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), ← Real.exp_add]; congr 2; ring
      rw [heq, lintegral_mul_const _ hmw,
        lintegral_tape_dependsOnlyOff_mul μ p measurable_const (fun _ _ _ => rfl) hh1d,
        lintegral_const, show tapeMeasure K T μ Set.univ = 1 from measure_univ]
      change (1 * 1) * (∫⁻ x, ENNReal.ofReal (Real.exp (c * (x - μ p.1) - c ^ 2 / 2)) ∂(gaussianReal (μ p.1) 1)) *
        ENNReal.ofReal (Real.exp (c ^ 2 / 2)) < ⊤
      rw [lintegral_exp_centered_gaussian (μ p.1) c]
      simp
    have hlt1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (ω p - μ p.1)) ∂(tapeMeasure K T μ) < ⊤ := by
      simpa [one_mul] using hlt_lam 1
    have hlt2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (-(ω p - μ p.1))) ∂(tapeMeasure K T μ) < ⊤ := by
      simpa [neg_one_mul] using hlt_lam (-1)
    exact ENNReal.add_lt_top.mpr ⟨hlt1, hlt2⟩
  exact ⟨hmeas.aestronglyMeasurable, hfin⟩

private lemma integral_tape_indicator_mul_centered {K T : ℕ} (μ : Fin K → ℝ) (p : Fin K × Fin T)
    {A : Set (Tape K T)} (hAm : MeasurableSet A) (hAoff : DependsOnlyOff p (A.indicator (1 : Tape K T → ENNReal))) :
    ∫ ω, A.indicator (fun ω => ω p - μ p.1) ω ∂(tapeMeasure K T μ) = 0 := by
  have hint : Integrable (A.indicator (fun ω : Tape K T => ω p - μ p.1)) (tapeMeasure K T μ) :=
    (integrable_coord_sub μ p).indicator hAm
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]
  have hAmeas : Measurable (A.indicator (1 : Tape K T → ENNReal)) := measurable_const.indicator hAm
  have hpos : ∫⁻ ω, ENNReal.ofReal (A.indicator (fun ω => ω p - μ p.1) ω) ∂(tapeMeasure K T μ) =
      tapeMeasure K T μ A * ∫⁻ x, ENNReal.ofReal (x - μ p.1) ∂(gaussianReal (μ p.1) 1) := by
    let hp1d : ℝ → ENNReal := fun x => ENNReal.ofReal (x - μ p.1)
    have hhp1d : Measurable hp1d := ENNReal.measurable_ofReal.comp (measurable_id.sub_const _)
    have heq : (fun ω : Tape K T => ENNReal.ofReal (A.indicator (fun ω => ω p - μ p.1) ω)) =
        (fun ω => A.indicator (1 : Tape K T → ENNReal) ω * hp1d (ω p)) := by
      funext ω; by_cases h : ω ∈ A <;> simp [Set.indicator, hp1d, h]
    rw [heq, lintegral_tape_dependsOnlyOff_mul μ p hAmeas hAoff hhp1d,
      lintegral_indicator_one hAm]
  have hneg : ∫⁻ ω, ENNReal.ofReal (-(A.indicator (fun ω => ω p - μ p.1) ω)) ∂(tapeMeasure K T μ) =
      tapeMeasure K T μ A * ∫⁻ x, ENNReal.ofReal (-(x - μ p.1)) ∂(gaussianReal (μ p.1) 1) := by
    let hn1d : ℝ → ENNReal := fun x => ENNReal.ofReal (-(x - μ p.1))
    have hhn1d : Measurable hn1d := ENNReal.measurable_ofReal.comp (measurable_id.sub_const _).neg
    have heq : (fun ω : Tape K T => ENNReal.ofReal (-(A.indicator (fun ω => ω p - μ p.1) ω))) =
        (fun ω => A.indicator (1 : Tape K T → ENNReal) ω * hn1d (ω p)) := by
      funext ω; by_cases h : ω ∈ A <;> simp [Set.indicator, hn1d, h]
    rw [heq, lintegral_tape_dependsOnlyOff_mul μ p hAmeas hAoff hhn1d,
      lintegral_indicator_one hAm]
  have h1d_eq : (∫⁻ x, ENNReal.ofReal (x - μ p.1) ∂(gaussianReal (μ p.1) 1)).toReal =
      (∫⁻ x, ENNReal.ofReal (-(x - μ p.1)) ∂(gaussianReal (μ p.1) 1)).toReal := by
    have hid : Integrable (fun x : ℝ => x) (gaussianReal (μ p.1) 1) := (memLp_id_gaussianReal 1).integrable le_rfl
    have hint1 : Integrable (fun x : ℝ => x - μ p.1) (gaussianReal (μ p.1) 1) := hid.sub (integrable_const _)
    have h0 : ∫ x : ℝ, (x - μ p.1) ∂(gaussianReal (μ p.1) 1) = 0 := by
      rw [integral_sub hid (integrable_const _),
        show (∫ x : ℝ, x ∂(gaussianReal (μ p.1) 1)) = μ p.1 from integral_id_gaussianReal, integral_const]
      simp
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint1] at h0
    linarith
  rw [hpos, hneg, ENNReal.toReal_mul, ENNReal.toReal_mul, h1d_eq, sub_self]

private lemma integrable_logLR {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ μ' : Fin K → ℝ) (i : Fin K) :
    Integrable (fun ω : Tape K T => logLR S hK μ μ' i ω T) (tapeMeasure K T μ) := by
  unfold logLR
  refine integrable_finset_sum _ (fun u hu => ?_)
  have huT : u < T := Finset.mem_range.mp hu
  let Pset : Fin T → Set (Tape K T) := fun r =>
    {ω | action S hK ω u = i ∧ counts S hK ω u i = r.1}
  have hPset_m : ∀ r : Fin T, MeasurableSet (Pset r) := fun r =>
    ((measurable_action S hK u) (measurableSet_singleton i)).inter
      ((measurable_counts_apply S hK u i) (measurableSet_singleton r.1))
  have heq : (fun ω : Tape K T => stepLogLR S hK μ μ' i ω u) =
      (fun ω => ∑ r : Fin T, (Pset r).indicator (fun ω => (μ i - μ' i) * (ω (i, r) - μ i) + (μ i - μ' i) ^ 2 / 2) ω) := by
    funext ω
    by_cases hact : action S hK ω u = i
    · have hcnt : counts S hK ω u i < T := lt_of_le_of_lt (counts_le_t S hK ω u i) huT
      let r₀ : Fin T := ⟨counts S hK ω u i, hcnt⟩
      rw [Finset.sum_eq_single r₀]
      · have hmem : ω ∈ Pset r₀ := ⟨hact, rfl⟩
        rw [Set.indicator_of_mem hmem]
        unfold stepLogLR; rw [if_pos hact]
        have hrew : seqReward S hK ω u = ω (i, r₀) := by
          unfold seqReward; dsimp only; rw [hact]; simp [r₀, hcnt]
        rw [hrew]
      · intro r _ hne
        have hnot : ω ∉ Pset r := fun hp => hne (Fin.ext hp.2.symm)
        simp [Set.indicator_of_notMem hnot]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    · unfold stepLogLR; rw [if_neg hact]
      symm
      refine Finset.sum_eq_zero (fun r _ => ?_)
      have hnot : ω ∉ Pset r := fun hp => hact hp.1
      simp [Set.indicator_of_notMem hnot]
  rw [heq]
  refine integrable_finset_sum _ (fun r _ => ?_)
  exact (((integrable_coord_sub μ (i, r)).const_mul _).add (integrable_const _)).indicator (hPset_m r)

private lemma exact_bandit_kl_identity {K T : ℕ} (S : ArmScore K T) (hK : 0 < K)
    (μ μ' : Fin K → ℝ) (i : Fin K) :
    ∫ ω, logLR S hK μ μ' i ω T ∂(tapeMeasure K T μ) =
      ((μ i - μ' i) ^ 2 / 2) * ∫ ω, (counts S hK ω T i : ℝ) ∂(tapeMeasure K T μ) := by
  have hint_step : ∀ u ∈ Finset.range T, Integrable (fun ω : Tape K T => stepLogLR S hK μ μ' i ω u) (tapeMeasure K T μ) := by
    intro u hu
    have huT : u < T := Finset.mem_range.mp hu
    let Pset : Fin T → Set (Tape K T) := fun r => {ω | action S hK ω u = i ∧ counts S hK ω u i = r.1}
    have hPset_m : ∀ r : Fin T, MeasurableSet (Pset r) := fun r =>
      ((measurable_action S hK u) (measurableSet_singleton i)).inter
        ((measurable_counts_apply S hK u i) (measurableSet_singleton r.1))
    have heq : (fun ω : Tape K T => stepLogLR S hK μ μ' i ω u) =
        (fun ω => ∑ r : Fin T, (Pset r).indicator (fun ω => (μ i - μ' i) * (ω (i, r) - μ i) + (μ i - μ' i) ^ 2 / 2) ω) := by
      funext ω
      by_cases hact : action S hK ω u = i
      · have hcnt : counts S hK ω u i < T := lt_of_le_of_lt (counts_le_t S hK ω u i) huT
        let r₀ : Fin T := ⟨counts S hK ω u i, hcnt⟩
        rw [Finset.sum_eq_single r₀]
        · rw [Set.indicator_of_mem (show ω ∈ Pset r₀ from ⟨hact, rfl⟩)]
          unfold stepLogLR; rw [if_pos hact]
          have hrew : seqReward S hK ω u = ω (i, r₀) := by
            unfold seqReward; dsimp only; rw [hact]; simp [r₀, hcnt]
          rw [hrew]
        · intro r _ hne; exact Set.indicator_of_notMem (fun hp => hne (Fin.ext hp.2.symm)) _
        · intro h; exact absurd (Finset.mem_univ r₀) h
      · unfold stepLogLR; rw [if_neg hact]; symm
        exact Finset.sum_eq_zero (fun r _ => Set.indicator_of_notMem (fun hp => hact hp.1) _)
    rw [heq]
    exact integrable_finset_sum _ (fun r _ => (((integrable_coord_sub μ (i, r)).const_mul _).add (integrable_const _)).indicator (hPset_m r))
  have hstep_int : ∀ u ∈ Finset.range T,
      ∫ ω, stepLogLR S hK μ μ' i ω u ∂(tapeMeasure K T μ) =
        ((μ i - μ' i) ^ 2 / 2) * ∫ ω, (if action S hK ω u = i then (1 : ℝ) else 0) ∂(tapeMeasure K T μ) := by
    intro u hu
    have huT : u < T := Finset.mem_range.mp hu
    let Pset : Fin T → Set (Tape K T) := fun r => {ω | action S hK ω u = i ∧ counts S hK ω u i = r.1}
    have hPset_m : ∀ r : Fin T, MeasurableSet (Pset r) := fun r =>
      ((measurable_action S hK u) (measurableSet_singleton i)).inter
        ((measurable_counts_apply S hK u i) (measurableSet_singleton r.1))
    have hPset_off : ∀ r : Fin T, DependsOnlyOff (i, r) ((Pset r).indicator (1 : Tape K T → ENNReal)) := by
      intro r ω ω' hoff
      have hiff : ω ∈ Pset r ↔ ω' ∈ Pset r := by
        constructor
        · intro hp
          have ⟨hc, ha, _⟩ := locality_of_counts_le S hK (i, r) hoff (le_of_eq hp.2)
          exact ⟨(ha u (le_refl u)) ▸ hp.1, (hc u (le_refl u)) ▸ hp.2⟩
        · intro hp
          have ⟨hc, ha, _⟩ := locality_of_counts_le S hK (i, r) (fun q hq => (hoff q hq).symm) (le_of_eq hp.2)
          exact ⟨(ha u (le_refl u)) ▸ hp.1, (hc u (le_refl u)) ▸ hp.2⟩
      by_cases h : ω ∈ Pset r
      · simp [Set.indicator, h, hiff.mp h]
      · have h' : ω' ∉ Pset r := fun h' => h (hiff.mpr h')
        simp [Set.indicator, h, h']
    have heq1 : (fun ω : Tape K T => stepLogLR S hK μ μ' i ω u) =
        (fun ω => ∑ r : Fin T, ((μ i - μ' i) * (Pset r).indicator (fun ω => ω (i, r) - μ i) ω +
          (Pset r).indicator (fun _ => (μ i - μ' i) ^ 2 / 2) ω)) := by
      funext ω
      by_cases hact : action S hK ω u = i
      · have hcnt : counts S hK ω u i < T := lt_of_le_of_lt (counts_le_t S hK ω u i) huT
        let r₀ : Fin T := ⟨counts S hK ω u i, hcnt⟩
        rw [Finset.sum_eq_single r₀]
        · have hmem : ω ∈ Pset r₀ := ⟨hact, rfl⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
          unfold stepLogLR; rw [if_pos hact]
          have hrew : seqReward S hK ω u = ω (i, r₀) := by
            unfold seqReward; dsimp only; rw [hact]; simp [r₀, hcnt]
          rw [hrew]
        · intro r _ hne
          have hnot : ω ∉ Pset r := fun hp => hne (Fin.ext hp.2.symm)
          simp [Set.indicator_of_notMem hnot]
        · intro h; exact absurd (Finset.mem_univ r₀) h
      · unfold stepLogLR; rw [if_neg hact]; symm
        refine Finset.sum_eq_zero (fun r _ => ?_)
        have hnot : ω ∉ Pset r := fun hp => hact hp.1
        simp [Set.indicator_of_notMem hnot]
    have heq2 : (fun ω : Tape K T => ∑ r : Fin T, (Pset r).indicator (fun _ => (μ i - μ' i) ^ 2 / 2) ω) =
        (fun ω => ((μ i - μ' i) ^ 2 / 2) * (if action S hK ω u = i then (1 : ℝ) else 0)) := by
      funext ω
      by_cases hact : action S hK ω u = i
      · have hcnt : counts S hK ω u i < T := lt_of_le_of_lt (counts_le_t S hK ω u i) huT
        let r₀ : Fin T := ⟨counts S hK ω u i, hcnt⟩
        rw [if_pos hact, mul_one, Finset.sum_eq_single r₀]
        · exact Set.indicator_of_mem (show ω ∈ Pset r₀ from ⟨hact, rfl⟩) _
        · intro r _ hne; exact Set.indicator_of_notMem (fun hp => hne (Fin.ext hp.2.symm)) _
        · intro h; exact absurd (Finset.mem_univ r₀) h
      · rw [if_neg hact, mul_zero]
        exact Finset.sum_eq_zero (fun r _ => Set.indicator_of_notMem (fun hp => hact hp.1) _)
    have hint_r : ∀ r : Fin T, Integrable (fun ω : Tape K T =>
        (μ i - μ' i) * (Pset r).indicator (fun ω => ω (i, r) - μ i) ω +
        (Pset r).indicator (fun _ => (μ i - μ' i) ^ 2 / 2) ω) (tapeMeasure K T μ) := fun r =>
      (((integrable_coord_sub μ (i, r)).indicator (hPset_m r)).const_mul _).add ((integrable_const _).indicator (hPset_m r))
    rw [heq1, integral_finset_sum _ (fun r _ => hint_r r)]
    have hterm_eq : ∀ r : Fin T,
        ∫ ω, ((μ i - μ' i) * (Pset r).indicator (fun ω => ω (i, r) - μ i) ω +
          (Pset r).indicator (fun _ => (μ i - μ' i) ^ 2 / 2) ω) ∂(tapeMeasure K T μ) =
        ∫ ω, (Pset r).indicator (fun _ => (μ i - μ' i) ^ 2 / 2) ω ∂(tapeMeasure K T μ) := by
      intro r
      rw [integral_add (((integrable_coord_sub μ (i, r)).indicator (hPset_m r)).const_mul _)
        ((integrable_const _).indicator (hPset_m r)),
        integral_const_mul, integral_tape_indicator_mul_centered μ (i, r) (hPset_m r) (hPset_off r),
        mul_zero, zero_add]
    simp_rw [hterm_eq]
    rw [← integral_finset_sum _ (fun r _ => (integrable_const _).indicator (hPset_m r)), heq2, integral_const_mul]
  unfold logLR
  rw [integral_finset_sum _ hint_step, Finset.sum_congr rfl (fun u hu => hstep_int u hu)]
  have hind_int : ∀ u ∈ Finset.range T,
      Integrable (fun ω : Tape K T => if action S hK ω u = i then (1 : ℝ) else 0) (tapeMeasure K T μ) := fun u _ =>
    Integrable.of_bound (Measurable.aestronglyMeasurable
      (Measurable.ite ((measurable_action S hK u) (measurableSet_singleton i)) measurable_const measurable_const))
      1 (Filter.Eventually.of_forall (fun ω => by split_ifs <;> norm_num))
  rw [← Finset.mul_sum, ← integral_finset_sum _ hind_int]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall (fun ω => ?_))
  dsimp only
  rw [counts_eq_sum_indicator, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun u _ => by rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero])

private lemma binary_kl_lower_bound {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    (1 - p) * Real.log (1 / (1 - q)) - Real.log 2 ≤
      p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hlog2_ent : -(p * Real.log p + (1 - p) * Real.log (1 - p)) ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * p) by positivity)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * (1 - p)) by positivity)
    rw [Real.log_div (by norm_num) (ne_of_gt (by positivity)), Real.log_one, zero_sub,
      Real.log_mul (by norm_num) (ne_of_gt hp0)] at h1
    rw [Real.log_div (by norm_num) (ne_of_gt (by positivity)), Real.log_one, zero_sub,
      Real.log_mul (by norm_num) (ne_of_gt h1p)] at h2
    have hm1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hp0)
    have hm2 := mul_le_mul_of_nonneg_left h2 (le_of_lt h1p)
    have hc1 : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp [ne_of_gt hp0]
    have hc2 : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by field_simp [ne_of_gt h1p]
    linarith only [hm1, hm2, hc1, hc2]
  have hq_log : Real.log q ≤ 0 := Real.log_nonpos (le_of_lt hq0) (le_of_lt hq1)
  have hpq_nn : 0 ≤ -(p * Real.log q) := by nlinarith only [hp0, hq_log]
  rw [Real.log_div (ne_of_gt hp0) (ne_of_gt hq0),
    Real.log_div (ne_of_gt h1p) (ne_of_gt h1q),
    Real.log_div (by norm_num) (ne_of_gt h1q), Real.log_one, zero_sub]
  linarith only [hlog2_ent, hpq_nn]

private lemma kl_data_processing_counts {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (S : ArmScore K T) (μ μ' : Fin K → ℝ) (i : Fin K)
    (hdiff : ∀ j : Fin K, j ≠ i → μ j = μ' j) :
    let hK0 : 0 < K := by omega
    let p : ℝ := (∫ ω, (counts S hK0 ω T i : ℝ) ∂(tapeMeasure K T μ)) / (T : ℝ)
    let q : ℝ := (∫ ω, (counts S hK0 ω T i : ℝ) ∂(tapeMeasure K T μ')) / (T : ℝ)
    0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧
    (1 - p) * Real.log (1 / (1 - q)) - Real.log 2 ≤
      ((μ i - μ' i) ^ 2 / 2) * ∫ ω, (counts S hK0 ω T i : ℝ) ∂(tapeMeasure K T μ) := by
  intro hK0 p q
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  let Z : Tape K T → ℝ := fun ω => (counts S hK0 ω T i : ℝ) / (T : ℝ)
  have hZ_bounds : ∀ ω : Tape K T, 1 / (T : ℝ) ≤ Z ω ∧ Z ω ≤ 1 - 1 / (T : ℝ) := by
    intro ω
    have h1 : (1 : ℝ) ≤ (counts S hK0 ω T i : ℝ) := by exact_mod_cast counts_pos_of_ge S hK0 ω hT i
    have h2 : (counts S hK0 ω T i : ℝ) ≤ (T : ℝ) - 1 := by
      have := counts_le_sub_one S hK ω hT i
      have hcast : ((counts S hK0 ω T i + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show counts S hK0 ω T i + 1 ≤ T by omega)
      push_cast at hcast; linarith
    constructor
    · exact div_le_div_of_nonneg_right h1 (le_of_lt hTpos)
    · calc (counts S hK0 ω T i : ℝ) / (T : ℝ) ≤ ((T : ℝ) - 1) / (T : ℝ) := div_le_div_of_nonneg_right h2 (le_of_lt hTpos)
        _ = 1 - 1 / (T : ℝ) := by field_simp [ne_of_gt hTpos]
  have hZ_nn : ∀ ω : Tape K T, 0 ≤ Z ω := fun ω => le_trans (by positivity) (hZ_bounds ω).1
  have h1Z_nn : ∀ ω : Tape K T, 0 ≤ 1 - Z ω := fun ω => by
    have h1 := (hZ_bounds ω).2
    have h2 : (0 : ℝ) < 1 / (T : ℝ) := by positivity
    linarith
  have hZ_int : ∀ ν : Fin K → ℝ, Integrable Z (tapeMeasure K T ν) := fun ν =>
    (integrable_counts_real S hK0 ν T i).div_const _
  have hp_eq : p = ∫ ω, Z ω ∂(tapeMeasure K T μ) := by simp only [p, Z, integral_div]
  have hq_eq : q = ∫ ω, Z ω ∂(tapeMeasure K T μ') := by simp only [q, Z, integral_div]
  have hp_pos : 0 < p := by
    rw [hp_eq]
    have h := integral_mono (integrable_const (1 / (T : ℝ))) (hZ_int μ) (fun ω => (hZ_bounds ω).1)
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h
    exact lt_of_lt_of_le (by positivity) h
  have hp_lt1 : p < 1 := by
    rw [hp_eq]
    have h := integral_mono (hZ_int μ) (integrable_const (1 - 1 / (T : ℝ))) (fun ω => (hZ_bounds ω).2)
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h
    have : 0 < 1 / (T : ℝ) := by positivity
    linarith
  have hq_pos : 0 < q := by
    rw [hq_eq]
    have h := integral_mono (integrable_const (1 / (T : ℝ))) (hZ_int μ') (fun ω => (hZ_bounds ω).1)
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h
    exact lt_of_lt_of_le (by positivity) h
  have hq_lt1 : q < 1 := by
    rw [hq_eq]
    have h := integral_mono (hZ_int μ') (integrable_const (1 - 1 / (T : ℝ))) (fun ω => (hZ_bounds ω).2)
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h
    have : 0 < 1 / (T : ℝ) := by positivity
    linarith
  refine ⟨hp_pos, hp_lt1, hq_pos, hq_lt1, ?_⟩
  let LR : Tape K T → ℝ := fun ω => logLR S hK0 μ μ' i ω T
  let invL : Tape K T → ℝ := fun ω => Real.exp (-LR ω)
  have hinvL_meas : Measurable invL := (measurable_logLR S hK0 μ μ' i T).neg.exp
  have hZ_meas : Measurable Z :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ) |>.comp (measurable_counts_apply S hK0 T i)).div_const _
  have hLR_eq : ∀ ω ω' : Tape K T,
      (∀ (a : Fin K) (r : Fin T), r.1 < counts S hK0 ω T a → ω (a, r) = ω' (a, r)) →
      Z ω = Z ω' ∧ LR ω = LR ω' := by
    intro ω ω' hagree
    have ⟨hc, ha, hr⟩ := traj_agree_counts_action S hK0 hagree
    refine ⟨by simp only [Z, hc T (le_refl T)], ?_⟩
    simp only [LR, logLR, stepLogLR]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have hut : u < T := Finset.mem_range.mp hu
    rw [ha u (le_of_lt hut), hr u hut]
  have hZ_traj : DependsOnlyOnTraj S hK0 T (fun ω => ENNReal.ofReal (Z ω * invL ω)) := fun ω ω' h => by
    have ⟨h1, h2⟩ := hLR_eq ω ω' h; simp only [invL, h1, h2]
  have h1Z_traj : DependsOnlyOnTraj S hK0 T (fun ω => ENNReal.ofReal ((1 - Z ω) * invL ω)) := fun ω ω' h => by
    have ⟨h1, h2⟩ := hLR_eq ω ω' h; simp only [invL, h1, h2]
  have hmZinv : Measurable (fun ω : Tape K T => ENNReal.ofReal (Z ω * invL ω)) :=
    ENNReal.measurable_ofReal.comp (hZ_meas.mul hinvL_meas)
  have hm1Zinv : Measurable (fun ω : Tape K T => ENNReal.ofReal ((1 - Z ω) * invL ω)) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.sub hZ_meas).mul hinvL_meas)
  have hlint_Z : ∫⁻ ω, ENNReal.ofReal (Z ω * invL ω) ∂(tapeMeasure K T μ) = ENNReal.ofReal q := by
    rw [lintegral_traj_change_of_measure S hK0 μ μ' i hdiff T (le_refl T) hmZinv hZ_traj]
    have heq : (fun ω : Tape K T => ENNReal.ofReal (Z ω * invL ω) * ENNReal.ofReal (Real.exp (LR ω))) =
        (fun ω => ENNReal.ofReal (Z ω)) := by
      funext ω
      rw [← ENNReal.ofReal_mul (mul_nonneg (hZ_nn ω) (le_of_lt (Real.exp_pos _)))]
      congr 1; simp only [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hZ_int μ') (Filter.Eventually.of_forall hZ_nn), hq_eq]
  have hlint_1Z : ∫⁻ ω, ENNReal.ofReal ((1 - Z ω) * invL ω) ∂(tapeMeasure K T μ) = ENNReal.ofReal (1 - q) := by
    rw [lintegral_traj_change_of_measure S hK0 μ μ' i hdiff T (le_refl T) hm1Zinv h1Z_traj]
    have heq : (fun ω : Tape K T => ENNReal.ofReal ((1 - Z ω) * invL ω) * ENNReal.ofReal (Real.exp (LR ω))) =
        (fun ω => ENNReal.ofReal (1 - Z ω)) := by
      funext ω
      rw [← ENNReal.ofReal_mul (mul_nonneg (h1Z_nn ω) (le_of_lt (Real.exp_pos _)))]
      congr 1; simp only [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [heq]
    have h1Z_int' : Integrable (fun ω => 1 - Z ω) (tapeMeasure K T μ') := (integrable_const 1).sub (hZ_int μ')
    rw [← ofReal_integral_eq_lintegral_ofReal h1Z_int' (Filter.Eventually.of_forall h1Z_nn)]
    congr 1
    rw [integral_sub (integrable_const 1) (hZ_int μ'), integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, one_smul, hq_eq]
  have hint_Zinv : Integrable (fun ω => Z ω * invL ω) (tapeMeasure K T μ) := by
    refine ⟨(hZ_meas.mul hinvL_meas).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have heq : (fun ω : Tape K T => ‖Z ω * invL ω‖ₑ) = (fun ω => ENNReal.ofReal (Z ω * invL ω)) := by
      funext ω; rw [Real.enorm_eq_ofReal (mul_nonneg (hZ_nn ω) (le_of_lt (Real.exp_pos _)))]
    rw [heq, hlint_Z]; exact ENNReal.ofReal_lt_top
  have hint_1Zinv : Integrable (fun ω => (1 - Z ω) * invL ω) (tapeMeasure K T μ) := by
    refine ⟨((measurable_const.sub hZ_meas).mul hinvL_meas).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have heq : (fun ω : Tape K T => ‖(1 - Z ω) * invL ω‖ₑ) = (fun ω => ENNReal.ofReal ((1 - Z ω) * invL ω)) := by
      funext ω; rw [Real.enorm_eq_ofReal (mul_nonneg (h1Z_nn ω) (le_of_lt (Real.exp_pos _)))]
    rw [heq, hlint_1Z]; exact ENNReal.ofReal_lt_top
  have hval_Zinv : ∫ ω, Z ω * invL ω ∂(tapeMeasure K T μ) = q := by
    have h := ofReal_integral_eq_lintegral_ofReal hint_Zinv
      (Filter.Eventually.of_forall (fun ω => mul_nonneg (hZ_nn ω) (le_of_lt (Real.exp_pos _))))
    rw [hlint_Z] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun ω => mul_nonneg (hZ_nn ω) (le_of_lt (Real.exp_pos _))))
      (le_of_lt hq_pos)).mp h
  have hval_1Zinv : ∫ ω, (1 - Z ω) * invL ω ∂(tapeMeasure K T μ) = 1 - q := by
    have h := ofReal_integral_eq_lintegral_ofReal hint_1Zinv
      (Filter.Eventually.of_forall (fun ω => mul_nonneg (h1Z_nn ω) (le_of_lt (Real.exp_pos _))))
    rw [hlint_1Z] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun ω => mul_nonneg (h1Z_nn ω) (le_of_lt (Real.exp_pos _))))
      (by linarith)).mp h
  have hpt_kl : ∀ ω : Tape K T,
      Z ω * (Real.log (p / q) + 1) + (1 - Z ω) * (Real.log ((1 - p) / (1 - q)) + 1) -
      (p / q) * (Z ω * invL ω) - ((1 - p) / (1 - q)) * ((1 - Z ω) * invL ω) ≤ LR ω := by
    intro ω
    have hlog_ineq : ∀ v : ℝ, 0 < v → Real.log v + 1 - v * invL ω ≤ LR ω := by
      intro v hv
      have h1 := Real.log_le_sub_one_of_pos (mul_pos hv (Real.exp_pos (-LR ω)))
      rw [Real.log_mul (ne_of_gt hv) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1
      dsimp only [invL]; linarith
    have h1 := mul_le_mul_of_nonneg_left (hlog_ineq (p / q) (div_pos hp_pos hq_pos)) (hZ_nn ω)
    have h2 := mul_le_mul_of_nonneg_left (hlog_ineq ((1 - p) / (1 - q)) (div_pos (by linarith) (by linarith))) (h1Z_nn ω)
    linarith only [h1, h2]
  have hi1 : Integrable (fun ω => Z ω * (Real.log (p / q) + 1)) (tapeMeasure K T μ) := (hZ_int μ).mul_const _
  have hi2 : Integrable (fun ω => (1 - Z ω) * (Real.log ((1 - p) / (1 - q)) + 1)) (tapeMeasure K T μ) :=
    ((integrable_const 1).sub (hZ_int μ)).mul_const _
  have hi3 : Integrable (fun ω => (p / q) * (Z ω * invL ω)) (tapeMeasure K T μ) := hint_Zinv.const_mul _
  have hi4 : Integrable (fun ω => ((1 - p) / (1 - q)) * ((1 - Z ω) * invL ω)) (tapeMeasure K T μ) := hint_1Zinv.const_mul _
  have hi12 : Integrable (fun ω => Z ω * (Real.log (p / q) + 1) + (1 - Z ω) * (Real.log ((1 - p) / (1 - q)) + 1)) (tapeMeasure K T μ) :=
    hi1.add hi2
  have hi123 : Integrable (fun ω => Z ω * (Real.log (p / q) + 1) + (1 - Z ω) * (Real.log ((1 - p) / (1 - q)) + 1) -
      (p / q) * (Z ω * invL ω)) (tapeMeasure K T μ) := hi12.sub hi3
  have hi1234 : Integrable (fun ω => Z ω * (Real.log (p / q) + 1) + (1 - Z ω) * (Real.log ((1 - p) / (1 - q)) + 1) -
      (p / q) * (Z ω * invL ω) - ((1 - p) / (1 - q)) * ((1 - Z ω) * invL ω)) (tapeMeasure K T μ) := hi123.sub hi4
  have hint_kl := integral_mono hi1234 (integrable_logLR S hK0 μ μ' i) hpt_kl
  have hlhs_val : ∫ ω, (Z ω * (Real.log (p / q) + 1) + (1 - Z ω) * (Real.log ((1 - p) / (1 - q)) + 1) -
      (p / q) * (Z ω * invL ω) - ((1 - p) / (1 - q)) * ((1 - Z ω) * invL ω)) ∂(tapeMeasure K T μ) =
      p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
    rw [integral_sub hi123 hi4, integral_sub hi12 hi3, integral_add hi1 hi2,
      integral_mul_const, integral_mul_const, integral_const_mul, integral_const_mul,
      integral_sub (integrable_const 1) (hZ_int μ), integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, one_smul, ← hp_eq, hval_Zinv, hval_1Zinv]
    field_simp [ne_of_gt hq_pos, show 1 - q ≠ 0 by linarith]; ring
  rw [hlhs_val, exact_bandit_kl_identity S hK0 μ μ' i] at hint_kl
  exact le_trans (binary_kl_lower_bound hp_pos hp_lt1 hq_pos hq_lt1) hint_kl

private lemma asymp_expected_counts_lower_bound {K : ℕ} (hK : 2 ≤ K)
    (μ : Fin K → ℝ) (hμ_eq : ∀ j, μ j = -gap (by omega) μ j)
    (i : Fin K) (hΔi : 0 < gap (by omega) μ i) {η : ℝ} (hη : 0 < η) :
    ∃ T₀ : ℕ, K ≤ T₀ ∧ ∀ T ≥ T₀,
      2 / (gap (by omega) μ i) ^ 2 - η ≤
        (∫ ω, (counts (hybridScore K T) (by omega) ω T i : ℝ) ∂(tapeMeasure K T μ)) / Real.log (T : ℝ) := by
  have hK0 : 0 < K := by omega
  set Δi : ℝ := gap hK0 μ i
  set δ : ℝ := min Δi (η * Δi ^ 3 / 12)
  have hδ_pos : 0 < δ := lt_min hΔi (by positivity)
  have hδ_le_Δi : δ ≤ Δi := min_le_left _ _
  have hδ_gap : 2 / Δi ^ 2 - η / 2 ≤ 2 / (Δi + δ) ^ 2 := by
    have hdiff : 2 / Δi ^ 2 - 2 / (Δi + δ) ^ 2 = 2 * (2 * Δi * δ + δ ^ 2) / (Δi ^ 2 * (Δi + δ) ^ 2) := by
      field_simp [ne_of_gt hΔi, show Δi + δ ≠ 0 by linarith]; ring
    have hnum : 2 * (2 * Δi * δ + δ ^ 2) ≤ 6 * Δi * δ := by nlinarith only [hΔi, hδ_pos, hδ_le_Δi]
    have hden : Δi ^ 4 ≤ Δi ^ 2 * (Δi + δ) ^ 2 := by
      have hsq_le : Δi ^ 2 ≤ (Δi + δ) ^ 2 := by nlinarith only [hΔi, hδ_pos]
      have h4 : Δi ^ 4 = Δi ^ 2 * Δi ^ 2 := by ring
      nlinarith only [hsq_le, h4, pow_pos hΔi 2]
    have hle1 : 2 * (2 * Δi * δ + δ ^ 2) / (Δi ^ 2 * (Δi + δ) ^ 2) ≤ 6 * Δi * δ / Δi ^ 4 :=
      le_trans (div_le_div_of_nonneg_right hnum (by positivity))
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hΔi 4) hden)
    have hle2 : 6 * Δi * δ / Δi ^ 4 ≤ η / 2 := by
      have h1 : 6 * Δi * δ / Δi ^ 4 = 6 * δ / Δi ^ 3 := by field_simp [ne_of_gt hΔi]
      rw [h1, div_le_iff₀ (pow_pos hΔi 3)]
      have hle := min_le_right Δi (η * Δi ^ 3 / 12)
      linarith only [hle]
    linarith only [hdiff, hle1, hle2]
  let μ' : Fin K → ℝ := Function.update μ i δ
  have hdiff : ∀ j : Fin K, j ≠ i → μ j = μ' j := fun j hj => (Function.update_of_ne hj _ _).symm
  have hμ'_max : maxMean hK0 μ' = δ := by
    unfold maxMean
    apply le_antisymm
    · refine Finset.sup'_le _ _ (fun j _ => ?_)
      by_cases hji : j = i
      · subst hji; simp [μ']
      · dsimp only [μ']; rw [Function.update_of_ne hji, hμ_eq j]; linarith [gap_nonneg hK0 μ j]
    · have hle := Finset.le_sup' μ' (Finset.mem_univ i)
      simpa [μ'] using hle
  have hgap'_i : gap hK0 μ' i = 0 := by unfold gap; rw [hμ'_max]; simp [μ']
  have hgap'_ne : ∀ j : Fin K, j ≠ i → gap hK0 μ' j = gap hK0 μ j + δ := by
    intro j hj; change maxMean hK0 μ' - μ' j = gap hK0 μ j + δ
    rw [hμ'_max]; dsimp only [μ']; rw [Function.update_of_ne hj, hμ_eq j]; ring
  have hμ_diff : μ i - μ' i = -(Δi + δ) := by simp only [μ', Function.update_self, hμ_eq i, Δi]; ring
  set A1 : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin K => 0 < gap hK0 μ j), gap hK0 μ j
  set B1 : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin K => 0 < gap hK0 μ j), 1 / gap hK0 μ j
  set A2 : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin K => j ≠ i), (gap hK0 μ j + δ)
  set B2 : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin K => j ≠ i), 1 / (gap hK0 μ j + δ)
  have hA1_nn : 0 ≤ A1 := Finset.sum_nonneg (fun j hj => le_of_lt (Finset.mem_filter.mp hj).2)
  have hB1_nn : 0 ≤ B1 := Finset.sum_nonneg (fun j hj => by have := (Finset.mem_filter.mp hj).2; positivity)
  have hA2_nn : 0 ≤ A2 := Finset.sum_nonneg (fun j _ => add_nonneg (gap_nonneg hK0 μ j) (le_of_lt hδ_pos))
  have hB2_nn : 0 ≤ B2 := Finset.sum_nonneg (fun j _ => div_nonneg (by norm_num) (le_of_lt (add_pos_of_nonneg_of_pos (gap_nonneg hK0 μ j) hδ_pos)))
  have hW_ub : ∀ T : ℕ, subUCBWeight hK0 T μ = A1 + B1 * Real.log (T : ℝ) := by
    intro T; unfold subUCBWeight
    rw [Finset.sum_add_distrib, show B1 * Real.log (T : ℝ) = ∑ j ∈ Finset.univ.filter (fun j : Fin K => 0 < gap hK0 μ j), Real.log (T : ℝ) / gap hK0 μ j by
      simp only [B1, Finset.sum_mul]; refine Finset.sum_congr rfl (fun j _ => by ring)]
  have hW'_ub : ∀ T : ℕ, subUCBWeight hK0 T μ' = A2 + B2 * Real.log (T : ℝ) := by
    intro T; unfold subUCBWeight
    have hfilt : Finset.univ.filter (fun j : Fin K => 0 < gap hK0 μ' j) = Finset.univ.filter (fun j : Fin K => j ≠ i) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hji : j = i
      · subst hji; simp [hgap'_i]
      · simp [hji, hgap'_ne j hji, add_pos_of_nonneg_of_pos (gap_nonneg hK0 μ j) hδ_pos]
    rw [hfilt, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun j hj => hgap'_ne j (Finset.mem_filter.mp hj).2)
    · simp only [B2, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j hj => by rw [hgap'_ne j (Finset.mem_filter.mp hj).2]; ring)
  set α : ℝ := min (1 / 2) (η * (Δi + δ) ^ 2 / 16)
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le : α ≤ 1 / 2 := min_le_left _ _
  set K1 : ℝ := subC2 * (A1 + B1 + 1) / Δi
  set K2 : ℝ := subC2 * (A2 + B2 + 1) / δ
  have hC2_pos : (0 : ℝ) < subC2 := by unfold subC2; norm_num
  have hK1_pos : 0 < K1 := div_pos (mul_pos hC2_pos (by linarith)) hΔi
  have hK2_pos : 0 < K2 := div_pos (mul_pos hC2_pos (by linarith)) hδ_pos
  set Lreq : ℝ := max 2 (max (8 * (Real.log (K2 + 1) + Real.log 2 + 1) / α) ((16 / α) ^ 2))
  set Treq : ℝ := max (max (K : ℝ) (Real.exp Lreq)) ((2 * K1 / α) ^ 2)
  obtain ⟨T₀, hT₀_gt⟩ := exists_nat_gt Treq
  have hK_le_T₀ : K ≤ T₀ := by
    have : (K : ℝ) < (T₀ : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hT₀_gt
    exact_mod_cast le_of_lt this
  refine ⟨T₀, hK_le_T₀, fun T hT => ?_⟩
  have hKT : K ≤ T := le_trans hK_le_T₀ hT
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT_gt : Treq < (T : ℝ) := lt_of_lt_of_le hT₀_gt (Nat.cast_le.mpr hT)
  have hlogT_ge : Lreq ≤ Real.log (T : ℝ) := by
    have h1 : Real.exp Lreq ≤ (T : ℝ) := le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hT_gt)
    have h2 := Real.log_le_log (Real.exp_pos Lreq) h1
    rwa [Real.log_exp] at h2
  have hlogT_ge2 : 2 ≤ Real.log (T : ℝ) := le_trans (le_max_left _ _) hlogT_ge
  have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith only [hlogT_ge2]
  have hkl := kl_data_processing_counts hK hKT (hybridScore K T) μ μ' i hdiff
  set p : ℝ := (∫ ω, (counts (hybridScore K T) hK0 ω T i : ℝ) ∂(tapeMeasure K T μ)) / (T : ℝ)
  set q : ℝ := (∫ ω, (counts (hybridScore K T) hK0 ω T i : ℝ) ∂(tapeMeasure K T μ')) / (T : ℝ)
  have hq_lt1 : q < 1 := hkl.2.2.2.1
  have hkl_ineq : (1 - p) * Real.log (1 / (1 - q)) - Real.log 2 ≤
      ((Δi + δ) ^ 2 / 2) * ∫ ω, (counts (hybridScore K T) hK0 ω T i : ℝ) ∂(tapeMeasure K T μ) := by
    have h : (1 - p) * Real.log (1 / (1 - q)) - Real.log 2 ≤
        ((μ i - μ' i) ^ 2 / 2) * ∫ ω, (counts (hybridScore K T) hK0 ω T i : ℝ) ∂(tapeMeasure K T μ) := hkl.2.2.2.2
    have hsq_eq : (μ i - μ' i) ^ 2 = (Δi + δ) ^ 2 := by rw [hμ_diff]; ring
    rwa [hsq_eq] at h
  have hp_le : p ≤ α := by
    have hreg := subUCB_regret_bound hK hKT μ
    have hsingle : Δi * ∫ ω, (counts (hybridScore K T) hK0 ω T i : ℝ) ∂(tapeMeasure K T μ) ≤ regret (hybridScore K T) hK0 μ := by
      rw [regret_eq_sum_gap_mul_expected_counts]
      exact Finset.single_le_sum (f := fun j => gap hK0 μ j * ∫ ω, (counts (hybridScore K T) hK0 ω T j : ℝ) ∂(tapeMeasure K T μ))
        (fun j _ => mul_nonneg (gap_nonneg hK0 μ j) (integral_nonneg (fun _ => Nat.cast_nonneg _))) (Finset.mem_univ i)
    have hp1 : p ≤ subC2 * subUCBWeight hK0 T μ / (Δi * (T : ℝ)) := by
      simp only [p]; rw [div_le_div_iff₀ hTpos (mul_pos hΔi hTpos)]
      have h1 : Δi * ∫ ω, (counts (hybridScore K T) hK0 ω T i : ℝ) ∂(tapeMeasure K T μ) ≤ subC2 * subUCBWeight hK0 T μ :=
        le_trans hsingle hreg
      have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt hTpos)
      linarith only [hm, show (∫ ω, (counts (hybridScore K T) hK0 ω T i : ℝ) ∂(tapeMeasure K T μ)) * (Δi * (T : ℝ)) =
        Δi * (∫ ω, (counts (hybridScore K T) hK0 ω T i : ℝ) ∂(tapeMeasure K T μ)) * (T : ℝ) by ring]
    have hW1 : subUCBWeight hK0 T μ ≤ (A1 + B1 + 1) * Real.log (T : ℝ) := by
      rw [hW_ub T]; nlinarith only [hA1_nn, hB1_nn, hlogT_ge2]
    have hp2 : p ≤ K1 * Real.log (T : ℝ) / (T : ℝ) := by
      calc p ≤ subC2 * ((A1 + B1 + 1) * Real.log (T : ℝ)) / (Δi * (T : ℝ)) :=
            le_trans hp1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW1 (le_of_lt hC2_pos)) (by positivity))
        _ = K1 * Real.log (T : ℝ) / (T : ℝ) := by simp only [K1]; field_simp [ne_of_gt hΔi, ne_of_gt hTpos]
    have hlog_sq : Real.log (T : ℝ) ≤ 2 * Real.sqrt (T : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hTpos)
      rw [Real.log_sqrt (le_of_lt hTpos)] at h1; linarith only [h1]
    have hsq_ge : 2 * K1 / α ≤ Real.sqrt (T : ℝ) := by
      rw [Real.le_sqrt (by positivity) (le_of_lt hTpos)]
      exact le_of_lt (lt_of_le_of_lt (le_max_right _ _) hT_gt)
    have hsq_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
    have hfrac : K1 * Real.log (T : ℝ) / (T : ℝ) ≤ α := by
      calc K1 * Real.log (T : ℝ) / (T : ℝ) ≤ K1 * (2 * Real.sqrt (T : ℝ)) / (T : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_sq (le_of_lt hK1_pos)) (le_of_lt hTpos)
        _ = 2 * K1 / Real.sqrt (T : ℝ) := by
            have hsq := Real.mul_self_sqrt (le_of_lt hTpos)
            rw [div_eq_div_iff (ne_of_gt hTpos) (ne_of_gt hsq_pos)]
            calc K1 * (2 * Real.sqrt (T : ℝ)) * Real.sqrt (T : ℝ)
                = 2 * K1 * (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) := by ring
              _ = 2 * K1 * (T : ℝ) := by rw [hsq]
        _ ≤ α := by
            rw [div_le_iff₀ hsq_pos]
            have hm := mul_le_mul_of_nonneg_left hsq_ge (le_of_lt hα_pos)
            have hsimp : α * (2 * K1 / α) = 2 * K1 := by field_simp [ne_of_gt hα_pos]
            linarith only [hm, hsimp]
    exact le_trans hp2 hfrac
  have h1mq_le : 1 - q ≤ K2 * Real.log (T : ℝ) / (T : ℝ) := by
    have hreg' := subUCB_regret_bound hK hKT μ'
    have hsum_cnt : ∑ j : Fin K, ∫ ω, (counts (hybridScore K T) hK0 ω T j : ℝ) ∂(tapeMeasure K T μ') = (T : ℝ) := by
      rw [← integral_finset_sum _ (fun j _ => integrable_counts_real (hybridScore K T) hK0 μ' T j)]
      have heq : (fun ω : Tape K T => ∑ j : Fin K, (counts (hybridScore K T) hK0 ω T j : ℝ)) = fun _ => (T : ℝ) := by
        funext ω; exact_mod_cast sum_counts (hybridScore K T) hK0 ω T
      rw [heq, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have hdiff_sum : (T : ℝ) - ∫ ω, (counts (hybridScore K T) hK0 ω T i : ℝ) ∂(tapeMeasure K T μ') =
        ∑ j ∈ Finset.univ.filter (fun j : Fin K => j ≠ i),
          ∫ ω, (counts (hybridScore K T) hK0 ω T j : ℝ) ∂(tapeMeasure K T μ') := by
      have h1 : (Finset.univ : Finset (Fin K)) = insert i (Finset.univ.filter (fun j : Fin K => j ≠ i)) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]; tauto
      have hnot : i ∉ Finset.univ.filter (fun j : Fin K => j ≠ i) := by simp
      have hsplit : (T : ℝ) =
          ∫ ω, (counts (hybridScore K T) hK0 ω T i : ℝ) ∂(tapeMeasure K T μ') +
          ∑ j ∈ Finset.univ.filter (fun j : Fin K => j ≠ i),
            ∫ ω, (counts (hybridScore K T) hK0 ω T j : ℝ) ∂(tapeMeasure K T μ') := by
        rw [← hsum_cnt]; conv_lhs => rw [h1]
        exact Finset.sum_insert hnot
      linarith only [hsplit]
    have hreg_ge : δ * ((T : ℝ) - ∫ ω, (counts (hybridScore K T) hK0 ω T i : ℝ) ∂(tapeMeasure K T μ')) ≤
        regret (hybridScore K T) hK0 μ' := by
      rw [hdiff_sum, Finset.mul_sum, regret_eq_sum_gap_mul_expected_counts]
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin K => j ≠ i), δ * ∫ ω, (counts (hybridScore K T) hK0 ω T j : ℝ) ∂(tapeMeasure K T μ')
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin K => j ≠ i), gap hK0 μ' j * ∫ ω, (counts (hybridScore K T) hK0 ω T j : ℝ) ∂(tapeMeasure K T μ') :=
            Finset.sum_le_sum (fun j hj => by
              have hne : j ≠ i := (Finset.mem_filter.mp hj).2
              have hge : δ ≤ gap hK0 μ' j := by rw [hgap'_ne j hne]; linarith [gap_nonneg hK0 μ j]
              exact mul_le_mul_of_nonneg_right hge (integral_nonneg (fun _ => Nat.cast_nonneg _)))
        _ ≤ ∑ j : Fin K, gap hK0 μ' j * ∫ ω, (counts (hybridScore K T) hK0 ω T j : ℝ) ∂(tapeMeasure K T μ') :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun j _ _ => mul_nonneg (gap_nonneg hK0 μ' j) (integral_nonneg (fun _ => Nat.cast_nonneg _)))
    have h1mq_eq : 1 - q = ((T : ℝ) - ∫ ω, (counts (hybridScore K T) hK0 ω T i : ℝ) ∂(tapeMeasure K T μ')) / (T : ℝ) := by
      simp only [q]; field_simp [ne_of_gt hTpos]
    have hW2 : subUCBWeight hK0 T μ' ≤ (A2 + B2 + 1) * Real.log (T : ℝ) := by
      rw [hW'_ub T]; nlinarith only [hA2_nn, hB2_nn, hlogT_ge2]
    rw [h1mq_eq, div_le_div_iff₀ hTpos hTpos]
    have h1 : (T : ℝ) - ∫ ω, (counts (hybridScore K T) hK0 ω T i : ℝ) ∂(tapeMeasure K T μ') ≤
        subC2 * subUCBWeight hK0 T μ' / δ := by
      rw [le_div_iff₀ hδ_pos]; linarith only [hreg_ge, hreg']
    have h2 : subC2 * subUCBWeight hK0 T μ' / δ ≤ K2 * Real.log (T : ℝ) := by
      calc subC2 * subUCBWeight hK0 T μ' / δ ≤ subC2 * ((A2 + B2 + 1) * Real.log (T : ℝ)) / δ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW2 (le_of_lt hC2_pos)) (le_of_lt hδ_pos)
        _ = K2 * Real.log (T : ℝ) := by simp only [K2]; ring
    exact mul_le_mul_of_nonneg_right (le_trans h1 h2) (le_of_lt hTpos)
  have hlog_inv : (1 - α) * Real.log (T : ℝ) ≤ Real.log (1 / (1 - q)) := by
    have h1 : (T : ℝ) / (K2 * Real.log (T : ℝ)) ≤ 1 / (1 - q) := by
      rw [div_le_div_iff₀ (mul_pos hK2_pos hlogT_pos) (by linarith only [hq_lt1])]
      have hmul := (le_div_iff₀ hTpos).mp h1mq_le
      linarith only [hmul, show (1 - q) * (T : ℝ) = (T : ℝ) * (1 - q) by ring]
    have h2 : Real.log ((T : ℝ) / (K2 * Real.log (T : ℝ))) ≤ Real.log (1 / (1 - q)) :=
      Real.log_le_log (div_pos hTpos (mul_pos hK2_pos hlogT_pos)) h1
    rw [Real.log_div (ne_of_gt hTpos) (ne_of_gt (mul_pos hK2_pos hlogT_pos)),
      Real.log_mul (ne_of_gt hK2_pos) (ne_of_gt hlogT_pos)] at h2
    have hlogK2 : Real.log K2 ≤ Real.log (K2 + 1) := Real.log_le_log hK2_pos (by linarith)
    have hloglog : Real.log (Real.log (T : ℝ)) ≤ 2 * Real.sqrt (Real.log (T : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogT_pos)
      rw [Real.log_sqrt (le_of_lt hlogT_pos)] at h; linarith only [h]
    have halog_pos : 0 < α * Real.log (T : ℝ) := mul_pos hα_pos hlogT_pos
    have hpartA : Real.log (K2 + 1) ≤ (α / 2) * Real.log (T : ℝ) := by
      have hge : 8 * (Real.log (K2 + 1) + Real.log 2 + 1) / α ≤ Real.log (T : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogT_ge
      have hm := mul_le_mul_of_nonneg_left hge (show 0 ≤ α / 8 by positivity)
      have hsimp : α / 8 * (8 * (Real.log (K2 + 1) + Real.log 2 + 1) / α) = Real.log (K2 + 1) + Real.log 2 + 1 := by
        field_simp [ne_of_gt hα_pos]
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith only [hm, hsimp, hl2, halog_pos]
    have hpartB : 2 * Real.sqrt (Real.log (T : ℝ)) ≤ (α / 2) * Real.log (T : ℝ) := by
      have hsq_ge : 16 / α ≤ Real.sqrt (Real.log (T : ℝ)) := by
        rw [Real.le_sqrt (by positivity) (le_of_lt hlogT_pos)]
        exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogT_ge
      have hsq := Real.mul_self_sqrt (le_of_lt hlogT_pos)
      have hm := mul_le_mul_of_nonneg_right hsq_ge (Real.sqrt_nonneg (Real.log (T : ℝ)))
      rw [hsq] at hm
      have hm2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ α / 2 by positivity)
      have hsimp : α / 2 * (16 / α * Real.sqrt (Real.log (T : ℝ))) = 8 * Real.sqrt (Real.log (T : ℝ)) := by
        field_simp [ne_of_gt hα_pos]; ring
      have hsq_nn : 0 ≤ Real.sqrt (Real.log (T : ℝ)) := Real.sqrt_nonneg _
      linarith only [hm2, hsimp, hsq_nn]
    linarith only [h2, hlogK2, hloglog, hpartA, hpartB]
  have hlog2_le : Real.log 2 ≤ α * Real.log (T : ℝ) := by
    have hge : 8 * (Real.log (K2 + 1) + Real.log 2 + 1) / α ≤ Real.log (T : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogT_ge
    have hm := mul_le_mul_of_nonneg_left hge (show 0 ≤ α / 8 by positivity)
    have hsimp : α / 8 * (8 * (Real.log (K2 + 1) + Real.log 2 + 1) / α) = Real.log (K2 + 1) + Real.log 2 + 1 := by
      field_simp [ne_of_gt hα_pos]
    have hK2_nn : 0 ≤ Real.log (K2 + 1) := Real.log_nonneg (by linarith only [hK2_pos])
    have halog_pos : 0 < α * Real.log (T : ℝ) := mul_pos hα_pos hlogT_pos
    linarith only [hm, hsimp, hK2_nn, halog_pos]
  have hcomb : (1 - 3 * α) * Real.log (T : ℝ) ≤
      ((Δi + δ) ^ 2 / 2) * ∫ ω, (counts (hybridScore K T) hK0 ω T i : ℝ) ∂(tapeMeasure K T μ) := by
    have h1 : (1 - α) * ((1 - α) * Real.log (T : ℝ)) ≤ (1 - p) * Real.log (1 / (1 - q)) :=
      mul_le_mul (by linarith only [hp_le]) hlog_inv (mul_nonneg (by linarith only [hα_le]) (le_of_lt hlogT_pos)) (by linarith only [hp_le, hα_le])
    have h2 : (1 - 2 * α) * Real.log (T : ℝ) ≤ (1 - α) * ((1 - α) * Real.log (T : ℝ)) := by
      have hsq : 0 ≤ α ^ 2 * Real.log (T : ℝ) := mul_nonneg (sq_nonneg α) (le_of_lt hlogT_pos)
      linarith only [hsq, show (1 - α) * ((1 - α) * Real.log (T : ℝ)) = (1 - 2 * α) * Real.log (T : ℝ) + α ^ 2 * Real.log (T : ℝ) by ring]
    linarith only [hkl_ineq, h1, h2, hlog2_le]
  have hdiv_log : 2 * (1 - 3 * α) / (Δi + δ) ^ 2 ≤
      (∫ ω, (counts (hybridScore K T) hK0 ω T i : ℝ) ∂(tapeMeasure K T μ)) / Real.log (T : ℝ) := by
    rw [div_le_div_iff₀ (pow_pos (by linarith only [hΔi, hδ_pos]) 2) hlogT_pos]
    linarith only [hcomb]
  have hα_err : 6 * α / (Δi + δ) ^ 2 ≤ η / 2 := by
    rw [div_le_iff₀ (pow_pos (by linarith only [hΔi, hδ_pos]) 2)]
    have hle : α ≤ η * (Δi + δ) ^ 2 / 16 := min_le_right _ _
    have hpos2 : 0 < η * (Δi + δ) ^ 2 := mul_pos hη (pow_pos (show 0 < Δi + δ by linarith only [hΔi, hδ_pos]) 2)
    linarith only [hle, hpos2]
  have hsplit : 2 * (1 - 3 * α) / (Δi + δ) ^ 2 = 2 / (Δi + δ) ^ 2 - 6 * α / (Δi + δ) ^ 2 := by ring
  linarith only [hδ_gap, hdiv_log, hα_err, hsplit]

lemma asymp_regret_lower_bound {K : ℕ} (hK : 2 ≤ K) (μ : Fin K → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ T₀ : ℕ, K ≤ T₀ ∧ ∀ T ≥ T₀,
      asympConst (by omega) μ - η ≤ regret (hybridScore K T) (by omega) μ / Real.log (T : ℝ) := by
  have hK0 : 0 < K := by omega
  let μ' : Fin K → ℝ := fun i => μ i - maxMean hK0 μ
  have hshift_c : asympConst hK0 μ' = asympConst hK0 μ := by
    unfold asympConst; dsimp only [μ']; simp_rw [gap_sub_const]
  have hμ'_eq : ∀ i : Fin K, μ' i = -gap hK0 μ' i := fun i => by
    dsimp only [μ']; rw [gap_sub_const]; simp only [gap]; ring
  set Sub : Finset (Fin K) := Finset.univ.filter (fun i : Fin K => 0 < gap hK0 μ' i)
  by_cases hSub_empty : Sub = ∅
  · refine ⟨K, le_refl K, fun T hT => ?_⟩
    have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    have hreg_nn : 0 ≤ regret (hybridScore K T) hK0 μ := regret_nonneg _ hK0 μ
    rw [← hshift_c]; unfold asympConst
    have h0 : ∑ i ∈ Sub, (2 : ℝ) / gap hK0 μ' i = 0 := by rw [hSub_empty]; exact Finset.sum_empty
    change (∑ i ∈ Sub, (2 : ℝ) / gap hK0 μ' i) - η ≤ _
    have hnn := div_nonneg hreg_nn (le_of_lt hlogT_pos)
    linarith only [h0, hη, hnn]
  have hSub_ne : Sub.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSub_empty
  have hcard_pos : (0 : ℝ) < (Sub.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hSub_ne)
  have hall : ∀ i : Fin K, ∃ Ti : ℕ, K ≤ Ti ∧
      (0 < gap hK0 μ' i → ∀ T ≥ Ti,
        2 / (gap hK0 μ' i) ^ 2 - η / ((Sub.card : ℝ) * gap hK0 μ' i) ≤
          (∫ ω, (counts (hybridScore K T) hK0 ω T i : ℝ) ∂(tapeMeasure K T μ')) / Real.log (T : ℝ)) := by
    intro i
    by_cases hgi : 0 < gap hK0 μ' i
    · obtain ⟨Ti, hKTi, hbd⟩ := asymp_expected_counts_lower_bound hK μ' hμ'_eq i hgi
        (show 0 < η / ((Sub.card : ℝ) * gap hK0 μ' i) by positivity)
      exact ⟨Ti, hKTi, fun _ => hbd⟩
    · exact ⟨K, le_refl K, fun h => absurd h hgi⟩
  choose Tf hKTf hbd_f using hall
  set T₀ : ℕ := Finset.univ.sup' ⟨⟨0, hK0⟩, Finset.mem_univ _⟩ Tf
  have hKT₀ : K ≤ T₀ := le_trans (hKTf ⟨0, hK0⟩) (Finset.le_sup' Tf (Finset.mem_univ ⟨0, hK0⟩))
  refine ⟨T₀, hKT₀, fun T hT => ?_⟩
  rw [← regret_hybrid_shift hK0 μ (maxMean hK0 μ), ← hshift_c, regret_eq_sum_gap_mul_expected_counts, Finset.sum_div]
  have hsub_eq : ∑ i : Fin K, gap hK0 μ' i * (∫ ω, (counts (hybridScore K T) hK0 ω T i : ℝ) ∂(tapeMeasure K T μ')) / Real.log (T : ℝ) =
      ∑ i ∈ Sub, gap hK0 μ' i * ((∫ ω, (counts (hybridScore K T) hK0 ω T i : ℝ) ∂(tapeMeasure K T μ')) / Real.log (T : ℝ)) := by
    rw [← Finset.sum_subset (s₁ := Sub) (s₂ := Finset.univ) (Finset.filter_subset _ _) (fun i _ hnot => by
      simp only [Sub, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have : gap hK0 μ' i = 0 := le_antisymm hnot (gap_nonneg hK0 μ' i)
      simp [this])]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsub_eq]
  calc asympConst hK0 μ' - η
      = ∑ i ∈ Sub, (2 / gap hK0 μ' i - η / (Sub.card : ℝ)) := by
          unfold asympConst
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1; field_simp [ne_of_gt hcard_pos]
    _ ≤ ∑ i ∈ Sub, gap hK0 μ' i * ((∫ ω, (counts (hybridScore K T) hK0 ω T i : ℝ) ∂(tapeMeasure K T μ')) / Real.log (T : ℝ)) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hgi : 0 < gap hK0 μ' i := (Finset.mem_filter.mp hi).2
          have hTi : Tf i ≤ T := le_trans (Finset.le_sup' Tf (Finset.mem_univ i)) hT
          have h1 := hbd_f i hgi T hTi
          have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hgi)
          have hsimp : gap hK0 μ' i * (2 / (gap hK0 μ' i) ^ 2 - η / ((Sub.card : ℝ) * gap hK0 μ' i)) =
              2 / gap hK0 μ' i - η / (Sub.card : ℝ) := by
            field_simp [ne_of_gt hgi, ne_of_gt hcard_pos]
          linarith only [h2, hsimp]

-- Main Theorem 1(3): Exact Asymptotic Optimality (including ties among optimal arms).

theorem asymp_regret_limit {K : ℕ} (hK : 2 ≤ K) (μ : Fin K → ℝ) :
    Filter.Tendsto (fun T : ℕ => regret (hybridScore K T) (by omega) μ / Real.log (T : ℝ))
      Filter.atTop (nhds (asympConst (by omega) μ)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨T1, _, hub⟩ := asymp_regret_upper_bound hK μ (show 0 < η / 2 by linarith)
  obtain ⟨T2, _, hlb⟩ := asymp_regret_lower_bound hK μ (show 0 < η / 2 by linarith)
  refine ⟨max T1 T2, fun T hT => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 := hub T (le_trans (le_max_left T1 T2) hT)
  have h2 := hlb T (le_trans (le_max_right T1 T2) hT)
  constructor <;> linarith

-- Public specification targets matching FRL-428 verbatim.

def minimaxOptimalitySpec : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ (K T : ℕ) (hK : 2 ≤ K) (_hT : K ≤ T),
      worstCaseRegret (hybridScore K T) (by omega) ≤ C₁ * Real.sqrt ((K : ℝ) * (T : ℝ))

def subUCBOptimalitySpec : Prop :=
  ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ (K T : ℕ) (hK : 2 ≤ K) (_hT : K ≤ T) (μ : Fin K → ℝ),
      regret (hybridScore K T) (by omega) μ ≤ C₂ * subUCBWeight (by omega) T μ

def asymptoticOptimalitySpec : Prop :=
  ∀ (K : ℕ) (hK : 2 ≤ K) (μ : Fin K → ℝ),
    Filter.Tendsto (fun T : ℕ => regret (hybridScore K T) (by omega) μ / Real.log (T : ℝ))
      Filter.atTop (nhds (asympConst (by omega) μ))

def simultaneousTriOptimalitySpec : Prop :=
  ∃ (policy : ∀ K T : ℕ, ArmScore K T) (C₁ C₂ : ℝ),
    0 < C₁ ∧ 0 < C₂ ∧
    (∀ (K T : ℕ) (hK : 2 ≤ K) (_hT : K ≤ T),
      worstCaseRegret (policy K T) (by omega) ≤ C₁ * Real.sqrt ((K : ℝ) * (T : ℝ))) ∧
    (∀ (K T : ℕ) (hK : 2 ≤ K) (_hT : K ≤ T) (μ : Fin K → ℝ),
      regret (policy K T) (by omega) μ ≤ C₂ * subUCBWeight (by omega) T μ) ∧
    (∀ (K : ℕ) (hK : 2 ≤ K) (μ : Fin K → ℝ),
      Filter.Tendsto (fun T : ℕ => regret (policy K T) (by omega) μ / Real.log (T : ℝ))
        Filter.atTop (nhds (asympConst (by omega) μ)))

theorem hybridPolicy_minimax : minimaxOptimalitySpec :=
  ⟨3120, by norm_num, fun _ _ hK hT => worstCaseRegret_bound hK hT⟩

theorem hybridPolicy_subUCB : subUCBOptimalitySpec :=
  ⟨subC2, by unfold subC2; norm_num, fun _ _ hK hT μ => subUCB_regret_bound hK hT μ⟩

theorem hybridPolicy_asymptotic : asymptoticOptimalitySpec :=
  fun _ hK μ => asymp_regret_limit hK μ

theorem hybridPolicy_simultaneous_tri_optimality : simultaneousTriOptimalitySpec :=
  ⟨hybridScore, 3120, subC2, by norm_num, by unfold subC2; norm_num,
    fun _ _ hK hT => worstCaseRegret_bound hK hT,
    fun _ _ hK hT μ => subUCB_regret_bound hK hT μ,
    fun _ hK μ => asymp_regret_limit hK μ⟩

end Stage6_AsymptoticOptimality

end FrontierRL.FRL428

-- Public target comparisons and axiom reports.
example : FrontierRL.FRL428.minimaxOptimalitySpec := FrontierRL.FRL428.hybridPolicy_minimax
#print axioms FrontierRL.FRL428.hybridPolicy_minimax
example : FrontierRL.FRL428.subUCBOptimalitySpec := FrontierRL.FRL428.hybridPolicy_subUCB
#print axioms FrontierRL.FRL428.hybridPolicy_subUCB
example : FrontierRL.FRL428.asymptoticOptimalitySpec := FrontierRL.FRL428.hybridPolicy_asymptotic
#print axioms FrontierRL.FRL428.hybridPolicy_asymptotic
example : FrontierRL.FRL428.simultaneousTriOptimalitySpec := FrontierRL.FRL428.hybridPolicy_simultaneous_tri_optimality
#print axioms FrontierRL.FRL428.hybridPolicy_simultaneous_tri_optimality

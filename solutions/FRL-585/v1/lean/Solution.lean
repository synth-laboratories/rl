import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Log

set_option autoImplicit false

namespace FrontierRL.RottingRAW585

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

noncomputable section

-- Section 1: Admitted block-diagonal partitions.

structure BlockPartition (K : ℕ) where
  M : ℕ
  block : Fin K → Fin M
  surj : Function.Surjective block
  hM : 2 ≤ M
  h_nonsing : ∃ j : Fin M, 2 ≤ (Finset.univ.filter (fun i : Fin K => block i = j)).card

namespace BlockPartition

variable {K : ℕ} (C : BlockPartition K)

def blockArms (j : Fin C.M) : Finset (Fin K) :=
  Finset.univ.filter (fun i : Fin K => C.block i = j)

def blockSize (j : Fin C.M) : ℕ :=
  (C.blockArms j).card

def nonsingBlocks : Finset (Fin C.M) :=
  Finset.univ.filter (fun j : Fin C.M => 2 ≤ C.blockSize j)

def K_ns : ℕ :=
  ∑ j ∈ C.nonsingBlocks, C.blockSize j

lemma mem_blockArms {j : Fin C.M} {i : Fin K} : i ∈ C.blockArms j ↔ C.block i = j := by
  simp [blockArms]

lemma blockArms_nonempty (j : Fin C.M) : (C.blockArms j).Nonempty := by
  obtain ⟨i, hi⟩ := C.surj j
  exact ⟨i, (C.mem_blockArms).mpr hi⟩

lemma blockSize_pos (j : Fin C.M) : 0 < C.blockSize j :=
  Finset.card_pos.mpr (C.blockArms_nonempty j)

lemma nonsingBlocks_nonempty : C.nonsingBlocks.Nonempty := by
  obtain ⟨j, hj⟩ := C.h_nonsing
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

lemma sum_blockSize : ∑ j : Fin C.M, C.blockSize j = K := by
  classical
  have hpart :
      ∑ j : Fin C.M, (Finset.univ.filter (fun i : Fin K => C.block i = j)).card =
        (Finset.univ : Finset (Fin K)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact hne (hi₁.symm.trans hi₂)
  simpa [blockSize, blockArms] using hpart

lemma K_ns_le : C.K_ns ≤ K := by
  calc C.K_ns
      = ∑ j ∈ C.nonsingBlocks, C.blockSize j := rfl
    _ ≤ ∑ j : Fin C.M, C.blockSize j :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = K := C.sum_blockSize

lemma two_le_K_ns : 2 ≤ C.K_ns := by
  obtain ⟨j, hj⟩ := C.nonsingBlocks_nonempty
  have hj2 : 2 ≤ C.blockSize j := (Finset.mem_filter.mp hj).2
  have hle : C.blockSize j ≤ C.K_ns :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
  exact le_trans hj2 hle

end BlockPartition

-- Section 2: Variation budget and admitted rotting bandit instances.

def maxDrop {K T : ℕ} (μ : Fin K → Fin T → ℝ) (n : ℕ) : ℝ :=
  if h : n + 1 < T then
    Finset.univ.fold max (0 : ℝ)
      (fun i : Fin K => μ i ⟨n, Nat.lt_of_succ_lt h⟩ - μ i ⟨n + 1, h⟩)
  else 0

def variation {K T : ℕ} (μ : Fin K → Fin T → ℝ) : ℝ :=
  ∑ n ∈ Finset.range (T - 1), maxDrop μ n

lemma le_fold_max_init {α : Type*} (s : Finset α) (b : ℝ) (f : α → ℝ) :
    b ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_trans ih (le_max_right _ _)

lemma apply_le_fold_max {α : Type*} (s : Finset α) (b : ℝ) (f : α → ℝ)
    {a : α} (ha : a ∈ s) : f a ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => cases ha
  | insert x s hx ih =>
    rw [Finset.fold_insert hx]
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

lemma fold_max_le {α : Type*} (s : Finset α) (b c : ℝ) (f : α → ℝ)
    (hb : b ≤ c) (hf : ∀ a ∈ s, f a ≤ c) : s.fold max b f ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert x s hx ih =>
    rw [Finset.fold_insert hx]
    exact max_le (hf x (Finset.mem_insert_self x s))
      (ih (fun a ha => hf a (Finset.mem_insert_of_mem ha)))

lemma maxDrop_nonneg {K T : ℕ} (μ : Fin K → Fin T → ℝ) (n : ℕ) : 0 ≤ maxDrop μ n := by
  unfold maxDrop
  split_ifs with h
  · exact le_fold_max_init _ _ _
  · exact le_rfl

lemma sub_le_maxDrop {K T : ℕ} (μ : Fin K → Fin T → ℝ) {n : ℕ} (h : n + 1 < T) (i : Fin K) :
    μ i ⟨n, Nat.lt_of_succ_lt h⟩ - μ i ⟨n + 1, h⟩ ≤ maxDrop μ n := by
  unfold maxDrop
  rw [dif_pos h]
  exact apply_le_fold_max Finset.univ (0 : ℝ)
    (fun i : Fin K => μ i ⟨n, Nat.lt_of_succ_lt h⟩ - μ i ⟨n + 1, h⟩) (Finset.mem_univ i)

lemma maxDrop_le {K T : ℕ} (μ : Fin K → Fin T → ℝ) {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ (h : n + 1 < T) (i : Fin K),
      μ i ⟨n, Nat.lt_of_succ_lt h⟩ - μ i ⟨n + 1, h⟩ ≤ B) :
    maxDrop μ n ≤ B := by
  unfold maxDrop
  split_ifs with h
  · exact fold_max_le _ _ _ _ hB (fun i _ => hle h i)
  · exact hB

lemma maxDrop_eq_sup' {K T : ℕ} (hK : 0 < K) {μ : Fin K → Fin T → ℝ}
    (hant : ∀ i, Antitone (μ i)) {n : ℕ} (h : n + 1 < T) :
    maxDrop μ n =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
        (fun i : Fin K => μ i ⟨n, Nat.lt_of_succ_lt h⟩ - μ i ⟨n + 1, h⟩) := by
  apply le_antisymm
  · refine maxDrop_le μ ?_ ?_
    · have h0 : (0 : ℝ) ≤ μ ⟨0, hK⟩ ⟨n, Nat.lt_of_succ_lt h⟩ - μ ⟨0, hK⟩ ⟨n + 1, h⟩ :=
        sub_nonneg.mpr (hant ⟨0, hK⟩ (Nat.le_succ n))
      exact le_trans h0 (Finset.le_sup' (f := fun i : Fin K =>
        μ i ⟨n, Nat.lt_of_succ_lt h⟩ - μ i ⟨n + 1, h⟩) (Finset.mem_univ ⟨0, hK⟩))
    · intro _ i
      exact Finset.le_sup' (f := fun i : Fin K =>
        μ i ⟨n, Nat.lt_of_succ_lt h⟩ - μ i ⟨n + 1, h⟩) (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ (fun i _ => sub_le_maxDrop μ h i)

lemma variation_nonneg {K T : ℕ} (μ : Fin K → Fin T → ℝ) : 0 ≤ variation μ :=
  Finset.sum_nonneg (fun n _ => maxDrop_nonneg μ n)

structure RottingInstance (K T : ℕ) (v : ℝ) where
  μ : Fin K → Fin T → ℝ
  P : Fin K → Fin T → Measure ℝ
  prob : ∀ i n, IsProbabilityMeasure (P i n)
  mem_Icc : ∀ i n, μ i n ∈ Set.Icc (0 : ℝ) 1
  antitone : ∀ i, Antitone (μ i)
  mean_eq : ∀ i n, ∫ x, x ∂(P i n) = μ i n
  subgaussian : ∀ i n, HasSubgaussianMGF (fun x => x - μ i n) 1 (P i n)
  variation_le : variation μ ≤ v

attribute [instance] RottingInstance.prob

lemma hasSubgaussianMGF_dirac_zero : HasSubgaussianMGF (fun x : ℝ => x - 0) 1 (Measure.dirac 0) where
  integrable_exp_mul t := by
    simp [integrable_dirac]
  mgf_le t := by
    rw [mgf, integral_dirac]
    simp only [sub_zero, mul_zero, Real.exp_zero, NNReal.coe_one, one_mul]
    exact Real.one_le_exp (by positivity)

def zeroInstance (K T : ℕ) {v : ℝ} (hv : 0 ≤ v) : RottingInstance K T v where
  μ := fun _ _ => 0
  P := fun _ _ => Measure.dirac 0
  prob := fun _ _ => inferInstance
  mem_Icc := fun _ _ => ⟨le_rfl, zero_le_one⟩
  antitone := fun _ _ _ _ => le_rfl
  mean_eq := fun _ _ => by simp
  subgaussian := fun _ _ => hasSubgaussianMGF_dirac_zero
  variation_le := by
    have h0 : variation (fun (_ : Fin K) (_ : Fin T) => (0 : ℝ)) = 0 := by
      unfold variation
      apply Finset.sum_eq_zero
      intro n _
      apply le_antisymm
      · exact maxDrop_le _ le_rfl (fun _ _ => by norm_num)
      · exact maxDrop_nonneg _ n
    rw [h0]
    exact hv

lemma RottingInstance.integrable_reward {K T : ℕ} {v : ℝ} (ν : RottingInstance K T v)
    (i : Fin K) (n : Fin T) : Integrable (fun x : ℝ => x) (ν.P i n) := by
  have h1 := (ν.subgaussian i n).integrable_exp_mul 1
  have h2 := (ν.subgaussian i n).integrable_exp_mul (-1)
  have hsub : Integrable (fun x : ℝ => x - ν.μ i n) (ν.P i n) := by
    refine Integrable.mono' (h1.add h2) (ν.subgaussian i n).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    have hpos : x - ν.μ i n ≤ Real.exp (1 * (x - ν.μ i n)) := by
      rw [one_mul]
      linarith [Real.add_one_le_exp (x - ν.μ i n)]
    have hneg : -(x - ν.μ i n) ≤ Real.exp ((-1) * (x - ν.μ i n)) := by
      rw [neg_one_mul]
      linarith [Real.add_one_le_exp (-(x - ν.μ i n))]
    have he1 : 0 ≤ Real.exp (1 * (x - ν.μ i n)) := (Real.exp_pos _).le
    have he2 : 0 ≤ Real.exp ((-1) * (x - ν.μ i n)) := (Real.exp_pos _).le
    rw [abs_le]
    constructor <;> linarith
  have hadd := hsub.add (integrable_const (ν.μ i n))
  exact hadd.congr (Filter.Eventually.of_forall (fun x => by simp))

lemma RottingInstance.integral_norm_reward_le {K T : ℕ} {v : ℝ} (ν : RottingInstance K T v)
    (i : Fin K) (n : Fin T) :
    ∫ x, ‖x‖ ∂(ν.P i n) ≤ 1 + 2 * Real.exp (1 / 2) := by
  have h1 := (ν.subgaussian i n).integrable_exp_mul 1
  have h2 := (ν.subgaussian i n).integrable_exp_mul (-1)
  have hm1 := (ν.subgaussian i n).mgf_le 1
  have hm2 := (ν.subgaussian i n).mgf_le (-1)
  simp only [mgf, NNReal.coe_one, one_mul, one_pow, neg_sq] at hm1 hm2
  have hbound : ∀ x : ℝ, ‖x‖ ≤ 1 + (Real.exp (1 * (x - ν.μ i n)) + Real.exp ((-1) * (x - ν.μ i n))) := by
    intro x
    rw [Real.norm_eq_abs]
    have hμ0 : 0 ≤ ν.μ i n := (ν.mem_Icc i n).1
    have hμ1 : ν.μ i n ≤ 1 := (ν.mem_Icc i n).2
    have hpos : x - ν.μ i n ≤ Real.exp (1 * (x - ν.μ i n)) := by
      rw [one_mul]
      linarith [Real.add_one_le_exp (x - ν.μ i n)]
    have hneg : -(x - ν.μ i n) ≤ Real.exp ((-1) * (x - ν.μ i n)) := by
      rw [neg_one_mul]
      linarith [Real.add_one_le_exp (-(x - ν.μ i n))]
    have he1 : 0 ≤ Real.exp (1 * (x - ν.μ i n)) := (Real.exp_pos _).le
    have he2 : 0 ≤ Real.exp ((-1) * (x - ν.μ i n)) := (Real.exp_pos _).le
    rw [abs_le]
    constructor <;> linarith
  have h12 : Integrable (fun x : ℝ => Real.exp (1 * (x - ν.μ i n)) + Real.exp ((-1) * (x - ν.μ i n)))
      (ν.P i n) := h1.add h2
  have hint_rhs : Integrable (fun x : ℝ =>
      (1 : ℝ) + (Real.exp (1 * (x - ν.μ i n)) + Real.exp ((-1) * (x - ν.μ i n)))) (ν.P i n) :=
    (integrable_const 1).add h12
  calc ∫ x, ‖x‖ ∂(ν.P i n)
      ≤ ∫ x, ((1 : ℝ) + (Real.exp (1 * (x - ν.μ i n)) + Real.exp ((-1) * (x - ν.μ i n)))) ∂(ν.P i n) :=
        integral_mono (ν.integrable_reward i n).norm hint_rhs hbound
    _ = (∫ _ : ℝ, (1 : ℝ) ∂(ν.P i n)) +
          ((∫ x, Real.exp (1 * (x - ν.μ i n)) ∂(ν.P i n)) +
           (∫ x, Real.exp ((-1) * (x - ν.μ i n)) ∂(ν.P i n))) := by
        rw [integral_add (integrable_const 1) h12, integral_add h1 h2]
    _ ≤ 1 + (Real.exp (1 / 2) + Real.exp (1 / 2)) := by
        have h1' : ∫ x, Real.exp (1 * (x - ν.μ i n)) ∂(ν.P i n) ≤ Real.exp (1 / 2) := by
          simpa only [one_mul] using hm1
        have h2' : ∫ x, Real.exp ((-1) * (x - ν.μ i n)) ∂(ν.P i n) ≤ Real.exp (1 / 2) := by
          simpa only [neg_one_mul] using hm2
        simp only [integral_const, smul_eq_mul, mul_one, Measure.real, measure_univ,
          ENNReal.toReal_one]
        linarith
    _ = 1 + 2 * Real.exp (1 / 2) := by ring

-- Section 3: Nested histories, coordinates, counts, and piecewise measurability.

abbrev Hist (K : ℕ) : ℕ → Type
  | 0 => Unit
  | t + 1 => Hist K t × (Fin K × ℝ)

instance instMeasurableSpaceHist (K : ℕ) : (t : ℕ) → MeasurableSpace (Hist K t)
  | 0 => (inferInstance : MeasurableSpace Unit)
  | t + 1 => @Prod.instMeasurableSpace (Hist K t) (Fin K × ℝ) (instMeasurableSpaceHist K t) inferInstance

def histPrefix {K : ℕ} : {t s : ℕ} → s ≤ t → Hist K t → Hist K s
  | 0, 0, _, h => h
  | t + 1, s, hst, (h, ix) =>
    if hEq : s = t + 1 then
      hEq ▸ (h, ix)
    else
      histPrefix (Nat.le_of_lt_succ (lt_of_le_of_ne hst hEq)) h

lemma histPrefix_refl {K t : ℕ} (h : Hist K t) : histPrefix le_rfl h = h := by
  cases t with
  | zero => rfl
  | succ t => simp [histPrefix]

lemma histPrefix_succ_le {K t s : ℕ} (hst : s ≤ t) (h : Hist K t) (ix : Fin K × ℝ) :
    histPrefix (Nat.le_trans hst (Nat.le_succ t)) (h, ix) = histPrefix hst h := by
  have hne : s ≠ t + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hst)
  simp [histPrefix, hne]

lemma histPrefix_succ {K t : ℕ} (h : Hist K t) (ix : Fin K × ℝ) :
    histPrefix (Nat.le_succ t) (h, ix) = h := by
  rw [histPrefix_succ_le le_rfl, histPrefix_refl]

lemma histPrefix_trans {K t s r : ℕ} (hrs : r ≤ s) (hst : s ≤ t) (h : Hist K t) :
    histPrefix hrs (histPrefix hst h) = histPrefix (hrs.trans hst) h := by
  induction t with
  | zero =>
    have hs : s = 0 := Nat.eq_zero_of_le_zero hst
    have hr : r = 0 := Nat.eq_zero_of_le_zero (hrs.trans hst)
    subst hs; subst hr; rfl
  | succ t ih =>
    rcases h with ⟨h, ix⟩
    by_cases hEq : s = t + 1
    · subst hEq
      rw [histPrefix_refl]
    · have hst' : s ≤ t := Nat.le_of_lt_succ (lt_of_le_of_ne hst hEq)
      rw [histPrefix_succ_le hst', histPrefix_succ_le (hrs.trans hst'), ih hst' h]

lemma measurable_histPrefix {K : ℕ} :
    ∀ {t s : ℕ} (hst : s ≤ t), Measurable (histPrefix (K := K) hst)
  | 0, 0, _ => measurable_id
  | t + 1, s, hst => by
    by_cases hEq : s = t + 1
    · subst hEq
      have : histPrefix (K := K) (le_refl (t + 1)) = id := funext histPrefix_refl
      rw [this]
      exact measurable_id
    · have hst' : s ≤ t := Nat.le_of_lt_succ (lt_of_le_of_ne hst hEq)
      have : histPrefix (K := K) hst = fun p : Hist K (t + 1) => histPrefix hst' p.1 := by
        funext ⟨h, ix⟩
        exact histPrefix_succ_le hst' h ix
      rw [this]
      exact (measurable_histPrefix hst').comp measurable_fst

def histAction {K : ℕ} : {t : ℕ} → Hist K t → Fin t → Fin K
  | 0, _, s => Fin.elim0 s
  | _ + 1, (h, (a, _)), s => Fin.lastCases a (histAction h) s

def histReward {K : ℕ} : {t : ℕ} → Hist K t → Fin t → ℝ
  | 0, _, s => Fin.elim0 s
  | _ + 1, (h, (_, x)), s => Fin.lastCases x (histReward h) s

def histActions {K t : ℕ} (h : Hist K t) : Fin t → Fin K := histAction h
def histRewards {K t : ℕ} (h : Hist K t) : Fin t → ℝ := histReward h

lemma histAction_succ_last {K t : ℕ} (h : Hist K t) (a : Fin K) (x : ℝ) :
    histAction (h, (a, x)) (Fin.last t) = a := by
  simp [histAction]

lemma histAction_succ_castSucc {K t : ℕ} (h : Hist K t) (a : Fin K) (x : ℝ) (s : Fin t) :
    histAction (h, (a, x)) s.castSucc = histAction h s := by
  simp [histAction]

lemma histReward_succ_last {K t : ℕ} (h : Hist K t) (a : Fin K) (x : ℝ) :
    histReward (h, (a, x)) (Fin.last t) = x := by
  simp [histReward]

lemma histReward_succ_castSucc {K t : ℕ} (h : Hist K t) (a : Fin K) (x : ℝ) (s : Fin t) :
    histReward (h, (a, x)) s.castSucc = histReward h s := by
  simp [histReward]

lemma histAction_prefix {K : ℕ} :
    ∀ {t s : ℕ} (hst : s ≤ t) (h : Hist K t) (u : Fin s),
      histAction (histPrefix hst h) u = histAction h (Fin.castLE hst u)
  | 0, 0, _, _, u => Fin.elim0 u
  | t + 1, s, hst, (h, (a, x)), u => by
    by_cases hEq : s = t + 1
    · subst hEq
      simp [histPrefix_refl]
    · have hst' : s ≤ t := Nat.le_of_lt_succ (lt_of_le_of_ne hst hEq)
      rw [histPrefix_succ_le hst', histAction_prefix hst' h u]
      have hcast : Fin.castLE hst u = (Fin.castLE hst' u).castSucc := by
        ext; rfl
      rw [hcast, histAction_succ_castSucc]

lemma histReward_prefix {K : ℕ} :
    ∀ {t s : ℕ} (hst : s ≤ t) (h : Hist K t) (u : Fin s),
      histReward (histPrefix hst h) u = histReward h (Fin.castLE hst u)
  | 0, 0, _, _, u => Fin.elim0 u
  | t + 1, s, hst, (h, (a, x)), u => by
    by_cases hEq : s = t + 1
    · subst hEq
      simp [histPrefix_refl]
    · have hst' : s ≤ t := Nat.le_of_lt_succ (lt_of_le_of_ne hst hEq)
      rw [histPrefix_succ_le hst', histReward_prefix hst' h u]
      have hcast : Fin.castLE hst u = (Fin.castLE hst' u).castSucc := by
        ext; rfl
      rw [hcast, histReward_succ_castSucc]

lemma measurable_histAction {K : ℕ} :
    ∀ {t : ℕ} (s : Fin t), Measurable (fun h : Hist K t => histAction h s)
  | 0, s => Fin.elim0 s
  | t + 1, s => by
    refine Fin.lastCases ?_ ?_ s
    · have : (fun p : Hist K (t + 1) => histAction p (Fin.last t)) = fun p => p.2.1 := by
        funext ⟨h, (a, x)⟩; exact histAction_succ_last h a x
      rw [this]
      exact measurable_fst.comp measurable_snd
    · intro u
      have : (fun p : Hist K (t + 1) => histAction p u.castSucc) = fun p => histAction p.1 u := by
        funext ⟨h, (a, x)⟩; exact histAction_succ_castSucc h a x u
      rw [this]
      exact (measurable_histAction u).comp measurable_fst

lemma measurable_histReward {K : ℕ} :
    ∀ {t : ℕ} (s : Fin t), Measurable (fun h : Hist K t => histReward h s)
  | 0, s => Fin.elim0 s
  | t + 1, s => by
    refine Fin.lastCases ?_ ?_ s
    · have : (fun p : Hist K (t + 1) => histReward p (Fin.last t)) = fun p => p.2.2 := by
        funext ⟨h, (a, x)⟩; exact histReward_succ_last h a x
      rw [this]
      exact measurable_snd.comp measurable_snd
    · intro u
      have : (fun p : Hist K (t + 1) => histReward p u.castSucc) = fun p => histReward p.1 u := by
        funext ⟨h, (a, x)⟩; exact histReward_succ_castSucc h a x u
      rw [this]
      exact (measurable_histReward u).comp measurable_fst

lemma measurable_histActions {K t : ℕ} : Measurable (histActions (K := K) (t := t)) :=
  measurable_pi_lambda _ (fun s => measurable_histAction s)

lemma measurable_histRewards {K t : ℕ} : Measurable (histRewards (K := K) (t := t)) :=
  measurable_pi_lambda _ (fun s => measurable_histReward s)

lemma measurable_of_piecewise_actions {K t : ℕ} {α : Type*} [MeasurableSpace α]
    {f : Hist K t → α}
    (hf : ∀ a : Fin t → Fin K, ∃ g : Hist K t → α, Measurable g ∧
      ∀ h, histActions h = a → f h = g h) :
    Measurable f := by
  classical
  choose g hg_meas hg_eq using hf
  intro s hs
  have hpre : f ⁻¹' s = ⋃ a : Fin t → Fin K,
      ((histActions ⁻¹' {a}) ∩ (g a ⁻¹' s)) := by
    ext h
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro hh
      refine ⟨histActions h, rfl, ?_⟩
      rwa [← hg_eq (histActions h) h rfl]
    · rintro ⟨a, ha, hga⟩
      rwa [hg_eq a h ha]
  rw [hpre]
  refine MeasurableSet.iUnion (fun a => ?_)
  exact (measurable_histActions (MeasurableSet.singleton a)).inter (hg_meas a hs)

-- Section 4: Sequence counts, block counts, and optimal deterministic sequence value J_star.

def armCountTotal {K t : ℕ} (a : Fin t → Fin K) (i : Fin K) : ℕ :=
  (Finset.univ.filter (fun s : Fin t => a s = i)).card

def armCountUpTo {K t : ℕ} (a : Fin t → Fin K) (s : Fin t) (i : Fin K) : ℕ :=
  (Finset.univ.filter (fun u : Fin t => u ≤ s ∧ a u = i)).card

def blockCountTotal {K t : ℕ} (C : BlockPartition K) (a : Fin t → Fin K) (j : Fin C.M) : ℕ :=
  (Finset.univ.filter (fun s : Fin t => C.block (a s) = j)).card

def seqBlockCountBefore {K t : ℕ} (C : BlockPartition K) (a : Fin t → Fin K) (s : Fin t) : ℕ :=
  (Finset.univ.filter (fun u : Fin t => u < s ∧ C.block (a u) = C.block (a s))).card

lemma blockCountTotal_le {K t : ℕ} (C : BlockPartition K) (a : Fin t → Fin K) (j : Fin C.M) :
    blockCountTotal C a j ≤ t := by
  simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin t)) (fun s => C.block (a s) = j))

lemma seqBlockCountBefore_lt {K t : ℕ} (C : BlockPartition K) (a : Fin t → Fin K) (s : Fin t) :
    seqBlockCountBefore C a s < t := by
  have hsub :
      Finset.univ.filter (fun u : Fin t => u < s ∧ C.block (a u) = C.block (a s)) ⊆
        Finset.univ.filter (fun u : Fin t => u < s) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.1
  have hlt : (Finset.univ.filter (fun u : Fin t => u < s)).card < t := by
    have hnot : s ∉ Finset.univ.filter (fun u : Fin t => u < s) := by simp
    have hss : Finset.univ.filter (fun u : Fin t => u < s) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun hEq => hnot ?_⟩
      rw [hEq]
      exact Finset.mem_univ s
    simpa using Finset.card_lt_card hss
  exact lt_of_le_of_lt (Finset.card_le_card hsub) hlt

def seqBlockCountIdx {K t : ℕ} (C : BlockPartition K) (a : Fin t → Fin K) (s : Fin t) : Fin t :=
  ⟨seqBlockCountBefore C a s, seqBlockCountBefore_lt C a s⟩

lemma seqBlockCountBefore_eq_prefix_blockCount {K T : ℕ} (C : BlockPartition K)
    (h : Hist K T) (t : Fin T) :
    seqBlockCountBefore C (histActions h) t =
      blockCountTotal C (histActions (histPrefix t.isLt.le h)) (C.block (histAction h t)) := by
  classical
  unfold seqBlockCountBefore blockCountTotal
  refine Finset.card_bij (fun (u : Fin T) (hu : u ∈ _) =>
      (⟨u.val, (Finset.mem_filter.mp hu).2.1⟩ : Fin t.val)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have hact := histAction_prefix t.isLt.le h ⟨u.val, hu.1⟩
    simpa [histActions, Fin.castLE] using hact.symm ▸ hu.2
  · intro u₁ _ u₂ _ hEq
    ext
    simpa using congrArg Fin.val hEq
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨Fin.castLE t.isLt.le u, ?_, by ext; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨u.isLt, ?_⟩
    have hact := histAction_prefix t.isLt.le h u
    simpa [histActions] using hact ▸ hu

def seqTotalMean {K T : ℕ} (C : BlockPartition K) (μ : Fin K → Fin T → ℝ)
    (a : Fin T → Fin K) : ℝ :=
  ∑ t : Fin T, μ (a t) (seqBlockCountIdx C a t)

def J_star {K T : ℕ} (C : BlockPartition K) (μ : Fin K → Fin T → ℝ) : ℝ :=
  ⨆ a : Fin T → Fin K, seqTotalMean C μ a

lemma seqTotalMean_le_J_star {K T : ℕ} (C : BlockPartition K) (μ : Fin K → Fin T → ℝ)
    (a : Fin T → Fin K) : seqTotalMean C μ a ≤ J_star C μ :=
  le_ciSup (Set.finite_range (seqTotalMean C μ)).bddAbove a

lemma exists_seqTotalMean_eq_J_star {K T : ℕ} (hK : 0 < K) (C : BlockPartition K)
    (μ : Fin K → Fin T → ℝ) : ∃ a : Fin T → Fin K, seqTotalMean C μ a = J_star C μ := by
  haveI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  exact exists_eq_ciSup_of_finite

lemma seqTotalMean_nonneg {K T : ℕ} (C : BlockPartition K) {μ : Fin K → Fin T → ℝ}
    (hμ : ∀ i n, 0 ≤ μ i n) (a : Fin T → Fin K) : 0 ≤ seqTotalMean C μ a :=
  Finset.sum_nonneg (fun _ _ => hμ _ _)

lemma seqTotalMean_le_T {K T : ℕ} (C : BlockPartition K) {μ : Fin K → Fin T → ℝ}
    (hμ : ∀ i n, μ i n ≤ 1) (a : Fin T → Fin K) : seqTotalMean C μ a ≤ (T : ℝ) := by
  calc seqTotalMean C μ a
      ≤ ∑ _ : Fin T, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => hμ _ _)
    _ = (T : ℝ) := by simp

lemma J_star_le_T {K T : ℕ} (hK : 0 < K) (C : BlockPartition K) {μ : Fin K → Fin T → ℝ}
    (hμ : ∀ i n, μ i n ≤ 1) : J_star C μ ≤ (T : ℝ) := by
  obtain ⟨a, ha⟩ := exists_seqTotalMean_eq_J_star hK C μ
  rw [← ha]
  exact seqTotalMean_le_T C hμ a

-- Section 5: Causal randomized policies, trajectory measure, regret, and minimax R_star.

structure CausalPolicy (K T : ℕ) where
  actionKernel : (t : ℕ) → t < T → Kernel (Hist K t) (Fin K)
  markov : ∀ t ht, IsMarkovKernel (actionKernel t ht)

attribute [instance] CausalPolicy.markov

def deterministicPolicy {K T : ℕ} (f : (t : ℕ) → t < T → Hist K t → Fin K)
    (hf : ∀ t ht, Measurable (f t ht)) : CausalPolicy K T where
  actionKernel t ht := Kernel.deterministic (f t ht) (hf t ht)
  markov _ _ := inferInstance

def constPolicy {K T : ℕ} (hK : 0 < K) : CausalPolicy K T :=
  deterministicPolicy (fun _ _ _ => ⟨0, hK⟩) (fun _ _ => measurable_const)

def triggerIdx {K T : ℕ} (C : BlockPartition K) (t : ℕ) (ht : t < T) (p : Hist K t × Fin K) :
    Fin K × Fin T :=
  (p.2, ⟨blockCountTotal C (histActions p.1) (C.block p.2),
    lt_of_le_of_lt (blockCountTotal_le C (histActions p.1) (C.block p.2)) ht⟩)

lemma measurable_triggerIdx {K T : ℕ} (C : BlockPartition K) (t : ℕ) (ht : t < T) :
    Measurable (triggerIdx C t ht) := by
  have h1 : Measurable (fun p : Hist K t × Fin K => (histActions p.1, p.2)) :=
    (measurable_histActions.comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable (fun q : (Fin t → Fin K) × Fin K =>
      (q.2, (⟨blockCountTotal C q.1 (C.block q.2),
        lt_of_le_of_lt (blockCountTotal_le C q.1 (C.block q.2)) ht⟩ : Fin T))) :=
    measurable_of_countable _
  exact h2.comp h1

def rewardKernel {K T : ℕ} {v : ℝ} (C : BlockPartition K) (ν : RottingInstance K T v)
    (t : ℕ) (ht : t < T) : Kernel (Hist K t × Fin K) ℝ :=
  (Kernel.ofFunOfCountable (fun q : Fin K × Fin T => ν.P q.1 q.2)).comap
    (triggerIdx C t ht) (measurable_triggerIdx C t ht)

instance instIsMarkovKernelRewardKernel {K T : ℕ} {v : ℝ}
    (C : BlockPartition K) (ν : RottingInstance K T v) (t : ℕ) (ht : t < T) :
    IsMarkovKernel (rewardKernel C ν t ht) := by
  unfold rewardKernel
  haveI : IsMarkovKernel (Kernel.ofFunOfCountable (fun q : Fin K × Fin T => ν.P q.1 q.2)) :=
    ⟨fun q => ν.prob q.1 q.2⟩
  infer_instance

lemma rewardKernel_apply {K T : ℕ} {v : ℝ} (C : BlockPartition K) (ν : RottingInstance K T v)
    (t : ℕ) (ht : t < T) (h : Hist K t) (i : Fin K) :
    rewardKernel C ν t ht (h, i) =
      ν.P i ⟨blockCountTotal C (histActions h) (C.block i),
        lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block i)) ht⟩ := by
  rfl

def stepKernel {K T : ℕ} {v : ℝ} (C : BlockPartition K) (π : CausalPolicy K T)
    (ν : RottingInstance K T v) (t : ℕ) (ht : t < T) : Kernel (Hist K t) (Fin K × ℝ) :=
  (π.actionKernel t ht) ⊗ₖ (rewardKernel C ν t ht)

instance instIsMarkovKernelStepKernel {K T : ℕ} {v : ℝ}
    (C : BlockPartition K) (π : CausalPolicy K T) (ν : RottingInstance K T v) (t : ℕ) (ht : t < T) :
    IsMarkovKernel (stepKernel C π ν t ht) := by
  unfold stepKernel
  infer_instance

def trajMeasureUpTo {K T : ℕ} {v : ℝ} (C : BlockPartition K) (π : CausalPolicy K T)
    (ν : RottingInstance K T v) : (t : ℕ) → t ≤ T → Measure (Hist K t)
  | 0, _ => Measure.dirac ()
  | t + 1, ht => (trajMeasureUpTo C π ν t (Nat.le_of_succ_le ht)) ⊗ₘ
      (stepKernel C π ν t ht)

instance instIsProbabilityMeasureTrajUpTo {K T : ℕ} {v : ℝ}
    (C : BlockPartition K) (π : CausalPolicy K T) (ν : RottingInstance K T v) :
    ∀ (t : ℕ) (ht : t ≤ T), IsProbabilityMeasure (trajMeasureUpTo C π ν t ht)
  | 0, _ => by
    unfold trajMeasureUpTo
    infer_instance
  | t + 1, ht => by
    unfold trajMeasureUpTo
    haveI := instIsProbabilityMeasureTrajUpTo C π ν t (Nat.le_of_succ_le ht)
    refine ⟨?_⟩
    rw [Measure.compProd_apply_univ, measure_univ]

def trajMeasure {K T : ℕ} {v : ℝ} (C : BlockPartition K) (π : CausalPolicy K T)
    (ν : RottingInstance K T v) : Measure (Hist K T) :=
  trajMeasureUpTo C π ν T le_rfl

instance instIsProbabilityMeasureTraj {K T : ℕ} {v : ℝ}
    (C : BlockPartition K) (π : CausalPolicy K T) (ν : RottingInstance K T v) :
    IsProbabilityMeasure (trajMeasure C π ν) :=
  instIsProbabilityMeasureTrajUpTo C π ν T le_rfl

lemma map_histPrefix_trajMeasureUpTo {K T : ℕ} {v : ℝ} (C : BlockPartition K)
    (π : CausalPolicy K T) (ν : RottingInstance K T v) :
    ∀ {t s : ℕ} (hst : s ≤ t) (ht : t ≤ T),
      (trajMeasureUpTo C π ν t ht).map (histPrefix hst) =
        trajMeasureUpTo C π ν s (hst.trans ht)
  | 0, 0, _, _ => by
    have : histPrefix (K := K) (le_refl 0) = id := funext histPrefix_refl
    rw [this, Measure.map_id]
  | t + 1, s, hst, ht => by
    by_cases hEq : s = t + 1
    · subst hEq
      have : histPrefix (K := K) (le_refl (t + 1)) = id := funext histPrefix_refl
      rw [this, Measure.map_id]
    · have hst' : s ≤ t := Nat.le_of_lt_succ (lt_of_le_of_ne hst hEq)
      have hcomp : histPrefix (K := K) hst = (histPrefix hst') ∘ Prod.fst := by
        funext ⟨h, ix⟩
        exact histPrefix_succ_le hst' h ix
      rw [hcomp, ← Measure.map_map (measurable_histPrefix hst') measurable_fst]
      conv_lhs => unfold trajMeasureUpTo
      change Measure.map (histPrefix hst') ((trajMeasureUpTo C π ν t (Nat.le_of_succ_le ht) ⊗ₘ
        stepKernel C π ν t ht).fst) = _
      rw [Measure.fst_compProd]
      exact map_histPrefix_trajMeasureUpTo C π ν hst' (Nat.le_of_succ_le ht)

lemma integral_histReward_last {K T : ℕ} {v : ℝ} (C : BlockPartition K)
    (π : CausalPolicy K T) (ν : RottingInstance K T v) (t : Fin T) :
    Integrable (fun h : Hist K (t.val + 1) => histReward h (Fin.last t.val))
      (trajMeasureUpTo C π ν (t.val + 1) t.isLt) ∧
    ∫ h : Hist K (t.val + 1), histReward h (Fin.last t.val)
        ∂(trajMeasureUpTo C π ν (t.val + 1) t.isLt) =
      ∫ h : Hist K (t.val + 1),
        ν.μ (histAction h (Fin.last t.val))
          ⟨blockCountTotal C (histActions (histPrefix (Nat.le_succ t.val) h))
            (C.block (histAction h (Fin.last t.val))),
            lt_of_le_of_lt (blockCountTotal_le C _ _) t.isLt⟩
        ∂(trajMeasureUpTo C π ν (t.val + 1) t.isLt) := by
  let μprev := trajMeasureUpTo C π ν t.val t.isLt.le
  let κ := stepKernel C π ν t.val t.isLt
  have hmeas_rew : Measurable (fun p : Hist K t.val × (Fin K × ℝ) => p.2.2) :=
    measurable_snd.comp measurable_snd
  have hmeas_mean : Measurable (fun p : Hist K t.val × (Fin K × ℝ) =>
      ν.μ p.2.1 ⟨blockCountTotal C (histActions p.1) (C.block p.2.1),
        lt_of_le_of_lt (blockCountTotal_le C (histActions p.1) (C.block p.2.1)) t.isLt⟩) := by
    have hq : Measurable (fun q : Fin K × Fin T => ν.μ q.1 q.2) := measurable_of_countable _
    exact hq.comp ((measurable_triggerIdx C t.val t.isLt).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hint_rew_step : ∀ h : Hist K t.val,
      Integrable (fun ix : Fin K × ℝ => ix.2) (κ h) ∧
      ∫ ix : Fin K × ℝ, ‖ix.2‖ ∂(κ h) ≤ 1 + 2 * Real.exp (1 / 2) ∧
      ∫ ix : Fin K × ℝ, ix.2 ∂(κ h) =
        ∫ ix : Fin K × ℝ, ν.μ ix.1
          ⟨blockCountTotal C (histActions h) (C.block ix.1),
            lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block ix.1)) t.isLt⟩ ∂(κ h) := by
    intro h
    have h_inner_int : ∀ i : Fin K, Integrable (fun x : ℝ => x) (rewardKernel C ν t.val t.isLt (h, i)) := by
      intro i
      rw [rewardKernel_apply]
      exact ν.integrable_reward i _
    have h_inner_norm : ∀ i : Fin K,
        ∫ x : ℝ, ‖x‖ ∂(rewardKernel C ν t.val t.isLt (h, i)) ≤ 1 + 2 * Real.exp (1 / 2) := by
      intro i
      rw [rewardKernel_apply]
      exact ν.integral_norm_reward_le i _
    have hκ_int : Integrable (fun ix : Fin K × ℝ => ix.2) (κ h) := by
      rw [show κ h = ((π.actionKernel t.val t.isLt) ⊗ₖ (rewardKernel C ν t.val t.isLt)) h from rfl]
      rw [ProbabilityTheory.integrable_compProd_iff (measurable_snd.aestronglyMeasurable)]
      refine ⟨Filter.Eventually.of_forall h_inner_int, ?_⟩
      refine Integrable.of_bound ?_ (1 + 2 * Real.exp (1 / 2)) ?_
      · exact (measurable_of_countable _).aestronglyMeasurable
      · refine Filter.Eventually.of_forall (fun i => ?_)
        rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
        exact h_inner_norm i
    refine ⟨hκ_int, ?_, ?_⟩
    · rw [show κ h = ((π.actionKernel t.val t.isLt) ⊗ₖ (rewardKernel C ν t.val t.isLt)) h from rfl]
      rw [ProbabilityTheory.integral_compProd hκ_int.norm]
      calc ∫ i, (∫ x, ‖x‖ ∂(rewardKernel C ν t.val t.isLt (h, i))) ∂(π.actionKernel t.val t.isLt h)
          ≤ ∫ _, (1 + 2 * Real.exp (1 / 2)) ∂(π.actionKernel t.val t.isLt h) := by
            refine integral_mono ?_ (integrable_const _) h_inner_norm
            refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
              (1 + 2 * Real.exp (1 / 2)) (Filter.Eventually.of_forall (fun i => ?_))
            rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
            exact h_inner_norm i
        _ = 1 + 2 * Real.exp (1 / 2) := by simp
    · have hmean_int : Integrable (fun ix : Fin K × ℝ =>
          ν.μ ix.1 ⟨blockCountTotal C (histActions h) (C.block ix.1),
            lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block ix.1)) t.isLt⟩) (κ h) := by
        refine Integrable.of_bound ?_ 1 ?_
        · exact ((measurable_of_countable (fun i : Fin K => ν.μ i
            ⟨blockCountTotal C (histActions h) (C.block i),
              lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block i)) t.isLt⟩)).comp
            measurable_fst).aestronglyMeasurable
        · refine Filter.Eventually.of_forall (fun ix => ?_)
          rw [Real.norm_of_nonneg (ν.mem_Icc _ _).1]
          exact (ν.mem_Icc _ _).2
      rw [show κ h = ((π.actionKernel t.val t.isLt) ⊗ₖ (rewardKernel C ν t.val t.isLt)) h from rfl]
      rw [ProbabilityTheory.integral_compProd hκ_int, ProbabilityTheory.integral_compProd hmean_int]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun i => ?_))
      dsimp only
      rw [rewardKernel_apply, ν.mean_eq]
      symm
      rw [show (fun _ : ℝ => ν.μ i ⟨blockCountTotal C (histActions h) (C.block i),
          lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block i)) t.isLt⟩) =
        fun _ : ℝ => ν.μ i ⟨blockCountTotal C (histActions h) (C.block i),
          lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block i)) t.isLt⟩ from rfl]
      rw [MeasureTheory.integral_const]
      simp [Measure.real]
  have hint_all : Integrable (fun p : Hist K t.val × (Fin K × ℝ) => p.2.2) (μprev ⊗ₘ κ) := by
    rw [Measure.integrable_compProd_iff hmeas_rew.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall (fun h => (hint_rew_step h).1), ?_⟩
    have hsm : AEStronglyMeasurable (fun h => ∫ ix, ‖ix.2‖ ∂(κ h)) μprev :=
      (hmeas_rew.norm.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable
    refine Integrable.of_bound hsm (1 + 2 * Real.exp (1 / 2)) (Filter.Eventually.of_forall (fun h => ?_))
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (hint_rew_step h).2.1
  have hint_mean_all : Integrable (fun p : Hist K t.val × (Fin K × ℝ) =>
      ν.μ p.2.1 ⟨blockCountTotal C (histActions p.1) (C.block p.2.1),
        lt_of_le_of_lt (blockCountTotal_le C (histActions p.1) (C.block p.2.1)) t.isLt⟩)
      (μprev ⊗ₘ κ) := by
    refine Integrable.of_bound hmeas_mean.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun p => ?_))
    rw [Real.norm_of_nonneg (ν.mem_Icc _ _).1]
    exact (ν.mem_Icc _ _).2
  have heq_rew : (fun h : Hist K (t.val + 1) => histReward h (Fin.last t.val)) =
      (fun p : Hist K t.val × (Fin K × ℝ) => p.2.2) := by
    funext ⟨h, (a, x)⟩
    exact histReward_succ_last h a x
  have heq_mean : (fun h : Hist K (t.val + 1) =>
      ν.μ (histAction h (Fin.last t.val))
        ⟨blockCountTotal C (histActions (histPrefix (Nat.le_succ t.val) h))
          (C.block (histAction h (Fin.last t.val))),
          lt_of_le_of_lt (blockCountTotal_le C _ _) t.isLt⟩) =
      (fun p : Hist K t.val × (Fin K × ℝ) =>
        ν.μ p.2.1 ⟨blockCountTotal C (histActions p.1) (C.block p.2.1),
          lt_of_le_of_lt (blockCountTotal_le C (histActions p.1) (C.block p.2.1)) t.isLt⟩) := by
    funext ⟨h, (a, x)⟩
    rw [histAction_succ_last, histPrefix_succ]
  have hmeas_eq : trajMeasureUpTo C π ν (t.val + 1) t.isLt = μprev ⊗ₘ κ := rfl
  rw [hmeas_eq, heq_rew, heq_mean]
  refine ⟨hint_all, ?_⟩
  rw [Measure.integral_compProd hint_all, Measure.integral_compProd hint_mean_all]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun h => (hint_rew_step h).2.2))

lemma integrable_histReward_traj {K T : ℕ} {v : ℝ} (C : BlockPartition K)
    (π : CausalPolicy K T) (ν : RottingInstance K T v) (t : Fin T) :
    Integrable (fun h : Hist K T => histReward h t) (trajMeasure C π ν) ∧
    ∫ h : Hist K T, histReward h t ∂(trajMeasure C π ν) =
      ∫ h : Hist K T, ν.μ (histAction h t) (seqBlockCountIdx C (histActions h) t)
        ∂(trajMeasure C π ν) := by
  have hmap := map_histPrefix_trajMeasureUpTo C π ν (t := T) (s := t.val + 1) t.isLt le_rfl
  have hstep := integral_histReward_last C π ν t
  have hrew_comp : (fun h : Hist K T => histReward h t) =
      (fun h' : Hist K (t.val + 1) => histReward h' (Fin.last t.val)) ∘ histPrefix t.isLt := by
    funext h
    simp only [Function.comp_apply]
    rw [histReward_prefix t.isLt h (Fin.last t.val)]
    congr 1
  have hmean_comp : (fun h : Hist K T =>
      ν.μ (histAction h t) (seqBlockCountIdx C (histActions h) t)) =
      (fun h' : Hist K (t.val + 1) =>
        ν.μ (histAction h' (Fin.last t.val))
          ⟨blockCountTotal C (histActions (histPrefix (Nat.le_succ t.val) h'))
            (C.block (histAction h' (Fin.last t.val))),
            lt_of_le_of_lt (blockCountTotal_le C _ _) t.isLt⟩) ∘ histPrefix t.isLt := by
    funext h
    simp only [Function.comp_apply]
    have hact : histAction (histPrefix t.isLt h) (Fin.last t.val) = histAction h t := by
      rw [histAction_prefix t.isLt h (Fin.last t.val)]
      congr 1
    have hpre : histPrefix (Nat.le_succ t.val) (histPrefix t.isLt h) = histPrefix t.isLt.le h :=
      histPrefix_trans (Nat.le_succ t.val) t.isLt h
    rw [hact, hpre]
    congr 1
    ext
    exact seqBlockCountBefore_eq_prefix_blockCount C h t
  have hmeas_rew' : AEStronglyMeasurable
      (fun h' : Hist K (t.val + 1) => histReward h' (Fin.last t.val))
      ((trajMeasure C π ν).map (histPrefix t.isLt)) := by
    rw [trajMeasure, hmap]
    exact hstep.1.aestronglyMeasurable
  have hint_T : Integrable (fun h : Hist K T => histReward h t) (trajMeasure C π ν) := by
    rw [hrew_comp]
    refine (integrable_map_measure hmeas_rew' (measurable_histPrefix t.isLt).aemeasurable).mp ?_
    rw [trajMeasure, hmap]
    exact hstep.1
  refine ⟨hint_T, ?_⟩
  have h1 : ∫ h : Hist K T, histReward h t ∂(trajMeasure C π ν) =
      ∫ h' : Hist K (t.val + 1), histReward h' (Fin.last t.val)
        ∂((trajMeasure C π ν).map (histPrefix t.isLt)) := by
    rw [integral_map (measurable_histPrefix t.isLt).aemeasurable hmeas_rew']
    exact congrArg (integral (trajMeasure C π ν)) hrew_comp
  rw [h1, trajMeasure, hmap, hstep.2]
  have hmeas_mean' : AEStronglyMeasurable
      (fun h' : Hist K (t.val + 1) =>
        ν.μ (histAction h' (Fin.last t.val))
          ⟨blockCountTotal C (histActions (histPrefix (Nat.le_succ t.val) h'))
            (C.block (histAction h' (Fin.last t.val))),
            lt_of_le_of_lt (blockCountTotal_le C _ _) t.isLt⟩)
      ((trajMeasure C π ν).map (histPrefix t.isLt)) := by
    refine ((measurable_of_countable (fun a : Fin (t.val + 1) → Fin K =>
      ν.μ (a (Fin.last t.val))
        ⟨blockCountTotal C (fun u : Fin t.val => a u.castSucc) (C.block (a (Fin.last t.val))),
          lt_of_le_of_lt (blockCountTotal_le C _ _) t.isLt⟩)).comp
      measurable_histActions).aestronglyMeasurable.congr ?_
    refine Filter.Eventually.of_forall (fun h' => ?_)
    have hact_pre : histActions (histPrefix (Nat.le_succ t.val) h') =
        fun u : Fin t.val => histActions h' u.castSucc := by
      funext u
      exact histAction_prefix (Nat.le_succ t.val) h' u
    simp only [Function.comp_apply, hact_pre]
    rfl
  rw [← hmap, ← trajMeasure, integral_map (measurable_histPrefix t.isLt).aemeasurable hmeas_mean']
  exact congrArg (integral (trajMeasure C π ν)) hmean_comp.symm

def expectedTotalReward {K T : ℕ} {v : ℝ} (C : BlockPartition K) (π : CausalPolicy K T)
    (ν : RottingInstance K T v) : ℝ :=
  ∫ h : Hist K T, (∑ t : Fin T, histReward h t) ∂(trajMeasure C π ν)

def regret {K T : ℕ} {v : ℝ} (C : BlockPartition K) (π : CausalPolicy K T)
    (ν : RottingInstance K T v) : ℝ :=
  J_star C ν.μ - expectedTotalReward C π ν

def worstRegret {K T : ℕ} (C : BlockPartition K) (v : ℝ) (π : CausalPolicy K T) : ℝ :=
  ⨆ ν : RottingInstance K T v, regret C π ν

def R_star {K : ℕ} (C : BlockPartition K) (T : ℕ) (v : ℝ) : ℝ :=
  ⨅ π : CausalPolicy K T, worstRegret C v π

lemma integrable_seqTotalMean_traj {K T : ℕ} {v : ℝ} (C : BlockPartition K)
    (π : CausalPolicy K T) (ν : RottingInstance K T v) :
    Integrable (fun h : Hist K T => seqTotalMean C ν.μ (histActions h)) (trajMeasure C π ν) := by
  have hmeas : Measurable (fun h : Hist K T => seqTotalMean C ν.μ (histActions h)) :=
    (measurable_of_countable (seqTotalMean C ν.μ)).comp measurable_histActions
  refine Integrable.of_bound hmeas.aestronglyMeasurable (T : ℝ) (Filter.Eventually.of_forall (fun h => ?_))
  rw [Real.norm_of_nonneg (seqTotalMean_nonneg C (fun i n => (ν.mem_Icc i n).1) _)]
  exact seqTotalMean_le_T C (fun i n => (ν.mem_Icc i n).2) _

lemma expectedTotalReward_eq_integral_seqTotalMean {K T : ℕ} {v : ℝ} (C : BlockPartition K)
    (π : CausalPolicy K T) (ν : RottingInstance K T v) :
    expectedTotalReward C π ν =
      ∫ h : Hist K T, seqTotalMean C ν.μ (histActions h) ∂(trajMeasure C π ν) := by
  unfold expectedTotalReward seqTotalMean
  rw [integral_finset_sum _ (fun t _ => (integrable_histReward_traj C π ν t).1)]
  have hint_m : ∀ t : Fin T, Integrable
      (fun h : Hist K T => ν.μ (histActions h t) (seqBlockCountIdx C (histActions h) t))
      (trajMeasure C π ν) := by
    intro t
    have hm : Measurable (fun h : Hist K T =>
        ν.μ (histActions h t) (seqBlockCountIdx C (histActions h) t)) :=
      (measurable_of_countable (fun a : Fin T → Fin K =>
        ν.μ (a t) (seqBlockCountIdx C a t))).comp measurable_histActions
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun h => ?_))
    rw [Real.norm_of_nonneg (ν.mem_Icc _ _).1]
    exact (ν.mem_Icc _ _).2
  rw [integral_finset_sum _ (fun t _ => hint_m t)]
  exact Finset.sum_congr rfl (fun t _ => (integrable_histReward_traj C π ν t).2)

lemma regret_eq_integral_diff {K T : ℕ} {v : ℝ} (C : BlockPartition K)
    (π : CausalPolicy K T) (ν : RottingInstance K T v) :
    regret C π ν =
      ∫ h : Hist K T, (J_star C ν.μ - seqTotalMean C ν.μ (histActions h))
        ∂(trajMeasure C π ν) := by
  unfold regret
  rw [expectedTotalReward_eq_integral_seqTotalMean,
    integral_sub (integrable_const _) (integrable_seqTotalMean_traj C π ν)]
  simp

lemma regret_nonneg {K T : ℕ} {v : ℝ} (C : BlockPartition K)
    (π : CausalPolicy K T) (ν : RottingInstance K T v) :
    0 ≤ regret C π ν := by
  rw [regret_eq_integral_diff]
  exact integral_nonneg (fun h => sub_nonneg.mpr (seqTotalMean_le_J_star C ν.μ (histActions h)))

lemma regret_le_T {K T : ℕ} {v : ℝ} (hK : 0 < K) (C : BlockPartition K)
    (π : CausalPolicy K T) (ν : RottingInstance K T v) :
    regret C π ν ≤ (T : ℝ) := by
  rw [regret_eq_integral_diff]
  calc ∫ h, (J_star C ν.μ - seqTotalMean C ν.μ (histActions h)) ∂(trajMeasure C π ν)
      ≤ ∫ _, (T : ℝ) ∂(trajMeasure C π ν) := by
        refine integral_mono ((integrable_const _).sub (integrable_seqTotalMean_traj C π ν))
          (integrable_const _) (fun h => ?_)
        have h1 := J_star_le_T hK C (fun i n => (ν.mem_Icc i n).2)
        have h2 := seqTotalMean_nonneg C (fun i n => (ν.mem_Icc i n).1) (histActions h)
        linarith
    _ = (T : ℝ) := by simp

lemma bddAbove_regret {K T : ℕ} {v : ℝ} (hK : 0 < K) (C : BlockPartition K)
    (π : CausalPolicy K T) : BddAbove (Set.range (fun ν : RottingInstance K T v => regret C π ν)) :=
  ⟨(T : ℝ), by rintro _ ⟨ν, rfl⟩; exact regret_le_T hK C π ν⟩

lemma regret_le_worstRegret {K T : ℕ} {v : ℝ} (hK : 0 < K) (C : BlockPartition K)
    (π : CausalPolicy K T) (ν : RottingInstance K T v) :
    regret C π ν ≤ worstRegret C v π :=
  le_ciSup (bddAbove_regret hK C π) ν

lemma worstRegret_nonneg {K T : ℕ} {v : ℝ} (hK : 0 < K) (hv : 0 ≤ v) (C : BlockPartition K)
    (π : CausalPolicy K T) : 0 ≤ worstRegret C v π :=
  le_trans (regret_nonneg C π (zeroInstance K T hv))
    (regret_le_worstRegret hK C π (zeroInstance K T hv))

lemma bddBelow_worstRegret {K T : ℕ} {v : ℝ} (hK : 0 < K) (hv : 0 ≤ v) (C : BlockPartition K) :
    BddBelow (Set.range (fun π : CausalPolicy K T => worstRegret C v π)) :=
  ⟨0, by rintro _ ⟨π, rfl⟩; exact worstRegret_nonneg hK hv C π⟩

lemma le_R_star_of_forall {K T : ℕ} {v : ℝ} (hK : 0 < K) (C : BlockPartition K) {L : ℝ}
    (hL : ∀ π : CausalPolicy K T, L ≤ worstRegret C v π) :
    L ≤ R_star C T v := by
  haveI : Nonempty (CausalPolicy K T) := ⟨constPolicy hK⟩
  exact le_ciInf hL

lemma le_R_star_of_avg {K T : ℕ} {v : ℝ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (hK : 0 < K) (C : BlockPartition K) (fam : ι → RottingInstance K T v) {L : ℝ}
    (hL : ∀ π : CausalPolicy K T, L ≤ (∑ ω : ι, regret C π (fam ω)) / (Fintype.card ι : ℝ)) :
    L ≤ R_star C T v := by
  refine le_R_star_of_forall hK C (fun π => ?_)
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  calc L ≤ (∑ ω : ι, regret C π (fam ω)) / (Fintype.card ι : ℝ) := hL π
    _ ≤ (∑ _ : ι, worstRegret C v π) / (Fintype.card ι : ℝ) := by
        gcongr with ω
        exact regret_le_worstRegret hK C π (fam ω)
    _ = worstRegret C v π := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']

-- Section 6: Exact RAW-UCB policy and almost-sure trajectory characterization.

def winsArgmax {K : ℕ} (v : Fin K → ℝ) (a : Fin K) : Prop :=
  ∀ j : Fin K, v j < v a ∨ (v j = v a ∧ a ≤ j)

lemma exists_winsArgmax {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) :
    ∃ a : Fin K, winsArgmax v a := by
  classical
  obtain ⟨g, _, hg⟩ := Finset.exists_max_image Finset.univ v
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  let s : Finset (Fin K) := Finset.univ.filter (fun i => v i = v g)
  have hs : s.Nonempty := ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s id hs
  have hva : v a = v g := (Finset.mem_filter.mp ha).2
  refine ⟨a, fun j => ?_⟩
  have hj : v j ≤ v a := by rw [hva]; exact hg j (Finset.mem_univ _)
  rcases lt_or_eq_of_le hj with hj | hj
  · exact Or.inl hj
  · exact Or.inr ⟨hj, hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.trans hva⟩)⟩

lemma winsArgmax_unique {K : ℕ} {v : Fin K → ℝ} {a b : Fin K}
    (ha : winsArgmax v a) (hb : winsArgmax v b) : a = b := by
  rcases ha b with hlt | ⟨heq, hab⟩
  · rcases hb a with hlt' | ⟨heq', _⟩
    · exact absurd (lt_trans hlt hlt') (lt_irrefl _)
    · exact absurd heq' hlt.ne'
  · rcases hb a with hlt' | ⟨_, hba⟩
    · exact absurd heq hlt'.ne'
    · exact le_antisymm hab hba

def selectArgmax {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) : Fin K := by
  classical
  exact Classical.choose (exists_winsArgmax hK v)

lemma selectArgmax_wins {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) :
    winsArgmax v (selectArgmax hK v) := by
  classical
  exact Classical.choose_spec (exists_winsArgmax hK v)

lemma le_selectArgmax {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) (j : Fin K) :
    v j ≤ v (selectArgmax hK v) := by
  rcases selectArgmax_wins hK v j with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

lemma measurable_selectArgmax {K : ℕ} (hK : 0 < K) :
    Measurable (selectArgmax (K := K) hK) := by
  intro s _
  have hpre : selectArgmax hK ⁻¹' s =
      ⋃ a ∈ s, {v : Fin K → ℝ | winsArgmax v a} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · intro hv
      exact ⟨selectArgmax hK v, hv, selectArgmax_wins hK v⟩
    · rintro ⟨a, has, hwa⟩
      have heq : selectArgmax hK v = a := winsArgmax_unique (selectArgmax_wins hK v) hwa
      rwa [heq]
  rw [hpre]
  refine MeasurableSet.iUnion (fun a => MeasurableSet.iUnion (fun _ => ?_))
  have hset : {v : Fin K → ℝ | winsArgmax v a} =
      ⋂ j : Fin K, ({v : Fin K → ℝ | v j < v a} ∪
        ({v : Fin K → ℝ | v j = v a} ∩ {v : Fin K → ℝ | a ≤ j})) := by
    ext v; simp [winsArgmax]
  rw [hset]
  refine MeasurableSet.iInter (fun j => ?_)
  have h1 : MeasurableSet {v : Fin K → ℝ | v j < v a} :=
    measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply a)
  have h2 : MeasurableSet {v : Fin K → ℝ | v j = v a} :=
    measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply a)
  have h3 : MeasurableSet {v : Fin K → ℝ | a ≤ j} := MeasurableSet.const _
  exact h1.union (h2.inter h3)

def rawUCBWindowSet {K t : ℕ} (a : Fin t → Fin K) (i : Fin K) (w : ℕ) : Finset (Fin t) :=
  Finset.univ.filter (fun s : Fin t => a s = i ∧ armCountTotal a i < armCountUpTo a s i + w)

def rawUCBWindowScore {K t : ℕ} (h : Hist K t) (i : Fin K) (w : ℕ) : ℝ :=
  (∑ s ∈ rawUCBWindowSet (histActions h) i w, histReward h s) / (w : ℝ) +
    Real.sqrt (2 * Real.log (2 * ((t + 1 : ℕ) : ℝ) ^ 5) / (w : ℝ))

def rawUCBIndex {K t : ℕ} (h : Hist K t) (i : Fin K) : ℝ :=
  let n := armCountTotal (histActions h) i
  if hn : 0 < n then
    (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) (fun w => rawUCBWindowScore h i w)
  else 0

def rawUCBStep {K T : ℕ} (hK : 0 < K) (t : ℕ) (_ht : t < T) (h : Hist K t) : Fin K :=
  if hlt : t < K then ⟨t, hlt⟩
  else selectArgmax hK (fun i => rawUCBIndex h i)

lemma measurable_finset_inf' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x => s.inf' hs (fun i => f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hse : s.Nonempty
    · have hfn : (fun x => (insert a s).inf' hs (fun i => f i x)) =
          fun x => min (f a x) (s.inf' hse (fun i => f i x)) := by
        funext x
        exact Finset.inf'_insert hse (fun i => f i x)
      rw [hfn]
      exact (hf a (Finset.mem_insert_self a s)).min
        (ih hse (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    · rw [Finset.not_nonempty_iff_eq_empty] at hse
      subst hse
      simpa using hf a (Finset.mem_insert_self a ∅)

lemma measurable_rawUCBStep {K T : ℕ} (hK : 0 < K) (t : ℕ) (ht : t < T) :
    Measurable (rawUCBStep (K := K) (T := T) hK t ht) := by
  unfold rawUCBStep
  split_ifs with hlt
  · exact measurable_const
  · refine (measurable_selectArgmax hK).comp ?_
    refine measurable_pi_lambda _ (fun i => ?_)
    refine measurable_of_piecewise_actions (fun a => ?_)
    let n := armCountTotal a i
    by_cases hn : 0 < n
    · refine ⟨fun h => (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn)
        (fun w => (∑ s ∈ rawUCBWindowSet a i w, histReward h s) / (w : ℝ) +
          Real.sqrt (2 * Real.log (2 * ((t + 1 : ℕ) : ℝ) ^ 5) / (w : ℝ))), ?_, ?_⟩
      · refine measurable_finset_inf' _ _ (fun w _ => ?_)
        refine ((Finset.measurable_sum _ (fun s _ => measurable_histReward s)).div_const _).add
          measurable_const
      · intro h ha
        simp only [rawUCBIndex, rawUCBWindowScore, ha, n, hn, ↓reduceDIte]
    · refine ⟨fun _ => 0, measurable_const, ?_⟩
      intro h ha
      simp only [rawUCBIndex, ha, n, hn, ↓reduceDIte]

def rawUCB {K T : ℕ} (hK : 0 < K) : CausalPolicy K T :=
  deterministicPolicy (rawUCBStep hK) (measurable_rawUCBStep hK)

def isDetTrajectory {K T : ℕ} (f : (t : ℕ) → t < T → Hist K t → Fin K) (h : Hist K T) : Prop :=
  ∀ t : Fin T, histAction h t = f t.val t.isLt (histPrefix t.isLt.le h)

lemma measurableSet_eq_fin {α : Type*} [MeasurableSpace α] {K : ℕ} {g₁ g₂ : α → Fin K}
    (h₁ : Measurable g₁) (h₂ : Measurable g₂) :
    MeasurableSet {x : α | g₁ x = g₂ x} := by
  have hpre : {x : α | g₁ x = g₂ x} = (fun x => (g₁ x, g₂ x)) ⁻¹' {p : Fin K × Fin K | p.1 = p.2} := rfl
  rw [hpre]
  exact (h₁.prodMk h₂) (MeasurableSet.of_discrete)

lemma ae_isDetTrajectory_upTo {K T : ℕ} {v : ℝ} (C : BlockPartition K)
    (f : (t : ℕ) → t < T → Hist K t → Fin K) (hf : ∀ t ht, Measurable (f t ht))
    (ν : RottingInstance K T v) :
    ∀ (t : ℕ) (ht : t ≤ T),
      ∀ᵐ h ∂(trajMeasureUpTo C (deterministicPolicy f hf) ν t ht),
        ∀ (s : Fin t), histAction h s =
          f s.val (lt_of_lt_of_le s.isLt ht) (histPrefix s.isLt.le h)
  | 0, _ => Filter.Eventually.of_forall (fun _ s => Fin.elim0 s)
  | t + 1, ht => by
    have ih := ae_isDetTrajectory_upTo C f hf ν t (Nat.le_of_succ_le ht)
    unfold trajMeasureUpTo
    rw [Measure.ae_compProd_iff]
    · filter_upwards [ih] with h hh
      unfold stepKernel deterministicPolicy
      dsimp only
      rw [Kernel.ae_compProd_iff]
      · rw [Kernel.deterministic_apply, ae_dirac_iff]
        · refine Filter.Eventually.of_forall (fun x => ?_)
          intro s
          refine Fin.lastCases ?_ ?_ s
          · simp [histAction_succ_last, histPrefix_succ]
          · intro u
            rw [histAction_succ_castSucc, histPrefix_succ_le u.isLt.le]
            exact hh u
        · exact MeasurableSet.of_discrete
      · have hset : {ix : Fin K × ℝ | ∀ s : Fin (t + 1),
            histAction (h, ix) s =
              f s.val (lt_of_lt_of_le s.isLt ht) (histPrefix s.isLt.le (h, ix))} =
            ⋂ s : Fin (t + 1), {ix : Fin K × ℝ |
              histAction (h, ix) s =
                f s.val (lt_of_lt_of_le s.isLt ht) (histPrefix s.isLt.le (h, ix))} := by
          ext ix; simp
        rw [hset]
        refine MeasurableSet.iInter (fun s => ?_)
        exact measurableSet_eq_fin
          ((measurable_histAction s).comp (measurable_const.prodMk measurable_id))
          (((hf _ _).comp (measurable_histPrefix s.isLt.le)).comp
            (measurable_const.prodMk measurable_id))
    · have hset : {p : Hist K (t + 1) | ∀ s : Fin (t + 1),
          histAction p s =
            f s.val (lt_of_lt_of_le s.isLt ht) (histPrefix s.isLt.le p)} =
          ⋂ s : Fin (t + 1), {p : Hist K (t + 1) |
            histAction p s =
              f s.val (lt_of_lt_of_le s.isLt ht) (histPrefix s.isLt.le p)} := by
        ext p; simp
      rw [hset]
      refine MeasurableSet.iInter (fun s => ?_)
      exact measurableSet_eq_fin (measurable_histAction s)
        ((hf _ _).comp (measurable_histPrefix s.isLt.le))

lemma ae_isRawUCBTrajectory {K T : ℕ} {v : ℝ} (hK : 0 < K) (C : BlockPartition K)
    (ν : RottingInstance K T v) :
    ∀ᵐ h ∂(trajMeasure C (rawUCB hK) ν), isDetTrajectory (rawUCBStep hK) h :=
  ae_isDetTrajectory_upTo C (rawUCBStep hK) (measurable_rawUCBStep hK) ν T le_rfl

end

noncomputable section

-- Section 7: Block envelope and Lemma 1 (Water-filling characterization & sample-path decomposition).

def barMu {K T : ℕ} (C : BlockPartition K) (μ : Fin K → Fin T → ℝ)
    (j : Fin C.M) (n : Fin T) : ℝ :=
  (C.blockArms j).sup' (C.blockArms_nonempty j) (fun i => μ i n)

lemma mu_le_barMu {K T : ℕ} (C : BlockPartition K) (μ : Fin K → Fin T → ℝ)
    (i : Fin K) (n : Fin T) : μ i n ≤ barMu C μ (C.block i) n :=
  Finset.le_sup' (f := fun a => μ a n) ((C.mem_blockArms).mpr rfl)

lemma exists_arm_eq_barMu {K T : ℕ} (C : BlockPartition K) (μ : Fin K → Fin T → ℝ)
    (j : Fin C.M) (n : Fin T) : ∃ i ∈ C.blockArms j, μ i n = barMu C μ j n := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' (C.blockArms_nonempty j) (fun a => μ a n)
  exact ⟨i, hi, hmax.symm⟩

lemma barMu_mem_Icc {K T : ℕ} (C : BlockPartition K) {μ : Fin K → Fin T → ℝ}
    (hμ : ∀ i n, μ i n ∈ Set.Icc (0 : ℝ) 1) (j : Fin C.M) (n : Fin T) :
    barMu C μ j n ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨i, _, hi⟩ := exists_arm_eq_barMu C μ j n
  rw [← hi]
  exact hμ i n

lemma barMu_antitone {K T : ℕ} (C : BlockPartition K) {μ : Fin K → Fin T → ℝ}
    (hant : ∀ i, Antitone (μ i)) (j : Fin C.M) : Antitone (barMu C μ j) := by
  intro n₁ n₂ hle
  refine Finset.sup'_le _ _ (fun i hi => ?_)
  exact le_trans (hant i hle) (Finset.le_sup' (f := fun a => μ a n₁) hi)

lemma barMu_eq_of_blockSize_eq_one {K T : ℕ} (C : BlockPartition K) (μ : Fin K → Fin T → ℝ)
    {j : Fin C.M} (h1 : C.blockSize j = 1) {i : Fin K} (hi : C.block i = j) (n : Fin T) :
    barMu C μ j n = μ i n := by
  obtain ⟨a, ha, ha_eq⟩ := exists_arm_eq_barMu C μ j n
  have hmem : i ∈ C.blockArms j := (C.mem_blockArms).mpr hi
  have hcard : (C.blockArms j).card = 1 := h1
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
  rw [hb, Finset.mem_singleton] at ha hmem
  rw [← ha_eq, ha, hmem]

def allocSum {K T : ℕ} (C : BlockPartition K) (μ : Fin K → Fin T → ℝ) (m : Fin C.M → ℕ) : ℝ :=
  ∑ j : Fin C.M, ∑ n ∈ Finset.univ.filter (fun n : Fin T => n.val < m j), barMu C μ j n

lemma sum_blockCountTotal {K T : ℕ} (C : BlockPartition K) (a : Fin T → Fin K) :
    ∑ j : Fin C.M, blockCountTotal C a j = T := by
  classical
  have hpart :
      ∑ j : Fin C.M, (Finset.univ.filter (fun s : Fin T => C.block (a s) = j)).card =
        (Finset.univ : Finset (Fin T)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext s
      simp
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
      exact hne (hs₁.symm.trans hs₂)
  simpa [blockCountTotal] using hpart

lemma seqBlockCountBefore_lt_blockCountTotal {K T : ℕ} (C : BlockPartition K)
    (a : Fin T → Fin K) (s : Fin T) :
    seqBlockCountBefore C a s < blockCountTotal C a (C.block (a s)) := by
  unfold seqBlockCountBefore blockCountTotal
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.2
  · intro hEq
    have hs : s ∈ Finset.univ.filter (fun u : Fin T => C.block (a u) = C.block (a s)) := by simp
    rw [← hEq] at hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact (lt_irrefl s) hs.1

lemma seqBlockCountBefore_strictMono_on_block {K T : ℕ} (C : BlockPartition K)
    (a : Fin T → Fin K) {s₁ s₂ : Fin T} (hlt : s₁ < s₂) (hblk : C.block (a s₁) = C.block (a s₂)) :
    seqBlockCountBefore C a s₁ < seqBlockCountBefore C a s₂ := by
  unfold seqBlockCountBefore
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨lt_trans hu.1 hlt, hu.2.trans hblk⟩
  · intro hEq
    have hs₁ : s₁ ∈ Finset.univ.filter (fun u : Fin T => u < s₂ ∧ C.block (a u) = C.block (a s₂)) := by
      simp [hlt, hblk]
    rw [← hEq] at hs₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁
    exact (lt_irrefl s₁) hs₁.1

lemma seqBlockCountIdx_bij_on_block {K T : ℕ} (C : BlockPartition K)
    (a : Fin T → Fin K) (j : Fin C.M) :
    Set.BijOn (seqBlockCountIdx C a)
      (↑(Finset.univ.filter (fun s : Fin T => C.block (a s) = j)))
      (↑(Finset.univ.filter (fun n : Fin T => n.val < blockCountTotal C a j))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    change seqBlockCountBefore C a s < blockCountTotal C a j
    rw [← hs]
    exact seqBlockCountBefore_lt_blockCountTotal C a s
  · intro s₁ hs₁ s₂ hs₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
    have hval : seqBlockCountBefore C a s₁ = seqBlockCountBefore C a s₂ :=
      congrArg Fin.val hEq
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · exact absurd hval (ne_of_lt (seqBlockCountBefore_strictMono_on_block C a hlt (hs₁.trans hs₂.symm)))
    · rfl
    · exact absurd hval.symm (ne_of_lt (seqBlockCountBefore_strictMono_on_block C a hgt (hs₂.trans hs₁.symm)))
  · have hfin_eq :
        (Finset.univ.filter (fun s : Fin T => C.block (a s) = j)).card =
          (Finset.univ.filter (fun n : Fin T => n.val < blockCountTotal C a j)).card := by
      have hcard_rhs :
          (Finset.univ.filter (fun n : Fin T => n.val < blockCountTotal C a j)).card =
            blockCountTotal C a j := by
        have hle := blockCountTotal_le C a j
        conv_rhs => rw [← Finset.card_range (blockCountTotal C a j)]
        refine Finset.card_bij (fun (n : Fin T) _ => n.val) ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hn ⊢
          exact hn
        · intro n₁ _ n₂ _ h; ext; exact h
        · intro k hk
          simp only [Finset.mem_range] at hk
          exact ⟨⟨k, lt_of_lt_of_le hk hle⟩, by simp [hk], rfl⟩
      rw [hcard_rhs]
      rfl
    have hinj : Set.InjOn (seqBlockCountIdx C a)
        (↑(Finset.univ.filter (fun s : Fin T => C.block (a s) = j))) := by
      intro s₁ hs₁ s₂ hs₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
      have hval : seqBlockCountBefore C a s₁ = seqBlockCountBefore C a s₂ := congrArg Fin.val hEq
      rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
      · exact absurd hval (ne_of_lt (seqBlockCountBefore_strictMono_on_block C a hlt (hs₁.trans hs₂.symm)))
      · rfl
      · exact absurd hval.symm (ne_of_lt (seqBlockCountBefore_strictMono_on_block C a hgt (hs₂.trans hs₁.symm)))
    have hmaps : Set.MapsTo (seqBlockCountIdx C a)
        (↑(Finset.univ.filter (fun s : Fin T => C.block (a s) = j)))
        (↑(Finset.univ.filter (fun n : Fin T => n.val < blockCountTotal C a j))) := by
      intro s hs
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      change seqBlockCountBefore C a s < blockCountTotal C a j
      rw [← hs]
      exact seqBlockCountBefore_lt_blockCountTotal C a s
    exact (Finset.surjOn_of_injOn_of_card_le _ (fun s hs => hmaps hs) hinj hfin_eq.ge)

lemma seqTotalMean_le_allocSum {K T : ℕ} (C : BlockPartition K) (μ : Fin K → Fin T → ℝ)
    (a : Fin T → Fin K) :
    seqTotalMean C μ a ≤ allocSum C μ (blockCountTotal C a) := by
  classical
  unfold seqTotalMean allocSum
  have hpart :
      ∑ t : Fin T, μ (a t) (seqBlockCountIdx C a t) =
        ∑ j : Fin C.M, ∑ t ∈ Finset.univ.filter (fun s : Fin T => C.block (a s) = j),
          μ (a t) (seqBlockCountIdx C a t) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext t; simp
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
      exact hne (hs₁.symm.trans hs₂)
  rw [hpart]
  refine Finset.sum_le_sum (fun j _ => ?_)
  calc ∑ t ∈ Finset.univ.filter (fun s : Fin T => C.block (a s) = j),
          μ (a t) (seqBlockCountIdx C a t)
      ≤ ∑ t ∈ Finset.univ.filter (fun s : Fin T => C.block (a s) = j),
          barMu C μ j (seqBlockCountIdx C a t) := by
        refine Finset.sum_le_sum (fun t ht => ?_)
        have hblk : C.block (a t) = j := (Finset.mem_filter.mp ht).2
        rw [← hblk]
        exact mu_le_barMu C μ (a t) (seqBlockCountIdx C a t)
    _ = ∑ n ∈ Finset.univ.filter (fun n : Fin T => n.val < blockCountTotal C a j),
          barMu C μ j n := by
        exact Finset.sum_nbij (seqBlockCountIdx C a)
          (fun s hs => (seqBlockCountIdx_bij_on_block C a j).mapsTo hs)
          (seqBlockCountIdx_bij_on_block C a j).injOn
          (seqBlockCountIdx_bij_on_block C a j).surjOn
          (fun _ _ => rfl)

lemma exists_seq_of_alloc {K T : ℕ} (C : BlockPartition K) (μ : Fin K → Fin T → ℝ)
    (m : Fin C.M → ℕ) (hm : ∑ j : Fin C.M, m j = T) :
    ∃ a : Fin T → Fin K, seqTotalMean C μ a = allocSum C μ m := by
  classical
  let off : Fin C.M → ℕ := fun j => ∑ j' ∈ Finset.univ.filter (fun j' : Fin C.M => j' < j), m j'
  have hoff_step : ∀ (k : ℕ) (hk : k ≤ C.M),
      ∑ j ∈ Finset.univ.filter (fun j : Fin C.M => j.val < k), m j ≤ T := by
    intro k _
    rw [← hm]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hexists_j : ∀ t : Fin T, ∃ j : Fin C.M, off j ≤ t.val ∧ t.val < off j + m j := by
    intro t
    let P : ℕ → Prop := fun k =>
      t.val < ∑ j ∈ Finset.univ.filter (fun j : Fin C.M => j.val < k), m j
    have hPM : P C.M := by
      dsimp only [P]
      have hfilt : Finset.univ.filter (fun j : Fin C.M => j.val < C.M) = Finset.univ := by
        ext j; simp
      rw [hfilt, hm]
      exact t.isLt
    let k := Nat.find ⟨C.M, hPM⟩
    have hk_spec : P k := Nat.find_spec ⟨C.M, hPM⟩
    have hk_le : k ≤ C.M := Nat.find_min' ⟨C.M, hPM⟩ hPM
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      have hP0 : P 0 := hk0 ▸ hk_spec
      simp [P] at hP0
    let j : Fin C.M := ⟨k - 1, by omega⟩
    have hj_prev : ¬ P (k - 1) := Nat.find_min ⟨C.M, hPM⟩ (Nat.sub_lt hk_pos Nat.one_pos)
    have hoff_eq : off j = ∑ j' ∈ Finset.univ.filter (fun j' : Fin C.M => j'.val < k - 1), m j' := by
      rfl
    have hsum_succ :
        ∑ j' ∈ Finset.univ.filter (fun j' : Fin C.M => j'.val < k), m j' = off j + m j := by
      have hfilt : Finset.univ.filter (fun j' : Fin C.M => j'.val < k) =
          insert j (Finset.univ.filter (fun j' : Fin C.M => j'.val < k - 1)) := by
        ext j'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j]
        omega
      have hnot : j ∉ Finset.univ.filter (fun j' : Fin C.M => j'.val < k - 1) := by
        simp [j]
      rw [hfilt, Finset.sum_insert hnot, ← hoff_eq, add_comm]
    refine ⟨j, ?_, ?_⟩
    · rw [hoff_eq]
      exact Nat.le_of_not_lt hj_prev
    · rw [← hsum_succ]
      exact hk_spec
  have hoff_mono : ∀ {j₁ j₂ : Fin C.M}, j₁ < j₂ → off j₁ + m j₁ ≤ off j₂ := by
    intro j₁ j₂ hlt
    have hsub : insert j₁ (Finset.univ.filter (fun j' : Fin C.M => j' < j₁)) ⊆
        Finset.univ.filter (fun j' : Fin C.M => j' < j₂) := by
      intro j' hj'
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
      rcases hj' with rfl | hj'
      · exact hlt
      · exact lt_trans hj' hlt
    have hnot : j₁ ∉ Finset.univ.filter (fun j' : Fin C.M => j' < j₁) := by simp
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := m) hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert hnot, add_comm] at hle
    exact hle
  have huniq_j : ∀ {t : Fin T} {j₁ j₂ : Fin C.M},
      off j₁ ≤ t.val → t.val < off j₁ + m j₁ →
      off j₂ ≤ t.val → t.val < off j₂ + m j₂ → j₁ = j₂ := by
    intro t j₁ j₂ h1l h1u h2l h2u
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have := hoff_mono hlt; omega
    · rfl
    · have := hoff_mono hgt; omega
  let blkOf : Fin T → Fin C.M := fun t => Classical.choose (hexists_j t)
  have hblkOf_spec : ∀ t : Fin T, off (blkOf t) ≤ t.val ∧ t.val < off (blkOf t) + m (blkOf t) :=
    fun t => Classical.choose_spec (hexists_j t)
  let bestArm : (j : Fin C.M) → (n : Fin T) → Fin K :=
    fun j n => Classical.choose (exists_arm_eq_barMu C μ j n)
  have hbest_mem : ∀ j n, C.block (bestArm j n) = j :=
    fun j n => (C.mem_blockArms).mp (Classical.choose_spec (exists_arm_eq_barMu C μ j n)).1
  have hbest_eq : ∀ j n, μ (bestArm j n) n = barMu C μ j n :=
    fun j n => (Classical.choose_spec (exists_arm_eq_barMu C μ j n)).2
  let a : Fin T → Fin K := fun t =>
    bestArm (blkOf t) ⟨t.val - off (blkOf t), lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
  refine ⟨a, ?_⟩
  have hblk_a : ∀ t : Fin T, C.block (a t) = blkOf t := fun t => hbest_mem _ _
  have hcnt_a : ∀ t : Fin T, seqBlockCountBefore C a t = t.val - off (blkOf t) := by
    intro t
    unfold seqBlockCountBefore
    have hfilt : Finset.univ.filter (fun u : Fin T => u < t ∧ C.block (a u) = C.block (a t)) =
        Finset.univ.filter (fun u : Fin T => off (blkOf t) ≤ u.val ∧ u.val < t.val) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hblk_a, Fin.lt_def]
      constructor
      · rintro ⟨hlt, hbeq⟩
        exact ⟨hbeq ▸ (hblkOf_spec u).1, hlt⟩
      · rintro ⟨hge, hlt⟩
        refine ⟨hlt, ?_⟩
        exact huniq_j (hblkOf_spec u).1 (hblkOf_spec u).2 hge (lt_trans hlt (hblkOf_spec t).2)
    rw [hfilt]
    conv_rhs => rw [← Finset.card_range (t.val - off (blkOf t))]
    refine Finset.card_bij (fun (u : Fin T) _ => u.val - off (blkOf t)) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hu ⊢
      omega
    · intro u₁ hu₁ u₂ hu₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      dsimp only at hEq
      ext; omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      have hltT : off (blkOf t) + k < T := by
        have := (hblkOf_spec t).1; have := t.isLt; omega
      refine ⟨⟨off (blkOf t) + k, hltT⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := (hblkOf_spec t).1; omega
      · dsimp only; omega
  have hblkTot : ∀ j : Fin C.M, blockCountTotal C a j = m j := by
    intro j
    have hmle : off j + m j ≤ T := by
      have hsub : insert j (Finset.univ.filter (fun j' : Fin C.M => j' < j)) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hnot : j ∉ Finset.univ.filter (fun j' : Fin C.M => j' < j) := by simp
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := m) hsub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_insert hnot, add_comm, hm] at hle
      exact hle
    unfold blockCountTotal
    have hfilt : Finset.univ.filter (fun s : Fin T => C.block (a s) = j) =
        Finset.univ.filter (fun s : Fin T => off j ≤ s.val ∧ s.val < off j + m j) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hblk_a]
      constructor
      · intro hEq; rw [← hEq]; exact hblkOf_spec s
      · rintro ⟨hl, hu⟩; exact huniq_j (hblkOf_spec s).1 (hblkOf_spec s).2 hl hu
    rw [hfilt]
    conv_rhs => rw [← Finset.card_range (m j)]
    refine Finset.card_bij (fun (s : Fin T) _ => s.val - off j) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hs ⊢
      omega
    · intro s₁ hs₁ s₂ hs₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
      dsimp only at hEq
      ext; omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨⟨off j + k, lt_of_lt_of_le (by omega) hmle⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · dsimp only; omega
  have hterm : ∀ t : Fin T, μ (a t) (seqBlockCountIdx C a t) =
      barMu C μ (C.block (a t)) (seqBlockCountIdx C a t) := by
    intro t
    have hidx : seqBlockCountIdx C a t =
        ⟨t.val - off (blkOf t), lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ := by
      ext; exact hcnt_a t
    rw [hblk_a t, hidx]
    exact hbest_eq (blkOf t) _
  unfold seqTotalMean allocSum
  have hpart :
      ∑ t : Fin T, μ (a t) (seqBlockCountIdx C a t) =
        ∑ j : Fin C.M, ∑ t ∈ Finset.univ.filter (fun s : Fin T => C.block (a s) = j),
          barMu C μ j (seqBlockCountIdx C a t) := by
    rw [Finset.sum_congr rfl (fun t _ => hterm t)]
    have hbi :
        ∑ j : Fin C.M, ∑ t ∈ Finset.univ.filter (fun s : Fin T => C.block (a s) = j),
          barMu C μ (C.block (a t)) (seqBlockCountIdx C a t) =
        ∑ t : Fin T, barMu C μ (C.block (a t)) (seqBlockCountIdx C a t) := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext t; simp
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro s hs₁ hs₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
        exact hne (hs₁.symm.trans hs₂)
    rw [← hbi]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun t ht => ?_))
    rw [(Finset.mem_filter.mp ht).2]
  rw [hpart]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← hblkTot j]
  exact Finset.sum_nbij (seqBlockCountIdx C a)
    (fun s hs => (seqBlockCountIdx_bij_on_block C a j).mapsTo hs)
    (seqBlockCountIdx_bij_on_block C a j).injOn
    (seqBlockCountIdx_bij_on_block C a j).surjOn
    (fun _ _ => rfl)

lemma lemma_water_filling_alloc {K T : ℕ} (hK : 0 < K) (hT : 1 ≤ T)
    (C : BlockPartition K) {μ : Fin K → Fin T → ℝ}
    (hμ : ∀ i n, μ i n ∈ Set.Icc (0 : ℝ) 1) (hant : ∀ i, Antitone (μ i)) :
    ∃ (m_star : Fin C.M → ℕ) (θ_star : ℝ),
      (∑ j : Fin C.M, m_star j = T) ∧
      allocSum C μ m_star = J_star C μ ∧
      (∀ m : Fin C.M → ℕ, ∑ j : Fin C.M, m j = T → allocSum C μ m ≤ allocSum C μ m_star) ∧
      θ_star ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ (j : Fin C.M) (n : Fin T), n.val < m_star j → θ_star ≤ barMu C μ j n) ∧
      (∀ (j : Fin C.M) (n : Fin T), m_star j ≤ n.val → barMu C μ j n ≤ θ_star) := by
  classical
  obtain ⟨a_opt, ha_opt⟩ := exists_seqTotalMean_eq_J_star hK C μ
  let m_star : Fin C.M → ℕ := blockCountTotal C a_opt
  have hm_sum : ∑ j : Fin C.M, m_star j = T := sum_blockCountTotal C a_opt
  have hm_ge : J_star C μ ≤ allocSum C μ m_star := by
    rw [← ha_opt]
    exact seqTotalMean_le_allocSum C μ a_opt
  have hm_le_all : ∀ m : Fin C.M → ℕ, ∑ j : Fin C.M, m j = T → allocSum C μ m ≤ J_star C μ := by
    intro m hm
    obtain ⟨a, ha⟩ := exists_seq_of_alloc C μ m hm
    rw [← ha]
    exact seqTotalMean_le_J_star C μ a
  have hm_eq : allocSum C μ m_star = J_star C μ := le_antisymm (hm_le_all m_star hm_sum) hm_ge
  have hm_opt : ∀ m : Fin C.M → ℕ, ∑ j : Fin C.M, m j = T → allocSum C μ m ≤ allocSum C μ m_star :=
    fun m hm => hm_eq.symm ▸ hm_le_all m hm
  have hm_le_T : ∀ j : Fin C.M, m_star j ≤ T := fun j => blockCountTotal_le C a_opt j
  let A : Finset (Fin C.M) := Finset.univ.filter (fun j : Fin C.M => 1 ≤ m_star j)
  let B : Finset (Fin C.M) := Finset.univ.filter (fun j : Fin C.M => m_star j < T)
  have hA : A.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : ∀ j : Fin C.M, m_star j = 0 := by
      intro j
      have hj : j ∉ A := by rw [hne]; exact Finset.notMem_empty j
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
      omega
    have h0 : ∑ j : Fin C.M, m_star j = 0 := Finset.sum_eq_zero (fun j _ => hzero j)
    omega
  have hB : B.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hfull : ∀ j : Fin C.M, T ≤ m_star j := by
      intro j
      have hj : j ∉ B := by rw [hne]; exact Finset.notMem_empty j
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      exact hj
    have hsum_ge : C.M * T ≤ ∑ j : Fin C.M, m_star j := by
      calc C.M * T = ∑ _ : Fin C.M, T := by simp
        _ ≤ ∑ j : Fin C.M, m_star j := Finset.sum_le_sum (fun j _ => hfull j)
    have hM := C.hM
    have : 2 * T ≤ C.M * T := Nat.mul_le_mul_right T hM
    omega
  let topVal : Fin C.M → ℝ := fun j =>
    if h : 1 ≤ m_star j then barMu C μ j ⟨m_star j - 1, by have := hm_le_T j; omega⟩ else 1
  let nextVal : Fin C.M → ℝ := fun j =>
    if h : m_star j < T then barMu C μ j ⟨m_star j, h⟩ else 0
  let θ_star : ℝ := A.inf' hA topVal
  let β : ℝ := B.sup' hB nextVal
  have hβ_le_θ : β ≤ θ_star := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨j₁, hj₁A, hj₁_eq⟩ := Finset.exists_mem_eq_inf' hA topVal
    obtain ⟨j₂, hj₂B, hj₂_eq⟩ := Finset.exists_mem_eq_sup' hB nextVal
    have hj₁_pos : 1 ≤ m_star j₁ := (Finset.mem_filter.mp hj₁A).2
    have hj₂_lt : m_star j₂ < T := (Finset.mem_filter.mp hj₂B).2
    have hlt_vals : barMu C μ j₁ ⟨m_star j₁ - 1, by have := hm_le_T j₁; omega⟩ <
        barMu C μ j₂ ⟨m_star j₂, hj₂_lt⟩ := by
      have h1 : θ_star = barMu C μ j₁ ⟨m_star j₁ - 1, by have := hm_le_T j₁; omega⟩ := by
        dsimp only [θ_star]
        rw [hj₁_eq]; simp [topVal, hj₁_pos]
      have h2 : β = barMu C μ j₂ ⟨m_star j₂, hj₂_lt⟩ := by
        dsimp only [β]
        rw [hj₂_eq]; simp [nextVal, hj₂_lt]
      linarith
    have hne : j₁ ≠ j₂ := by
      rintro rfl
      have hanti := barMu_antitone C hant j₁ (a := ⟨m_star j₁ - 1, by have := hm_le_T j₁; omega⟩)
        (b := ⟨m_star j₁, hj₂_lt⟩) (Fin.le_def.mpr (by dsimp only; omega))
      linarith
    let m' : Fin C.M → ℕ := fun j =>
      if j = j₁ then m_star j₁ - 1 else if j = j₂ then m_star j₂ + 1 else m_star j
    have hm'_sum : ∑ j : Fin C.M, m' j = T := by
      have hdiff : ∑ j : Fin C.M, m' j + 1 = ∑ j : Fin C.M, m_star j + 1 := by
        have hsplit : ∀ f : Fin C.M → ℕ,
            ∑ j : Fin C.M, f j = f j₁ + f j₂ +
              ∑ j ∈ (Finset.univ.erase j₁).erase j₂, f j := by
          intro f
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
          have hj₂_in : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩
          rw [← Finset.add_sum_erase _ _ hj₂_in]
          ring
        rw [hsplit m', hsplit m_star]
        have hrest : ∑ j ∈ (Finset.univ.erase j₁).erase j₂, m' j =
            ∑ j ∈ (Finset.univ.erase j₁).erase j₂, m_star j := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hj₂ : j ≠ j₂ := (Finset.mem_erase.mp hj).1
          have hj₁ : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [m', hj₁, hj₂]
        rw [hrest]
        simp only [m', ↓reduceIte, hne.symm]
        omega
      omega
    have halloc_diff : allocSum C μ m' - allocSum C μ m_star =
        barMu C μ j₂ ⟨m_star j₂, hj₂_lt⟩ -
        barMu C μ j₁ ⟨m_star j₁ - 1, by have := hm_le_T j₁; omega⟩ := by
      unfold allocSum
      have hsplit : ∀ f : Fin C.M → ℝ,
          ∑ j : Fin C.M, f j = f j₁ + f j₂ +
            ∑ j ∈ (Finset.univ.erase j₁).erase j₂, f j := by
        intro f
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
        have hj₂_in : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩
        rw [← Finset.add_sum_erase _ _ hj₂_in]
        ring
      rw [hsplit (fun j => ∑ n ∈ Finset.univ.filter (fun n : Fin T => n.val < m' j), barMu C μ j n),
          hsplit (fun j => ∑ n ∈ Finset.univ.filter (fun n : Fin T => n.val < m_star j), barMu C μ j n)]
      have hrest :
          ∑ j ∈ (Finset.univ.erase j₁).erase j₂,
              ∑ n ∈ Finset.univ.filter (fun n : Fin T => n.val < m' j), barMu C μ j n =
            ∑ j ∈ (Finset.univ.erase j₁).erase j₂,
              ∑ n ∈ Finset.univ.filter (fun n : Fin T => n.val < m_star j), barMu C μ j n := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hj₂ : j ≠ j₂ := (Finset.mem_erase.mp hj).1
        have hj₁ : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [m', hj₁, hj₂]
      rw [hrest]
      have hj₁_sum :
          ∑ n ∈ Finset.univ.filter (fun n : Fin T => n.val < m_star j₁), barMu C μ j₁ n =
            barMu C μ j₁ ⟨m_star j₁ - 1, by have := hm_le_T j₁; omega⟩ +
              ∑ n ∈ Finset.univ.filter (fun n : Fin T => n.val < m' j₁), barMu C μ j₁ n := by
        have hfilt : Finset.univ.filter (fun n : Fin T => n.val < m_star j₁) =
            insert ⟨m_star j₁ - 1, by have := hm_le_T j₁; omega⟩
              (Finset.univ.filter (fun n : Fin T => n.val < m' j₁)) := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, m',
            ↓reduceIte]
          omega
        have hnot : (⟨m_star j₁ - 1, by have := hm_le_T j₁; omega⟩ : Fin T) ∉
            Finset.univ.filter (fun n : Fin T => n.val < m' j₁) := by
          simp [m']
        rw [hfilt, Finset.sum_insert hnot]
      have hj₂_sum :
          ∑ n ∈ Finset.univ.filter (fun n : Fin T => n.val < m' j₂), barMu C μ j₂ n =
            barMu C μ j₂ ⟨m_star j₂, hj₂_lt⟩ +
              ∑ n ∈ Finset.univ.filter (fun n : Fin T => n.val < m_star j₂), barMu C μ j₂ n := by
        have hm'j₂ : m' j₂ = m_star j₂ + 1 := by simp [m', hne.symm]
        have hfilt : Finset.univ.filter (fun n : Fin T => n.val < m' j₂) =
            insert ⟨m_star j₂, hj₂_lt⟩
              (Finset.univ.filter (fun n : Fin T => n.val < m_star j₂)) := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
            hm'j₂]
          omega
        have hnot : (⟨m_star j₂, hj₂_lt⟩ : Fin T) ∉
            Finset.univ.filter (fun n : Fin T => n.val < m_star j₂) := by
          simp
        rw [hfilt, Finset.sum_insert hnot]
      rw [hj₁_sum, hj₂_sum]
      ring
    have hopt := hm_opt m' hm'_sum
    linarith
  refine ⟨m_star, θ_star, hm_sum, hm_eq, hm_opt, ?_, ?_, ?_⟩
  · obtain ⟨j, hjA, hj_eq⟩ := Finset.exists_mem_eq_inf' hA topVal
    have hj_pos : 1 ≤ m_star j := (Finset.mem_filter.mp hjA).2
    dsimp only [θ_star]
    rw [hj_eq]
    simp only [topVal, hj_pos, ↓reduceDIte]
    exact barMu_mem_Icc C hμ j _
  · intro j n hn
    have hj_pos : 1 ≤ m_star j := by omega
    have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_pos⟩
    have hle1 : θ_star ≤ topVal j := Finset.inf'_le topVal hjA
    simp only [topVal, hj_pos, ↓reduceDIte] at hle1
    have hle2 : barMu C μ j ⟨m_star j - 1, by have := hm_le_T j; omega⟩ ≤ barMu C μ j n :=
      barMu_antitone C hant j (by simp [Fin.le_def]; omega)
    exact le_trans hle1 hle2
  · intro j n hn
    have hj_lt : m_star j < T := lt_of_le_of_lt hn n.isLt
    have hjB : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_lt⟩
    have hle1 : nextVal j ≤ β := Finset.le_sup' nextVal hjB
    simp only [nextVal, hj_lt, ↓reduceDIte] at hle1
    have hle2 : barMu C μ j n ≤ barMu C μ j ⟨m_star j, hj_lt⟩ :=
      barMu_antitone C hant j (by simp [Fin.le_def]; exact hn)
    exact le_trans hle2 (le_trans hle1 hβ_le_θ)

def excessRounds {K T : ℕ} (C : BlockPartition K) (m_star : Fin C.M → ℕ)
    (a : Fin T → Fin K) : Finset (Fin T) :=
  Finset.univ.filter (fun t : Fin T => m_star (C.block (a t)) ≤ seqBlockCountBefore C a t)

def missingPairs {K T : ℕ} (C : BlockPartition K) (m_star : Fin C.M → ℕ)
    (a : Fin T → Fin K) : Finset (Fin C.M × Fin T) :=
  Finset.univ.filter (fun p : Fin C.M × Fin T =>
    blockCountTotal C a p.1 ≤ p.2.val ∧ p.2.val < m_star p.1)

lemma card_excessRounds_eq_card_missingPairs {K T : ℕ} (C : BlockPartition K)
    (m_star : Fin C.M → ℕ) (hm : ∑ j : Fin C.M, m_star j = T) (a : Fin T → Fin K) :
    (excessRounds C m_star a).card = (missingPairs C m_star a).card := by
  classical
  have hm_le_T : ∀ j : Fin C.M, m_star j ≤ T := by
    intro j
    rw [← hm]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hcard_ex : (excessRounds C m_star a).card =
      ∑ j : Fin C.M, (blockCountTotal C a j - m_star j) := by
    have hpart : excessRounds C m_star a =
        Finset.univ.biUnion (fun j : Fin C.M =>
          Finset.univ.filter (fun t : Fin T =>
            C.block (a t) = j ∧ m_star j ≤ seqBlockCountBefore C a t)) := by
      ext t
      simp only [excessRounds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h; exact ⟨C.block (a t), rfl, h⟩
      · rintro ⟨j, rfl, h⟩; exact h
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      have hbij := seqBlockCountIdx_bij_on_block C a j
      have hcard_map :
          (Finset.univ.filter (fun t : Fin T =>
              C.block (a t) = j ∧ m_star j ≤ seqBlockCountBefore C a t)).card =
            (Finset.univ.filter (fun n : Fin T =>
              m_star j ≤ n.val ∧ n.val < blockCountTotal C a j)).card := by
        refine Finset.card_bij (fun t _ => seqBlockCountIdx C a t) ?_ ?_ ?_
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          refine ⟨ht.2, ?_⟩
          change seqBlockCountBefore C a t < blockCountTotal C a j
          rw [← ht.1]
          exact seqBlockCountBefore_lt_blockCountTotal C a t
        · intro t₁ ht₁ t₂ ht₂ hEq
          exact hbij.injOn
            (by simp [(Finset.mem_filter.mp ht₁).2.1])
            (by simp [(Finset.mem_filter.mp ht₂).2.1]) hEq
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
          obtain ⟨t, ht_mem, ht_eq⟩ := hbij.surjOn
            (by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact hn.2)
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht_mem
          refine ⟨t, ?_, ht_eq⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨ht_mem, ?_⟩
          have hval : seqBlockCountBefore C a t = n.val := congrArg Fin.val ht_eq
          rw [hval]
          exact hn.1
      rw [hcard_map]
      conv_rhs => rw [← Finset.card_range (blockCountTotal C a j - m_star j)]
      refine Finset.card_bij (fun (n : Fin T) _ => n.val - m_star j) ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hn ⊢
        omega
      · intro n₁ hn₁ n₂ hn₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn₁ hn₂
        dsimp only at hEq
        ext; omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        have hltT : m_star j + k < T := lt_of_lt_of_le (by omega) (blockCountTotal_le C a j)
        refine ⟨⟨m_star j + k, hltT⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · dsimp only; omega
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      exact hne (ht₁.1.symm.trans ht₂.1)
  have hcard_miss : (missingPairs C m_star a).card =
      ∑ j : Fin C.M, (m_star j - blockCountTotal C a j) := by
    have hpart : missingPairs C m_star a =
        Finset.univ.biUnion (fun j : Fin C.M =>
          (Finset.univ.filter (fun n : Fin T =>
            blockCountTotal C a j ≤ n.val ∧ n.val < m_star j)).image (fun n => (j, n))) := by
      ext ⟨j, n⟩
      simp only [missingPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨j, n, h, rfl, rfl⟩
      · rintro ⟨j', n', h, rfl, rfl⟩; exact h
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      conv_rhs => rw [← Finset.card_range (m_star j - blockCountTotal C a j)]
      refine Finset.card_bij (fun (n : Fin T) _ => n.val - blockCountTotal C a j) ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hn ⊢
        omega
      · intro n₁ hn₁ n₂ hn₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn₁ hn₂
        dsimp only at hEq
        ext; omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        have hltT : blockCountTotal C a j + k < T := lt_of_lt_of_le (by omega) (hm_le_T j)
        refine ⟨⟨blockCountTotal C a j + k, hltT⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · dsimp only; omega
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_image] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, rfl⟩
      rcases hp₂ with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  rw [hcard_ex, hcard_miss]
  have hsum_eq : ∑ j : Fin C.M, (blockCountTotal C a j - m_star j + m_star j) =
      ∑ j : Fin C.M, (m_star j - blockCountTotal C a j + blockCountTotal C a j) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hm, sum_blockCountTotal C a] at hsum_eq
  omega

lemma lemma_water_filling_decomp {K T : ℕ} (C : BlockPartition K)
    {μ : Fin K → Fin T → ℝ} (m_star : Fin C.M → ℕ) (θ_star : ℝ)
    (hm : ∑ j : Fin C.M, m_star j = T) (hJ : allocSum C μ m_star = J_star C μ)
    (a : Fin T → Fin K)
    (φ : {t : Fin T // t ∈ excessRounds C m_star a} ≃
         {p : Fin C.M × Fin T // p ∈ missingPairs C m_star a}) :
    J_star C μ - seqTotalMean C μ a =
      (∑ t ∈ Finset.univ \ excessRounds C m_star a,
          (barMu C μ (C.block (a t)) (seqBlockCountIdx C a t) -
            μ (a t) (seqBlockCountIdx C a t))) +
      (∑ t : {t : Fin T // t ∈ excessRounds C m_star a},
          (barMu C μ (φ t).1.1 (φ t).1.2 - θ_star)) +
      (∑ t : {t : Fin T // t ∈ excessRounds C m_star a},
          (θ_star - μ (a t.1) (seqBlockCountIdx C a t.1))) := by
  classical
  have hJ_split :
      J_star C μ =
        (∑ t ∈ Finset.univ \ excessRounds C m_star a,
          barMu C μ (C.block (a t)) (seqBlockCountIdx C a t)) +
        (∑ p ∈ missingPairs C m_star a, barMu C μ p.1 p.2) := by
    rw [← hJ]
    unfold allocSum
    have hsplit_j : ∀ j : Fin C.M,
        ∑ n ∈ Finset.univ.filter (fun n : Fin T => n.val < m_star j), barMu C μ j n =
          (∑ n ∈ Finset.univ.filter (fun n : Fin T =>
              n.val < blockCountTotal C a j ∧ n.val < m_star j), barMu C μ j n) +
          (∑ n ∈ Finset.univ.filter (fun n : Fin T =>
              blockCountTotal C a j ≤ n.val ∧ n.val < m_star j), barMu C μ j n) := by
      intro j
      rw [← Finset.sum_union]
      · congr 1
        ext n
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        omega
      · rw [Finset.disjoint_left]
        intro n hn₁ hn₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn₁ hn₂
        omega
    simp_rw [hsplit_j]
    rw [Finset.sum_add_distrib]
    congr 1
    · have hpart_nonex : Finset.univ \ excessRounds C m_star a =
          Finset.univ.biUnion (fun j : Fin C.M =>
            Finset.univ.filter (fun t : Fin T =>
              C.block (a t) = j ∧ seqBlockCountBefore C a t < m_star j)) := by
        ext t
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, excessRounds, Finset.mem_filter,
          not_le, Finset.mem_biUnion]
        constructor
        · intro h; exact ⟨C.block (a t), rfl, h⟩
        · rintro ⟨j, rfl, h⟩; exact h
      rw [hpart_nonex, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        have hbij := seqBlockCountIdx_bij_on_block C a j
        symm
        refine Finset.sum_nbij (seqBlockCountIdx C a) ?_ ?_ ?_ ?_
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          refine ⟨?_, ht.2⟩
          change seqBlockCountBefore C a t < blockCountTotal C a j
          rw [← ht.1]
          exact seqBlockCountBefore_lt_blockCountTotal C a t
        · intro t₁ ht₁ t₂ ht₂ hEq
          exact hbij.injOn
            (by simp [(Finset.mem_filter.mp ht₁).2.1])
            (by simp [(Finset.mem_filter.mp ht₂).2.1]) hEq
        · intro n hn
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hn
          obtain ⟨t, ht_mem, ht_eq⟩ := hbij.surjOn
            (by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact hn.1)
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht_mem
          refine ⟨t, ?_, ht_eq⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨ht_mem, ?_⟩
          have hval : seqBlockCountBefore C a t = n.val := congrArg Fin.val ht_eq
          rw [hval]
          exact hn.2
        · intro t ht
          have hblk : C.block (a t) = j := (Finset.mem_filter.mp ht).2.1
          rw [hblk]
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        exact hne (ht₁.1.symm.trans ht₂.1)
    · have hpart_miss : missingPairs C m_star a =
          Finset.univ.biUnion (fun j : Fin C.M =>
            (Finset.univ.filter (fun n : Fin T =>
              blockCountTotal C a j ≤ n.val ∧ n.val < m_star j)).image (fun n => (j, n))) := by
        ext ⟨j, n⟩
        simp only [missingPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · intro h; exact ⟨j, n, h, rfl, rfl⟩
        · rintro ⟨j', n', h, rfl, rfl⟩; exact h
      rw [hpart_miss, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_image] at hp₁ hp₂
        rcases hp₁ with ⟨_, _, rfl⟩
        rcases hp₂ with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
  have hmean_split :
      seqTotalMean C μ a =
        (∑ t ∈ Finset.univ \ excessRounds C m_star a, μ (a t) (seqBlockCountIdx C a t)) +
        (∑ t ∈ excessRounds C m_star a, μ (a t) (seqBlockCountIdx C a t)) := by
    unfold seqTotalMean
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
    ring
  have hmiss_phi :
      ∑ p ∈ missingPairs C m_star a, barMu C μ p.1 p.2 =
        ∑ t : {t : Fin T // t ∈ excessRounds C m_star a}, barMu C μ (φ t).1.1 (φ t).1.2 := by
    rw [← Finset.sum_coe_sort (missingPairs C m_star a) (fun p => barMu C μ p.1 p.2)]
    exact (Equiv.sum_comp φ (fun p => barMu C μ p.1.1 p.1.2)).symm
  have hex_coe :
      ∑ t ∈ excessRounds C m_star a, μ (a t) (seqBlockCountIdx C a t) =
        ∑ t : {t : Fin T // t ∈ excessRounds C m_star a},
          μ (a t.1) (seqBlockCountIdx C a t.1) := by
    rw [← Finset.sum_coe_sort (excessRounds C m_star a) (fun t => μ (a t) (seqBlockCountIdx C a t))]
  have _ := hm
  rw [hJ_split, hmean_split, hmiss_phi, hex_coe]
  simp only [Finset.sum_sub_distrib]
  ring

-- Section 8: Arm pull indexing helper and Lemma 2 (Anytime window concentration).

lemma armCountUpTo_strictMono {K t : ℕ} (a : Fin t → Fin K) (i : Fin K)
    {r₁ r₂ : Fin t} (hlt : r₁ < r₂) (h₂ : a r₂ = i) :
    armCountUpTo a r₁ i < armCountUpTo a r₂ i := by
  unfold armCountUpTo
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨le_trans hu.1 hlt.le, hu.2⟩
  · intro hEq
    have hr₂ : r₂ ∈ Finset.univ.filter (fun u : Fin t => u ≤ r₂ ∧ a u = i) := by
      simp [h₂]
    rw [← hEq] at hr₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₂
    exact (not_le_of_gt hlt) hr₂.1

lemma armCountUpTo_bij {K t : ℕ} (a : Fin t → Fin K) (i : Fin K) :
    Set.BijOn (fun r : Fin t => armCountUpTo a r i)
      (↑(Finset.univ.filter (fun r : Fin t => a r = i)))
      (↑(Finset.Icc 1 (armCountTotal a i))) := by
  have hmaps : Set.MapsTo (fun r : Fin t => armCountUpTo a r i)
      (↑(Finset.univ.filter (fun r : Fin t => a r = i)))
      (↑(Finset.Icc 1 (armCountTotal a i))) := by
    intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hr ⊢
    constructor
    · exact Finset.card_pos.mpr ⟨r, by simp [hr]⟩
    · refine Finset.card_le_card (fun u hu => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.2
  have hinj : Set.InjOn (fun r : Fin t => armCountUpTo a r i)
      (↑(Finset.univ.filter (fun r : Fin t => a r = i))) := by
    intro r₁ hr₁ r₂ hr₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exact absurd hEq (ne_of_lt (armCountUpTo_strictMono a i hlt hr₂))
    · rfl
    · exact absurd hEq.symm (ne_of_lt (armCountUpTo_strictMono a i hgt hr₁))
  have hcard : (Finset.Icc 1 (armCountTotal a i)).card ≤
      (Finset.univ.filter (fun r : Fin t => a r = i)).card := by
    simp [armCountTotal]
  exact ⟨hmaps, hinj, Finset.surjOn_of_injOn_of_card_le _ (fun r hr => hmaps hr) hinj hcard⟩

def windowNoiseSum {K T t : ℕ} (ht : t ≤ T) (C : BlockPartition K)
    (μ : Fin K → Fin T → ℝ) (h : Hist K t) (i : Fin K) (s₁ s₂ : ℕ) : ℝ :=
  ∑ r : Fin t,
    if histAction h r = i ∧ s₁ ≤ armCountUpTo (histActions h) r i ∧
        armCountUpTo (histActions h) r i ≤ s₂
    then histReward h r - μ i ⟨seqBlockCountBefore C (histActions h) r,
      lt_of_lt_of_le (seqBlockCountBefore_lt C (histActions h) r) ht⟩
    else 0

def windowSelectedCount {K t : ℕ} (a : Fin t → Fin K) (i : Fin K) (s₁ s₂ : ℕ) : ℕ :=
  (Finset.univ.filter (fun r : Fin t =>
    a r = i ∧ s₁ ≤ armCountUpTo a r i ∧ armCountUpTo a r i ≤ s₂)).card

lemma windowSelectedCount_eq_of_ge {K t : ℕ} (a : Fin t → Fin K) (i : Fin K)
    {s₁ s₂ : ℕ} (h1 : 1 ≤ s₁) (h12 : s₁ ≤ s₂) (hge : s₂ ≤ armCountTotal a i) :
    windowSelectedCount a i s₁ s₂ = s₂ - s₁ + 1 := by
  have hbij := armCountUpTo_bij a i
  unfold windowSelectedCount
  have hcard : (Finset.univ.filter (fun r : Fin t =>
      a r = i ∧ s₁ ≤ armCountUpTo a r i ∧ armCountUpTo a r i ≤ s₂)).card =
      (Finset.Icc s₁ s₂).card := by
    refine Finset.card_bij (fun r _ => armCountUpTo a r i) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hr ⊢
      exact hr.2
    · intro r₁ hr₁ r₂ hr₂ hEq
      exact hbij.injOn
        (by simp [(Finset.mem_filter.mp hr₁).2.1])
        (by simp [(Finset.mem_filter.mp hr₂).2.1]) hEq
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      obtain ⟨r, hr_mem, hr_eq⟩ := hbij.surjOn (a := k)
        (by simp only [Finset.mem_coe, Finset.mem_Icc]; exact ⟨by omega, by omega⟩)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr_mem
      refine ⟨r, ?_, hr_eq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only at hr_eq
      exact ⟨hr_mem, hr_eq.symm ▸ hk.1, hr_eq.symm ▸ hk.2⟩
  rw [hcard, Nat.card_Icc]
  omega

def expMart {K T : ℕ} (C : BlockPartition K) (μ : Fin K → Fin T → ℝ)
    (i : Fin K) (s₁ s₂ : ℕ) (lam : ℝ) : (r : ℕ) → r ≤ T → Hist K r → ℝ
  | 0, _, _ => 1
  | r + 1, hr, (h, (a, x)) =>
    expMart C μ i s₁ s₂ lam r (Nat.le_of_succ_le hr) h *
      if a = i ∧ s₁ ≤ armCountTotal (histActions h) i + 1 ∧
          armCountTotal (histActions h) i + 1 ≤ s₂
      then Real.exp (lam * (x - μ i ⟨blockCountTotal C (histActions h) (C.block i),
        lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block i)) hr⟩) - lam ^ 2 / 2)
      else 1

lemma expMart_pos {K T : ℕ} (C : BlockPartition K) (μ : Fin K → Fin T → ℝ)
    (i : Fin K) (s₁ s₂ : ℕ) (lam : ℝ) :
    ∀ (r : ℕ) (hr : r ≤ T) (h : Hist K r), 0 < expMart C μ i s₁ s₂ lam r hr h
  | 0, _, _ => by simp [expMart]
  | r + 1, hr, (h, (a, x)) => by
    unfold expMart
    split_ifs
    · exact mul_pos (expMart_pos C μ i s₁ s₂ lam r _ h) (Real.exp_pos _)
    · exact mul_pos (expMart_pos C μ i s₁ s₂ lam r _ h) zero_lt_one

lemma measurable_expMart {K T : ℕ} (C : BlockPartition K) (μ : Fin K → Fin T → ℝ)
    (i : Fin K) (s₁ s₂ : ℕ) (lam : ℝ) :
    ∀ (r : ℕ) (hr : r ≤ T), Measurable (expMart C μ i s₁ s₂ lam r hr)
  | 0, _ => measurable_const
  | r + 1, hr => by
    have ih := measurable_expMart C μ i s₁ s₂ lam r (Nat.le_of_succ_le hr)
    have hcond : MeasurableSet {p : Hist K (r + 1) |
        p.2.1 = i ∧ s₁ ≤ armCountTotal (histActions p.1) i + 1 ∧
          armCountTotal (histActions p.1) i + 1 ≤ s₂} := by
      have hmap : Measurable (fun p : Hist K (r + 1) => (p.2.1, histActions p.1)) :=
        (measurable_fst.comp measurable_snd).prodMk (measurable_histActions.comp measurable_fst)
      change MeasurableSet ((fun p : Hist K (r + 1) => (p.2.1, histActions p.1)) ⁻¹'
        {q : Fin K × (Fin r → Fin K) | q.1 = i ∧ s₁ ≤ armCountTotal q.2 i + 1 ∧
          armCountTotal q.2 i + 1 ≤ s₂})
      exact hmap MeasurableSet.of_discrete
    have hfactor : Measurable (fun p : Hist K (r + 1) =>
        if p.2.1 = i ∧ s₁ ≤ armCountTotal (histActions p.1) i + 1 ∧
            armCountTotal (histActions p.1) i + 1 ≤ s₂
        then Real.exp (lam * (p.2.2 - μ i ⟨blockCountTotal C (histActions p.1) (C.block i),
          lt_of_le_of_lt (blockCountTotal_le C (histActions p.1) (C.block i)) hr⟩) - lam ^ 2 / 2)
        else 1) := by
      refine Measurable.ite hcond ?_ measurable_const
      have hμ_meas : Measurable (fun p : Hist K (r + 1) =>
          μ i ⟨blockCountTotal C (histActions p.1) (C.block i),
            lt_of_le_of_lt (blockCountTotal_le C (histActions p.1) (C.block i)) hr⟩) :=
        (measurable_of_countable (fun a : Fin r → Fin K =>
          μ i ⟨blockCountTotal C a (C.block i),
            lt_of_le_of_lt (blockCountTotal_le C a (C.block i)) hr⟩)).comp
          (measurable_histActions.comp measurable_fst)
      exact Real.measurable_exp.comp
        ((measurable_const.mul ((measurable_snd.comp measurable_snd).sub hμ_meas)).sub measurable_const)
    exact (ih.comp measurable_fst).mul hfactor

lemma expMart_eq_exp_windowNoiseSum {K T : ℕ} (C : BlockPartition K)
    (μ : Fin K → Fin T → ℝ) (i : Fin K) (s₁ s₂ : ℕ) (lam : ℝ) :
    ∀ (r : ℕ) (hr : r ≤ T) (h : Hist K r),
      expMart C μ i s₁ s₂ lam r hr h =
        Real.exp (lam * windowNoiseSum hr C μ h i s₁ s₂ -
          (windowSelectedCount (histActions h) i s₁ s₂ : ℝ) * (lam ^ 2 / 2))
  | 0, _, _ => by
    simp [expMart, windowNoiseSum, windowSelectedCount]
  | r + 1, hr, (h, (a, x)) => by
    have ih := expMart_eq_exp_windowNoiseSum C μ i s₁ s₂ lam r (Nat.le_of_succ_le hr) h
    have hlast_cnt : armCountUpTo (histActions ((h, (a, x)) : Hist K (r + 1))) (Fin.last r) i =
        armCountTotal (histActions h) i + if a = i then 1 else 0 := by
      unfold armCountUpTo armCountTotal
      have hfilt : Finset.univ.filter (fun u : Fin (r + 1) =>
          u ≤ Fin.last r ∧ histActions ((h, (a, x)) : Hist K (r + 1)) u = i) =
          Finset.univ.filter (fun u : Fin (r + 1) => histActions ((h, (a, x)) : Hist K (r + 1)) u = i) := by
        ext u; simp [Fin.le_last]
      rw [hfilt, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      simp [histActions, histAction_succ_last, histAction_succ_castSucc]
    have hcast_cnt : ∀ u : Fin r,
        armCountUpTo (histActions ((h, (a, x)) : Hist K (r + 1))) u.castSucc i =
          armCountUpTo (histActions h) u i := by
      intro u
      unfold armCountUpTo
      refine Finset.card_bij (fun (v : Fin (r + 1)) hv =>
          ⟨v.val, lt_of_le_of_lt (Fin.le_def.mp (Finset.mem_filter.mp hv).2.1) u.isLt⟩) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        refine ⟨hv.1, ?_⟩
        have hv_eq : v = (⟨v.val, lt_of_le_of_lt (Fin.le_def.mp hv.1) u.isLt⟩ : Fin r).castSucc := by
          ext; rfl
        have hact := hv.2
        rw [hv_eq] at hact
        exact (histAction_succ_castSucc h a x _).symm.trans hact
      · intro v₁ _ v₂ _ hEq
        ext; simpa using congrArg Fin.val hEq
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨v.castSucc, ?_, by ext; rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_le_castSucc_iff]
        exact ⟨hv.1, by simpa [histActions, histAction_succ_castSucc] using hv.2⟩
    have hcast_blk : ∀ u : Fin r,
        seqBlockCountBefore C (histActions ((h, (a, x)) : Hist K (r + 1))) u.castSucc =
          seqBlockCountBefore C (histActions h) u := by
      intro u
      unfold seqBlockCountBefore
      refine Finset.card_bij (fun (v : Fin (r + 1)) hv =>
          ⟨v.val, lt_trans (Fin.lt_def.mp (Finset.mem_filter.mp hv).2.1) u.isLt⟩) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        refine ⟨hv.1, ?_⟩
        have hv_eq : v = (⟨v.val, lt_trans (Fin.lt_def.mp hv.1) u.isLt⟩ : Fin r).castSucc := by
          ext; rfl
        have hact := hv.2
        rw [hv_eq] at hact
        dsimp only [histActions] at hact ⊢
        rwa [histAction_succ_castSucc, histAction_succ_castSucc] at hact
      · intro v₁ _ v₂ _ hEq
        ext; simpa using congrArg Fin.val hEq
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨v.castSucc, ?_, by ext; rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_lt_castSucc_iff]
        exact ⟨hv.1, by simpa [histActions, histAction_succ_castSucc] using hv.2⟩
    have hlast_blk :
        seqBlockCountBefore C (histActions ((h, (a, x)) : Hist K (r + 1))) (Fin.last r) =
          blockCountTotal C (histActions h) (C.block a) := by
      have := seqBlockCountBefore_eq_prefix_blockCount C ((h, (a, x)) : Hist K (r + 1)) (Fin.last r)
      simpa [histAction_succ_last, histPrefix_succ] using this
    have hsum_step :
        windowNoiseSum hr C μ ((h, (a, x)) : Hist K (r + 1)) i s₁ s₂ =
          windowNoiseSum (Nat.le_of_succ_le hr) C μ h i s₁ s₂ +
            if a = i ∧ s₁ ≤ armCountTotal (histActions h) i + 1 ∧
                armCountTotal (histActions h) i + 1 ≤ s₂
            then x - μ i ⟨blockCountTotal C (histActions h) (C.block i),
              lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block i)) hr⟩
            else 0 := by
      unfold windowNoiseSum
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl (fun u _ => ?_)
        simp only [histAction_succ_castSucc, histReward_succ_castSucc, hcast_cnt u, hcast_blk u]
      · simp only [histAction_succ_last, histReward_succ_last, hlast_cnt, hlast_blk]
        by_cases ha : a = i
        · subst ha
          simp only [↓reduceIte, true_and]
        · simp [ha]
    have hcnt_step :
        windowSelectedCount (histActions (t := r + 1) (h, (a, x))) i s₁ s₂ =
          windowSelectedCount (histActions h) i s₁ s₂ +
            if a = i ∧ s₁ ≤ armCountTotal (histActions h) i + 1 ∧
                armCountTotal (histActions h) i + 1 ≤ s₂
            then 1 else 0 := by
      unfold windowSelectedCount
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [hcast_cnt u]
        simp only [histActions, histAction_succ_castSucc]
      · rw [hlast_cnt]
        simp only [histActions, histAction_succ_last]
        by_cases ha : a = i
        · subst ha; simp
        · simp [ha]
    change expMart C μ i s₁ s₂ lam (r + 1) hr (h, (a, x)) =
      Real.exp (lam * windowNoiseSum hr C μ (t := r + 1) (h, (a, x)) i s₁ s₂ -
        (windowSelectedCount (histActions (t := r + 1) (h, (a, x))) i s₁ s₂ : ℝ) * (lam ^ 2 / 2))
    rw [show expMart C μ i s₁ s₂ lam (r + 1) hr (h, (a, x)) =
        expMart C μ i s₁ s₂ lam r (Nat.le_of_succ_le hr) h *
          if a = i ∧ s₁ ≤ armCountTotal (histActions h) i + 1 ∧
              armCountTotal (histActions h) i + 1 ≤ s₂
          then Real.exp (lam * (x - μ i ⟨blockCountTotal C (histActions h) (C.block i),
            lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block i)) hr⟩) - lam ^ 2 / 2)
          else 1 from rfl]
    rw [ih, hsum_step, hcnt_step]
    split_ifs
    · rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    · simp

lemma lintegral_expMart_le_one {K T : ℕ} {v : ℝ} (C : BlockPartition K)
    (π : CausalPolicy K T) (ν : RottingInstance K T v)
    (i : Fin K) (s₁ s₂ : ℕ) (lam : ℝ) :
    ∀ (r : ℕ) (hr : r ≤ T),
      ∫⁻ h : Hist K r, ENNReal.ofReal (expMart C ν.μ i s₁ s₂ lam r hr h)
        ∂(trajMeasureUpTo C π ν r hr) ≤ 1
  | 0, _ => by
    simp [trajMeasureUpTo, expMart]
  | r + 1, hr => by
    have ih := lintegral_expMart_le_one C π ν i s₁ s₂ lam r (Nat.le_of_succ_le hr)
    unfold trajMeasureUpTo
    have hmeas : Measurable (fun p : Hist K (r + 1) =>
        ENNReal.ofReal (expMart C ν.μ i s₁ s₂ lam (r + 1) hr p)) :=
      ENNReal.measurable_ofReal.comp (measurable_expMart C ν.μ i s₁ s₂ lam (r + 1) hr)
    rw [Measure.lintegral_compProd hmeas]
    have hinner : ∀ h : Hist K r,
        ∫⁻ ix : Fin K × ℝ, ENNReal.ofReal (expMart C ν.μ i s₁ s₂ lam (r + 1) hr (h, ix))
          ∂(stepKernel C π ν r hr h) ≤
          ENNReal.ofReal (expMart C ν.μ i s₁ s₂ lam r (Nat.le_of_succ_le hr) h) := by
      intro h
      unfold stepKernel
      have hmeas_h : Measurable (fun ix : Fin K × ℝ =>
          ENNReal.ofReal (expMart C ν.μ i s₁ s₂ lam (r + 1) hr (h, ix))) :=
        hmeas.comp (measurable_const.prodMk measurable_id)
      rw [Kernel.lintegral_compProd _ _ _ hmeas_h]
      have hstep_i : ∀ a : Fin K,
          ∫⁻ x : ℝ, ENNReal.ofReal (expMart C ν.μ i s₁ s₂ lam (r + 1) hr (h, (a, x)))
            ∂(rewardKernel C ν r hr (h, a)) ≤
            ENNReal.ofReal (expMart C ν.μ i s₁ s₂ lam r (Nat.le_of_succ_le hr) h) := by
        intro a
        have hexp : ∀ x : ℝ, expMart C ν.μ i s₁ s₂ lam (r + 1) hr (h, (a, x)) =
            expMart C ν.μ i s₁ s₂ lam r (Nat.le_of_succ_le hr) h *
              if a = i ∧ s₁ ≤ armCountTotal (histActions h) i + 1 ∧
                  armCountTotal (histActions h) i + 1 ≤ s₂
              then Real.exp (lam * (x - ν.μ i ⟨blockCountTotal C (histActions h) (C.block i),
                lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block i)) hr⟩) - lam ^ 2 / 2)
              else 1 := fun _ => rfl
        simp_rw [hexp]
        by_cases hcond : a = i ∧ s₁ ≤ armCountTotal (histActions h) i + 1 ∧
            armCountTotal (histActions h) i + 1 ≤ s₂
        · rcases hcond with ⟨rfl, hs₁, hs₂⟩
          simp only [true_and, hs₁, hs₂, ↓reduceIte]
          have hposZ := (expMart_pos C ν.μ a s₁ s₂ lam r (Nat.le_of_succ_le hr) h).le
          set c : Fin T := ⟨blockCountTotal C (histActions h) (C.block a),
            lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block a)) hr⟩
          have hfac : ∀ x : ℝ,
              ENNReal.ofReal (expMart C ν.μ a s₁ s₂ lam r (Nat.le_of_succ_le hr) h *
                Real.exp (lam * (x - ν.μ a c) - lam ^ 2 / 2)) =
              ENNReal.ofReal (expMart C ν.μ a s₁ s₂ lam r (Nat.le_of_succ_le hr) h *
                Real.exp (-(lam ^ 2 / 2))) *
              ENNReal.ofReal (Real.exp (lam * (x - ν.μ a c))) := by
            intro x
            rw [← ENNReal.ofReal_mul (mul_nonneg hposZ (Real.exp_pos _).le)]
            congr 1
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
          simp_rw [hfac]
          rw [lintegral_const_mul _ (f := fun x : ℝ => ENNReal.ofReal (Real.exp (lam * (x - ν.μ a c))))
            (by fun_prop)]
          rw [rewardKernel_apply]
          have hsub := ν.subgaussian a c
          have hint := hsub.integrable_exp_mul lam
          have hmgf := hsub.mgf_le lam
          rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
          calc ENNReal.ofReal (expMart C ν.μ a s₁ s₂ lam r (Nat.le_of_succ_le hr) h *
                  Real.exp (-(lam ^ 2 / 2))) *
                ENNReal.ofReal (∫ x, Real.exp (lam * (x - ν.μ a c)) ∂(ν.P a c))
              ≤ ENNReal.ofReal (expMart C ν.μ a s₁ s₂ lam r (Nat.le_of_succ_le hr) h *
                  Real.exp (-(lam ^ 2 / 2))) *
                ENNReal.ofReal (Real.exp (lam ^ 2 / 2)) := by
                gcongr
                simpa [mgf] using hmgf
            _ = ENNReal.ofReal (expMart C ν.μ a s₁ s₂ lam r (Nat.le_of_succ_le hr) h) := by
                rw [← ENNReal.ofReal_mul (mul_nonneg hposZ (Real.exp_pos _).le)]
                congr 1
                rw [mul_assoc, ← Real.exp_add]
                simp
        · simp only [hcond, ↓reduceIte, mul_one]
          rw [lintegral_const, measure_univ, mul_one]
      calc ∫⁻ a, (∫⁻ x, ENNReal.ofReal (expMart C ν.μ i s₁ s₂ lam (r + 1) hr (h, (a, x)))
              ∂(rewardKernel C ν r hr (h, a))) ∂(π.actionKernel r hr h)
          ≤ ∫⁻ _, ENNReal.ofReal (expMart C ν.μ i s₁ s₂ lam r (Nat.le_of_succ_le hr) h)
              ∂(π.actionKernel r hr h) := lintegral_mono hstep_i
        _ = ENNReal.ofReal (expMart C ν.μ i s₁ s₂ lam r (Nat.le_of_succ_le hr) h) := by
            simp
    exact le_trans (lintegral_mono hinner) ih

def goodEventAt {K T : ℕ} (C : BlockPartition K) (μ : Fin K → Fin T → ℝ)
    (t : ℕ) (ht : t < T) (h : Hist K t) : Prop :=
  ∀ (i : Fin K) (s₁ s₂ : ℕ), 1 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t →
    armCountTotal (histActions h) i < s₂ ∨
    |windowNoiseSum ht.le C μ h i s₁ s₂| / ((s₂ - s₁ + 1 : ℕ) : ℝ) ≤
      Real.sqrt (2 * Real.log (2 * ((t + 1 : ℕ) : ℝ) ^ 5) / ((s₂ - s₁ + 1 : ℕ) : ℝ))

def goodEventFull {K T : ℕ} (C : BlockPartition K) (μ : Fin K → Fin T → ℝ)
    (t : ℕ) (ht : t < T) (h : Hist K T) : Prop :=
  goodEventAt C μ t ht (histPrefix ht.le h)

lemma measurable_windowNoiseSum {K T t : ℕ} (ht : t ≤ T) (C : BlockPartition K)
    (μ : Fin K → Fin T → ℝ) (i : Fin K) (s₁ s₂ : ℕ) :
    Measurable (fun h : Hist K t => windowNoiseSum ht C μ h i s₁ s₂) := by
  refine measurable_of_piecewise_actions (fun a => ?_)
  refine ⟨fun h => ∑ r : Fin t,
      if a r = i ∧ s₁ ≤ armCountUpTo a r i ∧ armCountUpTo a r i ≤ s₂
      then histReward h r - μ i ⟨seqBlockCountBefore C a r,
        lt_of_lt_of_le (seqBlockCountBefore_lt C a r) ht⟩
      else 0, ?_, ?_⟩
  · refine Finset.measurable_sum _ (fun r _ => ?_)
    split_ifs
    · exact (measurable_histReward r).sub measurable_const
    · exact measurable_const
  · intro h ha
    unfold windowNoiseSum
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp [← ha, histActions]

lemma measurableSet_goodEventAt {K T : ℕ} (C : BlockPartition K) (μ : Fin K → Fin T → ℝ)
    (t : ℕ) (ht : t < T) : MeasurableSet {h : Hist K t | goodEventAt C μ t ht h} := by
  have hset : {h : Hist K t | goodEventAt C μ t ht h} =
      ⋂ i : Fin K, ⋂ s₁ ∈ Finset.Icc 1 t, ⋂ s₂ ∈ Finset.Icc s₁ t,
        ({h : Hist K t | armCountTotal (histActions h) i < s₂} ∪
         {h : Hist K t | |windowNoiseSum ht.le C μ h i s₁ s₂| / ((s₂ - s₁ + 1 : ℕ) : ℝ) ≤
           Real.sqrt (2 * Real.log (2 * ((t + 1 : ℕ) : ℝ) ^ 5) / ((s₂ - s₁ + 1 : ℕ) : ℝ))}) := by
    ext h
    simp only [Set.mem_setOf_eq, goodEventAt, Set.mem_iInter, Finset.mem_Icc, Set.mem_union]
    constructor
    · intro hh i s₁ hs₁ s₂ hs₂
      exact hh i s₁ s₂ hs₁.1 hs₂.1 hs₂.2
    · intro hh i s₁ s₂ h1 h12 h2t
      exact hh i s₁ ⟨h1, le_trans h12 h2t⟩ s₂ ⟨h12, h2t⟩
  rw [hset]
  refine MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun s₁ =>
    MeasurableSet.iInter (fun _ => MeasurableSet.iInter (fun s₂ =>
      MeasurableSet.iInter (fun _ => ?_)))))
  refine MeasurableSet.union ?_ ?_
  · change MeasurableSet (histActions ⁻¹' {a : Fin t → Fin K | armCountTotal a i < s₂})
    exact measurable_histActions MeasurableSet.of_discrete
  · exact measurableSet_le
      (((measurable_windowNoiseSum ht.le C μ i s₁ s₂).abs).div_const _)
      measurable_const

lemma measurableSet_goodEventFull {K T : ℕ} (C : BlockPartition K) (μ : Fin K → Fin T → ℝ)
    (t : ℕ) (ht : t < T) : MeasurableSet {h : Hist K T | goodEventFull C μ t ht h} :=
  (measurable_histPrefix ht.le) (measurableSet_goodEventAt C μ t ht)

lemma single_window_tail_bound {K T : ℕ} {v : ℝ} (C : BlockPartition K)
    (π : CausalPolicy K T) (ν : RottingInstance K T v)
    (t : ℕ) (ht : t < T) (i : Fin K) (s₁ s₂ : ℕ)
    (h1 : 1 ≤ s₁) (h12 : s₁ ≤ s₂) :
    trajMeasureUpTo C π ν t ht.le
      {h : Hist K t | s₂ ≤ armCountTotal (histActions h) i ∧
        Real.sqrt (2 * Real.log (2 * ((t + 1 : ℕ) : ℝ) ^ 5) / ((s₂ - s₁ + 1 : ℕ) : ℝ)) <
          |windowNoiseSum ht.le C ν.μ h i s₁ s₂| / ((s₂ - s₁ + 1 : ℕ) : ℝ)} ≤
      ENNReal.ofReal (1 / ((t + 1 : ℕ) : ℝ) ^ 5) := by
  let w : ℕ := s₂ - s₁ + 1
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1_pos : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos t
  have hlog_pos : 0 < Real.log (2 * ((t + 1 : ℕ) : ℝ) ^ 5) := by
    apply Real.log_pos
    have hpow : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) ^ 5 := one_le_pow₀ ht1_pos
    linarith
  let a : ℝ := Real.sqrt (2 * Real.log (2 * ((t + 1 : ℕ) : ℝ) ^ 5) / (w : ℝ))
  have ha_sq : a ^ 2 = 2 * Real.log (2 * ((t + 1 : ℕ) : ℝ) ^ 5) / (w : ℝ) :=
    Real.sq_sqrt (div_nonneg (by linarith) hw_pos.le)
  have hwa_sq : (w : ℝ) * a ^ 2 / 2 = Real.log (2 * ((t + 1 : ℕ) : ℝ) ^ 5) := by
    rw [ha_sq]
    field_simp [hw_pos.ne']
  have hone_side : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      trajMeasureUpTo C π ν t ht.le
        {h : Hist K t | s₂ ≤ armCountTotal (histActions h) i ∧
          (w : ℝ) * a < sgn * windowNoiseSum ht.le C ν.μ h i s₁ s₂} ≤
        ENNReal.ofReal (1 / (2 * ((t + 1 : ℕ) : ℝ) ^ 5)) := by
    intro sgn hsgn
    have hsgn_sq : (sgn * a) ^ 2 = a ^ 2 := by
      rcases hsgn with rfl | rfl <;> ring
    let lam : ℝ := sgn * a
    let thresh : ℝ := Real.exp ((w : ℝ) * a ^ 2 / 2)
    have hthresh_pos : 0 < thresh := Real.exp_pos _
    have hsub : {h : Hist K t | s₂ ≤ armCountTotal (histActions h) i ∧
        (w : ℝ) * a < sgn * windowNoiseSum ht.le C ν.μ h i s₁ s₂} ⊆
        {h : Hist K t | ENNReal.ofReal thresh ≤
          ENNReal.ofReal (expMart C ν.μ i s₁ s₂ lam t ht.le h)} := by
      intro h ⟨hge, hlt⟩
      simp only [Set.mem_setOf_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [expMart_eq_exp_windowNoiseSum]
      rw [windowSelectedCount_eq_of_ge (histActions h) i h1 h12 hge]
      change Real.exp ((w : ℝ) * a ^ 2 / 2) ≤
        Real.exp (lam * windowNoiseSum ht.le C ν.μ h i s₁ s₂ - (w : ℝ) * (lam ^ 2 / 2))
      rw [Real.exp_le_exp]
      have hlam_sq : lam ^ 2 = a ^ 2 := hsgn_sq
      have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
      have hmul : (w : ℝ) * a ^ 2 ≤ a * (sgn * windowNoiseSum ht.le C ν.μ h i s₁ s₂) := by
        have := mul_le_mul_of_nonneg_left hlt.le ha_nonneg
        linarith
      have hrew : lam * windowNoiseSum ht.le C ν.μ h i s₁ s₂ =
          a * (sgn * windowNoiseSum ht.le C ν.μ h i s₁ s₂) := by
        dsimp only [lam]; ring
      rw [hlam_sq, hrew]
      linarith
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := trajMeasureUpTo C π ν t ht.le)
      (ENNReal.measurable_ofReal.comp (measurable_expMart C ν.μ i s₁ s₂ lam t ht.le)).aemeasurable
      (ENNReal.ofReal thresh)
    have hle1 := lintegral_expMart_le_one C π ν i s₁ s₂ lam t ht.le
    have hprod_le : ENNReal.ofReal thresh *
        trajMeasureUpTo C π ν t ht.le
          {h : Hist K t | ENNReal.ofReal thresh ≤
            ENNReal.ofReal (expMart C ν.μ i s₁ s₂ lam t ht.le h)} ≤ 1 :=
      le_trans hmarkov hle1
    have hthresh_val : thresh = 2 * ((t + 1 : ℕ) : ℝ) ^ 5 := by
      dsimp only [thresh]
      rw [hwa_sq, Real.exp_log (by positivity)]
    have hinv : ENNReal.ofReal (1 / (2 * ((t + 1 : ℕ) : ℝ) ^ 5)) =
        (ENNReal.ofReal thresh)⁻¹ := by
      rw [hthresh_val, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
    calc trajMeasureUpTo C π ν t ht.le
            {h : Hist K t | s₂ ≤ armCountTotal (histActions h) i ∧
              (w : ℝ) * a < sgn * windowNoiseSum ht.le C ν.μ h i s₁ s₂}
        ≤ trajMeasureUpTo C π ν t ht.le
            {h : Hist K t | ENNReal.ofReal thresh ≤
              ENNReal.ofReal (expMart C ν.μ i s₁ s₂ lam t ht.le h)} := measure_mono hsub
      _ ≤ 1 / ENNReal.ofReal thresh := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hthresh_pos).ne')
            (Or.inl ENNReal.ofReal_ne_top), mul_comm]
          exact hprod_le
      _ = ENNReal.ofReal (1 / (2 * ((t + 1 : ℕ) : ℝ) ^ 5)) := by
          rw [one_div, hinv]
  have hunion : {h : Hist K t | s₂ ≤ armCountTotal (histActions h) i ∧
      a < |windowNoiseSum ht.le C ν.μ h i s₁ s₂| / (w : ℝ)} ⊆
      {h : Hist K t | s₂ ≤ armCountTotal (histActions h) i ∧
        (w : ℝ) * a < 1 * windowNoiseSum ht.le C ν.μ h i s₁ s₂} ∪
      {h : Hist K t | s₂ ≤ armCountTotal (histActions h) i ∧
        (w : ℝ) * a < (-1) * windowNoiseSum ht.le C ν.μ h i s₁ s₂} := by
    intro h ⟨hge, hlt⟩
    have hlt' : (w : ℝ) * a < |windowNoiseSum ht.le C ν.μ h i s₁ s₂| := by
      rw [lt_div_iff₀ hw_pos] at hlt
      linarith
    rcases lt_abs.mp hlt' with hpos | hneg
    · exact Or.inl ⟨hge, by linarith⟩
    · exact Or.inr ⟨hge, by linarith⟩
  calc trajMeasureUpTo C π ν t ht.le
          {h : Hist K t | s₂ ≤ armCountTotal (histActions h) i ∧
            a < |windowNoiseSum ht.le C ν.μ h i s₁ s₂| / (w : ℝ)}
      ≤ trajMeasureUpTo C π ν t ht.le
          ({h : Hist K t | s₂ ≤ armCountTotal (histActions h) i ∧
            (w : ℝ) * a < 1 * windowNoiseSum ht.le C ν.μ h i s₁ s₂} ∪
           {h : Hist K t | s₂ ≤ armCountTotal (histActions h) i ∧
            (w : ℝ) * a < (-1) * windowNoiseSum ht.le C ν.μ h i s₁ s₂}) := measure_mono hunion
    _ ≤ trajMeasureUpTo C π ν t ht.le
          {h : Hist K t | s₂ ≤ armCountTotal (histActions h) i ∧
            (w : ℝ) * a < 1 * windowNoiseSum ht.le C ν.μ h i s₁ s₂} +
        trajMeasureUpTo C π ν t ht.le
          {h : Hist K t | s₂ ≤ armCountTotal (histActions h) i ∧
            (w : ℝ) * a < (-1) * windowNoiseSum ht.le C ν.μ h i s₁ s₂} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (1 / (2 * ((t + 1 : ℕ) : ℝ) ^ 5)) +
        ENNReal.ofReal (1 / (2 * ((t + 1 : ℕ) : ℝ) ^ 5)) :=
        add_le_add (hone_side 1 (Or.inl rfl)) (hone_side (-1) (Or.inr rfl))
    _ = ENNReal.ofReal (1 / ((t + 1 : ℕ) : ℝ) ^ 5) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

lemma card_pairs_Icc (t : ℕ) :
    ∑ s₁ ∈ Finset.Icc 1 t, (Finset.Icc s₁ t).card = t * (t + 1) / 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : t + 1 ∉ Finset.Icc 1 t := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hrest : ∑ s₁ ∈ Finset.Icc 1 t, (Finset.Icc s₁ (t + 1)).card =
        ∑ s₁ ∈ Finset.Icc 1 t, ((Finset.Icc s₁ t).card + 1) := by
      refine Finset.sum_congr rfl (fun s₁ hs₁ => ?_)
      simp only [Finset.mem_Icc] at hs₁
      simp only [Nat.card_Icc]
      omega
    rw [hrest, Finset.sum_add_distrib, ih]
    simp only [Nat.card_Icc, Finset.sum_const, smul_eq_mul, mul_one]
    have heven : 2 ∣ t * (t + 1) := Nat.even_mul_succ_self t |>.two_dvd
    obtain ⟨q, hq⟩ := heven
    have hq2 : (t + 1) * (t + 1 + 1) = 2 * (q + (t + 1)) := by
      have : (t + 1) * (t + 1 + 1) = t * (t + 1) + 2 * (t + 1) := by ring
      rw [this, hq]
      ring
    rw [hq, hq2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
    omega

lemma goodEventFull_compl_measure_le {K T : ℕ} {v : ℝ} (C : BlockPartition K)
    (π : CausalPolicy K T) (ν : RottingInstance K T v) (t : ℕ) (ht : t < T) :
    (trajMeasure C π ν).real {h : Hist K T | ¬ goodEventFull C ν.μ t ht h} ≤
      (K : ℝ) * (t : ℝ) / (2 * ((t + 1 : ℕ) : ℝ) ^ 4) := by
  have hmap := map_histPrefix_trajMeasureUpTo C π ν (t := T) (s := t) ht.le le_rfl
  have hpre : {h : Hist K T | ¬ goodEventFull C ν.μ t ht h} =
      histPrefix ht.le ⁻¹' {h : Hist K t | ¬ goodEventAt C ν.μ t ht h} := rfl
  have hmeas_eq : trajMeasure C π ν {h : Hist K T | ¬ goodEventFull C ν.μ t ht h} =
      trajMeasureUpTo C π ν t ht.le {h : Hist K t | ¬ goodEventAt C ν.μ t ht h} := by
    have hpre' : {h : Hist K T | ¬ goodEventFull C ν.μ t ht h} =
        histPrefix ht.le ⁻¹' ({h : Hist K t | goodEventAt C ν.μ t ht h}ᶜ) := rfl
    rw [hpre', ← Measure.map_apply (measurable_histPrefix ht.le)
      (measurableSet_goodEventAt C ν.μ t ht).compl, trajMeasure, hmap]
    rfl
  have hcompl_sub : {h : Hist K t | ¬ goodEventAt C ν.μ t ht h} ⊆
      ⋃ i : Fin K, ⋃ s₁ ∈ Finset.Icc 1 t, ⋃ s₂ ∈ Finset.Icc s₁ t,
        {h : Hist K t | s₂ ≤ armCountTotal (histActions h) i ∧
          Real.sqrt (2 * Real.log (2 * ((t + 1 : ℕ) : ℝ) ^ 5) / ((s₂ - s₁ + 1 : ℕ) : ℝ)) <
            |windowNoiseSum ht.le C ν.μ h i s₁ s₂| / ((s₂ - s₁ + 1 : ℕ) : ℝ)} := by
    intro h hh
    simp only [Set.mem_setOf_eq, goodEventAt, not_forall, not_or, not_lt, not_le] at hh
    rcases hh with ⟨i, s₁, s₂, h1, h12, h2t, hge, hlt⟩
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_setOf_eq]
    exact ⟨i, s₁, ⟨h1, le_trans h12 h2t⟩, s₂, ⟨h12, h2t⟩, hge, hlt⟩
  have henn : trajMeasureUpTo C π ν t ht.le {h : Hist K t | ¬ goodEventAt C ν.μ t ht h} ≤
      ENNReal.ofReal ((K : ℝ) * (t : ℝ) / (2 * ((t + 1 : ℕ) : ℝ) ^ 4)) := by
    calc trajMeasureUpTo C π ν t ht.le {h : Hist K t | ¬ goodEventAt C ν.μ t ht h}
        ≤ trajMeasureUpTo C π ν t ht.le
            (⋃ i : Fin K, ⋃ s₁ ∈ Finset.Icc 1 t, ⋃ s₂ ∈ Finset.Icc s₁ t,
              {h : Hist K t | s₂ ≤ armCountTotal (histActions h) i ∧
                Real.sqrt (2 * Real.log (2 * ((t + 1 : ℕ) : ℝ) ^ 5) / ((s₂ - s₁ + 1 : ℕ) : ℝ)) <
                  |windowNoiseSum ht.le C ν.μ h i s₁ s₂| / ((s₂ - s₁ + 1 : ℕ) : ℝ)}) :=
          measure_mono hcompl_sub
      _ ≤ ∑ i : Fin K, ∑ s₁ ∈ Finset.Icc 1 t, ∑ s₂ ∈ Finset.Icc s₁ t,
            trajMeasureUpTo C π ν t ht.le
              {h : Hist K t | s₂ ≤ armCountTotal (histActions h) i ∧
                Real.sqrt (2 * Real.log (2 * ((t + 1 : ℕ) : ℝ) ^ 5) / ((s₂ - s₁ + 1 : ℕ) : ℝ)) <
                  |windowNoiseSum ht.le C ν.μ h i s₁ s₂| / ((s₂ - s₁ + 1 : ℕ) : ℝ)} := by
          refine le_trans (measure_iUnion_fintype_le _ _) (Finset.sum_le_sum (fun i _ => ?_))
          refine le_trans (measure_biUnion_finset_le _ _) (Finset.sum_le_sum (fun s₁ _ => ?_))
          exact measure_biUnion_finset_le _ _
      _ ≤ ∑ _i : Fin K, ∑ s₁ ∈ Finset.Icc 1 t, ∑ _s₂ ∈ Finset.Icc s₁ t,
            ENNReal.ofReal (1 / ((t + 1 : ℕ) : ℝ) ^ 5) := by
          refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun s₁ hs₁ =>
            Finset.sum_le_sum (fun s₂ hs₂ => ?_)))
          exact single_window_tail_bound C π ν t ht i s₁ s₂
            (Finset.mem_Icc.mp hs₁).1 (Finset.mem_Icc.mp hs₂).1
      _ = ((K * (t * (t + 1) / 2) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / ((t + 1 : ℕ) : ℝ) ^ 5) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.sum_mul, ← mul_assoc]
          congr 1
          have hsum_cast : (∑ s₁ ∈ Finset.Icc 1 t, ((Finset.Icc s₁ t).card : ℝ≥0∞)) =
              ((t * (t + 1) / 2 : ℕ) : ℝ≥0∞) := by
            rw [← Nat.cast_sum, card_pairs_Icc]
          rw [hsum_cast, Nat.cast_mul]
      _ = ENNReal.ofReal ((K : ℝ) * (t : ℝ) / (2 * ((t + 1 : ℕ) : ℝ) ^ 4)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          have hdiv : ((t * (t + 1) / 2 : ℕ) : ℝ) = (t : ℝ) * ((t + 1 : ℕ) : ℝ) / 2 := by
            have heven : 2 ∣ t * (t + 1) := (Nat.even_mul_succ_self t).two_dvd
            have hcast : ((t * (t + 1) / 2 : ℕ) : ℝ) * 2 = ((t * (t + 1) : ℕ) : ℝ) := by
              exact_mod_cast Nat.div_mul_cancel heven
            have hnat : ((t * (t + 1) : ℕ) : ℝ) = (t : ℝ) * ((t + 1 : ℕ) : ℝ) := by push_cast; rfl
            linarith
          rw [Nat.cast_mul, hdiv]
          have ht1 : ((t + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
          field_simp [ht1]
  rw [Measure.real, hmeas_eq]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) henn

lemma sum_goodEventFull_compl_le {K T : ℕ} {v : ℝ} (hK : 1 ≤ K) (hT : K ≤ T)
    (C : BlockPartition K) (π : CausalPolicy K T) (ν : RottingInstance K T v) :
    ∑ t : Fin T, (if K ≤ t.val then
        (trajMeasure C π ν).real {h : Hist K T | ¬ goodEventFull C ν.μ t.val t.isLt h}
      else 0) ≤ 1 / (4 * (K : ℝ)) := by
  have hterm : ∀ t : Fin T,
      (if K ≤ t.val then
          (trajMeasure C π ν).real {h : Hist K T | ¬ goodEventFull C ν.μ t.val t.isLt h}
        else 0) ≤
      if K ≤ t.val then
        (K : ℝ) / 4 * (1 / (t.val : ℝ) ^ 2 - 1 / ((t.val + 1 : ℕ) : ℝ) ^ 2)
      else 0 := by
    intro t
    split_ifs with hKt
    · refine le_trans (goodEventFull_compl_measure_le C π ν t.val t.isLt) ?_
      have ht_pos : (0 : ℝ) < (t.val : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hK hKt)
      have ht1_pos : (0 : ℝ) < ((t.val + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hcast : ((t.val + 1 : ℕ) : ℝ) = (t.val : ℝ) + 1 := by push_cast; rfl
      rw [hcast]
      have h1 : (0 : ℝ) < (t.val : ℝ) + 1 := by linarith
      have hineq : (t.val : ℝ) / (2 * ((t.val : ℝ) + 1) ^ 4) ≤
          1 / 4 * (1 / (t.val : ℝ) ^ 2 - 1 / ((t.val : ℝ) + 1) ^ 2) := by
        rw [div_sub_div _ _ (pow_ne_zero 2 ht_pos.ne') (pow_ne_zero 2 h1.ne')]
        rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h1' : (1 * ((t.val : ℝ) + 1) ^ 2 - (t.val : ℝ) ^ 2 * 1) * (2 * ((t.val : ℝ) + 1) ^ 4) -
            (t.val : ℝ) * (((t.val : ℝ) ^ 2 * ((t.val : ℝ) + 1) ^ 2) * 4) =
            2 * ((t.val : ℝ) + 1) ^ 2 * (5 * (t.val : ℝ) ^ 2 + 4 * (t.val : ℝ) + 1) := by ring
        nlinarith [sq_nonneg ((t.val : ℝ) + 1), sq_nonneg (t.val : ℝ)]
      calc (K : ℝ) * (t.val : ℝ) / (2 * ((t.val : ℝ) + 1) ^ 4)
          = (K : ℝ) * ((t.val : ℝ) / (2 * ((t.val : ℝ) + 1) ^ 4)) := by ring
        _ ≤ (K : ℝ) * (1 / 4 * (1 / (t.val : ℝ) ^ 2 - 1 / ((t.val : ℝ) + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left hineq (Nat.cast_nonneg K)
        _ = (K : ℝ) / 4 * (1 / (t.val : ℝ) ^ 2 - 1 / ((t.val : ℝ) + 1) ^ 2) := by ring
    · exact le_rfl
  calc ∑ t : Fin T, (if K ≤ t.val then
          (trajMeasure C π ν).real {h : Hist K T | ¬ goodEventFull C ν.μ t.val t.isLt h}
        else 0)
      ≤ ∑ t : Fin T, (if K ≤ t.val then
          (K : ℝ) / 4 * (1 / (t.val : ℝ) ^ 2 - 1 / ((t.val + 1 : ℕ) : ℝ) ^ 2)
        else 0) := Finset.sum_le_sum (fun t _ => hterm t)
    _ = ∑ t ∈ Finset.Ico K T,
          (K : ℝ) / 4 * (1 / (t : ℝ) ^ 2 - 1 / ((t + 1 : ℕ) : ℝ) ^ 2) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at ht ⊢
          exact ⟨ht, t.isLt⟩
        · intro t₁ _ t₂ _ h; ext; exact h
        · intro n hn
          simp only [Finset.mem_Ico] at hn
          exact ⟨⟨n, hn.2⟩, by simp [hn.1], rfl⟩
        · intro _ _; rfl
    _ = (K : ℝ) / 4 * ∑ t ∈ Finset.Ico K T,
          (1 / (t : ℝ) ^ 2 - 1 / ((t + 1 : ℕ) : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
    _ = (K : ℝ) / 4 * (1 / (K : ℝ) ^ 2 - 1 / (T : ℝ) ^ 2) := by
        congr 1
        have htele : ∀ n : ℕ, K ≤ n →
            ∑ t ∈ Finset.Ico K n, (1 / (t : ℝ) ^ 2 - 1 / ((t + 1 : ℕ) : ℝ) ^ 2) =
              1 / (K : ℝ) ^ 2 - 1 / (n : ℝ) ^ 2 := by
          intro n hKn
          induction n with
          | zero =>
            have hK0 : K = 0 := Nat.eq_zero_of_le_zero hKn
            omega
          | succ n ih =>
            by_cases hEq : K = n + 1
            · subst hEq; simp
            · have hKn' : K ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne hKn hEq)
              rw [Finset.sum_Ico_succ_top hKn', ih hKn']
              ring
        exact htele T hT
    _ ≤ (K : ℝ) / 4 * (1 / (K : ℝ) ^ 2) := by
        have hsub : 1 / (K : ℝ) ^ 2 - 1 / (T : ℝ) ^ 2 ≤ 1 / (K : ℝ) ^ 2 := by
          have : (0 : ℝ) ≤ 1 / (T : ℝ) ^ 2 := by positivity
          linarith
        exact mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = 1 / (4 * (K : ℝ)) := by
        have hKpos : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hKpos]

lemma rawUCBWindowSet_eq_range {K t : ℕ} (a : Fin t → Fin K) (i : Fin K) {w : ℕ}
    (hwn : w ≤ armCountTotal a i) :
    rawUCBWindowSet a i w =
      Finset.univ.filter (fun r : Fin t =>
        a r = i ∧ armCountTotal a i - w + 1 ≤ armCountUpTo a r i ∧
          armCountUpTo a r i ≤ armCountTotal a i) := by
  ext r
  simp only [rawUCBWindowSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ha, hlt⟩
    have hle : armCountUpTo a r i ≤ armCountTotal a i := by
      refine Finset.card_le_card (fun u hu => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.2
    exact ⟨ha, by omega, hle⟩
  · rintro ⟨ha, hge, _⟩
    exact ⟨ha, by omega⟩

lemma card_rawUCBWindowSet {K t : ℕ} (a : Fin t → Fin K) (i : Fin K) {w : ℕ}
    (hw1 : 1 ≤ w) (hwn : w ≤ armCountTotal a i) :
    (rawUCBWindowSet a i w).card = w := by
  rw [rawUCBWindowSet_eq_range a i hwn]
  have h := windowSelectedCount_eq_of_ge a i (s₁ := armCountTotal a i - w + 1)
    (s₂ := armCountTotal a i) (by omega) (by omega) le_rfl
  unfold windowSelectedCount at h
  rw [h]
  omega

lemma goodEventAt_rawUCBIndex_bounds {K T : ℕ} {v : ℝ} (C : BlockPartition K)
    (ν : RottingInstance K T v) (t : ℕ) (ht : t < T) (h : Hist K t)
    (hgood : goodEventAt C ν.μ t ht h) (i : Fin K) (hn : 0 < armCountTotal (histActions h) i) :
    ν.μ i ⟨blockCountTotal C (histActions h) (C.block i),
        lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block i)) ht⟩ ≤
      rawUCBIndex h i ∧
    ∀ w ∈ Finset.Icc 1 (armCountTotal (histActions h) i),
      rawUCBIndex h i ≤
        (∑ r ∈ rawUCBWindowSet (histActions h) i w,
          ν.μ i ⟨seqBlockCountBefore C (histActions h) r,
            lt_of_lt_of_le (seqBlockCountBefore_lt C (histActions h) r) ht.le⟩) / (w : ℝ) +
        2 * Real.sqrt (2 * Real.log (2 * ((t + 1 : ℕ) : ℝ) ^ 5) / (w : ℝ)) := by
  let n := armCountTotal (histActions h) i
  have hnt : n ≤ t := by
    simpa [n, armCountTotal] using Finset.card_filter_le (Finset.univ : Finset (Fin t))
      (fun r => histActions h r = i)
  have hwin_err : ∀ w ∈ Finset.Icc 1 n,
      |(∑ r ∈ rawUCBWindowSet (histActions h) i w, histReward h r) / (w : ℝ) -
        (∑ r ∈ rawUCBWindowSet (histActions h) i w,
          ν.μ i ⟨seqBlockCountBefore C (histActions h) r,
            lt_of_lt_of_le (seqBlockCountBefore_lt C (histActions h) r) ht.le⟩) / (w : ℝ)| ≤
        Real.sqrt (2 * Real.log (2 * ((t + 1 : ℕ) : ℝ) ^ 5) / (w : ℝ)) := by
    intro w hw
    have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
    have hwn : w ≤ n := (Finset.mem_Icc.mp hw).2
    let s₁ := n - w + 1
    have hspec := hgood i s₁ n (by omega) (by omega) hnt
    have hnotlt : ¬ armCountTotal (histActions h) i < n := lt_irrefl n
    have hbound := hspec.resolve_left hnotlt
    have hw_eq : n - s₁ + 1 = w := by dsimp only [s₁]; omega
    rw [hw_eq] at hbound
    have hsum_eq :
        windowNoiseSum ht.le C ν.μ h i s₁ n =
          (∑ r ∈ rawUCBWindowSet (histActions h) i w, histReward h r) -
          (∑ r ∈ rawUCBWindowSet (histActions h) i w,
            ν.μ i ⟨seqBlockCountBefore C (histActions h) r,
              lt_of_lt_of_le (seqBlockCountBefore_lt C (histActions h) r) ht.le⟩) := by
      unfold windowNoiseSum
      rw [← Finset.sum_filter]
      have hset_eq : Finset.univ.filter (fun r : Fin t =>
          histAction h r = i ∧ s₁ ≤ armCountUpTo (histActions h) r i ∧
            armCountUpTo (histActions h) r i ≤ n) = rawUCBWindowSet (histActions h) i w :=
        (rawUCBWindowSet_eq_range (histActions h) i hwn).symm
      rw [hset_eq, Finset.sum_sub_distrib]
    rw [← sub_div, ← hsum_eq, abs_div, Nat.abs_cast]
    exact hbound
  constructor
  · unfold rawUCBIndex
    simp only [hn, ↓reduceDIte]
    refine Finset.le_inf' _ _ (fun w hw => ?_)
    have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
    have hwn : w ≤ n := (Finset.mem_Icc.mp hw).2
    have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
    have herr := (abs_le.mp (hwin_err w hw)).1
    have hmono :
        ν.μ i ⟨blockCountTotal C (histActions h) (C.block i),
            lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block i)) ht⟩ ≤
        (∑ r ∈ rawUCBWindowSet (histActions h) i w,
          ν.μ i ⟨seqBlockCountBefore C (histActions h) r,
            lt_of_lt_of_le (seqBlockCountBefore_lt C (histActions h) r) ht.le⟩) / (w : ℝ) := by
      rw [le_div_iff₀ hw_pos]
      have hcard := card_rawUCBWindowSet (histActions h) i hw1 hwn
      calc ν.μ i ⟨blockCountTotal C (histActions h) (C.block i),
              lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block i)) ht⟩ * (w : ℝ)
          = ∑ _r ∈ rawUCBWindowSet (histActions h) i w,
              ν.μ i ⟨blockCountTotal C (histActions h) (C.block i),
                lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block i)) ht⟩ := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ r ∈ rawUCBWindowSet (histActions h) i w,
              ν.μ i ⟨seqBlockCountBefore C (histActions h) r,
                lt_of_lt_of_le (seqBlockCountBefore_lt C (histActions h) r) ht.le⟩ := by
            refine Finset.sum_le_sum (fun r hr => ?_)
            have hact : histActions h r = i := (Finset.mem_filter.mp hr).2.1
            have hlt_blk : seqBlockCountBefore C (histActions h) r <
                blockCountTotal C (histActions h) (C.block i) := by
              rw [← hact]
              exact seqBlockCountBefore_lt_blockCountTotal C (histActions h) r
            exact ν.antitone i (by simp [Fin.le_def]; exact hlt_blk.le)
    unfold rawUCBWindowScore
    linarith
  · intro w hw
    have hle_score : rawUCBIndex h i ≤ rawUCBWindowScore h i w := by
      unfold rawUCBIndex
      simp only [hn, ↓reduceDIte]
      exact Finset.inf'_le (fun w' => rawUCBWindowScore h i w') hw
    have herr := (abs_le.mp (hwin_err w hw)).2
    unfold rawUCBWindowScore at hle_score
    linarith

end

open scoped Classical

noncomputable section

-- Section 9: Elementary analytic inequalities for the upper bound.

lemma sum_inv_sqrt_le (m : ℕ) :
    ∑ u ∈ Finset.Icc 1 m, 1 / Real.sqrt (u : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hpos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m))
    have hstep : 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) + 2 * Real.sqrt (m : ℝ) ≤
        2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
      rw [div_add' _ _ _ hpos.ne', div_le_iff₀ hpos]
      have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      have hsq2 : (2 * Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 ≤
          (2 * ((m + 1 : ℕ) : ℝ) - 1) ^ 2 := by
        have hmul : (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 =
            (m : ℝ) * ((m + 1 : ℕ) : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
        have hrew : (2 * Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 =
            4 * (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 := by ring
        rw [hrew, hmul, hcast]
        nlinarith
      have hnn1 : 0 ≤ 2 * Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
      have hnn2 : 0 ≤ 2 * ((m + 1 : ℕ) : ℝ) - 1 := by
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith
      have hle : 2 * Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
          2 * ((m + 1 : ℕ) : ℝ) - 1 := by
        nlinarith [sq_nonneg (2 * Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) -
          (2 * ((m + 1 : ℕ) : ℝ) - 1))]
      nlinarith
    linarith

lemma sum_sqrt_le_sqrt_mul_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, Real.sqrt (f i) ≤ Real.sqrt ((s.card : ℝ) * ∑ i ∈ s, f i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => Real.sqrt (f i))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsq : ∑ i ∈ s, Real.sqrt (f i) ^ 2 = ∑ i ∈ s, f i :=
    Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hf i hi))
  rw [hsq] at hcs
  exact Real.le_sqrt_of_sq_le hcs

lemma young_one_third_two_thirds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ ((1 : ℝ) / 3) * y ^ ((2 : ℝ) / 3) ≤ x / 3 + 2 * y / 3 := by
  let u : ℝ := x ^ ((1 : ℝ) / 3)
  let v : ℝ := y ^ ((1 : ℝ) / 3)
  have hu : 0 ≤ u := Real.rpow_nonneg hx _
  have hv : 0 ≤ v := Real.rpow_nonneg hy _
  have hu3 : u ^ 3 = x := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hv3 : v ^ 3 = y := by
    dsimp only [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    norm_num
  have hv2 : y ^ ((2 : ℝ) / 3) = v ^ 2 := by
    dsimp only [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    norm_num
  change u * y ^ ((2 : ℝ) / 3) ≤ x / 3 + 2 * y / 3
  rw [hv2, ← hu3, ← hv3]
  have hid : u ^ 3 + 2 * v ^ 3 - 3 * (u * v ^ 2) = (u - v) ^ 2 * (u + 2 * v) := by ring
  have hnn : 0 ≤ (u - v) ^ 2 * (u + 2 * v) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

lemma holder_one_third_two_thirds {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, (a i) ^ ((1 : ℝ) / 3) * (b i) ^ ((2 : ℝ) / 3) ≤
      (∑ i ∈ s, a i) ^ ((1 : ℝ) / 3) * (∑ i ∈ s, b i) ^ ((2 : ℝ) / 3) := by
  set A : ℝ := ∑ i ∈ s, a i
  set B : ℝ := ∑ i ∈ s, b i
  have hA : 0 ≤ A := Finset.sum_nonneg ha
  have hB : 0 ≤ B := Finset.sum_nonneg hb
  rcases hA.eq_or_lt with hA0 | hApos
  · have ha0 : ∀ i ∈ s, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hA0.symm
    have hlhs : ∑ i ∈ s, (a i) ^ ((1 : ℝ) / 3) * (b i) ^ ((2 : ℝ) / 3) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      rw [ha0 i hi, Real.zero_rpow (by norm_num), zero_mul]
    rw [hlhs]
    exact mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)
  · rcases hB.eq_or_lt with hB0 | hBpos
    · have hb0 : ∀ i ∈ s, b i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hb).mp hB0.symm
      have hlhs : ∑ i ∈ s, (a i) ^ ((1 : ℝ) / 3) * (b i) ^ ((2 : ℝ) / 3) = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        rw [hb0 i hi, Real.zero_rpow (by norm_num), mul_zero]
      rw [hlhs]
      exact mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)
    · have hnorm : ∑ i ∈ s, (a i / A) ^ ((1 : ℝ) / 3) * (b i / B) ^ ((2 : ℝ) / 3) ≤ 1 := by
        calc ∑ i ∈ s, (a i / A) ^ ((1 : ℝ) / 3) * (b i / B) ^ ((2 : ℝ) / 3)
            ≤ ∑ i ∈ s, ((a i / A) / 3 + 2 * (b i / B) / 3) :=
              Finset.sum_le_sum (fun i hi => young_one_third_two_thirds
                (div_nonneg (ha i hi) hApos.le) (div_nonneg (hb i hi) hBpos.le))
          _ = (∑ i ∈ s, a i) / (3 * A) + 2 * (∑ i ∈ s, b i) / (3 * B) := by
              rw [Finset.sum_add_distrib]
              congr 1
              · simp_rw [div_div, ← Finset.sum_div]
                ring
              · simp_rw [mul_div_assoc, div_div, ← Finset.mul_sum, ← Finset.sum_div]
                ring
          _ = 1 := by
              change A / (3 * A) + 2 * B / (3 * B) = 1
              field_simp [hApos.ne', hBpos.ne']
              ring
      have hABpos : 0 < A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) :=
        mul_pos (Real.rpow_pos_of_pos hApos _) (Real.rpow_pos_of_pos hBpos _)
      have hmul := mul_le_mul_of_nonneg_right hnorm hABpos.le
      rw [one_mul, Finset.sum_mul] at hmul
      refine le_trans (le_of_eq ?_) hmul
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Real.div_rpow (ha i hi) hApos.le, Real.div_rpow (hb i hi) hBpos.le]
      field_simp [(Real.rpow_pos_of_pos hApos _).ne', (Real.rpow_pos_of_pos hBpos _).ne']

lemma sqrt_one_add_le {x : ℝ} (hx : 0 ≤ x) : Real.sqrt (1 + x) ≤ 1 + Real.sqrt x := by
  have hnn : 0 ≤ 1 + Real.sqrt x := by positivity
  rw [Real.sqrt_le_left hnn]
  nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]

lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hle2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at hhalf
    have hmul := mul_le_mul_of_nonneg_right hhalf hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [hsq]
  nlinarith

lemma log_two_T_pow_five_gt_one {T : ℕ} (hT : 3 ≤ T) :
    1 < Real.log (2 * (T : ℝ) ^ 5) := by
  have hT3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have h1 : Real.exp 1 < 2 * (T : ℝ) ^ 5 := by
    have he := exp_one_le_four
    have hpow : (243 : ℝ) ≤ (T : ℝ) ^ 5 := by
      calc (243 : ℝ) = 3 ^ 5 := by norm_num
        _ ≤ (T : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hT3 5
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (2 * (T : ℝ) ^ 5) := Real.log_lt_log (Real.exp_pos 1) h1

lemma log_two_KT_gt_one {K T : ℕ} (hK : 3 ≤ K) (hT : K ≤ T) :
    1 < Real.log (2 * (K : ℝ) * (T : ℝ)) := by
  have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hT3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast le_trans hK hT
  have he := exp_one_le_four
  have h1 : Real.exp 1 < 2 * (K : ℝ) * (T : ℝ) := by nlinarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (2 * (K : ℝ) * (T : ℝ)) := Real.log_lt_log (Real.exp_pos 1) h1

lemma log_two_T_pow_five_le {K T : ℕ} (hK : 3 ≤ K) (hT : K ≤ T) :
    Real.log (2 * (T : ℝ) ^ 5) ≤ 5 * Real.log (2 * (K : ℝ) * (T : ℝ)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < K) hT
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  rw [show 5 * Real.log (2 * (K : ℝ) * (T : ℝ)) = Real.log ((2 * (K : ℝ) * (T : ℝ)) ^ 5) from by
    rw [Real.log_pow]; ring]
  refine Real.log_le_log (by positivity) ?_
  have hpow : (2 : ℝ) ≤ (2 * (K : ℝ)) ^ 5 := by
    have : (2 : ℝ) ≤ 2 * (K : ℝ) := by linarith
    calc (2 : ℝ) ≤ 2 ^ 5 := by norm_num
      _ ≤ (2 * (K : ℝ)) ^ 5 := pow_le_pow_left₀ (by norm_num) this 5
  calc 2 * (T : ℝ) ^ 5
      ≤ (2 * (K : ℝ)) ^ 5 * (T : ℝ) ^ 5 := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (2 * (K : ℝ) * (T : ℝ)) ^ 5 := by ring

-- Section 10: Shared contiguous-window RAW-UCB helper for Lemmas 3 and 4.

lemma rawUCB_init_action {K T : ℕ} (hK : 0 < K) (hT : K ≤ T) {h : Hist K T}
    (hraw : isDetTrajectory (rawUCBStep hK) h) (i : Fin K) :
    histAction h ⟨i.val, lt_of_lt_of_le i.isLt hT⟩ = i := by
  have hact := hraw ⟨i.val, lt_of_lt_of_le i.isLt hT⟩
  simp only [rawUCBStep, i.isLt, ↓reduceDIte] at hact
  exact hact

lemma rawUCB_armCountTotal_pos {K T : ℕ} (hK : 0 < K) (hT : K ≤ T) {h : Hist K T}
    (hraw : isDetTrajectory (rawUCBStep hK) h) {t : Fin T} (hKt : K ≤ t.val) (i : Fin K) :
    0 < armCountTotal (histActions (histPrefix t.isLt.le h)) i := by
  unfold armCountTotal
  refine Finset.card_pos.mpr ⟨⟨i.val, lt_of_lt_of_le i.isLt hKt⟩, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, histActions]
  rw [histAction_prefix t.isLt.le h ⟨i.val, lt_of_lt_of_le i.isLt hKt⟩]
  exact rawUCB_init_action hK hT hraw i

lemma rawUCB_second_pull_ge_K {K T : ℕ} (hK : 0 < K) {h : Hist K T}
    (hraw : isDetTrajectory (rawUCBStep hK) h) {s₁ s₂ : Fin T} (hlt : s₁ < s₂)
    (heq : histAction h s₁ = histAction h s₂) : K ≤ s₂.val := by
  by_contra hltK
  push_neg at hltK
  have hs₁K : s₁.val < K := lt_trans (Fin.lt_def.mp hlt) hltK
  have h1 := hraw s₁
  have h2 := hraw s₂
  simp only [rawUCBStep, hs₁K, hltK, ↓reduceDIte] at h1 h2
  rw [h1, h2] at heq
  have hval : s₁.val = s₂.val := by simpa using congrArg Fin.val heq
  exact (ne_of_lt (Fin.lt_def.mp hlt)) hval

def rankBefore {T : ℕ} (S : Finset (Fin T)) (s : Fin T) : ℕ :=
  (S.filter (fun u => u < s)).card

lemma rankBefore_bij {T : ℕ} (S : Finset (Fin T)) :
    Set.BijOn (rankBefore S) (↑S) (↑(Finset.range S.card)) := by
  have hstrict : ∀ {u₁ u₂ : Fin T}, u₁ ∈ S → u₂ ∈ S → u₁ < u₂ → rankBefore S u₁ < rankBefore S u₂ := by
    intro u₁ u₂ hu₁ _ hlt
    unfold rankBefore
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, fun hEq => ?_⟩
    · simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_trans hx.2 hlt⟩
    · have hu₁_in : u₁ ∈ S.filter (fun u => u < u₂) := Finset.mem_filter.mpr ⟨hu₁, hlt⟩
      rw [← hEq] at hu₁_in
      exact (lt_irrefl u₁) (Finset.mem_filter.mp hu₁_in).2
  have hmaps : Set.MapsTo (rankBefore S) (↑S) (↑(Finset.range S.card)) := by
    intro s hs
    simp only [Finset.mem_coe, Finset.mem_range] at hs ⊢
    unfold rankBefore
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun hEq => ?_⟩
    have hs_in : s ∈ S.filter (fun u => u < s) := hEq.symm ▸ hs
    exact (lt_irrefl s) (Finset.mem_filter.mp hs_in).2
  have hinj : Set.InjOn (rankBefore S) (↑S) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    simp only [Finset.mem_coe] at hu₁ hu₂
    rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
    · exact absurd hEq (ne_of_lt (hstrict hu₁ hu₂ hlt))
    · rfl
    · exact absurd hEq.symm (ne_of_lt (hstrict hu₂ hu₁ hgt))
  have hcard : (Finset.range S.card).card ≤ S.card := by simp
  exact ⟨hmaps, hinj, Finset.surjOn_of_injOn_of_card_le _ (fun s hs => hmaps hs) hinj hcard⟩

lemma convex_arm_pulls_rawUCB_bound {K T : ℕ} {v : ℝ} (hK : 0 < K) (hT : K ≤ T)
    (C : BlockPartition K) (ν : RottingInstance K T v) {h : Hist K T}
    (hraw : isDetTrajectory (rawUCBStep hK) h)
    (i : Fin K) (S : Finset (Fin T))
    (hS_arm : ∀ s ∈ S, histAction h s = i)
    (hS_conv : ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ u : Fin T, histAction h u = i → s₁ < u → u < s₂ → u ∈ S)
    {s : Fin T} (hs : s ∈ S) (hr : 1 ≤ rankBefore S s)
    (hgood : goodEventFull C ν.μ s.val s.isLt h) (a_star : Fin K) :
    ν.μ a_star ⟨blockCountTotal C (histActions (histPrefix s.isLt.le h)) (C.block a_star),
      lt_of_le_of_lt (blockCountTotal_le C _ _) s.isLt⟩ ≤
      (∑ u ∈ S.filter (fun u => u < s), ν.μ i (seqBlockCountIdx C (histActions h) u)) /
        (rankBefore S s : ℝ) +
      2 * Real.sqrt (2 * Real.log (2 * (T : ℝ) ^ 5) / (rankBefore S s : ℝ)) := by
  let w : ℕ := rankBefore S s
  have hw_pos : 0 < w := hr
  have hS_lt_nonempty : (S.filter (fun u => u < s)).Nonempty := Finset.card_pos.mp hw_pos
  obtain ⟨u₀, hu₀⟩ := hS_lt_nonempty
  have hu₀S : u₀ ∈ S := (Finset.mem_filter.mp hu₀).1
  have hu₀_lt : u₀ < s := (Finset.mem_filter.mp hu₀).2
  have hKs : K ≤ s.val :=
    rawUCB_second_pull_ge_K hK hraw hu₀_lt ((hS_arm u₀ hu₀S).trans (hS_arm s hs).symm)
  let h_prev : Hist K s.val := histPrefix s.isLt.le h
  have ha_pos : 0 < armCountTotal (histActions h_prev) a_star :=
    rawUCB_armCountTotal_pos hK hT hraw hKs a_star
  have hi_pos : 0 < armCountTotal (histActions h_prev) i :=
    rawUCB_armCountTotal_pos hK hT hraw hKs i
  have hbound_a := (goodEventAt_rawUCBIndex_bounds C ν s.val s.isLt h_prev hgood a_star ha_pos).1
  have hbound_i := (goodEventAt_rawUCBIndex_bounds C ν s.val s.isLt h_prev hgood i hi_pos).2
  have hsel : rawUCBIndex h_prev a_star ≤ rawUCBIndex h_prev i := by
    have hact_s := hraw s
    have hnotlt : ¬ s.val < K := not_lt.mpr hKs
    simp only [rawUCBStep, hnotlt, ↓reduceDIte] at hact_s
    rw [hS_arm s hs] at hact_s
    rw [hact_s]
    exact le_selectArgmax hK (fun a => rawUCBIndex h_prev a) a_star
  have hcast_eq : ∀ u : Fin s.val,
      histAction h_prev u = histAction h (Fin.castLE s.isLt.le u) :=
    fun u => histAction_prefix s.isLt.le h u
  have hblk_cast : ∀ u : Fin s.val,
      seqBlockCountBefore C (histActions h_prev) u =
        seqBlockCountBefore C (histActions h) (Fin.castLE s.isLt.le u) := by
    intro u
    unfold seqBlockCountBefore
    refine Finset.card_bij (fun (v : Fin s.val) _ => Fin.castLE s.isLt.le v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨Fin.lt_def.mpr hv.1, ?_⟩
      simpa [histActions, hcast_eq] using hv.2
    · intro v₁ _ v₂ _ hEq
      ext; simpa using congrArg Fin.val hEq
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hv_lt : v.val < s.val := lt_trans (Fin.lt_def.mp hv.1) u.isLt
      refine ⟨⟨v.val, hv_lt⟩, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hv.1, ?_⟩
      have hcast_v : Fin.castLE s.isLt.le (⟨v.val, hv_lt⟩ : Fin s.val) = v := by ext; rfl
      have hblk_v := hv.2
      dsimp only [histActions] at hblk_v ⊢
      rw [hcast_eq, hcast_eq, hcast_v]
      exact hblk_v
  let T_S : Finset (Fin s.val) :=
    Finset.univ.filter (fun u : Fin s.val => Fin.castLE s.isLt.le u ∈ S)
  have hcard_TS : T_S.card = w := by
    unfold w rankBefore
    refine Finset.card_bij (fun (u : Fin s.val) _ => Fin.castLE s.isLt.le u) ?_ ?_ ?_
    · intro u hu
      simp only [T_S, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨hu, u.isLt⟩
    · intro u₁ _ u₂ _ hEq
      ext; simpa using congrArg Fin.val hEq
    · intro u hu
      simp only [Finset.mem_filter] at hu
      refine ⟨⟨u.val, Fin.lt_def.mp hu.2⟩, ?_, by ext; rfl⟩
      simp only [T_S, Finset.mem_filter, Finset.mem_univ, true_and]
      have : Fin.castLE s.isLt.le (⟨u.val, Fin.lt_def.mp hu.2⟩ : Fin s.val) = u := by ext; rfl
      rw [this]
      exact hu.1
  have hTS_sub_arm : T_S ⊆ Finset.univ.filter (fun u : Fin s.val => histActions h_prev u = i) := by
    intro u hu
    simp only [T_S, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    dsimp only [histActions]
    rw [hcast_eq]
    exact hS_arm _ hu
  have hw_le_n : w ≤ armCountTotal (histActions h_prev) i := by
    rw [← hcard_TS]
    exact Finset.card_le_card hTS_sub_arm
  have hTS_eq_win : T_S = rawUCBWindowSet (histActions h_prev) i w := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro u hu
      have hu_arm : histActions h_prev u = i := (Finset.mem_filter.mp (hTS_sub_arm hu)).2
      have htot_split : armCountTotal (histActions h_prev) i =
          armCountUpTo (histActions h_prev) u i +
            (Finset.univ.filter (fun v : Fin s.val => u < v ∧ histActions h_prev v = i)).card := by
        unfold armCountTotal armCountUpTo
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · intro hv
            rcases le_or_gt v u with hle | hgt
            · exact Or.inl ⟨hle, hv⟩
            · exact Or.inr ⟨hgt, hv⟩
          · rintro (⟨_, hv⟩ | ⟨_, hv⟩) <;> exact hv
        · rw [Finset.disjoint_left]
          intro v hv₁ hv₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
          exact (not_le_of_gt hv₂.1) hv₁.1
      have hgt_sub : Finset.univ.filter (fun v : Fin s.val => u < v ∧ histActions h_prev v = i) ⊆
          T_S.erase u := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine Finset.mem_erase.mpr ⟨ne_of_gt hv.1, ?_⟩
        simp only [T_S, Finset.mem_filter, Finset.mem_univ, true_and]
        have huS : Fin.castLE s.isLt.le u ∈ S := (Finset.mem_filter.mp hu).2
        have hv_act : histAction h (Fin.castLE s.isLt.le v) = i := by
          rw [← hcast_eq]; exact hv.2
        exact hS_conv _ huS s hs (Fin.castLE s.isLt.le v) hv_act
          (Fin.lt_def.mpr hv.1) v.isLt
      have hgt_lt : (Finset.univ.filter (fun v : Fin s.val => u < v ∧ histActions h_prev v = i)).card < w := by
        calc (Finset.univ.filter (fun v : Fin s.val => u < v ∧ histActions h_prev v = i)).card
            ≤ (T_S.erase u).card := Finset.card_le_card hgt_sub
          _ = w - 1 := by rw [Finset.card_erase_of_mem hu, hcard_TS]
          _ < w := Nat.sub_lt hw_pos Nat.one_pos
      simp only [rawUCBWindowSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hu_arm, by omega⟩
    · rw [card_rawUCBWindowSet (histActions h_prev) i hr hw_le_n, hcard_TS]
  have hsum_eq :
      ∑ r ∈ rawUCBWindowSet (histActions h_prev) i w,
          ν.μ i ⟨seqBlockCountBefore C (histActions h_prev) r,
            lt_of_lt_of_le (seqBlockCountBefore_lt C (histActions h_prev) r) s.isLt.le⟩ =
        ∑ u ∈ S.filter (fun u => u < s), ν.μ i (seqBlockCountIdx C (histActions h) u) := by
    rw [← hTS_eq_win]
    refine Finset.sum_bij (fun (r : Fin s.val) _ => Fin.castLE s.isLt.le r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [T_S, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact ⟨hr, r.isLt⟩
    · intro r₁ _ r₂ _ hEq
      ext; simpa using congrArg Fin.val hEq
    · intro u hu
      simp only [Finset.mem_filter] at hu
      refine ⟨⟨u.val, Fin.lt_def.mp hu.2⟩, ?_, by ext; rfl⟩
      simp only [T_S, Finset.mem_filter, Finset.mem_univ, true_and]
      have : Fin.castLE s.isLt.le (⟨u.val, Fin.lt_def.mp hu.2⟩ : Fin s.val) = u := by ext; rfl
      rw [this]
      exact hu.1
    · intro r _
      congr 1
      ext
      exact hblk_cast r
  have hlog_le : Real.log (2 * ((s.val + 1 : ℕ) : ℝ) ^ 5) ≤ Real.log (2 * (T : ℝ) ^ 5) := by
    refine Real.log_le_log (by positivity) ?_
    have hsT : ((s.val + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast s.isLt
    gcongr
  have hbi := hbound_i w (Finset.mem_Icc.mpr ⟨hr, hw_le_n⟩)
  rw [hsum_eq] at hbi
  have hsqrt_le :
      Real.sqrt (2 * Real.log (2 * ((s.val + 1 : ℕ) : ℝ) ^ 5) / (w : ℝ)) ≤
        Real.sqrt (2 * Real.log (2 * (T : ℝ) ^ 5) / (w : ℝ)) := by
    apply Real.sqrt_le_sqrt
    gcongr
  have hchain := le_trans (le_trans hbound_a hsel) hbi
  linarith

-- Section 11: Lemma 3 (Sample-path bound on excess-pull regret across all K arms).

lemma lemma_excess_pull_bound {K T : ℕ} {v : ℝ} (hK : 0 < K) (hT : K ≤ T)
    (C : BlockPartition K) (ν : RottingInstance K T v)
    (m_star : Fin C.M → ℕ) (θ_star : ℝ)
    (hθ_mem : θ_star ∈ Set.Icc (0 : ℝ) 1)
    (hθ_lo : ∀ (j : Fin C.M) (n : Fin T), n.val < m_star j → θ_star ≤ barMu C ν.μ j n)
    (hθ_hi : ∀ (j : Fin C.M) (n : Fin T), m_star j ≤ n.val → barMu C ν.μ j n ≤ θ_star)
    {h : Hist K T} (hraw : isDetTrajectory (rawUCBStep hK) h)
    (φ : {t : Fin T // t ∈ excessRounds C m_star (histActions h)} ≃
         {p : Fin C.M × Fin T // p ∈ missingPairs C m_star (histActions h)}) :
    (∑ t : {t : Fin T // t ∈ excessRounds C m_star (histActions h)},
        (barMu C ν.μ (φ t).1.1 (φ t).1.2 - θ_star)) +
    (∑ t : {t : Fin T // t ∈ excessRounds C m_star (histActions h)},
        (θ_star - ν.μ (histAction h t.1) (seqBlockCountIdx C (histActions h) t.1))) ≤
      2 * (K : ℝ) + 6 * Real.sqrt (2 * Real.log (2 * (T : ℝ) ^ 5) * (K : ℝ) * (T : ℝ)) +
      2 * ∑ t ∈ excessRounds C m_star (histActions h),
        (if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) := by
  classical
  let a := histActions h
  let L_T : ℝ := Real.log (2 * (T : ℝ) ^ 5)
  have hLT_nonneg : 0 ≤ L_T := by
    apply Real.log_nonneg
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
    have hpow : (1 : ℝ) ≤ (T : ℝ) ^ 5 := one_le_pow₀ hT1
    linarith
  let E : Fin K → Finset (Fin T) := fun i =>
    (excessRounds C m_star a).filter (fun s => a s = i)
  have hE_arm : ∀ i s, s ∈ E i → histAction h s = i := fun i s hs => (Finset.mem_filter.mp hs).2
  have hE_conv : ∀ i, ∀ s₁ ∈ E i, ∀ s₂ ∈ E i, ∀ u : Fin T,
      histAction h u = i → s₁ < u → u < s₂ → u ∈ E i := by
    intro i s₁ hs₁ _ _ u hu hlt _
    have hs₁_ex : m_star (C.block i) ≤ seqBlockCountBefore C a s₁ := by
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs₁).1).2
      dsimp only [a, histActions] at h1 ⊢
      rwa [hE_arm i s₁ hs₁] at h1
    have hmono : seqBlockCountBefore C a s₁ < seqBlockCountBefore C a u :=
      seqBlockCountBefore_strictMono_on_block C a hlt
        (by dsimp only [a, histActions]; rw [hE_arm i s₁ hs₁, hu])
    simp only [E, excessRounds, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, hu⟩
    dsimp only [a, histActions]
    rw [hu]
    exact le_trans hs₁_ex (le_of_lt hmono)
  have hstar_at : ∀ (i : Fin K) (s : Fin T) (hs : s ∈ E i)
      (hr : 1 ≤ rankBefore (E i) s) (hgood : goodEventFull C ν.μ s.val s.isLt h),
      let t_sub : {t : Fin T // t ∈ excessRounds C m_star a} := ⟨s, (Finset.mem_filter.mp hs).1⟩
      θ_star ≤ barMu C ν.μ (φ t_sub).1.1 (φ t_sub).1.2 ∧
      barMu C ν.μ (φ t_sub).1.1 (φ t_sub).1.2 ≤
        (∑ u ∈ (E i).filter (fun u => u < s), ν.μ i (seqBlockCountIdx C a u)) /
          (rankBefore (E i) s : ℝ) +
        2 * Real.sqrt (2 * L_T / (rankBefore (E i) s : ℝ)) := by
    intro i s hs hr hgood t_sub
    have hmiss := (φ t_sub).2
    simp only [missingPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hmiss
    refine ⟨hθ_lo _ _ hmiss.2, ?_⟩
    obtain ⟨a_star, ha_mem, ha_eq⟩ := exists_arm_eq_barMu C ν.μ (φ t_sub).1.1 (φ t_sub).1.2
    have ha_blk : C.block a_star = (φ t_sub).1.1 := (C.mem_blockArms).mp ha_mem
    have hpre_le : blockCountTotal C (histActions (histPrefix s.isLt.le h)) (C.block a_star) ≤
        (φ t_sub).1.2.val := by
      have hle_tot : blockCountTotal C (histActions (histPrefix s.isLt.le h)) (C.block a_star) ≤
          blockCountTotal C a (C.block a_star) := by
        unfold blockCountTotal
        refine Finset.card_le_card_of_injOn (fun u : Fin s.val => Fin.castLE s.isLt.le u) ?_ ?_
        · intro u hu
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          have hact := histAction_prefix s.isLt.le h u
          simpa [a, histActions, hact] using hu
        · intro u₁ _ u₂ _ hEq; ext; simpa using congrArg Fin.val hEq
      exact le_trans hle_tot (ha_blk ▸ hmiss.1)
    have hmono_a : barMu C ν.μ (φ t_sub).1.1 (φ t_sub).1.2 ≤
        ν.μ a_star ⟨blockCountTotal C (histActions (histPrefix s.isLt.le h)) (C.block a_star),
          lt_of_le_of_lt (blockCountTotal_le C _ _) s.isLt⟩ := by
      rw [← ha_eq]
      exact ν.antitone a_star (Fin.le_def.mpr hpre_le)
    exact le_trans hmono_a (convex_arm_pulls_rawUCB_bound hK hT C ν hraw i (E i)
      (hE_arm i) (hE_conv i) hs hr hgood a_star)
  have hper_arm : ∀ i : Fin K,
      (∑ s ∈ (E i).attach,
          (barMu C ν.μ (φ ⟨s.1, (Finset.mem_filter.mp s.2).1⟩).1.1
            (φ ⟨s.1, (Finset.mem_filter.mp s.2).1⟩).1.2 - θ_star)) +
      (∑ s ∈ E i, (θ_star - ν.μ i (seqBlockCountIdx C a s))) ≤
        2 + 6 * Real.sqrt (2 * L_T * ((E i).card : ℝ)) +
        2 * ∑ s ∈ E i, (if K ≤ s.val ∧ ¬ goodEventFull C ν.μ s.val s.isLt h then (1 : ℝ) else 0) := by
    intro i
    have hpart1 :
        ∑ s ∈ (E i).attach,
            (barMu C ν.μ (φ ⟨s.1, (Finset.mem_filter.mp s.2).1⟩).1.1
              (φ ⟨s.1, (Finset.mem_filter.mp s.2).1⟩).1.2 - θ_star) ≤
          1 + 4 * Real.sqrt (2 * L_T * ((E i).card : ℝ)) +
          ∑ s ∈ E i, (if K ≤ s.val ∧ ¬ goodEventFull C ν.μ s.val s.isLt h then (1 : ℝ) else 0) := by
      have hterm_le : ∀ s ∈ (E i).attach,
          barMu C ν.μ (φ ⟨s.1, (Finset.mem_filter.mp s.2).1⟩).1.1
            (φ ⟨s.1, (Finset.mem_filter.mp s.2).1⟩).1.2 - θ_star ≤
          (if rankBefore (E i) s.1 = 0 then (1 : ℝ) else
            2 * Real.sqrt (2 * L_T / (rankBefore (E i) s.1 : ℝ))) +
          (if K ≤ s.1.val ∧ ¬ goodEventFull C ν.μ s.1.val s.1.isLt h then (1 : ℝ) else 0) := by
        intro s _
        have hbar_le1 : barMu C ν.μ (φ ⟨s.1, (Finset.mem_filter.mp s.2).1⟩).1.1
            (φ ⟨s.1, (Finset.mem_filter.mp s.2).1⟩).1.2 - θ_star ≤ 1 := by
          have h1 := (barMu_mem_Icc C ν.mem_Icc
            (φ ⟨s.1, (Finset.mem_filter.mp s.2).1⟩).1.1
            (φ ⟨s.1, (Finset.mem_filter.mp s.2).1⟩).1.2).2
          linarith [hθ_mem.1]
        by_cases hr0 : rankBefore (E i) s.1 = 0
        · simp only [hr0, ↓reduceIte]
          have hnn : (0 : ℝ) ≤ if K ≤ s.1.val ∧ ¬ goodEventFull C ν.μ s.1.val s.1.isLt h then 1 else 0 := by
            split_ifs <;> norm_num
          linarith
        · have hr1 : 1 ≤ rankBefore (E i) s.1 := Nat.one_le_iff_ne_zero.mpr hr0
          have hKs : K ≤ s.1.val := by
            obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hr1
            exact rawUCB_second_pull_ge_K hK hraw (Finset.mem_filter.mp hu₀).2
              ((hE_arm i u₀ (Finset.mem_filter.mp hu₀).1).trans (hE_arm i s.1 s.2).symm)
          simp only [hr0, ↓reduceIte]
          by_cases hgood : goodEventFull C ν.μ s.1.val s.1.isLt h
          · simp only [hKs, hgood, not_true_eq_false, and_false, ↓reduceIte, add_zero]
            have hst := (hstar_at i s.1 s.2 hr1 hgood).2
            have havg_le : (∑ u ∈ (E i).filter (fun u => u < s.1),
                ν.μ i (seqBlockCountIdx C a u)) / (rankBefore (E i) s.1 : ℝ) ≤ θ_star := by
              have hw_pos : (0 : ℝ) < (rankBefore (E i) s.1 : ℝ) := Nat.cast_pos.mpr hr1
              rw [div_le_iff₀ hw_pos]
              calc ∑ u ∈ (E i).filter (fun u => u < s.1), ν.μ i (seqBlockCountIdx C a u)
                  ≤ ∑ _u ∈ (E i).filter (fun u => u < s.1), θ_star := by
                    refine Finset.sum_le_sum (fun u hu => ?_)
                    have huE : u ∈ E i := (Finset.mem_filter.mp hu).1
                    have hu_ex : m_star (C.block i) ≤ seqBlockCountBefore C a u := by
                      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp huE).1).2
                      dsimp only [a, histActions] at h1 ⊢
                      rwa [hE_arm i u huE] at h1
                    exact le_trans (mu_le_barMu C ν.μ i _) (hθ_hi (C.block i) _ hu_ex)
                _ = θ_star * (rankBefore (E i) s.1 : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
            linarith
          · simp only [hKs, hgood, not_false_eq_true, and_self, ↓reduceIte]
            have hnn : 0 ≤ 2 * Real.sqrt (2 * L_T / (rankBefore (E i) s.1 : ℝ)) := by positivity
            linarith
      calc ∑ s ∈ (E i).attach,
              (barMu C ν.μ (φ ⟨s.1, (Finset.mem_filter.mp s.2).1⟩).1.1
                (φ ⟨s.1, (Finset.mem_filter.mp s.2).1⟩).1.2 - θ_star)
          ≤ ∑ s ∈ (E i).attach,
              ((if rankBefore (E i) s.1 = 0 then (1 : ℝ) else
                2 * Real.sqrt (2 * L_T / (rankBefore (E i) s.1 : ℝ))) +
               (if K ≤ s.1.val ∧ ¬ goodEventFull C ν.μ s.1.val s.1.isLt h then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ s ∈ E i, if rankBefore (E i) s = 0 then (1 : ℝ) else
              2 * Real.sqrt (2 * L_T / (rankBefore (E i) s : ℝ))) +
            (∑ s ∈ E i, if K ≤ s.val ∧ ¬ goodEventFull C ν.μ s.val s.isLt h then (1 : ℝ) else 0) := by
            rw [Finset.sum_add_distrib,
              Finset.sum_attach (E i) (fun s => if rankBefore (E i) s = 0 then (1 : ℝ) else
                2 * Real.sqrt (2 * L_T / (rankBefore (E i) s : ℝ))),
              Finset.sum_attach (E i) (fun s =>
                if K ≤ s.val ∧ ¬ goodEventFull C ν.μ s.val s.isLt h then (1 : ℝ) else 0)]
        _ ≤ 1 + 4 * Real.sqrt (2 * L_T * ((E i).card : ℝ)) +
            (∑ s ∈ E i, if K ≤ s.val ∧ ¬ goodEventFull C ν.μ s.val s.isLt h then (1 : ℝ) else 0) := by
            gcongr
            have hbij := rankBefore_bij (E i)
            have hsum_rk :
                ∑ s ∈ E i, (if rankBefore (E i) s = 0 then (1 : ℝ) else
                  2 * Real.sqrt (2 * L_T / (rankBefore (E i) s : ℝ))) =
                ∑ k ∈ Finset.range (E i).card,
                  (if k = 0 then (1 : ℝ) else 2 * Real.sqrt (2 * L_T / (k : ℝ))) :=
              Finset.sum_nbij (rankBefore (E i)) (fun s hs => hbij.mapsTo hs)
                hbij.injOn hbij.surjOn (fun _ _ => rfl)
            rw [hsum_rk]
            cases he : (E i).card with
            | zero =>
              simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, mul_zero,
                Real.sqrt_zero, add_zero]
              norm_num
            | succ m =>
              have hsplit : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
                ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
              have hnot : (0 : ℕ) ∉ Finset.Icc 1 m := by simp
              rw [hsplit, Finset.sum_insert hnot]
              simp only [↓reduceIte]
              have hrest :
                  ∑ k ∈ Finset.Icc 1 m,
                    (if k = 0 then (1 : ℝ) else 2 * Real.sqrt (2 * L_T / (k : ℝ))) =
                  2 * Real.sqrt (2 * L_T) * ∑ k ∈ Finset.Icc 1 m, 1 / Real.sqrt (k : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun k hk => ?_)
                have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
                simp only [hk0, ↓reduceIte]
                rw [Real.sqrt_div (by positivity)]
                ring
              rw [hrest]
              have hinv := sum_inv_sqrt_le m
              have hsqrt_le : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
                Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
              have hprod : Real.sqrt (2 * L_T) * Real.sqrt ((m + 1 : ℕ) : ℝ) =
                  Real.sqrt (2 * L_T * ((m + 1 : ℕ) : ℝ)) :=
                (Real.sqrt_mul (by positivity) _).symm
              have hnn : 0 ≤ 2 * Real.sqrt (2 * L_T) := by positivity
              calc 1 + 2 * Real.sqrt (2 * L_T) * ∑ k ∈ Finset.Icc 1 m, 1 / Real.sqrt (k : ℝ)
                  ≤ 1 + 2 * Real.sqrt (2 * L_T) * (2 * Real.sqrt (m : ℝ)) := by
                    gcongr
                _ ≤ 1 + 2 * Real.sqrt (2 * L_T) * (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
                    gcongr
                _ = 1 + 4 * Real.sqrt (2 * L_T * ((m + 1 : ℕ) : ℝ)) := by
                    rw [← hprod]; ring
    have hpart2 :
        ∑ s ∈ E i, (θ_star - ν.μ i (seqBlockCountIdx C a s)) ≤
          1 + 2 * Real.sqrt (2 * L_T * ((E i).card : ℝ)) +
          ∑ s ∈ E i, (if K ≤ s.val ∧ ¬ goodEventFull C ν.μ s.val s.isLt h then (1 : ℝ) else 0) := by
      let G : Finset (Fin T) :=
        (E i).filter (fun s => 1 ≤ rankBefore (E i) s ∧ goodEventFull C ν.μ s.val s.isLt h)
      by_cases hG : G.Nonempty
      · let s_star : Fin T := G.max' hG
        have hs_memG : s_star ∈ G := Finset.max'_mem G hG
        have hs_memE : s_star ∈ E i := (Finset.mem_filter.mp hs_memG).1
        have hs_r1 : 1 ≤ rankBefore (E i) s_star := (Finset.mem_filter.mp hs_memG).2.1
        have hs_good : goodEventFull C ν.μ s_star.val s_star.isLt h := (Finset.mem_filter.mp hs_memG).2.2
        have hsplit : E i = ((E i).filter (fun u => u < s_star)) ∪ ({s_star} ∪
            ((E i).filter (fun u => s_star < u))) := by
          ext u
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · intro hu
            rcases lt_trichotomy u s_star with hlt | rfl | hgt
            · exact Or.inl ⟨hu, hlt⟩
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨hu, hgt⟩)
          · rintro (⟨hu, _⟩ | rfl | ⟨hu, _⟩)
            · exact hu
            · exact hs_memE
            · exact hu
        have hdisj1 : Disjoint ((E i).filter (fun u => u < s_star))
            ({s_star} ∪ (E i).filter (fun u => s_star < u)) := by
          rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at hu₁ hu₂
          rcases hu₂ with rfl | ⟨_, hgt⟩
          · exact (lt_irrefl _) hu₁.2
          · exact (lt_irrefl _) (lt_trans hu₁.2 hgt)
        have hdisj2 : Disjoint ({s_star} : Finset (Fin T)) ((E i).filter (fun u => s_star < u)) := by
          rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          simp only [Finset.mem_singleton, Finset.mem_filter] at hu₁ hu₂
          subst hu₁
          exact (lt_irrefl _) hu₂.2
        conv_lhs => rw [hsplit]
        rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
        have hlt_part :
            ∑ u ∈ (E i).filter (fun u => u < s_star), (θ_star - ν.μ i (seqBlockCountIdx C a u)) ≤
              2 * Real.sqrt (2 * L_T * ((E i).card : ℝ)) := by
          have hst := hstar_at i s_star hs_memE hs_r1 hs_good
          have hθ_le : θ_star ≤
              (∑ u ∈ (E i).filter (fun u => u < s_star), ν.μ i (seqBlockCountIdx C a u)) /
                (rankBefore (E i) s_star : ℝ) +
              2 * Real.sqrt (2 * L_T / (rankBefore (E i) s_star : ℝ)) :=
            le_trans hst.1 hst.2
          have hw_pos : (0 : ℝ) < (rankBefore (E i) s_star : ℝ) := Nat.cast_pos.mpr hs_r1
          have hmul := mul_le_mul_of_nonneg_right hθ_le hw_pos.le
          rw [add_mul, div_mul_cancel₀ _ hw_pos.ne'] at hmul
          have hsum_θ : ∑ _u ∈ (E i).filter (fun u => u < s_star), θ_star =
              θ_star * (rankBefore (E i) s_star : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
          have hrad :
              2 * Real.sqrt (2 * L_T / (rankBefore (E i) s_star : ℝ)) * (rankBefore (E i) s_star : ℝ) =
                2 * Real.sqrt (2 * L_T * (rankBefore (E i) s_star : ℝ)) := by
            rw [mul_assoc]
            congr 1
            conv_lhs => arg 2; rw [← Real.sqrt_sq hw_pos.le]
            rw [← Real.sqrt_mul (by positivity)]
            congr 1
            field_simp [hw_pos.ne']
          have hr_le_card : (rankBefore (E i) s_star : ℝ) ≤ ((E i).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
          have hsub_sum :
              ∑ u ∈ (E i).filter (fun u => u < s_star), (θ_star - ν.μ i (seqBlockCountIdx C a u)) ≤
                2 * Real.sqrt (2 * L_T * (rankBefore (E i) s_star : ℝ)) := by
            rw [Finset.sum_sub_distrib, hsum_θ]
            linarith
          refine le_trans hsub_sum ?_
          gcongr
        have hmid_part : θ_star - ν.μ i (seqBlockCountIdx C a s_star) ≤ 1 := by
          linarith [hθ_mem.2, (ν.mem_Icc i (seqBlockCountIdx C a s_star)).1]
        have hgt_part :
            ∑ u ∈ (E i).filter (fun u => s_star < u), (θ_star - ν.μ i (seqBlockCountIdx C a u)) ≤
              ∑ s ∈ E i, (if K ≤ s.val ∧ ¬ goodEventFull C ν.μ s.val s.isLt h then (1 : ℝ) else 0) := by
          calc ∑ u ∈ (E i).filter (fun u => s_star < u), (θ_star - ν.μ i (seqBlockCountIdx C a u))
              ≤ ∑ u ∈ (E i).filter (fun u => s_star < u),
                  (if K ≤ u.val ∧ ¬ goodEventFull C ν.μ u.val u.isLt h then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum (fun u hu => ?_)
                have huE : u ∈ E i := (Finset.mem_filter.mp hu).1
                have hgt : s_star < u := (Finset.mem_filter.mp hu).2
                have hKu : K ≤ u.val := rawUCB_second_pull_ge_K hK hraw hgt
                  ((hE_arm i s_star hs_memE).trans (hE_arm i u huE).symm)
                have hnotgood : ¬ goodEventFull C ν.μ u.val u.isLt h := by
                  intro hgood_u
                  have hu_r1 : 1 ≤ rankBefore (E i) u :=
                    Finset.card_pos.mpr ⟨s_star, Finset.mem_filter.mpr ⟨hs_memE, hgt⟩⟩
                  have huG : u ∈ G := Finset.mem_filter.mpr ⟨huE, hu_r1, hgood_u⟩
                  have hle : u ≤ s_star := Finset.le_max' G u huG
                  exact (not_le_of_gt hgt) hle
                simp only [hKu, hnotgood, not_false_eq_true, and_self, ↓reduceIte]
                linarith [hθ_mem.2, (ν.mem_Icc i (seqBlockCountIdx C a u)).1]
            _ ≤ ∑ s ∈ E i,
                  (if K ≤ s.val ∧ ¬ goodEventFull C ν.μ s.val s.isLt h then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => ?_)
                split_ifs <;> norm_num
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hG
        have hterm_le : ∀ s ∈ E i,
            θ_star - ν.μ i (seqBlockCountIdx C a s) ≤
              (if rankBefore (E i) s = 0 then (1 : ℝ) else 0) +
              (if K ≤ s.val ∧ ¬ goodEventFull C ν.μ s.val s.isLt h then (1 : ℝ) else 0) := by
          intro s hs
          have hle1 : θ_star - ν.μ i (seqBlockCountIdx C a s) ≤ 1 := by
            linarith [hθ_mem.2, (ν.mem_Icc i (seqBlockCountIdx C a s)).1]
          by_cases hr0 : rankBefore (E i) s = 0
          · simp only [hr0, ↓reduceIte]
            have hnn : (0 : ℝ) ≤ if K ≤ s.val ∧ ¬ goodEventFull C ν.μ s.val s.isLt h then 1 else 0 := by
              split_ifs <;> norm_num
            linarith
          · have hr1 : 1 ≤ rankBefore (E i) s := Nat.one_le_iff_ne_zero.mpr hr0
            have hKs : K ≤ s.val := by
              obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hr1
              exact rawUCB_second_pull_ge_K hK hraw (Finset.mem_filter.mp hu₀).2
                ((hE_arm i u₀ (Finset.mem_filter.mp hu₀).1).trans (hE_arm i s hs).symm)
            have hnotgood : ¬ goodEventFull C ν.μ s.val s.isLt h := by
              intro hgood_s
              have hsG : s ∈ G := Finset.mem_filter.mpr ⟨hs, hr1, hgood_s⟩
              rw [hG] at hsG
              exact Finset.notMem_empty s hsG
            simp only [hr0, hKs, hnotgood, not_false_eq_true, and_self, ↓reduceIte, zero_add]
            exact hle1
        have hsum_r0 : ∑ s ∈ E i, (if rankBefore (E i) s = 0 then (1 : ℝ) else 0) ≤ 1 := by
          have hbij := rankBefore_bij (E i)
          have hrew : ∑ s ∈ E i, (if rankBefore (E i) s = 0 then (1 : ℝ) else 0) =
              ∑ k ∈ Finset.range (E i).card, (if k = 0 then (1 : ℝ) else 0) :=
            Finset.sum_nbij (rankBefore (E i)) (fun s hs => hbij.mapsTo hs)
              hbij.injOn hbij.surjOn (fun _ _ => rfl)
          rw [hrew]
          cases (E i).card with
          | zero => simp
          | succ m =>
            rw [Finset.sum_ite_eq']
            simp
        have hnn_sqrt : 0 ≤ 2 * Real.sqrt (2 * L_T * ((E i).card : ℝ)) := by positivity
        calc ∑ s ∈ E i, (θ_star - ν.μ i (seqBlockCountIdx C a s))
            ≤ ∑ s ∈ E i, ((if rankBefore (E i) s = 0 then (1 : ℝ) else 0) +
                (if K ≤ s.val ∧ ¬ goodEventFull C ν.μ s.val s.isLt h then (1 : ℝ) else 0)) :=
              Finset.sum_le_sum hterm_le
          _ = (∑ s ∈ E i, if rankBefore (E i) s = 0 then (1 : ℝ) else 0) +
              (∑ s ∈ E i, if K ≤ s.val ∧ ¬ goodEventFull C ν.μ s.val s.isLt h then (1 : ℝ) else 0) :=
              Finset.sum_add_distrib
          _ ≤ 1 + 2 * Real.sqrt (2 * L_T * ((E i).card : ℝ)) +
              (∑ s ∈ E i, if K ≤ s.val ∧ ¬ goodEventFull C ν.μ s.val s.isLt h then (1 : ℝ) else 0) := by
              linarith
    linarith
  have hpart_ex : excessRounds C m_star a = Finset.univ.biUnion E := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, E, Finset.mem_filter]
    constructor
    · intro ht; exact ⟨a t, ht, rfl⟩
    · rintro ⟨i, ht, _⟩; exact ht
  have hdisj_E : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin K))) E := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [E, Finset.mem_filter] at ht₁ ht₂
    exact hne (ht₁.2.symm.trans ht₂.2)
  have hsum1_eq :
      ∑ t : {t : Fin T // t ∈ excessRounds C m_star a},
          (barMu C ν.μ (φ t).1.1 (φ t).1.2 - θ_star) =
        ∑ i : Fin K, ∑ s ∈ (E i).attach,
          (barMu C ν.μ (φ ⟨s.1, (Finset.mem_filter.mp s.2).1⟩).1.1
            (φ ⟨s.1, (Finset.mem_filter.mp s.2).1⟩).1.2 - θ_star) := by
    let g : Fin T → ℝ := fun t =>
      if ht : t ∈ excessRounds C m_star a then
        barMu C ν.μ (φ ⟨t, ht⟩).1.1 (φ ⟨t, ht⟩).1.2 - θ_star
      else 0
    have hlhs : ∑ t : {t : Fin T // t ∈ excessRounds C m_star a},
        (barMu C ν.μ (φ t).1.1 (φ t).1.2 - θ_star) =
        ∑ t ∈ excessRounds C m_star a, g t := by
      rw [← Finset.sum_coe_sort (excessRounds C m_star a) g]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      simp [g, t.2]
    rw [hlhs]
    conv_lhs => rw [hpart_ex]
    rw [Finset.sum_biUnion hdisj_E]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_attach (E i) g]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp [g, (Finset.mem_filter.mp s.2).1]
  have hsum2_eq :
      ∑ t : {t : Fin T // t ∈ excessRounds C m_star a},
          (θ_star - ν.μ (histAction h t.1) (seqBlockCountIdx C a t.1)) =
        ∑ i : Fin K, ∑ s ∈ E i, (θ_star - ν.μ i (seqBlockCountIdx C a s)) := by
    rw [Finset.sum_coe_sort (excessRounds C m_star a)
      (fun t => θ_star - ν.μ (histAction h t) (seqBlockCountIdx C a t))]
    rw [hpart_ex, Finset.sum_biUnion hdisj_E]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun s hs => ?_))
    rw [hE_arm i s hs]
  have hfail_eq :
      ∑ t ∈ excessRounds C m_star a,
          (if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) =
        ∑ i : Fin K, ∑ s ∈ E i,
          (if K ≤ s.val ∧ ¬ goodEventFull C ν.μ s.val s.isLt h then (1 : ℝ) else 0) := by
    rw [hpart_ex, Finset.sum_biUnion hdisj_E]
  have hsum_card_le : ∑ i : Fin K, ((E i).card : ℝ) ≤ (T : ℝ) := by
    have hnat : ∑ i : Fin K, (E i).card ≤ T := by
      rw [← Finset.card_biUnion hdisj_E, ← hpart_ex]
      simpa using Finset.card_le_univ (excessRounds C m_star a)
    exact_mod_cast hnat
  have hcs : ∑ i : Fin K, Real.sqrt (2 * L_T * ((E i).card : ℝ)) ≤
      Real.sqrt (2 * L_T * (K : ℝ) * (T : ℝ)) := by
    calc ∑ i : Fin K, Real.sqrt (2 * L_T * ((E i).card : ℝ))
        ≤ Real.sqrt (((Finset.univ : Finset (Fin K)).card : ℝ) *
            ∑ i : Fin K, (2 * L_T * ((E i).card : ℝ))) :=
          sum_sqrt_le_sqrt_mul_sum Finset.univ _ (fun _ _ => by positivity)
      _ = Real.sqrt ((K : ℝ) * (2 * L_T * ∑ i : Fin K, ((E i).card : ℝ))) := by
          rw [Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
      _ ≤ Real.sqrt ((K : ℝ) * (2 * L_T * (T : ℝ))) := by
          apply Real.sqrt_le_sqrt
          gcongr
      _ = Real.sqrt (2 * L_T * (K : ℝ) * (T : ℝ)) := by ring_nf
  rw [hsum1_eq, hsum2_eq, hfail_eq, ← Finset.sum_add_distrib]
  calc ∑ i : Fin K,
        ((∑ s ∈ (E i).attach,
            (barMu C ν.μ (φ ⟨s.1, (Finset.mem_filter.mp s.2).1⟩).1.1
              (φ ⟨s.1, (Finset.mem_filter.mp s.2).1⟩).1.2 - θ_star)) +
         (∑ s ∈ E i, (θ_star - ν.μ i (seqBlockCountIdx C a s))))
      ≤ ∑ i : Fin K, (2 + 6 * Real.sqrt (2 * L_T * ((E i).card : ℝ)) +
          2 * ∑ s ∈ E i,
            (if K ≤ s.val ∧ ¬ goodEventFull C ν.μ s.val s.isLt h then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum (fun i _ => hper_arm i)
    _ = 2 * (K : ℝ) + 6 * ∑ i : Fin K, Real.sqrt (2 * L_T * ((E i).card : ℝ)) +
        2 * ∑ i : Fin K, ∑ s ∈ E i,
          (if K ≤ s.val ∧ ¬ goodEventFull C ν.μ s.val s.isLt h then (1 : ℝ) else 0) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
    _ ≤ 2 * (K : ℝ) + 6 * Real.sqrt (2 * L_T * (K : ℝ) * (T : ℝ)) +
        2 * ∑ i : Fin K, ∑ s ∈ E i,
          (if K ≤ s.val ∧ ¬ goodEventFull C ν.μ s.val s.isLt h then (1 : ℝ) else 0) := by
        gcongr

-- Section 12: Greedy epoch partition and Lemma 4 (Sample-path intra-block regret bound).

lemma exists_greedy_epochs_aux (N : ℕ) (drop : ℕ → ℝ) (hdrop : ∀ n, 0 ≤ drop n)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ (d a : ℕ), a < N → N - a = d →
      ∃ (M : ℕ) (ep : Fin M → ℕ × ℕ),
        1 ≤ M ∧
        (∀ q : Fin M, a ≤ (ep q).1 ∧ (ep q).1 ≤ (ep q).2 ∧ (ep q).2 < N) ∧
        (∀ q : Fin M, ∑ n ∈ Finset.Ico (ep q).1 (ep q).2, drop n ≤ ε) ∧
        (∀ n, a ≤ n → n < N → ∃! q : Fin M, (ep q).1 ≤ n ∧ n ≤ (ep q).2) ∧
        ((M - 1 : ℕ) : ℝ) * ε ≤ ∑ n ∈ Finset.Ico a (N - 1), drop n ∧
        (∑ n ∈ Finset.Ico a (N - 1), drop n ≤ ε → M = 1) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a ha hd
    let cands : Finset ℕ := (Finset.Ico a N).filter (fun b => ∑ n ∈ Finset.Ico a b, drop n ≤ ε)
    have ha_in : a ∈ cands := by
      simp [cands, ha, hε]
    let b : ℕ := cands.max' ⟨a, ha_in⟩
    have hb_mem : b ∈ cands := Finset.max'_mem cands ⟨a, ha_in⟩
    have hab : a ≤ b := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb_mem).1).1
    have hbN : b < N := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb_mem).1).2
    have hb_sum : ∑ n ∈ Finset.Ico a b, drop n ≤ ε := (Finset.mem_filter.mp hb_mem).2
    by_cases hlast : b = N - 1
    · refine ⟨1, fun _ => (a, b), le_rfl, ?_, ?_, ?_, ?_, fun _ => rfl⟩
      · intro _; exact ⟨le_rfl, hab, hbN⟩
      · intro _; exact hb_sum
      · intro n han hnN
        refine ⟨0, ⟨han, ?_⟩, fun q _ => Subsingleton.elim q 0⟩
        dsimp only; omega
      · simp only [Nat.sub_self, Nat.cast_zero, zero_mul]
        exact Finset.sum_nonneg (fun n _ => hdrop n)
    · have hb_lt : b + 1 < N := by omega
      have hgt : ε < ∑ n ∈ Finset.Ico a (b + 1), drop n := by
        by_contra hle
        push_neg at hle
        have hb1_in : b + 1 ∈ cands := by
          simp only [cands, Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨by omega, hb_lt⟩, hle⟩
        have := Finset.le_max' cands (b + 1) hb1_in
        omega
      have hd' : N - (b + 1) < d := by omega
      obtain ⟨M', ep', hM'1, hep'_rng, hep'_sum, hep'_cov, hep'_cnt, _⟩ :=
        ih (N - (b + 1)) hd' (b + 1) hb_lt rfl
      refine ⟨M' + 1, Fin.cons (a, b) ep', by omega, ?_, ?_, ?_, ?_, ?_⟩
      · intro q
        refine Fin.cases ?_ ?_ q
        · simp only [Fin.cons_zero]
          exact ⟨le_rfl, hab, hbN⟩
        · intro q'
          simp only [Fin.cons_succ]
          have hq' := hep'_rng q'
          exact ⟨by omega, hq'.2.1, hq'.2.2⟩
      · intro q
        refine Fin.cases ?_ ?_ q
        · simpa only [Fin.cons_zero] using hb_sum
        · intro q'
          simpa only [Fin.cons_succ] using hep'_sum q'
      · intro n han hnN
        by_cases hnb : n ≤ b
        · refine ⟨0, ⟨han, hnb⟩, ?_⟩
          intro q hq
          refine Fin.cases (fun _ => rfl) (fun q' hq' => ?_) q hq
          simp only [Fin.cons_succ] at hq'
          have := (hep'_rng q').1
          omega
        · have hb1n : b + 1 ≤ n := by omega
          obtain ⟨q', hq'_mem, hq'_uniq⟩ := hep'_cov n hb1n hnN
          refine ⟨q'.succ, hq'_mem, ?_⟩
          intro q hq
          refine Fin.cases (fun h0 => ?_) (fun q'' hq'' => ?_) q hq
          · simp only [Fin.cons_zero] at h0; omega
          · exact congrArg Fin.succ (hq'_uniq q'' hq'')
      · have hsplit :
            ∑ n ∈ Finset.Ico a (N - 1), drop n =
              (∑ n ∈ Finset.Ico a (b + 1), drop n) +
              (∑ n ∈ Finset.Ico (b + 1) (N - 1), drop n) :=
          (Finset.sum_Ico_consecutive drop (by omega) (by omega)).symm
        have hM_cast : ((M' + 1 - 1 : ℕ) : ℝ) = 1 + ((M' - 1 : ℕ) : ℝ) := by
          have : M' + 1 - 1 = 1 + (M' - 1) := by omega
          rw [this]; push_cast; ring
        rw [hsplit, hM_cast]
        linarith
      · intro hall
        have hsub : Finset.Ico a (b + 1) ⊆ Finset.Ico a (N - 1) :=
          Finset.Ico_subset_Ico_right (by omega)
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hdrop n)
        linarith

lemma exists_greedy_epochs (N : ℕ) (hN : 1 ≤ N) (drop : ℕ → ℝ) (hdrop : ∀ n, 0 ≤ drop n)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ (M : ℕ) (ep : Fin M → ℕ × ℕ),
      1 ≤ M ∧
      (∀ q : Fin M, (ep q).1 ≤ (ep q).2 ∧ (ep q).2 < N) ∧
      (∀ q : Fin M, ∑ n ∈ Finset.Ico (ep q).1 (ep q).2, drop n ≤ ε) ∧
      (∀ n < N, ∃! q : Fin M, (ep q).1 ≤ n ∧ n ≤ (ep q).2) ∧
      ((M - 1 : ℕ) : ℝ) * ε ≤ ∑ n ∈ Finset.range (N - 1), drop n ∧
      (∑ n ∈ Finset.range (N - 1), drop n ≤ ε → M = 1) := by
  obtain ⟨M, ep, hM1, hrng, hsum, hcov, hcnt, hone⟩ :=
    exists_greedy_epochs_aux N drop hdrop ε hε N 0 hN (Nat.sub_zero N)
  have hIco : Finset.Ico 0 (N - 1) = Finset.range (N - 1) := congrFun Nat.Ico_zero_eq_range (N - 1)
  rw [hIco] at hcnt hone
  exact ⟨M, ep, hM1, fun q => ⟨(hrng q).2.1, (hrng q).2.2⟩, hsum,
    fun n hn => hcov n (Nat.zero_le n) hn, hcnt, hone⟩

lemma mu_sub_le_sum_maxDrop {K T : ℕ} (μ : Fin K → Fin T → ℝ) (i : Fin K)
    {c₁ c₂ : Fin T} (hle : c₁ ≤ c₂) :
    μ i c₁ - μ i c₂ ≤ ∑ n ∈ Finset.Ico c₁.val c₂.val, maxDrop μ n := by
  have htele : ∀ d : ℕ, ∀ (a b : ℕ) (ha : a < T) (hb : b < T), a ≤ b → b - a = d →
      μ i ⟨a, ha⟩ - μ i ⟨b, hb⟩ ≤ ∑ n ∈ Finset.Ico a b, maxDrop μ n := by
    intro d
    induction d with
    | zero =>
      intro a b ha hb hab hd
      have hEq : a = b := by omega
      subst hEq
      simp
    | succ d ih =>
      intro a b ha hb hab hd
      have hab' : a ≤ b - 1 := by omega
      have hb1 : b - 1 < T := by omega
      have hrec := ih a (b - 1) ha hb1 hab' (by omega)
      have hb_eq : b - 1 + 1 = b := by omega
      have hstep : μ i ⟨b - 1, hb1⟩ - μ i ⟨b, hb⟩ ≤ maxDrop μ (b - 1) := by
        have h1 := sub_le_maxDrop μ (n := b - 1) (hb_eq.symm ▸ hb) i
        have hidx : (⟨b - 1 + 1, hb_eq.symm ▸ hb⟩ : Fin T) = ⟨b, hb⟩ := Fin.ext hb_eq
        rwa [hidx] at h1
      have hsum_split : ∑ n ∈ Finset.Ico a b, maxDrop μ n =
          (∑ n ∈ Finset.Ico a (b - 1), maxDrop μ n) + maxDrop μ (b - 1) := by
        have hIco := Finset.sum_Ico_succ_top hab' (fun n => maxDrop μ n)
        simpa [hb_eq] using hIco
      rw [hsum_split]
      linarith
  exact htele (c₂.val - c₁.val) c₁.val c₂.val c₁.isLt c₂.isLt (Fin.le_def.mp hle) rfl

lemma intra_block_alg {kj N' v L_T M ε : ℝ}
    (hkj : 0 < kj) (hN' : 0 < N') (hv : 0 < v) (hLT : 1 < L_T)
    (hN'_gt : kj * v < N') (hε_eq : ε = (kj * v * L_T / N') ^ ((1 : ℝ) / 3))
    (hM_le : M ≤ 1 + v / ε) :
    M * kj + N' * ε + 4 * Real.sqrt (2 * L_T * kj * M * N') ≤
      kj + 4 * Real.sqrt (2 * L_T * kj * N') +
      (2 + 4 * Real.sqrt 2) * (kj * v * L_T) ^ ((1 : ℝ) / 3) * N' ^ ((2 : ℝ) / 3) := by
  have hLT_pos : 0 < L_T := lt_trans zero_lt_one hLT
  have hε_pos : 0 < ε := by rw [hε_eq]; positivity
  set P : ℝ := (kj * v * L_T) ^ ((1 : ℝ) / 3) * N' ^ ((2 : ℝ) / 3)
  have hP_pos : 0 < P := by positivity
  have hNε : N' * ε = P := by
    dsimp only [P]
    rw [hε_eq, Real.div_rpow (by positivity) hN'.le]
    have hN_split : N' / N' ^ ((1 : ℝ) / 3) = N' ^ ((2 : ℝ) / 3) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hN' _).ne', ← Real.rpow_add hN']
      norm_num
    calc N' * ((kj * v * L_T) ^ ((1 : ℝ) / 3) / N' ^ ((1 : ℝ) / 3))
        = (kj * v * L_T) ^ ((1 : ℝ) / 3) * (N' / N' ^ ((1 : ℝ) / 3)) := by ring
      _ = (kj * v * L_T) ^ ((1 : ℝ) / 3) * N' ^ ((2 : ℝ) / 3) := by rw [hN_split]
  have hMk_le : M * kj ≤ kj + P := by
    have h1 : M * kj ≤ kj + kj * v / ε := by
      have := mul_le_mul_of_nonneg_right hM_le hkj.le
      linarith [show (1 + v / ε) * kj = kj + kj * v / ε by ring]
    have hkv_div : kj * v / ε ≤ P := by
      rw [div_le_iff₀ hε_pos]
      have hPε : P * ε = (kj * v * L_T) ^ ((2 : ℝ) / 3) * N' ^ ((1 : ℝ) / 3) := by
        dsimp only [P]
        rw [hε_eq, Real.div_rpow (by positivity) hN'.le]
        have hA : (kj * v * L_T) ^ ((1 : ℝ) / 3) * (kj * v * L_T) ^ ((1 : ℝ) / 3) =
            (kj * v * L_T) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_add (by positivity)]; norm_num
        have hB : N' ^ ((2 : ℝ) / 3) / N' ^ ((1 : ℝ) / 3) = N' ^ ((1 : ℝ) / 3) := by
          rw [div_eq_iff (Real.rpow_pos_of_pos hN' _).ne', ← Real.rpow_add hN']
          norm_num
        calc (kj * v * L_T) ^ ((1 : ℝ) / 3) * N' ^ ((2 : ℝ) / 3) *
              ((kj * v * L_T) ^ ((1 : ℝ) / 3) / N' ^ ((1 : ℝ) / 3))
            = ((kj * v * L_T) ^ ((1 : ℝ) / 3) * (kj * v * L_T) ^ ((1 : ℝ) / 3)) *
              (N' ^ ((2 : ℝ) / 3) / N' ^ ((1 : ℝ) / 3)) := by ring
          _ = (kj * v * L_T) ^ ((2 : ℝ) / 3) * N' ^ ((1 : ℝ) / 3) := by rw [hA, hB]
      rw [hPε]
      have hkv_pow : kj * v = (kj * v) ^ ((2 : ℝ) / 3) * (kj * v) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      conv_lhs => rw [hkv_pow]
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        exact le_mul_of_one_le_right (by positivity) hLT.le
      · exact Real.rpow_le_rpow (by positivity) hN'_gt.le (by norm_num)
    linarith
  have hsqrt_M : Real.sqrt (2 * L_T * kj * M * N') ≤
      Real.sqrt (2 * L_T * kj * N') + Real.sqrt 2 * P := by
    have h1 : Real.sqrt (2 * L_T * kj * M * N') ≤
        Real.sqrt (2 * L_T * kj * N') * Real.sqrt (1 + v / ε) := by
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      have := mul_le_mul_of_nonneg_left hM_le (show 0 ≤ 2 * L_T * kj * N' by positivity)
      linarith
    have h2 := sqrt_one_add_le (div_nonneg hv.le hε_pos.le)
    have h3 : Real.sqrt (2 * L_T * kj * N') * Real.sqrt (v / ε) = Real.sqrt 2 * P := by
      rw [← Real.sqrt_mul (by positivity)]
      have hsq_eq : 2 * L_T * kj * N' * (v / ε) = (Real.sqrt 2 * P) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hP2 : P ^ 2 = (kj * v * L_T) ^ ((2 : ℝ) / 3) * N' ^ ((4 : ℝ) / 3) := by
          dsimp only [P]
          rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast, ← Real.rpow_mul hN'.le]
          norm_num
        rw [hP2, hε_eq, Real.div_rpow (by positivity) hN'.le]
        have hA : (kj * v * L_T) / (kj * v * L_T) ^ ((1 : ℝ) / 3) = (kj * v * L_T) ^ ((2 : ℝ) / 3) := by
          rw [div_eq_iff (Real.rpow_pos_of_pos (by positivity) _).ne', ← Real.rpow_add (by positivity)]
          norm_num
        have hB : N' * N' ^ ((1 : ℝ) / 3) = N' ^ ((4 : ℝ) / 3) := by
          conv_lhs => arg 1; rw [← Real.rpow_one N']
          rw [← Real.rpow_add hN']
          norm_num
        calc 2 * L_T * kj * N' * (v / ((kj * v * L_T) ^ ((1 : ℝ) / 3) / N' ^ ((1 : ℝ) / 3)))
            = 2 * ((kj * v * L_T) / (kj * v * L_T) ^ ((1 : ℝ) / 3)) * (N' * N' ^ ((1 : ℝ) / 3)) := by
                rw [div_div_eq_mul_div]; ring
          _ = 2 * ((kj * v * L_T) ^ ((2 : ℝ) / 3) * N' ^ ((4 : ℝ) / 3)) := by rw [hA, hB]; ring
      rw [hsq_eq, Real.sqrt_sq (by positivity)]
    have hnn_s : 0 ≤ Real.sqrt (2 * L_T * kj * N') := Real.sqrt_nonneg _
    have h4 : Real.sqrt (2 * L_T * kj * N') * Real.sqrt (1 + v / ε) ≤
        Real.sqrt (2 * L_T * kj * N') * (1 + Real.sqrt (v / ε)) :=
      mul_le_mul_of_nonneg_left h2 hnn_s
    linarith
  have hfinal : M * kj + N' * ε + 4 * Real.sqrt (2 * L_T * kj * M * N') ≤
      kj + 4 * Real.sqrt (2 * L_T * kj * N') + (2 + 4 * Real.sqrt 2) * P := by linarith
  simpa only [P, mul_assoc] using hfinal

lemma intra_block_epoch_bound {K T : ℕ} {v : ℝ} (hKpos : 0 < K) (hT : K ≤ T)
    (C : BlockPartition K) (ν : RottingInstance K T v)
    (m_star : Fin C.M → ℕ) {h : Hist K T} (hraw : isDetTrajectory (rawUCBStep hKpos) h)
    (j : Fin C.M) (a_ep b_ep : ℕ) (ε : ℝ) (hε_nn : 0 ≤ ε)
    (hep_sum : ∑ n ∈ Finset.Ico a_ep b_ep, maxDrop ν.μ n ≤ ε)
    (hLT_pos : 0 < Real.log (2 * (T : ℝ) ^ 5)) :
    let a := histActions h
    let S_blk_j : Finset (Fin T) :=
      (Finset.univ \ excessRounds C m_star a).filter (fun t => C.block (a t) = j)
    let S_ep_q : Finset (Fin T) :=
      S_blk_j.filter (fun t => a_ep ≤ seqBlockCountBefore C a t ∧ seqBlockCountBefore C a t ≤ b_ep)
    ∑ t ∈ S_ep_q, (barMu C ν.μ j (seqBlockCountIdx C a t) -
        ν.μ (a t) (seqBlockCountIdx C a t)) ≤
      (∑ t ∈ S_ep_q,
        if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) +
      (C.blockSize j : ℝ) + ((S_ep_q).card : ℝ) * ε +
      4 * Real.sqrt (2 * Real.log (2 * (T : ℝ) ^ 5) * (C.blockSize j : ℝ) * ((S_ep_q).card : ℝ)) := by
  intro a S_blk_j S_ep_q
  let L_T : ℝ := Real.log (2 * (T : ℝ) ^ 5)
  let kj : ℕ := C.blockSize j
  let S_iq : Fin K → Finset (Fin T) := fun i => S_ep_q.filter (fun t => a t = i)
  have hSiq_part : S_ep_q = (C.blockArms j).biUnion S_iq := by
    ext t
    simp only [Finset.mem_biUnion, S_iq, Finset.mem_filter, BlockPartition.mem_blockArms]
    constructor
    · intro ht
      have hblk : C.block (a t) = j := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
      exact ⟨a t, hblk, ht, rfl⟩
    · rintro ⟨_, _, ht, _⟩; exact ht
  have hSiq_disj : Set.PairwiseDisjoint (↑(C.blockArms j)) S_iq := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [S_iq, Finset.mem_filter] at ht₁ ht₂
    exact hne (ht₁.2.symm.trans ht₂.2)
  have hSiq_bound : ∀ i ∈ C.blockArms j,
      ∑ t ∈ S_iq i, (barMu C ν.μ j (seqBlockCountIdx C a t) -
          ν.μ (a t) (seqBlockCountIdx C a t)) ≤
        (∑ t ∈ S_iq i,
          if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) +
        1 + ((S_iq i).card : ℝ) * ε +
        4 * Real.sqrt (2 * L_T * ((S_iq i).card : ℝ)) := by
    intro i hi
    have hi_blk : C.block i = j := (C.mem_blockArms).mp hi
    have hSiq_arm : ∀ s ∈ S_iq i, histAction h s = i :=
      fun s hs => (Finset.mem_filter.mp hs).2
    have hSiq_conv : ∀ s₁ ∈ S_iq i, ∀ s₂ ∈ S_iq i, ∀ u : Fin T,
        histAction h u = i → s₁ < u → u < s₂ → u ∈ S_iq i := by
      intro s₁ hs₁ s₂ hs₂ u hu hlt₁ hlt₂
      have h1_blk : a_ep ≤ seqBlockCountBefore C a s₁ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hs₁).1).2.1
      have h2_blk : seqBlockCountBefore C a s₂ ≤ b_ep :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hs₂).1).2.2
      have h2_ex : seqBlockCountBefore C a s₂ < m_star j := by
        have hs₂S : s₂ ∈ S_blk_j := (Finset.mem_filter.mp (Finset.mem_filter.mp hs₂).1).1
        have hs₂_nex := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hs₂S).1).2
        simp only [excessRounds, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hs₂_nex
        rwa [(Finset.mem_filter.mp hs₂S).2] at hs₂_nex
      have hlt_c1 : seqBlockCountBefore C a s₁ < seqBlockCountBefore C a u :=
        seqBlockCountBefore_strictMono_on_block C a hlt₁
          (by dsimp only [a, histActions]; rw [hSiq_arm s₁ hs₁, hu])
      have hlt_c2 : seqBlockCountBefore C a u < seqBlockCountBefore C a s₂ :=
        seqBlockCountBefore_strictMono_on_block C a hlt₂
          (by dsimp only [a, histActions]; rw [hu, hSiq_arm s₂ hs₂])
      simp only [S_iq, S_ep_q, S_blk_j, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
        true_and, excessRounds, not_le]
      have hu_blk : C.block (a u) = j := by dsimp only [a, histActions]; rw [hu, hi_blk]
      exact ⟨⟨⟨by rw [hu_blk]; omega, hu_blk⟩, ⟨by omega, by omega⟩⟩, hu⟩
    have hterm_iq : ∀ s ∈ S_iq i,
        barMu C ν.μ j (seqBlockCountIdx C a s) - ν.μ (a s) (seqBlockCountIdx C a s) ≤
          (if K ≤ s.val ∧ ¬ goodEventFull C ν.μ s.val s.isLt h then (1 : ℝ) else 0) +
          (if rankBefore (S_iq i) s = 0 then (1 : ℝ) else
            ε + 2 * Real.sqrt (2 * L_T / (rankBefore (S_iq i) s : ℝ))) := by
      intro s hs
      have hact_s : a s = i := hSiq_arm s hs
      have hle1 : barMu C ν.μ j (seqBlockCountIdx C a s) -
          ν.μ (a s) (seqBlockCountIdx C a s) ≤ 1 := by
        linarith [(barMu_mem_Icc C ν.mem_Icc j (seqBlockCountIdx C a s)).2,
          (ν.mem_Icc (a s) (seqBlockCountIdx C a s)).1]
      by_cases hr0 : rankBefore (S_iq i) s = 0
      · simp only [hr0, ↓reduceIte]
        have hnn : (0 : ℝ) ≤ if K ≤ s.val ∧ ¬ goodEventFull C ν.μ s.val s.isLt h then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
      · have hr1 : 1 ≤ rankBefore (S_iq i) s := Nat.one_le_iff_ne_zero.mpr hr0
        have hKs : K ≤ s.val := by
          obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hr1
          exact rawUCB_second_pull_ge_K hKpos hraw (Finset.mem_filter.mp hu₀).2
            ((hSiq_arm u₀ (Finset.mem_filter.mp hu₀).1).trans hact_s.symm)
        simp only [hr0, ↓reduceIte]
        by_cases hgood : goodEventFull C ν.μ s.val s.isLt h
        · simp only [hKs, hgood, not_true_eq_false, and_false, ↓reduceIte, zero_add]
          obtain ⟨a_star, ha_mem, ha_eq⟩ := exists_arm_eq_barMu C ν.μ j (seqBlockCountIdx C a s)
          have ha_blk : C.block a_star = j := (C.mem_blockArms).mp ha_mem
          have hpre_eq : blockCountTotal C (histActions (histPrefix s.isLt.le h)) (C.block a_star) =
              seqBlockCountBefore C a s := by
            have h1 := seqBlockCountBefore_eq_prefix_blockCount C h s
            have h2 : C.block (histAction h s) = j := by
              change C.block (a s) = j
              rw [hact_s, hi_blk]
            rw [ha_blk, ← h2]
            exact h1.symm
          have hbound := convex_arm_pulls_rawUCB_bound hKpos hT C ν hraw i (S_iq i)
            hSiq_arm hSiq_conv hs hr1 hgood a_star
          have hbar_eq : barMu C ν.μ j (seqBlockCountIdx C a s) =
              ν.μ a_star ⟨blockCountTotal C (histActions (histPrefix s.isLt.le h)) (C.block a_star),
                lt_of_le_of_lt (blockCountTotal_le C _ _) s.isLt⟩ := by
            rw [← ha_eq]
            congr 1
            ext
            exact hpre_eq.symm
          rw [← hbar_eq] at hbound
          have hw_pos : (0 : ℝ) < (rankBefore (S_iq i) s : ℝ) := Nat.cast_pos.mpr hr1
          have hdiff_avg :
              (∑ u ∈ (S_iq i).filter (fun u => u < s), ν.μ i (seqBlockCountIdx C a u)) /
                  (rankBefore (S_iq i) s : ℝ) - ν.μ i (seqBlockCountIdx C a s) ≤ ε := by
            rw [sub_le_iff_le_add, div_le_iff₀ hw_pos]
            calc ∑ u ∈ (S_iq i).filter (fun u => u < s), ν.μ i (seqBlockCountIdx C a u)
                ≤ ∑ _u ∈ (S_iq i).filter (fun u => u < s),
                    (ε + ν.μ i (seqBlockCountIdx C a s)) := by
                  refine Finset.sum_le_sum (fun u hu => ?_)
                  have hu_iq : u ∈ S_iq i := (Finset.mem_filter.mp hu).1
                  have hlt_u : u < s := (Finset.mem_filter.mp hu).2
                  have hle_cnt : seqBlockCountIdx C a u ≤ seqBlockCountIdx C a s := by
                    refine Fin.le_def.mpr (le_of_lt ?_)
                    exact seqBlockCountBefore_strictMono_on_block C a hlt_u
                      (by rw [show a u = i from hSiq_arm u hu_iq, hact_s])
                  have hu_lo : a_ep ≤ seqBlockCountBefore C a u :=
                    (Finset.mem_filter.mp (Finset.mem_filter.mp hu_iq).1).2.1
                  have hs_hi : seqBlockCountBefore C a s ≤ b_ep :=
                    (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.2
                  have hdrop_le : ν.μ i (seqBlockCountIdx C a u) -
                      ν.μ i (seqBlockCountIdx C a s) ≤ ε := by
                    calc ν.μ i (seqBlockCountIdx C a u) - ν.μ i (seqBlockCountIdx C a s)
                        ≤ ∑ n ∈ Finset.Ico (seqBlockCountBefore C a u)
                            (seqBlockCountBefore C a s), maxDrop ν.μ n :=
                          mu_sub_le_sum_maxDrop ν.μ i hle_cnt
                      _ ≤ ∑ n ∈ Finset.Ico a_ep b_ep, maxDrop ν.μ n :=
                          Finset.sum_le_sum_of_subset_of_nonneg
                            (Finset.Ico_subset_Ico hu_lo hs_hi)
                            (fun n _ _ => maxDrop_nonneg ν.μ n)
                      _ ≤ ε := hep_sum
                  linarith
              _ = (ε + ν.μ i (seqBlockCountIdx C a s)) * (rankBefore (S_iq i) s : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
          rw [hact_s]
          linarith
        · simp only [hKs, hgood, not_false_eq_true, and_self, ↓reduceIte]
          have hnn : 0 ≤ ε + 2 * Real.sqrt (2 * L_T / (rankBefore (S_iq i) s : ℝ)) := by
            have : 0 ≤ 2 * Real.sqrt (2 * L_T / (rankBefore (S_iq i) s : ℝ)) := by positivity
            linarith
          linarith
    calc ∑ t ∈ S_iq i, (barMu C ν.μ j (seqBlockCountIdx C a t) -
            ν.μ (a t) (seqBlockCountIdx C a t))
        ≤ ∑ t ∈ S_iq i,
            ((if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) +
             (if rankBefore (S_iq i) t = 0 then (1 : ℝ) else
               ε + 2 * Real.sqrt (2 * L_T / (rankBefore (S_iq i) t : ℝ)))) :=
          Finset.sum_le_sum hterm_iq
      _ = (∑ t ∈ S_iq i,
            if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) +
          (∑ t ∈ S_iq i, if rankBefore (S_iq i) t = 0 then (1 : ℝ) else
            ε + 2 * Real.sqrt (2 * L_T / (rankBefore (S_iq i) t : ℝ))) :=
          Finset.sum_add_distrib
      _ ≤ (∑ t ∈ S_iq i,
            if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) +
          1 + ((S_iq i).card : ℝ) * ε +
          4 * Real.sqrt (2 * L_T * ((S_iq i).card : ℝ)) := by
          have hbij := rankBefore_bij (S_iq i)
          have hsum_rk :
              ∑ t ∈ S_iq i, (if rankBefore (S_iq i) t = 0 then (1 : ℝ) else
                ε + 2 * Real.sqrt (2 * L_T / (rankBefore (S_iq i) t : ℝ))) =
              ∑ k ∈ Finset.range (S_iq i).card,
                (if k = 0 then (1 : ℝ) else ε + 2 * Real.sqrt (2 * L_T / (k : ℝ))) :=
            Finset.sum_nbij (rankBefore (S_iq i)) (fun s hs => hbij.mapsTo hs)
              hbij.injOn hbij.surjOn (fun _ _ => rfl)
          rw [hsum_rk]
          have hrk_le :
              ∑ k ∈ Finset.range (S_iq i).card,
                (if k = 0 then (1 : ℝ) else ε + 2 * Real.sqrt (2 * L_T / (k : ℝ))) ≤
              1 + ((S_iq i).card : ℝ) * ε + 4 * Real.sqrt (2 * L_T * ((S_iq i).card : ℝ)) := by
            cases hc : (S_iq i).card with
            | zero =>
              simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul,
                mul_zero, Real.sqrt_zero, add_zero]
              norm_num
            | succ m =>
              have hsplit : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
                ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
              have hnot : (0 : ℕ) ∉ Finset.Icc 1 m := by simp
              rw [hsplit, Finset.sum_insert hnot]
              simp only [↓reduceIte]
              have hrest :
                  ∑ k ∈ Finset.Icc 1 m,
                    (if k = 0 then (1 : ℝ) else ε + 2 * Real.sqrt (2 * L_T / (k : ℝ))) =
                  (m : ℝ) * ε +
                    2 * Real.sqrt (2 * L_T) * ∑ k ∈ Finset.Icc 1 m, 1 / Real.sqrt (k : ℝ) := by
                have hEq : ∑ k ∈ Finset.Icc 1 m,
                      (if k = 0 then (1 : ℝ) else ε + 2 * Real.sqrt (2 * L_T / (k : ℝ))) =
                    ∑ k ∈ Finset.Icc 1 m, (ε + 2 * Real.sqrt (2 * L_T) * (1 / Real.sqrt (k : ℝ))) := by
                  refine Finset.sum_congr rfl (fun k hk => ?_)
                  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
                  simp only [hk0, ↓reduceIte]
                  rw [Real.sqrt_div (by positivity)]
                  ring
                rw [hEq, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
                  Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.mul_sum]
              rw [hrest]
              have hinv := sum_inv_sqrt_le m
              have hsqrt_le : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
                Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
              have hprod : Real.sqrt (2 * L_T) * Real.sqrt ((m + 1 : ℕ) : ℝ) =
                  Real.sqrt (2 * L_T * ((m + 1 : ℕ) : ℝ)) :=
                (Real.sqrt_mul (by positivity) _).symm
              have hm_le : (m : ℝ) * ε ≤ ((m + 1 : ℕ) : ℝ) * ε :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hε_nn
              have hrad_le : 2 * Real.sqrt (2 * L_T) *
                  ∑ k ∈ Finset.Icc 1 m, 1 / Real.sqrt (k : ℝ) ≤
                  4 * Real.sqrt (2 * L_T * ((m + 1 : ℕ) : ℝ)) := by
                calc 2 * Real.sqrt (2 * L_T) * ∑ k ∈ Finset.Icc 1 m, 1 / Real.sqrt (k : ℝ)
                    ≤ 2 * Real.sqrt (2 * L_T) * (2 * Real.sqrt (m : ℝ)) := by gcongr
                  _ ≤ 2 * Real.sqrt (2 * L_T) * (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by gcongr
                  _ = 4 * Real.sqrt (2 * L_T * ((m + 1 : ℕ) : ℝ)) := by rw [← hprod]; ring
              linarith
          linarith
  have hsum_iq_cards : ∑ i ∈ C.blockArms j, ((S_iq i).card : ℝ) = ((S_ep_q).card : ℝ) := by
    have hnat : ∑ i ∈ C.blockArms j, (S_iq i).card = (S_ep_q).card := by
      rw [← Finset.card_biUnion hSiq_disj, ← hSiq_part]
    exact_mod_cast hnat
  have hcs_iq : ∑ i ∈ C.blockArms j, Real.sqrt (2 * L_T * ((S_iq i).card : ℝ)) ≤
      Real.sqrt (2 * L_T * (kj : ℝ) * ((S_ep_q).card : ℝ)) := by
    calc ∑ i ∈ C.blockArms j, Real.sqrt (2 * L_T * ((S_iq i).card : ℝ))
        ≤ Real.sqrt (((C.blockArms j).card : ℝ) *
            ∑ i ∈ C.blockArms j, (2 * L_T * ((S_iq i).card : ℝ))) :=
          sum_sqrt_le_sqrt_mul_sum (C.blockArms j) _ (fun _ _ => by positivity)
      _ = Real.sqrt ((kj : ℝ) * (2 * L_T * ∑ i ∈ C.blockArms j, ((S_iq i).card : ℝ))) := by
          rw [← Finset.mul_sum]; rfl
      _ = Real.sqrt (2 * L_T * (kj : ℝ) * ((S_ep_q).card : ℝ)) := by
          rw [hsum_iq_cards]; ring_nf
  have hbi1 : ∑ t ∈ S_ep_q,
      (barMu C ν.μ j (seqBlockCountIdx C a t) - ν.μ (a t) (seqBlockCountIdx C a t)) =
      ∑ i ∈ C.blockArms j, ∑ t ∈ S_iq i,
        (barMu C ν.μ j (seqBlockCountIdx C a t) - ν.μ (a t) (seqBlockCountIdx C a t)) := by
    rw [hSiq_part, Finset.sum_biUnion hSiq_disj]
  have hbi2 : ∑ t ∈ S_ep_q,
      (if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) =
      ∑ i ∈ C.blockArms j, ∑ t ∈ S_iq i,
        (if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) := by
    rw [hSiq_part, Finset.sum_biUnion hSiq_disj]
  rw [hbi1, hbi2]
  calc ∑ i ∈ C.blockArms j, ∑ t ∈ S_iq i,
          (barMu C ν.μ j (seqBlockCountIdx C a t) - ν.μ (a t) (seqBlockCountIdx C a t))
      ≤ ∑ i ∈ C.blockArms j,
          ((∑ t ∈ S_iq i,
            if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) +
           1 + ((S_iq i).card : ℝ) * ε +
           4 * Real.sqrt (2 * L_T * ((S_iq i).card : ℝ))) :=
        Finset.sum_le_sum hSiq_bound
    _ = (∑ i ∈ C.blockArms j, ∑ t ∈ S_iq i,
            if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) +
        (kj : ℝ) + ((S_ep_q).card : ℝ) * ε +
        4 * ∑ i ∈ C.blockArms j, Real.sqrt (2 * L_T * ((S_iq i).card : ℝ)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Finset.sum_mul, ← Finset.mul_sum, hsum_iq_cards]
        rfl
    _ ≤ (∑ i ∈ C.blockArms j, ∑ t ∈ S_iq i,
            if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) +
        (kj : ℝ) + ((S_ep_q).card : ℝ) * ε +
        4 * Real.sqrt (2 * L_T * (kj : ℝ) * ((S_ep_q).card : ℝ)) := by
        gcongr

lemma lemma_intra_block_bound {K T : ℕ} {v : ℝ} (hK : 3 ≤ K) (hT : K ≤ T)
    (hv : 0 ≤ v) (C : BlockPartition K) (ν : RottingInstance K T v)
    (m_star : Fin C.M → ℕ)
    {h : Hist K T} (hraw : isDetTrajectory (rawUCBStep (by omega : 0 < K)) h) :
    ∑ t ∈ Finset.univ \ excessRounds C m_star (histActions h),
        (barMu C ν.μ (C.block (histAction h t)) (seqBlockCountIdx C (histActions h) t) -
          ν.μ (histAction h t) (seqBlockCountIdx C (histActions h) t)) ≤
      (C.K_ns : ℝ) +
      4 * Real.sqrt (2 * Real.log (2 * (T : ℝ) ^ 5) * (C.K_ns : ℝ) * (T : ℝ)) +
      (2 + 4 * Real.sqrt 2) *
        ((C.K_ns : ℝ) * v * Real.log (2 * (T : ℝ) ^ 5)) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) +
      ∑ t ∈ Finset.univ \ excessRounds C m_star (histActions h),
        (if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) := by
  classical
  have hKpos : 0 < K := by omega
  have hT3 : 3 ≤ T := le_trans hK hT
  let a := histActions h
  let L_T : ℝ := Real.log (2 * (T : ℝ) ^ 5)
  have hLT_gt1 : 1 < L_T := log_two_T_pow_five_gt_one hT3
  have hLT_pos : 0 < L_T := lt_trans zero_lt_one hLT_gt1
  let S_blk : Fin C.M → Finset (Fin T) := fun j =>
    (Finset.univ \ excessRounds C m_star a).filter (fun t => C.block (a t) = j)
  let R_blk : Fin C.M → ℝ := fun j =>
    ∑ t ∈ S_blk j, (barMu C ν.μ j (seqBlockCountIdx C a t) - ν.μ (a t) (seqBlockCountIdx C a t))
  let F_blk : Fin C.M → ℝ := fun j =>
    ∑ t ∈ S_blk j, (if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0)
  have hS_part : Finset.univ \ excessRounds C m_star a = Finset.univ.biUnion S_blk := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S_blk, Finset.mem_filter]
    constructor
    · intro ht; exact ⟨C.block (a t), ht, rfl⟩
    · rintro ⟨j, ht, _⟩; exact ht
  have hS_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin C.M))) S_blk := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [S_blk, Finset.mem_filter] at ht₁ ht₂
    exact hne (ht₁.2.symm.trans ht₂.2)
  have hsing_zero : ∀ j : Fin C.M, j ∉ C.nonsingBlocks → R_blk j = 0 := by
    intro j hj
    have hj1 : C.blockSize j = 1 := by
      have hpos := C.blockSize_pos j
      simp only [BlockPartition.nonsingBlocks, Finset.mem_filter, Finset.mem_univ, true_and,
        not_le] at hj
      omega
    refine Finset.sum_eq_zero (fun t ht => ?_)
    have hblk : C.block (a t) = j := (Finset.mem_filter.mp ht).2
    rw [barMu_eq_of_blockSize_eq_one C ν.μ hj1 hblk, sub_self]
  have hS_cnt_bij : ∀ j : Fin C.M,
      Set.BijOn (seqBlockCountBefore C a) (↑(S_blk j)) (↑(Finset.range (S_blk j).card)) := by
    intro j
    have hbij := seqBlockCountIdx_bij_on_block C a j
    have hcard_eq : (S_blk j).card = min (blockCountTotal C a j) (m_star j) := by
      have hcard_map : (S_blk j).card =
          (Finset.univ.filter (fun n : Fin T =>
            n.val < blockCountTotal C a j ∧ n.val < m_star j)).card := by
        refine Finset.card_bij (fun t _ => seqBlockCountIdx C a t) ?_ ?_ ?_
        · intro t ht
          simp only [S_blk, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
            excessRounds, not_le] at ht ⊢
          refine ⟨?_, ht.2 ▸ ht.1⟩
          change seqBlockCountBefore C a t < blockCountTotal C a j
          rw [← ht.2]
          exact seqBlockCountBefore_lt_blockCountTotal C a t
        · intro t₁ ht₁ t₂ ht₂ hEq
          exact hbij.injOn
            (by simp [(Finset.mem_filter.mp ht₁).2])
            (by simp [(Finset.mem_filter.mp ht₂).2]) hEq
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
          obtain ⟨t, ht_mem, ht_eq⟩ := hbij.surjOn
            (by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact hn.1)
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht_mem
          refine ⟨t, ?_, ht_eq⟩
          simp only [S_blk, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
            excessRounds, not_le]
          have hval : seqBlockCountBefore C a t = n.val := congrArg Fin.val ht_eq
          exact ⟨by rw [ht_mem, hval]; exact hn.2, ht_mem⟩
      rw [hcard_map]
      conv_rhs => rw [← Finset.card_range (min (blockCountTotal C a j) (m_star j))]
      refine Finset.card_bij (fun (n : Fin T) _ => n.val) ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hn ⊢
        exact lt_min hn.1 hn.2
      · intro n₁ _ n₂ _ hEq; ext; exact hEq
      · intro k hk
        simp only [Finset.mem_range] at hk
        have hk_blk : k < blockCountTotal C a j := lt_of_lt_of_le hk (min_le_left _ _)
        have hk_m : k < m_star j := lt_of_lt_of_le hk (min_le_right _ _)
        refine ⟨⟨k, lt_of_lt_of_le hk_blk (blockCountTotal_le C a j)⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hk_blk, hk_m⟩
    have hmaps : Set.MapsTo (seqBlockCountBefore C a) (↑(S_blk j))
        (↑(Finset.range (S_blk j).card)) := by
      intro t ht
      simp only [Finset.mem_coe, Finset.mem_range, hcard_eq] at ht ⊢
      simp only [S_blk, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        excessRounds, not_le] at ht
      have h1 : seqBlockCountBefore C a t < blockCountTotal C a j := by
        rw [← ht.2]; exact seqBlockCountBefore_lt_blockCountTotal C a t
      have h2 : seqBlockCountBefore C a t < m_star j := ht.2 ▸ ht.1
      exact lt_min h1 h2
    have hinj : Set.InjOn (seqBlockCountBefore C a) (↑(S_blk j)) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      have hidx : seqBlockCountIdx C a t₁ = seqBlockCountIdx C a t₂ := Fin.ext hEq
      exact hbij.injOn
        (by simp [(Finset.mem_filter.mp ht₁).2])
        (by simp [(Finset.mem_filter.mp ht₂).2]) hidx
    exact ⟨hmaps, hinj, Finset.surjOn_of_injOn_of_card_le _ (fun t ht => hmaps ht) hinj (by simp)⟩
  have hper_block : ∀ j ∈ C.nonsingBlocks,
      R_blk j ≤ F_blk j + (C.blockSize j : ℝ) +
        4 * Real.sqrt (2 * L_T * (C.blockSize j : ℝ) * ((S_blk j).card : ℝ)) +
        (2 + 4 * Real.sqrt 2) *
          ((C.blockSize j : ℝ) * v * L_T) ^ ((1 : ℝ) / 3) * ((S_blk j).card : ℝ) ^ ((2 : ℝ) / 3) := by
    intro j hj
    set N' : ℕ := (S_blk j).card
    set kj : ℕ := C.blockSize j
    have hkj_pos : (0 : ℝ) < (kj : ℝ) := Nat.cast_pos.mpr (C.blockSize_pos j)
    have hF_nonneg : 0 ≤ F_blk j := Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    have hR_le_N' : R_blk j ≤ (N' : ℝ) := by
      calc R_blk j
          ≤ ∑ _t ∈ S_blk j, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun t _ => ?_)
            linarith [(barMu_mem_Icc C ν.mem_Icc j (seqBlockCountIdx C a t)).2,
              (ν.mem_Icc (a t) (seqBlockCountIdx C a t)).1]
        _ = (N' : ℝ) := by simp [N']
    by_cases hN0 : N' = 0
    · have hS0 : S_blk j = ∅ := Finset.card_eq_zero.mp hN0
      have hR0 : R_blk j = 0 := by simp [R_blk, hS0]
      rw [hR0]
      have h1 : 0 ≤ (kj : ℝ) := by positivity
      have h2 : 0 ≤ 4 * Real.sqrt (2 * L_T * (kj : ℝ) * (N' : ℝ)) := by positivity
      have h3 : 0 ≤ (2 + 4 * Real.sqrt 2) * ((kj : ℝ) * v * L_T) ^ ((1 : ℝ) / 3) *
          (N' : ℝ) ^ ((2 : ℝ) / 3) := by positivity
      linarith
    · have hN1 : 1 ≤ N' := Nat.one_le_iff_ne_zero.mpr hN0
      have hN'_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr hN1
      have hN'_le_T : N' ≤ T := by
        simpa [N'] using Finset.card_le_univ (S_blk j)
      by_cases hsmall : 0 < v ∧ (N' : ℝ) ≤ (kj : ℝ) * v
      · have h13 : (N' : ℝ) ^ ((1 : ℝ) / 3) ≤ ((kj : ℝ) * v * L_T) ^ ((1 : ℝ) / 3) := by
          refine Real.rpow_le_rpow hN'_pos.le ?_ (by norm_num)
          have hkv : (kj : ℝ) * v ≤ (kj : ℝ) * v * L_T :=
            le_mul_of_one_le_right (by positivity) hLT_gt1.le
          exact le_trans hsmall.2 hkv
        have hN_pow : (N' : ℝ) = (N' : ℝ) ^ ((1 : ℝ) / 3) * (N' : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_add hN'_pos]
          norm_num
        have hstep1 : (N' : ℝ) ≤ ((kj : ℝ) * v * L_T) ^ ((1 : ℝ) / 3) * (N' : ℝ) ^ ((2 : ℝ) / 3) := by
          conv_lhs => rw [hN_pow]
          exact mul_le_mul_of_nonneg_right h13 (Real.rpow_nonneg hN'_pos.le ((2 : ℝ) / 3))
        have hcoef : (1 : ℝ) ≤ 2 + 4 * Real.sqrt 2 := by
          have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
          linarith
        have hstep2 : ((kj : ℝ) * v * L_T) ^ ((1 : ℝ) / 3) * (N' : ℝ) ^ ((2 : ℝ) / 3) ≤
            (2 + 4 * Real.sqrt 2) * ((kj : ℝ) * v * L_T) ^ ((1 : ℝ) / 3) * (N' : ℝ) ^ ((2 : ℝ) / 3) := by
          have hnn : 0 ≤ ((kj : ℝ) * v * L_T) ^ ((1 : ℝ) / 3) * (N' : ℝ) ^ ((2 : ℝ) / 3) := by positivity
          nlinarith
        have hother : 0 ≤ F_blk j + (kj : ℝ) + 4 * Real.sqrt (2 * L_T * (kj : ℝ) * (N' : ℝ)) := by
          have : 0 ≤ 4 * Real.sqrt (2 * L_T * (kj : ℝ) * (N' : ℝ)) := by positivity
          linarith
        linarith
      · let ε : ℝ := if v = 0 then 0 else ((kj : ℝ) * v * L_T / (N' : ℝ)) ^ ((1 : ℝ) / 3)
        have hε_nn : 0 ≤ ε := by
          dsimp only [ε]
          split_ifs
          · exact le_rfl
          · positivity
        obtain ⟨M, ep, hM1, hep_rng, hep_sum, hep_cov, hep_cnt, hep_one⟩ :=
          exists_greedy_epochs N' hN1 (maxDrop ν.μ) (maxDrop_nonneg ν.μ) ε hε_nn
        have hvar_N' : ∑ n ∈ Finset.range (N' - 1), maxDrop ν.μ n ≤ v := by
          refine le_trans ?_ ν.variation_le
          unfold variation
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun n _ _ => maxDrop_nonneg ν.μ n)
        let S_ep : Fin M → Finset (Fin T) := fun q =>
          (S_blk j).filter (fun t =>
            (ep q).1 ≤ seqBlockCountBefore C a t ∧ seqBlockCountBefore C a t ≤ (ep q).2)
        have hS_ep_part : S_blk j = Finset.univ.biUnion S_ep := by
          ext t
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S_ep, Finset.mem_filter]
          constructor
          · intro ht
            have hlt : seqBlockCountBefore C a t < N' :=
              Finset.mem_range.mp ((hS_cnt_bij j).mapsTo ht)
            obtain ⟨q, hq, _⟩ := hep_cov _ hlt
            exact ⟨q, ht, hq⟩
          · rintro ⟨_, ht, _⟩; exact ht
        have hS_ep_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin M))) S_ep := by
          intro q₁ _ q₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro t ht₁ ht₂
          simp only [S_ep, Finset.mem_filter] at ht₁ ht₂
          have hlt : seqBlockCountBefore C a t < N' :=
            Finset.mem_range.mp ((hS_cnt_bij j).mapsTo ht₁.1)
          obtain ⟨q, _, huniq⟩ := hep_cov _ hlt
          exact hne ((huniq q₁ ht₁.2).trans (huniq q₂ ht₂.2).symm)
        have hper_ep : ∀ q : Fin M,
            ∑ t ∈ S_ep q, (barMu C ν.μ j (seqBlockCountIdx C a t) -
                ν.μ (a t) (seqBlockCountIdx C a t)) ≤
              (∑ t ∈ S_ep q,
                if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) +
              (kj : ℝ) + ((S_ep q).card : ℝ) * ε +
              4 * Real.sqrt (2 * L_T * (kj : ℝ) * ((S_ep q).card : ℝ)) :=
          fun q => intra_block_epoch_bound hKpos hT C ν m_star hraw j (ep q).1 (ep q).2 ε hε_nn
            (hep_sum q) hLT_pos
        have hsum_ep_cards : ∑ q : Fin M, ((S_ep q).card : ℝ) = (N' : ℝ) := by
          have hnat : ∑ q : Fin M, (S_ep q).card = N' := by
            rw [← Finset.card_biUnion hS_ep_disj, ← hS_ep_part]
          exact_mod_cast hnat
        have hcs_ep : ∑ q : Fin M, Real.sqrt (2 * L_T * (kj : ℝ) * ((S_ep q).card : ℝ)) ≤
            Real.sqrt (2 * L_T * (kj : ℝ) * (M : ℝ) * (N' : ℝ)) := by
          calc ∑ q : Fin M, Real.sqrt (2 * L_T * (kj : ℝ) * ((S_ep q).card : ℝ))
              ≤ Real.sqrt (((Finset.univ : Finset (Fin M)).card : ℝ) *
                  ∑ q : Fin M, (2 * L_T * (kj : ℝ) * ((S_ep q).card : ℝ))) :=
                sum_sqrt_le_sqrt_mul_sum Finset.univ _ (fun _ _ => by positivity)
            _ = Real.sqrt ((M : ℝ) * (2 * L_T * (kj : ℝ) * ∑ q : Fin M, ((S_ep q).card : ℝ))) := by
                rw [Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
            _ = Real.sqrt (2 * L_T * (kj : ℝ) * (M : ℝ) * (N' : ℝ)) := by
                rw [hsum_ep_cards]; ring_nf
        have hR_ep : R_blk j ≤ F_blk j + (M : ℝ) * (kj : ℝ) + (N' : ℝ) * ε +
            4 * Real.sqrt (2 * L_T * (kj : ℝ) * (M : ℝ) * (N' : ℝ)) := by
          unfold R_blk F_blk
          rw [hS_ep_part, Finset.sum_biUnion hS_ep_disj, Finset.sum_biUnion hS_ep_disj]
          calc ∑ q : Fin M, ∑ t ∈ S_ep q,
                  (barMu C ν.μ j (seqBlockCountIdx C a t) - ν.μ (a t) (seqBlockCountIdx C a t))
              ≤ ∑ q : Fin M, ((∑ t ∈ S_ep q,
                  if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) +
                  (kj : ℝ) + ((S_ep q).card : ℝ) * ε +
                  4 * Real.sqrt (2 * L_T * (kj : ℝ) * ((S_ep q).card : ℝ))) :=
                Finset.sum_le_sum (fun q _ => hper_ep q)
            _ = (∑ q : Fin M, ∑ t ∈ S_ep q,
                  if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) +
                (M : ℝ) * (kj : ℝ) + (N' : ℝ) * ε +
                4 * ∑ q : Fin M, Real.sqrt (2 * L_T * (kj : ℝ) * ((S_ep q).card : ℝ)) := by
                simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, hsum_ep_cards]
            _ ≤ (∑ q : Fin M, ∑ t ∈ S_ep q,
                  if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) +
                (M : ℝ) * (kj : ℝ) + (N' : ℝ) * ε +
                4 * Real.sqrt (2 * L_T * (kj : ℝ) * (M : ℝ) * (N' : ℝ)) := by
                gcongr
        rcases hv.eq_or_lt with hv0 | hvpos
        · have hv0' : v = 0 := hv0.symm
          have hε0 : ε = 0 := by simp [ε, hv0']
          have hM_eq1 : M = 1 := hep_one (by linarith [hvar_N'])
          rw [hM_eq1, hε0] at hR_ep
          rw [hv0']
          simp only [Nat.cast_one, one_mul, mul_one, mul_zero, add_zero, zero_mul,
            Real.zero_rpow (by norm_num : (1 : ℝ) / 3 ≠ 0)] at hR_ep ⊢
          exact hR_ep
        · have hN'_gt : (kj : ℝ) * v < (N' : ℝ) := by
            by_contra hle; push_neg at hle
            exact hsmall ⟨hvpos, hle⟩
          have hε_eq : ε = ((kj : ℝ) * v * L_T / (N' : ℝ)) ^ ((1 : ℝ) / 3) := by
            simp [ε, hvpos.ne']
          have hε_pos : 0 < ε := by
            rw [hε_eq]; positivity
          have hM_le : (M : ℝ) ≤ 1 + v / ε := by
            have h1 : ((M - 1 : ℕ) : ℝ) * ε ≤ v := le_trans hep_cnt hvar_N'
            have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
              rw [Nat.cast_sub hM1, Nat.cast_one]
            rw [hcast] at h1
            have h2 : (M : ℝ) - 1 ≤ v / ε := (le_div_iff₀ hε_pos).mpr h1
            linarith
          have halg := intra_block_alg hkj_pos hN'_pos hvpos hLT_gt1 hN'_gt hε_eq hM_le
          linarith
  have hsum_N'_le : ∑ j ∈ C.nonsingBlocks, ((S_blk j).card : ℝ) ≤ (T : ℝ) := by
    have hnat : ∑ j ∈ C.nonsingBlocks, (S_blk j).card ≤ T := by
      calc ∑ j ∈ C.nonsingBlocks, (S_blk j).card
          ≤ ∑ j : Fin C.M, (S_blk j).card :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = (Finset.univ \ excessRounds C m_star a).card := by
            rw [← Finset.card_biUnion hS_disj, ← hS_part]
        _ ≤ T := by simpa using Finset.card_le_univ (Finset.univ \ excessRounds C m_star a)
    exact_mod_cast hnat
  have hsum_kj : ∑ j ∈ C.nonsingBlocks, (C.blockSize j : ℝ) = (C.K_ns : ℝ) := by
    unfold BlockPartition.K_ns
    exact_mod_cast rfl
  have hcs_blk : ∑ j ∈ C.nonsingBlocks,
      Real.sqrt (2 * L_T * (C.blockSize j : ℝ) * ((S_blk j).card : ℝ)) ≤
      Real.sqrt (2 * L_T * (C.K_ns : ℝ) * (T : ℝ)) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq C.nonsingBlocks
      (fun j => Real.sqrt (2 * L_T * (C.blockSize j : ℝ)))
      (fun j => Real.sqrt ((S_blk j).card : ℝ))
    have hlhs : ∑ j ∈ C.nonsingBlocks,
        Real.sqrt (2 * L_T * (C.blockSize j : ℝ)) * Real.sqrt ((S_blk j).card : ℝ) =
        ∑ j ∈ C.nonsingBlocks,
          Real.sqrt (2 * L_T * (C.blockSize j : ℝ) * ((S_blk j).card : ℝ)) :=
      Finset.sum_congr rfl (fun j _ => (Real.sqrt_mul (by positivity) _).symm)
    rw [hlhs] at h1
    have hr1 : ∑ j ∈ C.nonsingBlocks, Real.sqrt (2 * L_T * (C.blockSize j : ℝ)) ^ 2 =
        2 * L_T * (C.K_ns : ℝ) := by
      have hsq : ∑ j ∈ C.nonsingBlocks, Real.sqrt (2 * L_T * (C.blockSize j : ℝ)) ^ 2 =
          ∑ j ∈ C.nonsingBlocks, (2 * L_T * (C.blockSize j : ℝ)) :=
        Finset.sum_congr rfl (fun j _ => Real.sq_sqrt (by positivity))
      rw [hsq, ← Finset.mul_sum, hsum_kj]
    have hr2 : ∑ j ∈ C.nonsingBlocks, Real.sqrt ((S_blk j).card : ℝ) ^ 2 =
        ∑ j ∈ C.nonsingBlocks, ((S_blk j).card : ℝ) :=
      Finset.sum_congr rfl (fun j _ => Real.sq_sqrt (Nat.cast_nonneg _))
    rw [hr1, hr2] at h1
    refine Real.le_sqrt_of_sq_le (le_trans h1 ?_)
    have : 2 * L_T * (C.K_ns : ℝ) * ∑ j ∈ C.nonsingBlocks, ((S_blk j).card : ℝ) ≤
        2 * L_T * (C.K_ns : ℝ) * (T : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_N'_le (by positivity)
    exact this
  have hholder_blk :
      ∑ j ∈ C.nonsingBlocks,
        ((C.blockSize j : ℝ) * v * L_T) ^ ((1 : ℝ) / 3) * ((S_blk j).card : ℝ) ^ ((2 : ℝ) / 3) ≤
      ((C.K_ns : ℝ) * v * L_T) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) := by
    have hh := holder_one_third_two_thirds C.nonsingBlocks
      (fun j => (C.blockSize j : ℝ) * v * L_T)
      (fun j => ((S_blk j).card : ℝ))
      (fun _ _ => by positivity) (fun _ _ => Nat.cast_nonneg _)
    have hA : ∑ j ∈ C.nonsingBlocks, (C.blockSize j : ℝ) * v * L_T =
        (C.K_ns : ℝ) * v * L_T := by
      simp_rw [mul_assoc, ← Finset.sum_mul, hsum_kj]
    rw [hA] at hh
    refine le_trans hh ?_
    gcongr
  have hF_le : ∑ j ∈ C.nonsingBlocks, F_blk j ≤
      ∑ t ∈ Finset.univ \ excessRounds C m_star a,
        (if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) := by
    rw [hS_part, Finset.sum_biUnion hS_disj]
    exact Finset.sum_le_univ_sum_of_nonneg (fun j =>
      Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
  have hlhs_eq :
      ∑ t ∈ Finset.univ \ excessRounds C m_star a,
          (barMu C ν.μ (C.block (histAction h t)) (seqBlockCountIdx C a t) -
            ν.μ (histAction h t) (seqBlockCountIdx C a t)) =
        ∑ j ∈ C.nonsingBlocks, R_blk j := by
    rw [hS_part, Finset.sum_biUnion hS_disj]
    have hall : ∑ j : Fin C.M, ∑ t ∈ S_blk j,
        (barMu C ν.μ (C.block (histAction h t)) (seqBlockCountIdx C a t) -
          ν.μ (histAction h t) (seqBlockCountIdx C a t)) =
        ∑ j : Fin C.M, R_blk j := by
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun t ht => ?_))
      have hblk : C.block (histAction h t) = j := (Finset.mem_filter.mp ht).2
      rw [hblk]
      rfl
    rw [hall]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hsing_zero j hj)
  rw [hlhs_eq]
  have hsum_le : ∑ j ∈ C.nonsingBlocks, R_blk j ≤
      (∑ j ∈ C.nonsingBlocks, F_blk j) + (C.K_ns : ℝ) +
      4 * (∑ j ∈ C.nonsingBlocks,
        Real.sqrt (2 * L_T * (C.blockSize j : ℝ) * ((S_blk j).card : ℝ))) +
      (2 + 4 * Real.sqrt 2) *
        (∑ j ∈ C.nonsingBlocks,
          ((C.blockSize j : ℝ) * v * L_T) ^ ((1 : ℝ) / 3) * ((S_blk j).card : ℝ) ^ ((2 : ℝ) / 3)) := by
    calc ∑ j ∈ C.nonsingBlocks, R_blk j
        ≤ ∑ j ∈ C.nonsingBlocks, (F_blk j + (C.blockSize j : ℝ) +
            4 * Real.sqrt (2 * L_T * (C.blockSize j : ℝ) * ((S_blk j).card : ℝ)) +
            (2 + 4 * Real.sqrt 2) *
              ((C.blockSize j : ℝ) * v * L_T) ^ ((1 : ℝ) / 3) * ((S_blk j).card : ℝ) ^ ((2 : ℝ) / 3)) :=
          Finset.sum_le_sum hper_block
      _ = (∑ j ∈ C.nonsingBlocks, F_blk j) + (C.K_ns : ℝ) +
          4 * (∑ j ∈ C.nonsingBlocks,
            Real.sqrt (2 * L_T * (C.blockSize j : ℝ) * ((S_blk j).card : ℝ))) +
          (2 + 4 * Real.sqrt 2) *
            (∑ j ∈ C.nonsingBlocks,
              ((C.blockSize j : ℝ) * v * L_T) ^ ((1 : ℝ) / 3) * ((S_blk j).card : ℝ) ^ ((2 : ℝ) / 3)) := by
          simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hsum_kj]
  have hholder_mul :
      (2 + 4 * Real.sqrt 2) *
        (∑ j ∈ C.nonsingBlocks,
          ((C.blockSize j : ℝ) * v * L_T) ^ ((1 : ℝ) / 3) * ((S_blk j).card : ℝ) ^ ((2 : ℝ) / 3)) ≤
      (2 + 4 * Real.sqrt 2) *
        (((C.K_ns : ℝ) * v * L_T) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) :=
    mul_le_mul_of_nonneg_left hholder_blk (by positivity)
  have hrew : (2 + 4 * Real.sqrt 2) *
      (((C.K_ns : ℝ) * v * L_T) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) =
      (2 + 4 * Real.sqrt 2) *
        ((C.K_ns : ℝ) * v * L_T) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) := by ring
  linarith [hsum_le, hF_le, hcs_blk, hholder_mul, hrew]

-- Section 13: Proposition 1 (Explicit RAW-UCB expected regret upper bound).

lemma numeric_prop1_const1 : (10 : ℝ) * Real.sqrt 10 < 32 := by
  have h1 : ((10 : ℝ) * Real.sqrt 10) ^ 2 < 32 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  nlinarith [Real.sqrt_nonneg 10]

lemma numeric_prop1_const2 : (2 + 4 * Real.sqrt 2) * (5 : ℝ) ^ ((1 : ℝ) / 3) < 14 := by
  have hsqrt2 : Real.sqrt 2 < 1415 / 1000 := by
    have hsq : (Real.sqrt 2) ^ 2 < (1415 / 1000 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have h5_13 : (5 : ℝ) ^ ((1 : ℝ) / 3) < 171 / 100 := by
    have hu : ((5 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    have hnn : 0 ≤ (5 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by norm_num) _
    by_contra hge
    push_neg at hge
    have hcube : (171 / 100 : ℝ) ^ 3 ≤ ((5 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hge 3
    rw [hu] at hcube
    norm_num at hcube
  have hnn1 : 0 ≤ 2 + 4 * Real.sqrt 2 := by positivity
  have hnn2 : 0 ≤ (5 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by norm_num) _
  nlinarith

theorem prop_raw_ucb_upper {K T : ℕ} {v : ℝ} (hK : 3 ≤ K) (hT : K ≤ T) (hv : 0 ≤ v)
    (C : BlockPartition K) (ν : RottingInstance K T v) :
    regret C (rawUCB (by omega : 0 < K)) ν ≤
      36 * Real.sqrt (Real.log (2 * (K : ℝ) * (T : ℝ))) * Real.sqrt ((K : ℝ) * (T : ℝ)) +
      14 * (Real.log (2 * (K : ℝ) * (T : ℝ))) ^ ((1 : ℝ) / 3) *
        ((C.K_ns : ℝ) * v) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) := by
  classical
  have hKpos : 0 < K := by omega
  have hT1 : 1 ≤ T := by omega
  obtain ⟨m_star, θ_star, hm_sum, hJ, _, hθ_mem, hθ_lo, hθ_hi⟩ :=
    lemma_water_filling_alloc hKpos hT1 C ν.mem_Icc ν.antitone
  let L_T : ℝ := Real.log (2 * (T : ℝ) ^ 5)
  let B_det : ℝ :=
    2 * (K : ℝ) + (C.K_ns : ℝ) +
    6 * Real.sqrt (2 * L_T * (K : ℝ) * (T : ℝ)) +
    4 * Real.sqrt (2 * L_T * (C.K_ns : ℝ) * (T : ℝ)) +
    (2 + 4 * Real.sqrt 2) * ((C.K_ns : ℝ) * v * L_T) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)
  let failSum : Hist K T → ℝ := fun h =>
    ∑ t : Fin T, (if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0)
  have hpath : ∀ h : Hist K T, isDetTrajectory (rawUCBStep hKpos) h →
      J_star C ν.μ - seqTotalMean C ν.μ (histActions h) ≤ B_det + 2 * failSum h := by
    intro h hraw
    have hcard := card_excessRounds_eq_card_missingPairs C m_star hm_sum (histActions h)
    let φ := Finset.equivOfCardEq hcard
    have hdecomp := lemma_water_filling_decomp C m_star θ_star hm_sum hJ (histActions h) φ
    have hex := lemma_excess_pull_bound hKpos hT C ν m_star θ_star hθ_mem hθ_lo hθ_hi hraw φ
    have hintra := lemma_intra_block_bound hK hT hv C ν m_star hraw
    have hfail_comb :
        (∑ t ∈ Finset.univ \ excessRounds C m_star (histActions h),
            if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) +
        2 * (∑ t ∈ excessRounds C m_star (histActions h),
            if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) ≤
        2 * failSum h := by
      have hsplit : failSum h =
          (∑ t ∈ Finset.univ \ excessRounds C m_star (histActions h),
            if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) +
          (∑ t ∈ excessRounds C m_star (histActions h),
            if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) := by
        unfold failSum
        rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
        ring
      have hnn : 0 ≤ ∑ t ∈ Finset.univ \ excessRounds C m_star (histActions h),
          if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0 :=
        Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      linarith
    have hact_eq : ∀ t : Fin T, histActions h t = histAction h t := fun _ => rfl
    simp only [hact_eq] at hdecomp
    dsimp only [B_det, L_T]
    linarith
  have hint_fail_term : ∀ t : Fin T,
      Integrable (fun h : Hist K T =>
        if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0)
        (trajMeasure C (rawUCB hKpos) ν) ∧
      ∫ h : Hist K T, (if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0)
          ∂(trajMeasure C (rawUCB hKpos) ν) =
        if K ≤ t.val then
          (trajMeasure C (rawUCB hKpos) ν).real {h : Hist K T | ¬ goodEventFull C ν.μ t.val t.isLt h}
        else 0 := by
    intro t
    by_cases hKt : K ≤ t.val
    · have hmeas_set : MeasurableSet {h : Hist K T | ¬ goodEventFull C ν.μ t.val t.isLt h} :=
        (measurableSet_goodEventFull C ν.μ t.val t.isLt).compl
      have hfn : (fun h : Hist K T =>
          if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) =
          Set.indicator {h : Hist K T | ¬ goodEventFull C ν.μ t.val t.isLt h} (fun _ => (1 : ℝ)) := by
        funext h
        simp [Set.indicator, hKt]
      rw [hfn]
      refine ⟨(integrable_const (1 : ℝ)).indicator hmeas_set, ?_⟩
      rw [integral_indicator_const (1 : ℝ) hmeas_set]
      simp [hKt]
    · have hfn : (fun h : Hist K T =>
          if K ≤ t.val ∧ ¬ goodEventFull C ν.μ t.val t.isLt h then (1 : ℝ) else 0) =
          fun _ => (0 : ℝ) := by
        funext h; simp [hKt]
      rw [hfn]
      simp [hKt]
  have hint_failSum : Integrable failSum (trajMeasure C (rawUCB hKpos) ν) :=
    integrable_finset_sum _ (fun t _ => (hint_fail_term t).1)
  have hint_reg : Integrable (fun h : Hist K T =>
      J_star C ν.μ - seqTotalMean C ν.μ (histActions h)) (trajMeasure C (rawUCB hKpos) ν) :=
    (integrable_const _).sub (integrable_seqTotalMean_traj C (rawUCB hKpos) ν)
  have hreg_exp : regret C (rawUCB hKpos) ν ≤ B_det + 1 / (2 * (K : ℝ)) := by
    rw [regret_eq_integral_diff]
    have hae : ∀ᵐ h ∂(trajMeasure C (rawUCB hKpos) ν),
        J_star C ν.μ - seqTotalMean C ν.μ (histActions h) ≤ B_det + 2 * failSum h := by
      filter_upwards [ae_isRawUCBTrajectory hKpos C ν] with h hraw
      exact hpath h hraw
    have hint_rhs : Integrable (fun h => B_det + 2 * failSum h) (trajMeasure C (rawUCB hKpos) ν) :=
      (integrable_const B_det).add (hint_failSum.const_mul 2)
    have hle := integral_mono_ae hint_reg hint_rhs hae
    have hrhs_eq : ∫ h, (B_det + 2 * failSum h) ∂(trajMeasure C (rawUCB hKpos) ν) =
        B_det + 2 * ∫ h, failSum h ∂(trajMeasure C (rawUCB hKpos) ν) := by
      rw [integral_add (integrable_const B_det) (hint_failSum.const_mul 2),
        integral_const, integral_const_mul]
      simp [Measure.real]
    rw [hrhs_eq] at hle
    have hfail_int : ∫ h, failSum h ∂(trajMeasure C (rawUCB hKpos) ν) ≤ 1 / (4 * (K : ℝ)) := by
      unfold failSum
      rw [integral_finset_sum _ (fun t _ => (hint_fail_term t).1)]
      rw [Finset.sum_congr rfl (fun t _ => (hint_fail_term t).2)]
      exact sum_goodEventFull_compl_le (by omega : 1 ≤ K) hT C (rawUCB hKpos) ν
    have h24 : 2 * (1 / (4 * (K : ℝ))) = 1 / (2 * (K : ℝ)) := by ring
    linarith
  -- Numeric consolidation from B_det + 1/(2K) to Proposition 1.
  let L_KT : ℝ := Real.log (2 * (K : ℝ) * (T : ℝ))
  have hLKT_gt1 : 1 < L_KT := log_two_KT_gt_one hK hT
  have hLKT_pos : 0 < L_KT := lt_trans zero_lt_one hLKT_gt1
  have hLT_le : L_T ≤ 5 * L_KT := log_two_T_pow_five_le hK hT
  have hKns_le : (C.K_ns : ℝ) ≤ (K : ℝ) := by exact_mod_cast C.K_ns_le
  have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt ((K : ℝ) * (T : ℝ)) := by
    have hKT : (K : ℝ) ^ 2 ≤ (K : ℝ) * (T : ℝ) := by
      have hKT' : (K : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      nlinarith
    exact Real.le_sqrt_of_sq_le hKT
  have hsqrt_KT_ge3 : 3 ≤ Real.sqrt ((K : ℝ) * (T : ℝ)) := by
    have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    exact le_trans hK3 hK_le_sqrt
  have hsqrt_LKT_ge1 : 1 ≤ Real.sqrt L_KT := by
    have : Real.sqrt 1 ≤ Real.sqrt L_KT := Real.sqrt_le_sqrt hLKT_gt1.le
    simpa using this
  have hterm_lin : 1 / (2 * (K : ℝ)) + 2 * (K : ℝ) + (C.K_ns : ℝ) ≤
      4 * Real.sqrt L_KT * Real.sqrt ((K : ℝ) * (T : ℝ)) := by
    have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hinv : 1 / (2 * (K : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h1 : 1 / (2 * (K : ℝ)) + 2 * (K : ℝ) + (C.K_ns : ℝ) ≤ 4 * Real.sqrt ((K : ℝ) * (T : ℝ)) := by
      linarith
    have h2 : 4 * Real.sqrt ((K : ℝ) * (T : ℝ)) ≤
        4 * Real.sqrt L_KT * Real.sqrt ((K : ℝ) * (T : ℝ)) := by
      nlinarith [Real.sqrt_nonneg ((K : ℝ) * (T : ℝ))]
    linarith
  have hterm_sqrt :
      6 * Real.sqrt (2 * L_T * (K : ℝ) * (T : ℝ)) +
      4 * Real.sqrt (2 * L_T * (C.K_ns : ℝ) * (T : ℝ)) ≤
      32 * Real.sqrt L_KT * Real.sqrt ((K : ℝ) * (T : ℝ)) := by
    have h1 : Real.sqrt (2 * L_T * (C.K_ns : ℝ) * (T : ℝ)) ≤
        Real.sqrt (2 * L_T * (K : ℝ) * (T : ℝ)) := by
      apply Real.sqrt_le_sqrt
      have hLT_nn : 0 ≤ L_T := (lt_trans zero_lt_one (log_two_T_pow_five_gt_one (le_trans hK hT))).le
      gcongr
    have h2 : Real.sqrt (2 * L_T * (K : ℝ) * (T : ℝ)) ≤
        Real.sqrt 10 * Real.sqrt L_KT * Real.sqrt ((K : ℝ) * (T : ℝ)) := by
      have hmul : Real.sqrt 10 * Real.sqrt L_KT * Real.sqrt ((K : ℝ) * (T : ℝ)) =
          Real.sqrt (10 * L_KT * ((K : ℝ) * (T : ℝ))) := by
        rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
      rw [hmul]
      apply Real.sqrt_le_sqrt
      have hKT_nn : 0 ≤ (K : ℝ) * (T : ℝ) := by positivity
      have : 2 * L_T * (K : ℝ) * (T : ℝ) = (2 * L_T) * ((K : ℝ) * (T : ℝ)) := by ring
      rw [this]
      nlinarith
    have hc := numeric_prop1_const1
    have hnn : 0 ≤ Real.sqrt L_KT * Real.sqrt ((K : ℝ) * (T : ℝ)) := by positivity
    nlinarith
  have hterm_cbrt :
      (2 + 4 * Real.sqrt 2) * ((C.K_ns : ℝ) * v * L_T) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) ≤
      14 * L_KT ^ ((1 : ℝ) / 3) * ((C.K_ns : ℝ) * v) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) := by
    have hLT_nn : 0 ≤ L_T := (lt_trans zero_lt_one (log_two_T_pow_five_gt_one (le_trans hK hT))).le
    have hpow : ((C.K_ns : ℝ) * v * L_T) ^ ((1 : ℝ) / 3) ≤
        (5 : ℝ) ^ ((1 : ℝ) / 3) * L_KT ^ ((1 : ℝ) / 3) * ((C.K_ns : ℝ) * v) ^ ((1 : ℝ) / 3) := by
      calc ((C.K_ns : ℝ) * v * L_T) ^ ((1 : ℝ) / 3)
          ≤ ((C.K_ns : ℝ) * v * (5 * L_KT)) ^ ((1 : ℝ) / 3) := by
            refine Real.rpow_le_rpow (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hv) hLT_nn) ?_ (by norm_num)
            have hnn : 0 ≤ (C.K_ns : ℝ) * v := mul_nonneg (Nat.cast_nonneg _) hv
            nlinarith
        _ = (5 * L_KT * ((C.K_ns : ℝ) * v)) ^ ((1 : ℝ) / 3) := by ring_nf
        _ = (5 * L_KT) ^ ((1 : ℝ) / 3) * ((C.K_ns : ℝ) * v) ^ ((1 : ℝ) / 3) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (5 : ℝ) ^ ((1 : ℝ) / 3) * L_KT ^ ((1 : ℝ) / 3) * ((C.K_ns : ℝ) * v) ^ ((1 : ℝ) / 3) := by
            rw [Real.mul_rpow (by norm_num) hLKT_pos.le]
    have hc := numeric_prop1_const2
    have hnn1 : 0 ≤ 2 + 4 * Real.sqrt 2 := by positivity
    have hnn2 : 0 ≤ L_KT ^ ((1 : ℝ) / 3) * ((C.K_ns : ℝ) * v) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) := by
      positivity
    have hstep : (2 + 4 * Real.sqrt 2) * ((C.K_ns : ℝ) * v * L_T) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) ≤
        ((2 + 4 * Real.sqrt 2) * (5 : ℝ) ^ ((1 : ℝ) / 3)) *
          (L_KT ^ ((1 : ℝ) / 3) * ((C.K_ns : ℝ) * v) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) := by
      have hmul := mul_le_mul_of_nonneg_left hpow hnn1
      have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (Nat.cast_nonneg T) ((2 : ℝ) / 3))
      linarith
    have hstep2 : ((2 + 4 * Real.sqrt 2) * (5 : ℝ) ^ ((1 : ℝ) / 3)) *
        (L_KT ^ ((1 : ℝ) / 3) * ((C.K_ns : ℝ) * v) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) ≤
        14 * (L_KT ^ ((1 : ℝ) / 3) * ((C.K_ns : ℝ) * v) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_right hc.le hnn2
    linarith
  dsimp only [B_det] at hreg_exp
  linarith

end

noncomputable section

-- Section 14: Gaussian rotting bandit instances and exact likelihood-ratio density.

lemma hasSubgaussianMGF_gaussianReal_centered (m : ℝ) :
    HasSubgaussianMGF (fun x : ℝ => x - m) 1 (gaussianReal m 1) where
  integrable_exp_mul t := by
    have h1 := integrable_exp_mul_gaussianReal (μ := m) (v := 1) t
    have hconst : Integrable (fun x : ℝ => Real.exp (-(t * m)) * Real.exp (t * x)) (gaussianReal m 1) :=
      h1.const_mul (Real.exp (-(t * m)))
    refine hconst.congr (Filter.Eventually.of_forall (fun x => ?_))
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  mgf_le t := by
    rw [mgf]
    have hrew : (fun x : ℝ => Real.exp (t * (x - m))) =
        fun x : ℝ => Real.exp (-(t * m)) * Real.exp (t * x) := by
      funext x
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hrew, integral_const_mul]
    have hmgf := mgf_gaussianReal (p := gaussianReal m 1) (X := id) (μ := m) (v := 1) (by simp) t
    rw [mgf] at hmgf
    simp only [id_eq] at hmgf
    rw [hmgf, ← Real.exp_add]
    apply le_of_eq
    congr 1
    simp only [NNReal.coe_one]
    ring

def gaussianInstance {K T : ℕ} {v : ℝ} (μ : Fin K → Fin T → ℝ)
    (hmem : ∀ i n, μ i n ∈ Set.Icc (0 : ℝ) 1)
    (hant : ∀ i, Antitone (μ i))
    (hvar : variation μ ≤ v) : RottingInstance K T v where
  μ := μ
  P := fun i n => gaussianReal (μ i n) 1
  prob := fun _ _ => inferInstance
  mem_Icc := hmem
  antitone := hant
  mean_eq := fun _ _ => integral_id_gaussianReal
  subgaussian := fun i n => hasSubgaussianMGF_gaussianReal_centered (μ i n)
  variation_le := hvar

def gaussRatio (μ₀ μ₁ x : ℝ) : ℝ :=
  Real.exp ((x - μ₀) * (μ₁ - μ₀) - (μ₁ - μ₀) ^ 2 / 2)

lemma gaussianReal_eq_withDensity_ratio (μ₀ μ₁ : ℝ) :
    gaussianReal μ₁ 1 =
      (gaussianReal μ₀ 1).withDensity (fun x => ENNReal.ofReal (gaussRatio μ₀ μ₁ x)) := by
  rw [gaussianReal_of_var_ne_zero μ₁ one_ne_zero, gaussianReal_of_var_ne_zero μ₀ one_ne_zero]
  have hmeas_g : Measurable (fun x : ℝ => ENNReal.ofReal (gaussRatio μ₀ μ₁ x)) := by
    unfold gaussRatio; fun_prop
  rw [← withDensity_mul volume (measurable_gaussianPDF μ₀ 1) hmeas_g]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg μ₀ 1 x)]
  congr 1
  unfold gaussianPDFReal gaussRatio
  simp only [NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

def gaussNegLL {K T : ℕ} (C : BlockPartition K) (μ₀ μ₁ : Fin K → Fin T → ℝ) :
    (t : ℕ) → t ≤ T → Hist K t → ℝ
  | 0, _, _ => 0
  | t + 1, ht, (h, (i, x)) =>
    let c : Fin T := ⟨blockCountTotal C (histActions h) (C.block i),
      lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block i)) ht⟩
    gaussNegLL C μ₀ μ₁ t (Nat.le_of_succ_le ht) h +
      ((μ₁ i c - μ₀ i c) ^ 2 / 2 - (x - μ₀ i c) * (μ₁ i c - μ₀ i c))

def gaussLR {K T : ℕ} (C : BlockPartition K) (μ₀ μ₁ : Fin K → Fin T → ℝ)
    (t : ℕ) (ht : t ≤ T) (h : Hist K t) : ℝ :=
  Real.exp (-gaussNegLL C μ₀ μ₁ t ht h)

lemma gaussLR_pos {K T : ℕ} (C : BlockPartition K) (μ₀ μ₁ : Fin K → Fin T → ℝ)
    (t : ℕ) (ht : t ≤ T) (h : Hist K t) :
    0 < gaussLR C μ₀ μ₁ t ht h :=
  Real.exp_pos _

lemma gaussLR_zero {K T : ℕ} (C : BlockPartition K) (μ₀ μ₁ : Fin K → Fin T → ℝ)
    (h0 : 0 ≤ T) (u : Hist K 0) :
    gaussLR C μ₀ μ₁ 0 h0 u = 1 := by
  simp [gaussLR, gaussNegLL]

lemma gaussLR_succ {K T : ℕ} (C : BlockPartition K) (μ₀ μ₁ : Fin K → Fin T → ℝ)
    (t : ℕ) (ht : t + 1 ≤ T) (h : Hist K t) (i : Fin K) (x : ℝ) :
    let c : Fin T := ⟨blockCountTotal C (histActions h) (C.block i),
      lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block i)) ht⟩
    gaussLR C μ₀ μ₁ (t + 1) ht (h, (i, x)) =
      gaussLR C μ₀ μ₁ t (Nat.le_of_succ_le ht) h * gaussRatio (μ₀ i c) (μ₁ i c) x := by
  intro c
  unfold gaussLR gaussRatio
  rw [show gaussNegLL C μ₀ μ₁ (t + 1) ht (h, (i, x)) =
      gaussNegLL C μ₀ μ₁ t (Nat.le_of_succ_le ht) h +
        ((μ₁ i c - μ₀ i c) ^ 2 / 2 - (x - μ₀ i c) * (μ₁ i c - μ₀ i c)) from rfl]
  rw [← Real.exp_add]
  congr 1
  ring

lemma measurable_gaussNegLL {K T : ℕ} (C : BlockPartition K) (μ₀ μ₁ : Fin K → Fin T → ℝ) :
    ∀ (t : ℕ) (ht : t ≤ T), Measurable (gaussNegLL C μ₀ μ₁ t ht)
  | 0, _ => measurable_const
  | t + 1, ht => by
    have ih := measurable_gaussNegLL C μ₀ μ₁ t (Nat.le_of_succ_le ht)
    have hμ₀ : Measurable (fun p : Hist K (t + 1) =>
        μ₀ p.2.1 ⟨blockCountTotal C (histActions p.1) (C.block p.2.1),
          lt_of_le_of_lt (blockCountTotal_le C (histActions p.1) (C.block p.2.1)) ht⟩) :=
      (measurable_of_countable (fun q : Fin K × Fin T => μ₀ q.1 q.2)).comp
        ((measurable_triggerIdx C t ht).comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    have hμ₁ : Measurable (fun p : Hist K (t + 1) =>
        μ₁ p.2.1 ⟨blockCountTotal C (histActions p.1) (C.block p.2.1),
          lt_of_le_of_lt (blockCountTotal_le C (histActions p.1) (C.block p.2.1)) ht⟩) :=
      (measurable_of_countable (fun q : Fin K × Fin T => μ₁ q.1 q.2)).comp
        ((measurable_triggerIdx C t ht).comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    have hx : Measurable (fun p : Hist K (t + 1) => p.2.2) := measurable_snd.comp measurable_snd
    exact (ih.comp measurable_fst).add
      ((((hμ₁.sub hμ₀).pow_const 2).div_const 2).sub ((hx.sub hμ₀).mul (hμ₁.sub hμ₀)))

lemma measurable_gaussLR {K T : ℕ} (C : BlockPartition K) (μ₀ μ₁ : Fin K → Fin T → ℝ)
    (t : ℕ) (ht : t ≤ T) : Measurable (gaussLR C μ₀ μ₁ t ht) :=
  Real.measurable_exp.comp (measurable_gaussNegLL C μ₀ μ₁ t ht).neg

lemma lintegral_trajMeasureUpTo_gaussian {K T : ℕ} {v : ℝ} (C : BlockPartition K)
    (π : CausalPolicy K T) (ν₀ ν₁ : RottingInstance K T v)
    (hG₀ : ∀ i n, ν₀.P i n = gaussianReal (ν₀.μ i n) 1)
    (hG₁ : ∀ i n, ν₁.P i n = gaussianReal (ν₁.μ i n) 1) :
    ∀ (t : ℕ) (ht : t ≤ T) {f : Hist K t → ℝ≥0∞}, Measurable f →
      ∫⁻ h : Hist K t, f h ∂(trajMeasureUpTo C π ν₁ t ht) =
        ∫⁻ h : Hist K t, ENNReal.ofReal (gaussLR C ν₀.μ ν₁.μ t ht h) * f h
          ∂(trajMeasureUpTo C π ν₀ t ht)
  | 0, ht, f, _ => by
    simp [trajMeasureUpTo, gaussLR_zero C ν₀.μ ν₁.μ ht]
  | t + 1, ht, f, hf => by
    unfold trajMeasureUpTo
    have hmeas_rhs : Measurable (fun p : Hist K (t + 1) =>
        ENNReal.ofReal (gaussLR C ν₀.μ ν₁.μ (t + 1) ht p) * f p) :=
      (ENNReal.measurable_ofReal.comp (measurable_gaussLR C ν₀.μ ν₁.μ (t + 1) ht)).mul hf
    rw [Measure.lintegral_compProd hf, Measure.lintegral_compProd hmeas_rhs]
    have hinner : ∀ h : Hist K t,
        ∫⁻ ix : Fin K × ℝ, f (h, ix) ∂(stepKernel C π ν₁ t ht h) =
          ENNReal.ofReal (gaussLR C ν₀.μ ν₁.μ t (Nat.le_of_succ_le ht) h)⁻¹ *
            ∫⁻ ix : Fin K × ℝ,
              ENNReal.ofReal (gaussLR C ν₀.μ ν₁.μ (t + 1) ht (h, ix)) * f (h, ix)
              ∂(stepKernel C π ν₀ t ht h) := by
      intro h
      unfold stepKernel
      have hf_h : Measurable (fun ix : Fin K × ℝ => f (h, ix)) :=
        hf.comp (measurable_const.prodMk measurable_id)
      have hrhs_h : Measurable (fun ix : Fin K × ℝ =>
          ENNReal.ofReal (gaussLR C ν₀.μ ν₁.μ (t + 1) ht (h, ix)) * f (h, ix)) :=
        hmeas_rhs.comp (measurable_const.prodMk measurable_id)
      rw [Kernel.lintegral_compProd _ _ _ hf_h, Kernel.lintegral_compProd _ _ _ hrhs_h]
      have hconst_pull :
          ENNReal.ofReal (gaussLR C ν₀.μ ν₁.μ t (Nat.le_of_succ_le ht) h)⁻¹ *
            ∫⁻ i : Fin K, (∫⁻ x : ℝ,
              ENNReal.ofReal (gaussLR C ν₀.μ ν₁.μ (t + 1) ht (h, (i, x))) * f (h, (i, x))
              ∂(rewardKernel C ν₀ t ht (h, i))) ∂(π.actionKernel t ht h) =
          ∫⁻ i : Fin K,
            (ENNReal.ofReal (gaussLR C ν₀.μ ν₁.μ t (Nat.le_of_succ_le ht) h)⁻¹ *
              ∫⁻ x : ℝ,
                ENNReal.ofReal (gaussLR C ν₀.μ ν₁.μ (t + 1) ht (h, (i, x))) * f (h, (i, x))
                ∂(rewardKernel C ν₀ t ht (h, i))) ∂(π.actionKernel t ht h) := by
        symm
        exact lintegral_const_mul _ (measurable_of_countable _)
      rw [hconst_pull]
      refine lintegral_congr (fun i => ?_)
      let c : Fin T := ⟨blockCountTotal C (histActions h) (C.block i),
        lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block i)) ht⟩
      have hposL := gaussLR_pos C ν₀.μ ν₁.μ t (Nat.le_of_succ_le ht) h
      have hstep_x : ∀ x : ℝ,
          ENNReal.ofReal (gaussLR C ν₀.μ ν₁.μ (t + 1) ht (h, (i, x))) * f (h, (i, x)) =
          ENNReal.ofReal (gaussLR C ν₀.μ ν₁.μ t (Nat.le_of_succ_le ht) h) *
            (ENNReal.ofReal (gaussRatio (ν₀.μ i c) (ν₁.μ i c) x) * f (h, (i, x))) := by
        intro x
        rw [gaussLR_succ, ENNReal.ofReal_mul hposL.le, mul_assoc]
      simp_rw [hstep_x]
      have hmeas_x : Measurable (fun x : ℝ =>
          ENNReal.ofReal (gaussRatio (ν₀.μ i c) (ν₁.μ i c) x) * f (h, (i, x))) :=
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (((measurable_id.sub measurable_const).mul measurable_const).sub measurable_const))).mul
          (hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      rw [lintegral_const_mul _ hmeas_x, ← mul_assoc]
      have hcancel : ENNReal.ofReal (gaussLR C ν₀.μ ν₁.μ t (Nat.le_of_succ_le ht) h)⁻¹ *
          ENNReal.ofReal (gaussLR C ν₀.μ ν₁.μ t (Nat.le_of_succ_le ht) h) = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hposL.le), inv_mul_cancel₀ hposL.ne',
          ENNReal.ofReal_one]
      rw [hcancel, one_mul, rewardKernel_apply, rewardKernel_apply, hG₁, hG₀,
        gaussianReal_eq_withDensity_ratio (ν₀.μ i c) (ν₁.μ i c)]
      exact lintegral_withDensity_eq_lintegral_mul _
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (((measurable_id.sub measurable_const).mul measurable_const).sub measurable_const)))
        (hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    have hmeas_g : Measurable (fun h : Hist K t =>
        ∫⁻ ix : Fin K × ℝ, f (h, ix) ∂(stepKernel C π ν₁ t ht h)) :=
      hf.lintegral_kernel_prod_right'
    rw [lintegral_trajMeasureUpTo_gaussian C π ν₀ ν₁ hG₀ hG₁ t (Nat.le_of_succ_le ht) hmeas_g]
    refine lintegral_congr (fun h => ?_)
    rw [hinner h, ← mul_assoc]
    have hposL := gaussLR_pos C ν₀.μ ν₁.μ t (Nat.le_of_succ_le ht) h
    have hcancel : ENNReal.ofReal (gaussLR C ν₀.μ ν₁.μ t (Nat.le_of_succ_le ht) h) *
        ENNReal.ofReal (gaussLR C ν₀.μ ν₁.μ t (Nat.le_of_succ_le ht) h)⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul hposL.le, mul_inv_cancel₀ hposL.ne', ENNReal.ofReal_one]
    rw [hcancel, one_mul]

lemma integral_gaussLR_eq_one {K T : ℕ} {v : ℝ} (C : BlockPartition K)
    (π : CausalPolicy K T) (ν₀ ν₁ : RottingInstance K T v)
    (hG₀ : ∀ i n, ν₀.P i n = gaussianReal (ν₀.μ i n) 1)
    (hG₁ : ∀ i n, ν₁.P i n = gaussianReal (ν₁.μ i n) 1) :
    Integrable (gaussLR C ν₀.μ ν₁.μ T le_rfl) (trajMeasure C π ν₀) ∧
    ∫ h : Hist K T, gaussLR C ν₀.μ ν₁.μ T le_rfl h ∂(trajMeasure C π ν₀) = 1 := by
  have hlint := lintegral_trajMeasureUpTo_gaussian C π ν₀ ν₁ hG₀ hG₁ T le_rfl
    (f := fun _ => (1 : ℝ≥0∞)) measurable_const
  simp only [lintegral_const, measure_univ, mul_one] at hlint
  have hmeas : AEStronglyMeasurable (gaussLR C ν₀.μ ν₁.μ T le_rfl) (trajMeasure C π ν₀) :=
    (measurable_gaussLR C ν₀.μ ν₁.μ T le_rfl).aestronglyMeasurable
  have hnn : ∀ h, 0 ≤ gaussLR C ν₀.μ ν₁.μ T le_rfl h := fun h => (gaussLR_pos _ _ _ _ _ h).le
  have hfin : HasFiniteIntegral (gaussLR C ν₀.μ ν₁.μ T le_rfl) (trajMeasure C π ν₀) := by
    unfold HasFiniteIntegral
    have hEq : ∫⁻ h, ‖gaussLR C ν₀.μ ν₁.μ T le_rfl h‖ₑ ∂(trajMeasure C π ν₀) =
        ∫⁻ h, ENNReal.ofReal (gaussLR C ν₀.μ ν₁.μ T le_rfl h) ∂(trajMeasure C π ν₀) := by
      refine lintegral_congr (fun h => ?_)
      rw [Real.enorm_eq_ofReal (hnn h)]
    rw [hEq, trajMeasure, ← hlint]
    exact ENNReal.one_lt_top
  have hint : Integrable (gaussLR C ν₀.μ ν₁.μ T le_rfl) (trajMeasure C π ν₀) := ⟨hmeas, hfin⟩
  refine ⟨hint, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)
  rw [trajMeasure, ← hlint] at hof
  rw [← ENNReal.ofReal_one] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) zero_le_one).mp hof

lemma integral_eq_integral_mul_gaussLR {K T : ℕ} {v : ℝ} (C : BlockPartition K)
    (π : CausalPolicy K T) (ν₀ ν₁ : RottingInstance K T v)
    (hG₀ : ∀ i n, ν₀.P i n = gaussianReal (ν₀.μ i n) 1)
    (hG₁ : ∀ i n, ν₁.P i n = gaussianReal (ν₁.μ i n) 1)
    {Y : Hist K T → ℝ} (hY_meas : Measurable Y) (hY_Icc : ∀ h, Y h ∈ Set.Icc (0 : ℝ) 1) :
    ∫ h : Hist K T, Y h ∂(trajMeasure C π ν₁) =
      ∫ h : Hist K T, Y h * gaussLR C ν₀.μ ν₁.μ T le_rfl h ∂(trajMeasure C π ν₀) := by
  have hlint := lintegral_trajMeasureUpTo_gaussian C π ν₀ ν₁ hG₀ hG₁ T le_rfl
    (f := fun h => ENNReal.ofReal (Y h)) (ENNReal.measurable_ofReal.comp hY_meas)
  have hY_int1 : Integrable Y (trajMeasure C π ν₁) := by
    refine Integrable.of_bound hY_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun h => ?_))
    rw [Real.norm_of_nonneg (hY_Icc h).1]
    exact (hY_Icc h).2
  have hLR_int := (integral_gaussLR_eq_one C π ν₀ ν₁ hG₀ hG₁).1
  have hYL_int0 : Integrable (fun h => Y h * gaussLR C ν₀.μ ν₁.μ T le_rfl h) (trajMeasure C π ν₀) := by
    refine Integrable.mono' hLR_int
      (hY_meas.mul (measurable_gaussLR C ν₀.μ ν₁.μ T le_rfl)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun h => ?_))
    have hnnL := (gaussLR_pos C ν₀.μ ν₁.μ T le_rfl h).le
    rw [Real.norm_of_nonneg (mul_nonneg (hY_Icc h).1 hnnL)]
    exact mul_le_of_le_one_left hnnL (hY_Icc h).2
  have h1 := ofReal_integral_eq_lintegral_ofReal hY_int1 (Filter.Eventually.of_forall (fun h => (hY_Icc h).1))
  have h2 := ofReal_integral_eq_lintegral_ofReal hYL_int0
    (Filter.Eventually.of_forall (fun h => mul_nonneg (hY_Icc h).1 (gaussLR_pos C ν₀.μ ν₁.μ T le_rfl h).le))
  have hEq_lint :
      ∫⁻ h, ENNReal.ofReal (gaussLR C ν₀.μ ν₁.μ T le_rfl h) * ENNReal.ofReal (Y h)
        ∂(trajMeasure C π ν₀) =
      ∫⁻ h, ENNReal.ofReal (Y h * gaussLR C ν₀.μ ν₁.μ T le_rfl h) ∂(trajMeasure C π ν₀) := by
    refine lintegral_congr (fun h => ?_)
    rw [← ENNReal.ofReal_mul (gaussLR_pos C ν₀.μ ν₁.μ T le_rfl h).le, mul_comm]
  have hof : ENNReal.ofReal (∫ h, Y h ∂(trajMeasure C π ν₁)) =
      ENNReal.ofReal (∫ h, Y h * gaussLR C ν₀.μ ν₁.μ T le_rfl h ∂(trajMeasure C π ν₀)) := by
    rw [h1, trajMeasure, hlint, ← trajMeasure, hEq_lint, ← h2]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (fun h => (hY_Icc h).1))
    (integral_nonneg (fun h => mul_nonneg (hY_Icc h).1 (gaussLR_pos C ν₀.μ ν₁.μ T le_rfl h).le))).mp hof

-- Section 15: Exact Gaussian KL chain rule.

def sqDiffSum {K T : ℕ} (C : BlockPartition K) (μ₀ μ₁ : Fin K → Fin T → ℝ)
    (t : ℕ) (ht : t ≤ T) (h : Hist K t) : ℝ :=
  ∑ s : Fin t,
    (μ₁ (histAction h s) ⟨seqBlockCountBefore C (histActions h) s,
      lt_of_lt_of_le (seqBlockCountBefore_lt C (histActions h) s) ht⟩ -
     μ₀ (histAction h s) ⟨seqBlockCountBefore C (histActions h) s,
      lt_of_lt_of_le (seqBlockCountBefore_lt C (histActions h) s) ht⟩) ^ 2

lemma measurable_sqDiffSum {K T : ℕ} (C : BlockPartition K) (μ₀ μ₁ : Fin K → Fin T → ℝ)
    (t : ℕ) (ht : t ≤ T) : Measurable (sqDiffSum C μ₀ μ₁ t ht) := by
  exact (measurable_of_countable (fun a : Fin t → Fin K =>
    ∑ s : Fin t, (μ₁ (a s) ⟨seqBlockCountBefore C a s,
      lt_of_lt_of_le (seqBlockCountBefore_lt C a s) ht⟩ -
      μ₀ (a s) ⟨seqBlockCountBefore C a s,
      lt_of_lt_of_le (seqBlockCountBefore_lt C a s) ht⟩) ^ 2)).comp measurable_histActions

lemma sqDiffSum_succ {K T : ℕ} (C : BlockPartition K) (μ₀ μ₁ : Fin K → Fin T → ℝ)
    (t : ℕ) (ht : t + 1 ≤ T) (h : Hist K t) (i : Fin K) (x : ℝ) :
    let c : Fin T := ⟨blockCountTotal C (histActions h) (C.block i),
      lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block i)) ht⟩
    sqDiffSum C μ₀ μ₁ (t + 1) ht (h, (i, x)) =
      sqDiffSum C μ₀ μ₁ t (Nat.le_of_succ_le ht) h + (μ₁ i c - μ₀ i c) ^ 2 := by
  intro c
  unfold sqDiffSum
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl (fun u _ => ?_)
    have hblk : seqBlockCountBefore C (histActions (t := t + 1) (h, (i, x))) u.castSucc =
        seqBlockCountBefore C (histActions h) u := by
      unfold seqBlockCountBefore
      refine Finset.card_bij (fun (v : Fin (t + 1)) hv =>
          ⟨v.val, lt_trans (Fin.lt_def.mp (Finset.mem_filter.mp hv).2.1) u.isLt⟩) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        refine ⟨hv.1, ?_⟩
        have hv_eq : v = (⟨v.val, lt_trans (Fin.lt_def.mp hv.1) u.isLt⟩ : Fin t).castSucc := by
          ext; rfl
        have hact := hv.2
        rw [hv_eq] at hact
        dsimp only [histActions] at hact ⊢
        rwa [histAction_succ_castSucc, histAction_succ_castSucc] at hact
      · intro v₁ _ v₂ _ hEq; ext; simpa using congrArg Fin.val hEq
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨v.castSucc, ?_, by ext; rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_lt_castSucc_iff]
        exact ⟨hv.1, by simpa [histActions, histAction_succ_castSucc] using hv.2⟩
    simp only [histAction_succ_castSucc]
    have hidx : (⟨seqBlockCountBefore C (histActions (t := t + 1) (h, (i, x))) u.castSucc,
        lt_of_lt_of_le (seqBlockCountBefore_lt C _ _) ht⟩ : Fin T) =
        ⟨seqBlockCountBefore C (histActions h) u,
          lt_of_lt_of_le (seqBlockCountBefore_lt C _ _) (Nat.le_of_succ_le ht)⟩ :=
      Fin.ext hblk
    rw [hidx]
  · have hlast : seqBlockCountBefore C (histActions (t := t + 1) (h, (i, x))) (Fin.last t) =
        blockCountTotal C (histActions h) (C.block i) := by
      have := seqBlockCountBefore_eq_prefix_blockCount C ((h, (i, x)) : Hist K (t + 1)) (Fin.last t)
      simpa [histAction_succ_last, histPrefix_succ] using this
    simp only [histAction_succ_last]
    have hidx : (⟨seqBlockCountBefore C (histActions (t := t + 1) (h, (i, x))) (Fin.last t),
        lt_of_lt_of_le (seqBlockCountBefore_lt C _ _) ht⟩ : Fin T) = c :=
      Fin.ext hlast
    rw [hidx]

lemma integral_step_noise_zero {K T : ℕ} {v : ℝ} (C : BlockPartition K)
    (π : CausalPolicy K T) (ν₀ ν₁ : RottingInstance K T v) (t : ℕ) (ht : t + 1 ≤ T) :
    let μprev := trajMeasureUpTo C π ν₀ t (Nat.le_of_succ_le ht)
    let κ := stepKernel C π ν₀ t ht
    let f_noise : Hist K (t + 1) → ℝ := fun p =>
      let c : Fin T := ⟨blockCountTotal C (histActions p.1) (C.block p.2.1),
        lt_of_le_of_lt (blockCountTotal_le C (histActions p.1) (C.block p.2.1)) ht⟩
      (p.2.2 - ν₀.μ p.2.1 c) * (ν₁.μ p.2.1 c - ν₀.μ p.2.1 c)
    Integrable f_noise (μprev ⊗ₘ κ) ∧ ∫ p, f_noise p ∂(μprev ⊗ₘ κ) = 0 := by
  intro μprev κ f_noise
  have hdiff_le1 : ∀ (i : Fin K) (c : Fin T), |ν₁.μ i c - ν₀.μ i c| ≤ 1 := by
    intro i c
    rw [abs_le]
    have h0 := ν₀.mem_Icc i c
    have h1 := ν₁.mem_Icc i c
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  have hmeas_noise : Measurable f_noise := by
    have hμ₀ : Measurable (fun p : Hist K (t + 1) =>
        ν₀.μ p.2.1 ⟨blockCountTotal C (histActions p.1) (C.block p.2.1),
          lt_of_le_of_lt (blockCountTotal_le C (histActions p.1) (C.block p.2.1)) ht⟩) :=
      (measurable_of_countable (fun q : Fin K × Fin T => ν₀.μ q.1 q.2)).comp
        ((measurable_triggerIdx C t ht).comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    have hμ₁ : Measurable (fun p : Hist K (t + 1) =>
        ν₁.μ p.2.1 ⟨blockCountTotal C (histActions p.1) (C.block p.2.1),
          lt_of_le_of_lt (blockCountTotal_le C (histActions p.1) (C.block p.2.1)) ht⟩) :=
      (measurable_of_countable (fun q : Fin K × Fin T => ν₁.μ q.1 q.2)).comp
        ((measurable_triggerIdx C t ht).comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    exact ((measurable_snd.comp measurable_snd).sub hμ₀).mul (hμ₁.sub hμ₀)
  let C_bd : ℝ := 2 + 2 * Real.exp (1 / 2)
  have hstep_noise : ∀ h : Hist K t,
      Integrable (fun ix : Fin K × ℝ => f_noise (h, ix)) (κ h) ∧
      ∫ ix : Fin K × ℝ, ‖f_noise (h, ix)‖ ∂(κ h) ≤ C_bd ∧
      ∫ ix : Fin K × ℝ, f_noise (h, ix) ∂(κ h) = 0 := by
    intro h
    have h_in_int : ∀ i : Fin K, Integrable (fun x : ℝ => f_noise (h, (i, x)))
        (rewardKernel C ν₀ t ht (h, i)) := by
      intro i
      rw [rewardKernel_apply]
      dsimp only [f_noise]
      set c : Fin T := ⟨blockCountTotal C (histActions h) (C.block i),
        lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block i)) ht⟩
      have hsub : Integrable (fun x : ℝ => x - ν₀.μ i c) (ν₀.P i c) :=
        (ν₀.integrable_reward i c).sub (integrable_const (ν₀.μ i c))
      exact hsub.mul_const (ν₁.μ i c - ν₀.μ i c)
    have h_in_norm : ∀ i : Fin K,
        ∫ x : ℝ, ‖f_noise (h, (i, x))‖ ∂(rewardKernel C ν₀ t ht (h, i)) ≤ C_bd := by
      intro i
      rw [rewardKernel_apply]
      let c : Fin T := ⟨blockCountTotal C (histActions h) (C.block i),
        lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block i)) ht⟩
      have hle_pt : ∀ x : ℝ, ‖f_noise (h, (i, x))‖ ≤ ‖x‖ + 1 := by
        intro x
        dsimp only [f_noise]
        rw [Real.norm_eq_abs, abs_mul]
        have hd := hdiff_le1 i c
        have h1 : |x - ν₀.μ i c| * |ν₁.μ i c - ν₀.μ i c| ≤ |x - ν₀.μ i c| :=
          mul_le_of_le_one_right (abs_nonneg _) hd
        have h2 : |x - ν₀.μ i c| ≤ |x| + |ν₀.μ i c| := abs_sub x (ν₀.μ i c)
        have h3 : |ν₀.μ i c| ≤ 1 := by
          rw [abs_of_nonneg (ν₀.mem_Icc i c).1]
          exact (ν₀.mem_Icc i c).2
        rw [Real.norm_eq_abs]
        linarith
      calc ∫ x, ‖f_noise (h, (i, x))‖ ∂(ν₀.P i c)
          ≤ ∫ x, (‖x‖ + 1) ∂(ν₀.P i c) :=
            integral_mono (h_in_int i).norm ((ν₀.integrable_reward i c).norm.add (integrable_const 1)) hle_pt
        _ = (∫ x, ‖x‖ ∂(ν₀.P i c)) + 1 := by
            rw [integral_add (ν₀.integrable_reward i c).norm (integrable_const 1), integral_const]
            simp [Measure.real]
        _ ≤ (1 + 2 * Real.exp (1 / 2)) + 1 := add_le_add_right (ν₀.integral_norm_reward_le i c) 1
        _ = C_bd := by dsimp only [C_bd]; ring
    have hκ_int : Integrable (fun ix : Fin K × ℝ => f_noise (h, ix)) (κ h) := by
      rw [show κ h = ((π.actionKernel t ht) ⊗ₖ (rewardKernel C ν₀ t ht)) h from rfl]
      have hsm : AEStronglyMeasurable (fun ix : Fin K × ℝ => f_noise (h, ix))
          (((π.actionKernel t ht) ⊗ₖ (rewardKernel C ν₀ t ht)) h) :=
        (hmeas_noise.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      rw [ProbabilityTheory.integrable_compProd_iff hsm]
      refine ⟨Filter.Eventually.of_forall h_in_int, ?_⟩
      refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable C_bd
        (Filter.Eventually.of_forall (fun i => ?_))
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact h_in_norm i
    refine ⟨hκ_int, ?_, ?_⟩
    · rw [show κ h = ((π.actionKernel t ht) ⊗ₖ (rewardKernel C ν₀ t ht)) h from rfl]
      rw [ProbabilityTheory.integral_compProd hκ_int.norm]
      calc ∫ i, (∫ x, ‖f_noise (h, (i, x))‖ ∂(rewardKernel C ν₀ t ht (h, i))) ∂(π.actionKernel t ht h)
          ≤ ∫ _, C_bd ∂(π.actionKernel t ht h) := by
            refine integral_mono ?_ (integrable_const _) h_in_norm
            refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable C_bd
              (Filter.Eventually.of_forall (fun i => ?_))
            rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
            exact h_in_norm i
        _ = C_bd := by simp
    · rw [show κ h = ((π.actionKernel t ht) ⊗ₖ (rewardKernel C ν₀ t ht)) h from rfl]
      rw [ProbabilityTheory.integral_compProd hκ_int]
      have hzero : ∀ i : Fin K, ∫ x, f_noise (h, (i, x)) ∂(rewardKernel C ν₀ t ht (h, i)) = 0 := by
        intro i
        rw [rewardKernel_apply]
        dsimp only [f_noise]
        set c : Fin T := ⟨blockCountTotal C (histActions h) (C.block i),
          lt_of_le_of_lt (blockCountTotal_le C (histActions h) (C.block i)) ht⟩
        rw [show (fun x : ℝ => (x - ν₀.μ i c) * (ν₁.μ i c - ν₀.μ i c)) =
          (fun x : ℝ => (x - ν₀.μ i c) * (ν₁.μ i c - ν₀.μ i c)) from rfl]
        rw [integral_mul_const (ν₁.μ i c - ν₀.μ i c) (fun x : ℝ => x - ν₀.μ i c),
          integral_sub (ν₀.integrable_reward i c) (integrable_const _),
          ν₀.mean_eq, integral_const]
        simp [Measure.real]
      simp_rw [hzero]
      simp
  have h1 : Integrable f_noise (μprev ⊗ₘ κ) := by
    rw [Measure.integrable_compProd_iff hmeas_noise.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall (fun h => (hstep_noise h).1), ?_⟩
    have hsm : AEStronglyMeasurable (fun h => ∫ ix, ‖f_noise (h, ix)‖ ∂(κ h)) μprev :=
      (hmeas_noise.norm.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable
    refine Integrable.of_bound hsm C_bd (Filter.Eventually.of_forall (fun h => ?_))
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (hstep_noise h).2.1
  refine ⟨h1, ?_⟩
  rw [Measure.integral_compProd h1]
  simp_rw [fun h => (hstep_noise h).2.2]
  simp

lemma integral_gaussNegLL_upTo {K T : ℕ} {v : ℝ} (C : BlockPartition K)
    (π : CausalPolicy K T) (ν₀ ν₁ : RottingInstance K T v) :
    ∀ (t : ℕ) (ht : t ≤ T),
      Integrable (gaussNegLL C ν₀.μ ν₁.μ t ht) (trajMeasureUpTo C π ν₀ t ht) ∧
      ∫ h : Hist K t, gaussNegLL C ν₀.μ ν₁.μ t ht h ∂(trajMeasureUpTo C π ν₀ t ht) =
        (1 / 2) * ∫ h : Hist K t, sqDiffSum C ν₀.μ ν₁.μ t ht h ∂(trajMeasureUpTo C π ν₀ t ht)
  | 0, _ => by
    simp [trajMeasureUpTo, gaussNegLL, sqDiffSum]
  | t + 1, ht => by
    have ih := integral_gaussNegLL_upTo C π ν₀ ν₁ t (Nat.le_of_succ_le ht)
    let μprev := trajMeasureUpTo C π ν₀ t (Nat.le_of_succ_le ht)
    let κ := stepKernel C π ν₀ t ht
    let f_prev : Hist K (t + 1) → ℝ := fun p => gaussNegLL C ν₀.μ ν₁.μ t (Nat.le_of_succ_le ht) p.1
    let f_sq : Hist K (t + 1) → ℝ := fun p =>
      let q := triggerIdx C t ht (p.1, p.2.1)
      (ν₁.μ q.1 q.2 - ν₀.μ q.1 q.2) ^ 2 / 2
    let f_noise : Hist K (t + 1) → ℝ := fun p =>
      let c : Fin T := ⟨blockCountTotal C (histActions p.1) (C.block p.2.1),
        lt_of_le_of_lt (blockCountTotal_le C (histActions p.1) (C.block p.2.1)) ht⟩
      (p.2.2 - ν₀.μ p.2.1 c) * (ν₁.μ p.2.1 c - ν₀.μ p.2.1 c)
    have hsplit_fn : gaussNegLL C ν₀.μ ν₁.μ (t + 1) ht = fun p => f_prev p + (f_sq p - f_noise p) := by
      funext ⟨h, (i, x)⟩; rfl
    have hdiff_le1 : ∀ (i : Fin K) (c : Fin T), |ν₁.μ i c - ν₀.μ i c| ≤ 1 := by
      intro i c
      rw [abs_le]
      have h0 := ν₀.mem_Icc i c
      have h1 := ν₁.mem_Icc i c
      constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
    have hint_prev : Integrable f_prev (μprev ⊗ₘ κ) ∧
        ∫ p, f_prev p ∂(μprev ⊗ₘ κ) = ∫ h, gaussNegLL C ν₀.μ ν₁.μ t (Nat.le_of_succ_le ht) h ∂μprev := by
      have hf_meas : Measurable f_prev :=
        (measurable_gaussNegLL C ν₀.μ ν₁.μ t (Nat.le_of_succ_le ht)).comp measurable_fst
      have h1 : Integrable f_prev (μprev ⊗ₘ κ) := by
        rw [Measure.integrable_compProd_iff hf_meas.aestronglyMeasurable]
        refine ⟨Filter.Eventually.of_forall (fun h => by dsimp only [f_prev]; exact integrable_const _), ?_⟩
        simp only [f_prev, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
          smul_eq_mul, one_mul]
        exact ih.1.norm
      refine ⟨h1, ?_⟩
      rw [Measure.integral_compProd h1]
      simp only [f_prev, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hmeas_sq : Measurable f_sq := by
      have hq : Measurable (fun q : Fin K × Fin T => (ν₁.μ q.1 q.2 - ν₀.μ q.1 q.2) ^ 2 / 2) :=
        measurable_of_countable _
      exact hq.comp ((measurable_triggerIdx C t ht).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    have hint_sq : Integrable f_sq (μprev ⊗ₘ κ) := by
      refine Integrable.of_bound hmeas_sq.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun p => ?_))
      dsimp only [f_sq]
      set q := triggerIdx C t ht (p.1, p.2.1)
      rw [Real.norm_of_nonneg (by positivity)]
      have hd := hdiff_le1 q.1 q.2
      have hsq1 : (ν₁.μ q.1 q.2 - ν₀.μ q.1 q.2) ^ 2 ≤ 1 := by
        nlinarith [(abs_le.mp hd).1, (abs_le.mp hd).2]
      linarith
    have hint_noise : Integrable f_noise (μprev ⊗ₘ κ) ∧ ∫ p, f_noise p ∂(μprev ⊗ₘ κ) = 0 :=
      integral_step_noise_zero C π ν₀ ν₁ t ht
    have hint_all : Integrable (gaussNegLL C ν₀.μ ν₁.μ (t + 1) ht) (μprev ⊗ₘ κ) := by
      rw [hsplit_fn]
      exact hint_prev.1.add (hint_sq.sub hint_noise.1)
    have hsq_prev_int : Integrable (fun p : Hist K (t + 1) =>
        sqDiffSum C ν₀.μ ν₁.μ t (Nat.le_of_succ_le ht) p.1) (μprev ⊗ₘ κ) := by
      refine Integrable.of_bound
        ((measurable_sqDiffSum C ν₀.μ ν₁.μ t (Nat.le_of_succ_le ht)).comp measurable_fst).aestronglyMeasurable
        (t : ℝ) (Filter.Eventually.of_forall (fun p => ?_))
      unfold sqDiffSum
      rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
      calc ∑ s : Fin t,
              (ν₁.μ (histAction p.1 s) ⟨seqBlockCountBefore C (histActions p.1) s,
                lt_of_lt_of_le (seqBlockCountBefore_lt C (histActions p.1) s) (Nat.le_of_succ_le ht)⟩ -
               ν₀.μ (histAction p.1 s) ⟨seqBlockCountBefore C (histActions p.1) s,
                lt_of_lt_of_le (seqBlockCountBefore_lt C (histActions p.1) s) (Nat.le_of_succ_le ht)⟩) ^ 2
          ≤ ∑ _s : Fin t, (1 : ℝ) := Finset.sum_le_sum (fun s _ => by
            have hd := hdiff_le1 (histAction p.1 s)
              ⟨seqBlockCountBefore C (histActions p.1) s,
                lt_of_lt_of_le (seqBlockCountBefore_lt C (histActions p.1) s) (Nat.le_of_succ_le ht)⟩
            nlinarith [(abs_le.mp hd).1, (abs_le.mp hd).2])
        _ = (t : ℝ) := by simp
    have hsq_prev_eq : ∫ p : Hist K (t + 1), sqDiffSum C ν₀.μ ν₁.μ t (Nat.le_of_succ_le ht) p.1
        ∂(μprev ⊗ₘ κ) =
        ∫ h : Hist K t, sqDiffSum C ν₀.μ ν₁.μ t (Nat.le_of_succ_le ht) h ∂μprev := by
      rw [Measure.integral_compProd hsq_prev_int]
      simp [Measure.real]
    have hsq_step_eq : (fun p : Hist K (t + 1) => sqDiffSum C ν₀.μ ν₁.μ (t + 1) ht p) =
        fun p => sqDiffSum C ν₀.μ ν₁.μ t (Nat.le_of_succ_le ht) p.1 + 2 * f_sq p := by
      funext ⟨h, (i, x)⟩
      rw [sqDiffSum_succ]
      dsimp only [f_sq, triggerIdx]
      ring
    change Integrable (gaussNegLL C ν₀.μ ν₁.μ (t + 1) ht) (μprev ⊗ₘ κ) ∧
      ∫ p, gaussNegLL C ν₀.μ ν₁.μ (t + 1) ht p ∂(μprev ⊗ₘ κ) =
        1 / 2 * ∫ p, sqDiffSum C ν₀.μ ν₁.μ (t + 1) ht p ∂(μprev ⊗ₘ κ)
    refine ⟨hint_all, ?_⟩
    have hsub_int : Integrable (fun p => f_sq p - f_noise p) (μprev ⊗ₘ κ) := hint_sq.sub hint_noise.1
    rw [hsplit_fn]
    dsimp only
    rw [integral_add hint_prev.1 hsub_int,
      integral_sub hint_sq hint_noise.1, hint_prev.2, hint_noise.2, sub_zero, ih.2]
    rw [hsq_step_eq, integral_add hsq_prev_int (hint_sq.const_mul 2), hsq_prev_eq,
      integral_const_mul]
    ring

-- Section 16: Elementary Pinsker inequality for Gaussian trajectory laws.

lemma topsoe_pointwise_ineq {u : ℝ} (hu : 0 < u) :
    3 * (u - 1) ^ 2 / (4 * u + 2) ≤ -Real.log u + u - 1 := by
  let f : ℝ → ℝ := fun x => -Real.log x + x - 1 - 3 * (x - 1) ^ 2 / (4 * x + 2)
  let f' : ℝ → ℝ := fun x => (x - 1) ^ 3 / (x * (2 * x + 1) ^ 2)
  have hf1 : f 1 = 0 := by simp [f]
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x := by
    intro x hx
    have h4x : 4 * x + 2 ≠ 0 := by linarith
    have h2x : 2 * x + 1 ≠ 0 := by linarith
    have hlog : HasDerivAt (fun y : ℝ => -Real.log y) (-(x⁻¹)) x := (Real.hasDerivAt_log hx.ne').neg
    have h1 : HasDerivAt (fun y : ℝ => -Real.log y + y - 1) (-(x⁻¹) + 1) x := by
      convert (hlog.add (hasDerivAt_id x)).sub (hasDerivAt_const x (1 : ℝ)) using 1
      ring
    have hnum : HasDerivAt (fun y : ℝ => 3 * (y - 1) ^ 2) (6 * (x - 1)) x := by
      have hsub : HasDerivAt (fun y : ℝ => y - 1) 1 x := by
        convert (hasDerivAt_id x).sub (hasDerivAt_const x (1 : ℝ)) using 1
        ring
      have hsq := hsub.pow 2
      have hmul := hsq.const_mul (3 : ℝ)
      convert hmul using 1
      ring
    have hden : HasDerivAt (fun y : ℝ => 4 * y + 2) 4 x := by
      have hm := (hasDerivAt_id x).const_mul (4 : ℝ)
      convert hm.add (hasDerivAt_const x (2 : ℝ)) using 1
      ring
    have hquot := hnum.div hden h4x
    have hall := h1.sub hquot
    convert hall using 1
    dsimp only [f']
    field_simp [hx.ne', h4x, h2x]
    ring
  have hf_nonneg : 0 ≤ f u := by
    rcases lt_trichotomy u 1 with hlt | rfl | hgt
    · have hcont : ContinuousOn f (Set.Icc u 1) := by
        intro x hx
        exact (hderiv x (lt_of_lt_of_le hu hx.1)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont
        (fun x hx => hderiv x (lt_trans hu hx.1))
      have hfc_nonpos : f' c ≤ 0 := by
        dsimp only [f']
        have hc_pos : 0 < c := lt_trans hu hc.1
        refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
        have hc1 : c - 1 ≤ 0 := by linarith [hc.2]
        have hcube : (c - 1) ^ 3 = (c - 1) ^ 2 * (c - 1) := by ring
        rw [hcube]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hc1
      have h1u : 0 < 1 - u := by linarith
      rw [hf1, zero_sub, eq_div_iff h1u.ne'] at hslope
      nlinarith
    · rw [hf1]
    · have hcont : ContinuousOn f (Set.Icc 1 u) := by
        intro x hx
        exact (hderiv x (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt hcont
        (fun x hx => hderiv x (lt_trans zero_lt_one hx.1))
      have hfc_nonneg : 0 ≤ f' c := by
        dsimp only [f']
        have hc_pos : 0 < c := lt_trans zero_lt_one hc.1
        have hc1 : 0 ≤ c - 1 := by linarith [hc.1]
        positivity
      have hu1 : 0 < u - 1 := by linarith
      rw [hf1, sub_zero, eq_div_iff hu1.ne'] at hslope
      nlinarith
  dsimp only [f] at hf_nonneg
  linarith

theorem pinsker_gaussian_traj {K T : ℕ} {v : ℝ} (C : BlockPartition K)
    (π : CausalPolicy K T) (ν₀ ν₁ : RottingInstance K T v)
    (hG₀ : ∀ i n, ν₀.P i n = gaussianReal (ν₀.μ i n) 1)
    (hG₁ : ∀ i n, ν₁.P i n = gaussianReal (ν₁.μ i n) 1)
    {Y : Hist K T → ℝ} (hY_meas : Measurable Y) (hY_Icc : ∀ h, Y h ∈ Set.Icc (0 : ℝ) 1) :
    ∫ h : Hist K T, Y h ∂(trajMeasure C π ν₁) - ∫ h : Hist K T, Y h ∂(trajMeasure C π ν₀) ≤
      Real.sqrt ((1 / 4) * ∫ h : Hist K T, sqDiffSum C ν₀.μ ν₁.μ T le_rfl h
        ∂(trajMeasure C π ν₀)) := by
  let P₀ := trajMeasure C π ν₀
  let P₁ := trajMeasure C π ν₁
  let L : Hist K T → ℝ := gaussLR C ν₀.μ ν₁.μ T le_rfl
  let ll : Hist K T → ℝ := gaussNegLL C ν₀.μ ν₁.μ T le_rfl
  have hL_pos : ∀ h, 0 < L h := fun h => gaussLR_pos C ν₀.μ ν₁.μ T le_rfl h
  have hL_meas : Measurable L := measurable_gaussLR C ν₀.μ ν₁.μ T le_rfl
  have hL_int : Integrable L P₀ := (integral_gaussLR_eq_one C π ν₀ ν₁ hG₀ hG₁).1
  have hL_eq1 : ∫ h, L h ∂P₀ = 1 := (integral_gaussLR_eq_one C π ν₀ ν₁ hG₀ hG₁).2
  have hll_int : Integrable ll P₀ := (integral_gaussNegLL_upTo C π ν₀ ν₁ T le_rfl).1
  have hll_eq : ∫ h, ll h ∂P₀ =
      (1 / 2) * ∫ h, sqDiffSum C ν₀.μ ν₁.μ T le_rfl h ∂P₀ :=
    (integral_gaussNegLL_upTo C π ν₀ ν₁ T le_rfl).2
  set KL : ℝ := ∫ h, ll h ∂P₀
  have hlogL : ∀ h, -Real.log (L h) = ll h := by
    intro h; simp [L, ll, gaussLR]
  let A_fn : Hist K T → ℝ := fun h => 3 * (L h - 1) ^ 2 / (4 * L h + 2)
  let B_fn : Hist K T → ℝ := fun h => (4 * L h + 2) / 3
  have hA_meas : Measurable A_fn :=
    (((hL_meas.sub measurable_const).pow_const 2).const_mul 3).div
      ((hL_meas.const_mul 4).add measurable_const)
  have hA_le : ∀ h, A_fn h ≤ ll h + L h - 1 := by
    intro h
    have h1 := topsoe_pointwise_ineq (hL_pos h)
    rw [hlogL h] at h1
    exact h1
  have hA_nn : ∀ h, 0 ≤ A_fn h := fun h =>
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith [hL_pos h])
  have hA_int : Integrable A_fn P₀ := by
    refine Integrable.mono' ((hll_int.add hL_int).sub (integrable_const 1))
      hA_meas.aestronglyMeasurable (Filter.Eventually.of_forall (fun h => ?_))
    rw [Real.norm_of_nonneg (hA_nn h)]
    exact hA_le h
  have hllL_int : Integrable (fun h => ll h + L h) P₀ := hll_int.add hL_int
  have hA_int_le : ∫ h, A_fn h ∂P₀ ≤ KL := by
    calc ∫ h, A_fn h ∂P₀
        ≤ ∫ h, (ll h + L h - 1) ∂P₀ :=
          integral_mono hA_int (hllL_int.sub (integrable_const 1)) hA_le
      _ = (∫ h, ll h ∂P₀) + (∫ h, L h ∂P₀) - (∫ _, (1 : ℝ) ∂P₀) := by
          rw [integral_sub hllL_int (integrable_const 1), integral_add hll_int hL_int]
      _ = KL := by
          rw [hL_eq1, integral_const]
          simp [Measure.real, KL]
  have hKL_nn : 0 ≤ KL := le_trans (integral_nonneg hA_nn) hA_int_le
  have hB_int : Integrable B_fn P₀ := ((hL_int.const_mul 4).add (integrable_const 2)).div_const 3
  have hB_eq : ∫ h, B_fn h ∂P₀ = 2 := by
    dsimp only [B_fn]
    rw [integral_div, integral_add (hL_int.const_mul 4) (integrable_const 2), integral_const_mul,
      hL_eq1, integral_const]
    simp [Measure.real]
    norm_num
  have habs_int : Integrable (fun h => |L h - 1|) P₀ := (hL_int.sub (integrable_const 1)).abs
  have hamgm : ∀ t : ℝ, 0 < t → 2 * ∫ h, |L h - 1| ∂P₀ ≤ t * KL + 2 / t := by
    intro t ht
    have hpt : ∀ h, 2 * |L h - 1| ≤ t * A_fn h + (1 / t) * B_fn h := by
      intro h
      have hden : 0 < 4 * L h + 2 := by linarith [hL_pos h]
      have hsq : 0 ≤ (3 * t * |L h - 1| - (4 * L h + 2)) ^ 2 := sq_nonneg _
      have hdiv_pos : 0 < 3 * t * (4 * L h + 2) := by positivity
      have h1 : t * A_fn h * (3 * t * (4 * L h + 2)) = 9 * t ^ 2 * (L h - 1) ^ 2 := by
        dsimp only [A_fn]
        calc t * (3 * (L h - 1) ^ 2 / (4 * L h + 2)) * (3 * t * (4 * L h + 2))
            = 9 * t ^ 2 * (L h - 1) ^ 2 * ((4 * L h + 2) / (4 * L h + 2)) := by ring
          _ = 9 * t ^ 2 * (L h - 1) ^ 2 := by rw [div_self hden.ne', mul_one]
      have h2 : (1 / t) * B_fn h * (3 * t * (4 * L h + 2)) = (4 * L h + 2) ^ 2 := by
        dsimp only [B_fn]
        calc (1 / t) * ((4 * L h + 2) / 3) * (3 * t * (4 * L h + 2))
            = (4 * L h + 2) ^ 2 * (t / t) := by ring
          _ = (4 * L h + 2) ^ 2 := by rw [div_self ht.ne', mul_one]
      have hmul : 2 * |L h - 1| * (3 * t * (4 * L h + 2)) ≤
          (t * A_fn h + (1 / t) * B_fn h) * (3 * t * (4 * L h + 2)) := by
        rw [add_mul, h1, h2]
        nlinarith [hsq, sq_abs (L h - 1)]
      exact le_of_mul_le_mul_right hmul hdiv_pos
    have hint_rhs : Integrable (fun h => t * A_fn h + (1 / t) * B_fn h) P₀ :=
      (hA_int.const_mul t).add (hB_int.const_mul (1 / t))
    calc 2 * ∫ h, |L h - 1| ∂P₀
        = ∫ h, (2 * |L h - 1|) ∂P₀ := (integral_const_mul 2 _).symm
      _ ≤ ∫ h, (t * A_fn h + (1 / t) * B_fn h) ∂P₀ :=
          integral_mono (habs_int.const_mul 2) hint_rhs hpt
      _ = t * (∫ h, A_fn h ∂P₀) + (1 / t) * (∫ h, B_fn h ∂P₀) := by
          rw [integral_add (hA_int.const_mul t) (hB_int.const_mul (1 / t)),
            integral_const_mul, integral_const_mul]
      _ ≤ t * KL + (1 / t) * 2 := by
          rw [hB_eq]
          gcongr
      _ = t * KL + 2 / t := by ring
  have hTV_le : ∫ h, |L h - 1| ∂P₀ ≤ Real.sqrt (2 * KL) := by
    rcases hKL_nn.eq_or_lt with hKL0 | hKLpos
    · rw [← hKL0, mul_zero, Real.sqrt_zero]
      by_contra hpos
      push_neg at hpos
      have ht := hamgm (2 / ∫ h, |L h - 1| ∂P₀) (div_pos (by norm_num) hpos)
      rw [← hKL0, mul_zero, zero_add] at ht
      have hdiv : 2 / (2 / ∫ h, |L h - 1| ∂P₀) = ∫ h, |L h - 1| ∂P₀ := by
        field_simp [hpos.ne']
      linarith
    · let t : ℝ := Real.sqrt (2 / KL)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos (by norm_num) hKLpos)
      have ht_bound := hamgm t ht_pos
      have ht_val : t * KL + 2 / t = 2 * Real.sqrt (2 * KL) := by
        dsimp only [t]
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hsqKL : Real.sqrt KL * Real.sqrt KL = KL := Real.mul_self_sqrt hKLpos.le
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hKL_ne : Real.sqrt KL ≠ 0 := (Real.sqrt_pos.mpr hKLpos).ne'
        have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hKL_ne, h2_ne]
        nlinarith [hsqKL, hsq2]
      linarith
  have hY_int0 : Integrable Y P₀ := by
    refine Integrable.of_bound hY_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun h => ?_))
    rw [Real.norm_of_nonneg (hY_Icc h).1]
    exact (hY_Icc h).2
  have hYL_int0 : Integrable (fun h => Y h * L h) P₀ := by
    refine Integrable.mono' hL_int (hY_meas.mul hL_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun h => ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (hY_Icc h).1 (hL_pos h).le)]
    exact mul_le_of_le_one_left (hL_pos h).le (hY_Icc h).2
  have hdiff_eq : 2 * (∫ h, Y h ∂P₁ - ∫ h, Y h ∂P₀) =
      ∫ h, (2 * Y h - 1) * (L h - 1) ∂P₀ := by
    rw [integral_eq_integral_mul_gaussLR C π ν₀ ν₁ hG₀ hG₁ hY_meas hY_Icc]
    have hrew : (fun h => (2 * Y h - 1) * (L h - 1)) =
        fun h => (2 * (Y h * L h) - 2 * Y h) - (L h - 1) := by
      funext h; ring
    have h1 : Integrable (fun h => 2 * (Y h * L h) - 2 * Y h) P₀ :=
      (hYL_int0.const_mul 2).sub (hY_int0.const_mul 2)
    have h2 : Integrable (fun h => L h - 1) P₀ := hL_int.sub (integrable_const 1)
    rw [hrew, integral_sub h1 h2, integral_sub (hYL_int0.const_mul 2) (hY_int0.const_mul 2),
      integral_sub hL_int (integrable_const 1),
      integral_const_mul, integral_const_mul, hL_eq1, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, sub_self, sub_zero]
    ring
  have hdiff_le : 2 * (∫ h, Y h ∂P₁ - ∫ h, Y h ∂P₀) ≤ ∫ h, |L h - 1| ∂P₀ := by
    rw [hdiff_eq]
    refine integral_mono ?_ habs_int (fun h => ?_)
    · have hrew : (fun h => (2 * Y h - 1) * (L h - 1)) =
          fun h => (2 * (Y h * L h) - 2 * Y h) - (L h - 1) := by funext h; ring
      rw [hrew]
      exact ((hYL_int0.const_mul 2).sub (hY_int0.const_mul 2)).sub (hL_int.sub (integrable_const 1))
    · have hY0 := (hY_Icc h).1
      have hY1 := (hY_Icc h).2
      have habs : |2 * Y h - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc (2 * Y h - 1) * (L h - 1)
          ≤ |(2 * Y h - 1) * (L h - 1)| := le_abs_self _
        _ = |2 * Y h - 1| * |L h - 1| := abs_mul _ _
        _ ≤ 1 * |L h - 1| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
        _ = |L h - 1| := one_mul _
  have hsqrt_rew : (1 / 2 : ℝ) * Real.sqrt (2 * KL) =
      Real.sqrt ((1 / 4) * ∫ h, sqDiffSum C ν₀.μ ν₁.μ T le_rfl h ∂P₀) := by
    have h12 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h12, ← Real.sqrt_mul (by norm_num)]
    congr 1
    rw [show KL = (1 / 2) * ∫ h, sqDiffSum C ν₀.μ ν₁.μ T le_rfl h ∂P₀ from hll_eq]
    ring
  linarith

-- Section 17: Lemma 5 (Stationary lower bound R_star ≥ (5/24) √(KT), all v ∈ [0, 1]).

lemma sum_armCountTotal {K T : ℕ} (a : Fin T → Fin K) :
    ∑ i : Fin K, armCountTotal a i = T := by
  classical
  have hpart :
      ∑ i : Fin K, (Finset.univ.filter (fun s : Fin T => a s = i)).card =
        (Finset.univ : Finset (Fin T)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext s; simp
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
      exact hne (hs₁.symm.trans hs₂)
  simpa [armCountTotal] using hpart

theorem lemma_stationary_lower {K T : ℕ} (hK : 3 ≤ K) (hT : K ≤ T)
    (C : BlockPartition K) {v : ℝ} (hv : 0 ≤ v) :
    (5 / 24 : ℝ) * Real.sqrt ((K : ℝ) * (T : ℝ)) ≤ R_star C T v := by
  have hKpos : 0 < K := by omega
  have hTpos : 0 < T := by omega
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hTr : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hTpos
  let Δ : ℝ := (1 / 2) * Real.sqrt ((K : ℝ) / (T : ℝ))
  have hΔ_pos : 0 < Δ := by positivity
  have hΔ_le : Δ ≤ 1 / 2 := by
    have hKT : (K : ℝ) / (T : ℝ) ≤ 1 := (div_le_one hTr).mpr (by exact_mod_cast hT)
    have hsq : Real.sqrt ((K : ℝ) / (T : ℝ)) ≤ 1 := by
      have := Real.sqrt_le_sqrt hKT
      simpa using this
    dsimp only [Δ]; linarith
  have hvar_const : ∀ (f : Fin K → ℝ), variation (fun i (_ : Fin T) => f i) = 0 := by
    intro f
    unfold variation
    apply Finset.sum_eq_zero
    intro n _
    apply le_antisymm
    · exact maxDrop_le _ le_rfl (fun _ _ => by ring_nf; exact le_rfl)
    · exact maxDrop_nonneg _ n
  let ν₀ : RottingInstance K T v := gaussianInstance
    (fun (_ : Fin K) (_ : Fin T) => (1 / 2 : ℝ))
    (fun _ _ => by norm_num)
    (fun _ _ _ _ => le_rfl)
    (by rw [hvar_const]; exact hv)
  let νa : Fin K → RottingInstance K T v := fun a => gaussianInstance
    (fun (i : Fin K) (_ : Fin T) => if i = a then 1 / 2 + Δ else 1 / 2)
    (fun i _ => by dsimp only; split_ifs <;> constructor <;> linarith)
    (fun _ _ _ _ => le_rfl)
    (by rw [hvar_const]; exact hv)
  haveI : Nonempty (Fin K) := ⟨⟨0, hKpos⟩⟩
  refine le_R_star_of_avg hKpos C νa (fun π => ?_)
  have hJ_a : ∀ a : Fin K, J_star C (νa a).μ = (T : ℝ) * (1 / 2 + Δ) := by
    intro a
    apply le_antisymm
    · obtain ⟨seq, hseq⟩ := exists_seqTotalMean_eq_J_star hKpos C (νa a).μ
      rw [← hseq]
      unfold seqTotalMean
      calc ∑ t : Fin T, (νa a).μ (seq t) (seqBlockCountIdx C seq t)
          ≤ ∑ _t : Fin T, (1 / 2 + Δ) := Finset.sum_le_sum (fun t _ => by
            change (if seq t = a then 1 / 2 + Δ else 1 / 2) ≤ 1 / 2 + Δ
            split_ifs <;> linarith)
        _ = (T : ℝ) * (1 / 2 + Δ) := by simp; ring
    · have hle := seqTotalMean_le_J_star C (νa a).μ (fun _ => a)
      have heq : seqTotalMean C (νa a).μ (fun _ => a) = (T : ℝ) * (1 / 2 + Δ) := by
        unfold seqTotalMean
        have hterm : ∀ t : Fin T, (νa a).μ a (seqBlockCountIdx C (fun _ => a) t) = 1 / 2 + Δ := by
          intro t; change (if a = a then 1 / 2 + Δ else 1 / 2) = 1 / 2 + Δ; simp
        simp [hterm]; ring
      linarith
  have hseq_mean_a : ∀ (a : Fin K) (seq : Fin T → Fin K),
      seqTotalMean C (νa a).μ seq = (T : ℝ) * (1 / 2) + Δ * (armCountTotal seq a : ℝ) := by
    intro a seq
    unfold seqTotalMean armCountTotal
    have hterm : ∀ t : Fin T, (νa a).μ (seq t) (seqBlockCountIdx C seq t) =
        (1 / 2 : ℝ) + if seq t = a then Δ else 0 := by
      intro t
      change (if seq t = a then 1 / 2 + Δ else 1 / 2) = (1 / 2 : ℝ) + if seq t = a then Δ else 0
      split_ifs <;> ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have harm_le_T : ∀ (seq : Fin T → Fin K) (a : Fin K), (armCountTotal seq a : ℝ) ≤ (T : ℝ) := by
    intro seq a
    have hnat : armCountTotal seq a ≤ T := by
      simpa [armCountTotal] using Finset.card_le_univ (Finset.univ.filter (fun s : Fin T => seq s = a))
    exact_mod_cast hnat
  have hreg_a : ∀ a : Fin K,
      regret C π (νa a) =
        Δ * ((T : ℝ) - ∫ h : Hist K T, (armCountTotal (histActions h) a : ℝ)
          ∂(trajMeasure C π (νa a))) := by
    intro a
    rw [regret_eq_integral_diff, hJ_a a]
    have hsub : (fun h : Hist K T => (T : ℝ) * (1 / 2 + Δ) - seqTotalMean C (νa a).μ (histActions h)) =
        fun h => Δ * ((T : ℝ) - (armCountTotal (histActions h) a : ℝ)) := by
      funext h
      rw [hseq_mean_a a (histActions h)]
      ring
    have hint_cnt : Integrable (fun h : Hist K T => (armCountTotal (histActions h) a : ℝ))
        (trajMeasure C π (νa a)) := by
      have hm : Measurable (fun h : Hist K T => (armCountTotal (histActions h) a : ℝ)) :=
        (measurable_of_countable (fun seq : Fin T → Fin K => (armCountTotal seq a : ℝ))).comp
          measurable_histActions
      refine Integrable.of_bound hm.aestronglyMeasurable (T : ℝ) (Filter.Eventually.of_forall (fun h => ?_))
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact harm_le_T (histActions h) a
    rw [hsub, integral_const_mul, integral_sub (integrable_const _) hint_cnt, integral_const]
    simp [Measure.real]
  have hsq_a : ∀ (a : Fin K) (h : Hist K T),
      sqDiffSum C ν₀.μ (νa a).μ T le_rfl h = Δ ^ 2 * (armCountTotal (histActions h) a : ℝ) := by
    intro a h
    unfold sqDiffSum armCountTotal
    have hterm : ∀ s : Fin T,
        ((νa a).μ (histAction h s) ⟨seqBlockCountBefore C (histActions h) s,
            lt_of_lt_of_le (seqBlockCountBefore_lt C (histActions h) s) le_rfl⟩ -
          ν₀.μ (histAction h s) ⟨seqBlockCountBefore C (histActions h) s,
            lt_of_lt_of_le (seqBlockCountBefore_lt C (histActions h) s) le_rfl⟩) ^ 2 =
        if histActions h s = a then Δ ^ 2 else 0 := by
      intro s
      change ((if histActions h s = a then 1 / 2 + Δ else 1 / 2) - 1 / 2) ^ 2 =
        if histActions h s = a then Δ ^ 2 else 0
      split_ifs <;> ring
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hpinsker_a : ∀ a : Fin K,
      ∫ h : Hist K T, (armCountTotal (histActions h) a : ℝ) ∂(trajMeasure C π (νa a)) -
      ∫ h : Hist K T, (armCountTotal (histActions h) a : ℝ) ∂(trajMeasure C π ν₀) ≤
        (Δ * (T : ℝ) / 2) * Real.sqrt (∫ h : Hist K T, (armCountTotal (histActions h) a : ℝ)
          ∂(trajMeasure C π ν₀)) := by
    intro a
    let Y : Hist K T → ℝ := fun h => (armCountTotal (histActions h) a : ℝ) / (T : ℝ)
    have hY_meas : Measurable Y :=
      ((measurable_of_countable (fun seq : Fin T → Fin K => (armCountTotal seq a : ℝ))).comp
        measurable_histActions).div_const _
    have hY_Icc : ∀ h, Y h ∈ Set.Icc (0 : ℝ) 1 := by
      intro h
      refine ⟨div_nonneg (Nat.cast_nonneg _) hTr.le, (div_le_one hTr).mpr ?_⟩
      exact harm_le_T (histActions h) a
    have hp := pinsker_gaussian_traj C π ν₀ (νa a) (fun _ _ => rfl) (fun _ _ => rfl) hY_meas hY_Icc
    have h1 : ∫ h, Y h ∂(trajMeasure C π (νa a)) =
        (∫ h, (armCountTotal (histActions h) a : ℝ) ∂(trajMeasure C π (νa a))) / (T : ℝ) :=
      integral_div (T : ℝ) _
    have h0 : ∫ h, Y h ∂(trajMeasure C π ν₀) =
        (∫ h, (armCountTotal (histActions h) a : ℝ) ∂(trajMeasure C π ν₀)) / (T : ℝ) :=
      integral_div (T : ℝ) _
    rw [h1, h0] at hp
    simp_rw [hsq_a a] at hp
    rw [integral_const_mul] at hp
    have hsqrt_eq : Real.sqrt ((1 / 4) * (Δ ^ 2 * ∫ h, (armCountTotal (histActions h) a : ℝ)
        ∂(trajMeasure C π ν₀))) =
        (Δ / 2) * Real.sqrt (∫ h, (armCountTotal (histActions h) a : ℝ) ∂(trajMeasure C π ν₀)) := by
      rw [show (1 / 4) * (Δ ^ 2 * ∫ h, (armCountTotal (histActions h) a : ℝ) ∂(trajMeasure C π ν₀)) =
          (Δ / 2) ^ 2 * ∫ h, (armCountTotal (histActions h) a : ℝ) ∂(trajMeasure C π ν₀) by ring]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    rw [hsqrt_eq] at hp
    have hmul := mul_le_mul_of_nonneg_right hp hTr.le
    rw [sub_mul, div_mul_cancel₀ _ hTr.ne', div_mul_cancel₀ _ hTr.ne'] at hmul
    linarith
  have hsum_N0 : ∑ a : Fin K, ∫ h : Hist K T, (armCountTotal (histActions h) a : ℝ)
      ∂(trajMeasure C π ν₀) = (T : ℝ) := by
    have hint_a : ∀ a : Fin K, Integrable (fun h : Hist K T => (armCountTotal (histActions h) a : ℝ))
        (trajMeasure C π ν₀) := by
      intro a
      have hm : Measurable (fun h : Hist K T => (armCountTotal (histActions h) a : ℝ)) :=
        (measurable_of_countable (fun seq : Fin T → Fin K => (armCountTotal seq a : ℝ))).comp
          measurable_histActions
      refine Integrable.of_bound hm.aestronglyMeasurable (T : ℝ) (Filter.Eventually.of_forall (fun h => ?_))
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact harm_le_T (histActions h) a
    rw [← integral_finset_sum _ (fun a _ => hint_a a)]
    have hpt : (fun h : Hist K T => ∑ a : Fin K, (armCountTotal (histActions h) a : ℝ)) =
        fun _ => (T : ℝ) := by
      funext h
      exact_mod_cast sum_armCountTotal (histActions h)
    rw [hpt, integral_const]
    simp [Measure.real]
  have hcs_N0 : ∑ a : Fin K, Real.sqrt (∫ h : Hist K T, (armCountTotal (histActions h) a : ℝ)
      ∂(trajMeasure C π ν₀)) ≤ Real.sqrt ((K : ℝ) * (T : ℝ)) := by
    calc ∑ a : Fin K, Real.sqrt (∫ h, (armCountTotal (histActions h) a : ℝ) ∂(trajMeasure C π ν₀))
        ≤ Real.sqrt (((Finset.univ : Finset (Fin K)).card : ℝ) *
            ∑ a : Fin K, ∫ h, (armCountTotal (histActions h) a : ℝ) ∂(trajMeasure C π ν₀)) :=
          sum_sqrt_le_sqrt_mul_sum Finset.univ _ (fun a _ =>
            integral_nonneg (fun _ => Nat.cast_nonneg _))
      _ = Real.sqrt ((K : ℝ) * (T : ℝ)) := by
          rw [Finset.card_univ, Fintype.card_fin, hsum_N0]
  have hsum_Na : ∑ a : Fin K, ∫ h : Hist K T, (armCountTotal (histActions h) a : ℝ)
      ∂(trajMeasure C π (νa a)) ≤ (T : ℝ) + (Δ * (T : ℝ) / 2) * Real.sqrt ((K : ℝ) * (T : ℝ)) := by
    calc ∑ a : Fin K, ∫ h, (armCountTotal (histActions h) a : ℝ) ∂(trajMeasure C π (νa a))
        ≤ ∑ a : Fin K, ((∫ h, (armCountTotal (histActions h) a : ℝ) ∂(trajMeasure C π ν₀)) +
            (Δ * (T : ℝ) / 2) * Real.sqrt (∫ h, (armCountTotal (histActions h) a : ℝ)
              ∂(trajMeasure C π ν₀))) :=
          Finset.sum_le_sum (fun a _ => by linarith [hpinsker_a a])
      _ = (T : ℝ) + (Δ * (T : ℝ) / 2) *
            ∑ a : Fin K, Real.sqrt (∫ h, (armCountTotal (histActions h) a : ℝ)
              ∂(trajMeasure C π ν₀)) := by
          rw [Finset.sum_add_distrib, hsum_N0, ← Finset.mul_sum]
      _ ≤ (T : ℝ) + (Δ * (T : ℝ) / 2) * Real.sqrt ((K : ℝ) * (T : ℝ)) := by gcongr
  have havg_Na : (∑ a : Fin K, ∫ h : Hist K T, (armCountTotal (histActions h) a : ℝ)
      ∂(trajMeasure C π (νa a))) / (K : ℝ) ≤ (7 / 12 : ℝ) * (T : ℝ) := by
    have hΔKT : (Δ * (T : ℝ) / 2) * Real.sqrt ((K : ℝ) * (T : ℝ)) / (K : ℝ) = (1 / 4 : ℝ) * (T : ℝ) := by
      dsimp only [Δ]
      rw [Real.sqrt_div hKr.le, Real.sqrt_mul hKr.le]
      have hsqK : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt hKr.le
      have hsqT : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hTr.le
      have hK_ne : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hKr).ne'
      have hT_ne : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hTr).ne'
      field_simp [hK_ne, hT_ne, hKr.ne']
      nlinarith [hsqK, hsqT]
    have h1K : (T : ℝ) / (K : ℝ) ≤ (1 / 3 : ℝ) * (T : ℝ) := by
      have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      rw [div_le_iff₀ hKr]
      nlinarith
    calc (∑ a : Fin K, ∫ h, (armCountTotal (histActions h) a : ℝ) ∂(trajMeasure C π (νa a))) / (K : ℝ)
        ≤ ((T : ℝ) + (Δ * (T : ℝ) / 2) * Real.sqrt ((K : ℝ) * (T : ℝ))) / (K : ℝ) :=
          div_le_div_of_nonneg_right hsum_Na hKr.le
      _ = (T : ℝ) / (K : ℝ) + (Δ * (T : ℝ) / 2) * Real.sqrt ((K : ℝ) * (T : ℝ)) / (K : ℝ) :=
          add_div _ _ _
      _ = (T : ℝ) / (K : ℝ) + (1 / 4 : ℝ) * (T : ℝ) := by rw [hΔKT]
      _ ≤ (1 / 3 : ℝ) * (T : ℝ) + (1 / 4 : ℝ) * (T : ℝ) := by linarith
      _ = (7 / 12 : ℝ) * (T : ℝ) := by ring
  have havg_reg :
      (∑ a : Fin K, regret C π (νa a)) / (Fintype.card (Fin K) : ℝ) =
        Δ * ((T : ℝ) - (∑ a : Fin K, ∫ h, (armCountTotal (histActions h) a : ℝ)
          ∂(trajMeasure C π (νa a))) / (K : ℝ)) := by
    simp_rw [hreg_a]
    rw [Fintype.card_fin, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hKr.ne']
  rw [havg_reg]
  have hprod_ΔT : Δ * ((5 / 12 : ℝ) * (T : ℝ)) = (5 / 24 : ℝ) * Real.sqrt ((K : ℝ) * (T : ℝ)) := by
    dsimp only [Δ]
    rw [Real.sqrt_div hKr.le, Real.sqrt_mul hKr.le]
    have hsqT : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hTr.le
    have hT_ne : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hTr).ne'
    field_simp [hT_ne]
    nlinarith [hsqT]
  rw [← hprod_ΔT]
  exact mul_le_mul_of_nonneg_left (by linarith) hΔ_pos.le

end

noncomputable section

-- Section 18: Dyadic block bucketing (Lemma 6, part 1).

lemma lemma_dyadic_bucket {K : ℕ} (hK : 3 ≤ K) (C : BlockPartition K) :
    ∃ (m_star k_star : ℕ) (blkEmb : Fin m_star ↪ Fin C.M)
      (armEmb : Fin m_star → Fin k_star ↪ Fin K),
      1 ≤ m_star ∧ 2 ≤ k_star ∧
      (∀ u r, C.block (armEmb u r) = blkEmb u) ∧
      m_star * k_star ≤ C.K_ns ∧
      (C.K_ns : ℝ) < 2 * (Real.log (K : ℝ) / Real.log 2) * ((m_star : ℝ) * (k_star : ℝ)) := by
  let D : ℕ := Nat.log 2 K
  have hD1 : 1 ≤ D := by
    have h2K : 2 ≤ K := by omega
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using h2K)
  have hpow_le : 2 ^ D ≤ K := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : K < 2 ^ (D + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
  let bucket : ℕ → Finset (Fin C.M) := fun d =>
    C.nonsingBlocks.filter (fun j => 2 ^ d ≤ C.blockSize j ∧ C.blockSize j < 2 ^ (d + 1))
  have hpart : C.nonsingBlocks = (Finset.Icc 1 D).biUnion bucket := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_Icc, bucket, Finset.mem_filter]
    constructor
    · intro hj
      have hj2 : 2 ≤ C.blockSize j := (Finset.mem_filter.mp hj).2
      have hjK : C.blockSize j ≤ K := by
        calc C.blockSize j ≤ ∑ j' : Fin C.M, C.blockSize j' :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          _ = K := C.sum_blockSize
      let d := Nat.log 2 (C.blockSize j)
      have hd1 : 1 ≤ d := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hj2)
      have hdD : d ≤ D := Nat.log_mono_right hjK
      have hlo : 2 ^ d ≤ C.blockSize j := Nat.pow_log_le_self 2 (by omega)
      have hhi : C.blockSize j < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
      exact ⟨d, ⟨hd1, hdD⟩, hj, hlo, hhi⟩
    · rintro ⟨_, _, hj, _, _⟩; exact hj
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 D)) bucket := by
    intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [bucket, Finset.mem_filter] at hj₁ hj₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (d₁ + 1) ≤ 2 ^ d₂ := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have hpow : 2 ^ (d₂ + 1) ≤ 2 ^ d₁ := Nat.pow_le_pow_right (by decide) hgt
      omega
  have hsum_Kns : ∑ d ∈ Finset.Icc 1 D, ∑ j ∈ bucket d, C.blockSize j = C.K_ns := by
    unfold BlockPartition.K_ns
    rw [hpart, Finset.sum_biUnion hdisj]
  have hIcc_ne : (Finset.Icc 1 D).Nonempty := Finset.nonempty_Icc.mpr hD1
  obtain ⟨d_star, hd_mem, hd_max⟩ :=
    Finset.exists_max_image (Finset.Icc 1 D) (fun d => ∑ j ∈ bucket d, C.blockSize j) hIcc_ne
  have hd1 : 1 ≤ d_star := (Finset.mem_Icc.mp hd_mem).1
  let S_act : Finset (Fin C.M) := bucket d_star
  let m_star : ℕ := S_act.card
  let k_star : ℕ := 2 ^ d_star
  have hk2 : 2 ≤ k_star := by
    have : 2 ^ 1 ≤ 2 ^ d_star := Nat.pow_le_pow_right (by decide) hd1
    simpa [k_star] using this
  have hKns_le_D : C.K_ns ≤ D * ∑ j ∈ S_act, C.blockSize j := by
    rw [← hsum_Kns]
    calc ∑ d ∈ Finset.Icc 1 D, ∑ j ∈ bucket d, C.blockSize j
        ≤ ∑ _d ∈ Finset.Icc 1 D, ∑ j ∈ S_act, C.blockSize j :=
          Finset.sum_le_sum (fun d hd => hd_max d hd)
      _ = D * ∑ j ∈ S_act, C.blockSize j := by
          simp [Finset.sum_const, Nat.card_Icc]
  have hS_ne : S_act.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : ∑ j ∈ S_act, C.blockSize j = 0 := by simp [hne]
    have h2 := C.two_le_K_ns
    rw [h0, mul_zero] at hKns_le_D
    omega
  have hm1 : 1 ≤ m_star := Finset.card_pos.mpr hS_ne
  have hS_lo : m_star * k_star ≤ ∑ j ∈ S_act, C.blockSize j := by
    calc m_star * k_star = ∑ _j ∈ S_act, k_star := by simp [m_star]
      _ ≤ ∑ j ∈ S_act, C.blockSize j :=
          Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2.1)
  have hS_hi : ∑ j ∈ S_act, C.blockSize j < 2 * m_star * k_star := by
    have hlt_each : ∀ j ∈ S_act, C.blockSize j < 2 * k_star := by
      intro j hj
      have h := (Finset.mem_filter.mp hj).2.2
      rw [pow_succ, mul_comm] at h
      exact h
    calc ∑ j ∈ S_act, C.blockSize j
        < ∑ _j ∈ S_act, (2 * k_star) := Finset.sum_lt_sum_of_nonempty hS_ne hlt_each
      _ = 2 * m_star * k_star := by simp [m_star]; ring
  have hmk_le_Kns : m_star * k_star ≤ C.K_ns := by
    refine le_trans hS_lo ?_
    unfold BlockPartition.K_ns
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hD_le_log2 : (D : ℝ) ≤ Real.log (K : ℝ) / Real.log 2 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hlog2_pos]
    have h1 : Real.log ((2 : ℝ) ^ D) ≤ Real.log (K : ℝ) := by
      refine Real.log_le_log (by positivity) ?_
      exact_mod_cast hpow_le
    rwa [Real.log_pow] at h1
  have hKns_lt : (C.K_ns : ℝ) < 2 * (Real.log (K : ℝ) / Real.log 2) * ((m_star : ℝ) * (k_star : ℝ)) := by
    have h1 : (C.K_ns : ℝ) < (D : ℝ) * (2 * (m_star : ℝ) * (k_star : ℝ)) := by
      have hnat : C.K_ns < D * (2 * m_star * k_star) :=
        lt_of_le_of_lt hKns_le_D (Nat.mul_lt_mul_of_pos_left hS_hi (by omega))
      exact_mod_cast hnat
    have h2 : (D : ℝ) * (2 * (m_star : ℝ) * (k_star : ℝ)) ≤
        (Real.log (K : ℝ) / Real.log 2) * (2 * (m_star : ℝ) * (k_star : ℝ)) :=
      mul_le_mul_of_nonneg_right hD_le_log2 (by positivity)
    linarith
  let eBlk : S_act ≃ Fin m_star := S_act.equivFin
  let blkEmb : Fin m_star ↪ Fin C.M :=
    ⟨fun u => (eBlk.symm u).1, fun u₁ u₂ hEq => eBlk.symm.injective (Subtype.ext hEq)⟩
  have hblk_mem : ∀ u : Fin m_star, blkEmb u ∈ S_act := fun u => (eBlk.symm u).2
  have hblk_sz : ∀ u : Fin m_star, k_star ≤ C.blockSize (blkEmb u) :=
    fun u => (Finset.mem_filter.mp (hblk_mem u)).2.1
  let armEmb : Fin m_star → Fin k_star ↪ Fin K := fun u =>
    let eArm : C.blockArms (blkEmb u) ≃ Fin (C.blockSize (blkEmb u)) :=
      (C.blockArms (blkEmb u)).equivFin
    ⟨fun r => (eArm.symm (Fin.castLE (hblk_sz u) r)).1,
      fun r₁ r₂ hEq => by
        have h1 : Fin.castLE (hblk_sz u) r₁ = Fin.castLE (hblk_sz u) r₂ :=
          eArm.symm.injective (Subtype.ext hEq)
        ext; simpa using congrArg Fin.val h1⟩
  have harm_blk : ∀ u r, C.block (armEmb u r) = blkEmb u := by
    intro u r
    let eArm : C.blockArms (blkEmb u) ≃ Fin (C.blockSize (blkEmb u)) :=
      (C.blockArms (blkEmb u)).equivFin
    exact (C.mem_blockArms).mp (eArm.symm (Fin.castLE (hblk_sz u) r)).2
  exact ⟨m_star, k_star, blkEmb, armEmb, hm1, hk2, harm_blk, hmk_le_Kns, hKns_lt⟩

-- Section 19: Floor parameter inequalities for Lemma 6.

lemma lemma_nonstat_params_part1 {T m_star k_star : ℕ} {v : ℝ}
    (hm1 : 1 ≤ m_star) (hk2 : 2 ≤ k_star) (hv1 : v ≤ 1)
    (hv_ge : 4 * Real.sqrt ((m_star : ℝ) * (k_star : ℝ) / (T : ℝ)) ≤ v) (hTpos : 0 < T) :
    let T_blk : ℕ := T / m_star
    let x : ℝ := ((T_blk : ℝ) * Real.sqrt (k_star : ℝ) / v) ^ ((2 : ℝ) / 3)
    let L : ℕ := Nat.floor x
    let B : ℕ := T_blk / L
    0 < v ∧ 1 ≤ T_blk ∧ m_star * T_blk ≤ T ∧ 2 ≤ L ∧ 2 ≤ B ∧
    (L : ℝ) ≤ x ∧ x / 2 ≤ (L : ℝ) ∧ m_star * B * L ≤ T ∧
    (T : ℝ) / 4 ≤ (m_star : ℝ) * (B : ℝ) * (L : ℝ) := by
  intro T_blk x L B
  have hm_pos : (0 : ℝ) < (m_star : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k_star : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTr : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hTpos
  have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv_ge
  have h16mk_le_T : 16 * m_star * k_star ≤ T := by
    have hsq : (4 * Real.sqrt ((m_star : ℝ) * (k_star : ℝ) / (T : ℝ))) ^ 2 ≤ 1 ^ 2 := by
      have h1 : 4 * Real.sqrt ((m_star : ℝ) * (k_star : ℝ) / (T : ℝ)) ≤ 1 := le_trans hv_ge hv1
      have hnn : 0 ≤ 4 * Real.sqrt ((m_star : ℝ) * (k_star : ℝ) / (T : ℝ)) := by positivity
      nlinarith
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hreal : 16 * (m_star : ℝ) * (k_star : ℝ) ≤ (T : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hsq hTr.le
      rw [mul_div_assoc', div_mul_cancel₀ _ hTr.ne'] at hmul
      linarith
    exact_mod_cast hreal
  have hTblk_ge : 16 * k_star ≤ T_blk := by
    dsimp only [T_blk]
    rw [Nat.le_div_iff_mul_le (by omega : 0 < m_star)]
    linarith
  have hTblk_pos : (0 : ℝ) < (T_blk : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmTblk_le : m_star * T_blk ≤ T := Nat.mul_div_le T m_star
  have hT_le_2mTblk : (T : ℝ) ≤ 2 * (m_star : ℝ) * (T_blk : ℝ) := by
    have hnat : T ≤ 2 * m_star * T_blk := by
      have hlt : T < m_star * (T_blk + 1) := by
        dsimp only [T_blk]
        have := Nat.lt_div_mul_add (a := T) (by omega : 0 < m_star)
        linarith [Nat.mul_comm (T / m_star) m_star]
      have h1 : 1 ≤ T_blk := by omega
      nlinarith
    exact_mod_cast hnat
  have hx_ge_k : (k_star : ℝ) ≤ x := by
    have h1 : (k_star : ℝ) ^ ((3 : ℝ) / 2) ≤ (T_blk : ℝ) * Real.sqrt (k_star : ℝ) / v := by
      have hk32 : (k_star : ℝ) ^ ((3 : ℝ) / 2) = (k_star : ℝ) * Real.sqrt (k_star : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        conv_rhs => arg 1; rw [← Real.rpow_one (k_star : ℝ)]
        rw [← Real.rpow_add hk_pos]
        norm_num
      rw [hk32]
      have h1' : (k_star : ℝ) * Real.sqrt (k_star : ℝ) ≤ (T_blk : ℝ) * Real.sqrt (k_star : ℝ) := by
        have hkT : (k_star : ℝ) ≤ (T_blk : ℝ) := by exact_mod_cast (by omega : k_star ≤ T_blk)
        exact mul_le_mul_of_nonneg_right hkT (Real.sqrt_nonneg _)
      exact le_trans h1' (le_div_self (by positivity) hv_pos hv1)
    have h2 : ((k_star : ℝ) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) ≤ x :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    rw [← Real.rpow_mul hk_pos.le] at h2
    norm_num at h2
    exact h2
  have hx_ge2 : (2 : ℝ) ≤ x := le_trans (by exact_mod_cast hk2) hx_ge_k
  have hL_ge2 : 2 ≤ L := Nat.le_floor hx_ge2
  have hL_le_x : (L : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_half_le_L : x / 2 ≤ (L : ℝ) := by
    have hlt := Nat.lt_floor_add_one x
    linarith
  have hx_le_half_Tblk : x ≤ (T_blk : ℝ) / 2 := by
    have hv_Tblk : 2 * Real.sqrt 2 * Real.sqrt ((k_star : ℝ) / (T_blk : ℝ)) ≤ v := by
      have hrad : (k_star : ℝ) / (T_blk : ℝ) ≤ 2 * ((m_star : ℝ) * (k_star : ℝ) / (T : ℝ)) := by
        rw [mul_div_assoc', div_le_div_iff₀ hTblk_pos hTr]
        nlinarith [hT_le_2mTblk]
      have hsq : Real.sqrt ((k_star : ℝ) / (T_blk : ℝ)) ≤
          Real.sqrt 2 * Real.sqrt ((m_star : ℝ) * (k_star : ℝ) / (T : ℝ)) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt hrad
      have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * Real.sqrt 2 by positivity)
      have hsq2 : 2 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt ((m_star : ℝ) * (k_star : ℝ) / (T : ℝ))) =
          4 * Real.sqrt ((m_star : ℝ) * (k_star : ℝ) / (T : ℝ)) := by
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        nlinarith
      linarith
    have harg_le : (T_blk : ℝ) * Real.sqrt (k_star : ℝ) / v ≤
        (T_blk : ℝ) ^ ((3 : ℝ) / 2) / (2 * Real.sqrt 2) := by
      have hdiv1 : (T_blk : ℝ) * Real.sqrt (k_star : ℝ) / v ≤
          (T_blk : ℝ) * Real.sqrt (k_star : ℝ) /
            (2 * Real.sqrt 2 * Real.sqrt ((k_star : ℝ) / (T_blk : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hv_Tblk
      refine le_trans hdiv1 (le_of_eq ?_)
      rw [Real.sqrt_div hk_pos.le]
      have hk_ne : Real.sqrt (k_star : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
      have hT32 : (T_blk : ℝ) ^ ((3 : ℝ) / 2) = (T_blk : ℝ) * Real.sqrt (T_blk : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        conv_rhs => arg 1; rw [← Real.rpow_one (T_blk : ℝ)]
        rw [← Real.rpow_add hTblk_pos]
        norm_num
      rw [hT32]
      field_simp [hk_ne]
    have hx_le : x ≤ ((T_blk : ℝ) ^ ((3 : ℝ) / 2) / (2 * Real.sqrt 2)) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) harg_le (by norm_num)
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hTblk_pos.le] at hx_le
    norm_num at hx_le
    have h2sq2_pow : (2 * Real.sqrt 2) ^ ((2 : ℝ) / 3) = 2 := by
      have h232 : 2 * Real.sqrt 2 = (2 : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow]
        conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
      rw [h232, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rwa [h2sq2_pow] at hx_le
  have h2L_le_Tblk : 2 * L ≤ T_blk := by
    have hreal : (2 * L : ℝ) ≤ (T_blk : ℝ) := by linarith
    exact_mod_cast hreal
  have hB_ge2 : 2 ≤ B := by
    dsimp only [B]
    rw [Nat.le_div_iff_mul_le (by omega : 0 < L)]
    exact h2L_le_Tblk
  have hmBL_le_T : m_star * B * L ≤ T := by
    calc m_star * B * L = m_star * (B * L) := by ring
      _ ≤ m_star * T_blk := Nat.mul_le_mul_left m_star (Nat.div_mul_le_self T_blk L)
      _ ≤ T := hmTblk_le
  have hTblk_le_2BL : (T_blk : ℝ) ≤ 2 * (B : ℝ) * (L : ℝ) := by
    have hnat : T_blk ≤ 2 * B * L := by
      have hlt : T_blk < (B + 1) * L := by
        dsimp only [B]
        have := Nat.lt_div_mul_add (a := T_blk) (by omega : 0 < L)
        linarith
      have h1 : 1 ≤ B := by omega
      nlinarith
    exact_mod_cast hnat
  have hmBL_ge : (T : ℝ) / 4 ≤ (m_star : ℝ) * (B : ℝ) * (L : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hTblk_le_2BL hm_pos.le
    linarith
  exact ⟨hv_pos, by omega, hmTblk_le, hL_ge2, hB_ge2, hL_le_x, hx_half_le_L, hmBL_le_T, hmBL_ge⟩

lemma lemma_nonstat_params_part2 {T m_star k_star T_blk L B : ℕ} {v x Δ : ℝ}
    (hTpos : 0 < T) (hm1 : 1 ≤ m_star) (hk2 : 2 ≤ k_star) (hTblk1 : 1 ≤ T_blk)
    (hL2 : 2 ≤ L) (hB2 : 2 ≤ B) (hv_pos : 0 < v)
    (hx_eq : x = ((T_blk : ℝ) * Real.sqrt (k_star : ℝ) / v) ^ ((2 : ℝ) / 3))
    (hL_le_x : (L : ℝ) ≤ x) (hx_half_le_L : x / 2 ≤ (L : ℝ))
    (hmTblk_le : m_star * T_blk ≤ T) (hBL_le_Tblk : B * L ≤ T_blk)
    (hmBL_ge : (T : ℝ) / 4 ≤ (m_star : ℝ) * (B : ℝ) * (L : ℝ))
    (hΔ_eq : Δ = (1 / 6) * Real.sqrt ((k_star : ℝ) / (L : ℝ))) :
    0 < Δ ∧ 2 * (B : ℝ) * Δ < v ∧ ((B + 1 : ℕ) : ℝ) * Δ < v ∧
    (5 / 288 : ℝ) * ((m_star : ℝ) * (k_star : ℝ) * v) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) ≤
      (5 / 12 : ℝ) * Δ * ((m_star : ℝ) * (B : ℝ) * (L : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m_star : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k_star : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTr : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hTpos
  have hTblk_pos : (0 : ℝ) < (T_blk : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; positivity
  have hx_pos : 0 < x := by rw [hx_eq]; positivity
  have h2BΔ_lt_v : 2 * (B : ℝ) * Δ < v := by
    have hB_le : (B : ℝ) ≤ (T_blk : ℝ) / (L : ℝ) := by
      rw [le_div_iff₀ hL_pos]; exact_mod_cast hBL_le_Tblk
    have hL32 : (L : ℝ) ^ ((3 : ℝ) / 2) = (L : ℝ) * Real.sqrt (L : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      conv_rhs => arg 1; rw [← Real.rpow_one (L : ℝ)]
      rw [← Real.rpow_add hL_pos]
      norm_num
    have hL32_ge : (T_blk : ℝ) * Real.sqrt (k_star : ℝ) / (v * (2 * Real.sqrt 2)) ≤
        (L : ℝ) ^ ((3 : ℝ) / 2) := by
      have h1 : (x / 2) ^ ((3 : ℝ) / 2) ≤ (L : ℝ) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) hx_half_le_L (by norm_num)
      refine le_trans (le_of_eq ?_) h1
      rw [Real.div_rpow hx_pos.le (by norm_num)]
      have hx32 : x ^ ((3 : ℝ) / 2) = (T_blk : ℝ) * Real.sqrt (k_star : ℝ) / v := by
        rw [hx_eq, ← Real.rpow_mul (by positivity)]
        norm_num
      have h232 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
        rw [Real.sqrt_eq_rpow]
        conv_rhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
      rw [hx32, h232, div_div]
    have hstep1 : 2 * (B : ℝ) * Δ ≤
        (T_blk : ℝ) * Real.sqrt (k_star : ℝ) / (3 * (L : ℝ) ^ ((3 : ℝ) / 2)) := by
      rw [hΔ_eq, Real.sqrt_div hk_pos.le, hL32]
      have hfac_nn : 0 ≤ 2 * ((1 / 6 : ℝ) * (Real.sqrt (k_star : ℝ) / Real.sqrt (L : ℝ))) := by
        positivity
      have h1 := mul_le_mul_of_nonneg_right hB_le hfac_nn
      have hlhs : 2 * (B : ℝ) * ((1 / 6 : ℝ) * (Real.sqrt (k_star : ℝ) / Real.sqrt (L : ℝ))) =
          (B : ℝ) * (2 * ((1 / 6 : ℝ) * (Real.sqrt (k_star : ℝ) / Real.sqrt (L : ℝ)))) := by ring
      rw [hlhs]
      refine le_trans h1 (le_of_eq ?_)
      have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
      have hsqL_ne : Real.sqrt (L : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
      field_simp [hL_ne, hsqL_ne]
      ring
    have hstep2 : (T_blk : ℝ) * Real.sqrt (k_star : ℝ) / (3 * (L : ℝ) ^ ((3 : ℝ) / 2)) ≤
        (2 * Real.sqrt 2 / 3) * v := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hL32_ge
        (show 0 ≤ 3 * ((2 * Real.sqrt 2 / 3) * v) by positivity)
      refine le_trans (le_of_eq ?_) (le_trans hmul (le_of_eq (by ring)))
      have h2_ne : 2 * Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hv_pos.ne', h2_ne]
    have h2sq2 : 2 * Real.sqrt 2 < 3 := by
      have hsq : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hstep3 : (2 * Real.sqrt 2 / 3) * v < v := by nlinarith
    exact lt_of_le_of_lt (le_trans hstep1 hstep2) hstep3
  have hB1Δ_lt_v : ((B + 1 : ℕ) : ℝ) * Δ < v := by
    have hB_le : ((B + 1 : ℕ) : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast (by omega : B + 1 ≤ 2 * B)
    have : ((B + 1 : ℕ) : ℝ) * Δ ≤ 2 * (B : ℝ) * Δ := mul_le_mul_of_nonneg_right hB_le hΔ_pos.le
    linarith
  have hΔ_ge : (1 / 6 : ℝ) * ((m_star : ℝ) * (k_star : ℝ) * v / (T : ℝ)) ^ ((1 : ℝ) / 3) ≤ Δ := by
    have h1 : (m_star : ℝ) * (k_star : ℝ) * v / (T : ℝ) ≤ (k_star : ℝ) * v / (T_blk : ℝ) := by
      rw [div_le_div_iff₀ hTr hTblk_pos]
      have hmT : (m_star : ℝ) * (T_blk : ℝ) ≤ (T : ℝ) := by exact_mod_cast hmTblk_le
      nlinarith [mul_pos hk_pos hv_pos]
    have h2 : ((m_star : ℝ) * (k_star : ℝ) * v / (T : ℝ)) ^ ((1 : ℝ) / 3) ≤
        ((k_star : ℝ) * v / (T_blk : ℝ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : ((k_star : ℝ) * v / (T_blk : ℝ)) ^ ((1 : ℝ) / 3) ≤ Real.sqrt ((k_star : ℝ) / (L : ℝ)) := by
      have hLx : (k_star : ℝ) / x ≤ (k_star : ℝ) / (L : ℝ) :=
        div_le_div_of_nonneg_left hk_pos.le hL_pos hL_le_x
      refine le_trans (le_of_eq ?_) (Real.sqrt_le_sqrt hLx)
      rw [Real.sqrt_eq_rpow, hx_eq, Real.div_rpow hk_pos.le (by positivity),
        ← Real.rpow_mul (by positivity)]
      norm_num
      rw [Real.div_rpow (by positivity) hv_pos.le, Real.mul_rpow hTblk_pos.le (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hk_pos.le]
      norm_num
      rw [Real.div_rpow (by positivity) hTblk_pos.le, Real.mul_rpow hk_pos.le hv_pos.le]
      have hk_split : (k_star : ℝ) ^ ((1 : ℝ) / 2) / (k_star : ℝ) ^ ((1 : ℝ) / 6) =
          (k_star : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [div_eq_iff (Real.rpow_pos_of_pos hk_pos _).ne', ← Real.rpow_add hk_pos]
        norm_num
      rw [div_div_eq_mul_div, ← hk_split]
      ring
    rw [hΔ_eq]
    linarith
  have hfinal_rate :
      (5 / 288 : ℝ) * ((m_star : ℝ) * (k_star : ℝ) * v) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) ≤
        (5 / 12 : ℝ) * Δ * ((m_star : ℝ) * (B : ℝ) * (L : ℝ)) := by
    have h1 : (5 / 12 : ℝ) * ((1 / 6 : ℝ) * ((m_star : ℝ) * (k_star : ℝ) * v / (T : ℝ)) ^ ((1 : ℝ) / 3)) *
        ((T : ℝ) / 4) ≤ (5 / 12 : ℝ) * Δ * ((m_star : ℝ) * (B : ℝ) * (L : ℝ)) := by
      gcongr
    refine le_trans (le_of_eq ?_) h1
    rw [Real.div_rpow (by positivity) hTr.le]
    have hT_split : (T : ℝ) / (T : ℝ) ^ ((1 : ℝ) / 3) = (T : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hTr _).ne', ← Real.rpow_add hTr]
      norm_num
    calc (5 / 288 : ℝ) * ((m_star : ℝ) * (k_star : ℝ) * v) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)
        = (5 / 288 : ℝ) * ((m_star : ℝ) * (k_star : ℝ) * v) ^ ((1 : ℝ) / 3) *
          ((T : ℝ) / (T : ℝ) ^ ((1 : ℝ) / 3)) := by rw [hT_split]
      _ = (5 / 12 : ℝ) * ((1 / 6 : ℝ) * (((m_star : ℝ) * (k_star : ℝ) * v) ^ ((1 : ℝ) / 3) /
          (T : ℝ) ^ ((1 : ℝ) / 3))) * ((T : ℝ) / 4) := by ring
  exact ⟨hΔ_pos, h2BΔ_lt_v, hB1Δ_lt_v, hfinal_rate⟩

-- Section 20: Nonstationary instance family and exact sample-path regret lower bound.

def nonstatMu {K m_star k_star B : ℕ} (T L : ℕ)
    (armEmb : Fin m_star → Fin k_star ↪ Fin K) (Δ : ℝ)
    (g : Fin m_star → Fin B → Option (Fin k_star)) (i : Fin K) (n : Fin T) : ℝ :=
  if h : ∃ (u : Fin m_star) (r : Fin k_star), armEmb u r = i then
    if hlt : n.val < B * L then
      let u := Classical.choose h
      let r := Classical.choose (Classical.choose_spec h)
      let b : Fin B := ⟨n.val / L, Nat.div_lt_of_lt_mul (by linarith)⟩
      if g u b = some r then 1 - (b.val : ℝ) * Δ else 1 - ((b.val + 1 : ℕ) : ℝ) * Δ
    else 1 - ((B + 1 : ℕ) : ℝ) * Δ
  else 0

lemma armEmb_unique {K m_star k_star : ℕ} (C : BlockPartition K)
    (blkEmb : Fin m_star ↪ Fin C.M) (armEmb : Fin m_star → Fin k_star ↪ Fin K)
    (harm_blk : ∀ u r, C.block (armEmb u r) = blkEmb u)
    {u₁ u₂ : Fin m_star} {r₁ r₂ : Fin k_star} (hEq : armEmb u₁ r₁ = armEmb u₂ r₂) :
    u₁ = u₂ ∧ r₁ = r₂ := by
  have hb : blkEmb u₁ = blkEmb u₂ := by rw [← harm_blk u₁ r₁, ← harm_blk u₂ r₂, hEq]
  have hu : u₁ = u₂ := blkEmb.injective hb
  subst hu
  exact ⟨rfl, (armEmb u₁).injective hEq⟩

lemma nonstatMu_active {K m_star k_star B : ℕ} (T L : ℕ) (C : BlockPartition K)
    (blkEmb : Fin m_star ↪ Fin C.M) (armEmb : Fin m_star → Fin k_star ↪ Fin K)
    (harm_blk : ∀ u r, C.block (armEmb u r) = blkEmb u)
    (Δ : ℝ) (g : Fin m_star → Fin B → Option (Fin k_star))
    (u : Fin m_star) (r : Fin k_star) (n : Fin T) :
    nonstatMu T L armEmb Δ g (armEmb u r) n =
      if hlt : n.val < B * L then
        if g u ⟨n.val / L, Nat.div_lt_of_lt_mul (by linarith)⟩ = some r
        then 1 - ((n.val / L : ℕ) : ℝ) * Δ
        else 1 - ((n.val / L + 1 : ℕ) : ℝ) * Δ
      else 1 - ((B + 1 : ℕ) : ℝ) * Δ := by
  unfold nonstatMu
  have hex : ∃ (u' : Fin m_star) (r' : Fin k_star), armEmb u' r' = armEmb u r := ⟨u, r, rfl⟩
  rw [dif_pos hex]
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  obtain ⟨hu, hr⟩ := armEmb_unique C blkEmb armEmb harm_blk hspec
  by_cases hlt : n.val < B * L
  · simp only [hlt, ↓reduceDIte]
    rw [hr, hu]
  · simp only [hlt, ↓reduceDIte]

lemma nonstatMu_inactive {K m_star k_star B : ℕ} (T L : ℕ)
    (armEmb : Fin m_star → Fin k_star ↪ Fin K) (Δ : ℝ)
    (g : Fin m_star → Fin B → Option (Fin k_star)) (i : Fin K)
    (hnot : ∀ (u : Fin m_star) (r : Fin k_star), armEmb u r ≠ i) (n : Fin T) :
    nonstatMu T L armEmb Δ g i n = 0 := by
  unfold nonstatMu
  have hnex : ¬ ∃ (u : Fin m_star) (r : Fin k_star), armEmb u r = i := by
    rintro ⟨u, r, hr⟩; exact hnot u r hr
  rw [dif_neg hnex]

lemma nonstatMu_admissible {K m_star k_star B : ℕ} (T L : ℕ) {v : ℝ}
    (C : BlockPartition K) (blkEmb : Fin m_star ↪ Fin C.M)
    (armEmb : Fin m_star → Fin k_star ↪ Fin K)
    (harm_blk : ∀ u r, C.block (armEmb u r) = blkEmb u)
    (hL : 1 ≤ L) (Δ : ℝ) (hΔ_pos : 0 < Δ)
    (h2BΔ : 2 * (B : ℝ) * Δ < v) (hB1Δ : ((B + 1 : ℕ) : ℝ) * Δ < v) (hv1 : v ≤ 1)
    (g : Fin m_star → Fin B → Option (Fin k_star)) :
    (∀ i n, nonstatMu T L armEmb Δ g i n ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ i, Antitone (nonstatMu T L armEmb Δ g i)) ∧
    variation (nonstatMu T L armEmb Δ g) ≤ v := by
  have hθ0_pos : 0 < 1 - ((B + 1 : ℕ) : ℝ) * Δ := by linarith
  have hmem : ∀ i n, nonstatMu T L armEmb Δ g i n ∈ Set.Icc (0 : ℝ) 1 := by
    intro i n
    by_cases hex : ∃ (u : Fin m_star) (r : Fin k_star), armEmb u r = i
    · rcases hex with ⟨u, r, rfl⟩
      rw [nonstatMu_active T L C blkEmb armEmb harm_blk]
      split_ifs with hlt hopt
      · have hb : ((n.val / L : ℕ) : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by
          have : n.val / L < B := Nat.div_lt_of_lt_mul (by linarith)
          exact_mod_cast (by omega : n.val / L ≤ B + 1)
        constructor <;> nlinarith
      · have hb : ((n.val / L + 1 : ℕ) : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by
          have : n.val / L < B := Nat.div_lt_of_lt_mul (by linarith)
          exact_mod_cast (by omega : n.val / L + 1 ≤ B + 1)
        constructor <;> nlinarith
      · constructor <;> nlinarith
    · rw [nonstatMu_inactive T L armEmb Δ g i (fun u r hEq => hex ⟨u, r, hEq⟩)]
      exact ⟨le_rfl, zero_le_one⟩
  have hant : ∀ i, Antitone (nonstatMu T L armEmb Δ g i) := by
    intro i n₁ n₂ hle
    by_cases hex : ∃ (u : Fin m_star) (r : Fin k_star), armEmb u r = i
    · rcases hex with ⟨u, r, rfl⟩
      rw [nonstatMu_active T L C blkEmb armEmb harm_blk, nonstatMu_active T L C blkEmb armEmb harm_blk]
      by_cases h2 : n₂.val < B * L
      · have h1 : n₁.val < B * L := lt_of_le_of_lt (Fin.le_def.mp hle) h2
        simp only [h1, h2, ↓reduceDIte]
        have hdiv : n₁.val / L ≤ n₂.val / L := Nat.div_le_div_right (Fin.le_def.mp hle)
        split_ifs with hopt2 hopt1
        · have : ((n₁.val / L : ℕ) : ℝ) ≤ ((n₂.val / L : ℕ) : ℝ) := by exact_mod_cast hdiv
          nlinarith
        · have hne : n₁.val / L ≠ n₂.val / L := by
            intro hEq
            have hfin : (⟨n₁.val / L, Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin B) =
                ⟨n₂.val / L, Nat.div_lt_of_lt_mul (by linarith)⟩ := Fin.ext hEq
            rw [hfin] at hopt1
            exact hopt1 hopt2
          have : ((n₁.val / L + 1 : ℕ) : ℝ) ≤ ((n₂.val / L : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n₁.val / L + 1 ≤ n₂.val / L)
          nlinarith
        · have : ((n₁.val / L : ℕ) : ℝ) ≤ ((n₂.val / L + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n₁.val / L ≤ n₂.val / L + 1)
          nlinarith
        · have : ((n₁.val / L + 1 : ℕ) : ℝ) ≤ ((n₂.val / L + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n₁.val / L + 1 ≤ n₂.val / L + 1)
          nlinarith
      · by_cases h1 : n₁.val < B * L
        · simp only [h1, h2, ↓reduceDIte]
          have hb : n₁.val / L < B := Nat.div_lt_of_lt_mul (by linarith)
          split_ifs
          · have : ((n₁.val / L : ℕ) : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : n₁.val / L ≤ B + 1)
            nlinarith
          · have : ((n₁.val / L + 1 : ℕ) : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : n₁.val / L + 1 ≤ B + 1)
            nlinarith
        · simp only [h1, h2, ↓reduceDIte]
          exact le_rfl
    · rw [nonstatMu_inactive T L armEmb Δ g i (fun u r hEq => hex ⟨u, r, hEq⟩),
          nonstatMu_inactive T L armEmb Δ g i (fun u r hEq => hex ⟨u, r, hEq⟩)]
  have hvar : variation (nonstatMu T L armEmb Δ g) ≤ v := by
    let drops : Finset ℕ := (Finset.univ : Finset (Fin B)).image (fun b : Fin B => (b.val + 1) * L - 1)
    have hzero_outside : ∀ n ∈ Finset.range (T - 1), n ∉ drops → maxDrop (nonstatMu T L armEmb Δ g) n = 0 := by
      intro n _ hn_not
      apply le_antisymm _ (maxDrop_nonneg _ n)
      refine maxDrop_le _ le_rfl (fun h i => ?_)
      by_cases hex : ∃ (u : Fin m_star) (r : Fin k_star), armEmb u r = i
      · rcases hex with ⟨u, r, rfl⟩
        rw [nonstatMu_active T L C blkEmb armEmb harm_blk, nonstatMu_active T L C blkEmb armEmb harm_blk]
        by_cases hlt : n < B * L
        · have hb_lt : n / L < B := Nat.div_lt_of_lt_mul (by linarith)
          have hnot_bd : n ≠ (n / L + 1) * L - 1 := by
            intro hEq
            exact hn_not (Finset.mem_image.mpr ⟨⟨n / L, hb_lt⟩, Finset.mem_univ _, hEq.symm⟩)
          have hmod_lt : n % L + 1 < L := by
            have hdm := Nat.div_add_mod n L
            have hm := Nat.mod_lt n (by omega : 0 < L)
            have : (n / L + 1) * L = L * (n / L) + L := by ring
            omega
          have h1_lt : n + 1 < B * L := by
            have hdm := Nat.div_add_mod n L
            have : (n / L + 1) * L ≤ B * L := Nat.mul_le_mul_right L hb_lt
            have : L * (n / L) + L = (n / L + 1) * L := by ring
            omega
          have hdiv_eq : (n + 1) / L = n / L := by
            have hdm := Nat.div_add_mod n L
            have hrew : n + 1 = (n % L + 1) + L * (n / L) := by omega
            rw [hrew, Nat.add_mul_div_left _ _ (by omega : 0 < L), Nat.div_eq_of_lt hmod_lt, zero_add]
          simp only [hlt, h1_lt, ↓reduceDIte]
          have hfin : (⟨(n + 1) / L, Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin B) =
              ⟨n / L, hb_lt⟩ := Fin.ext hdiv_eq
          rw [hfin, hdiv_eq]
          split_ifs <;> linarith
        · have h1_not : ¬ n + 1 < B * L := by omega
          simp only [hlt, h1_not, ↓reduceDIte, sub_self, le_rfl]
      · rw [nonstatMu_inactive T L armEmb Δ g i (fun u r hEq => hex ⟨u, r, hEq⟩),
            nonstatMu_inactive T L armEmb Δ g i (fun u r hEq => hex ⟨u, r, hEq⟩), sub_self]
    have hdrop_le_2Δ : ∀ n, maxDrop (nonstatMu T L armEmb Δ g) n ≤ 2 * Δ := by
      intro n
      refine maxDrop_le _ (by linarith) (fun h i => ?_)
      by_cases hex : ∃ (u : Fin m_star) (r : Fin k_star), armEmb u r = i
      · rcases hex with ⟨u, r, rfl⟩
        rw [nonstatMu_active T L C blkEmb armEmb harm_blk, nonstatMu_active T L C blkEmb armEmb harm_blk]
        by_cases h1 : n < B * L
        · have hdiv : (n + 1) / L ≤ n / L + 1 := by
            have h1' : n + 1 ≤ n + L := by omega
            have h2' := Nat.div_le_div_right (c := L) h1'
            rwa [Nat.add_div_right n (by omega : 0 < L)] at h2'
          by_cases h2 : n + 1 < B * L
          · simp only [h1, h2, ↓reduceDIte]
            split_ifs
            · have : (((n + 1) / L : ℕ) : ℝ) ≤ ((n / L : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
              nlinarith
            · have : (((n + 1) / L + 1 : ℕ) : ℝ) ≤ ((n / L : ℕ) : ℝ) + 2 := by
                exact_mod_cast (by omega : (n + 1) / L + 1 ≤ n / L + 2)
              nlinarith
            · have : (((n + 1) / L : ℕ) : ℝ) ≤ ((n / L + 1 : ℕ) : ℝ) := by
                exact_mod_cast hdiv
              nlinarith
            · have : (((n + 1) / L + 1 : ℕ) : ℝ) ≤ ((n / L + 1 : ℕ) : ℝ) + 1 := by
                exact_mod_cast (by omega : (n + 1) / L + 1 ≤ n / L + 1 + 1)
              nlinarith
          · simp only [h1, h2, ↓reduceDIte]
            have hB_eq : B ≤ n / L + 1 := by
              have hBL : B * L ≤ n + 1 := not_lt.mp h2
              have hdivB := Nat.div_le_div_right (c := L) hBL
              rw [Nat.mul_div_cancel B (by omega : 0 < L)] at hdivB
              omega
            split_ifs
            · have : ((B + 1 : ℕ) : ℝ) ≤ ((n / L : ℕ) : ℝ) + 2 := by
                exact_mod_cast (by omega : B + 1 ≤ n / L + 2)
              nlinarith
            · have : ((B + 1 : ℕ) : ℝ) ≤ ((n / L + 1 : ℕ) : ℝ) + 1 := by
                exact_mod_cast (by omega : B + 1 ≤ n / L + 1 + 1)
              nlinarith
        · have h2 : ¬ n + 1 < B * L := by omega
          simp only [h1, h2, ↓reduceDIte]
          linarith
      · rw [nonstatMu_inactive T L armEmb Δ g i (fun u r hEq => hex ⟨u, r, hEq⟩),
            nonstatMu_inactive T L armEmb Δ g i (fun u r hEq => hex ⟨u, r, hEq⟩), sub_self]
        linarith
    unfold variation
    have hfilt_eq : ∑ n ∈ Finset.range (T - 1), maxDrop (nonstatMu T L armEmb Δ g) n =
        ∑ n ∈ (Finset.range (T - 1)).filter (fun n => n ∈ drops), maxDrop (nonstatMu T L armEmb Δ g) n := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun n hn hnot => ?_)
      simp only [Finset.mem_filter, hn, true_and] at hnot
      exact hzero_outside n hn hnot
    rw [hfilt_eq]
    have hcard_le : ((Finset.range (T - 1)).filter (fun n => n ∈ drops)).card ≤ B := by
      calc ((Finset.range (T - 1)).filter (fun n => n ∈ drops)).card
          ≤ drops.card := Finset.card_le_card (fun n hn => (Finset.mem_filter.mp hn).2)
        _ ≤ (Finset.univ : Finset (Fin B)).card := Finset.card_image_le
        _ = B := by simp
    calc ∑ n ∈ (Finset.range (T - 1)).filter (fun n => n ∈ drops), maxDrop (nonstatMu T L armEmb Δ g) n
        ≤ ∑ _n ∈ (Finset.range (T - 1)).filter (fun n => n ∈ drops), (2 * Δ) :=
          Finset.sum_le_sum (fun n _ => hdrop_le_2Δ n)
      _ = (((Finset.range (T - 1)).filter (fun n => n ∈ drops)).card : ℝ) * (2 * Δ) := by
          simp [Finset.sum_const]
      _ ≤ (B : ℝ) * (2 * Δ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by linarith)
      _ = 2 * (B : ℝ) * Δ := by ring
      _ ≤ v := h2BΔ.le
  exact ⟨hmem, hant, hvar⟩

def epochPulls {K T m_star k_star B : ℕ} (L : ℕ) (C : BlockPartition K)
    (armEmb : Fin m_star → Fin k_star ↪ Fin K) (seq : Fin T → Fin K)
    (u : Fin m_star) (b : Fin B) (r : Fin k_star) : ℕ :=
  (Finset.univ.filter (fun t : Fin T =>
    seq t = armEmb u r ∧ b.val * L ≤ seqBlockCountBefore C seq t ∧
      seqBlockCountBefore C seq t < (b.val + 1) * L)).card

lemma sum_epochPulls_le_L {K T m_star k_star B : ℕ} (L : ℕ) (C : BlockPartition K)
    (blkEmb : Fin m_star ↪ Fin C.M) (armEmb : Fin m_star → Fin k_star ↪ Fin K)
    (harm_blk : ∀ u r, C.block (armEmb u r) = blkEmb u)
    (seq : Fin T → Fin K) (u : Fin m_star) (b : Fin B) :
    ∑ r : Fin k_star, epochPulls L C armEmb seq u b r ≤ L := by
  let S_ub : Finset (Fin T) := Finset.univ.filter (fun t : Fin T =>
    C.block (seq t) = blkEmb u ∧ b.val * L ≤ seqBlockCountBefore C seq t ∧
      seqBlockCountBefore C seq t < (b.val + 1) * L)
  have hsum_le_Sub : ∑ r : Fin k_star, epochPulls L C armEmb seq u b r ≤ S_ub.card := by
    unfold epochPulls
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card (fun t ht => ?_)
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, S_ub] at ht ⊢
      rcases ht with ⟨r, hr, hlo, hhi⟩
      exact ⟨by rw [hr, harm_blk], hlo, hhi⟩
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      exact hne ((armEmb u).injective (ht₁.1.symm.trans ht₂.1))
  have hSub_le_L : S_ub.card ≤ L := by
    have hbij := seqBlockCountIdx_bij_on_block C seq (blkEmb u)
    conv_rhs => rw [← Finset.card_range L]
    refine Finset.card_le_card_of_injOn (fun t => seqBlockCountBefore C seq t - b.val * L) ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, S_ub, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at ht ⊢
      have : (b.val + 1) * L = b.val * L + L := by ring
      omega
    · intro t₁ ht₁ t₂ ht₂ hEq
      simp only [Finset.mem_coe, S_ub, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      dsimp only at hEq
      have hcnt : seqBlockCountBefore C seq t₁ = seqBlockCountBefore C seq t₂ := by omega
      exact hbij.injOn (by simp [ht₁.1]) (by simp [ht₂.1]) (Fin.ext hcnt)
  exact le_trans hsum_le_Sub hSub_le_L

lemma nonstat_sample_path_regret_ge {K T m_star k_star B : ℕ} (L : ℕ)
    (C : BlockPartition K) (blkEmb : Fin m_star ↪ Fin C.M)
    (armEmb : Fin m_star → Fin k_star ↪ Fin K)
    (harm_blk : ∀ u r, C.block (armEmb u r) = blkEmb u)
    (hm1 : 1 ≤ m_star) (hk2 : 2 ≤ k_star) (_hB2 : 2 ≤ B) (hL1 : 1 ≤ L) (hmBL : m_star * B * L ≤ T)
    (Δ : ℝ) (hΔ_pos : 0 < Δ) (hB1Δ : ((B + 1 : ℕ) : ℝ) * Δ ≤ 1)
    (a : Fin m_star → Fin B → Fin k_star) (seq : Fin T → Fin K) :
    Δ * ∑ u : Fin m_star, ∑ b : Fin B,
        ((L : ℝ) - (epochPulls L C armEmb seq u b (a u b) : ℝ)) ≤
      J_star C (nonstatMu T L armEmb Δ (fun u b => some (a u b))) -
        seqTotalMean C (nonstatMu T L armEmb Δ (fun u b => some (a u b))) seq := by
  let g : Fin m_star → Fin B → Option (Fin k_star) := fun u b => some (a u b)
  let μ := nonstatMu T L armEmb Δ g
  let θ₀ : ℝ := 1 - ((B + 1 : ℕ) : ℝ) * Δ
  have hθ0_nn : 0 ≤ θ₀ := by dsimp only [θ₀]; linarith
  let u₀ : Fin m_star := ⟨0, by omega⟩
  let m₀ : Fin C.M → ℕ := fun j =>
    if h : ∃ u : Fin m_star, blkEmb u = j then
      if Classical.choose h = u₀ then B * L + (T - m_star * B * L) else B * L
    else 0
  have hm₀_at : ∀ u : Fin m_star,
      m₀ (blkEmb u) = if u = u₀ then B * L + (T - m_star * B * L) else B * L := by
    intro u
    have hex : ∃ u' : Fin m_star, blkEmb u' = blkEmb u := ⟨u, rfl⟩
    simp only [m₀, hex, ↓reduceDIte]
    have hEq : Classical.choose hex = u := blkEmb.injective (Classical.choose_spec hex)
    rw [hEq]
  have hm₀_sum : ∑ j : Fin C.M, m₀ j = T := by
    let S_act : Finset (Fin C.M) := Finset.univ.image blkEmb
    have hsub : ∑ j : Fin C.M, m₀ j = ∑ j ∈ S_act, m₀ j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
      have hnex : ¬ ∃ u : Fin m_star, blkEmb u = j := by
        rintro ⟨u, hu⟩; exact hj (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)
      simp [m₀, hnex]
    rw [hsub, Finset.sum_image (fun _ _ _ _ h => blkEmb.injective h)]
    simp_rw [hm₀_at]
    have hsplit : ∑ u : Fin m_star, (if u = u₀ then B * L + (T - m_star * B * L) else B * L) =
        (∑ _u : Fin m_star, (B * L)) + (T - m_star * B * L) := by
      have hterm : ∀ u : Fin m_star,
          (if u = u₀ then B * L + (T - m_star * B * L) else B * L) =
            B * L + if u = u₀ then T - m_star * B * L else 0 := by
        intro u; split_ifs <;> omega
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsplit]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have : m_star * (B * L) = m_star * B * L := by ring
    omega
  have hm₀_le_T : ∀ u : Fin m_star, m₀ (blkEmb u) ≤ T := by
    intro u
    rw [← hm₀_sum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (blkEmb u))
  have hBL_le_m₀ : ∀ u : Fin m_star, B * L ≤ m₀ (blkEmb u) := by
    intro u; rw [hm₀_at]; split_ifs <;> omega
  have hBL_le_T : B * L ≤ T := le_trans (hBL_le_m₀ u₀) (hm₀_le_T u₀)
  have hbarMu_ge : ∀ (u : Fin m_star) (n : Fin T),
      θ₀ + (if n.val < B * L then (((B - n.val / L + 1 : ℕ) : ℝ) * Δ) else 0) ≤
        barMu C μ (blkEmb u) n := by
    intro u n
    split_ifs with hlt
    · let b : Fin B := ⟨n.val / L, Nat.div_lt_of_lt_mul (by linarith)⟩
      have hle := mu_le_barMu C μ (armEmb u (a u b)) n
      rw [harm_blk] at hle
      refine le_trans (le_of_eq ?_) hle
      dsimp only [μ]
      rw [nonstatMu_active T L C blkEmb armEmb harm_blk]
      simp only [hlt, ↓reduceDIte, g, b, θ₀, ↓reduceIte]
      have hb_lt : n.val / L < B := Nat.div_lt_of_lt_mul (by linarith)
      have hcast : ((B - n.val / L + 1 : ℕ) : ℝ) = ((B + 1 : ℕ) : ℝ) - ((n.val / L : ℕ) : ℝ) := by
        have hnat : B - n.val / L + 1 + n.val / L = B + 1 := by omega
        have hr : (((B - n.val / L + 1 + n.val / L : ℕ) : ℝ)) = ((B + 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hr ⊢
        linarith
      rw [hcast]
      ring
    · have hle := mu_le_barMu C μ (armEmb u ⟨0, by omega⟩) n
      rw [harm_blk] at hle
      refine le_trans (le_of_eq ?_) hle
      dsimp only [μ]
      rw [nonstatMu_active T L C blkEmb armEmb harm_blk]
      simp [hlt, θ₀]
  have hcard_lt : ∀ m : ℕ, m ≤ T → (Finset.univ.filter (fun n : Fin T => n.val < m)).card = m := by
    intro m hm
    conv_rhs => rw [← Finset.card_range m]
    refine Finset.card_bij (fun n _ => n.val) ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hn ⊢; exact hn
    · intro n₁ _ n₂ _ hEq; exact Fin.ext hEq
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨⟨k, lt_of_lt_of_le hk hm⟩, by simp [hk], rfl⟩
  have hsum_epoch_grid : ∀ u : Fin m_star,
      ∑ n ∈ Finset.univ.filter (fun n : Fin T => n.val < m₀ (blkEmb u)),
        (if n.val < B * L then (((B - n.val / L + 1 : ℕ) : ℝ) * Δ) else 0) =
      ∑ b : Fin B, (L : ℝ) * (((B - b.val + 1 : ℕ) : ℝ) * Δ) := by
    intro u
    have hfilt : ∑ n ∈ Finset.univ.filter (fun n : Fin T => n.val < m₀ (blkEmb u)),
        (if n.val < B * L then (((B - n.val / L + 1 : ℕ) : ℝ) * Δ) else 0) =
        ∑ n ∈ Finset.univ.filter (fun n : Fin T => n.val < B * L),
          (((B - n.val / L + 1 : ℕ) : ℝ) * Δ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      congr 1
      ext n
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hBL_le_m₀ u
      omega
    rw [hfilt]
    have hprod : ∑ b : Fin B, (L : ℝ) * (((B - b.val + 1 : ℕ) : ℝ) * Δ) =
        ∑ p : Fin B × Fin L, (((B - p.1.val + 1 : ℕ) : ℝ) * Δ) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      simp [Finset.sum_const]
    rw [hprod]
    refine Finset.sum_bij (fun n hn =>
        ((⟨n.val / L, Nat.div_lt_of_lt_mul (by
            have := (Finset.mem_filter.mp hn).2; linarith)⟩ : Fin B),
         (⟨n.val % L, Nat.mod_lt n.val (by omega)⟩ : Fin L))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro n₁ _ n₂ _ hEq
      have hdiv : n₁.val / L = n₂.val / L := congrArg (fun p => p.1.val) hEq
      have hmod : n₁.val % L = n₂.val % L := congrArg (fun p => p.2.val) hEq
      have h1 := Nat.div_add_mod n₁.val L
      have h2 := Nat.div_add_mod n₂.val L
      rw [hdiv, hmod] at h1
      ext; linarith
    · intro p _
      have hval_lt : p.1.val * L + p.2.val < B * L := by
        have h1 : (p.1.val + 1) * L ≤ B * L := Nat.mul_le_mul_right L p.1.isLt
        have h2 : (p.1.val + 1) * L = p.1.val * L + L := by ring
        omega
      refine ⟨⟨p.1.val * L + p.2.val, lt_of_lt_of_le hval_lt hBL_le_T⟩, by simp [hval_lt], ?_⟩
      ext
      · dsimp only
        rw [Nat.mul_comm p.1.val L, Nat.mul_add_div (by omega : 0 < L),
          Nat.div_eq_of_lt p.2.isLt, add_zero]
      · dsimp only
        rw [Nat.mul_comm p.1.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
    · intro _ _; rfl
  have hJ_ge : θ₀ * (T : ℝ) + ∑ u : Fin m_star, ∑ b : Fin B,
      (L : ℝ) * (((B - b.val + 1 : ℕ) : ℝ) * Δ) ≤ J_star C μ := by
    obtain ⟨seq_opt, hseq_opt⟩ := exists_seq_of_alloc C μ m₀ hm₀_sum
    have hle_J := seqTotalMean_le_J_star C μ seq_opt
    rw [hseq_opt] at hle_J
    refine le_trans ?_ hle_J
    unfold allocSum
    have hsum_act :
        ∑ j : Fin C.M, ∑ n ∈ Finset.univ.filter (fun n : Fin T => n.val < m₀ j), barMu C μ j n =
        ∑ u : Fin m_star, ∑ n ∈ Finset.univ.filter (fun n : Fin T => n.val < m₀ (blkEmb u)),
          barMu C μ (blkEmb u) n := by
      let S_act : Finset (Fin C.M) := Finset.univ.image blkEmb
      rw [← Finset.sum_image (f := fun j => ∑ n ∈ Finset.univ.filter (fun n : Fin T => n.val < m₀ j),
          barMu C μ j n) (fun _ _ _ _ h => blkEmb.injective h)]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
      have hnex : ¬ ∃ u : Fin m_star, blkEmb u = j := by
        rintro ⟨u, hu⟩; exact hj (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)
      have hm0 : m₀ j = 0 := by simp [m₀, hnex]
      simp [hm0]
    rw [hsum_act]
    have hstep1 :
        ∑ u : Fin m_star, ∑ n ∈ Finset.univ.filter (fun n : Fin T => n.val < m₀ (blkEmb u)),
          (θ₀ + (if n.val < B * L then (((B - n.val / L + 1 : ℕ) : ℝ) * Δ) else 0)) ≤
        ∑ u : Fin m_star, ∑ n ∈ Finset.univ.filter (fun n : Fin T => n.val < m₀ (blkEmb u)),
          barMu C μ (blkEmb u) n :=
      Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun n _ => hbarMu_ge u n))
    refine le_trans (le_of_eq ?_) hstep1
    conv_rhs =>
      arg 2; ext u
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hsum_epoch_grid u]
    rw [Finset.sum_add_distrib]
    congr 1
    have hsum_m₀ : ∑ u : Fin m_star, (m₀ (blkEmb u) : ℝ) = (T : ℝ) := by
      have hnat : ∑ u : Fin m_star, m₀ (blkEmb u) = T := by
        rw [← hm₀_sum]
        symm
        let S_act : Finset (Fin C.M) := Finset.univ.image blkEmb
        rw [← Finset.sum_image (f := m₀) (fun _ _ _ _ h => blkEmb.injective h)]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
        have hnex : ¬ ∃ u : Fin m_star, blkEmb u = j := by
          rintro ⟨u, hu⟩; exact hj (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)
        simp [m₀, hnex]
      exact_mod_cast hnat
    have hcards : ∀ u : Fin m_star,
        ((Finset.univ.filter (fun n : Fin T => n.val < m₀ (blkEmb u))).card : ℝ) * θ₀ =
        (m₀ (blkEmb u) : ℝ) * θ₀ := fun u => by rw [hcard_lt (m₀ (blkEmb u)) (hm₀_le_T u)]
    simp_rw [hcards, ← Finset.sum_mul, hsum_m₀, mul_comm]
  -- Now upper-bound seqTotalMean C μ seq via the disjoint epoch-pull sets S_{u, b}.
  let S_ub : Fin m_star × Fin B → Finset (Fin T) := fun p =>
    Finset.univ.filter (fun t : Fin T =>
      C.block (seq t) = blkEmb p.1 ∧ p.2.val * L ≤ seqBlockCountBefore C seq t ∧
        seqBlockCountBefore C seq t < (p.2.val + 1) * L)
  have hS_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m_star × Fin B))) S_ub := by
    intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [S_ub, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    have hu : p₁.1 = p₂.1 := blkEmb.injective (ht₁.1.symm.trans ht₂.1)
    have hb : p₁.2 = p₂.2 := by
      by_contra hne_b
      rcases lt_or_gt_of_ne (fun h => hne_b (Fin.ext h)) with hlt | hgt
      · have : (p₁.2.val + 1) * L ≤ p₂.2.val * L := Nat.mul_le_mul_right L hlt
        omega
      · have : (p₂.2.val + 1) * L ≤ p₁.2.val * L := Nat.mul_le_mul_right L hgt
        omega
    exact hne (Prod.ext hu hb)
  have hS_card_le_L : ∀ p : Fin m_star × Fin B, (S_ub p).card ≤ L := by
    intro p
    have hbij := seqBlockCountIdx_bij_on_block C seq (blkEmb p.1)
    conv_rhs => rw [← Finset.card_range L]
    refine Finset.card_le_card_of_injOn (fun t => seqBlockCountBefore C seq t - p.2.val * L) ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, S_ub, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at ht ⊢
      have : (p.2.val + 1) * L = p.2.val * L + L := by ring
      omega
    · intro t₁ ht₁ t₂ ht₂ hEq
      simp only [Finset.mem_coe, S_ub, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      dsimp only at hEq
      have hcnt : seqBlockCountBefore C seq t₁ = seqBlockCountBefore C seq t₂ := by omega
      exact hbij.injOn (by simp [ht₁.1]) (by simp [ht₂.1]) (Fin.ext hcnt)
  have hT_card_eq : ∀ p : Fin m_star × Fin B,
      ((S_ub p).filter (fun t => seq t = armEmb p.1 (a p.1 p.2))).card =
        epochPulls L C armEmb seq p.1 p.2 (a p.1 p.2) := by
    intro p
    unfold epochPulls
    congr 1
    ext t
    simp only [S_ub, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hlo, hhi⟩, hact⟩; exact ⟨hact, hlo, hhi⟩
    · rintro ⟨hact, hlo, hhi⟩; exact ⟨⟨by rw [hact, harm_blk], hlo, hhi⟩, hact⟩
  have hT_le_N : ∀ p : Fin m_star × Fin B,
      epochPulls L C armEmb seq p.1 p.2 (a p.1 p.2) ≤ (S_ub p).card := by
    intro p
    rw [← hT_card_eq p]
    exact Finset.card_filter_le _ _
  have hterm_outside : ∀ t : Fin T,
      t ∉ (Finset.univ : Finset (Fin m_star × Fin B)).biUnion S_ub →
      μ (seq t) (seqBlockCountIdx C seq t) - θ₀ ≤ 0 := by
    intro t ht_not
    by_cases hex : ∃ (u : Fin m_star) (r : Fin k_star), armEmb u r = seq t
    · rcases hex with ⟨u, r, hr⟩
      dsimp only [μ]
      rw [← hr, nonstatMu_active T L C blkEmb armEmb harm_blk]
      by_cases hlt : (seqBlockCountIdx C seq t).val < B * L
      · exfalso
        let b : Fin B := ⟨seqBlockCountBefore C seq t / L, Nat.div_lt_of_lt_mul (by
          change seqBlockCountBefore C seq t < B * L at hlt; linarith)⟩
        have hlo : b.val * L ≤ seqBlockCountBefore C seq t := by
          dsimp only [b]; exact Nat.div_mul_le_self _ _
        have hhi : seqBlockCountBefore C seq t < (b.val + 1) * L := by
          have := Nat.lt_div_mul_add (a := seqBlockCountBefore C seq t) (by omega : 0 < L)
          dsimp only [b]; linarith
        have hmem : t ∈ (Finset.univ : Finset (Fin m_star × Fin B)).biUnion S_ub := by
          rw [Finset.mem_biUnion]
          refine ⟨(u, b), Finset.mem_univ _, ?_⟩
          simp only [S_ub, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rw [← hr, harm_blk], hlo, hhi⟩
        exact ht_not hmem
      · simp only [hlt, ↓reduceDIte, θ₀, sub_self, le_rfl]
    · dsimp only [μ]
      rw [nonstatMu_inactive T L armEmb Δ g (seq t) (fun u r hEq => hex ⟨u, r, hEq⟩)]
      linarith
  have hterm_inside : ∀ (p : Fin m_star × Fin B) (t : Fin T), t ∈ S_ub p →
      μ (seq t) (seqBlockCountIdx C seq t) - θ₀ ≤
        (((B - p.2.val + 1 : ℕ) : ℝ) * Δ) - (if seq t = armEmb p.1 (a p.1 p.2) then 0 else Δ) := by
    intro p t ht
    simp only [S_ub, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have hlt_BL : seqBlockCountBefore C seq t < B * L := by
      have : (p.2.val + 1) * L ≤ B * L := Nat.mul_le_mul_right L p.2.isLt
      omega
    have hdiv_eq : seqBlockCountBefore C seq t / L = p.2.val := by
      have h1 : p.2.val ≤ seqBlockCountBefore C seq t / L := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < L)]; exact ht.2.1
      have h2 : seqBlockCountBefore C seq t / L < p.2.val + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < L)]; exact ht.2.2
      omega
    have hcast : ((B - p.2.val + 1 : ℕ) : ℝ) = ((B + 1 : ℕ) : ℝ) - (p.2.val : ℝ) := by
      have hnat : B - p.2.val + 1 + p.2.val = B + 1 := by omega
      have hr : (((B - p.2.val + 1 + p.2.val : ℕ) : ℝ)) = ((B + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hr ⊢
      linarith
    by_cases hex : ∃ (u : Fin m_star) (r : Fin k_star), armEmb u r = seq t
    · rcases hex with ⟨u, r, hr⟩
      have hu : u = p.1 := blkEmb.injective (by rw [← harm_blk u r, hr, ht.1])
      subst hu
      dsimp only [μ]
      rw [← hr, nonstatMu_active T L C blkEmb armEmb harm_blk]
      have hlt' : (seqBlockCountIdx C seq t).val < B * L := hlt_BL
      simp only [hlt', ↓reduceDIte]
      have hbfin : (⟨(seqBlockCountIdx C seq t).val / L,
          Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin B) = p.2 := Fin.ext hdiv_eq
      rw [hbfin, show (seqBlockCountIdx C seq t).val / L = p.2.val from hdiv_eq]
      dsimp only [g, θ₀]
      by_cases hopt : a p.1 p.2 = r
      · subst hopt
        rw [if_pos rfl, if_pos rfl, hcast]
        linarith
      · have hne_arm : armEmb p.1 r ≠ armEmb p.1 (a p.1 p.2) :=
          fun h => hopt ((armEmb p.1).injective h).symm
        have hne_some : some (a p.1 p.2) ≠ some r := fun h => hopt (Option.some.inj h)
        rw [if_neg hne_some, if_neg hne_arm, hcast]
        push_cast
        linarith
    · have hne_arm : seq t ≠ armEmb p.1 (a p.1 p.2) := fun h => hex ⟨p.1, a p.1 p.2, h.symm⟩
      dsimp only [μ]
      rw [nonstatMu_inactive T L armEmb Δ g (seq t) (fun u r hEq => hex ⟨u, r, hEq⟩), if_neg hne_arm]
      have hB_ge : (2 : ℝ) ≤ ((B - p.2.val + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ B - p.2.val + 1)
      nlinarith
  have hsum_seq_sub :
      seqTotalMean C μ seq - θ₀ * (T : ℝ) ≤
        ∑ p : Fin m_star × Fin B,
          (((S_ub p).card : ℝ) * (((B - p.2.val + 1 : ℕ) : ℝ) * Δ) -
            (((S_ub p).card : ℝ) - (epochPulls L C armEmb seq p.1 p.2 (a p.1 p.2) : ℝ)) * Δ) := by
    have hrew : seqTotalMean C μ seq - θ₀ * (T : ℝ) =
        ∑ t : Fin T, (μ (seq t) (seqBlockCountIdx C seq t) - θ₀) := by
      unfold seqTotalMean
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm]
    rw [hrew]
    let U : Finset (Fin T) := (Finset.univ : Finset (Fin m_star × Fin B)).biUnion S_ub
    have hsplit : ∑ t : Fin T, (μ (seq t) (seqBlockCountIdx C seq t) - θ₀) =
        (∑ t ∈ U, (μ (seq t) (seqBlockCountIdx C seq t) - θ₀)) +
        (∑ t ∈ Finset.univ \ U, (μ (seq t) (seqBlockCountIdx C seq t) - θ₀)) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      congr 1; ext t; by_cases ht : t ∈ U <;> simp [ht]
    have hrest_le : ∑ t ∈ Finset.univ \ U, (μ (seq t) (seqBlockCountIdx C seq t) - θ₀) ≤ 0 :=
      Finset.sum_nonpos (fun t ht => hterm_outside t (Finset.mem_sdiff.mp ht).2)
    have hU_le : ∑ t ∈ U, (μ (seq t) (seqBlockCountIdx C seq t) - θ₀) ≤
        ∑ p : Fin m_star × Fin B,
          (((S_ub p).card : ℝ) * (((B - p.2.val + 1 : ℕ) : ℝ) * Δ) -
            (((S_ub p).card : ℝ) - (epochPulls L C armEmb seq p.1 p.2 (a p.1 p.2) : ℝ)) * Δ) := by
      dsimp only [U]
      rw [Finset.sum_biUnion hS_disj]
      refine Finset.sum_le_sum (fun p _ => ?_)
      calc ∑ t ∈ S_ub p, (μ (seq t) (seqBlockCountIdx C seq t) - θ₀)
          ≤ ∑ t ∈ S_ub p, ((((B - p.2.val + 1 : ℕ) : ℝ) * Δ) -
              (if seq t = armEmb p.1 (a p.1 p.2) then 0 else Δ)) :=
            Finset.sum_le_sum (fun t ht => hterm_inside p t ht)
        _ = ((S_ub p).card : ℝ) * (((B - p.2.val + 1 : ℕ) : ℝ) * Δ) -
              ∑ t ∈ S_ub p, (if seq t = armEmb p.1 (a p.1 p.2) then 0 else Δ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = ((S_ub p).card : ℝ) * (((B - p.2.val + 1 : ℕ) : ℝ) * Δ) -
              (((S_ub p).card : ℝ) - (epochPulls L C armEmb seq p.1 p.2 (a p.1 p.2) : ℝ)) * Δ := by
            congr 1
            have hite : ∑ t ∈ S_ub p, (if seq t = armEmb p.1 (a p.1 p.2) then (0 : ℝ) else Δ) =
                (((S_ub p).filter (fun t => seq t ≠ armEmb p.1 (a p.1 p.2))).card : ℝ) * Δ := by
              rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
            rw [hite]
            have hcomp : ((S_ub p).filter (fun t => seq t = armEmb p.1 (a p.1 p.2))).card +
                ((S_ub p).filter (fun t => seq t ≠ armEmb p.1 (a p.1 p.2))).card = (S_ub p).card := by
              rw [← Finset.card_union_of_disjoint]
              · congr 1; ext t; by_cases hEq : seq t = armEmb p.1 (a p.1 p.2) <;> simp [hEq]
              · rw [Finset.disjoint_left]; intro t ht₁ ht₂
                simp only [Finset.mem_filter] at ht₁ ht₂; exact ht₂.2 ht₁.2
            rw [hT_card_eq p] at hcomp
            have hcomp_r : (epochPulls L C armEmb seq p.1 p.2 (a p.1 p.2) : ℝ) +
                (((S_ub p).filter (fun t => seq t ≠ armEmb p.1 (a p.1 p.2))).card : ℝ) =
                ((S_ub p).card : ℝ) := by exact_mod_cast hcomp
            have hsub_r : (((S_ub p).filter (fun t => seq t ≠ armEmb p.1 (a p.1 p.2))).card : ℝ) =
                ((S_ub p).card : ℝ) - (epochPulls L C armEmb seq p.1 p.2 (a p.1 p.2) : ℝ) := by
              linarith
            rw [hsub_r]
    linarith
  have hJ_ge_prod : θ₀ * (T : ℝ) +
      ∑ p : Fin m_star × Fin B, (L : ℝ) * (((B - p.2.val + 1 : ℕ) : ℝ) * Δ) ≤ J_star C μ := by
    rwa [Fintype.sum_prod_type]
  have hdiff_ge :
      ∑ p : Fin m_star × Fin B,
        (((L : ℝ) - ((S_ub p).card : ℝ)) * (((B - p.2.val + 1 : ℕ) : ℝ) * Δ) +
          (((S_ub p).card : ℝ) - (epochPulls L C armEmb seq p.1 p.2 (a p.1 p.2) : ℝ)) * Δ) ≤
      J_star C μ - seqTotalMean C μ seq := by
    have hsum_eq :
        ∑ p : Fin m_star × Fin B,
          (((L : ℝ) - ((S_ub p).card : ℝ)) * (((B - p.2.val + 1 : ℕ) : ℝ) * Δ) +
            (((S_ub p).card : ℝ) - (epochPulls L C armEmb seq p.1 p.2 (a p.1 p.2) : ℝ)) * Δ) =
        (∑ p : Fin m_star × Fin B, (L : ℝ) * (((B - p.2.val + 1 : ℕ) : ℝ) * Δ)) -
        (∑ p : Fin m_star × Fin B,
          (((S_ub p).card : ℝ) * (((B - p.2.val + 1 : ℕ) : ℝ) * Δ) -
            (((S_ub p).card : ℝ) - (epochPulls L C armEmb seq p.1 p.2 (a p.1 p.2) : ℝ)) * Δ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p _ => by ring)
    linarith
  refine le_trans ?_ hdiff_ge
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type (f := fun p : Fin m_star × Fin B =>
    Δ * ((L : ℝ) - (epochPulls L C armEmb seq p.1 p.2 (a p.1 p.2) : ℝ)))]
  refine Finset.sum_le_sum (fun p _ => ?_)
  have hN_le_L : ((S_ub p).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hS_card_le_L p
  have hB_ge1 : (1 : ℝ) ≤ ((B - p.2.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ B - p.2.val + 1)
  have h1 : ((L : ℝ) - ((S_ub p).card : ℝ)) * Δ ≤
      ((L : ℝ) - ((S_ub p).card : ℝ)) * (((B - p.2.val + 1 : ℕ) : ℝ) * Δ) := by
    have hnn : 0 ≤ (L : ℝ) - ((S_ub p).card : ℝ) := by linarith
    have hΔ1 : Δ ≤ ((B - p.2.val + 1 : ℕ) : ℝ) * Δ := by nlinarith
    exact mul_le_mul_of_nonneg_left hΔ1 hnn
  linarith

-- Section 21: Bayesian Pinsker averaging and Lemma 6 (nonstationary lower bound).

lemma nonstat_sqDiffSum_eq {K T m_star k_star B : ℕ} (L : ℕ)
    (C : BlockPartition K) (blkEmb : Fin m_star ↪ Fin C.M)
    (armEmb : Fin m_star → Fin k_star ↪ Fin K)
    (harm_blk : ∀ u r, C.block (armEmb u r) = blkEmb u)
    (hL1 : 1 ≤ L) (Δ : ℝ)
    (a : Fin m_star → Fin B → Fin k_star) (u : Fin m_star) (b : Fin B) (r : Fin k_star)
    (h : Hist K T) :
    let g0 : Fin m_star → Fin B → Option (Fin k_star) :=
      fun u' b' => if u' = u ∧ b' = b then none else some (a u' b')
    let g1 : Fin m_star → Fin B → Option (Fin k_star) :=
      fun u' b' => some (if u' = u ∧ b' = b then r else a u' b')
    sqDiffSum C (nonstatMu T L armEmb Δ g0) (nonstatMu T L armEmb Δ g1) T le_rfl h =
      Δ ^ 2 * (epochPulls L C armEmb (histActions h) u b r : ℝ) := by
  intro g0 g1
  unfold sqDiffSum epochPulls
  have hterm : ∀ s : Fin T,
      (nonstatMu T L armEmb Δ g1 (histAction h s) ⟨seqBlockCountBefore C (histActions h) s,
          seqBlockCountBefore_lt C (histActions h) s⟩ -
        nonstatMu T L armEmb Δ g0 (histAction h s) ⟨seqBlockCountBefore C (histActions h) s,
          seqBlockCountBefore_lt C (histActions h) s⟩) ^ 2 =
      if histActions h s = armEmb u r ∧
          b.val * L ≤ seqBlockCountBefore C (histActions h) s ∧
          seqBlockCountBefore C (histActions h) s < (b.val + 1) * L
      then Δ ^ 2 else 0 := by
    intro s
    let n : Fin T := ⟨seqBlockCountBefore C (histActions h) s,
      seqBlockCountBefore_lt C (histActions h) s⟩
    change (nonstatMu T L armEmb Δ g1 (histActions h s) n -
        nonstatMu T L armEmb Δ g0 (histActions h s) n) ^ 2 = _
    by_cases hcond : histActions h s = armEmb u r ∧
        b.val * L ≤ n.val ∧ n.val < (b.val + 1) * L
    · rw [if_pos hcond, hcond.1,
        nonstatMu_active T L C blkEmb armEmb harm_blk,
        nonstatMu_active T L C blkEmb armEmb harm_blk]
      have hlt : n.val < B * L := by
        have : (b.val + 1) * L ≤ B * L := Nat.mul_le_mul_right L b.isLt
        omega
      have hdiv : n.val / L = b.val := by
        have h1 : b.val ≤ n.val / L := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < L)]; exact hcond.2.1
        have h2 : n.val / L < b.val + 1 := by
          rw [Nat.div_lt_iff_lt_mul (by omega : 0 < L)]; exact hcond.2.2
        omega
      simp only [hlt, ↓reduceDIte]
      have hbfin : (⟨n.val / L, Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin B) = b := Fin.ext hdiv
      rw [hbfin]
      simp [g0, g1]
      ring
    · rw [if_neg hcond]
      suffices hEq : nonstatMu T L armEmb Δ g1 (histActions h s) n =
          nonstatMu T L armEmb Δ g0 (histActions h s) n by rw [hEq, sub_self, zero_pow (by decide)]
      by_cases hex : ∃ (u' : Fin m_star) (r' : Fin k_star), armEmb u' r' = histActions h s
      · rcases hex with ⟨u', r', hr'⟩
        rw [← hr', nonstatMu_active T L C blkEmb armEmb harm_blk,
          nonstatMu_active T L C blkEmb armEmb harm_blk]
        by_cases hlt : n.val < B * L
        · simp only [hlt, ↓reduceDIte]
          let b' : Fin B := ⟨n.val / L, Nat.div_lt_of_lt_mul (by linarith)⟩
          by_cases hub : u' = u ∧ b' = b
          · rcases hub with ⟨rfl, hb'⟩
            have hlo : b.val * L ≤ n.val := by
              have : b'.val = b.val := congrArg Fin.val hb'
              rw [← this]; exact Nat.div_mul_le_self n.val L
            have hhi : n.val < (b.val + 1) * L := by
              have : b'.val = b.val := congrArg Fin.val hb'
              have hlt' := Nat.lt_div_mul_add (a := n.val) (by omega : 0 < L)
              rw [← this]; dsimp only [b']; linarith
            have hr_ne : r' ≠ r := by
              intro hEq
              subst hEq
              exact hcond ⟨hr'.symm, hlo, hhi⟩
            have h1 : g1 u' b' ≠ some r' := by
              dsimp only [g1]
              rw [if_pos ⟨rfl, hb'⟩]
              exact fun h => hr_ne (Option.some.inj h).symm
            have h0 : g0 u' b' ≠ some r' := by
              dsimp only [g0]
              rw [if_pos ⟨rfl, hb'⟩]
              simp
            simp only [b', h1, h0, ↓reduceIte]
          · have hgeq : g1 u' b' = g0 u' b' := by simp [g0, g1, hub]
            simp only [b', hgeq]
        · simp only [hlt, ↓reduceDIte]
      · rw [nonstatMu_inactive T L armEmb Δ g1 _ (fun u' r' hEq => hex ⟨u', r', hEq⟩),
          nonstatMu_inactive T L armEmb Δ g0 _ (fun u' r' hEq => hex ⟨u', r', hEq⟩)]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma nonstat_single_epoch_sum_ge {K T m_star k_star B : ℕ} (L : ℕ) {v : ℝ}
    (C : BlockPartition K) (blkEmb : Fin m_star ↪ Fin C.M)
    (armEmb : Fin m_star → Fin k_star ↪ Fin K)
    (harm_blk : ∀ u r, C.block (armEmb u r) = blkEmb u)
    (hk2 : 2 ≤ k_star) (hL2 : 2 ≤ L) (hv1 : v ≤ 1)
    (Δ : ℝ) (hΔ_eq : Δ = (1 / 6 : ℝ) * Real.sqrt ((k_star : ℝ) / (L : ℝ)))
    (h2BΔ : 2 * (B : ℝ) * Δ < v) (hB1Δ : ((B + 1 : ℕ) : ℝ) * Δ < v)
    (π : CausalPolicy K T)
    (a : Fin m_star → Fin B → Fin k_star) (u : Fin m_star) (b : Fin B) :
    let setAt : Fin k_star → Fin m_star → Fin B → Fin k_star :=
      fun r u' b' => if u' = u ∧ b' = b then r else a u' b'
    let instOf : (Fin m_star → Fin B → Option (Fin k_star)) → RottingInstance K T v := fun g =>
      let hadm := nonstatMu_admissible T L C blkEmb armEmb harm_blk (by omega) Δ
        (by rw [hΔ_eq]; positivity) h2BΔ hB1Δ hv1 g
      gaussianInstance (nonstatMu T L armEmb Δ g) hadm.1 hadm.2.1 hadm.2.2
    (5 / 12 : ℝ) * (k_star : ℝ) * (L : ℝ) ≤
      ∑ r : Fin k_star,
        ((L : ℝ) - ∫ h : Hist K T, (epochPulls L C armEmb (histActions h) u b r : ℝ)
          ∂(trajMeasure C π (instOf (fun u' b' => some (setAt r u' b'))))) := by
  intro setAt instOf
  have hk_pos : (0 : ℝ) < (k_star : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; positivity
  let g0 : Fin m_star → Fin B → Option (Fin k_star) :=
    fun u' b' => if u' = u ∧ b' = b then none else some (a u' b')
  let ν₀ : RottingInstance K T v := instOf g0
  let P₀ := trajMeasure C π ν₀
  let E0 : Fin k_star → ℝ := fun r =>
    ∫ h : Hist K T, (epochPulls L C armEmb (histActions h) u b r : ℝ) ∂P₀
  have hT_meas : ∀ r : Fin k_star,
      Measurable (fun h : Hist K T => (epochPulls L C armEmb (histActions h) u b r : ℝ)) := fun r =>
    (measurable_of_countable (fun seq : Fin T → Fin K =>
      (epochPulls L C armEmb seq u b r : ℝ))).comp measurable_histActions
  have hT_le_L : ∀ (r : Fin k_star) (h : Hist K T),
      (epochPulls L C armEmb (histActions h) u b r : ℝ) ≤ (L : ℝ) := by
    intro r h
    have hnat : epochPulls L C armEmb (histActions h) u b r ≤ L :=
      le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
        (sum_epochPulls_le_L L C blkEmb armEmb harm_blk (histActions h) u b)
    exact_mod_cast hnat
  have hT_int : ∀ (r : Fin k_star) (g : Fin m_star → Fin B → Option (Fin k_star)),
      Integrable (fun h : Hist K T => (epochPulls L C armEmb (histActions h) u b r : ℝ))
        (trajMeasure C π (instOf g)) := by
    intro r g
    refine Integrable.of_bound (hT_meas r).aestronglyMeasurable (L : ℝ)
      (Filter.Eventually.of_forall (fun h => ?_))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hT_le_L r h
  have hE0_nn : ∀ r : Fin k_star, 0 ≤ E0 r := fun r =>
    integral_nonneg (fun _ => Nat.cast_nonneg _)
  have hsum_E0_le : ∑ r : Fin k_star, E0 r ≤ (L : ℝ) := by
    dsimp only [E0]
    rw [← integral_finset_sum Finset.univ (fun r _ => hT_int r g0)]
    calc ∫ h : Hist K T, ∑ r : Fin k_star, (epochPulls L C armEmb (histActions h) u b r : ℝ) ∂P₀
        ≤ ∫ _h : Hist K T, (L : ℝ) ∂P₀ := by
          refine integral_mono (integrable_finset_sum _ (fun r _ => hT_int r g0))
            (integrable_const _) (fun h => ?_)
          exact_mod_cast sum_epochPulls_le_L L C blkEmb armEmb harm_blk (histActions h) u b
      _ = (L : ℝ) := by simp
  have hpinsker_r : ∀ r : Fin k_star,
      ∫ h : Hist K T, (epochPulls L C armEmb (histActions h) u b r : ℝ)
          ∂(trajMeasure C π (instOf (fun u' b' => some (setAt r u' b')))) ≤
        E0 r + (Δ * (L : ℝ) / 2) * Real.sqrt (E0 r) := by
    intro r
    let ν₁ := instOf (fun u' b' => some (setAt r u' b'))
    let Y : Hist K T → ℝ := fun h => (epochPulls L C armEmb (histActions h) u b r : ℝ) / (L : ℝ)
    have hY_meas : Measurable Y := (hT_meas r).div_const (L : ℝ)
    have hY_Icc : ∀ h, Y h ∈ Set.Icc (0 : ℝ) 1 := fun h =>
      ⟨div_nonneg (Nat.cast_nonneg _) hL_pos.le,
        (div_le_one hL_pos).mpr (hT_le_L r h)⟩
    have hp := pinsker_gaussian_traj C π ν₀ ν₁ (fun _ _ => rfl) (fun _ _ => rfl) hY_meas hY_Icc
    have hY1 : ∫ h, Y h ∂(trajMeasure C π ν₁) =
        (∫ h, (epochPulls L C armEmb (histActions h) u b r : ℝ) ∂(trajMeasure C π ν₁)) / (L : ℝ) :=
      integral_div (L : ℝ) _
    have hY0 : ∫ h, Y h ∂P₀ = E0 r / (L : ℝ) := integral_div (L : ℝ) _
    have hsq_eq : ∫ h, sqDiffSum C ν₀.μ ν₁.μ T le_rfl h ∂P₀ = Δ ^ 2 * E0 r := by
      have hfn : ∀ h, sqDiffSum C ν₀.μ ν₁.μ T le_rfl h =
          Δ ^ 2 * (epochPulls L C armEmb (histActions h) u b r : ℝ) :=
        fun h => nonstat_sqDiffSum_eq L C blkEmb armEmb harm_blk (by omega) Δ a u b r h
      simp_rw [hfn, integral_const_mul]
      rfl
    rw [hY1, hY0, hsq_eq] at hp
    have hsqrt_simp : Real.sqrt ((1 / 4 : ℝ) * (Δ ^ 2 * E0 r)) = (Δ / 2) * Real.sqrt (E0 r) := by
      rw [show (1 / 4 : ℝ) * (Δ ^ 2 * E0 r) = (Δ / 2) ^ 2 * E0 r by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    rw [hsqrt_simp] at hp
    have hmul := mul_le_mul_of_nonneg_right hp hL_pos.le
    rw [sub_mul, div_mul_cancel₀ _ hL_pos.ne', div_mul_cancel₀ _ hL_pos.ne'] at hmul
    linarith
  have hsum_upper :
      ∑ r : Fin k_star,
        ∫ h : Hist K T, (epochPulls L C armEmb (histActions h) u b r : ℝ)
          ∂(trajMeasure C π (instOf (fun u' b' => some (setAt r u' b')))) ≤
      (7 / 12 : ℝ) * (k_star : ℝ) * (L : ℝ) := by
    calc ∑ r : Fin k_star,
            ∫ h : Hist K T, (epochPulls L C armEmb (histActions h) u b r : ℝ)
              ∂(trajMeasure C π (instOf (fun u' b' => some (setAt r u' b'))))
        ≤ ∑ r : Fin k_star, (E0 r + (Δ * (L : ℝ) / 2) * Real.sqrt (E0 r)) :=
          Finset.sum_le_sum (fun r _ => hpinsker_r r)
      _ = (∑ r : Fin k_star, E0 r) + (Δ * (L : ℝ) / 2) * ∑ r : Fin k_star, Real.sqrt (E0 r) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (L : ℝ) + (Δ * (L : ℝ) / 2) * Real.sqrt ((k_star : ℝ) * ∑ r : Fin k_star, E0 r) := by
          have hcs := sum_sqrt_le_sqrt_mul_sum Finset.univ E0 (fun r _ => hE0_nn r)
          simp only [Finset.card_univ, Fintype.card_fin] at hcs
          gcongr
      _ ≤ (L : ℝ) + (Δ * (L : ℝ) / 2) * Real.sqrt ((k_star : ℝ) * (L : ℝ)) := by gcongr
      _ = (L : ℝ) + (1 / 12 : ℝ) * (k_star : ℝ) * (L : ℝ) := by
          congr 1
          rw [hΔ_eq, Real.sqrt_div hk_pos.le, Real.sqrt_mul hk_pos.le]
          have hsqL_ne : Real.sqrt (L : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
          have hsqk : Real.sqrt (k_star : ℝ) * Real.sqrt (k_star : ℝ) = (k_star : ℝ) :=
            Real.mul_self_sqrt hk_pos.le
          have h1 : Real.sqrt (k_star : ℝ) / Real.sqrt (L : ℝ) * (L : ℝ) *
              (Real.sqrt (k_star : ℝ) * Real.sqrt (L : ℝ)) = (k_star : ℝ) * (L : ℝ) := by
            field_simp [hsqL_ne]
            linarith [hsqk]
          linarith
      _ ≤ (7 / 12 : ℝ) * (k_star : ℝ) * (L : ℝ) := by
          have hk2_r : (2 : ℝ) ≤ (k_star : ℝ) := by exact_mod_cast hk2
          nlinarith
  have hsum_L : ∑ _r : Fin k_star, (L : ℝ) = (k_star : ℝ) * (L : ℝ) := by
    simp [Finset.sum_const]
  rw [Finset.sum_sub_distrib, hsum_L]
  linarith

theorem lemma_nonstationary_lower {K T : ℕ} {v : ℝ} (hK : 3 ≤ K) (hT : K ≤ T)
    (C : BlockPartition K) (hv1 : v ≤ 1)
    {m_star k_star : ℕ} (blkEmb : Fin m_star ↪ Fin C.M)
    (armEmb : Fin m_star → Fin k_star ↪ Fin K)
    (hm1 : 1 ≤ m_star) (hk2 : 2 ≤ k_star)
    (harm_blk : ∀ u r, C.block (armEmb u r) = blkEmb u)
    (hv_ge : 4 * Real.sqrt ((m_star : ℝ) * (k_star : ℝ) / (T : ℝ)) ≤ v) :
    (5 / 288 : ℝ) * ((m_star : ℝ) * (k_star : ℝ) * v) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) ≤
      R_star C T v := by
  have hTpos : 0 < T := by omega
  obtain ⟨hv_pos, hTblk1, hmTblk_le, hL2, hB2, hL_le_x, hx_half_le_L, hmBL_le, hmBL_ge⟩ :=
    lemma_nonstat_params_part1 hm1 hk2 hv1 hv_ge hTpos
  set T_blk : ℕ := T / m_star
  set x : ℝ := ((T_blk : ℝ) * Real.sqrt (k_star : ℝ) / v) ^ ((2 : ℝ) / 3)
  set L : ℕ := Nat.floor x
  set B : ℕ := T_blk / L
  set Δ : ℝ := (1 / 6) * Real.sqrt ((k_star : ℝ) / (L : ℝ))
  have hBL_le_Tblk : B * L ≤ T_blk := Nat.div_mul_le_self T_blk L
  obtain ⟨hΔ_pos, h2BΔ, hB1Δ, hfinal_rate⟩ :=
    lemma_nonstat_params_part2 hTpos hm1 hk2 hTblk1 hL2 hB2 hv_pos rfl hL_le_x hx_half_le_L
      hmTblk_le hBL_le_Tblk hmBL_ge rfl
  let Assign := Fin m_star → Fin B → Fin k_star
  let instOf : (Fin m_star → Fin B → Option (Fin k_star)) → RottingInstance K T v := fun g =>
    let hadm := nonstatMu_admissible T L C blkEmb armEmb harm_blk (by omega) Δ hΔ_pos h2BΔ hB1Δ hv1 g
    gaussianInstance (nonstatMu T L armEmb Δ g) hadm.1 hadm.2.1 hadm.2.2
  let ν : Assign → RottingInstance K T v := fun a => instOf (fun u b => some (a u b))
  haveI : Nonempty Assign := ⟨fun _ _ => ⟨0, by omega⟩⟩
  refine le_trans hfinal_rate ?_
  refine le_R_star_of_avg (by omega : 0 < K) C ν (fun π => ?_)
  have hcard_pos : (0 : ℝ) < (Fintype.card Assign : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : (0 : ℝ) < (k_star : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: Lower bound regret C π (ν a) by Δ * ∑_{u, b} (L - E_a[T_{u, b, a u b}]).
  have hreg_ge : ∀ a : Assign,
      Δ * ∑ u : Fin m_star, ∑ b : Fin B,
          ((L : ℝ) - ∫ h : Hist K T, (epochPulls L C armEmb (histActions h) u b (a u b) : ℝ)
            ∂(trajMeasure C π (ν a))) ≤
        regret C π (ν a) := by
    intro a
    rw [regret_eq_integral_diff]
    have hT_int : ∀ (u : Fin m_star) (b : Fin B),
        Integrable (fun h : Hist K T => (epochPulls L C armEmb (histActions h) u b (a u b) : ℝ))
          (trajMeasure C π (ν a)) := by
      intro u b
      refine Integrable.of_bound
        ((measurable_of_countable (fun seq : Fin T → Fin K =>
          (epochPulls L C armEmb seq u b (a u b) : ℝ))).comp measurable_histActions).aestronglyMeasurable
        (L : ℝ) (Filter.Eventually.of_forall (fun h => ?_))
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hnat : epochPulls L C armEmb (histActions h) u b (a u b) ≤ L :=
        le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
          (sum_epochPulls_le_L L C blkEmb armEmb harm_blk (histActions h) u b)
      exact_mod_cast hnat
    have hsub_int : ∀ (u : Fin m_star) (b : Fin B),
        Integrable (fun h : Hist K T =>
          (L : ℝ) - (epochPulls L C armEmb (histActions h) u b (a u b) : ℝ))
          (trajMeasure C π (ν a)) :=
      fun u b => (integrable_const _).sub (hT_int u b)
    have hlhs_eq :
        Δ * ∑ u : Fin m_star, ∑ b : Fin B,
            ((L : ℝ) - ∫ h : Hist K T, (epochPulls L C armEmb (histActions h) u b (a u b) : ℝ)
              ∂(trajMeasure C π (ν a))) =
        ∫ h : Hist K T,
          (Δ * ∑ u : Fin m_star, ∑ b : Fin B,
            ((L : ℝ) - (epochPulls L C armEmb (histActions h) u b (a u b) : ℝ)))
          ∂(trajMeasure C π (ν a)) := by
      rw [integral_const_mul,
        integral_finset_sum Finset.univ (fun u _ => integrable_finset_sum _ (fun b _ => hsub_int u b))]
      congr 1
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [integral_finset_sum Finset.univ (fun b _ => hsub_int u b)]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [integral_sub (integrable_const _) (hT_int u b)]
      simp
    rw [hlhs_eq]
    refine integral_mono ?_ ?_ (fun h => ?_)
    · exact (integrable_finset_sum _ (fun u _ => integrable_finset_sum _ (fun b _ => hsub_int u b))).const_mul Δ
    · exact (integrable_const _).sub (integrable_seqTotalMean_traj C π (ν a))
    · exact nonstat_sample_path_regret_ge L C blkEmb armEmb harm_blk hm1 hk2 hB2 (by omega)
        hmBL_le Δ hΔ_pos (by dsimp only [Δ]; linarith) a (histActions h)
  -- Step 2: For each (u, b), average over a using the involution (a, r) ↦ (setAt a u b r, a u b).
  have hepoch_avg : ∀ (u : Fin m_star) (b : Fin B),
      (Fintype.card Assign : ℝ) * ((5 / 12 : ℝ) * (L : ℝ)) ≤
        ∑ a : Assign,
          ((L : ℝ) - ∫ h : Hist K T, (epochPulls L C armEmb (histActions h) u b (a u b) : ℝ)
            ∂(trajMeasure C π (ν a))) := by
    intro u b
    let F : Assign → ℝ := fun a =>
      (L : ℝ) - ∫ h : Hist K T, (epochPulls L C armEmb (histActions h) u b (a u b) : ℝ)
        ∂(trajMeasure C π (ν a))
    let setAt : Assign → Fin k_star → Assign :=
      fun a r u' b' => if u' = u ∧ b' = b then r else a u' b'
    have hdouble : (k_star : ℝ) * ∑ a : Assign, F a =
        ∑ a : Assign, ∑ r : Fin k_star, F (setAt a r) := by
      have hlhs : (k_star : ℝ) * ∑ a : Assign, F a =
          ∑ p : Assign × Fin k_star, F p.1 := by
        rw [Fintype.sum_prod_type]
        simp [Finset.sum_const, Finset.mul_sum]
      have hrhs : ∑ a : Assign, ∑ r : Fin k_star, F (setAt a r) =
          ∑ p : Assign × Fin k_star, F (setAt p.1 p.2) :=
        (Fintype.sum_prod_type (fun p : Assign × Fin k_star => F (setAt p.1 p.2))).symm
      rw [hlhs, hrhs]
      refine Finset.sum_bij (fun p _ => (setAt p.1 p.2, p.1 u b)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ _ p₂ _ hEq
        have h1 : setAt p₁.1 p₁.2 = setAt p₂.1 p₂.2 := congrArg Prod.fst hEq
        have h2 : p₁.1 u b = p₂.1 u b := congrArg Prod.snd hEq
        have hr : p₁.2 = p₂.2 := by
          have := congrFun (congrFun h1 u) b
          simpa [setAt] using this
        have ha : p₁.1 = p₂.1 := by
          funext u' b'
          by_cases hub : u' = u ∧ b' = b
          · rcases hub with ⟨rfl, rfl⟩; exact h2
          · have := congrFun (congrFun h1 u') b'
            simpa [setAt, hub] using this
        exact Prod.ext ha hr
      · intro q _
        refine ⟨(setAt q.1 q.2, q.1 u b), Finset.mem_univ _, ?_⟩
        ext u' b'
        · dsimp only [setAt]; split_ifs with hub
          · rcases hub with ⟨rfl, rfl⟩; rfl
          · rfl
        · dsimp only [setAt]; simp
      · intro p _
        dsimp only
        congr 1
        funext u' b'
        dsimp only [setAt]
        split_ifs with hub
        · rcases hub with ⟨rfl, rfl⟩; rfl
        · rfl
    have hinner_ge : ∀ a : Assign,
        (5 / 12 : ℝ) * (k_star : ℝ) * (L : ℝ) ≤ ∑ r : Fin k_star, F (setAt a r) := by
      intro a
      have h1 := nonstat_single_epoch_sum_ge L C blkEmb armEmb harm_blk hk2 hL2 hv1 Δ rfl
        h2BΔ hB1Δ π a u b
      refine le_trans h1 (le_of_eq ?_)
      refine Finset.sum_congr rfl (fun r _ => ?_)
      dsimp only [F, setAt, ν, instOf]
      simp
    have hmul_ge : (k_star : ℝ) * ((Fintype.card Assign : ℝ) * ((5 / 12 : ℝ) * (L : ℝ))) ≤
        (k_star : ℝ) * ∑ a : Assign, F a := by
      rw [hdouble]
      calc (k_star : ℝ) * ((Fintype.card Assign : ℝ) * ((5 / 12 : ℝ) * (L : ℝ)))
          = ∑ _a : Assign, ((5 / 12 : ℝ) * (k_star : ℝ) * (L : ℝ)) := by
              simp [Finset.sum_const]; ring
        _ ≤ ∑ a : Assign, ∑ r : Fin k_star, F (setAt a r) :=
              Finset.sum_le_sum (fun a _ => hinner_ge a)
    exact le_of_mul_le_mul_left hmul_ge hk_pos
  -- Step 3: Sum over (u, b) and divide by |Assign|.
  rw [le_div_iff₀ hcard_pos]
  calc (5 / 12 : ℝ) * Δ * ((m_star : ℝ) * (B : ℝ) * (L : ℝ)) * (Fintype.card Assign : ℝ)
      = Δ * ∑ _u : Fin m_star, ∑ _b : Fin B,
          ((Fintype.card Assign : ℝ) * ((5 / 12 : ℝ) * (L : ℝ))) := by
          simp [Finset.sum_const]; ring
    _ ≤ Δ * ∑ u : Fin m_star, ∑ b : Fin B, ∑ a : Assign,
          ((L : ℝ) - ∫ h : Hist K T, (epochPulls L C armEmb (histActions h) u b (a u b) : ℝ)
            ∂(trajMeasure C π (ν a))) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun b _ => hepoch_avg u b)))
            hΔ_pos.le
    _ = ∑ u : Fin m_star, ∑ b : Fin B, ∑ a : Assign,
          Δ * ((L : ℝ) - ∫ h : Hist K T, (epochPulls L C armEmb (histActions h) u b (a u b) : ℝ)
            ∂(trajMeasure C π (ν a))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun _ _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
    _ = ∑ a : Assign, ∑ u : Fin m_star, ∑ b : Fin B,
          Δ * ((L : ℝ) - ∫ h : Hist K T, (epochPulls L C armEmb (histActions h) u b (a u b) : ℝ)
            ∂(trajMeasure C π (ν a))) := by
          trans ∑ u : Fin m_star, ∑ a : Assign, ∑ b : Fin B,
            Δ * ((L : ℝ) - ∫ h : Hist K T, (epochPulls L C armEmb (histActions h) u b (a u b) : ℝ)
              ∂(trajMeasure C π (ν a)))
          · exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          · exact Finset.sum_comm
    _ = ∑ a : Assign, Δ * ∑ u : Fin m_star, ∑ b : Fin B,
          ((L : ℝ) - ∫ h : Hist K T, (epochPulls L C armEmb (histActions h) u b (a u b) : ℝ)
            ∂(trajMeasure C π (ν a))) := by
          refine Finset.sum_congr rfl (fun _ _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
    _ ≤ ∑ a : Assign, regret C π (ν a) := Finset.sum_le_sum (fun a _ => hreg_ge a)

end

noncomputable section

-- Section 22: Main theorem assembly (Part III).

lemma two_div_log_two_lt_three : (2 : ℝ) / Real.log 2 < 3 := by
  have h1 : (25 / 27 : ℝ) ≤ Real.exp (-(2 / 27 : ℝ)) := by
    have := Real.add_one_le_exp (-(2 / 27 : ℝ))
    linarith
  have hpos : 0 < Real.exp (2 / 27 : ℝ) := Real.exp_pos _
  have hle : Real.exp (2 / 27 : ℝ) ≤ 27 / 25 := by
    rw [Real.exp_neg] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have hexp_eq : Real.exp (2 / 3 : ℝ) = (Real.exp (2 / 27 : ℝ)) ^ 9 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have hexp_lt : Real.exp (2 / 3 : ℝ) < 2 := by
    rw [hexp_eq]
    calc (Real.exp (2 / 27 : ℝ)) ^ 9
        ≤ (27 / 25 : ℝ) ^ 9 := pow_le_pow_left₀ hpos.le hle 9
      _ < 2 := by norm_num
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
    calc (2 / 3 : ℝ) = Real.log (Real.exp (2 / 3 : ℝ)) := (Real.log_exp _).symm
      _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) hlog2
  rw [div_lt_iff₀ hlog2_pos]
  linarith

lemma numeric_main_const :
    36 * (24 / 5 : ℝ) + 14 * (288 / 5 : ℝ) * (3 : ℝ) ^ ((1 : ℝ) / 3) ≤ 1350 := by
  have h3_13 : (3 : ℝ) ^ ((1 : ℝ) / 3) < 145 / 100 := by
    have hu : ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    by_contra hge
    push_neg at hge
    have hcube : (145 / 100 : ℝ) ^ 3 ≤ ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hge 3
    rw [hu] at hcube
    norm_num at hcube
  linarith

theorem main_raw_ucb_near_minimax {K T : ℕ} {v : ℝ} (hK : 3 ≤ K) (hT : K ≤ T)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (C : BlockPartition K) :
    worstRegret C v (rawUCB (T := T) (by omega : 0 < K)) ≤
      1350 * (Real.log (2 * (K : ℝ) * (T : ℝ))) ^ ((2 : ℝ) / 3) * R_star C T v := by
  let L_KT : ℝ := Real.log (2 * (K : ℝ) * (T : ℝ))
  have hLKT_gt1 : 1 < L_KT := log_two_KT_gt_one hK hT
  have hLKT_pos : 0 < L_KT := lt_trans zero_lt_one hLKT_gt1
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: Stationary lower bound (Lemma 5).
  have hstat : (5 / 24 : ℝ) * Real.sqrt ((K : ℝ) * (T : ℝ)) ≤ R_star C T v :=
    lemma_stationary_lower hK hT C hv0
  have hsqrt_KT : Real.sqrt ((K : ℝ) * (T : ℝ)) ≤ (24 / 5 : ℝ) * R_star C T v := by linarith
  have hR_nonneg : 0 ≤ R_star C T v :=
    le_trans (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hstat
  -- Step 2: Dyadic bucketing (Lemma 6, part 1).
  obtain ⟨m_star, k_star, blkEmb, armEmb, hm1, hk2, harm_blk, hmk_le_Kns, hKns_lt⟩ :=
    lemma_dyadic_bucket hK C
  have hmk_le_K : (m_star : ℝ) * (k_star : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast le_trans hmk_le_Kns C.K_ns_le
  have hmk_pos : 0 < (m_star : ℝ) * (k_star : ℝ) := by
    have hm_pos : (0 : ℝ) < (m_star : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < (k_star : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have h2log2_le : 2 * (Real.log (K : ℝ) / Real.log 2) ≤ 3 * L_KT := by
    have hlogK_nn : 0 ≤ Real.log (K : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
    have hlogK_le : Real.log (K : ℝ) ≤ L_KT := by
      refine Real.log_le_log hKpos ?_
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
      nlinarith
    have h23 := two_div_log_two_lt_three
    calc 2 * (Real.log (K : ℝ) / Real.log 2)
        = (2 / Real.log 2) * Real.log (K : ℝ) := by ring
      _ ≤ 3 * Real.log (K : ℝ) := mul_le_mul_of_nonneg_right h23.le hlogK_nn
      _ ≤ 3 * L_KT := by linarith
  have hKns_le_bucket : (C.K_ns : ℝ) ≤ 3 * L_KT * ((m_star : ℝ) * (k_star : ℝ)) :=
    le_trans hKns_lt.le (mul_le_mul_of_nonneg_right h2log2_le hmk_pos.le)
  -- Step 3: Nonstationary rate bound in both variation regimes.
  have hbucket_rate :
      ((m_star : ℝ) * (k_star : ℝ) * v) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) ≤
        (288 / 5 : ℝ) * R_star C T v := by
    by_cases hv_ge : 4 * Real.sqrt ((m_star : ℝ) * (k_star : ℝ) / (T : ℝ)) ≤ v
    · have hns := lemma_nonstationary_lower hK hT C hv1 blkEmb armEmb hm1 hk2 harm_blk hv_ge
      linarith
    · push_neg at hv_ge
      let lhs : ℝ := ((m_star : ℝ) * (k_star : ℝ) * v) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)
      let rhs : ℝ := 2 * Real.sqrt ((K : ℝ) * (T : ℝ))
      have hlhs_nn : 0 ≤ lhs := by positivity
      have hrhs_nn : 0 ≤ rhs := by positivity
      have hcube_le : lhs ^ 3 ≤ rhs ^ 3 := by
        have hlhs3 : lhs ^ 3 = (m_star : ℝ) * (k_star : ℝ) * v * (T : ℝ) ^ 2 := by
          dsimp only [lhs]
          rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul hTpos.le]
          norm_num
        have hrhs3 : rhs ^ 3 = 8 * ((K : ℝ) * (T : ℝ)) * Real.sqrt ((K : ℝ) * (T : ℝ)) := by
          dsimp only [rhs]
          have hsq : Real.sqrt ((K : ℝ) * (T : ℝ)) ^ 2 = (K : ℝ) * (T : ℝ) :=
            Real.sq_sqrt (by positivity)
          calc (2 * Real.sqrt ((K : ℝ) * (T : ℝ))) ^ 3
              = 8 * Real.sqrt ((K : ℝ) * (T : ℝ)) ^ 2 * Real.sqrt ((K : ℝ) * (T : ℝ)) := by ring
            _ = 8 * ((K : ℝ) * (T : ℝ)) * Real.sqrt ((K : ℝ) * (T : ℝ)) := by rw [hsq]
        have hsqrt_T : Real.sqrt ((m_star : ℝ) * (k_star : ℝ) / (T : ℝ)) * (T : ℝ) =
            Real.sqrt ((m_star : ℝ) * (k_star : ℝ) * (T : ℝ)) := by
          rw [Real.sqrt_div hmk_pos.le, Real.sqrt_mul hmk_pos.le]
          have hsqT : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) :=
            Real.mul_self_sqrt hTpos.le
          have hTne : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hTpos).ne'
          field_simp [hTne]
          nlinarith [hsqT]
        have hsqrt_le : Real.sqrt ((m_star : ℝ) * (k_star : ℝ) * (T : ℝ)) ≤
            Real.sqrt ((K : ℝ) * (T : ℝ)) := by
          apply Real.sqrt_le_sqrt
          gcongr
        rw [hlhs3, hrhs3]
        calc (m_star : ℝ) * (k_star : ℝ) * v * (T : ℝ) ^ 2
            ≤ (m_star : ℝ) * (k_star : ℝ) *
                (4 * Real.sqrt ((m_star : ℝ) * (k_star : ℝ) / (T : ℝ))) * (T : ℝ) ^ 2 := by
              gcongr
          _ = 4 * ((m_star : ℝ) * (k_star : ℝ) * (T : ℝ)) *
                (Real.sqrt ((m_star : ℝ) * (k_star : ℝ) / (T : ℝ)) * (T : ℝ)) := by ring
          _ = 4 * ((m_star : ℝ) * (k_star : ℝ) * (T : ℝ)) *
                Real.sqrt ((m_star : ℝ) * (k_star : ℝ) * (T : ℝ)) := by rw [hsqrt_T]
          _ ≤ 4 * ((K : ℝ) * (T : ℝ)) * Real.sqrt ((K : ℝ) * (T : ℝ)) := by gcongr
          _ ≤ 8 * ((K : ℝ) * (T : ℝ)) * Real.sqrt ((K : ℝ) * (T : ℝ)) := by
              have hnn : 0 ≤ ((K : ℝ) * (T : ℝ)) * Real.sqrt ((K : ℝ) * (T : ℝ)) := by positivity
              linarith
      have hle_rhs : lhs ≤ rhs := by
        by_contra hgt
        push_neg at hgt
        have hlt := pow_lt_pow_left₀ hgt hrhs_nn (by decide : 3 ≠ 0)
        linarith
      dsimp only [lhs, rhs] at hle_rhs
      linarith
  have hnonstat_term :
      ((C.K_ns : ℝ) * v) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) ≤
        (288 / 5 : ℝ) * (3 : ℝ) ^ ((1 : ℝ) / 3) * L_KT ^ ((1 : ℝ) / 3) * R_star C T v := by
    have hpow : ((C.K_ns : ℝ) * v) ^ ((1 : ℝ) / 3) ≤
        (3 : ℝ) ^ ((1 : ℝ) / 3) * L_KT ^ ((1 : ℝ) / 3) *
          ((m_star : ℝ) * (k_star : ℝ) * v) ^ ((1 : ℝ) / 3) := by
      calc ((C.K_ns : ℝ) * v) ^ ((1 : ℝ) / 3)
          ≤ ((3 * L_KT) * ((m_star : ℝ) * (k_star : ℝ) * v)) ^ ((1 : ℝ) / 3) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
            have hmul := mul_le_mul_of_nonneg_right hKns_le_bucket hv0
            linarith
        _ = (3 * L_KT) ^ ((1 : ℝ) / 3) * ((m_star : ℝ) * (k_star : ℝ) * v) ^ ((1 : ℝ) / 3) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (3 : ℝ) ^ ((1 : ℝ) / 3) * L_KT ^ ((1 : ℝ) / 3) *
              ((m_star : ℝ) * (k_star : ℝ) * v) ^ ((1 : ℝ) / 3) := by
            rw [Real.mul_rpow (by norm_num) hLKT_pos.le]
    calc ((C.K_ns : ℝ) * v) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)
        ≤ ((3 : ℝ) ^ ((1 : ℝ) / 3) * L_KT ^ ((1 : ℝ) / 3) *
            ((m_star : ℝ) * (k_star : ℝ) * v) ^ ((1 : ℝ) / 3)) * (T : ℝ) ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = ((3 : ℝ) ^ ((1 : ℝ) / 3) * L_KT ^ ((1 : ℝ) / 3)) *
            (((m_star : ℝ) * (k_star : ℝ) * v) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) := by
          ring
      _ ≤ ((3 : ℝ) ^ ((1 : ℝ) / 3) * L_KT ^ ((1 : ℝ) / 3)) * ((288 / 5 : ℝ) * R_star C T v) :=
          mul_le_mul_of_nonneg_left hbucket_rate (by positivity)
      _ = (288 / 5 : ℝ) * (3 : ℝ) ^ ((1 : ℝ) / 3) * L_KT ^ ((1 : ℝ) / 3) * R_star C T v := by
          ring
  -- Step 4: Combine Proposition 1 with Steps 1 and 3 and take supremum over ν.
  have hsqrt_L_le : Real.sqrt L_KT ≤ L_KT ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hLKT_gt1.le (by norm_num)
  have hpow_L_mul : L_KT ^ ((1 : ℝ) / 3) * L_KT ^ ((1 : ℝ) / 3) = L_KT ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hLKT_pos]
    norm_num
  haveI : Nonempty (RottingInstance K T v) := ⟨zeroInstance K T hv0⟩
  refine ciSup_le (fun ν => ?_)
  have hup := prop_raw_ucb_upper hK hT hv0 C ν
  have h1 : 36 * Real.sqrt L_KT * Real.sqrt ((K : ℝ) * (T : ℝ)) ≤
      36 * (24 / 5 : ℝ) * L_KT ^ ((2 : ℝ) / 3) * R_star C T v := by
    calc 36 * Real.sqrt L_KT * Real.sqrt ((K : ℝ) * (T : ℝ))
        ≤ 36 * L_KT ^ ((2 : ℝ) / 3) * ((24 / 5 : ℝ) * R_star C T v) := by
          have hnn1 : 0 ≤ 36 * Real.sqrt L_KT := by positivity
          have hnn2 : 0 ≤ Real.sqrt ((K : ℝ) * (T : ℝ)) := by positivity
          have ha : 36 * Real.sqrt L_KT ≤ 36 * L_KT ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left hsqrt_L_le (by norm_num)
          exact mul_le_mul ha hsqrt_KT hnn2 (by positivity)
      _ = 36 * (24 / 5 : ℝ) * L_KT ^ ((2 : ℝ) / 3) * R_star C T v := by ring
  have h2 : 14 * L_KT ^ ((1 : ℝ) / 3) * ((C.K_ns : ℝ) * v) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) ≤
      14 * (288 / 5 : ℝ) * (3 : ℝ) ^ ((1 : ℝ) / 3) * L_KT ^ ((2 : ℝ) / 3) * R_star C T v := by
    calc 14 * L_KT ^ ((1 : ℝ) / 3) * ((C.K_ns : ℝ) * v) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)
        = (14 * L_KT ^ ((1 : ℝ) / 3)) *
            (((C.K_ns : ℝ) * v) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) := by ring
      _ ≤ (14 * L_KT ^ ((1 : ℝ) / 3)) *
            ((288 / 5 : ℝ) * (3 : ℝ) ^ ((1 : ℝ) / 3) * L_KT ^ ((1 : ℝ) / 3) * R_star C T v) :=
          mul_le_mul_of_nonneg_left hnonstat_term (by positivity)
      _ = 14 * (288 / 5 : ℝ) * (3 : ℝ) ^ ((1 : ℝ) / 3) *
            (L_KT ^ ((1 : ℝ) / 3) * L_KT ^ ((1 : ℝ) / 3)) * R_star C T v := by ring
      _ = 14 * (288 / 5 : ℝ) * (3 : ℝ) ^ ((1 : ℝ) / 3) * L_KT ^ ((2 : ℝ) / 3) * R_star C T v := by
          rw [hpow_L_mul]
  have hconst := numeric_main_const
  have hLR_nn : 0 ≤ L_KT ^ ((2 : ℝ) / 3) * R_star C T v := mul_nonneg (by positivity) hR_nonneg
  calc regret C (rawUCB (by omega : 0 < K)) ν
      ≤ 36 * Real.sqrt L_KT * Real.sqrt ((K : ℝ) * (T : ℝ)) +
        14 * L_KT ^ ((1 : ℝ) / 3) * ((C.K_ns : ℝ) * v) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) :=
          hup
    _ ≤ 36 * (24 / 5 : ℝ) * L_KT ^ ((2 : ℝ) / 3) * R_star C T v +
        14 * (288 / 5 : ℝ) * (3 : ℝ) ^ ((1 : ℝ) / 3) * L_KT ^ ((2 : ℝ) / 3) * R_star C T v :=
          add_le_add h1 h2
    _ = (36 * (24 / 5 : ℝ) + 14 * (288 / 5 : ℝ) * (3 : ℝ) ^ ((1 : ℝ) / 3)) *
          (L_KT ^ ((2 : ℝ) / 3) * R_star C T v) := by ring
    _ ≤ 1350 * (L_KT ^ ((2 : ℝ) / 3) * R_star C T v) :=
          mul_le_mul_of_nonneg_right hconst hLR_nn
    _ = 1350 * L_KT ^ ((2 : ℝ) / 3) * R_star C T v := by ring

theorem main_raw_ucb_near_minimax_exp_one {K T : ℕ} {v : ℝ} (hK : 3 ≤ K) (hT : K ≤ T)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (C : BlockPartition K) :
    worstRegret C v (rawUCB (T := T) (by omega : 0 < K)) ≤
      1350 * (Real.log (2 * (K : ℝ) * (T : ℝ))) ^ (1 : ℝ) * R_star C T v := by
  have hL_gt1 : 1 < Real.log (2 * (K : ℝ) * (T : ℝ)) := log_two_KT_gt_one hK hT
  have hpow : (Real.log (2 * (K : ℝ) * (T : ℝ))) ^ ((2 : ℝ) / 3) ≤
      (Real.log (2 * (K : ℝ) * (T : ℝ))) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by norm_num)
  have hR_nn : 0 ≤ R_star C T v :=
    le_trans (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (lemma_stationary_lower hK hT C hv0)
  calc worstRegret C v (rawUCB (T := T) (by omega : 0 < K))
      ≤ 1350 * (Real.log (2 * (K : ℝ) * (T : ℝ))) ^ ((2 : ℝ) / 3) * R_star C T v :=
        main_raw_ucb_near_minimax hK hT hv0 hv1 C
    _ ≤ 1350 * (Real.log (2 * (K : ℝ) * (T : ℝ))) ^ (1 : ℝ) * R_star C T v := by
        gcongr

theorem frl_585_conjecture_proved :
    ∃ (c b : ℝ), 0 < c ∧ 0 ≤ b ∧
      ∀ (K T : ℕ) (hK : 3 ≤ K), K ≤ T → ∀ (C : BlockPartition K) (v : ℝ),
        0 ≤ v → v ≤ 1 →
        worstRegret C v (rawUCB (T := T) (by omega : 0 < K)) ≤
          c * (Real.log (2 * (K : ℝ) * (T : ℝ))) ^ b * R_star C T v :=
  ⟨1350, (2 : ℝ) / 3, by norm_num, by norm_num,
    fun _ _ hK hT C _ hv0 hv1 => main_raw_ucb_near_minimax hK hT hv0 hv1 C⟩

end

-- Section 23: Certified public target statements.

namespace Certificate

def waterFillingAndConcentration : Prop :=
  (∀ (K T : ℕ), 0 < K → 1 ≤ T → ∀ (C : BlockPartition K) (μ : Fin K → Fin T → ℝ),
    (∀ i n, μ i n ∈ Set.Icc (0 : ℝ) 1) → (∀ i, Antitone (μ i)) →
    ∃ (m_star : Fin C.M → ℕ) (θ_star : ℝ),
      (∑ j : Fin C.M, m_star j = T) ∧
      allocSum C μ m_star = J_star C μ ∧
      (∀ m : Fin C.M → ℕ, ∑ j : Fin C.M, m j = T → allocSum C μ m ≤ allocSum C μ m_star) ∧
      θ_star ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ (j : Fin C.M) (n : Fin T), n.val < m_star j → θ_star ≤ barMu C μ j n) ∧
      (∀ (j : Fin C.M) (n : Fin T), m_star j ≤ n.val → barMu C μ j n ≤ θ_star)) ∧
  (∀ (K T : ℕ) (v : ℝ), 1 ≤ K → K ≤ T → ∀ (C : BlockPartition K)
      (π : CausalPolicy K T) (ν : RottingInstance K T v),
    ∑ t : Fin T, (if K ≤ t.val then
        (trajMeasure C π ν).real {h : Hist K T | ¬ goodEventFull C ν.μ t.val t.isLt h}
      else 0) ≤ 1 / (4 * (K : ℝ)))

theorem checkedWaterFillingAndConcentration : waterFillingAndConcentration :=
  ⟨fun _ _ hK hT C _ hμ hant => lemma_water_filling_alloc hK hT C hμ hant,
   fun _ _ _ hK hT C π ν => sum_goodEventFull_compl_le hK hT C π ν⟩

def rawUCBUpperBound : Prop :=
  ∀ (K T : ℕ) (v : ℝ) (hK : 3 ≤ K), K ≤ T → 0 ≤ v →
    ∀ (C : BlockPartition K) (ν : RottingInstance K T v),
    regret C (rawUCB (T := T) (by omega : 0 < K)) ν ≤
      36 * Real.sqrt (Real.log (2 * (K : ℝ) * (T : ℝ))) * Real.sqrt ((K : ℝ) * (T : ℝ)) +
      14 * (Real.log (2 * (K : ℝ) * (T : ℝ))) ^ ((1 : ℝ) / 3) *
        ((C.K_ns : ℝ) * v) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)

theorem checkedRawUCBUpperBound : rawUCBUpperBound :=
  fun _ _ _ hK hT hv C ν => prop_raw_ucb_upper hK hT hv C ν

def gaussianPinskerAndStationaryLower : Prop :=
  (∀ (K T : ℕ) (v : ℝ) (C : BlockPartition K) (π : CausalPolicy K T)
      (ν₀ ν₁ : RottingInstance K T v),
    (∀ i n, ν₀.P i n = gaussianReal (ν₀.μ i n) 1) →
    (∀ i n, ν₁.P i n = gaussianReal (ν₁.μ i n) 1) →
    ∀ (Y : Hist K T → ℝ), Measurable Y → (∀ h, Y h ∈ Set.Icc (0 : ℝ) 1) →
      ∫ h : Hist K T, Y h ∂(trajMeasure C π ν₁) - ∫ h : Hist K T, Y h ∂(trajMeasure C π ν₀) ≤
        Real.sqrt ((1 / 4) * ∫ h : Hist K T, sqDiffSum C ν₀.μ ν₁.μ T le_rfl h
          ∂(trajMeasure C π ν₀))) ∧
  (∀ (K T : ℕ), 3 ≤ K → K ≤ T → ∀ (C : BlockPartition K) (v : ℝ),
    0 ≤ v → (5 / 24 : ℝ) * Real.sqrt ((K : ℝ) * (T : ℝ)) ≤ R_star C T v)

theorem checkedGaussianPinskerAndStationaryLower : gaussianPinskerAndStationaryLower :=
  ⟨fun _ _ _ C π ν₀ ν₁ hG₀ hG₁ _ hY_m hY_I => pinsker_gaussian_traj C π ν₀ ν₁ hG₀ hG₁ hY_m hY_I,
   fun _ _ hK hT C _ hv => lemma_stationary_lower hK hT C hv⟩

def dyadicBucketAndNonstationaryLower : Prop :=
  (∀ (K : ℕ), 3 ≤ K → ∀ (C : BlockPartition K),
    ∃ (m_star k_star : ℕ) (blkEmb : Fin m_star ↪ Fin C.M)
      (armEmb : Fin m_star → Fin k_star ↪ Fin K),
      1 ≤ m_star ∧ 2 ≤ k_star ∧
      (∀ u r, C.block (armEmb u r) = blkEmb u) ∧
      m_star * k_star ≤ C.K_ns ∧
      (C.K_ns : ℝ) < 2 * (Real.log (K : ℝ) / Real.log 2) * ((m_star : ℝ) * (k_star : ℝ))) ∧
  (∀ (K T : ℕ) (v : ℝ), 3 ≤ K → K ≤ T → ∀ (C : BlockPartition K),
    v ≤ 1 →
    ∀ (m_star k_star : ℕ) (blkEmb : Fin m_star ↪ Fin C.M)
      (armEmb : Fin m_star → Fin k_star ↪ Fin K),
      1 ≤ m_star → 2 ≤ k_star →
      (∀ u r, C.block (armEmb u r) = blkEmb u) →
      4 * Real.sqrt ((m_star : ℝ) * (k_star : ℝ) / (T : ℝ)) ≤ v →
      (5 / 288 : ℝ) * ((m_star : ℝ) * (k_star : ℝ) * v) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) ≤
        R_star C T v)

theorem checkedDyadicBucketAndNonstationaryLower : dyadicBucketAndNonstationaryLower :=
  ⟨fun _ hK C => lemma_dyadic_bucket hK C,
   fun _ _ _ hK hT C hv1 _ _ blkEmb armEmb hm1 hk2 harm hv_ge =>
     lemma_nonstationary_lower hK hT C hv1 blkEmb armEmb hm1 hk2 harm hv_ge⟩

def mainNearMinimaxExplicit : Prop :=
  ∀ (K T : ℕ) (hK : 3 ≤ K), K ≤ T → ∀ (C : BlockPartition K) (v : ℝ),
    0 ≤ v → v ≤ 1 →
    worstRegret C v (rawUCB (T := T) (by omega : 0 < K)) ≤
      1350 * (Real.log (2 * (K : ℝ) * (T : ℝ))) ^ ((2 : ℝ) / 3) * R_star C T v

theorem checkedMainNearMinimaxExplicit : mainNearMinimaxExplicit :=
  fun _ _ hK hT C _ hv0 hv1 => main_raw_ucb_near_minimax hK hT hv0 hv1 C

def mainNearMinimaxExpOne : Prop :=
  ∀ (K T : ℕ) (hK : 3 ≤ K), K ≤ T → ∀ (C : BlockPartition K) (v : ℝ),
    0 ≤ v → v ≤ 1 →
    worstRegret C v (rawUCB (T := T) (by omega : 0 < K)) ≤
      1350 * (Real.log (2 * (K : ℝ) * (T : ℝ))) ^ (1 : ℝ) * R_star C T v

theorem checkedMainNearMinimaxExpOne : mainNearMinimaxExpOne :=
  fun _ _ hK hT C _ hv0 hv1 => main_raw_ucb_near_minimax_exp_one hK hT hv0 hv1 C

def mainConjecture : Prop :=
  ∃ (c b : ℝ), 0 < c ∧ 0 ≤ b ∧
    ∀ (K T : ℕ) (hK : 3 ≤ K), K ≤ T → ∀ (C : BlockPartition K) (v : ℝ),
      0 ≤ v → v ≤ 1 →
      worstRegret C v (rawUCB (T := T) (by omega : 0 < K)) ≤
        c * (Real.log (2 * (K : ℝ) * (T : ℝ))) ^ b * R_star C T v

theorem checkedMainConjecture : mainConjecture := frl_585_conjecture_proved

end Certificate

end FrontierRL.RottingRAW585

-- Public target comparisons and axiom reports.
example : FrontierRL.RottingRAW585.Certificate.waterFillingAndConcentration := FrontierRL.RottingRAW585.Certificate.checkedWaterFillingAndConcentration
#print axioms FrontierRL.RottingRAW585.Certificate.checkedWaterFillingAndConcentration
example : FrontierRL.RottingRAW585.Certificate.rawUCBUpperBound := FrontierRL.RottingRAW585.Certificate.checkedRawUCBUpperBound
#print axioms FrontierRL.RottingRAW585.Certificate.checkedRawUCBUpperBound
example : FrontierRL.RottingRAW585.Certificate.gaussianPinskerAndStationaryLower := FrontierRL.RottingRAW585.Certificate.checkedGaussianPinskerAndStationaryLower
#print axioms FrontierRL.RottingRAW585.Certificate.checkedGaussianPinskerAndStationaryLower
example : FrontierRL.RottingRAW585.Certificate.dyadicBucketAndNonstationaryLower := FrontierRL.RottingRAW585.Certificate.checkedDyadicBucketAndNonstationaryLower
#print axioms FrontierRL.RottingRAW585.Certificate.checkedDyadicBucketAndNonstationaryLower
example : FrontierRL.RottingRAW585.Certificate.mainNearMinimaxExplicit := FrontierRL.RottingRAW585.Certificate.checkedMainNearMinimaxExplicit
#print axioms FrontierRL.RottingRAW585.Certificate.checkedMainNearMinimaxExplicit
example : FrontierRL.RottingRAW585.Certificate.mainNearMinimaxExpOne := FrontierRL.RottingRAW585.Certificate.checkedMainNearMinimaxExpOne
#print axioms FrontierRL.RottingRAW585.Certificate.checkedMainNearMinimaxExpOne
example : FrontierRL.RottingRAW585.Certificate.mainConjecture := FrontierRL.RottingRAW585.Certificate.checkedMainConjecture
#print axioms FrontierRL.RottingRAW585.Certificate.checkedMainConjecture

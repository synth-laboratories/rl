import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

-- FrontierRL FRL-578: Exact Regret Exponent of Two-Draw Policy Gradient
-- Standalone formalization proving lim_{T -> infty} log(R_T) / log(T) = 1 - Lambda / (K * eta)
-- for every K >= 3, bounded Borel reward laws on [-1, 1] with strictly decreasing means,
-- d in {1, 1/2}, finite Lambda, and eta > Lambda / K.

section Stage1

namespace FrontierRL.TwoDrawPG578

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal BigOperators

noncomputable section

-- Section 1.0: Verbatim Problem Instance and Basic Definitions

structure Instance where
  K : ℕ
  hK : 3 ≤ K
  ν : Fin K → Measure ℝ
  hprob : ∀ a, IsProbabilityMeasure (ν a)
  hsupp : ∀ a, ν a (Set.Icc (-1 : ℝ) 1)ᶜ = 0
  hmean : StrictAnti (fun a : Fin K => ∫ x, x ∂(ν a))
  d : ℝ
  hd : d = 1 ∨ d = (1 : ℝ) / 2
  η : ℝ
  hη_pos : 0 < η

attribute [instance] Instance.hprob

namespace Instance

variable (inst : Instance)

lemma K_pos : 0 < inst.K := by have := inst.hK; omega

lemma K_cast_pos : (0 : ℝ) < (inst.K : ℝ) := by exact_mod_cast inst.K_pos

def arm0 : Fin inst.K := ⟨0, inst.K_pos⟩

def arm1 : Fin inst.K := ⟨1, by have := inst.hK; omega⟩

def armMean (a : Fin inst.K) : ℝ := ∫ x, x ∂(inst.ν a)

def s : ℝ := inst.η * inst.d / 2

def B : ℝ := inst.η * inst.d

lemma d_pos : 0 < inst.d := by
  rcases inst.hd with h | h <;> linarith

lemma d_le_one : inst.d ≤ 1 := by
  rcases inst.hd with h | h <;> linarith

lemma s_pos : 0 < inst.s := by
  unfold s
  have := inst.hη_pos
  have := inst.d_pos
  positivity

lemma B_pos : 0 < inst.B := by
  unfold B
  have := inst.hη_pos
  have := inst.d_pos
  positivity

lemma B_eq_two_s : inst.B = 2 * inst.s := by
  unfold B s
  ring

lemma ae_mem_Icc (a : Fin inst.K) : ∀ᵐ x ∂(inst.ν a), x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [ae_iff]
  exact inst.hsupp a

lemma ae_abs_le_one (a : Fin inst.K) : ∀ᵐ x ∂(inst.ν a), |x| ≤ 1 := by
  filter_upwards [inst.ae_mem_Icc a] with x hx
  exact abs_le.mpr hx

lemma integrable_id (a : Fin inst.K) : Integrable (fun x : ℝ => x) (inst.ν a) := by
  refine Integrable.of_bound (aestronglyMeasurable_id) 1 ?_
  filter_upwards [inst.ae_abs_le_one a] with x hx
  simpa [Real.norm_eq_abs] using hx

lemma armMean_mem_Icc (a : Fin inst.K) : inst.armMean a ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor
  · have h1 : ∫ _ : ℝ, (-1 : ℝ) ∂(inst.ν a) = -1 := by simp
    rw [← h1]
    refine integral_mono_ae (integrable_const _) (inst.integrable_id a) ?_
    filter_upwards [inst.ae_mem_Icc a] with x hx
    exact hx.1
  · have h1 : ∫ _ : ℝ, (1 : ℝ) ∂(inst.ν a) = 1 := by simp
    rw [← h1]
    refine integral_mono_ae (inst.integrable_id a) (integrable_const _) ?_
    filter_upwards [inst.ae_mem_Icc a] with x hx
    exact hx.2

lemma abs_armMean_le_one (a : Fin inst.K) : |inst.armMean a| ≤ 1 :=
  abs_le.mpr (inst.armMean_mem_Icc a)

lemma armMean_lt_of_lt {i j : Fin inst.K} (hij : i < j) :
    inst.armMean j < inst.armMean i :=
  inst.hmean hij

def strictPairs : Finset (Fin inst.K × Fin inst.K) :=
  Finset.univ.filter (fun p => p.1 < p.2)

lemma strictPairs_nonempty : inst.strictPairs.Nonempty := by
  refine ⟨(inst.arm0, inst.arm1), ?_⟩
  simp [strictPairs, arm0, arm1]

def DeltaMin : ℝ :=
  inst.strictPairs.inf' inst.strictPairs_nonempty (fun p => inst.armMean p.1 - inst.armMean p.2)

lemma DeltaMin_le {i j : Fin inst.K} (hij : i < j) :
    inst.DeltaMin ≤ inst.armMean i - inst.armMean j :=
  Finset.inf'_le (f := fun p : Fin inst.K × Fin inst.K => inst.armMean p.1 - inst.armMean p.2)
    (show (i, j) ∈ inst.strictPairs by simp [strictPairs, hij])

lemma DeltaMin_pos : 0 < inst.DeltaMin := by
  unfold DeltaMin
  rw [Finset.lt_inf'_iff]
  intro p hp
  simp only [strictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  linarith [inst.armMean_lt_of_lt hp]

lemma DeltaMin_le_two : inst.DeltaMin ≤ 2 := by
  have hle := inst.DeltaMin_le (i := inst.arm0) (j := inst.arm1) (by simp [arm0, arm1])
  have h0 := inst.armMean_mem_Icc inst.arm0
  have h1 := inst.armMean_mem_Icc inst.arm1
  linarith [h0.2, h1.1]

-- Softmax policy and non-diagonal pair probabilities

def softmaxZ (θ : Fin inst.K → ℝ) : ℝ := ∑ a : Fin inst.K, Real.exp (θ a)

lemma softmaxZ_pos (θ : Fin inst.K → ℝ) : 0 < inst.softmaxZ θ :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) (Finset.univ_nonempty_iff.mpr ⟨inst.arm0⟩)

def softmax (θ : Fin inst.K → ℝ) (a : Fin inst.K) : ℝ :=
  Real.exp (θ a) / inst.softmaxZ θ

lemma softmax_pos (θ : Fin inst.K → ℝ) (a : Fin inst.K) : 0 < inst.softmax θ a :=
  div_pos (Real.exp_pos _) (inst.softmaxZ_pos θ)

lemma softmax_nonneg (θ : Fin inst.K → ℝ) (a : Fin inst.K) : 0 ≤ inst.softmax θ a :=
  (inst.softmax_pos θ a).le

lemma sum_softmax (θ : Fin inst.K → ℝ) : ∑ a : Fin inst.K, inst.softmax θ a = 1 := by
  unfold softmax
  rw [← Finset.sum_div]
  exact div_self (inst.softmaxZ_pos θ).ne'

lemma softmax_lt_one (θ : Fin inst.K → ℝ) (a : Fin inst.K) : inst.softmax θ a < 1 := by
  have hsum := inst.sum_softmax θ
  have hsplit : ∑ b : Fin inst.K, inst.softmax θ b =
      inst.softmax θ a + ∑ b ∈ Finset.univ.erase a, inst.softmax θ b := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hother : ∃ b : Fin inst.K, b ≠ a := by
    by_cases ha : a = inst.arm0
    · exact ⟨inst.arm1, by rw [ha]; simp [arm0, arm1]⟩
    · exact ⟨inst.arm0, fun h => ha h.symm⟩
  obtain ⟨b, hb⟩ := hother
  have hpos : 0 < ∑ c ∈ Finset.univ.erase a, inst.softmax θ c :=
    Finset.sum_pos (fun c _ => inst.softmax_pos θ c)
      ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩⟩
  linarith

def pNonDiag (θ : Fin inst.K → ℝ) : ℝ :=
  1 - ∑ a : Fin inst.K, (inst.softmax θ a) ^ 2

lemma pNonDiag_eq_sum (θ : Fin inst.K → ℝ) :
    inst.pNonDiag θ =
      ∑ a : Fin inst.K, ∑ b : Fin inst.K,
        if a ≠ b then inst.softmax θ a * inst.softmax θ b else 0 := by
  have h1 : (1 : ℝ) = ∑ a : Fin inst.K, ∑ b : Fin inst.K, inst.softmax θ a * inst.softmax θ b := by
    rw [← Finset.sum_mul_sum, inst.sum_softmax, one_mul]
  have hdiag : ∑ a : Fin inst.K, (inst.softmax θ a) ^ 2 =
      ∑ a : Fin inst.K, ∑ b : Fin inst.K,
        if a = b then inst.softmax θ a * inst.softmax θ b else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [sq]
  unfold pNonDiag
  rw [h1, hdiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a = b <;> simp [hab]

lemma pNonDiag_pos (θ : Fin inst.K → ℝ) : 0 < inst.pNonDiag θ := by
  rw [inst.pNonDiag_eq_sum]
  have hle : inst.softmax θ inst.arm0 * inst.softmax θ inst.arm1 ≤
      ∑ a : Fin inst.K, ∑ b : Fin inst.K,
        if a ≠ b then inst.softmax θ a * inst.softmax θ b else 0 := by
    have hinner : inst.softmax θ inst.arm0 * inst.softmax θ inst.arm1 ≤
        ∑ b : Fin inst.K,
          if inst.arm0 ≠ b then inst.softmax θ inst.arm0 * inst.softmax θ b else 0 := by
      have := Finset.single_le_sum (f := fun b =>
          if inst.arm0 ≠ b then inst.softmax θ inst.arm0 * inst.softmax θ b else 0)
        (fun b _ => by
          dsimp only
          split_ifs
          · exact mul_nonneg (inst.softmax_nonneg θ _) (inst.softmax_nonneg θ _)
          · exact le_rfl) (Finset.mem_univ inst.arm1)
      simpa [arm0, arm1] using this
    exact le_trans hinner (Finset.single_le_sum (f := fun a =>
        ∑ b : Fin inst.K, if a ≠ b then inst.softmax θ a * inst.softmax θ b else 0)
      (fun a _ => Finset.sum_nonneg fun b _ => by
        split_ifs
        · exact mul_nonneg (inst.softmax_nonneg θ _) (inst.softmax_nonneg θ _)
        · exact le_rfl)
      (Finset.mem_univ inst.arm0))
  have hpos : 0 < inst.softmax θ inst.arm0 * inst.softmax θ inst.arm1 :=
    mul_pos (inst.softmax_pos θ _) (inst.softmax_pos θ _)
  linarith

lemma pNonDiag_lt_one (θ : Fin inst.K → ℝ) : inst.pNonDiag θ < 1 := by
  unfold pNonDiag
  have hpos : 0 < ∑ a : Fin inst.K, (inst.softmax θ a) ^ 2 :=
    Finset.sum_pos (fun a _ => sq_pos_of_pos (inst.softmax_pos θ a))
      (Finset.univ_nonempty_iff.mpr ⟨inst.arm0⟩)
  linarith

def pairProb (θ : Fin inst.K → ℝ) (a b : Fin inst.K) : ℝ :=
  if a ≠ b then inst.softmax θ a * inst.softmax θ b / inst.pNonDiag θ else 0

lemma pairProb_nonneg (θ : Fin inst.K → ℝ) (a b : Fin inst.K) : 0 ≤ inst.pairProb θ a b := by
  unfold pairProb
  split_ifs
  · exact div_nonneg (mul_nonneg (inst.softmax_nonneg θ a) (inst.softmax_nonneg θ b))
      (inst.pNonDiag_pos θ).le
  · exact le_rfl

lemma sum_pairProb (θ : Fin inst.K → ℝ) :
    ∑ a : Fin inst.K, ∑ b : Fin inst.K, inst.pairProb θ a b = 1 := by
  unfold pairProb
  have h : ∑ a : Fin inst.K, ∑ b : Fin inst.K,
      (if a ≠ b then inst.softmax θ a * inst.softmax θ b / inst.pNonDiag θ else 0) =
      (∑ a : Fin inst.K, ∑ b : Fin inst.K,
        if a ≠ b then inst.softmax θ a * inst.softmax θ b else 0) / inst.pNonDiag θ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  rw [h, ← inst.pNonDiag_eq_sum]
  exact div_self (inst.pNonDiag_pos θ).ne'

lemma pairProb_eq_exp_ratio {θ : Fin inst.K → ℝ} {a b : Fin inst.K} (hab : a ≠ b) :
    inst.pairProb θ a b =
      Real.exp (θ a + θ b) /
        ∑ u : Fin inst.K, ∑ v : Fin inst.K, if u ≠ v then Real.exp (θ u + θ v) else 0 := by
  unfold pairProb
  rw [if_pos hab, inst.pNonDiag_eq_sum]
  unfold softmax
  have hZ := (inst.softmaxZ_pos θ).ne'
  have hnum : Real.exp (θ a) / inst.softmaxZ θ * (Real.exp (θ b) / inst.softmaxZ θ) =
      Real.exp (θ a + θ b) / (inst.softmaxZ θ) ^ 2 := by
    rw [Real.exp_add]; ring
  have hden : ∑ u : Fin inst.K, ∑ v : Fin inst.K,
      (if u ≠ v then Real.exp (θ u) / inst.softmaxZ θ * (Real.exp (θ v) / inst.softmaxZ θ)
       else 0) =
      (∑ u : Fin inst.K, ∑ v : Fin inst.K, if u ≠ v then Real.exp (θ u + θ v) else 0) /
        (inst.softmaxZ θ) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · rw [Real.exp_add]; ring
    · simp
  rw [hnum, hden, div_div_div_cancel_right₀ (pow_ne_zero 2 hZ)]

lemma measurable_softmaxZ : Measurable inst.softmaxZ := by
  unfold softmaxZ
  exact Finset.measurable_sum _ fun a _ => Real.continuous_exp.measurable.comp (measurable_pi_apply a)

lemma measurable_softmax (a : Fin inst.K) : Measurable (fun θ => inst.softmax θ a) :=
  (Real.continuous_exp.measurable.comp (measurable_pi_apply a)).div inst.measurable_softmaxZ

lemma measurable_pNonDiag : Measurable inst.pNonDiag := by
  unfold pNonDiag
  exact measurable_const.sub (Finset.measurable_sum _ fun a _ =>
    (inst.measurable_softmax a).pow_const 2)

lemma measurable_pairProb (a b : Fin inst.K) : Measurable (fun θ => inst.pairProb θ a b) := by
  unfold pairProb
  by_cases hab : a ≠ b
  · simp [hab]
    exact ((inst.measurable_softmax a).mul (inst.measurable_softmax b)).div inst.measurable_pNonDiag
  · simp [hab]

-- Step type, logit dynamics, and zero-sum invariant

abbrev Step (K : ℕ) := (Fin K × Fin K) × (ℝ × ℝ)

def defaultStep : Step inst.K := ((inst.arm0, inst.arm0), (0, 0))

def ValidStep (z : Step inst.K) : Prop :=
  z.2.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ z.2.2 ∈ Set.Icc (-1 : ℝ) 1

lemma validStep_default : inst.ValidStep inst.defaultStep := by
  simp [ValidStep, defaultStep]

def stepDelta (z : Step inst.K) (a : Fin inst.K) : ℝ :=
  (if a = z.1.1 then inst.s * (z.2.1 - z.2.2) else 0) -
    (if a = z.1.2 then inst.s * (z.2.1 - z.2.2) else 0)

lemma stepDelta_diag {z : Step inst.K} (h : z.1.1 = z.1.2) (a : Fin inst.K) :
    inst.stepDelta z a = 0 := by
  unfold stepDelta
  rw [h, sub_self]

lemma sum_stepDelta (z : Step inst.K) : ∑ a : Fin inst.K, inst.stepDelta z a = 0 := by
  unfold stepDelta
  rw [Finset.sum_sub_distrib]
  simp

lemma abs_stepDelta_le {z : Step inst.K} (hz : inst.ValidStep z) (a : Fin inst.K) :
    |inst.stepDelta z a| ≤ inst.B := by
  have hdiff : |z.2.1 - z.2.2| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  have hs := inst.s_pos.le
  unfold stepDelta
  by_cases h1 : a = z.1.1 <;> by_cases h2 : a = z.1.2
  · rw [if_pos h1, if_pos h2, sub_self, abs_zero]
    exact inst.B_pos.le
  · rw [if_pos h1, if_neg h2, sub_zero, abs_mul, abs_of_nonneg hs]
    calc inst.s * |z.2.1 - z.2.2| ≤ inst.s * 2 := by nlinarith
      _ = inst.B := by rw [inst.B_eq_two_s]; ring
  · rw [if_neg h1, if_pos h2, zero_sub, abs_neg, abs_mul, abs_of_nonneg hs]
    calc inst.s * |z.2.1 - z.2.2| ≤ inst.s * 2 := by nlinarith
      _ = inst.B := by rw [inst.B_eq_two_s]; ring
  · rw [if_neg h1, if_neg h2, sub_self, abs_zero]
    exact inst.B_pos.le

lemma measurable_stepDelta (a : Fin inst.K) : Measurable (fun z : Step inst.K => inst.stepDelta z a) := by
  unfold stepDelta
  have hdiff : Measurable (fun z : Step inst.K => inst.s * (z.2.1 - z.2.2)) :=
    measurable_const.mul ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd))
  have hs1 : MeasurableSet {z : Step inst.K | a = z.1.1} := by
    have heq : {z : Step inst.K | a = z.1.1} = (fun z : Step inst.K => z.1.1) ⁻¹' {a} := by
      ext z; simp [eq_comm]
    rw [heq]
    exact (measurableSet_singleton a).preimage (measurable_fst.comp measurable_fst)
  have hs2 : MeasurableSet {z : Step inst.K | a = z.1.2} := by
    have heq : {z : Step inst.K | a = z.1.2} = (fun z : Step inst.K => z.1.2) ⁻¹' {a} := by
      ext z; simp [eq_comm]
    rw [heq]
    exact (measurableSet_singleton a).preimage (measurable_snd.comp measurable_fst)
  exact (Measurable.ite hs1 hdiff measurable_const).sub (Measurable.ite hs2 hdiff measurable_const)

def trajTheta (θ₀ : Fin inst.K → ℝ) (ω : ℕ → Step inst.K) : ℕ → Fin inst.K → ℝ
  | 0 => θ₀
  | t + 1 => fun a => trajTheta θ₀ ω t a + inst.stepDelta (ω (t + 1)) a

lemma trajTheta_eq_sum (θ₀ : Fin inst.K → ℝ) (ω : ℕ → Step inst.K) (t : ℕ) (a : Fin inst.K) :
    inst.trajTheta θ₀ ω t a = θ₀ a + ∑ r ∈ Finset.range t, inst.stepDelta (ω (r + 1)) a := by
  induction t with
  | zero => simp [trajTheta]
  | succ t ih =>
    simp only [trajTheta, ih, Finset.sum_range_succ]
    ring

lemma sum_trajTheta {θ₀ : Fin inst.K → ℝ} (h0 : ∑ a : Fin inst.K, θ₀ a = 0)
    (ω : ℕ → Step inst.K) (t : ℕ) :
    ∑ a : Fin inst.K, inst.trajTheta θ₀ ω t a = 0 := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    simp only [trajTheta, Finset.sum_add_distrib, inst.sum_stepDelta, add_zero]
    exact ih

def Dgap (θ : Fin inst.K → ℝ) : ℝ :=
  (Finset.univ.filter (fun j : Fin inst.K => inst.arm0 < j)).sup'
    ⟨inst.arm1, by simp [arm0, arm1]⟩ θ - θ inst.arm0

-- Section 1.1: Pair MGF, lambda(i, j), Ultrametric Lemma 1.2, and Corollary 1.3

def pairMGF (i j : Fin inst.K) (u : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, Real.exp (-u * (p.1 - p.2)) ∂((inst.ν i).prod (inst.ν j))

lemma ae_prod_mem_Icc (i j : Fin inst.K) :
    ∀ᵐ p : ℝ × ℝ ∂((inst.ν i).prod (inst.ν j)),
      p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1 : ∀ᵐ p : ℝ × ℝ ∂((inst.ν i).prod (inst.ν j)), p.1 ∈ Set.Icc (-1 : ℝ) 1 :=
    Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (inst.ae_mem_Icc i)
  have h2 : ∀ᵐ p : ℝ × ℝ ∂((inst.ν i).prod (inst.ν j)), p.2 ∈ Set.Icc (-1 : ℝ) 1 :=
    Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (inst.ae_mem_Icc j)
  exact h1.and h2

lemma integrable_exp_arm (a : Fin inst.K) (u : ℝ) :
    Integrable (fun x : ℝ => Real.exp (u * x)) (inst.ν a) := by
  refine Integrable.of_bound
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (Real.exp |u|) ?_
  filter_upwards [inst.ae_abs_le_one a] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc u * x ≤ |u * x| := le_abs_self _
    _ = |u| * |x| := abs_mul u x
    _ ≤ |u| * 1 := mul_le_mul_of_nonneg_left hx (abs_nonneg u)
    _ = |u| := mul_one _

lemma integrable_exp_pair (i j : Fin inst.K) (u : ℝ) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-u * (p.1 - p.2))) ((inst.ν i).prod (inst.ν j)) := by
  refine Integrable.of_bound
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_fst.sub continuous_snd))).aestronglyMeasurable
    (Real.exp (2 * |u|)) ?_
  filter_upwards [inst.ae_prod_mem_Icc i j] with p hp
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have hdiff : |p.1 - p.2| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  calc -u * (p.1 - p.2) ≤ |-u * (p.1 - p.2)| := le_abs_self _
    _ = |u| * |p.1 - p.2| := by rw [abs_mul, abs_neg]
    _ ≤ |u| * 2 := mul_le_mul_of_nonneg_left hdiff (abs_nonneg u)
    _ = 2 * |u| := by ring

lemma pairMGF_eq_mul (i j : Fin inst.K) (u : ℝ) :
    inst.pairMGF i j u =
      (∫ x, Real.exp (-u * x) ∂(inst.ν i)) * (∫ y, Real.exp (u * y) ∂(inst.ν j)) := by
  unfold pairMGF
  have hfun : (fun p : ℝ × ℝ => Real.exp (-u * (p.1 - p.2))) =
      (fun p : ℝ × ℝ => Real.exp (-u * p.1) * Real.exp (u * p.2)) := by
    ext p
    rw [← Real.exp_add]
    congr 1; ring
  rw [hfun]
  exact MeasureTheory.integral_prod_mul (fun x => Real.exp (-u * x)) (fun y => Real.exp (u * y))

lemma pairMGF_zero (i j : Fin inst.K) : inst.pairMGF i j 0 = 1 := by
  simp [pairMGF]

lemma pairMGF_pos (i j : Fin inst.K) (u : ℝ) : 0 < inst.pairMGF i j u := by
  unfold pairMGF
  have hle : ∫ _ : ℝ × ℝ, Real.exp (-(2 * |u|)) ∂((inst.ν i).prod (inst.ν j)) ≤
      ∫ p : ℝ × ℝ, Real.exp (-u * (p.1 - p.2)) ∂((inst.ν i).prod (inst.ν j)) := by
    refine integral_mono_ae (integrable_const _) (inst.integrable_exp_pair i j u) ?_
    filter_upwards [inst.ae_prod_mem_Icc i j] with p hp
    apply Real.exp_le_exp.mpr
    have hdiff : |p.1 - p.2| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    have habs : |-u * (p.1 - p.2)| ≤ 2 * |u| := by
      rw [abs_mul, abs_neg]
      nlinarith [abs_nonneg u]
    linarith [(abs_le.mp habs).1]
  have hconst : ∫ _ : ℝ × ℝ, Real.exp (-(2 * |u|)) ∂((inst.ν i).prod (inst.ν j)) =
      Real.exp (-(2 * |u|)) := by simp
  linarith [Real.exp_pos (-(2 * |u|))]

lemma pairMGF_continuous (i j : Fin inst.K) : Continuous (inst.pairMGF i j) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  set M := Real.exp (2 * (|u| + 1)) with hM_def
  have hM_pos : 0 < M := Real.exp_pos _
  refine ⟨min 1 (ε / (4 * M)), lt_min one_pos (div_pos hε (by positivity)), fun v hv => ?_⟩
  rw [Real.dist_eq] at hv ⊢
  have hv1 : |v - u| < 1 := lt_of_lt_of_le hv (min_le_left _ _)
  have hv2 : |v - u| < ε / (4 * M) := lt_of_lt_of_le hv (min_le_right _ _)
  have habs_v : |v| ≤ |u| + 1 := by
    have := abs_sub_abs_le_abs_sub v u
    linarith
  have hdiff_int : |inst.pairMGF i j v - inst.pairMGF i j u| ≤
      ∫ p : ℝ × ℝ, |Real.exp (-v * (p.1 - p.2)) - Real.exp (-u * (p.1 - p.2))|
        ∂((inst.ν i).prod (inst.ν j)) := by
    unfold pairMGF
    rw [← integral_sub (inst.integrable_exp_pair i j v) (inst.integrable_exp_pair i j u)]
    exact abs_integral_le_integral_abs
  have hbound : ∫ p : ℝ × ℝ, |Real.exp (-v * (p.1 - p.2)) - Real.exp (-u * (p.1 - p.2))|
      ∂((inst.ν i).prod (inst.ν j)) ≤ 2 * M * |v - u| := by
    have hconst : ∫ _ : ℝ × ℝ, (2 * M * |v - u|) ∂((inst.ν i).prod (inst.ν j)) =
        2 * M * |v - u| := by simp
    rw [← hconst]
    refine integral_mono_ae
      ((inst.integrable_exp_pair i j v).sub (inst.integrable_exp_pair i j u)).abs
      (integrable_const _) ?_
    filter_upwards [inst.ae_prod_mem_Icc i j] with p hp
    have hd : |p.1 - p.2| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    set a := -v * (p.1 - p.2)
    set b := -u * (p.1 - p.2)
    have ha : a ≤ 2 * (|u| + 1) := by
      calc a ≤ |a| := le_abs_self _
        _ = |v| * |p.1 - p.2| := by rw [abs_mul, abs_neg]
        _ ≤ (|u| + 1) * 2 := mul_le_mul habs_v hd (abs_nonneg _) (by positivity)
        _ = 2 * (|u| + 1) := by ring
    have hb : b ≤ 2 * (|u| + 1) := by
      calc b ≤ |b| := le_abs_self _
        _ = |u| * |p.1 - p.2| := by rw [abs_mul, abs_neg]
        _ ≤ (|u| + 1) * 2 := mul_le_mul (by linarith) hd (abs_nonneg _) (by positivity)
        _ = 2 * (|u| + 1) := by ring
    have hexp_lip : |Real.exp a - Real.exp b| ≤ M * |a - b| := by
      rcases le_total a b with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hle)),
            abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, neg_sub]
        have h1 : Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := by
          rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
        have h2 : 1 - Real.exp (a - b) ≤ b - a := by
          linarith [Real.add_one_le_exp (a - b)]
        have h3 : Real.exp b ≤ M := Real.exp_le_exp.mpr hb
        rw [h1]
        calc Real.exp b * (1 - Real.exp (a - b)) ≤ Real.exp b * (b - a) :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
          _ ≤ M * (b - a) := mul_le_mul_of_nonneg_right h3 (by linarith)
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)),
            abs_of_nonneg (sub_nonneg.mpr hle)]
        have h1 : Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (b - a)) := by
          rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
        have h2 : 1 - Real.exp (b - a) ≤ a - b := by
          linarith [Real.add_one_le_exp (b - a)]
        have h3 : Real.exp a ≤ M := Real.exp_le_exp.mpr ha
        rw [h1]
        calc Real.exp a * (1 - Real.exp (b - a)) ≤ Real.exp a * (a - b) :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
          _ ≤ M * (a - b) := mul_le_mul_of_nonneg_right h3 (by linarith)
    have hab_diff : |a - b| ≤ 2 * |v - u| := by
      have : a - b = -(v - u) * (p.1 - p.2) := by ring
      rw [this, abs_mul, abs_neg]
      nlinarith [abs_nonneg (v - u)]
    calc |Real.exp a - Real.exp b| ≤ M * |a - b| := hexp_lip
      _ ≤ M * (2 * |v - u|) := mul_le_mul_of_nonneg_left hab_diff hM_pos.le
      _ = 2 * M * |v - u| := by ring
  have hfinal : 2 * M * |v - u| < ε := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * M)).mp hv2
    linarith [abs_nonneg (v - u)]
  linarith

lemma prod_ne_zero_pos {i j : Fin inst.K} (hij : i < j) :
    ((inst.ν i).prod (inst.ν j)) {p : ℝ × ℝ | p.1 ≠ p.2} ≠ 0 := by
  intro hzero
  have hae : ∀ᵐ p : ℝ × ℝ ∂((inst.ν i).prod (inst.ν j)), p.1 = p.2 := by
    rw [ae_iff]
    simpa [Set.compl_setOf] using hzero
  have hint_eq : ∫ p : ℝ × ℝ, (p.1 - p.2) ∂((inst.ν i).prod (inst.ν j)) = 0 := by
    have h0 : ∀ᵐ p : ℝ × ℝ ∂((inst.ν i).prod (inst.ν j)), p.1 - p.2 = 0 := by
      filter_upwards [hae] with p hp; linarith
    rw [integral_congr_ae h0, integral_zero]
  have hint_sub : ∫ p : ℝ × ℝ, (p.1 - p.2) ∂((inst.ν i).prod (inst.ν j)) =
      inst.armMean i - inst.armMean j := by
    have h1 : Integrable (fun p : ℝ × ℝ => p.1) ((inst.ν i).prod (inst.ν j)) :=
      (inst.integrable_id i).comp_fst (inst.ν j)
    have h2 : Integrable (fun p : ℝ × ℝ => p.2) ((inst.ν i).prod (inst.ν j)) :=
      (inst.integrable_id j).comp_snd (inst.ν i)
    rw [integral_sub h1 h2, MeasureTheory.integral_prod _ h1, MeasureTheory.integral_prod _ h2]
    simp [armMean]
  linarith [inst.armMean_lt_of_lt hij]

lemma integral_lt_of_ae_le_of_pos_measure {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : ∀ᵐ x ∂μ, f x ≤ g x) (hpos : μ {x | f x < g x} ≠ 0) :
    ∫ x, f x ∂μ < ∫ x, g x ∂μ := by
  rw [← sub_pos, ← integral_sub hg hf]
  have hnn : ∀ᵐ x ∂μ, 0 ≤ g x - f x := by
    filter_upwards [hle] with x hx; linarith
  have hpos_sub : μ {x | 0 < g x - f x} ≠ 0 := by
    convert hpos using 2; ext x; simp [sub_pos]
  by_contra hle0
  push_neg at hle0
  have heq0 : ∫ x, (g x - f x) ∂μ = 0 :=
    le_antisymm hle0 (integral_nonneg_of_ae hnn)
  have hae0 : (fun x => g x - f x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn (hg.sub hf)).mp heq0
  apply hpos_sub
  refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hae0)
  simp only [Set.mem_setOf_eq, Pi.zero_apply] at hx ⊢
  linarith

lemma pairMGF_strictConvex {i j : Fin inst.K} (hij : i < j) :
    StrictConvexOn ℝ Set.univ (inst.pairMGF i j) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab => ?_⟩
  unfold pairMGF
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((inst.integrable_exp_pair i j u).const_mul a)
        ((inst.integrable_exp_pair i j v).const_mul b)]
  refine integral_lt_of_ae_le_of_pos_measure
    (inst.integrable_exp_pair i j (a * u + b * v))
    (((inst.integrable_exp_pair i j u).const_mul a).add
      ((inst.integrable_exp_pair i j v).const_mul b)) ?_ ?_
  · refine Eventually.of_forall fun p => ?_
    have hconv := convexOn_exp.2 (Set.mem_univ (-u * (p.1 - p.2)))
      (Set.mem_univ (-v * (p.1 - p.2))) ha.le hb.le hab
    have harg : a * (-u * (p.1 - p.2)) + b * (-v * (p.1 - p.2)) =
        -(a * u + b * v) * (p.1 - p.2) := by ring
    simpa only [smul_eq_mul, harg] using hconv
  · intro hzero
    apply inst.prod_ne_zero_pos hij
    refine measure_mono_null (fun p hp => ?_) hzero
    simp only [Set.mem_setOf_eq] at hp ⊢
    have hne : -u * (p.1 - p.2) ≠ -v * (p.1 - p.2) := by
      intro heq
      have hsub : (v - u) * (p.1 - p.2) = 0 := by linarith
      rcases mul_eq_zero.mp hsub with h1 | h2
      · exact huv (by linarith)
      · exact hp (by linarith)
    have hsc := strictConvexOn_exp.2 (Set.mem_univ (-u * (p.1 - p.2)))
      (Set.mem_univ (-v * (p.1 - p.2))) hne ha hb hab
    have harg : a * (-u * (p.1 - p.2)) + b * (-v * (p.1 - p.2)) =
        -(a * u + b * v) * (p.1 - p.2) := by ring
    simpa only [smul_eq_mul, harg] using hsc

lemma pairMGF_lt_one_near_zero {i j : Fin inst.K} (hij : i < j) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ inst.pairMGF i j u₀ < 1 := by
  set δ := inst.armMean i - inst.armMean j
  have hδ : 0 < δ := sub_pos.mpr (inst.armMean_lt_of_lt hij)
  set u₀ := min ((1 : ℝ) / 4) (δ / 16)
  have hu₀_pos : 0 < u₀ := lt_min (by norm_num) (by positivity)
  have hu₀_le : u₀ ≤ 1 / 4 := min_le_left _ _
  have hu₀_δ : u₀ ≤ δ / 16 := min_le_right _ _
  refine ⟨u₀, hu₀_pos, ?_⟩
  have hbound : ∀ t : ℝ, |t| ≤ 1 → Real.exp t ≤ 1 + t + t ^ 2 := by
    intro t ht
    have h1 := Real.exp_bound (x := t) (n := 2) ht (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, sq_abs] at h1
    have h3 : Real.exp t - (1 + t) ≤ t ^ 2 * ((3 : ℝ) / (2 * 2)) := by
      have h2 := (abs_le.mp h1).2
      norm_num at h2 ⊢
      exact h2
    nlinarith [sq_nonneg t]
  have hle_int : inst.pairMGF i j u₀ ≤
      ∫ p : ℝ × ℝ, (1 - u₀ * (p.1 - p.2) + 4 * u₀ ^ 2) ∂((inst.ν i).prod (inst.ν j)) := by
    unfold pairMGF
    have h1 : Integrable (fun p : ℝ × ℝ => p.1 - p.2) ((inst.ν i).prod (inst.ν j)) :=
      ((inst.integrable_id i).comp_fst (inst.ν j)).sub ((inst.integrable_id j).comp_snd (inst.ν i))
    have hint_rhs : Integrable (fun p : ℝ × ℝ => 1 - u₀ * (p.1 - p.2) + 4 * u₀ ^ 2)
        ((inst.ν i).prod (inst.ν j)) :=
      ((integrable_const _).sub (h1.const_mul u₀)).add (integrable_const _)
    refine integral_mono_ae (inst.integrable_exp_pair i j u₀) hint_rhs ?_
    filter_upwards [inst.ae_prod_mem_Icc i j] with p hp
    have hd : |p.1 - p.2| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    have ht : |-u₀ * (p.1 - p.2)| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_pos hu₀_pos]
      nlinarith
    have hexp := hbound (-u₀ * (p.1 - p.2)) ht
    have hsq : (-u₀ * (p.1 - p.2)) ^ 2 ≤ 4 * u₀ ^ 2 := by
      have hsqd : (p.1 - p.2) ^ 2 ≤ 4 := by
        have h1' : (p.1 - p.2) ^ 2 = |p.1 - p.2| ^ 2 := (sq_abs _).symm
        nlinarith [abs_nonneg (p.1 - p.2)]
      nlinarith [sq_nonneg u₀]
    linarith
  have heval : ∫ p : ℝ × ℝ, (1 - u₀ * (p.1 - p.2) + 4 * u₀ ^ 2)
      ∂((inst.ν i).prod (inst.ν j)) = 1 - u₀ * δ + 4 * u₀ ^ 2 := by
    have h1 : Integrable (fun p : ℝ × ℝ => p.1) ((inst.ν i).prod (inst.ν j)) :=
      (inst.integrable_id i).comp_fst (inst.ν j)
    have h2 : Integrable (fun p : ℝ × ℝ => p.2) ((inst.ν i).prod (inst.ν j)) :=
      (inst.integrable_id j).comp_snd (inst.ν i)
    have h12 : Integrable (fun p : ℝ × ℝ => p.1 - p.2) ((inst.ν i).prod (inst.ν j)) := h1.sub h2
    have hmul : Integrable (fun p : ℝ × ℝ => u₀ * (p.1 - p.2)) ((inst.ν i).prod (inst.ν j)) :=
      h12.const_mul u₀
    have hsub : Integrable (fun p : ℝ × ℝ => 1 - u₀ * (p.1 - p.2)) ((inst.ν i).prod (inst.ν j)) :=
      (integrable_const _).sub hmul
    rw [integral_add hsub (integrable_const _), integral_sub (integrable_const _) hmul,
        integral_const_mul, integral_sub h1 h2,
        MeasureTheory.integral_prod _ h1, MeasureTheory.integral_prod _ h2]
    simp [armMean, δ]
  rw [heval] at hle_int
  nlinarith

lemma pairMGF_root_unique {i j : Fin inst.K} (hij : i < j) {u₁ u₂ : ℝ}
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (h1 : inst.pairMGF i j u₁ = 1) (h2 : inst.pairMGF i j u₂ = 1) :
    u₁ = u₂ := by
  by_contra hne
  wlog hlt : u₁ < u₂ generalizing u₁ u₂
  · exact this hu₂ hu₁ h2 h1 (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have ha : 0 < 1 - u₁ / u₂ := sub_pos.mpr ((div_lt_one hu₂).mpr hlt)
  have hb : 0 < u₁ / u₂ := div_pos hu₁ hu₂
  have hab : (1 - u₁ / u₂) + u₁ / u₂ = 1 := by ring
  have hsc2 := (inst.pairMGF_strictConvex hij).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ u₂)
    hu₂.ne ha hb hab
  have hcomb : (1 - u₁ / u₂) • (0 : ℝ) + (u₁ / u₂) • u₂ = u₁ := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact div_mul_cancel₀ u₁ hu₂.ne'
  rw [hcomb, h1, inst.pairMGF_zero, h2] at hsc2
  simp only [smul_eq_mul, mul_one] at hsc2
  linarith

lemma pairMGF_gt_one_of_pos_neg_prob {i j : Fin inst.K}
    (hneg : ((inst.ν i).prod (inst.ν j)) {p : ℝ × ℝ | p.1 < p.2} ≠ 0) :
    ∃ u : ℝ, 0 < u ∧ 1 < inst.pairMGF i j u := by
  have hunion : {p : ℝ × ℝ | p.1 < p.2} =
      ⋃ n : ℕ, {p : ℝ × ℝ | p.1 - p.2 ≤ -(1 / ((n : ℝ) + 1))} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hp)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hex : ∃ n : ℕ,
      ((inst.ν i).prod (inst.ν j)) {p : ℝ × ℝ | p.1 - p.2 ≤ -(1 / ((n : ℝ) + 1))} ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hneg
    rw [hunion]
    exact measure_iUnion_null hall
  obtain ⟨n, hn⟩ := hex
  set δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 - p.2 ≤ -δ}
  have hSm : MeasurableSet S :=
    measurableSet_le (measurable_fst.sub measurable_snd) measurable_const
  have hμS_pos : 0 < (((inst.ν i).prod (inst.ν j)) S).toReal :=
    ENNReal.toReal_pos hn (measure_ne_top _ _)
  set pS := (((inst.ν i).prod (inst.ν j)) S).toReal
  set u := max 1 ((Real.log (2 / pS)) / δ)
  have hu_pos : 0 < u := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨u, hu_pos, ?_⟩
  have hlower : pS * Real.exp (δ * u) ≤ inst.pairMGF i j u := by
    unfold pairMGF
    have h1 : ∫ p in S, Real.exp (δ * u) ∂((inst.ν i).prod (inst.ν j)) ≤
        ∫ p in S, Real.exp (-u * (p.1 - p.2)) ∂((inst.ν i).prod (inst.ν j)) := by
      refine setIntegral_mono_on (integrable_const _).integrableOn
        (inst.integrable_exp_pair i j u).integrableOn hSm fun p hp => ?_
      apply Real.exp_le_exp.mpr
      simp only [S, Set.mem_setOf_eq] at hp
      nlinarith
    have h2 : ∫ p in S, Real.exp (-u * (p.1 - p.2)) ∂((inst.ν i).prod (inst.ν j)) ≤
        ∫ p, Real.exp (-u * (p.1 - p.2)) ∂((inst.ν i).prod (inst.ν j)) :=
      setIntegral_le_integral (inst.integrable_exp_pair i j u)
        (Eventually.of_forall fun p => (Real.exp_pos _).le)
    rw [setIntegral_const, smul_eq_mul] at h1
    simpa [pS] using le_trans h1 h2
  have hdu : Real.log (2 / pS) ≤ δ * u := by
    have := le_max_right (1 : ℝ) (Real.log (2 / pS) / δ)
    exact (div_le_iff₀ hδ).mp this |>.trans_eq (by ring)
  have hexp : 2 / pS ≤ Real.exp (δ * u) := by
    rw [← Real.exp_log (div_pos (by norm_num) hμS_pos)]
    exact Real.exp_le_exp.mpr hdu
  have hmul : 2 ≤ pS * Real.exp (δ * u) := by
    calc (2 : ℝ) = pS * (2 / pS) := by field_simp
      _ ≤ pS * Real.exp (δ * u) := mul_le_mul_of_nonneg_left hexp hμS_pos.le
  linarith

-- Definition of lambda(i, j) in ℝ≥0∞ (matching question.json verbatim)

open Classical in
def lambdaPair (i j : Fin inst.K) : ℝ≥0∞ :=
  if h : ∃ lam : ℝ, 0 < lam ∧ inst.pairMGF i j (inst.d * lam / 2) = 1 then
    ENNReal.ofReal (Classical.choose h)
  else ⊤

lemma pairMGF_lt_one_of_zero_neg_prob {i j : Fin inst.K} (hij : i < j)
    (hneg : ((inst.ν i).prod (inst.ν j)) {p : ℝ × ℝ | p.1 < p.2} = 0) {u : ℝ} (hu : 0 < u) :
    inst.pairMGF i j u < 1 := by
  have hae_ge : ∀ᵐ p : ℝ × ℝ ∂((inst.ν i).prod (inst.ν j)), p.2 ≤ p.1 := by
    rw [ae_iff]
    simpa [Set.compl_setOf, not_le] using hneg
  have h1 : (1 : ℝ) = ∫ _ : ℝ × ℝ, (1 : ℝ) ∂((inst.ν i).prod (inst.ν j)) := by simp
  rw [h1]
  unfold pairMGF
  refine integral_lt_of_ae_le_of_pos_measure (inst.integrable_exp_pair i j u) (integrable_const 1)
    ?_ ?_
  · filter_upwards [hae_ge] with p hp
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · intro hzero
    apply inst.prod_ne_zero_pos hij
    have hsub : {p : ℝ × ℝ | p.1 ≠ p.2} ⊆
        {p : ℝ × ℝ | p.1 < p.2} ∪ {p : ℝ × ℝ | Real.exp (-u * (p.1 - p.2)) < 1} := by
      intro p hp
      simp only [Set.mem_setOf_eq, Set.mem_union] at hp ⊢
      rcases lt_or_gt_of_ne hp with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr (Real.exp_lt_one_iff.mpr (by nlinarith))
    exact measure_mono_null hsub (measure_union_null hneg hzero)

lemma lambdaPair_eq_top_iff {i j : Fin inst.K} (hij : i < j) :
    inst.lambdaPair i j = ⊤ ↔ ((inst.ν i).prod (inst.ν j)) {p : ℝ × ℝ | p.1 < p.2} = 0 := by
  unfold lambdaPair
  constructor
  · intro htop
    by_contra hneg
    obtain ⟨u₀, hu₀, hlt⟩ := inst.pairMGF_lt_one_near_zero hij
    obtain ⟨u₁, hu₁, hgt⟩ := inst.pairMGF_gt_one_of_pos_neg_prob hneg
    have hu₀_lt : u₀ < u₁ := by
      by_contra hle
      push_neg at hle
      -- Wait: if u₁ ≤ u₀ then by convexity u₁ ∈ (0, u₀] would have pairMGF u₁ < 1
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · linarith
      · have ha : 0 < 1 - u₁ / u₀ := sub_pos.mpr ((div_lt_one hu₀).mpr hlt')
        have hb : 0 < u₁ / u₀ := div_pos hu₁ hu₀
        have hab : (1 - u₁ / u₀) + u₁ / u₀ = 1 := by ring
        have hsc := (inst.pairMGF_strictConvex hij).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ u₀)
          hu₀.ne ha hb hab
        have hcomb : (1 - u₁ / u₀) • (0 : ℝ) + (u₁ / u₀) • u₀ = u₁ := by
          simp only [smul_eq_mul, mul_zero, zero_add]
          exact div_mul_cancel₀ u₁ hu₀.ne'
        rw [hcomb, inst.pairMGF_zero] at hsc
        simp only [smul_eq_mul, mul_one] at hsc
        nlinarith
    have hmem : (1 : ℝ) ∈ Set.Icc (inst.pairMGF i j u₀) (inst.pairMGF i j u₁) := ⟨hlt.le, hgt.le⟩
    obtain ⟨u, huIcc, hu_eq⟩ := intermediate_value_Icc hu₀_lt.le
      (inst.pairMGF_continuous i j).continuousOn hmem
    have hu_pos : 0 < u := lt_of_lt_of_le hu₀ huIcc.1
    have hex : ∃ lam : ℝ, 0 < lam ∧ inst.pairMGF i j (inst.d * lam / 2) = 1 := by
      refine ⟨2 * u / inst.d, div_pos (by linarith) inst.d_pos, ?_⟩
      have : inst.d * (2 * u / inst.d) / 2 = u := by
        have := inst.d_pos.ne'; field_simp
      rw [this, hu_eq]
    rw [dif_pos hex] at htop
    exact ENNReal.ofReal_ne_top htop
  · intro hneg
    rw [dif_neg]
    rintro ⟨lam, hlam, heq⟩
    have hu : 0 < inst.d * lam / 2 := by have := inst.d_pos; positivity
    linarith [inst.pairMGF_lt_one_of_zero_neg_prob hij hneg hu]

lemma lambdaPair_pos {i j : Fin inst.K} : 0 < inst.lambdaPair i j := by
  unfold lambdaPair
  split_ifs with h
  · exact ENNReal.ofReal_pos.mpr (Classical.choose_spec h).1
  · exact ENNReal.zero_lt_top

lemma pairMGF_lambdaPair_eq_one {i j : Fin inst.K} (hfin : inst.lambdaPair i j ≠ ⊤) :
    0 < (inst.lambdaPair i j).toReal ∧
      inst.pairMGF i j (inst.d * (inst.lambdaPair i j).toReal / 2) = 1 := by
  unfold lambdaPair at hfin ⊢
  split_ifs at hfin ⊢ with h
  · obtain ⟨hpos, heq⟩ := Classical.choose_spec h
    rw [ENNReal.toReal_ofReal hpos.le]
    exact ⟨hpos, heq⟩
  · exact (hfin rfl).elim

lemma pairMGF_le_one_iff {i j : Fin inst.K} (hij : i < j) {v : ℝ} (hv : 0 ≤ v) :
    inst.pairMGF i j (inst.d * v / 2) ≤ 1 ↔ ENNReal.ofReal v ≤ inst.lambdaPair i j := by
  by_cases htop : inst.lambdaPair i j = ⊤
  · rw [htop]
    simp only [le_top, iff_true]
    rcases eq_or_lt_of_le hv with rfl | hv_pos
    · simp [pairMGF_zero]
    · have hneg := (inst.lambdaPair_eq_top_iff hij).mp htop
      exact (inst.pairMGF_lt_one_of_zero_neg_prob hij hneg
        (by have := inst.d_pos; positivity)).le
  · obtain ⟨hlam_pos, hlam_eq⟩ := inst.pairMGF_lambdaPair_eq_one htop
    set lam := (inst.lambdaPair i j).toReal
    have hlam_coe : inst.lambdaPair i j = ENNReal.ofReal lam :=
      (ENNReal.ofReal_toReal htop).symm
    rw [hlam_coe, ENNReal.ofReal_le_ofReal_iff hlam_pos.le]
    set u := inst.d * v / 2
    set u_lam := inst.d * lam / 2
    have hu_lam_pos : 0 < u_lam := by have := inst.d_pos; positivity
    constructor
    · intro hle
      by_contra hgt
      push_neg at hgt
      have hu_gt : u_lam < u := by
        dsimp only [u, u_lam]
        have := inst.d_pos; nlinarith
      have ha : 0 < 1 - u_lam / u := sub_pos.mpr ((div_lt_one (by linarith)).mpr hu_gt)
      have hb : 0 < u_lam / u := div_pos hu_lam_pos (by linarith)
      have hab : (1 - u_lam / u) + u_lam / u = 1 := by ring
      have hsc := (inst.pairMGF_strictConvex hij).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ u)
        (by linarith) ha hb hab
      have hcomb : (1 - u_lam / u) • (0 : ℝ) + (u_lam / u) • u = u_lam := by
        simp only [smul_eq_mul, mul_zero, zero_add]
        exact div_mul_cancel₀ u_lam (by linarith)
      rw [hcomb, hlam_eq, inst.pairMGF_zero] at hsc
      simp only [smul_eq_mul, mul_one] at hsc
      nlinarith
    · intro hv_le
      rcases eq_or_lt_of_le hv with rfl | hv_pos
      · have : u = 0 := by simp [u]
        rw [this, inst.pairMGF_zero]
      rcases eq_or_lt_of_le hv_le with rfl | hv_lt
      · exact hlam_eq.le
      · have hu_lt : u < u_lam := by
          dsimp only [u, u_lam]; have := inst.d_pos; nlinarith
        have ha : 0 < 1 - u / u_lam := sub_pos.mpr ((div_lt_one hu_lam_pos).mpr hu_lt)
        have hb : 0 < u / u_lam := div_pos (by dsimp only [u]; have := inst.d_pos; positivity) hu_lam_pos
        have hab : (1 - u / u_lam) + u / u_lam = 1 := by ring
        have hsc := (inst.pairMGF_strictConvex hij).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ u_lam)
          hu_lam_pos.ne ha hb hab
        have hcomb : (1 - u / u_lam) • (0 : ℝ) + (u / u_lam) • u_lam = u := by
          simp only [smul_eq_mul, mul_zero, zero_add]
          exact div_mul_cancel₀ u hu_lam_pos.ne'
        rw [hcomb, hlam_eq, inst.pairMGF_zero] at hsc
        simp only [smul_eq_mul, mul_one] at hsc
        linarith

-- Tilted mean gap positivity (Lemma 1.1(3) / Section 4.2) without differentiation under the integral

lemma tilted_mean_gap_pos {i j : Fin inst.K} (hij : i < j)
    (hfin : inst.lambdaPair i j ≠ ⊤) :
    0 < ∫ p : ℝ × ℝ, (p.2 - p.1) * Real.exp (-(inst.d * (inst.lambdaPair i j).toReal / 2) * (p.1 - p.2))
      ∂((inst.ν i).prod (inst.ν j)) := by
  obtain ⟨hlam_pos, hlam_eq⟩ := inst.pairMGF_lambdaPair_eq_one hfin
  set u := inst.d * (inst.lambdaPair i j).toReal / 2
  have hu_pos : 0 < u := by have := inst.d_pos; positivity
  have hint_prod : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) * Real.exp (-u * (p.1 - p.2)))
      ((inst.ν i).prod (inst.ν j)) := by
    refine Integrable.of_bound
      (((continuous_fst.sub continuous_snd).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_snd)))).aestronglyMeasurable)
      (2 * Real.exp (2 * |u|)) ?_
    filter_upwards [inst.ae_prod_mem_Icc i j] with p hp
    have hd : |p.1 - p.2| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-u * (p.1 - p.2)) ≤ Real.exp (2 * |u|) := by
      apply Real.exp_le_exp.mpr
      calc -u * (p.1 - p.2) ≤ |-u * (p.1 - p.2)| := le_abs_self _
        _ = |u| * |p.1 - p.2| := by rw [abs_mul, abs_neg]
        _ ≤ |u| * 2 := mul_le_mul_of_nonneg_left hd (abs_nonneg u)
        _ = 2 * |u| := by ring
    exact mul_le_mul hd hexp (Real.exp_pos _).le (by norm_num)
  have hlt : ∫ p : ℝ × ℝ, Real.exp (-u * (p.1 - p.2)) * (1 + u * (p.1 - p.2))
      ∂((inst.ν i).prod (inst.ν j)) < ∫ _ : ℝ × ℝ, (1 : ℝ) ∂((inst.ν i).prod (inst.ν j)) := by
    have hint_lhs : Integrable (fun p : ℝ × ℝ =>
        Real.exp (-u * (p.1 - p.2)) * (1 + u * (p.1 - p.2)))
        ((inst.ν i).prod (inst.ν j)) := by
      have heq : (fun p : ℝ × ℝ => Real.exp (-u * (p.1 - p.2)) * (1 + u * (p.1 - p.2))) =
          (fun p : ℝ × ℝ => Real.exp (-u * (p.1 - p.2)) + u * ((p.1 - p.2) * Real.exp (-u * (p.1 - p.2)))) := by
        ext p; ring
      rw [heq]
      exact (inst.integrable_exp_pair i j u).add (hint_prod.const_mul u)
    refine integral_lt_of_ae_le_of_pos_measure hint_lhs (integrable_const 1) ?_ ?_
    · refine Eventually.of_forall fun p => ?_
      have h1 := Real.add_one_le_exp (u * (p.1 - p.2))
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-u * (p.1 - p.2))).le
      have h3 : Real.exp (-u * (p.1 - p.2)) * Real.exp (u * (p.1 - p.2)) = 1 := by
        rw [← Real.exp_add]; simp
      linarith
    · intro hzero
      apply inst.prod_ne_zero_pos hij
      refine measure_mono_null (fun p hp => ?_) hzero
      simp only [Set.mem_setOf_eq] at hp ⊢
      have hne : u * (p.1 - p.2) ≠ 0 := mul_ne_zero hu_pos.ne' (sub_ne_zero.mpr hp)
      have h1 := Real.add_one_lt_exp hne
      have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos (-u * (p.1 - p.2)))
      have h3 : Real.exp (-u * (p.1 - p.2)) * Real.exp (u * (p.1 - p.2)) = 1 := by
        rw [← Real.exp_add]; simp
      linarith
  have hlhs_eq : ∫ p : ℝ × ℝ, Real.exp (-u * (p.1 - p.2)) * (1 + u * (p.1 - p.2))
      ∂((inst.ν i).prod (inst.ν j)) =
      1 + u * ∫ p : ℝ × ℝ, (p.1 - p.2) * Real.exp (-u * (p.1 - p.2))
        ∂((inst.ν i).prod (inst.ν j)) := by
    have heq : (fun p : ℝ × ℝ => Real.exp (-u * (p.1 - p.2)) * (1 + u * (p.1 - p.2))) =
        (fun p : ℝ × ℝ => Real.exp (-u * (p.1 - p.2)) + u * ((p.1 - p.2) * Real.exp (-u * (p.1 - p.2)))) := by
      ext p; ring
    rw [heq, integral_add (inst.integrable_exp_pair i j u) (hint_prod.const_mul u),
        integral_const_mul]
    have : ∫ p : ℝ × ℝ, Real.exp (-u * (p.1 - p.2)) ∂((inst.ν i).prod (inst.ν j)) = 1 := hlam_eq
    rw [this]
  have hrhs_eq : ∫ _ : ℝ × ℝ, (1 : ℝ) ∂((inst.ν i).prod (inst.ν j)) = 1 := by simp
  rw [hlhs_eq, hrhs_eq] at hlt
  have hneg_int : ∫ p : ℝ × ℝ, (p.1 - p.2) * Real.exp (-u * (p.1 - p.2))
      ∂((inst.ν i).prod (inst.ν j)) < 0 := by
    nlinarith
  have hflip : (fun p : ℝ × ℝ => (p.2 - p.1) * Real.exp (-u * (p.1 - p.2))) =
      (fun p : ℝ × ℝ => -((p.1 - p.2) * Real.exp (-u * (p.1 - p.2)))) := by
    ext p; ring
  rw [hflip, integral_neg]
  linarith

-- Lemma 1.2: Cauchy-Schwarz Ultrametric Inequality

lemma exp_mgf_mul_neg_ge_one (a : Fin inst.K) (u : ℝ) :
    1 ≤ (∫ x, Real.exp (u * x) ∂(inst.ν a)) * (∫ x, Real.exp (-u * x) ∂(inst.ν a)) := by
  set A := ∫ x, Real.exp (u * x) ∂(inst.ν a)
  set B := ∫ x, Real.exp (-u * x) ∂(inst.ν a)
  have hA_pos : 0 < A := by
    have hle : ∫ _ : ℝ, Real.exp (-|u|) ∂(inst.ν a) ≤ A := by
      refine integral_mono_ae (integrable_const _) (inst.integrable_exp_arm a u) ?_
      filter_upwards [inst.ae_abs_le_one a] with x hx
      apply Real.exp_le_exp.mpr
      have h1 : |u * x| ≤ |u| := by rw [abs_mul]; nlinarith [abs_nonneg u]
      linarith [(abs_le.mp h1).1]
    have hconst : ∫ _ : ℝ, Real.exp (-|u|) ∂(inst.ν a) = Real.exp (-|u|) := by simp
    linarith [Real.exp_pos (-|u|)]
  have hB_pos : 0 < B := by
    have hle : ∫ _ : ℝ, Real.exp (-|u|) ∂(inst.ν a) ≤ B := by
      refine integral_mono_ae (integrable_const _) (inst.integrable_exp_arm a (-u)) ?_
      filter_upwards [inst.ae_abs_le_one a] with x hx
      apply Real.exp_le_exp.mpr
      have h1 : |-u * x| ≤ |u| := by rw [abs_mul, abs_neg]; nlinarith [abs_nonneg u]
      linarith [(abs_le.mp h1).1]
    have hconst : ∫ _ : ℝ, Real.exp (-|u|) ∂(inst.ν a) = Real.exp (-|u|) := by simp
    linarith [Real.exp_pos (-|u|)]
  have hsq_nn : 0 ≤ ∫ x, (Real.sqrt B * Real.exp (u / 2 * x) -
      Real.sqrt A * Real.exp (-(u / 2) * x)) ^ 2 ∂(inst.ν a) :=
    integral_nonneg fun x => sq_nonneg _
  have hexpand : (fun x : ℝ => (Real.sqrt B * Real.exp (u / 2 * x) -
      Real.sqrt A * Real.exp (-(u / 2) * x)) ^ 2) =
      (fun x : ℝ => B * Real.exp (u * x) - 2 * Real.sqrt (A * B) + A * Real.exp (-u * x)) := by
    ext x
    have h1 : Real.exp (u / 2 * x) ^ 2 = Real.exp (u * x) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(u / 2) * x) ^ 2 = Real.exp (-u * x) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (u / 2 * x) * Real.exp (-(u / 2) * x) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have h4 : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_pos.le
    have h5 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_pos.le
    have h6 : Real.sqrt B * Real.sqrt A = Real.sqrt (A * B) := by
      rw [mul_comm, ← Real.sqrt_mul hA_pos.le]
    calc (Real.sqrt B * Real.exp (u / 2 * x) - Real.sqrt A * Real.exp (-(u / 2) * x)) ^ 2
        = Real.sqrt B ^ 2 * Real.exp (u / 2 * x) ^ 2 -
          2 * (Real.sqrt B * Real.sqrt A) * (Real.exp (u / 2 * x) * Real.exp (-(u / 2) * x)) +
          Real.sqrt A ^ 2 * Real.exp (-(u / 2) * x) ^ 2 := by ring
      _ = B * Real.exp (u * x) - 2 * Real.sqrt (A * B) + A * Real.exp (-u * x) := by
          rw [h1, h2, h3, h4, h5, h6]; ring
  rw [hexpand] at hsq_nn
  have hint1 : Integrable (fun x => B * Real.exp (u * x)) (inst.ν a) :=
    (inst.integrable_exp_arm a u).const_mul B
  have hint2 : Integrable (fun x => A * Real.exp (-u * x)) (inst.ν a) :=
    (inst.integrable_exp_arm a (-u)).const_mul A
  have hint_sub : Integrable (fun x => B * Real.exp (u * x) - 2 * Real.sqrt (A * B)) (inst.ν a) :=
    hint1.sub (integrable_const _)
  have heval : ∫ x, (B * Real.exp (u * x) - 2 * Real.sqrt (A * B) + A * Real.exp (-u * x))
      ∂(inst.ν a) = 2 * (A * B) - 2 * Real.sqrt (A * B) := by
    rw [integral_add hint_sub hint2, integral_sub hint1 (integrable_const _)]
    have h1 : ∫ x, B * Real.exp (u * x) ∂(inst.ν a) = B * A := by
      rw [integral_const_mul]
    have h2 : ∫ x, A * Real.exp (-u * x) ∂(inst.ν a) = A * B := by
      rw [integral_const_mul]
    have h3 : ∫ _ : ℝ, (2 * Real.sqrt (A * B)) ∂(inst.ν a) = 2 * Real.sqrt (A * B) := by simp
    rw [h1, h2, h3]
    ring
  rw [heval] at hsq_nn
  have hsqrt : Real.sqrt (A * B) ≤ A * B := by linarith
  have hAB_pos : 0 < A * B := mul_pos hA_pos hB_pos
  have hsqrt_pos : 0 < Real.sqrt (A * B) := Real.sqrt_pos.mpr hAB_pos
  have hsq : A * B ≤ (A * B) ^ 2 := by
    have := mul_le_mul hsqrt hsqrt hsqrt_pos.le hAB_pos.le
    rwa [← sq, Real.sq_sqrt hAB_pos.le, ← sq] at this
  nlinarith

theorem cauchy_schwarz_ultrametric {i k j : Fin inst.K} (hik : i < k) (hkj : k < j) :
    min (inst.lambdaPair i k) (inst.lambdaPair k j) ≤ inst.lambdaPair i j := by
  have hij : i < j := lt_trans hik hkj
  have hstep : ∀ v : ℝ, 0 ≤ v →
      ENNReal.ofReal v ≤ min (inst.lambdaPair i k) (inst.lambdaPair k j) →
      ENNReal.ofReal v ≤ inst.lambdaPair i j := by
    intro v hv hv_le
    have h1 : inst.pairMGF i k (inst.d * v / 2) ≤ 1 :=
      (inst.pairMGF_le_one_iff hik hv).mpr (le_trans hv_le (min_le_left _ _))
    have h2 : inst.pairMGF k j (inst.d * v / 2) ≤ 1 :=
      (inst.pairMGF_le_one_iff hkj hv).mpr (le_trans hv_le (min_le_right _ _))
    set u := inst.d * v / 2
    have hcs := inst.exp_mgf_mul_neg_ge_one k u
    have hprod : inst.pairMGF i k u * inst.pairMGF k j u =
        inst.pairMGF i j u *
          ((∫ x, Real.exp (u * x) ∂(inst.ν k)) * (∫ x, Real.exp (-u * x) ∂(inst.ν k))) := by
      rw [inst.pairMGF_eq_mul i k u, inst.pairMGF_eq_mul k j u, inst.pairMGF_eq_mul i j u]
      ring
    have hle_one : inst.pairMGF i j u ≤ 1 := by
      have hpos := (inst.pairMGF_pos i j u).le
      have hk_pos := (inst.pairMGF_pos k j u).le
      nlinarith
    exact (inst.pairMGF_le_one_iff hij hv).mp hle_one
  by_cases htop : min (inst.lambdaPair i k) (inst.lambdaPair k j) = ⊤
  · rw [htop, top_le_iff]
    by_contra hne
    have hle := hstep ((inst.lambdaPair i j).toReal + 1) (by positivity) (by rw [htop]; exact le_top)
    have hlt : inst.lambdaPair i j < ENNReal.ofReal ((inst.lambdaPair i j).toReal + 1) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    exact not_lt_of_ge hle hlt
  · set m := (min (inst.lambdaPair i k) (inst.lambdaPair k j)).toReal
    have hm : ENNReal.ofReal m = min (inst.lambdaPair i k) (inst.lambdaPair k j) :=
      ENNReal.ofReal_toReal htop
    rw [← hm]
    exact hstep m ENNReal.toReal_nonneg (hm ▸ le_rfl)

-- Lambda, lambdaMin, lambdaMinAll, LambdaFin, and Corollary 1.3

def suboptArms : Finset (Fin inst.K) :=
  Finset.univ.filter (fun j : Fin inst.K => inst.arm0 < j)

lemma suboptArms_nonempty : inst.suboptArms.Nonempty :=
  ⟨inst.arm1, by simp [suboptArms, arm0, arm1]⟩

def lambdaSum (j : Fin inst.K) : ℝ≥0∞ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j), inst.lambdaPair i j

def LambdaENN : ℝ≥0∞ :=
  inst.suboptArms.inf' inst.suboptArms_nonempty inst.lambdaSum

def Lambda : ℝ := inst.LambdaENN.toReal

def lambdaMinENN : ℝ≥0∞ :=
  inst.suboptArms.inf' inst.suboptArms_nonempty (fun j => inst.lambdaPair inst.arm0 j)

def lambdaMin : ℝ := inst.lambdaMinENN.toReal

def lambdaMinAllENN : ℝ≥0∞ :=
  inst.strictPairs.inf' inst.strictPairs_nonempty (fun p => inst.lambdaPair p.1 p.2)

def lambdaMinAll : ℝ := inst.lambdaMinAllENN.toReal

lemma LambdaENN_le_lambdaSum {j : Fin inst.K} (hj : inst.arm0 < j) :
    inst.LambdaENN ≤ inst.lambdaSum j :=
  Finset.inf'_le inst.lambdaSum (by simp [suboptArms, hj])

lemma exists_minimizing_arm :
    ∃ j ∈ inst.suboptArms, inst.lambdaSum j = inst.LambdaENN := by
  obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_inf' inst.suboptArms_nonempty inst.lambdaSum
  exact ⟨j, hj, heq.symm⟩

lemma lambdaMinENN_le {j : Fin inst.K} (hj : inst.arm0 < j) :
    inst.lambdaMinENN ≤ inst.lambdaPair inst.arm0 j :=
  Finset.inf'_le (fun j => inst.lambdaPair inst.arm0 j) (by simp [suboptArms, hj])

lemma lambdaMinAllENN_le {i j : Fin inst.K} (hij : i < j) :
    inst.lambdaMinAllENN ≤ inst.lambdaPair i j :=
  Finset.inf'_le (f := fun p : Fin inst.K × Fin inst.K => inst.lambdaPair p.1 p.2)
    (show (i, j) ∈ inst.strictPairs by simp [strictPairs, hij])

lemma lambdaMinAllENN_le_lambdaMinENN : inst.lambdaMinAllENN ≤ inst.lambdaMinENN := by
  unfold lambdaMinENN
  rw [Finset.le_inf'_iff]
  intro j hj
  simp only [suboptArms, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact inst.lambdaMinAllENN_le hj

lemma lambdaMinENN_le_LambdaENN : inst.lambdaMinENN ≤ inst.LambdaENN := by
  unfold LambdaENN
  rw [Finset.le_inf'_iff]
  intro j hj
  simp only [suboptArms, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have hmem : inst.arm0 ∈ Finset.univ.filter (fun i : Fin inst.K => i < j) := by
    simp [hj]
  exact le_trans (inst.lambdaMinENN_le hj)
    (Finset.single_le_sum (f := fun i => inst.lambdaPair i j) (fun _ _ => zero_le _) hmem)

lemma LambdaENN_pos : 0 < inst.LambdaENN := by
  unfold LambdaENN
  rw [Finset.lt_inf'_iff]
  intro j hj
  simp only [suboptArms, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have hmem : inst.arm0 ∈ Finset.univ.filter (fun i : Fin inst.K => i < j) := by simp [hj]
  exact lt_of_lt_of_le inst.lambdaPair_pos
    (Finset.single_le_sum (f := fun i => inst.lambdaPair i j) (fun _ _ => zero_le _) hmem)

lemma lambdaMinAllENN_pos : 0 < inst.lambdaMinAllENN := by
  unfold lambdaMinAllENN
  rw [Finset.lt_inf'_iff]
  intro p _
  exact inst.lambdaPair_pos

lemma lambdaMinENN_pos : 0 < inst.lambdaMinENN :=
  lt_of_lt_of_le inst.lambdaMinAllENN_pos inst.lambdaMinAllENN_le_lambdaMinENN

lemma Lambda_pos (hΛ : inst.LambdaENN ≠ ⊤) : 0 < inst.Lambda :=
  ENNReal.toReal_pos inst.LambdaENN_pos.ne' hΛ

lemma lambdaMinENN_ne_top (hΛ : inst.LambdaENN ≠ ⊤) : inst.lambdaMinENN ≠ ⊤ :=
  ne_top_of_le_ne_top hΛ inst.lambdaMinENN_le_LambdaENN

lemma lambdaMinAllENN_ne_top (hΛ : inst.LambdaENN ≠ ⊤) : inst.lambdaMinAllENN ≠ ⊤ :=
  ne_top_of_le_ne_top (inst.lambdaMinENN_ne_top hΛ) inst.lambdaMinAllENN_le_lambdaMinENN

lemma lambdaMin_pos (hΛ : inst.LambdaENN ≠ ⊤) : 0 < inst.lambdaMin :=
  ENNReal.toReal_pos inst.lambdaMinENN_pos.ne' (inst.lambdaMinENN_ne_top hΛ)

lemma lambdaMinAll_pos (hΛ : inst.LambdaENN ≠ ⊤) : 0 < inst.lambdaMinAll :=
  ENNReal.toReal_pos inst.lambdaMinAllENN_pos.ne' (inst.lambdaMinAllENN_ne_top hΛ)

lemma lambdaMinAll_le_lambdaMin (hΛ : inst.LambdaENN ≠ ⊤) :
    inst.lambdaMinAll ≤ inst.lambdaMin :=
  ENNReal.toReal_mono (inst.lambdaMinENN_ne_top hΛ) inst.lambdaMinAllENN_le_lambdaMinENN

lemma lambdaMin_le_Lambda (hΛ : inst.LambdaENN ≠ ⊤) :
    inst.lambdaMin ≤ inst.Lambda :=
  ENNReal.toReal_mono hΛ inst.lambdaMinENN_le_LambdaENN

def LambdaFin : ℝ :=
  inst.strictPairs.sup' inst.strictPairs_nonempty
    (fun p => if inst.lambdaPair p.1 p.2 = ⊤ then 0 else (inst.lambdaPair p.1 p.2).toReal)

lemma le_LambdaFin {i j : Fin inst.K} (hij : i < j) (hfin : inst.lambdaPair i j ≠ ⊤) :
    (inst.lambdaPair i j).toReal ≤ inst.LambdaFin := by
  have hmem : (i, j) ∈ inst.strictPairs := by simp [strictPairs, hij]
  have hle := Finset.le_sup'
    (f := fun p : Fin inst.K × Fin inst.K =>
      if inst.lambdaPair p.1 p.2 = ⊤ then 0 else (inst.lambdaPair p.1 p.2).toReal) hmem
  unfold LambdaFin
  simpa [hfin] using hle

lemma lambdaMin_le_LambdaFin (hΛ : inst.LambdaENN ≠ ⊤) : inst.lambdaMin ≤ inst.LambdaFin := by
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' inst.suboptArms_nonempty
    (fun j => inst.lambdaPair inst.arm0 j)
  simp only [suboptArms, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have hfin : inst.lambdaPair inst.arm0 j ≠ ⊤ := by
    rw [← hjeq]; exact inst.lambdaMinENN_ne_top hΛ
  have h1 : inst.lambdaMin = (inst.lambdaPair inst.arm0 j).toReal := by
    unfold lambdaMin lambdaMinENN; rw [hjeq]
  rw [h1]
  exact inst.le_LambdaFin hj hfin

lemma LambdaFin_pos (hΛ : inst.LambdaENN ≠ ⊤) : 0 < inst.LambdaFin :=
  lt_of_lt_of_le (inst.lambdaMin_pos hΛ) (inst.lambdaMin_le_LambdaFin hΛ)

-- Corollary 1.3: Optimal-Arm Bottleneck Bound: Lambda ≤ (K - 1) * lambdaMin

theorem optimal_arm_bottleneck (hΛ : inst.LambdaENN ≠ ⊤) :
    inst.Lambda ≤ ((inst.K : ℝ) - 1) * inst.lambdaMin := by
  set S : Finset (Fin inst.K) :=
    inst.suboptArms.filter (fun m => inst.lambdaPair inst.arm0 m = inst.lambdaMinENN)
  have hS_ne : S.Nonempty := by
    obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_inf' inst.suboptArms_nonempty
      (fun j => inst.lambdaPair inst.arm0 j)
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, hmeq.symm⟩⟩
  set mstar : Fin inst.K := S.min' hS_ne
  have hmstar_mem : mstar ∈ S := Finset.min'_mem S hS_ne
  have hmstar_sub : inst.arm0 < mstar := by
    have := (Finset.mem_filter.mp hmstar_mem).1
    simpa [suboptArms] using this
  have hmstar_eq : inst.lambdaPair inst.arm0 mstar = inst.lambdaMinENN :=
    (Finset.mem_filter.mp hmstar_mem).2
  have hbound_pair : ∀ i : Fin inst.K, i < mstar →
      inst.lambdaPair i mstar ≤ inst.lambdaMinENN := by
    intro i hi
    rcases eq_or_lt_of_le (Nat.zero_le i.1) with h0 | hpos
    · have hi0 : i = inst.arm0 := Fin.ext h0.symm
      rw [hi0, hmstar_eq]
    · have hi_sub : inst.arm0 < i := hpos
      have hgt : inst.lambdaMinENN < inst.lambdaPair inst.arm0 i := by
        have hle := inst.lambdaMinENN_le hi_sub
        refine lt_of_le_of_ne hle ?_
        intro heq
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨by simp [suboptArms, hi_sub], heq.symm⟩
        have hmin := Finset.min'_le S i hiS
        exact not_le_of_gt hi hmin
      have hult := inst.cauchy_schwarz_ultrametric hi_sub hi
      rw [hmstar_eq] at hult
      by_contra hnot
      push_neg at hnot
      have hmin_gt : inst.lambdaMinENN < min (inst.lambdaPair inst.arm0 i) (inst.lambdaPair i mstar) :=
        lt_min hgt hnot
      exact not_lt_of_ge hult hmin_gt
  have hsum_le : inst.lambdaSum mstar ≤
      ((Finset.univ.filter (fun i : Fin inst.K => i < mstar)).card : ℝ≥0∞) * inst.lambdaMinENN := by
    unfold lambdaSum
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < mstar), inst.lambdaPair i mstar
        ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin inst.K => i < mstar), inst.lambdaMinENN :=
          Finset.sum_le_sum fun i hi => hbound_pair i (by simpa using hi)
      _ = ((Finset.univ.filter (fun i : Fin inst.K => i < mstar)).card : ℝ≥0∞) * inst.lambdaMinENN := by
          simp
  have hcard : (Finset.univ.filter (fun i : Fin inst.K => i < mstar)).card ≤ inst.K - 1 := by
    have hsub : Finset.univ.filter (fun i : Fin inst.K => i < mstar) ⊆
        Finset.univ.erase mstar := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_erase.mpr ⟨hi.ne, Finset.mem_univ i⟩
    calc (Finset.univ.filter (fun i : Fin inst.K => i < mstar)).card
        ≤ (Finset.univ.erase mstar).card := Finset.card_le_card hsub
      _ = inst.K - 1 := by simp [Finset.card_erase_of_mem]
  have hΛ_enn : inst.LambdaENN ≤ ((inst.K - 1 : ℕ) : ℝ≥0∞) * inst.lambdaMinENN :=
    le_trans (inst.LambdaENN_le_lambdaSum hmstar_sub)
      (le_trans hsum_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (zero_le _)))
  have hmul_ne : ((inst.K - 1 : ℕ) : ℝ≥0∞) * inst.lambdaMinENN ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (inst.lambdaMinENN_ne_top hΛ)
  have htoReal := ENNReal.toReal_mono hmul_ne hΛ_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htoReal
  have hK1 : ((inst.K - 1 : ℕ) : ℝ) = (inst.K : ℝ) - 1 := by
    have := inst.hK
    rw [Nat.cast_sub (by omega : 1 ≤ inst.K), Nat.cast_one]
  simpa [Lambda, lambdaMin, hK1] using htoReal

-- Section 1.2: Abstract Markov Chain Engine (via Ionescu-Tulcea Kernel.traj)

abbrev prefixRestrict {K : ℕ} {n m : ℕ} (hnm : n ≤ m) :
    (Π _ : Finset.Iic m, Step K) → Π _ : Finset.Iic n, Step K :=
  Preorder.frestrictLe₂ (π := fun _ : ℕ => Step K) hnm

lemma measurable_prefixRestrict {K : ℕ} {n m : ℕ} (hnm : n ≤ m) :
    Measurable (prefixRestrict (K := K) hnm) :=
  Preorder.measurable_frestrictLe₂ (X := fun _ : ℕ => Step K) hnm

def prefixTheta (θ₀ : Fin inst.K → ℝ) (n : ℕ)
    (h : Π _ : Finset.Iic n, Step inst.K) : Fin inst.K → ℝ :=
  fun a => θ₀ a + ∑ r : Fin n, inst.stepDelta (h ⟨r.1 + 1, Finset.mem_Iic.mpr (by omega)⟩) a

lemma prefixTheta_frestrictLe (θ₀ : Fin inst.K → ℝ) (ω : ℕ → Step inst.K) (n : ℕ) :
    inst.prefixTheta θ₀ n (Preorder.frestrictLe n ω) = inst.trajTheta θ₀ ω n := by
  ext a
  rw [prefixTheta, inst.trajTheta_eq_sum]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun r => inst.stepDelta (ω (r + 1)) a) n

lemma measurable_prefixTheta (θ₀ : Fin inst.K → ℝ) (n : ℕ) :
    Measurable (inst.prefixTheta θ₀ n) := by
  unfold prefixTheta
  refine measurable_pi_lambda _ fun a => measurable_const.add ?_
  refine Finset.measurable_sum _ fun r _ => ?_
  exact (inst.measurable_stepDelta a).comp (measurable_pi_apply _)

def snocIic {α : Type*} {n : ℕ} (h : Π _ : Finset.Iic n, α) (z : α) :
    Π _ : Finset.Iic (n + 1), α :=
  fun i => if hi : i.1 ≤ n then h ⟨i.1, Finset.mem_Iic.mpr hi⟩ else z

lemma measurable_snocIic {α : Type*} [MeasurableSpace α] {n : ℕ} :
    Measurable (fun p : (Π _ : Finset.Iic n, α) × α => snocIic p.1 p.2) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases hi : i.1 ≤ n
  · simp only [snocIic, hi, ↓reduceDIte]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [snocIic, hi, ↓reduceDIte]
    exact measurable_snd

lemma measurable_snocIic_right {α : Type*} [MeasurableSpace α] {n : ℕ}
    (h : Π _ : Finset.Iic n, α) :
    Measurable (fun z : α => snocIic h z) :=
  measurable_snocIic.comp (measurable_prodMk_left (x := h))

lemma IicProdIoc_piSingleton_eq_snocIic {α : Type*} [MeasurableSpace α] {n : ℕ}
    (h : Π _ : Finset.Iic n, α) (z : α) :
    IicProdIoc (X := fun _ : ℕ => α) n (n + 1) (h, MeasurableEquiv.piSingleton (X := fun _ => α) n z) =
      snocIic h z := by
  funext ⟨iv, hi⟩
  simp only [IicProdIoc, snocIic]
  split_ifs with hle
  · rfl
  · have hi_eq : iv = n + 1 := by
      have h1 := Finset.mem_Iic.mp hi
      omega
    subst hi_eq
    rfl

lemma snocIic_frestrictLe {α : Type*} (ω : ℕ → α) (n : ℕ) :
    snocIic (Preorder.frestrictLe n ω) (ω (n + 1)) = Preorder.frestrictLe (n + 1) ω := by
  funext i
  simp only [snocIic, Preorder.frestrictLe_apply]
  split_ifs with hi
  · rfl
  · have hle := Finset.mem_Iic.mp i.2
    have hi_eq : i.1 = n + 1 := by omega
    rw [hi_eq]

lemma prefixTheta_snocIic (θ₀ : Fin inst.K → ℝ) {n : ℕ}
    (h : Π _ : Finset.Iic n, Step inst.K) (z : Step inst.K) :
    inst.prefixTheta θ₀ (n + 1) (snocIic h z) =
      fun a => inst.prefixTheta θ₀ n h a + inst.stepDelta z a := by
  ext a
  simp only [prefixTheta, Fin.sum_univ_castSucc, add_assoc]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hr' : r.1 + 1 ≤ n := by omega
    simp [snocIic, hr']
  · have hnot : ¬ (n + 1 ≤ n) := by omega
    simp [snocIic, hnot]

def trajKernel (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K)) (θ₀ : Fin inst.K → ℝ) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, Step inst.K) (Step inst.K) :=
  stepK.comap (inst.prefixTheta θ₀ n) (inst.measurable_prefixTheta θ₀ n)

instance trajKernel_isMarkov (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K))
    [IsMarkovKernel stepK] (θ₀ : Fin inst.K → ℝ) (n : ℕ) :
    IsMarkovKernel (inst.trajKernel stepK θ₀ n) := by
  unfold trajKernel
  infer_instance

abbrev mcPartialTraj (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K))
    (θ₀ : Fin inst.K → ℝ) (a b : ℕ) :
    Kernel (Π _ : Finset.Iic a, Step inst.K) (Π _ : Finset.Iic b, Step inst.K) :=
  Kernel.partialTraj (X := fun _ : ℕ => Step inst.K) (inst.trajKernel stepK θ₀) a b

def mcMeasure (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K)) [IsMarkovKernel stepK]
    (θ₀ : Fin inst.K → ℝ) : Measure (ℕ → Step inst.K) :=
  Kernel.traj (X := fun _ : ℕ => Step inst.K) (inst.trajKernel stepK θ₀) 0 (fun _ => inst.defaultStep)

instance mcMeasure_isProb (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K)) [IsMarkovKernel stepK]
    (θ₀ : Fin inst.K → ℝ) : IsProbabilityMeasure (inst.mcMeasure stepK θ₀) := by
  unfold mcMeasure
  infer_instance

lemma mc_map_frestrictLe (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K)) [IsMarkovKernel stepK]
    (θ₀ : Fin inst.K → ℝ) (n : ℕ) :
    (inst.mcMeasure stepK θ₀).map (Preorder.frestrictLe n) =
      inst.mcPartialTraj stepK θ₀ 0 n (fun _ => inst.defaultStep) := by
  unfold mcMeasure mcPartialTraj
  exact Kernel.traj_map_frestrictLe_apply (X := fun _ : ℕ => Step inst.K) 0 n (fun _ => inst.defaultStep)

lemma mc_lintegral_succ (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K)) [IsMarkovKernel stepK]
    (θ₀ : Fin inst.K → ℝ) (n : ℕ)
    {f : (Π _ : Finset.Iic (n + 1), Step inst.K) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (Preorder.frestrictLe (n + 1) ω) ∂(inst.mcMeasure stepK θ₀) =
      ∫⁻ ω, (∫⁻ z, f (snocIic (Preorder.frestrictLe n ω) z) ∂(stepK (inst.trajTheta θ₀ ω n)))
        ∂(inst.mcMeasure stepK θ₀) := by
  have hmIic : Measurable (IicProdIoc (X := fun _ : ℕ => Step inst.K) n (n + 1)) :=
    measurable_IicProdIoc
  have hmPi : Measurable (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Step inst.K) n) :=
    (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Step inst.K) n).measurable
  have h1 : ∫⁻ ω, f (Preorder.frestrictLe (n + 1) ω) ∂(inst.mcMeasure stepK θ₀) =
      ∫⁻ h, f h ∂(inst.mcPartialTraj stepK θ₀ 0 (n + 1) (fun _ => inst.defaultStep)) := by
    rw [← inst.mc_map_frestrictLe stepK θ₀ (n + 1),
        lintegral_map hf (Preorder.measurable_frestrictLe (n + 1))]
  rw [h1, mcPartialTraj, Kernel.partialTraj_succ_of_le (X := fun _ : ℕ => Step inst.K) (Nat.zero_le n)]
  rw [Kernel.map_apply _ hmIic, lintegral_map hf hmIic,
      Kernel.lintegral_comp _ _ _ (g := fun p => f (IicProdIoc (X := fun _ : ℕ => Step inst.K) n (n + 1) p))
        (hf.comp hmIic)]
  have hinner : ∀ h : Π _ : Finset.Iic n, Step inst.K,
      ∫⁻ p, f (IicProdIoc (X := fun _ : ℕ => Step inst.K) n (n + 1) p)
        ∂((Kernel.id ×ₖ ((inst.trajKernel stepK θ₀ n).map
          (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Step inst.K) n))) h) =
      ∫⁻ z, f (snocIic h z) ∂(stepK (inst.prefixTheta θ₀ n h)) := by
    intro h
    have hmeas_p : Measurable (fun p : (Π _ : Finset.Iic n, Step inst.K) ×
        (Π _ : Finset.Ioc n (n + 1), Step inst.K) =>
        f (IicProdIoc (X := fun _ : ℕ => Step inst.K) n (n + 1) p)) := hf.comp hmIic
    have hmeas_b : Measurable (fun b : Π _ : Finset.Ioc n (n + 1), Step inst.K =>
        f (IicProdIoc (X := fun _ : ℕ => Step inst.K) n (n + 1) (h, b))) :=
      hmeas_p.comp (measurable_prodMk_left (x := h))
    rw [Kernel.lintegral_id_prod hmeas_p,
        Kernel.map_apply _ hmPi,
        lintegral_map hmeas_b hmPi]
    congr 1 with z
    simp only [IicProdIoc_piSingleton_eq_snocIic]
  simp_rw [hinner]
  have hmeas_inner : Measurable (fun h : Π _ : Finset.Iic n, Step inst.K =>
      ∫⁻ z, f (snocIic h z) ∂(stepK (inst.prefixTheta θ₀ n h))) := by
    change Measurable (fun h => ∫⁻ z, f (snocIic h z) ∂(inst.trajKernel stepK θ₀ n h))
    exact Measurable.lintegral_kernel_prod_right (hf.comp measurable_snocIic)
  rw [← inst.mc_map_frestrictLe stepK θ₀ n,
      lintegral_map hmeas_inner (Preorder.measurable_frestrictLe n)]
  congr 1 with ω
  rw [inst.prefixTheta_frestrictLe]

lemma mc_integral_succ (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K)) [IsMarkovKernel stepK]
    (θ₀ : Fin inst.K → ℝ) (n : ℕ)
    {f : (Π _ : Finset.Iic (n + 1), Step inst.K) → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable (fun ω => f (Preorder.frestrictLe (n + 1) ω)) (inst.mcMeasure stepK θ₀)) :
    ∫ ω, f (Preorder.frestrictLe (n + 1) ω) ∂(inst.mcMeasure stepK θ₀) =
      ∫ ω, (∫ z, f (snocIic (Preorder.frestrictLe n ω) z) ∂(stepK (inst.trajTheta θ₀ ω n)))
        ∂(inst.mcMeasure stepK θ₀) := by
  have hf_int' : Integrable f (inst.mcPartialTraj stepK θ₀ 0 (n + 1) (fun _ => inst.defaultStep)) := by
    rw [← inst.mc_map_frestrictLe stepK θ₀ (n + 1)]
    exact (integrable_map_measure hf_meas.aestronglyMeasurable
      (Preorder.measurable_frestrictLe (n + 1)).aemeasurable).mpr hf_int
  have h1 : ∫ ω, f (Preorder.frestrictLe (n + 1) ω) ∂(inst.mcMeasure stepK θ₀) =
      ∫ h, f h ∂(inst.mcPartialTraj stepK θ₀ 0 (n + 1) (fun _ => inst.defaultStep)) := by
    rw [← inst.mc_map_frestrictLe stepK θ₀ (n + 1),
        integral_map (Preorder.measurable_frestrictLe (n + 1)).aemeasurable
          hf_meas.aestronglyMeasurable]
  rw [h1]
  have hmIic : Measurable (IicProdIoc (X := fun _ : ℕ => Step inst.K) n (n + 1)) :=
    measurable_IicProdIoc
  have hmPi : Measurable (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Step inst.K) n) :=
    (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Step inst.K) n).measurable
  have hf_int_prod : Integrable (f ∘ IicProdIoc (X := fun _ : ℕ => Step inst.K) n (n + 1))
      (((Kernel.id ×ₖ ((inst.trajKernel stepK θ₀ n).map
        (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Step inst.K) n))) ∘ₖ
        inst.mcPartialTraj stepK θ₀ 0 n) (fun _ => inst.defaultStep)) := by
    rw [mcPartialTraj, Kernel.partialTraj_succ_of_le (X := fun _ : ℕ => Step inst.K) (Nat.zero_le n),
        Kernel.map_apply _ hmIic] at hf_int'
    exact (integrable_map_measure hf_meas.aestronglyMeasurable hmIic.aemeasurable).mp hf_int'
  rw [mcPartialTraj, Kernel.partialTraj_succ_of_le (X := fun _ : ℕ => Step inst.K) (Nat.zero_le n),
      Kernel.map_apply _ hmIic,
      integral_map hmIic.aemeasurable hf_meas.aestronglyMeasurable]
  change ∫ p, (f ∘ IicProdIoc (X := fun _ : ℕ => Step inst.K) n (n + 1)) p
      ∂(((Kernel.id ×ₖ ((inst.trajKernel stepK θ₀ n).map
        (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Step inst.K) n))) ∘ₖ
        inst.mcPartialTraj stepK θ₀ 0 n) (fun _ => inst.defaultStep)) = _
  rw [Kernel.integral_comp hf_int_prod]
  have hinner_eq : ∀ h : Π _ : Finset.Iic n, Step inst.K,
      ∫ p, (f ∘ IicProdIoc (X := fun _ : ℕ => Step inst.K) n (n + 1)) p
        ∂((Kernel.id ×ₖ ((inst.trajKernel stepK θ₀ n).map
          (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Step inst.K) n))) h) =
      ∫ z, f (snocIic h z) ∂(stepK (inst.prefixTheta θ₀ n h)) := by
    intro h
    have hprod_eq : (Kernel.id ×ₖ ((inst.trajKernel stepK θ₀ n).map
          (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Step inst.K) n))) h =
        (((inst.trajKernel stepK θ₀ n).map
          (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Step inst.K) n)) h).map (Prod.mk h) := by
      rw [Kernel.prod_apply, Kernel.id_apply]
      ext s hs
      rw [Measure.prod_apply hs, Measure.map_apply measurable_prodMk_left hs,
          lintegral_dirac' _ (measurable_measure_prodMk_left hs)]
    have hmeas_b : Measurable (fun b : Π _ : Finset.Ioc n (n + 1), Step inst.K =>
        (f ∘ IicProdIoc (X := fun _ : ℕ => Step inst.K) n (n + 1)) (h, b)) :=
      (hf_meas.comp hmIic).comp (measurable_prodMk_left (x := h))
    rw [hprod_eq,
        integral_map measurable_prodMk_left.aemeasurable (hf_meas.comp hmIic).aestronglyMeasurable,
        Kernel.map_apply _ hmPi,
        integral_map hmPi.aemeasurable hmeas_b.aestronglyMeasurable]
    congr 1 with z
    simp only [Function.comp_apply, IicProdIoc_piSingleton_eq_snocIic]
  simp_rw [hinner_eq]
  have hmeas_inner : StronglyMeasurable (fun h : Π _ : Finset.Iic n, Step inst.K =>
      ∫ z, f (snocIic h z) ∂(stepK (inst.prefixTheta θ₀ n h))) := by
    change StronglyMeasurable (fun h => ∫ z, f (snocIic h z) ∂(inst.trajKernel stepK θ₀ n h))
    have hm_unc : StronglyMeasurable (Function.uncurry
        (fun (h : Π _ : Finset.Iic n, Step inst.K) (z : Step inst.K) => f (snocIic h z))) :=
      (hf_meas.comp measurable_snocIic).stronglyMeasurable
    exact hm_unc.integral_kernel_prod_right
  rw [← inst.mc_map_frestrictLe stepK θ₀ n,
      integral_map (Preorder.measurable_frestrictLe n).aemeasurable
        hmeas_inner.aestronglyMeasurable]
  congr 1 with ω
  rw [inst.prefixTheta_frestrictLe]

-- Prefix shift and Markov property at any deterministic time m

def shiftTraj (m : ℕ) (ω : ℕ → Step inst.K) : ℕ → Step inst.K :=
  fun k => if k = 0 then inst.defaultStep else ω (m + k)

lemma measurable_shiftTraj (m : ℕ) : Measurable (inst.shiftTraj m) := by
  unfold shiftTraj
  refine measurable_pi_lambda _ fun k => ?_
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    exact measurable_pi_apply (m + k)

lemma trajTheta_shiftTraj (θ₀ : Fin inst.K → ℝ) (ω : ℕ → Step inst.K) (m k : ℕ) :
    inst.trajTheta (inst.trajTheta θ₀ ω m) (inst.shiftTraj m ω) k =
      inst.trajTheta θ₀ ω (m + k) := by
  induction k with
  | zero => simp [trajTheta]
  | succ k ih =>
    ext a
    rw [show m + (k + 1) = (m + k) + 1 by omega]
    simp only [trajTheta, ih, shiftTraj, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_assoc]

def shiftPrefix (m b : ℕ) (h : Π _ : Finset.Iic (m + b), Step inst.K) :
    Π _ : Finset.Iic b, Step inst.K :=
  fun i => if i.1 = 0 then inst.defaultStep
    else h ⟨m + i.1, Finset.mem_Iic.mpr (by have := Finset.mem_Iic.mp i.2; omega)⟩

lemma measurable_shiftPrefix (m b : ℕ) : Measurable (inst.shiftPrefix m b) := by
  unfold shiftPrefix
  refine measurable_pi_lambda _ fun i => ?_
  by_cases hi : i.1 = 0
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    exact measurable_pi_apply _

lemma shiftPrefix_frestrictLe (m b : ℕ) (ω : ℕ → Step inst.K) :
    inst.shiftPrefix m b (Preorder.frestrictLe (m + b) ω) =
      Preorder.frestrictLe b (inst.shiftTraj m ω) := by
  funext i
  simp only [shiftPrefix, shiftTraj, Preorder.frestrictLe_apply]

lemma prefixTheta_shiftPrefix (θ₀ : Fin inst.K → ℝ) {m b : ℕ}
    (h : Π _ : Finset.Iic (m + b), Step inst.K) :
    inst.prefixTheta (inst.prefixTheta θ₀ m (prefixRestrict (Nat.le_add_right m b) h)) b
      (inst.shiftPrefix m b h) = inst.prefixTheta θ₀ (m + b) h := by
  ext a
  simp only [prefixTheta, Fin.sum_univ_add, add_assoc]
  have hsum2 : ∑ r : Fin b, inst.stepDelta
        (inst.shiftPrefix m b h ⟨r.1 + 1, Finset.mem_Iic.mpr (by omega)⟩) a =
      ∑ r : Fin b, inst.stepDelta
        (h ⟨(Fin.natAdd m r).1 + 1, Finset.mem_Iic.mpr (by omega)⟩) a := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have hne : r.1 + 1 ≠ 0 := by omega
    simp only [shiftPrefix, hne, ↓reduceIte]
    rfl
  rw [hsum2]
  rfl

lemma partialTraj_ae_prefixRestrict (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K))
    [IsMarkovKernel stepK] (θ₀ : Fin inst.K → ℝ) (m b : ℕ)
    (x : Π _ : Finset.Iic m, Step inst.K) :
    ∀ᵐ h ∂(inst.mcPartialTraj stepK θ₀ m (m + b) x),
      prefixRestrict (Nat.le_add_right m b) h = x := by
  have hmap := Kernel.partialTraj_map_frestrictLe₂_apply (X := fun _ => Step inst.K)
    (κ := inst.trajKernel stepK θ₀) x (Nat.le_add_right m b)
  rw [Kernel.partialTraj_self, Kernel.id_apply] at hmap
  rw [ae_iff]
  have hpre : {h | ¬ prefixRestrict (Nat.le_add_right m b) h = x} =
      prefixRestrict (Nat.le_add_right m b) ⁻¹' {x}ᶜ := rfl
  rw [hpre, ← Measure.map_apply (measurable_prefixRestrict (Nat.le_add_right m b))
    (measurableSet_singleton x).compl]
  change ((inst.mcPartialTraj stepK θ₀ m (m + b) x).map (prefixRestrict (Nat.le_add_right m b))) {x}ᶜ = 0
  rw [hmap]
  simp

lemma partialTraj_map_shiftPrefix (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K))
    [IsMarkovKernel stepK] (θ₀ : Fin inst.K → ℝ) (m b : ℕ)
    (x : Π _ : Finset.Iic m, Step inst.K) :
    (inst.mcPartialTraj stepK θ₀ m (m + b) x).map (inst.shiftPrefix m b) =
      inst.mcPartialTraj stepK (inst.prefixTheta θ₀ m x) 0 b (fun _ => inst.defaultStep) := by
  induction b with
  | zero =>
    ext s hs
    rw [Measure.map_apply (inst.measurable_shiftPrefix m 0) hs]
    simp only [Nat.add_zero, mcPartialTraj, Kernel.partialTraj_self, Kernel.id_apply,
      Measure.dirac_apply' _ hs]
    have hEq : inst.shiftPrefix m 0 x = fun _ => inst.defaultStep := by
      funext i
      have hi0 : i.1 = 0 := by have := Finset.mem_Iic.mp i.2; omega
      simp [shiftPrefix, hi0]
    by_cases hmem : (fun _ : Finset.Iic 0 => inst.defaultStep) ∈ s
    · simp [Set.mem_preimage, hEq, hmem]
    · simp [Set.mem_preimage, hEq, hmem]
  | succ b ih =>
    ext s hs
    have hm1 : Measurable (inst.shiftPrefix m (b + 1)) := inst.measurable_shiftPrefix m (b + 1)
    rw [Measure.map_apply hm1 hs]
    rw [← MeasureTheory.lintegral_indicator_one (hs.preimage hm1)]
    rw [← MeasureTheory.lintegral_indicator_one hs]
    have hstep_lhs :
        ∫⁻ h, (inst.shiftPrefix m (b + 1) ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) h
          ∂(inst.mcPartialTraj stepK θ₀ m (m + (b + 1)) x) =
        ∫⁻ h, (∫⁻ z, s.indicator (fun _ => (1 : ℝ≥0∞)) (snocIic (inst.shiftPrefix m b h) z)
          ∂(stepK (inst.prefixTheta θ₀ (m + b) h)))
          ∂(inst.mcPartialTraj stepK θ₀ m (m + b) x) := by
      have hmIic : Measurable (IicProdIoc (X := fun _ : ℕ => Step inst.K) (m + b) (m + b + 1)) :=
        measurable_IicProdIoc
      have hmPi : Measurable (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Step inst.K) (m + b)) :=
        (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Step inst.K) (m + b)).measurable
      let f_ind : (Π _ : Finset.Iic (m + b + 1), Step inst.K) → ℝ≥0∞ :=
        fun h => (inst.shiftPrefix m (b + 1) ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) h
      have hind : Measurable f_ind := measurable_const.indicator (hs.preimage hm1)
      change ∫⁻ h, f_ind h ∂(inst.mcPartialTraj stepK θ₀ m (m + b + 1) x) = _
      have hmeas_p : Measurable (fun p : (Π _ : Finset.Iic (m + b), Step inst.K) ×
          (Π _ : Finset.Ioc (m + b) (m + b + 1), Step inst.K) =>
          f_ind (IicProdIoc (X := fun _ : ℕ => Step inst.K) (m + b) (m + b + 1) p)) :=
        hind.comp hmIic
      rw [mcPartialTraj, Kernel.partialTraj_succ_of_le (X := fun _ : ℕ => Step inst.K) (Nat.le_add_right m b),
          Kernel.map_apply _ hmIic, lintegral_map hind hmIic,
          Kernel.lintegral_comp _ _ _ hmeas_p]
      congr 1 with h
      have hmeas_b : Measurable (fun b₁ : Π _ : Finset.Ioc (m + b) (m + b + 1), Step inst.K =>
          f_ind (IicProdIoc (X := fun _ : ℕ => Step inst.K) (m + b) (m + b + 1) (h, b₁))) :=
        hmeas_p.comp (measurable_prodMk_left (x := h))
      rw [Kernel.lintegral_id_prod hmeas_p,
          Kernel.map_apply _ hmPi,
          lintegral_map hmeas_b hmPi]
      congr 1 with z
      simp only [f_ind, IicProdIoc_piSingleton_eq_snocIic]
      have hcomm : inst.shiftPrefix m (b + 1) (snocIic h z) =
          snocIic (inst.shiftPrefix m b h) z := by
        funext i
        simp only [shiftPrefix, snocIic]
        by_cases hi0 : i.1 = 0
        · simp [hi0]
        · simp only [hi0, ↓reduceIte]
          by_cases hib : i.1 ≤ b
          · have hmb : m + i.1 ≤ m + b := by omega
            simp [hib, hmb]
          · have hmb : ¬ (m + i.1 ≤ m + b) := by omega
            simp [hib, hmb]
      by_cases hmem : snocIic (inst.shiftPrefix m b h) z ∈ s
      · simp [Set.mem_preimage, hcomm, hmem]
      · simp [Set.mem_preimage, hcomm, hmem]
    have hstep_rhs :
        ∫⁻ h, s.indicator (fun _ => (1 : ℝ≥0∞)) h
          ∂(inst.mcPartialTraj stepK (inst.prefixTheta θ₀ m x) 0 (b + 1)
            (fun _ => inst.defaultStep)) =
        ∫⁻ h, (∫⁻ z, s.indicator (fun _ => (1 : ℝ≥0∞)) (snocIic h z)
          ∂(stepK (inst.prefixTheta (inst.prefixTheta θ₀ m x) b h)))
          ∂(inst.mcPartialTraj stepK (inst.prefixTheta θ₀ m x) 0 b
            (fun _ => inst.defaultStep)) := by
      have hmIic : Measurable (IicProdIoc (X := fun _ : ℕ => Step inst.K) b (b + 1)) :=
        measurable_IicProdIoc
      have hmPi : Measurable (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Step inst.K) b) :=
        (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Step inst.K) b).measurable
      let f_ind : (Π _ : Finset.Iic (b + 1), Step inst.K) → ℝ≥0∞ :=
        s.indicator (fun _ => (1 : ℝ≥0∞))
      have hind : Measurable f_ind := measurable_const.indicator hs
      change ∫⁻ h, f_ind h ∂(inst.mcPartialTraj stepK (inst.prefixTheta θ₀ m x) 0 (b + 1)
        (fun _ => inst.defaultStep)) = _
      have hmeas_p : Measurable (fun p : (Π _ : Finset.Iic b, Step inst.K) ×
          (Π _ : Finset.Ioc b (b + 1), Step inst.K) =>
          f_ind (IicProdIoc (X := fun _ : ℕ => Step inst.K) b (b + 1) p)) :=
        hind.comp hmIic
      rw [mcPartialTraj, Kernel.partialTraj_succ_of_le (X := fun _ : ℕ => Step inst.K) (Nat.zero_le b),
          Kernel.map_apply _ hmIic, lintegral_map hind hmIic,
          Kernel.lintegral_comp _ _ _ hmeas_p]
      congr 1 with h
      have hmeas_b : Measurable (fun b₁ : Π _ : Finset.Ioc b (b + 1), Step inst.K =>
          f_ind (IicProdIoc (X := fun _ : ℕ => Step inst.K) b (b + 1) (h, b₁))) :=
        hmeas_p.comp (measurable_prodMk_left (x := h))
      rw [Kernel.lintegral_id_prod hmeas_p,
          Kernel.map_apply _ hmPi,
          lintegral_map hmeas_b hmPi]
      congr 1 with z
      simp only [f_ind, IicProdIoc_piSingleton_eq_snocIic]
    change ∫⁻ h, (inst.shiftPrefix m (b + 1) ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) h
          ∂(inst.mcPartialTraj stepK θ₀ m (m + (b + 1)) x) =
        ∫⁻ h, s.indicator (fun _ => (1 : ℝ≥0∞)) h
          ∂(inst.mcPartialTraj stepK (inst.prefixTheta θ₀ m x) 0 (b + 1) (fun _ => inst.defaultStep))
    rw [hstep_lhs, hstep_rhs, ← ih]
    have hmeas_g : Measurable (fun h : Π _ : Finset.Iic b, Step inst.K =>
        ∫⁻ z, s.indicator (fun _ => (1 : ℝ≥0∞)) (snocIic h z)
          ∂(stepK (inst.prefixTheta (inst.prefixTheta θ₀ m x) b h))) := by
      change Measurable (fun h => ∫⁻ z, s.indicator (fun _ => (1 : ℝ≥0∞)) (snocIic h z)
        ∂(inst.trajKernel stepK (inst.prefixTheta θ₀ m x) b h))
      exact Measurable.lintegral_kernel_prod_right
        ((measurable_const.indicator hs).comp measurable_snocIic)
    rw [lintegral_map hmeas_g (inst.measurable_shiftPrefix m b)]
    refine lintegral_congr_ae ?_
    filter_upwards [inst.partialTraj_ae_prefixRestrict stepK θ₀ m b x] with h hh
    rw [← hh, inst.prefixTheta_shiftPrefix]

lemma mc_partialTraj_lintegral_shift (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K))
    [IsMarkovKernel stepK] (θ₀ : Fin inst.K → ℝ) (m b : ℕ)
    {g : (Π _ : Finset.Iic m, Step inst.K) → (Π _ : Finset.Iic b, Step inst.K) → ℝ≥0∞}
    (hg : Measurable g.uncurry) (x : Π _ : Finset.Iic m, Step inst.K) :
    ∫⁻ h, g (prefixRestrict (Nat.le_add_right m b) h) (inst.shiftPrefix m b h)
        ∂(inst.mcPartialTraj stepK θ₀ m (m + b) x) =
      ∫⁻ ω', g x (Preorder.frestrictLe b ω')
        ∂(inst.mcMeasure stepK (inst.prefixTheta θ₀ m x)) := by
  have hcongr : ∫⁻ h, g (prefixRestrict (Nat.le_add_right m b) h) (inst.shiftPrefix m b h)
      ∂(inst.mcPartialTraj stepK θ₀ m (m + b) x) =
      ∫⁻ h, g x (inst.shiftPrefix m b h)
        ∂(inst.mcPartialTraj stepK θ₀ m (m + b) x) := by
    refine lintegral_congr_ae ?_
    filter_upwards [inst.partialTraj_ae_prefixRestrict stepK θ₀ m b x] with h hh
    rw [hh]
  rw [hcongr]
  have hgx : Measurable (fun y : Π _ : Finset.Iic b, Step inst.K => g x y) :=
    hg.comp measurable_prodMk_left
  rw [← lintegral_map hgx (inst.measurable_shiftPrefix m b),
      inst.partialTraj_map_shiftPrefix stepK θ₀ m b x,
      ← inst.mc_map_frestrictLe stepK (inst.prefixTheta θ₀ m x) b,
      lintegral_map hgx (Preorder.measurable_frestrictLe b)]

lemma measurable_mc_lintegral_prefix (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K))
    [IsMarkovKernel stepK] (θ₀ : Fin inst.K → ℝ) (m b : ℕ)
    {g : (Π _ : Finset.Iic m, Step inst.K) → (Π _ : Finset.Iic b, Step inst.K) → ℝ≥0∞}
    (hg : Measurable g.uncurry) :
    Measurable (fun x : Π _ : Finset.Iic m, Step inst.K =>
      ∫⁻ ω', g x (Preorder.frestrictLe b ω')
        ∂(inst.mcMeasure stepK (inst.prefixTheta θ₀ m x))) := by
  have hcomp_meas : Measurable (fun h : Π _ : Finset.Iic (m + b), Step inst.K =>
      g (prefixRestrict (Nat.le_add_right m b) h) (inst.shiftPrefix m b h)) :=
    hg.comp ((measurable_prefixRestrict (Nat.le_add_right m b)).prodMk (inst.measurable_shiftPrefix m b))
  have hm := hcomp_meas.lintegral_kernel (κ := inst.mcPartialTraj stepK θ₀ m (m + b))
  have hfun : (fun x => ∫⁻ h, g (prefixRestrict (Nat.le_add_right m b) h) (inst.shiftPrefix m b h)
      ∂(inst.mcPartialTraj stepK θ₀ m (m + b) x)) =
      (fun x => ∫⁻ ω', g x (Preorder.frestrictLe b ω')
        ∂(inst.mcMeasure stepK (inst.prefixTheta θ₀ m x))) :=
    funext fun x => inst.mc_partialTraj_lintegral_shift stepK θ₀ m b hg x
  rwa [hfun] at hm

lemma mc_lintegral_shift_prefix (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K))
    [IsMarkovKernel stepK] (θ₀ : Fin inst.K → ℝ) (m b : ℕ)
    {g : (Π _ : Finset.Iic m, Step inst.K) → (Π _ : Finset.Iic b, Step inst.K) → ℝ≥0∞}
    (hg : Measurable g.uncurry) :
    ∫⁻ ω, g (Preorder.frestrictLe m ω) (Preorder.frestrictLe b (inst.shiftTraj m ω))
        ∂(inst.mcMeasure stepK θ₀) =
      ∫⁻ ω, (∫⁻ ω', g (Preorder.frestrictLe m ω) (Preorder.frestrictLe b ω')
          ∂(inst.mcMeasure stepK (inst.trajTheta θ₀ ω m)))
        ∂(inst.mcMeasure stepK θ₀) := by
  have hcomp_meas : Measurable (fun h : Π _ : Finset.Iic (m + b), Step inst.K =>
      g (prefixRestrict (Nat.le_add_right m b) h) (inst.shiftPrefix m b h)) :=
    hg.comp ((measurable_prefixRestrict (Nat.le_add_right m b)).prodMk (inst.measurable_shiftPrefix m b))
  have h1 : ∫⁻ ω, g (Preorder.frestrictLe m ω) (Preorder.frestrictLe b (inst.shiftTraj m ω))
        ∂(inst.mcMeasure stepK θ₀) =
      ∫⁻ h, g (prefixRestrict (Nat.le_add_right m b) h) (inst.shiftPrefix m b h)
        ∂(inst.mcPartialTraj stepK θ₀ 0 (m + b) (fun _ => inst.defaultStep)) := by
    rw [← inst.mc_map_frestrictLe stepK θ₀ (m + b),
        lintegral_map hcomp_meas (Preorder.measurable_frestrictLe (m + b))]
    refine lintegral_congr fun ω => ?_
    rw [inst.shiftPrefix_frestrictLe]
    rfl
  rw [h1, mcPartialTraj,
      ← Kernel.partialTraj_comp_partialTraj (X := fun _ => Step inst.K) (Nat.zero_le m) (Nat.le_add_right m b),
      Kernel.lintegral_comp _ _ _ hcomp_meas]
  have h2 : ∫⁻ x, (∫⁻ h, g (prefixRestrict (Nat.le_add_right m b) h) (inst.shiftPrefix m b h)
        ∂(inst.mcPartialTraj stepK θ₀ m (m + b) x))
      ∂(inst.mcPartialTraj stepK θ₀ 0 m (fun _ => inst.defaultStep)) =
      ∫⁻ x, (∫⁻ ω', g x (Preorder.frestrictLe b ω')
        ∂(inst.mcMeasure stepK (inst.prefixTheta θ₀ m x)))
      ∂(inst.mcPartialTraj stepK θ₀ 0 m (fun _ => inst.defaultStep)) :=
    lintegral_congr fun x => inst.mc_partialTraj_lintegral_shift stepK θ₀ m b hg x
  change ∫⁻ x, (∫⁻ h, g (prefixRestrict (Nat.le_add_right m b) h) (inst.shiftPrefix m b h)
        ∂(inst.mcPartialTraj stepK θ₀ m (m + b) x))
      ∂(inst.mcPartialTraj stepK θ₀ 0 m (fun _ => inst.defaultStep)) = _
  rw [h2]
  have hmeas_out := inst.measurable_mc_lintegral_prefix stepK θ₀ m b hg
  rw [← inst.mc_map_frestrictLe stepK θ₀ m,
      lintegral_map hmeas_out (Preorder.measurable_frestrictLe m)]
  refine lintegral_congr fun ω => ?_
  rw [inst.prefixTheta_frestrictLe]

lemma measurable_mc_lintegral_step (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K))
    [IsMarkovKernel stepK] (θ₀ : Fin inst.K → ℝ) (b : ℕ)
    {G : (Fin inst.K → ℝ) → (Π _ : Finset.Iic b, Step inst.K) → ℝ≥0∞}
    (hG : Measurable G.uncurry) :
    Measurable (fun z : Step inst.K =>
      ∫⁻ ω', G (fun a => θ₀ a + inst.stepDelta z a) (Preorder.frestrictLe b ω')
        ∂(inst.mcMeasure stepK (fun a => θ₀ a + inst.stepDelta z a))) := by
  let g : (Π _ : Finset.Iic 1, Step inst.K) → (Π _ : Finset.Iic b, Step inst.K) → ℝ≥0∞ :=
    fun h1 hb => G (inst.prefixTheta θ₀ 1 h1) hb
  have hg : Measurable g.uncurry :=
    hG.comp (((inst.measurable_prefixTheta θ₀ 1).comp measurable_fst).prodMk measurable_snd)
  have hH_meas := inst.measurable_mc_lintegral_prefix stepK θ₀ 1 b hg
  have hsnoc : Measurable (fun z : Step inst.K => snocIic (fun _ : Finset.Iic 0 => inst.defaultStep) z) :=
    measurable_snocIic_right (fun _ : Finset.Iic 0 => inst.defaultStep)
  have hcomp : Measurable (fun z : Step inst.K =>
      ∫⁻ ω', g (snocIic (fun _ : Finset.Iic 0 => inst.defaultStep) z) (Preorder.frestrictLe b ω')
        ∂(inst.mcMeasure stepK (inst.prefixTheta θ₀ 1 (snocIic (fun _ : Finset.Iic 0 => inst.defaultStep) z)))) :=
    hH_meas.comp hsnoc
  have hfun : (fun z : Step inst.K =>
      ∫⁻ ω', g (snocIic (fun _ : Finset.Iic 0 => inst.defaultStep) z) (Preorder.frestrictLe b ω')
        ∂(inst.mcMeasure stepK (inst.prefixTheta θ₀ 1 (snocIic (fun _ : Finset.Iic 0 => inst.defaultStep) z)))) =
      (fun z : Step inst.K =>
        ∫⁻ ω', G (fun a => θ₀ a + inst.stepDelta z a) (Preorder.frestrictLe b ω')
          ∂(inst.mcMeasure stepK (fun a => θ₀ a + inst.stepDelta z a))) := by
    funext z
    have hθz : inst.prefixTheta θ₀ 1 (snocIic (fun _ : Finset.Iic 0 => inst.defaultStep) z) =
        fun a => θ₀ a + inst.stepDelta z a := by
      rw [inst.prefixTheta_snocIic]; ext a; simp [prefixTheta]
    simp only [g, hθz]
  rwa [hfun] at hcomp

lemma mc_lintegral_one_step (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K))
    [IsMarkovKernel stepK] (θ₀ : Fin inst.K → ℝ) (b : ℕ)
    {G : (Fin inst.K → ℝ) → (Π _ : Finset.Iic b, Step inst.K) → ℝ≥0∞}
    (hG : Measurable G.uncurry) :
    ∫⁻ ω, G (inst.trajTheta θ₀ ω 1) (Preorder.frestrictLe b (inst.shiftTraj 1 ω))
        ∂(inst.mcMeasure stepK θ₀) =
      ∫⁻ z, (∫⁻ ω', G (fun a => θ₀ a + inst.stepDelta z a) (Preorder.frestrictLe b ω')
          ∂(inst.mcMeasure stepK (fun a => θ₀ a + inst.stepDelta z a)))
        ∂(stepK θ₀) := by
  let g : (Π _ : Finset.Iic 1, Step inst.K) → (Π _ : Finset.Iic b, Step inst.K) → ℝ≥0∞ :=
    fun h1 hb => G (inst.prefixTheta θ₀ 1 h1) hb
  have hg : Measurable g.uncurry :=
    hG.comp (((inst.measurable_prefixTheta θ₀ 1).comp measurable_fst).prodMk measurable_snd)
  have h1 : ∫⁻ ω, G (inst.trajTheta θ₀ ω 1) (Preorder.frestrictLe b (inst.shiftTraj 1 ω))
        ∂(inst.mcMeasure stepK θ₀) =
      ∫⁻ ω, g (Preorder.frestrictLe 1 ω) (Preorder.frestrictLe b (inst.shiftTraj 1 ω))
        ∂(inst.mcMeasure stepK θ₀) :=
    lintegral_congr fun ω => by simp [g, inst.prefixTheta_frestrictLe]
  rw [h1, inst.mc_lintegral_shift_prefix stepK θ₀ 1 b hg]
  let H : (Π _ : Finset.Iic 1, Step inst.K) → ℝ≥0∞ :=
    fun h1 => ∫⁻ ω', g h1 (Preorder.frestrictLe b ω')
      ∂(inst.mcMeasure stepK (inst.prefixTheta θ₀ 1 h1))
  have hH_meas : Measurable H := inst.measurable_mc_lintegral_prefix stepK θ₀ 1 b hg
  have h2 : ∫⁻ ω, (∫⁻ ω', g (Preorder.frestrictLe 1 ω) (Preorder.frestrictLe b ω')
        ∂(inst.mcMeasure stepK (inst.trajTheta θ₀ ω 1)))
        ∂(inst.mcMeasure stepK θ₀) =
      ∫⁻ ω, H (Preorder.frestrictLe 1 ω) ∂(inst.mcMeasure stepK θ₀) :=
    lintegral_congr fun ω => by simp [H, inst.prefixTheta_frestrictLe]
  rw [h2, inst.mc_lintegral_succ stepK θ₀ 0 hH_meas]
  have hconst0 : ∀ ω,
      ∫⁻ z, H (snocIic (Preorder.frestrictLe 0 ω) z) ∂(stepK (inst.trajTheta θ₀ ω 0)) =
      ∫⁻ z, (∫⁻ ω', G (fun a => θ₀ a + inst.stepDelta z a) (Preorder.frestrictLe b ω')
        ∂(inst.mcMeasure stepK (fun a => θ₀ a + inst.stepDelta z a))) ∂(stepK θ₀) := by
    intro ω
    change ∫⁻ z, H (snocIic (Preorder.frestrictLe 0 ω) z) ∂(stepK θ₀) = _
    refine lintegral_congr fun z => ?_
    have hθz : inst.prefixTheta θ₀ 1 (snocIic (Preorder.frestrictLe 0 ω) z) =
        fun a => θ₀ a + inst.stepDelta z a := by
      rw [inst.prefixTheta_snocIic]; ext a; simp [prefixTheta]
    simp only [H, g, hθz]
  rw [lintegral_congr hconst0, lintegral_const, measure_univ, mul_one]

-- Reusable weighted pair kernel builder (used by origStepKernel, jumpStepKernel, and tiltedStepKernel)

def weightedStepMeasure (w : (Fin inst.K → ℝ) → Fin inst.K → Fin inst.K → ℝ)
    (pairMeas : Fin inst.K → Fin inst.K → Measure (ℝ × ℝ))
    (θ : Fin inst.K → ℝ) : Measure (Step inst.K) :=
  ∑ i : Fin inst.K, ∑ j : Fin inst.K,
    ENNReal.ofReal (w θ i j) • ((Measure.dirac (i, j)).prod (pairMeas i j))

lemma weightedStepMeasure_apply (w : (Fin inst.K → ℝ) → Fin inst.K → Fin inst.K → ℝ)
    (pairMeas : Fin inst.K → Fin inst.K → Measure (ℝ × ℝ))
    (θ : Fin inst.K → ℝ) (s : Set (Step inst.K)) :
    inst.weightedStepMeasure w pairMeas θ s =
      ∑ i : Fin inst.K, ∑ j : Fin inst.K,
        ENNReal.ofReal (w θ i j) * ((Measure.dirac (i, j)).prod (pairMeas i j)) s := by
  unfold weightedStepMeasure
  simp [Measure.finset_sum_apply]

lemma weightedStepMeasure_isProb (w : (Fin inst.K → ℝ) → Fin inst.K → Fin inst.K → ℝ)
    (pairMeas : Fin inst.K → Fin inst.K → Measure (ℝ × ℝ))
    (hw_nn : ∀ θ i j, 0 ≤ w θ i j) (hw_sum : ∀ θ, ∑ i, ∑ j, w θ i j = 1)
    (hp_prob : ∀ i j, IsProbabilityMeasure (pairMeas i j)) (θ : Fin inst.K → ℝ) :
    IsProbabilityMeasure (inst.weightedStepMeasure w pairMeas θ) := by
  constructor
  rw [inst.weightedStepMeasure_apply]
  have h1 : ∀ i j : Fin inst.K, ((Measure.dirac (i, j)).prod (pairMeas i j)) Set.univ = 1 := by
    intro i j
    haveI := hp_prob i j
    exact measure_univ
  simp_rw [h1, mul_one]
  have h2 : ∑ i : Fin inst.K, ∑ j : Fin inst.K, ENNReal.ofReal (w θ i j) =
      ENNReal.ofReal (∑ i : Fin inst.K, ∑ j : Fin inst.K, w θ i j) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hw_nn θ i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (ENNReal.ofReal_sum_of_nonneg (fun j _ => hw_nn θ i j)).symm
  rw [h2, hw_sum θ, ENNReal.ofReal_one]

def weightedStepKernel (w : (Fin inst.K → ℝ) → Fin inst.K → Fin inst.K → ℝ)
    (pairMeas : Fin inst.K → Fin inst.K → Measure (ℝ × ℝ))
    (hw_meas : ∀ i j, Measurable (fun θ => w θ i j)) :
    Kernel (Fin inst.K → ℝ) (Step inst.K) where
  toFun := inst.weightedStepMeasure w pairMeas
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
    simp_rw [inst.weightedStepMeasure_apply]
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact (ENNReal.measurable_ofReal.comp (hw_meas i j)).mul measurable_const

lemma weightedStepKernel_apply (w : (Fin inst.K → ℝ) → Fin inst.K → Fin inst.K → ℝ)
    (pairMeas : Fin inst.K → Fin inst.K → Measure (ℝ × ℝ))
    (hw_meas : ∀ i j, Measurable (fun θ => w θ i j)) (θ : Fin inst.K → ℝ) :
    inst.weightedStepKernel w pairMeas hw_meas θ = inst.weightedStepMeasure w pairMeas θ := rfl

lemma weightedStepKernel_isMarkov (w : (Fin inst.K → ℝ) → Fin inst.K → Fin inst.K → ℝ)
    (pairMeas : Fin inst.K → Fin inst.K → Measure (ℝ × ℝ))
    (hw_nn : ∀ θ i j, 0 ≤ w θ i j) (hw_sum : ∀ θ, ∑ i, ∑ j, w θ i j = 1)
    (hw_meas : ∀ i j, Measurable (fun θ => w θ i j))
    (hp_prob : ∀ i j, IsProbabilityMeasure (pairMeas i j)) :
    IsMarkovKernel (inst.weightedStepKernel w pairMeas hw_meas) :=
  ⟨fun θ => inst.weightedStepMeasure_isProb w pairMeas hw_nn hw_sum hp_prob θ⟩

lemma lintegral_weightedStepMeasure (w : (Fin inst.K → ℝ) → Fin inst.K → Fin inst.K → ℝ)
    (pairMeas : Fin inst.K → Fin inst.K → Measure (ℝ × ℝ))
    (hp_prob : ∀ i j, IsProbabilityMeasure (pairMeas i j))
    (θ : Fin inst.K → ℝ) {f : Step inst.K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(inst.weightedStepMeasure w pairMeas θ) =
      ∑ i : Fin inst.K, ∑ j : Fin inst.K,
        ENNReal.ofReal (w θ i j) * ∫⁻ p, f ((i, j), p) ∂(pairMeas i j) := by
  unfold weightedStepMeasure
  rw [lintegral_finset_sum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finset_sum_measure]
  refine Finset.sum_congr rfl fun j _ => ?_
  haveI := hp_prob i j
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_prod _ hf.aemeasurable,
      lintegral_dirac' _ (hf.lintegral_prod_right')]

lemma dirac_prod_eq_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : α) (μ : Measure β) [SFinite μ] :
    (Measure.dirac a).prod μ = μ.map (Prod.mk a) := by
  ext s hs
  rw [Measure.prod_apply hs, Measure.map_apply measurable_prodMk_left hs,
      lintegral_dirac' _ (measurable_measure_prodMk_left hs)]

lemma integral_weightedStepMeasure (w : (Fin inst.K → ℝ) → Fin inst.K → Fin inst.K → ℝ)
    (pairMeas : Fin inst.K → Fin inst.K → Measure (ℝ × ℝ))
    (hw_nn : ∀ θ i j, 0 ≤ w θ i j)
    (hp_prob : ∀ i j, IsProbabilityMeasure (pairMeas i j))
    (θ : Fin inst.K → ℝ) {f : Step inst.K → ℝ} (hf_meas : Measurable f)
    (hf_int : ∀ i j, Integrable (fun p => f ((i, j), p)) (pairMeas i j)) :
    ∫ z, f z ∂(inst.weightedStepMeasure w pairMeas θ) =
      ∑ i : Fin inst.K, ∑ j : Fin inst.K,
        w θ i j * ∫ p, f ((i, j), p) ∂(pairMeas i j) := by
  have hint_prod : ∀ i j : Fin inst.K,
      Integrable f ((Measure.dirac (i, j)).prod (pairMeas i j)) := by
    intro i j
    haveI := hp_prob i j
    rw [dirac_prod_eq_map]
    exact (integrable_map_measure hf_meas.aestronglyMeasurable
      measurable_prodMk_left.aemeasurable).mpr (hf_int i j)
  have hint_comp : ∀ i j : Fin inst.K,
      Integrable f (ENNReal.ofReal (w θ i j) • ((Measure.dirac (i, j)).prod (pairMeas i j))) :=
    fun i j => (hint_prod i j).smul_measure ENNReal.ofReal_ne_top
  unfold weightedStepMeasure
  rw [integral_finset_sum_measure (fun i _ => integrable_finset_sum_measure.mpr fun j _ => hint_comp i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum_measure (fun j _ => hint_comp i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  haveI := hp_prob i j
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw_nn θ i j), smul_eq_mul,
      dirac_prod_eq_map, integral_map measurable_prodMk_left.aemeasurable
        hf_meas.aestronglyMeasurable]

-- Almost-sure validity of trajectories and 1-step supermartingale induction tools

def ValidTraj (ω : ℕ → Step inst.K) : Prop := ∀ n : ℕ, inst.ValidStep (ω n)

lemma measurableSet_validStep : MeasurableSet {z : Step inst.K | inst.ValidStep z} :=
  (measurableSet_Icc.preimage (measurable_fst.comp measurable_snd)).inter
    (measurableSet_Icc.preimage (measurable_snd.comp measurable_snd))

lemma mc_ae_validTraj (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K)) [IsMarkovKernel stepK]
    (hstep_valid : ∀ θ, stepK θ {z | inst.ValidStep z}ᶜ = 0) (θ₀ : Fin inst.K → ℝ) :
    ∀ᵐ ω ∂(inst.mcMeasure stepK θ₀), inst.ValidTraj ω := by
  unfold ValidTraj
  rw [ae_all_iff]
  intro n
  cases n with
  | zero =>
    have h0 : (inst.mcMeasure stepK θ₀).map (Preorder.frestrictLe 0) =
        Measure.dirac (fun _ => inst.defaultStep) := by
      rw [inst.mc_map_frestrictLe]
      unfold mcPartialTraj
      rw [Kernel.partialTraj_zero, Kernel.deterministic_apply]
      rfl
    rw [ae_iff]
    have hpre : {ω : ℕ → Step inst.K | ¬ inst.ValidStep (ω 0)} =
        Preorder.frestrictLe 0 ⁻¹' {h | ¬ inst.ValidStep (h ⟨0, Finset.mem_Iic.mpr le_rfl⟩)} := rfl
    have hm0 : MeasurableSet {h : Π _ : Finset.Iic 0, Step inst.K |
        ¬ inst.ValidStep (h ⟨0, Finset.mem_Iic.mpr le_rfl⟩)} :=
      inst.measurableSet_validStep.compl.preimage
        (measurable_pi_apply (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 0))
    rw [hpre, ← Measure.map_apply (Preorder.measurable_frestrictLe 0) hm0, h0]
    simp [inst.validStep_default]
  | succ n =>
    rw [ae_iff]
    have hm : MeasurableSet {z : Step inst.K | ¬ inst.ValidStep z} :=
      inst.measurableSet_validStep.compl
    have hm_n : MeasurableSet {h : Π _ : Finset.Iic (n + 1), Step inst.K |
        ¬ inst.ValidStep (h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)} :=
      hm.preimage (measurable_pi_apply (⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (n + 1)))
    have hlin := inst.mc_lintegral_succ stepK θ₀ n
      (f := ({h : Π _ : Finset.Iic (n + 1), Step inst.K |
        ¬ inst.ValidStep (h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)}).indicator (fun _ => (1 : ℝ≥0∞)))
      (measurable_const.indicator hm_n)
    have hlhs : ∫⁻ ω, ({h : Π _ : Finset.Iic (n + 1), Step inst.K |
        ¬ inst.ValidStep (h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)}).indicator (fun _ => (1 : ℝ≥0∞))
        (Preorder.frestrictLe (n + 1) ω) ∂(inst.mcMeasure stepK θ₀) =
        inst.mcMeasure stepK θ₀ {ω | ¬ inst.ValidStep (ω (n + 1))} := by
      have hset : {ω : ℕ → Step inst.K | ¬ inst.ValidStep (ω (n + 1))} =
          (fun ω : ℕ → Step inst.K => ω (n + 1)) ⁻¹' {z : Step inst.K | ¬ inst.ValidStep z} := rfl
      rw [hset, ← MeasureTheory.lintegral_indicator_one (hm.preimage (measurable_pi_apply (n + 1)))]
      rfl
    rw [hlhs] at hlin
    rw [hlin]
    have hzero_inner : ∀ ω, ∫⁻ z, ({h : Π _ : Finset.Iic (n + 1), Step inst.K |
        ¬ inst.ValidStep (h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)}).indicator (fun _ => (1 : ℝ≥0∞))
        (snocIic (Preorder.frestrictLe n ω) z) ∂(stepK (inst.trajTheta θ₀ ω n)) = 0 := by
      intro ω
      have hnot : ¬ (n + 1 ≤ n) := by omega
      have hfun : (fun z => ({h : Π _ : Finset.Iic (n + 1), Step inst.K |
          ¬ inst.ValidStep (h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)}).indicator (fun _ => (1 : ℝ≥0∞))
          (snocIic (Preorder.frestrictLe n ω) z)) =
          ({z : Step inst.K | ¬ inst.ValidStep z}).indicator (1 : Step inst.K → ℝ≥0∞) := by
        ext z
        by_cases hz : ¬ inst.ValidStep z <;> simp [snocIic, hnot, hz]
      rw [hfun, MeasureTheory.lintegral_indicator_one hm]
      exact hstep_valid (inst.trajTheta θ₀ ω n)
    simp [hzero_inner]

-- Multiplicative supermartingale 1-step induction (powers Lemma 1.5, 3.2, 3.5, 3.6, 4.3!)

lemma mc_prod_supermartingale_le_one
    (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K)) [IsMarkovKernel stepK]
    (θ₀ : Fin inst.K → ℝ) (N : ℕ)
    (F : ∀ k : ℕ, (Π _ : Finset.Iic (k + 1), Step inst.K) → ℝ≥0∞)
    (hF_meas : ∀ k, Measurable (F k))
    (hF_le : ∀ k (h : Π _ : Finset.Iic k, Step inst.K),
      ∫⁻ z, F k (snocIic h z) ∂(stepK (inst.prefixTheta θ₀ k h)) ≤ 1) :
    ∫⁻ ω, (∏ k ∈ Finset.range N, F k (Preorder.frestrictLe (k + 1) ω))
      ∂(inst.mcMeasure stepK θ₀) ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hprod_meas : Measurable (fun h : Π _ : Finset.Iic (N + 1), Step inst.K =>
        (∏ k ∈ (Finset.range N).attach,
          F k.1 (prefixRestrict (show k.1 + 1 ≤ N + 1 by have := Finset.mem_range.mp k.2; omega) h)) *
          F N h) := by
      refine Measurable.mul ?_ (hF_meas N)
      refine Finset.measurable_prod _ fun k _ => ?_
      exact (hF_meas k.1).comp (measurable_prefixRestrict _)
    have hrew : (fun ω : ℕ → Step inst.K =>
        ∏ k ∈ Finset.range (N + 1), F k (Preorder.frestrictLe (k + 1) ω)) =
        (fun ω => (fun h : Π _ : Finset.Iic (N + 1), Step inst.K =>
          (∏ k ∈ (Finset.range N).attach,
            F k.1 (prefixRestrict (show k.1 + 1 ≤ N + 1 by have := Finset.mem_range.mp k.2; omega) h)) *
            F N h)
          (Preorder.frestrictLe (N + 1) ω)) := by
      ext ω
      rw [Finset.prod_range_succ]
      congr 1
      rw [← Finset.prod_attach (Finset.range N) (fun k => F k (Preorder.frestrictLe (k + 1) ω))]
      rfl
    rw [hrew, inst.mc_lintegral_succ stepK θ₀ N hprod_meas]
    have hstep_le : ∀ ω : ℕ → Step inst.K,
        ∫⁻ z, (∏ k ∈ (Finset.range N).attach,
            F k.1 (prefixRestrict (show k.1 + 1 ≤ N + 1 by have := Finset.mem_range.mp k.2; omega)
              (snocIic (Preorder.frestrictLe N ω) z))) *
          F N (snocIic (Preorder.frestrictLe N ω) z) ∂(stepK (inst.trajTheta θ₀ ω N)) ≤
        ∏ k ∈ Finset.range N, F k (Preorder.frestrictLe (k + 1) ω) := by
      intro ω
      have hconst_prod : ∀ z, ∏ k ∈ (Finset.range N).attach,
            F k.1 (prefixRestrict (show k.1 + 1 ≤ N + 1 by have := Finset.mem_range.mp k.2; omega)
              (snocIic (Preorder.frestrictLe N ω) z)) =
          ∏ k ∈ Finset.range N, F k (Preorder.frestrictLe (k + 1) ω) := by
        intro z
        rw [← Finset.prod_attach (Finset.range N) (fun k => F k (Preorder.frestrictLe (k + 1) ω))]
        refine Finset.prod_congr rfl fun k _ => ?_
        congr 1
        funext i
        have hi : i.1 ≤ N := by
          have h1 := Finset.mem_Iic.mp i.2
          have h2 := Finset.mem_range.mp k.2
          omega
        simp [prefixRestrict, Preorder.frestrictLe₂, snocIic, hi]
      simp_rw [hconst_prod]
      have hmeas_snoc : Measurable (fun z : Step inst.K => snocIic (Preorder.frestrictLe N ω) z) :=
        measurable_snocIic_right (Preorder.frestrictLe N ω)
      have hmeas_FN : Measurable (fun z : Step inst.K =>
          F N (snocIic (Preorder.frestrictLe N ω) z)) :=
        (hF_meas N).comp hmeas_snoc
      rw [lintegral_const_mul _ hmeas_FN]
      have h1 := hF_le N (Preorder.frestrictLe N ω)
      rw [inst.prefixTheta_frestrictLe] at h1
      calc (∏ k ∈ Finset.range N, F k (Preorder.frestrictLe (k + 1) ω)) *
            ∫⁻ z, F N (snocIic (Preorder.frestrictLe N ω) z) ∂(stepK (inst.trajTheta θ₀ ω N))
          ≤ (∏ k ∈ Finset.range N, F k (Preorder.frestrictLe (k + 1) ω)) * 1 :=
            mul_le_mul_left' h1 _
        _ = ∏ k ∈ Finset.range N, F k (Preorder.frestrictLe (k + 1) ω) := mul_one _
    exact le_trans (lintegral_mono hstep_le) ih

-- Lemma 1.5: Adapted Binomial Tail Inequality (general Markov chain version)

open Classical in
theorem mc_adapted_binomial_tail
    (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K)) [IsMarkovKernel stepK]
    (θ₀ : Fin inst.K → ℝ) (N : ℕ) (hN : 1 ≤ N) {p q : ℝ}
    (hp_pos : 0 < p) (hq : (N : ℝ) * p < q)
    (A : ∀ k : ℕ, Set (Π _ : Finset.Iic k, Step inst.K))
    (E : ∀ k : ℕ, Set (Π _ : Finset.Iic (k + 1), Step inst.K))
    (hA_meas : ∀ k, MeasurableSet (A k))
    (hE_meas : ∀ k, MeasurableSet (E k))
    (hcond : ∀ k < N, ∀ h ∈ A k,
      stepK (inst.prefixTheta θ₀ k h) {z | snocIic h z ∈ E k} ≤ ENNReal.ofReal p) :
    inst.mcMeasure stepK θ₀
      {ω | q ≤ ∑ k ∈ Finset.range N,
        if Preorder.frestrictLe k ω ∈ A k ∧ Preorder.frestrictLe (k + 1) ω ∈ E k then (1 : ℝ) else 0}
      ≤ ENNReal.ofReal ((Real.exp 1 * (N : ℝ) * p / q) ^ q) := by
  have hNp_pos : 0 < (N : ℝ) * p := mul_pos (by exact_mod_cast (by omega : 0 < N)) hp_pos
  have hq_pos : 0 < q := lt_trans hNp_pos hq
  set α : ℝ := q / ((N : ℝ) * p)
  have hα_gt_one : 1 < α := (one_lt_div hNp_pos).mpr hq
  have hα_pos : 0 < α := lt_trans zero_lt_one hα_gt_one
  set denom : ℝ := 1 + (α - 1) * p
  have hdenom_pos : 0 < denom := by
    have : 0 < (α - 1) * p := mul_pos (by linarith) hp_pos
    linarith
  let F : ∀ k : ℕ, (Π _ : Finset.Iic (k + 1), Step inst.K) → ℝ≥0∞ := fun k h =>
    if k < N then
      if prefixRestrict (Nat.le_succ k) h ∈ A k then
        ENNReal.ofReal ((if h ∈ E k then α else 1) / denom)
      else 1
    else 1
  have hF_meas : ∀ k, Measurable (F k) := by
    intro k
    by_cases hk : k < N
    · simp only [F, hk, ↓reduceIte]
      refine Measurable.ite ((hA_meas k).preimage (measurable_prefixRestrict _)) ?_ measurable_const
      refine ENNReal.measurable_ofReal.comp ?_
      exact (Measurable.ite (hE_meas k) measurable_const measurable_const).div measurable_const
    · simp only [F, hk, ↓reduceIte]; exact measurable_const
  have hF_le : ∀ k (h : Π _ : Finset.Iic k, Step inst.K),
      ∫⁻ z, F k (snocIic h z) ∂(stepK (inst.prefixTheta θ₀ k h)) ≤ 1 := by
    intro k h
    by_cases hk : k < N
    · by_cases hA : h ∈ A k
      · have hpre_eq : ∀ z, prefixRestrict (Nat.le_succ k) (snocIic h z) = h := by
          intro z; funext i; simp [prefixRestrict, Preorder.frestrictLe₂, snocIic, Finset.mem_Iic.mp i.2]
        have hrew : (fun z => F k (snocIic h z)) =
            (fun z => ENNReal.ofReal (1 / denom) +
              ({z | snocIic h z ∈ E k}).indicator (fun _ => ENNReal.ofReal ((α - 1) / denom)) z) := by
          ext z
          simp only [F, hk, ↓reduceIte, hpre_eq, hA]
          by_cases hE : snocIic h z ∈ E k
          · simp only [hE, ↓reduceIte, Set.mem_setOf_eq, Set.indicator_of_mem]
            rw [← ENNReal.ofReal_add (by positivity) (div_nonneg (by linarith) hdenom_pos.le)]
            congr 1; ring
          · simp [hE]
        rw [hrew]
        have hEm : MeasurableSet {z | snocIic h z ∈ E k} :=
          (hE_meas k).preimage (measurable_snocIic.comp measurable_prodMk_left)
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            MeasureTheory.lintegral_indicator hEm, lintegral_const, Measure.restrict_apply_univ]
        have hcond_k := hcond k hk h hA
        have hnum_nn : 0 ≤ (α - 1) / denom := div_nonneg (by linarith) hdenom_pos.le
        calc ENNReal.ofReal (1 / denom) +
              ENNReal.ofReal ((α - 1) / denom) * stepK (inst.prefixTheta θ₀ k h) {z | snocIic h z ∈ E k}
            ≤ ENNReal.ofReal (1 / denom) +
              ENNReal.ofReal ((α - 1) / denom) * ENNReal.ofReal p :=
              add_le_add_left (mul_le_mul_left' hcond_k _) _
          _ = ENNReal.ofReal (1 / denom + (α - 1) / denom * p) := by
              rw [← ENNReal.ofReal_mul hnum_nn,
                  ← ENNReal.ofReal_add (by positivity) (mul_nonneg hnum_nn hp_pos.le)]
          _ = ENNReal.ofReal 1 := by
              congr 1; field_simp [hdenom_pos.ne']; ring
          _ = 1 := ENNReal.ofReal_one
      · have hpre_eq : ∀ z, prefixRestrict (Nat.le_succ k) (snocIic h z) = h := by
          intro z; funext i; simp [prefixRestrict, Preorder.frestrictLe₂, snocIic, Finset.mem_Iic.mp i.2]
        simp [F, hk, hpre_eq, hA]
    · simp [F, hk]
  have hprod_le_one := inst.mc_prod_supermartingale_le_one stepK θ₀ N F hF_meas hF_le
  set S_ev : Set (ℕ → Step inst.K) :=
    {ω | q ≤ ∑ k ∈ Finset.range N,
      if Preorder.frestrictLe k ω ∈ A k ∧ Preorder.frestrictLe (k + 1) ω ∈ E k then (1 : ℝ) else 0}
  have hS_meas : MeasurableSet S_ev := by
    refine measurableSet_le measurable_const ?_
    refine Finset.measurable_sum _ fun k _ => ?_
    exact Measurable.ite (((hA_meas k).preimage (Preorder.measurable_frestrictLe k)).inter
      ((hE_meas k).preimage (Preorder.measurable_frestrictLe (k + 1)))) measurable_const measurable_const
  set thr : ℝ := (q / (Real.exp 1 * (N : ℝ) * p)) ^ q
  have hthr_pos : 0 < thr := Real.rpow_pos_of_pos (div_pos hq_pos (by positivity)) q
  have hpointwise : ∀ ω ∈ S_ev,
      ENNReal.ofReal thr ≤ ∏ k ∈ Finset.range N, F k (Preorder.frestrictLe (k + 1) ω) := by
    intro ω hω
    set cnt : ℕ := (Finset.range N).filter (fun k =>
      Preorder.frestrictLe k ω ∈ A k ∧ Preorder.frestrictLe (k + 1) ω ∈ E k) |>.card
    have hcnt_ge : q ≤ (cnt : ℝ) := by
      simpa [S_ev, cnt, Finset.sum_boole] using hω
    have hfactor_ge : ∀ k ∈ Finset.range N,
        ENNReal.ofReal ((if Preorder.frestrictLe k ω ∈ A k ∧ Preorder.frestrictLe (k + 1) ω ∈ E k
          then α else 1) / denom) ≤ F k (Preorder.frestrictLe (k + 1) ω) := by
      intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      have hpre : prefixRestrict (Nat.le_succ k) (Preorder.frestrictLe (k + 1) ω) =
          Preorder.frestrictLe k ω := rfl
      simp only [F, hkN, ↓reduceIte, hpre]
      by_cases hA : Preorder.frestrictLe k ω ∈ A k
      · simp only [hA, true_and, ↓reduceIte]; exact le_rfl
      · simp only [hA, false_and, ↓reduceIte]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (div_le_one_of_le₀ (by linarith [mul_pos (sub_pos.mpr hα_gt_one) hp_pos]) hdenom_pos.le)
    have hprod_ge : ENNReal.ofReal (α ^ cnt / denom ^ N) ≤
        ∏ k ∈ Finset.range N, F k (Preorder.frestrictLe (k + 1) ω) := by
      have h1 : ∏ k ∈ Finset.range N,
            ENNReal.ofReal ((if Preorder.frestrictLe k ω ∈ A k ∧ Preorder.frestrictLe (k + 1) ω ∈ E k
              then α else 1) / denom) =
          ENNReal.ofReal (α ^ cnt / denom ^ N) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => by split_ifs <;> positivity)]
        congr 1
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
            Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rw [← h1]
      exact Finset.prod_le_prod' hfactor_ge
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hprod_ge
    have hα_pow : α ^ q ≤ α ^ cnt := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hα_gt_one.le hcnt_ge
    have hdenom_pow : denom ^ N ≤ Real.exp q := by
      have h1 : denom ≤ Real.exp ((α - 1) * p) := by
        dsimp only [denom]; linarith [Real.add_one_le_exp ((α - 1) * p)]
      have h2 : denom ^ N ≤ Real.exp ((α - 1) * p) ^ N :=
        pow_le_pow_left₀ hdenom_pos.le h1 N
      rw [← Real.exp_nat_mul] at h2
      refine le_trans h2 (Real.exp_le_exp.mpr ?_)
      have hαNp : (N : ℝ) * (α * p) = q := by
        dsimp only [α]; field_simp [hNp_pos.ne']
      nlinarith
    have hthr_eq : thr = α ^ q / Real.exp q := by
      dsimp only [thr, α]
      have hrew : q / (Real.exp 1 * (N : ℝ) * p) = (q / ((N : ℝ) * p)) / Real.exp 1 := by
        field_simp
      rw [hrew, Real.div_rpow (by positivity) (Real.exp_pos 1).le, ← Real.exp_mul, one_mul]
    rw [hthr_eq]
    exact div_le_div₀ (by positivity) hα_pow (pow_pos hdenom_pos N) hdenom_pow
  have hmarkov : ENNReal.ofReal thr * inst.mcMeasure stepK θ₀ S_ev ≤ 1 := by
    calc ENNReal.ofReal thr * inst.mcMeasure stepK θ₀ S_ev
        = ∫⁻ _ in S_ev, ENNReal.ofReal thr ∂(inst.mcMeasure stepK θ₀) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in S_ev, (∏ k ∈ Finset.range N, F k (Preorder.frestrictLe (k + 1) ω))
          ∂(inst.mcMeasure stepK θ₀) :=
          lintegral_mono_ae ((ae_restrict_iff' hS_meas).mpr (Eventually.of_forall hpointwise))
      _ ≤ ∫⁻ ω, (∏ k ∈ Finset.range N, F k (Preorder.frestrictLe (k + 1) ω))
          ∂(inst.mcMeasure stepK θ₀) :=
          setLIntegral_le_lintegral S_ev _
      _ ≤ 1 := hprod_le_one
  have hinv_eq : (Real.exp 1 * (N : ℝ) * p / q) ^ q = thr⁻¹ := by
    dsimp only [thr]
    rw [← Real.inv_rpow (by positivity), inv_div]
  rw [hinv_eq]
  have hmul_inv : inst.mcMeasure stepK θ₀ S_ev ≤ (ENNReal.ofReal thr)⁻¹ := by
    rw [← one_div, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr hthr_pos).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hmarkov
  rw [← ENNReal.ofReal_inv_of_pos hthr_pos] at hmul_inv
  exact hmul_inv

-- Section 1.3: Concrete Original & Jump Kernels, Expected Regret, and Exact Stuttering Coupling

def origStepKernel : Kernel (Fin inst.K → ℝ) (Step inst.K) :=
  inst.weightedStepKernel
    (fun θ i j => inst.softmax θ i * inst.softmax θ j)
    (fun i j => (inst.ν i).prod (inst.ν j))
    (fun i j => (inst.measurable_softmax i).mul (inst.measurable_softmax j))

instance origStepKernel_isMarkov : IsMarkovKernel inst.origStepKernel :=
  inst.weightedStepKernel_isMarkov _ _
    (fun θ i j => mul_nonneg (inst.softmax_nonneg θ i) (inst.softmax_nonneg θ j))
    (fun θ => by rw [← Finset.sum_mul_sum, inst.sum_softmax, one_mul])
    _ (fun _ _ => inferInstance)

def jumpStepKernel : Kernel (Fin inst.K → ℝ) (Step inst.K) :=
  inst.weightedStepKernel
    (fun θ i j => inst.pairProb θ i j)
    (fun i j => (inst.ν i).prod (inst.ν j))
    (fun i j => inst.measurable_pairProb i j)

instance jumpStepKernel_isMarkov : IsMarkovKernel inst.jumpStepKernel :=
  inst.weightedStepKernel_isMarkov _ _
    (fun θ i j => inst.pairProb_nonneg θ i j)
    (fun θ => inst.sum_pairProb θ)
    _ (fun _ _ => inferInstance)

def origMeasure (θ₀ : Fin inst.K → ℝ) : Measure (ℕ → Step inst.K) :=
  inst.mcMeasure inst.origStepKernel θ₀

def jumpMeasure (θ₀ : Fin inst.K → ℝ) : Measure (ℕ → Step inst.K) :=
  inst.mcMeasure inst.jumpStepKernel θ₀

instance origMeasure_isProb (θ₀ : Fin inst.K → ℝ) : IsProbabilityMeasure (inst.origMeasure θ₀) :=
  inst.mcMeasure_isProb inst.origStepKernel θ₀

instance jumpMeasure_isProb (θ₀ : Fin inst.K → ℝ) : IsProbabilityMeasure (inst.jumpMeasure θ₀) :=
  inst.mcMeasure_isProb inst.jumpStepKernel θ₀

lemma origStep_valid (θ : Fin inst.K → ℝ) :
    inst.origStepKernel θ {z | inst.ValidStep z}ᶜ = 0 := by
  change inst.weightedStepMeasure _ _ θ _ = 0
  rw [inst.weightedStepMeasure_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have hzero : ((Measure.dirac (i, j)).prod ((inst.ν i).prod (inst.ν j)))
      {z : Step inst.K | inst.ValidStep z}ᶜ = 0 := by
    rw [dirac_prod_eq_map, Measure.map_apply measurable_prodMk_left
      inst.measurableSet_validStep.compl]
    exact ae_iff.mp (inst.ae_prod_mem_Icc i j)
  rw [hzero, mul_zero]

lemma jumpStep_valid (θ : Fin inst.K → ℝ) :
    inst.jumpStepKernel θ {z | inst.ValidStep z}ᶜ = 0 := by
  change inst.weightedStepMeasure _ _ θ _ = 0
  rw [inst.weightedStepMeasure_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have hzero : ((Measure.dirac (i, j)).prod ((inst.ν i).prod (inst.ν j)))
      {z : Step inst.K | inst.ValidStep z}ᶜ = 0 := by
    rw [dirac_prod_eq_map, Measure.map_apply measurable_prodMk_left
      inst.measurableSet_validStep.compl]
    exact ae_iff.mp (inst.ae_prod_mem_Icc i j)
  rw [hzero, mul_zero]

lemma orig_ae_validTraj (θ₀ : Fin inst.K → ℝ) :
    ∀ᵐ ω ∂(inst.origMeasure θ₀), inst.ValidTraj ω :=
  inst.mc_ae_validTraj inst.origStepKernel inst.origStep_valid θ₀

lemma jump_ae_validTraj (θ₀ : Fin inst.K → ℝ) :
    ∀ᵐ ω ∂(inst.jumpMeasure θ₀), inst.ValidTraj ω :=
  inst.mc_ae_validTraj inst.jumpStepKernel inst.jumpStep_valid θ₀

lemma jump_ae_nonDiag (θ₀ : Fin inst.K → ℝ) :
    ∀ᵐ ω ∂(inst.jumpMeasure θ₀), ∀ n : ℕ, (ω (n + 1)).1.1 ≠ (ω (n + 1)).1.2 := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  have hm : MeasurableSet {z : Step inst.K | z.1.1 = z.1.2} := by
    have heq : {z : Step inst.K | z.1.1 = z.1.2} =
        ⋃ a : Fin inst.K, ((fun z : Step inst.K => z.1.1) ⁻¹' {a}) ∩
          ((fun z : Step inst.K => z.1.2) ⁻¹' {a}) := by
      ext z; simp [eq_comm]
    rw [heq]
    refine MeasurableSet.iUnion fun a =>
      ((measurableSet_singleton a).preimage (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_singleton a).preimage (measurable_snd.comp measurable_fst))
  have hm_n : MeasurableSet {h : Π _ : Finset.Iic (n + 1), Step inst.K |
      (h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩).1.1 =
      (h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩).1.2} :=
    hm.preimage (measurable_pi_apply (⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (n + 1)))
  have hlin := inst.mc_lintegral_succ inst.jumpStepKernel θ₀ n
    (f := ({h : Π _ : Finset.Iic (n + 1), Step inst.K |
      (h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩).1.1 =
      (h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩).1.2}).indicator (fun _ => (1 : ℝ≥0∞)))
    (measurable_const.indicator hm_n)
  have hset_eq : {ω : ℕ → Step inst.K | ¬ (ω (n + 1)).1.1 ≠ (ω (n + 1)).1.2} =
      (fun ω : ℕ → Step inst.K => ω (n + 1)) ⁻¹' {z : Step inst.K | z.1.1 = z.1.2} := by
    ext ω; simp
  have hlhs : ∫⁻ ω, ({h : Π _ : Finset.Iic (n + 1), Step inst.K |
      (h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩).1.1 =
      (h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩).1.2}).indicator (fun _ => (1 : ℝ≥0∞))
      (Preorder.frestrictLe (n + 1) ω)
      ∂(inst.mcMeasure inst.jumpStepKernel θ₀) =
      inst.jumpMeasure θ₀ {ω | ¬ (ω (n + 1)).1.1 ≠ (ω (n + 1)).1.2} := by
    unfold jumpMeasure
    rw [hset_eq, ← MeasureTheory.lintegral_indicator_one (hm.preimage (measurable_pi_apply (n + 1)))]
    rfl
  rw [hlhs] at hlin
  rw [hlin]
  have hzero_inner : ∀ ω, ∫⁻ z, ({h : Π _ : Finset.Iic (n + 1), Step inst.K |
      (h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩).1.1 =
      (h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩).1.2}).indicator (fun _ => (1 : ℝ≥0∞))
      (snocIic (Preorder.frestrictLe n ω) z) ∂(inst.jumpStepKernel (inst.trajTheta θ₀ ω n)) = 0 := by
    intro ω
    have hnot : ¬ (n + 1 ≤ n) := by omega
    have hfun : (fun z => ({h : Π _ : Finset.Iic (n + 1), Step inst.K |
        (h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩).1.1 =
        (h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩).1.2}).indicator (fun _ => (1 : ℝ≥0∞))
        (snocIic (Preorder.frestrictLe n ω) z)) =
        ({z : Step inst.K | z.1.1 = z.1.2}).indicator (1 : Step inst.K → ℝ≥0∞) := by
      ext z
      by_cases hz : z.1.1 = z.1.2 <;> simp [snocIic, hnot, hz]
    rw [hfun, MeasureTheory.lintegral_indicator_one hm]
    rw [jumpStepKernel, inst.weightedStepKernel_apply, inst.weightedStepMeasure_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = j
    · simp [pairProb, hij]
    · have hzero : ((Measure.dirac (i, j)).prod ((inst.ν i).prod (inst.ν j)))
          {z : Step inst.K | z.1.1 = z.1.2} = 0 := by
        rw [dirac_prod_eq_map, Measure.map_apply measurable_prodMk_left hm]
        have hempty : (Prod.mk (i, j) ⁻¹' {z : Step inst.K | z.1.1 = z.1.2}) = ∅ := by
          ext p; simp [hij]
        rw [hempty, measure_empty]
      rw [hzero, mul_zero]
  simp [hzero_inner]

-- Expected Cumulative Regret (verbatim from question.json)

def roundRegret (z : Step inst.K) : ℝ :=
  inst.armMean inst.arm0 - (inst.armMean z.1.1 + inst.armMean z.1.2) / 2

def stateRegret (θ : Fin inst.K → ℝ) : ℝ :=
  ∑ a : Fin inst.K, (inst.armMean inst.arm0 - inst.armMean a) * inst.softmax θ a

lemma stateRegret_nonneg (θ : Fin inst.K → ℝ) : 0 ≤ inst.stateRegret θ := by
  unfold stateRegret
  refine Finset.sum_nonneg fun a _ => mul_nonneg ?_ (inst.softmax_nonneg θ a)
  rcases eq_or_lt_of_le (Nat.zero_le a.1) with h0 | hpos
  · have ha : a = inst.arm0 := Fin.ext h0.symm
    rw [ha, sub_self]
  · exact sub_nonneg.mpr (inst.armMean_lt_of_lt hpos).le

lemma stateRegret_le (θ : Fin inst.K → ℝ) :
    inst.stateRegret θ ≤ 2 * (1 - inst.softmax θ inst.arm0) := by
  unfold stateRegret
  have h1 : ∑ a : Fin inst.K, (inst.armMean inst.arm0 - inst.armMean a) * inst.softmax θ a =
      ∑ a ∈ Finset.univ.erase inst.arm0,
        (inst.armMean inst.arm0 - inst.armMean a) * inst.softmax θ a := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ inst.arm0)]
    simp
  rw [h1]
  have h2 : ∑ a ∈ Finset.univ.erase inst.arm0,
        (inst.armMean inst.arm0 - inst.armMean a) * inst.softmax θ a ≤
      ∑ a ∈ Finset.univ.erase inst.arm0, 2 * inst.softmax θ a := by
    refine Finset.sum_le_sum fun a _ => ?_
    have h0 := inst.armMean_mem_Icc inst.arm0
    have ha := inst.armMean_mem_Icc a
    exact mul_le_mul_of_nonneg_right (by linarith [h0.2, ha.1]) (inst.softmax_nonneg θ a)
  rw [← Finset.mul_sum] at h2
  have h3 : ∑ a ∈ Finset.univ.erase inst.arm0, inst.softmax θ a = 1 - inst.softmax θ inst.arm0 := by
    have := inst.sum_softmax θ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ inst.arm0)] at this
    linarith
  linarith

def regret (T : ℕ) : ℝ :=
  ∫ ω, (∑ t ∈ Finset.range T, inst.roundRegret (ω (t + 1))) ∂(inst.origMeasure 0)

lemma roundRegret_bounded (z : Step inst.K) : |inst.roundRegret z| ≤ 2 := by
  unfold roundRegret
  have h0 := inst.armMean_mem_Icc inst.arm0
  have h1 := inst.armMean_mem_Icc z.1.1
  have h2 := inst.armMean_mem_Icc z.1.2
  rw [abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

lemma measurable_roundRegret : Measurable inst.roundRegret := by
  unfold roundRegret
  have h1 : Measurable (fun z : Step inst.K => inst.armMean z.1.1) :=
    (measurable_of_finite inst.armMean).comp (measurable_fst.comp measurable_fst)
  have h2 : Measurable (fun z : Step inst.K => inst.armMean z.1.2) :=
    (measurable_of_finite inst.armMean).comp (measurable_snd.comp measurable_fst)
  exact measurable_const.sub ((h1.add h2).div measurable_const)

lemma integral_origStep_roundRegret (θ : Fin inst.K → ℝ) :
    ∫ z, inst.roundRegret z ∂(inst.origStepKernel θ) = inst.stateRegret θ := by
  rw [origStepKernel, inst.weightedStepKernel_apply]
  rw [inst.integral_weightedStepMeasure
    (w := fun θ i j => inst.softmax θ i * inst.softmax θ j)
    (pairMeas := fun i j => (inst.ν i).prod (inst.ν j))
    (fun θ i j => mul_nonneg (inst.softmax_nonneg θ i) (inst.softmax_nonneg θ j))
    (fun _ _ => inferInstance) θ inst.measurable_roundRegret
    (fun i j => by
      unfold roundRegret
      exact integrable_const (μ := (inst.ν i).prod (inst.ν j))
        (inst.armMean inst.arm0 - (inst.armMean i + inst.armMean j) / 2))]
  simp only [roundRegret, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  -- Evaluate double sum
  have hsplit : ∑ i : Fin inst.K, ∑ j : Fin inst.K,
      inst.softmax θ i * inst.softmax θ j *
        (inst.armMean inst.arm0 - (inst.armMean i + inst.armMean j) / 2) =
      (∑ i : Fin inst.K, ∑ j : Fin inst.K,
        inst.softmax θ i * inst.softmax θ j * (inst.armMean inst.arm0 - inst.armMean i) / 2) +
      (∑ i : Fin inst.K, ∑ j : Fin inst.K,
        inst.softmax θ i * inst.softmax θ j * (inst.armMean inst.arm0 - inst.armMean j) / 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit]
  have hA : ∑ i : Fin inst.K, ∑ j : Fin inst.K,
      inst.softmax θ i * inst.softmax θ j * (inst.armMean inst.arm0 - inst.armMean i) / 2 =
      inst.stateRegret θ / 2 := by
    unfold stateRegret
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfac : ∀ j : Fin inst.K,
        inst.softmax θ i * inst.softmax θ j * (inst.armMean inst.arm0 - inst.armMean i) / 2 =
        inst.softmax θ j * ((inst.armMean inst.arm0 - inst.armMean i) * inst.softmax θ i / 2) := by
      intro j; ring
    simp_rw [hfac, ← Finset.sum_mul, inst.sum_softmax, one_mul]
  have hB : ∑ i : Fin inst.K, ∑ j : Fin inst.K,
      inst.softmax θ i * inst.softmax θ j * (inst.armMean inst.arm0 - inst.armMean j) / 2 =
      inst.stateRegret θ / 2 := by
    rw [Finset.sum_comm]
    unfold stateRegret
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfac : ∀ i : Fin inst.K,
        inst.softmax θ i * inst.softmax θ j * (inst.armMean inst.arm0 - inst.armMean j) / 2 =
        inst.softmax θ i * ((inst.armMean inst.arm0 - inst.armMean j) * inst.softmax θ j / 2) := by
      intro i; ring
    simp_rw [hfac, ← Finset.sum_mul, inst.sum_softmax, one_mul]
  rw [hA, hB]
  ring

lemma regret_eq_sum_stateRegret (T : ℕ) :
    inst.regret T =
      ∑ t ∈ Finset.range T, ∫ ω, inst.stateRegret (inst.trajTheta 0 ω t) ∂(inst.origMeasure 0) := by
  unfold regret
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun t _ => ?_
    let f : (Π _ : Finset.Iic (t + 1), Step inst.K) → ℝ :=
      fun h => inst.roundRegret (h ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩)
    have hf_meas : Measurable f := inst.measurable_roundRegret.comp (measurable_pi_apply _)
    have hf_int : Integrable (fun ω => f (Preorder.frestrictLe (t + 1) ω)) (inst.origMeasure 0) :=
      Integrable.of_bound (hf_meas.comp (Preorder.measurable_frestrictLe _)).aestronglyMeasurable 2
        (Eventually.of_forall fun ω => by
          simpa [Real.norm_eq_abs, f] using inst.roundRegret_bounded (ω (t + 1)))
    have heq := inst.mc_integral_succ inst.origStepKernel 0 t hf_meas hf_int
    unfold origMeasure
    change ∫ ω, f (Preorder.frestrictLe (t + 1) ω) ∂(inst.mcMeasure inst.origStepKernel 0) = _
    rw [heq]
    congr 1 with ω
    have hnot : ¬ (t + 1 ≤ t) := by omega
    have hinner : (fun z => f (snocIic (Preorder.frestrictLe t ω) z)) = inst.roundRegret := by
      ext z; simp [f, snocIic, hnot]
    rw [hinner, inst.integral_origStep_roundRegret]
  · intro t _
    exact Integrable.of_bound
      (inst.measurable_roundRegret.comp (measurable_pi_apply (t + 1))).aestronglyMeasurable 2
      (Eventually.of_forall fun ω => by
        simpa [Real.norm_eq_abs] using inst.roundRegret_bounded (ω (t + 1)))

lemma regret_pos {T : ℕ} (hT : 1 ≤ T) : inst.DeltaMin / (inst.K : ℝ) ≤ inst.regret T := by
  rw [inst.regret_eq_sum_stateRegret]
  have h0_mem : 0 ∈ Finset.range T := Finset.mem_range.mpr (by omega)
  have hsingle : ∫ ω, inst.stateRegret (inst.trajTheta 0 ω 0) ∂(inst.origMeasure 0) ≤
      ∑ t ∈ Finset.range T, ∫ ω, inst.stateRegret (inst.trajTheta 0 ω t) ∂(inst.origMeasure 0) :=
    Finset.single_le_sum
      (f := fun t => ∫ ω, inst.stateRegret (inst.trajTheta 0 ω t) ∂(inst.origMeasure 0))
      (fun t _ => integral_nonneg fun ω => inst.stateRegret_nonneg _) h0_mem
  have hterm0 : ∫ ω, inst.stateRegret (inst.trajTheta 0 ω 0) ∂(inst.origMeasure 0) =
      inst.stateRegret 0 := by
    simp [trajTheta]
  rw [hterm0] at hsingle
  refine le_trans ?_ hsingle
  unfold stateRegret
  have h1 : (inst.armMean inst.arm0 - inst.armMean inst.arm1) * inst.softmax 0 inst.arm1 ≤
      ∑ a : Fin inst.K, (inst.armMean inst.arm0 - inst.armMean a) * inst.softmax 0 a :=
    Finset.single_le_sum
      (f := fun a => (inst.armMean inst.arm0 - inst.armMean a) * inst.softmax 0 a)
      (fun a _ => by
      refine mul_nonneg ?_ (inst.softmax_nonneg 0 a)
      rcases eq_or_lt_of_le (Nat.zero_le a.1) with h0 | hpos
      · have ha : a = inst.arm0 := Fin.ext h0.symm; rw [ha, sub_self]
      · exact sub_nonneg.mpr (inst.armMean_lt_of_lt hpos).le) (Finset.mem_univ inst.arm1)
  have hsoft0 : inst.softmax 0 inst.arm1 = 1 / (inst.K : ℝ) := by
    simp [softmax, softmaxZ]
  have hgap : inst.DeltaMin ≤ inst.armMean inst.arm0 - inst.armMean inst.arm1 :=
    inst.DeltaMin_le (by simp [arm0, arm1])
  rw [hsoft0] at h1
  have hKpos := inst.K_cast_pos
  have : inst.DeltaMin / (inst.K : ℝ) ≤ (inst.armMean inst.arm0 - inst.armMean inst.arm1) * (1 / (inst.K : ℝ)) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right hgap (by positivity)
  linarith

-- Stuttering State Trajectory & Exact Geometric Holding-Time Coupling (Lemma 1.4 Replacement)

def stutterPair (g : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, g 0)
  | t + 1 =>
      match stutterPair g t with
      | (n, 0) => (n + 1, g (n + 1))
      | (n, k + 1) => (n, k)

def stutterIdx (g : ℕ → ℕ) (t : ℕ) : ℕ := (stutterPair g t).1

def consNat (k : ℕ) (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => k
  | n + 1 => g n

lemma stutterPair_consNat_zero (g : ℕ → ℕ) (t : ℕ) :
    stutterPair (consNat 0 g) (t + 1) = Prod.map (· + 1) id (stutterPair g t) := by
  induction t with
  | zero => simp [stutterPair, consNat]
  | succ t ih =>
    conv_lhs => unfold stutterPair
    rw [ih]
    conv_rhs => unfold stutterPair
    rcases stutterPair g t with ⟨n, k⟩
    cases k with
    | zero => simp [consNat]
    | succ k => simp

lemma stutterIdx_consNat_zero (g : ℕ → ℕ) (t : ℕ) :
    stutterIdx (consNat 0 g) (t + 1) = stutterIdx g t + 1 := by
  simp [stutterIdx, stutterPair_consNat_zero]

lemma stutterPair_consNat_succ (k : ℕ) (g : ℕ → ℕ) (t : ℕ) :
    stutterPair (consNat (k + 1) g) (t + 1) = stutterPair (consNat k g) t := by
  induction t with
  | zero => simp [stutterPair, consNat]
  | succ t ih =>
    conv_lhs => unfold stutterPair
    rw [ih]
    conv_rhs => unfold stutterPair
    rcases stutterPair (consNat k g) t with ⟨n, r⟩
    cases r with
    | zero => simp [consNat]
    | succ r => simp

lemma stutterIdx_consNat_succ (k : ℕ) (g : ℕ → ℕ) (t : ℕ) :
    stutterIdx (consNat (k + 1) g) (t + 1) = stutterIdx (consNat k g) t := by
  simp [stutterIdx, stutterPair_consNat_succ]

lemma stutterIdx_zero (g : ℕ → ℕ) : stutterIdx g 0 = 0 := rfl

lemma stutterIdx_le (g : ℕ → ℕ) (t : ℕ) : stutterIdx g t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    unfold stutterIdx stutterPair
    rcases h : stutterPair g t with ⟨n, k⟩
    have hn : n ≤ t := by simpa [stutterIdx, h] using ih
    cases k <;> dsimp only <;> omega

lemma stutterPair_congr {g₁ g₂ : ℕ → ℕ} {T : ℕ} (h : ∀ r < T, g₁ r = g₂ r) :
    ∀ t < T, stutterPair g₁ t = stutterPair g₂ t := by
  intro t ht
  induction t with
  | zero =>
    simp [stutterPair, h 0 ht]
  | succ t ih =>
    have iht := ih (by omega)
    simp only [stutterPair, iht]
    rcases hp : stutterPair g₂ t with ⟨n, k⟩
    cases k with
    | zero =>
      have hn : n ≤ t := by
        have := stutterIdx_le g₂ t
        simpa [stutterIdx, hp] using this
      simp [h (n + 1) (by omega)]
    | succ k => simp

lemma stutterIdx_congr {g₁ g₂ : ℕ → ℕ} {T : ℕ} (h : ∀ r < T, g₁ r = g₂ r) :
    ∀ t ≤ T, stutterIdx g₁ t = stutterIdx g₂ t := by
  intro t ht
  cases t with
  | zero => rfl
  | succ t =>
    have hp := stutterPair_congr h t (by omega)
    unfold stutterIdx stutterPair
    rw [hp]
    rcases stutterPair g₂ t with ⟨n, k⟩
    cases k <;> rfl

def blockStart (g : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ r ∈ Finset.range m, (g r + 1)

lemma stutterPair_blockStart_add (g : ℕ → ℕ) (m : ℕ) :
    ∀ j ≤ g m, stutterPair g (blockStart g m + j) = (m, g m - j) := by
  induction m with
  | zero =>
    intro j hj
    induction j with
    | zero => simp [blockStart, stutterPair]
    | succ j ih =>
      have h1 := ih (by omega)
      simp only [blockStart, Finset.range_zero, Finset.sum_empty, zero_add] at h1 ⊢
      rw [stutterPair, h1]
      have hsub : g 0 - j = (g 0 - (j + 1)) + 1 := by omega
      rw [hsub]
  | succ m ihm =>
    have hbase : stutterPair g (blockStart g (m + 1)) = (m + 1, g (m + 1)) := by
      have hstart : blockStart g (m + 1) = (blockStart g m + g m) + 1 := by
        simp [blockStart, Finset.sum_range_succ, add_assoc]
      rw [hstart, stutterPair, ihm (g m) le_rfl, Nat.sub_self]
    intro j hj
    induction j with
    | zero => simpa using hbase
    | succ j ih =>
      have h1 := ih (by omega)
      rw [show blockStart g (m + 1) + (j + 1) = (blockStart g (m + 1) + j) + 1 by omega,
          stutterPair, h1]
      have hsub : g (m + 1) - j = (g (m + 1) - (j + 1)) + 1 := by omega
      rw [hsub]

lemma stutterIdx_eq_of_mem_block (g : ℕ → ℕ) (m t : ℕ)
    (hlo : blockStart g m ≤ t) (hhi : t < blockStart g m + (g m + 1)) :
    stutterIdx g t = m := by
  set j := t - blockStart g m
  have hj : j ≤ g m := by omega
  have ht : t = blockStart g m + j := by omega
  rw [ht, stutterIdx, stutterPair_blockStart_add g m j hj]

-- Recursive finite-horizon geometric expectation

def geomWeight (p : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - p) ^ k * p)

lemma tsum_geomWeight {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑' k : ℕ, geomWeight p k = 1 := by
  unfold geomWeight
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hnn : ∀ k : ℕ, 0 ≤ (1 - p) ^ k * p := fun k => by positivity
  have hsum : HasSum (fun k : ℕ => (1 - p) ^ k * p) 1 := by
    have hg := hasSum_geometric_of_lt_one hq0 hq1
    have hm := hg.mul_right p
    have hval : (1 - (1 - p))⁻¹ * p = 1 := by
      have : 1 - (1 - p) = p := by ring
      rw [this, inv_mul_cancel₀ hp0.ne']
    rwa [hval] at hm
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]

def geomExpect : ∀ (T : ℕ), (Fin T → ℝ) → ((ℕ → ℕ) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, f => f (fun _ => 0)
  | T + 1, p, f =>
      ∑' k : ℕ, geomWeight (p 0) k *
        geomExpect T (fun i => p i.succ) (fun g => f (consNat k g))

lemma geomExpect_mono : ∀ (T : ℕ) (p : Fin T → ℝ) {f₁ f₂ : (ℕ → ℕ) → ℝ≥0∞},
    (∀ g, f₁ g ≤ f₂ g) → geomExpect T p f₁ ≤ geomExpect T p f₂
  | 0, _, _, _, h => h _
  | T + 1, p, f₁, f₂, h => by
    unfold geomExpect
    exact ENNReal.tsum_le_tsum fun k =>
      mul_le_mul_left' (geomExpect_mono T (fun i => p i.succ) fun g => h (consNat k g)) _

lemma geomExpect_congr : ∀ (T : ℕ) (p : Fin T → ℝ) {f₁ f₂ : (ℕ → ℕ) → ℝ≥0∞},
    (∀ g, f₁ g = f₂ g) → geomExpect T p f₁ = geomExpect T p f₂
  | 0, _, _, _, h => h _
  | T + 1, p, f₁, f₂, h => by
    unfold geomExpect
    congr 1 with k
    rw [geomExpect_congr T (fun i => p i.succ) fun g => h (consNat k g)]

lemma geomExpect_const : ∀ (T : ℕ) (p : Fin T → ℝ),
    (∀ i, 0 < p i ∧ p i ≤ 1) → ∀ c : ℝ≥0∞, geomExpect T p (fun _ => c) = c
  | 0, _, _, _ => rfl
  | T + 1, p, hp, c => by
    unfold geomExpect
    have ih := geomExpect_const T (fun i => p i.succ) (fun i => hp i.succ) c
    simp_rw [ih]
    rw [ENNReal.tsum_mul_right, tsum_geomWeight (hp 0).1 (hp 0).2, one_mul]

lemma geomExpect_add : ∀ (T : ℕ) (p : Fin T → ℝ) (f₁ f₂ : (ℕ → ℕ) → ℝ≥0∞),
    geomExpect T p (fun g => f₁ g + f₂ g) = geomExpect T p f₁ + geomExpect T p f₂
  | 0, _, _, _ => rfl
  | T + 1, p, f₁, f₂ => by
    unfold geomExpect
    simp_rw [geomExpect_add T (fun i => p i.succ), mul_add, ENNReal.tsum_add]

lemma geomExpect_mul_const : ∀ (T : ℕ) (p : Fin T → ℝ) (c : ℝ≥0∞) (f : (ℕ → ℕ) → ℝ≥0∞),
    geomExpect T p (fun g => c * f g) = c * geomExpect T p f
  | 0, _, _, _ => rfl
  | T + 1, p, c, f => by
    unfold geomExpect
    simp_rw [geomExpect_mul_const T (fun i => p i.succ) c, ← mul_assoc,
      mul_comm _ c, mul_assoc, ENNReal.tsum_mul_left]

lemma geomExpect_drop_last : ∀ (T : ℕ) (p : Fin (T + 1) → ℝ),
    (∀ i, 0 < p i ∧ p i ≤ 1) → ∀ (f : (ℕ → ℕ) → ℝ≥0∞),
    (∀ g₁ g₂, (∀ r < T, g₁ r = g₂ r) → f g₁ = f g₂) →
    geomExpect (T + 1) p f = geomExpect T (fun i => p i.castSucc) f
  | 0, p, hp, f, hf => by
    simp only [geomExpect]
    have hconst : ∀ k : ℕ, f (consNat k (fun _ => 0)) = f (fun _ => 0) :=
      fun k => hf _ _ (fun r hr => by omega)
    simp_rw [hconst]
    rw [ENNReal.tsum_mul_right, tsum_geomWeight (hp 0).1 (hp 0).2, one_mul]
  | T + 1, p, hp, f, hf => by
    unfold geomExpect
    refine tsum_congr fun k => congrArg (geomWeight (p 0) k * ·) ?_
    exact geomExpect_drop_last T (fun i => p i.succ) (fun i => hp i.succ)
      (fun g => f (consNat k g)) fun g₁ g₂ hg =>
        hf (consNat k g₁) (consNat k g₂) fun r hr => by
          cases r with
          | zero => rfl
          | succ r => exact hg r (by omega)

lemma geomExpect_succ_split (T : ℕ) (p : Fin (T + 1) → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i ≤ 1) (f : (ℕ → ℕ) → ℝ≥0∞) :
    geomExpect (T + 1) p f =
      ENNReal.ofReal (p 0) * geomExpect T (fun i => p i.succ) (fun g => f (consNat 0 g)) +
      ENNReal.ofReal (1 - p 0) *
        geomExpect (T + 1) p (fun g => f (consNat (g 0 + 1) (fun n => g (n + 1)))) := by
  let term : ℕ → ℝ≥0∞ := fun k =>
    geomWeight (p 0) k * geomExpect T (fun i => p i.succ) (fun g => f (consNat k g))
  have hdef : geomExpect (T + 1) p f = ∑' k : ℕ, term k := by
    rw [geomExpect]
  have hlhs : geomExpect (T + 1) p f = term 0 + ∑' k : ℕ, term (k + 1) :=
    hdef.trans (tsum_eq_zero_add' (f := term) ENNReal.summable)
  rw [hlhs]
  have hterm0 : term 0 =
      ENNReal.ofReal (p 0) * geomExpect T (fun i => p i.succ) (fun g => f (consNat 0 g)) := by
    dsimp only [term]
    have h0 : geomWeight (p 0) 0 = ENNReal.ofReal (p 0) := by simp [geomWeight]
    rw [h0]
  have hterm1 : (∑' k : ℕ, term (k + 1)) =
      ENNReal.ofReal (1 - p 0) *
        geomExpect (T + 1) p (fun g => f (consNat (g 0 + 1) (fun n => g (n + 1)))) := by
    conv_rhs => unfold geomExpect
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    dsimp only [term]
    have hwt : geomWeight (p 0) (k + 1) = ENNReal.ofReal (1 - p 0) * geomWeight (p 0) k := by
      unfold geomWeight
      rw [← ENNReal.ofReal_mul (by linarith [(hp 0).2])]
      congr 1; ring
    rw [hwt, mul_assoc]
    refine congrArg (ENNReal.ofReal (1 - p 0) * ·)
      (congrArg (geomWeight (p 0) k * ·) (geomExpect_congr T (fun i => p i.succ) fun g => ?_))
    have heq : consNat (consNat k g 0 + 1) (fun n => consNat k g (n + 1)) = consNat (k + 1) g := by
      funext n
      cases n <;> rfl
    rw [heq]
  rw [hterm0, hterm1]

lemma measurable_geomExpect {α : Type*} [MeasurableSpace α] :
    ∀ (T : ℕ) (p : α → Fin T → ℝ) (f : α → (ℕ → ℕ) → ℝ≥0∞),
      (∀ i, Measurable (fun x => p x i)) →
      (∀ g, Measurable (fun x => f x g)) →
      Measurable (fun x => geomExpect T (p x) (f x))
  | 0, _, _, _, hf => hf _
  | T + 1, p, f, hp, hf => by
    unfold geomExpect
    refine Measurable.ennreal_tsum fun k => Measurable.mul ?_ ?_
    · exact ENNReal.measurable_ofReal.comp
        (((measurable_const.sub (hp 0)).pow_const k).mul (hp 0))
    · exact measurable_geomExpect T (fun x i => p x i.succ) (fun x g => f x (consNat k g))
        (fun i => hp i.succ) (fun g => hf (consNat k g))

-- Exact Stuttering Coupling Theorem (Lemma 1.4 Replacement)

def stateTraj (T : ℕ) (θ₀ : Fin inst.K → ℝ) (ω : ℕ → Step inst.K) :
    Fin (T + 1) → Fin inst.K → ℝ :=
  fun t => inst.trajTheta θ₀ ω t.1

def stutterStateTraj (T : ℕ) (θ₀ : Fin inst.K → ℝ) (ω : ℕ → Step inst.K) (g : ℕ → ℕ) :
    Fin (T + 1) → Fin inst.K → ℝ :=
  fun t => inst.trajTheta θ₀ ω (stutterIdx g t.1)

lemma measurable_trajTheta (θ₀ : Fin inst.K → ℝ) (t : ℕ) :
    Measurable (fun ω : ℕ → Step inst.K => inst.trajTheta θ₀ ω t) := by
  have h : (fun ω => inst.trajTheta θ₀ ω t) =
      inst.prefixTheta θ₀ t ∘ Preorder.frestrictLe t := by
    funext ω; exact (inst.prefixTheta_frestrictLe θ₀ ω t).symm
  rw [h]
  exact (inst.measurable_prefixTheta θ₀ t).comp (Preorder.measurable_frestrictLe t)

lemma measurable_stateTraj (T : ℕ) (θ₀ : Fin inst.K → ℝ) :
    Measurable (inst.stateTraj T θ₀) :=
  measurable_pi_lambda _ fun t => inst.measurable_trajTheta θ₀ t.1

lemma measurable_prefixTheta_uncurry (n : ℕ) :
    Measurable (fun p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic n, Step inst.K) =>
      inst.prefixTheta p.1 n p.2) := by
  refine measurable_pi_lambda _ fun a => ?_
  unfold prefixTheta
  refine ((measurable_pi_apply a).comp measurable_fst).add ?_
  refine Finset.measurable_sum _ fun r _ => ?_
  exact (inst.measurable_stepDelta a).comp
    ((measurable_pi_apply (⟨r.1 + 1, Finset.mem_Iic.mpr (by omega)⟩ : Finset.Iic n)).comp measurable_snd)

private lemma stuttering_lhs_expand (T : ℕ) (θ₀ : Fin inst.K → ℝ)
    (F : (Fin (T + 1 + 1) → Fin inst.K → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (inst.stateTraj (T + 1) θ₀ ω) ∂(inst.origMeasure θ₀) =
      ENNReal.ofReal (inst.pNonDiag θ₀) *
        (∫⁻ z, (∫⁻ ω', F (Fin.cons θ₀ (inst.stateTraj T (fun a => θ₀ a + inst.stepDelta z a) ω'))
          ∂(inst.origMeasure (fun a => θ₀ a + inst.stepDelta z a)))
          ∂(inst.jumpStepKernel θ₀)) +
      ENNReal.ofReal (1 - inst.pNonDiag θ₀) *
        (∫⁻ ω', F (Fin.cons θ₀ (inst.stateTraj T θ₀ ω')) ∂(inst.origMeasure θ₀)) := by
  let Fcons : (Fin (T + 1) → Fin inst.K → ℝ) → ℝ≥0∞ := fun u => F (Fin.cons θ₀ u)
  have hFcons_meas : Measurable Fcons := by
    refine hF.comp (measurable_pi_lambda _ fun t => ?_)
    refine Fin.cases measurable_const (fun i => measurable_pi_apply i) t
  let G_orig : (Fin inst.K → ℝ) → (Π _ : Finset.Iic T, Step inst.K) → ℝ≥0∞ :=
    fun θ hT => Fcons (fun t =>
      inst.prefixTheta θ t.1 (prefixRestrict (Nat.le_of_lt_succ t.2) hT))
  have hG_orig_meas : Measurable G_orig.uncurry := by
    refine hFcons_meas.comp (measurable_pi_lambda _ fun t => ?_)
    exact (inst.measurable_prefixTheta_uncurry t.1).comp
      (measurable_fst.prodMk ((measurable_prefixRestrict (Nat.le_of_lt_succ t.2)).comp measurable_snd))
  have hlhs_one : ∫⁻ ω, F (inst.stateTraj (T + 1) θ₀ ω) ∂(inst.origMeasure θ₀) =
      ∫⁻ z, (∫⁻ ω', Fcons (inst.stateTraj T (fun a => θ₀ a + inst.stepDelta z a) ω')
        ∂(inst.origMeasure (fun a => θ₀ a + inst.stepDelta z a)))
        ∂(inst.origStepKernel θ₀) := by
    have hstate_eq : ∀ ω, F (inst.stateTraj (T + 1) θ₀ ω) =
        G_orig (inst.trajTheta θ₀ ω 1) (Preorder.frestrictLe T (inst.shiftTraj 1 ω)) := by
      intro ω
      dsimp only [G_orig, Fcons]
      congr 1; funext t
      refine Fin.cases ?_ ?_ t
      · simp [stateTraj, trajTheta]
      · intro i
        simp only [Fin.cons_succ, stateTraj]
        have hpre : prefixRestrict (Nat.le_of_lt_succ i.2)
            (Preorder.frestrictLe T (inst.shiftTraj 1 ω)) =
            Preorder.frestrictLe i.1 (inst.shiftTraj 1 ω) := rfl
        rw [hpre, inst.prefixTheta_frestrictLe, inst.trajTheta_shiftTraj, Fin.val_succ, Nat.add_comm]
    simp_rw [hstate_eq]
    rw [origMeasure, inst.mc_lintegral_one_step inst.origStepKernel θ₀ T hG_orig_meas]
    congr 1 with z; congr 1 with ω'
    dsimp only [G_orig]
    congr 1; funext t
    have hpre : prefixRestrict (Nat.le_of_lt_succ t.2) (Preorder.frestrictLe T ω') =
        Preorder.frestrictLe t.1 ω' := rfl
    rw [hpre, inst.prefixTheta_frestrictLe]; rfl
  have hGz_meas : Measurable (fun z : Step inst.K =>
      ∫⁻ ω', Fcons (inst.stateTraj T (fun a => θ₀ a + inst.stepDelta z a) ω')
        ∂(inst.origMeasure (fun a => θ₀ a + inst.stepDelta z a))) := by
    have hm := inst.measurable_mc_lintegral_step inst.origStepKernel θ₀ T hG_orig_meas
    have hfun : (fun z : Step inst.K =>
        ∫⁻ ω', G_orig (fun a => θ₀ a + inst.stepDelta z a) (Preorder.frestrictLe T ω')
          ∂(inst.mcMeasure inst.origStepKernel (fun a => θ₀ a + inst.stepDelta z a))) =
        (fun z : Step inst.K =>
          ∫⁻ ω', Fcons (inst.stateTraj T (fun a => θ₀ a + inst.stepDelta z a) ω')
            ∂(inst.origMeasure (fun a => θ₀ a + inst.stepDelta z a))) := by
      funext z; congr 1 with ω'; dsimp only [G_orig]; congr 1; funext t
      have hpre : prefixRestrict (Nat.le_of_lt_succ t.2) (Preorder.frestrictLe T ω') =
          Preorder.frestrictLe t.1 ω' := rfl
      rw [hpre, inst.prefixTheta_frestrictLe]; rfl
    rwa [hfun] at hm
  rw [hlhs_one]
  let J : (Fin inst.K → ℝ) → ℝ≥0∞ :=
    fun θ => ∫⁻ ω', Fcons (inst.stateTraj T θ ω') ∂(inst.origMeasure θ)
  change ∫⁻ z, J (fun a => θ₀ a + inst.stepDelta z a) ∂(inst.origStepKernel θ₀) =
      ENNReal.ofReal (inst.pNonDiag θ₀) *
        (∫⁻ z, J (fun a => θ₀ a + inst.stepDelta z a) ∂(inst.jumpStepKernel θ₀)) +
      ENNReal.ofReal (1 - inst.pNonDiag θ₀) * J θ₀
  rw [origStepKernel, jumpStepKernel, inst.weightedStepKernel_apply, inst.weightedStepKernel_apply]
  rw [inst.lintegral_weightedStepMeasure _ _ (fun _ _ => inferInstance) θ₀ hGz_meas,
      inst.lintegral_weightedStepMeasure _ _ (fun _ _ => inferInstance) θ₀ hGz_meas,
      Finset.mul_sum]
  have hdiag_sum : ENNReal.ofReal (1 - inst.pNonDiag θ₀) * J θ₀ =
      ∑ i : Fin inst.K, ∑ j : Fin inst.K,
        if i = j then
          ENNReal.ofReal (inst.softmax θ₀ i * inst.softmax θ₀ j) *
            ∫⁻ p, J (fun a => θ₀ a + inst.stepDelta ((i, j), p) a) ∂((inst.ν i).prod (inst.ν j))
        else 0 := by
    have h1 : 1 - inst.pNonDiag θ₀ = ∑ i : Fin inst.K, inst.softmax θ₀ i * inst.softmax θ₀ i := by
      unfold pNonDiag; simp [sq]
    rw [h1, ENNReal.ofReal_sum_of_nonneg
          (fun i _ => mul_nonneg (inst.softmax_nonneg θ₀ i) (inst.softmax_nonneg θ₀ i)),
        Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
    congr 1
    have hdelta0 : ∀ p : ℝ × ℝ, (fun a => θ₀ a + inst.stepDelta ((i, i), p) a) = θ₀ := by
      intro p; ext a; simp [inst.stepDelta_diag (z := ((i, i), p)) rfl]
    simp [hdelta0]
  rw [hdiag_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, pairProb, ne_eq, not_true_eq_false, ENNReal.ofReal_zero, zero_mul,
      mul_zero, zero_add]
    rfl
  · simp only [hij, ↓reduceIte, add_zero, ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_mul (inst.pNonDiag_pos θ₀).le]
    congr 1
    unfold pairProb
    rw [if_pos hij]
    field_simp [(inst.pNonDiag_pos θ₀).ne']

private lemma stuttering_rhs_split (T : ℕ) (θ₀ : Fin inst.K → ℝ)
    (F : (Fin (T + 1 + 1) → Fin inst.K → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, geomExpect (T + 1) (fun r => inst.pNonDiag (inst.trajTheta θ₀ ω r.1))
        (fun g => F (inst.stutterStateTraj (T + 1) θ₀ ω g)) ∂(inst.jumpMeasure θ₀) =
      ENNReal.ofReal (inst.pNonDiag θ₀) *
        (∫⁻ ω, geomExpect T (fun r => inst.pNonDiag (inst.trajTheta θ₀ ω (r.1 + 1)))
          (fun g => F (Fin.cons θ₀ (fun t => inst.trajTheta θ₀ ω (stutterIdx g t.1 + 1))))
          ∂(inst.jumpMeasure θ₀)) +
      ENNReal.ofReal (1 - inst.pNonDiag θ₀) *
        (∫⁻ ω, geomExpect T (fun r => inst.pNonDiag (inst.trajTheta θ₀ ω r.1))
          (fun g => F (Fin.cons θ₀ (inst.stutterStateTraj T θ₀ ω g)))
          ∂(inst.jumpMeasure θ₀)) := by
  let Fcons : (Fin (T + 1) → Fin inst.K → ℝ) → ℝ≥0∞ := fun u => F (Fin.cons θ₀ u)
  have hFcons_meas : Measurable Fcons := by
    refine hF.comp (measurable_pi_lambda _ fun t => ?_)
    refine Fin.cases measurable_const (fun i => measurable_pi_apply i) t
  have hp_valid : ∀ ω (r : Fin (T + 1)),
      0 < inst.pNonDiag (inst.trajTheta θ₀ ω r.1) ∧
      inst.pNonDiag (inst.trajTheta θ₀ ω r.1) ≤ 1 :=
    fun ω r => ⟨inst.pNonDiag_pos _, (inst.pNonDiag_lt_one _).le⟩
  have hpoint : ∀ ω,
      geomExpect (T + 1) (fun r => inst.pNonDiag (inst.trajTheta θ₀ ω r.1))
        (fun g => F (inst.stutterStateTraj (T + 1) θ₀ ω g)) =
      ENNReal.ofReal (inst.pNonDiag θ₀) *
        geomExpect T (fun r => inst.pNonDiag (inst.trajTheta θ₀ ω (r.1 + 1)))
          (fun g => Fcons (fun t => inst.trajTheta θ₀ ω (stutterIdx g t.1 + 1))) +
      ENNReal.ofReal (1 - inst.pNonDiag θ₀) *
        geomExpect T (fun r => inst.pNonDiag (inst.trajTheta θ₀ ω r.1))
          (fun g => Fcons (inst.stutterStateTraj T θ₀ ω g)) := by
    intro ω
    rw [geomExpect_succ_split T (fun r => inst.pNonDiag (inst.trajTheta θ₀ ω r.1))
      (hp_valid ω)]
    have hp0 : inst.trajTheta θ₀ ω (0 : Fin (T + 1)).1 = θ₀ := rfl
    rw [hp0]
    congr 1
    · congr 1
      refine geomExpect_congr T _ fun g => ?_
      dsimp only [Fcons]
      congr 1; funext t
      refine Fin.cases ?_ ?_ t
      · simp [stutterStateTraj, stutterIdx_zero, trajTheta]
      · intro i
        simp only [Fin.cons_succ, stutterStateTraj, Fin.val_succ, stutterIdx_consNat_zero]
    · congr 1
      have hrew2 : ∀ g,
          F (inst.stutterStateTraj (T + 1) θ₀ ω (consNat (g 0 + 1) (fun n => g (n + 1)))) =
          Fcons (inst.stutterStateTraj T θ₀ ω g) := by
        intro g
        dsimp only [Fcons]
        congr 1; funext t
        refine Fin.cases ?_ ?_ t
        · simp [stutterStateTraj, stutterIdx_zero, trajTheta]
        · intro i
          simp only [Fin.cons_succ, stutterStateTraj, Fin.val_succ]
          rw [stutterIdx_consNat_succ]
          have hcons : consNat (g 0) (fun n => g (n + 1)) = g := by
            funext n; cases n <;> rfl
          rw [hcons]
      rw [geomExpect_congr (T + 1) _ hrew2]
      refine geomExpect_drop_last T _ (hp_valid ω) _ fun g₁ g₂ hg => ?_
      congr 1; funext t
      dsimp only [stutterStateTraj]
      rw [stutterIdx_congr hg t.1 (Nat.le_of_lt_succ t.2)]
  simp_rw [hpoint]
  have hmeas_g1 : Measurable (fun ω =>
      geomExpect T (fun r => inst.pNonDiag (inst.trajTheta θ₀ ω (r.1 + 1)))
        (fun g => Fcons (fun t => inst.trajTheta θ₀ ω (stutterIdx g t.1 + 1)))) :=
    measurable_geomExpect T _ _
      (fun r => inst.measurable_pNonDiag.comp (inst.measurable_trajTheta θ₀ (r.1 + 1)))
      (fun g => hFcons_meas.comp (measurable_pi_lambda _ fun t =>
        inst.measurable_trajTheta θ₀ (stutterIdx g t.1 + 1)))
  have hmeas_g2 : Measurable (fun ω =>
      geomExpect T (fun r => inst.pNonDiag (inst.trajTheta θ₀ ω r.1))
        (fun g => Fcons (inst.stutterStateTraj T θ₀ ω g))) :=
    measurable_geomExpect T _ _
      (fun r => inst.measurable_pNonDiag.comp (inst.measurable_trajTheta θ₀ r.1))
      (fun g => hFcons_meas.comp (measurable_pi_lambda _ fun t =>
        inst.measurable_trajTheta θ₀ (stutterIdx g t.1)))
  rw [lintegral_add_left (measurable_const.mul hmeas_g1),
      lintegral_const_mul _ hmeas_g1, lintegral_const_mul _ hmeas_g2]

private lemma stuttering_rhs_shift_one (T : ℕ) (θ₀ : Fin inst.K → ℝ)
    (Fcons : (Fin (T + 1) → Fin inst.K → ℝ) → ℝ≥0∞) (hFcons : Measurable Fcons) :
    ∫⁻ ω, geomExpect T (fun r => inst.pNonDiag (inst.trajTheta θ₀ ω (r.1 + 1)))
        (fun g => Fcons (fun t => inst.trajTheta θ₀ ω (stutterIdx g t.1 + 1)))
        ∂(inst.jumpMeasure θ₀) =
      ∫⁻ z, (∫⁻ ω', geomExpect T
          (fun r => inst.pNonDiag (inst.trajTheta (fun a => θ₀ a + inst.stepDelta z a) ω' r.1))
          (fun g => Fcons (inst.stutterStateTraj T (fun a => θ₀ a + inst.stepDelta z a) ω' g))
        ∂(inst.jumpMeasure (fun a => θ₀ a + inst.stepDelta z a)))
        ∂(inst.jumpStepKernel θ₀) := by
  let G_jump : (Fin inst.K → ℝ) → (Π _ : Finset.Iic T, Step inst.K) → ℝ≥0∞ :=
    fun θ hT => geomExpect T
      (fun r => inst.pNonDiag (inst.prefixTheta θ r.1 (prefixRestrict (Nat.le_of_lt r.2) hT)))
      (fun g => Fcons (fun t => inst.prefixTheta θ (stutterIdx g t.1)
        (prefixRestrict (le_trans (stutterIdx_le g t.1) (Nat.le_of_lt_succ t.2)) hT)))
  have hG_jump_meas : Measurable G_jump.uncurry := by
    refine measurable_geomExpect T _ _ ?_ ?_
    · intro r
      exact inst.measurable_pNonDiag.comp ((inst.measurable_prefixTheta_uncurry r.1).comp
        (measurable_fst.prodMk ((measurable_prefixRestrict (Nat.le_of_lt r.2)).comp measurable_snd)))
    · intro g
      refine hFcons.comp (measurable_pi_lambda _ fun t => ?_)
      exact (inst.measurable_prefixTheta_uncurry (stutterIdx g t.1)).comp
        (measurable_fst.prodMk ((measurable_prefixRestrict
          (le_trans (stutterIdx_le g t.1) (Nat.le_of_lt_succ t.2))).comp measurable_snd))
  have hrew : ∀ ω,
      geomExpect T (fun r => inst.pNonDiag (inst.trajTheta θ₀ ω (r.1 + 1)))
        (fun g => Fcons (fun t => inst.trajTheta θ₀ ω (stutterIdx g t.1 + 1))) =
      G_jump (inst.trajTheta θ₀ ω 1) (Preorder.frestrictLe T (inst.shiftTraj 1 ω)) := by
    intro ω
    dsimp only [G_jump]
    have hp_eq : (fun r : Fin T => inst.pNonDiag (inst.trajTheta θ₀ ω (r.1 + 1))) =
        (fun r : Fin T => inst.pNonDiag (inst.prefixTheta (inst.trajTheta θ₀ ω 1) r.1
          (prefixRestrict (Nat.le_of_lt r.2) (Preorder.frestrictLe T (inst.shiftTraj 1 ω))))) := by
      funext r
      have hpre : prefixRestrict (Nat.le_of_lt r.2)
          (Preorder.frestrictLe T (inst.shiftTraj 1 ω)) =
          Preorder.frestrictLe r.1 (inst.shiftTraj 1 ω) := rfl
      rw [hpre, inst.prefixTheta_frestrictLe, inst.trajTheta_shiftTraj, Nat.add_comm]
    rw [hp_eq]
    refine geomExpect_congr T _ fun g => ?_
    congr 1; funext t
    have hst : stutterIdx g t.1 ≤ T := le_trans (stutterIdx_le g t.1) (Nat.le_of_lt_succ t.2)
    have hpre : prefixRestrict hst (Preorder.frestrictLe T (inst.shiftTraj 1 ω)) =
        Preorder.frestrictLe (stutterIdx g t.1) (inst.shiftTraj 1 ω) := rfl
    rw [hpre, inst.prefixTheta_frestrictLe, inst.trajTheta_shiftTraj, Nat.add_comm]
  simp_rw [hrew]
  rw [jumpMeasure, inst.mc_lintegral_one_step inst.jumpStepKernel θ₀ T hG_jump_meas]
  congr 1 with z
  congr 1 with ω'
  dsimp only [G_jump]
  have hp_eq : (fun r : Fin T => inst.pNonDiag (inst.prefixTheta
        (fun a => θ₀ a + inst.stepDelta z a) r.1
        (prefixRestrict (Nat.le_of_lt r.2) (Preorder.frestrictLe T ω')))) =
      (fun r : Fin T => inst.pNonDiag (inst.trajTheta
        (fun a => θ₀ a + inst.stepDelta z a) ω' r.1)) := by
    funext r
    have hpre : prefixRestrict (Nat.le_of_lt r.2) (Preorder.frestrictLe T ω') =
        Preorder.frestrictLe r.1 ω' := rfl
    rw [hpre, inst.prefixTheta_frestrictLe]
  rw [hp_eq]
  refine geomExpect_congr T _ fun g => ?_
  congr 1; funext t
  have hst : stutterIdx g t.1 ≤ T := le_trans (stutterIdx_le g t.1) (Nat.le_of_lt_succ t.2)
  have hpre : prefixRestrict hst (Preorder.frestrictLe T ω') =
      Preorder.frestrictLe (stutterIdx g t.1) ω' := rfl
  rw [hpre, inst.prefixTheta_frestrictLe]; rfl

theorem stuttering_coupling (T : ℕ) :
    ∀ (θ₀ : Fin inst.K → ℝ) (F : (Fin (T + 1) → Fin inst.K → ℝ) → ℝ≥0∞),
      Measurable F →
      ∫⁻ ω, F (inst.stateTraj T θ₀ ω) ∂(inst.origMeasure θ₀) =
        ∫⁻ ω, geomExpect T (fun r => inst.pNonDiag (inst.trajTheta θ₀ ω r.1))
          (fun g => F (inst.stutterStateTraj T θ₀ ω g)) ∂(inst.jumpMeasure θ₀) := by
  induction T with
  | zero =>
    intro θ₀ F _
    have h1 : ∀ ω, inst.stateTraj 0 θ₀ ω = fun _ => θ₀ := by
      intro ω; funext t
      simp [stateTraj, Fin.eq_zero t, trajTheta]
    have h2 : ∀ ω, inst.stutterStateTraj 0 θ₀ ω (fun _ => 0) = fun _ => θ₀ := by
      intro ω; funext t
      simp [stutterStateTraj, Fin.eq_zero t, stutterIdx_zero, trajTheta]
    simp [geomExpect, h1, h2]
  | succ T ih =>
    intro θ₀ F hF
    let Fcons : (Fin (T + 1) → Fin inst.K → ℝ) → ℝ≥0∞ := fun u => F (Fin.cons θ₀ u)
    have hFcons_meas : Measurable Fcons := by
      refine hF.comp (measurable_pi_lambda _ fun t => ?_)
      refine Fin.cases measurable_const (fun i => measurable_pi_apply i) t
    rw [inst.stuttering_lhs_expand T θ₀ F hF, inst.stuttering_rhs_split T θ₀ F hF]
    have hA : ∫⁻ z, (∫⁻ ω', Fcons (inst.stateTraj T (fun a => θ₀ a + inst.stepDelta z a) ω')
          ∂(inst.origMeasure (fun a => θ₀ a + inst.stepDelta z a))) ∂(inst.jumpStepKernel θ₀) =
        ∫⁻ ω, geomExpect T (fun r => inst.pNonDiag (inst.trajTheta θ₀ ω (r.1 + 1)))
          (fun g => Fcons (fun t => inst.trajTheta θ₀ ω (stutterIdx g t.1 + 1)))
          ∂(inst.jumpMeasure θ₀) := by
      rw [inst.stuttering_rhs_shift_one T θ₀ Fcons hFcons_meas]
      exact lintegral_congr fun z => ih (fun a => θ₀ a + inst.stepDelta z a) Fcons hFcons_meas
    have hB : ∫⁻ ω', Fcons (inst.stateTraj T θ₀ ω') ∂(inst.origMeasure θ₀) =
        ∫⁻ ω, geomExpect T (fun r => inst.pNonDiag (inst.trajTheta θ₀ ω r.1))
          (fun g => Fcons (inst.stutterStateTraj T θ₀ ω g)) ∂(inst.jumpMeasure θ₀) :=
      ih θ₀ Fcons hFcons_meas
    exact congrArg₂ (· + ·) (congrArg _ hA) (congrArg _ hB)

-- Direct Corollaries of Stuttering Coupling

lemma measurable_Dgap : Measurable inst.Dgap := by
  unfold Dgap
  have hsup : Measurable (fun θ : Fin inst.K → ℝ =>
      (Finset.univ.filter (fun j : Fin inst.K => inst.arm0 < j)).sup'
        ⟨inst.arm1, by simp [arm0, arm1]⟩ θ) := by
    have h := Finset.measurable_sup'
      (s := Finset.univ.filter (fun j : Fin inst.K => inst.arm0 < j))
      (f := fun j (θ : Fin inst.K → ℝ) => θ j)
      ⟨inst.arm1, by simp [arm0, arm1]⟩ fun j _ => measurable_pi_apply j
    convert h using 1
    funext θ
    simp [Finset.sup'_apply]
  exact hsup.sub (measurable_pi_apply inst.arm0)

lemma orig_ruin_le_jump_ruin (m : ℝ) :
    inst.origMeasure 0 {ω | ∃ t : ℕ, m ≤ inst.Dgap (inst.trajTheta 0 ω t)} ≤
      inst.jumpMeasure 0 {ω | ∃ n : ℕ, m ≤ inst.Dgap (inst.trajTheta 0 ω n)} := by
  have hmeas_D : Measurable inst.Dgap := inst.measurable_Dgap
  have hfin_bound : ∀ T : ℕ,
      inst.origMeasure 0 {ω | ∃ t : Fin (T + 1), m ≤ inst.Dgap (inst.trajTheta 0 ω t.1)} ≤
        inst.jumpMeasure 0 {ω | ∃ n : ℕ, m ≤ inst.Dgap (inst.trajTheta 0 ω n)} := by
    intro T
    let S_T : Set (Fin (T + 1) → Fin inst.K → ℝ) := {u | ∃ t : Fin (T + 1), m ≤ inst.Dgap (u t)}
    have hS_T_meas : MeasurableSet S_T := by
      have heq : S_T = ⋃ t : Fin (T + 1), {u | m ≤ inst.Dgap (u t)} := by ext u; simp [S_T]
      rw [heq]
      exact MeasurableSet.iUnion fun t =>
        measurableSet_le measurable_const (hmeas_D.comp (measurable_pi_apply t))
    have hlhs : inst.origMeasure 0 {ω | ∃ t : Fin (T + 1), m ≤ inst.Dgap (inst.trajTheta 0 ω t.1)} =
        ∫⁻ ω, S_T.indicator (fun _ => (1 : ℝ≥0∞)) (inst.stateTraj T 0 ω) ∂(inst.origMeasure 0) := by
      have hpre : {ω : ℕ → Step inst.K | ∃ t : Fin (T + 1), m ≤ inst.Dgap (inst.trajTheta 0 ω t.1)} =
          inst.stateTraj T 0 ⁻¹' S_T := rfl
      rw [hpre, ← MeasureTheory.lintegral_indicator_one (hS_T_meas.preimage (inst.measurable_stateTraj T 0))]
      rfl
    rw [hlhs, inst.stuttering_coupling T 0 (S_T.indicator (fun _ => (1 : ℝ≥0∞)))
      (measurable_const.indicator hS_T_meas)]
    set S_jump : Set (ℕ → Step inst.K) := {ω | ∃ n : ℕ, m ≤ inst.Dgap (inst.trajTheta 0 ω n)}
    have hS_jump_meas : MeasurableSet S_jump := by
      have heq : S_jump = ⋃ n : ℕ, {ω | m ≤ inst.Dgap (inst.trajTheta 0 ω n)} := by ext ω; simp [S_jump]
      rw [heq]
      exact MeasurableSet.iUnion fun n =>
        measurableSet_le measurable_const (hmeas_D.comp (inst.measurable_trajTheta 0 n))
    rw [← MeasureTheory.lintegral_indicator_one hS_jump_meas]
    refine lintegral_mono fun ω => ?_
    have hle : ∀ g, S_T.indicator (fun _ => (1 : ℝ≥0∞)) (inst.stutterStateTraj T 0 ω g) ≤
        S_jump.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      intro g
      by_cases hmem : inst.stutterStateTraj T 0 ω g ∈ S_T
      · rcases hmem with ⟨t, ht⟩
        have hmem_s : inst.stutterStateTraj T 0 ω g ∈ S_T := ⟨t, ht⟩
        have hmem_j : ω ∈ S_jump := ⟨stutterIdx g t.1, ht⟩
        rw [Set.indicator_of_mem hmem_s, Set.indicator_of_mem hmem_j]
      · rw [Set.indicator_of_notMem hmem]; exact zero_le _
    calc geomExpect T (fun r => inst.pNonDiag (inst.trajTheta 0 ω r.1))
          (fun g => S_T.indicator (fun _ => (1 : ℝ≥0∞)) (inst.stutterStateTraj T 0 ω g))
        ≤ geomExpect T (fun r => inst.pNonDiag (inst.trajTheta 0 ω r.1))
          (fun _ => S_jump.indicator (fun _ => (1 : ℝ≥0∞)) ω) := geomExpect_mono T _ hle
      _ = S_jump.indicator (fun _ => (1 : ℝ≥0∞)) ω :=
          geomExpect_const T _ (fun r => ⟨inst.pNonDiag_pos _, (inst.pNonDiag_lt_one _).le⟩) _
  have hunion : {ω : ℕ → Step inst.K | ∃ t : ℕ, m ≤ inst.Dgap (inst.trajTheta 0 ω t)} =
      ⋃ T : ℕ, {ω | ∃ t : Fin (T + 1), m ≤ inst.Dgap (inst.trajTheta 0 ω t.1)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩; exact ⟨t, ⟨t, Nat.lt_succ_self t⟩, ht⟩
    · rintro ⟨T, t, ht⟩; exact ⟨t.1, ht⟩
  conv_lhs => rw [hunion]
  have hmono : Monotone (fun T : ℕ =>
      {ω : ℕ → Step inst.K | ∃ t : Fin (T + 1), m ≤ inst.Dgap (inst.trajTheta 0 ω t.1)}) := by
    intro T₁ T₂ hle ω ⟨t, ht⟩
    exact ⟨⟨t.1, by omega⟩, ht⟩
  rw [hmono.measure_iUnion]
  exact iSup_le hfin_bound

lemma ofReal_regret_eq_stutter (T : ℕ) :
    ENNReal.ofReal (inst.regret T) =
      ∫⁻ ω, geomExpect T (fun r => inst.pNonDiag (inst.trajTheta 0 ω r.1))
        (fun g => ENNReal.ofReal (∑ t : Fin T,
          inst.stateRegret (inst.trajTheta 0 ω (stutterIdx g t.1))))
        ∂(inst.jumpMeasure 0) := by
  have hmeas_sr : Measurable inst.stateRegret := by
    unfold stateRegret
    exact Finset.measurable_sum _ fun a _ => measurable_const.mul (inst.measurable_softmax a)
  have hF_meas : Measurable (fun u : Fin (T + 1) → Fin inst.K → ℝ =>
      ENNReal.ofReal (∑ t : Fin T, inst.stateRegret (u t.castSucc))) :=
    ENNReal.measurable_ofReal.comp
      (Finset.measurable_sum _ fun t _ => hmeas_sr.comp (measurable_pi_apply t.castSucc))
  have hreg_eq : inst.regret T =
      ∫ ω, (∑ t : Fin T, inst.stateRegret (inst.trajTheta 0 ω t.1)) ∂(inst.origMeasure 0) := by
    rw [inst.regret_eq_sum_stateRegret, ← integral_finset_sum]
    · congr 1 with ω
      exact (Fin.sum_univ_eq_sum_range (fun t => inst.stateRegret (inst.trajTheta 0 ω t)) T).symm
    · intro t _
      exact Integrable.of_bound
        (hmeas_sr.comp (inst.measurable_trajTheta 0 t)).aestronglyMeasurable 2
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (inst.stateRegret_nonneg _)]
          linarith [inst.stateRegret_le (inst.trajTheta 0 ω t),
                    inst.softmax_nonneg (inst.trajTheta 0 ω t) inst.arm0])
  have hint_sum : Integrable (fun ω => ∑ t : Fin T, inst.stateRegret (inst.trajTheta 0 ω t.1))
      (inst.origMeasure 0) := by
    refine integrable_finset_sum _ fun t _ => Integrable.of_bound
      (hmeas_sr.comp (inst.measurable_trajTheta 0 t.1)).aestronglyMeasurable 2
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (inst.stateRegret_nonneg _)]
        linarith [inst.stateRegret_le (inst.trajTheta 0 ω t.1),
                  inst.softmax_nonneg (inst.trajTheta 0 ω t.1) inst.arm0])
  rw [hreg_eq, ofReal_integral_eq_lintegral_ofReal hint_sum
    (Eventually.of_forall fun ω => Finset.sum_nonneg fun t _ => inst.stateRegret_nonneg _)]
  have hstut := inst.stuttering_coupling T 0
    (fun u => ENNReal.ofReal (∑ t : Fin T, inst.stateRegret (u t.castSucc))) hF_meas
  simpa [stateTraj, stutterStateTraj] using hstut

end Instance

end

end FrontierRL.TwoDrawPG578

end Stage1

section Stage2

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology

namespace FrontierRL.TwoDrawPG578

noncomputable section

namespace Instance

-- Section 2.0: Bounded Adapted Stopping Times (shared across Stages 2, 3, and 4)

structure AdaptedStop (K : ℕ) (T : ℕ) where
  toFun : (ℕ → Step K) → ℕ
  le_bound : ∀ ω, toFun ω ≤ T
  lePrefix : ∀ t : ℕ, Set (Π _ : Finset.Iic t, Step K)
  measurableSet_lePrefix : ∀ t : ℕ, MeasurableSet (lePrefix t)
  le_iff : ∀ t ω, toFun ω ≤ t ↔ Preorder.frestrictLe t ω ∈ lePrefix t

namespace AdaptedStop

lemma measurableSet_le {K T : ℕ} (τ : AdaptedStop K T) (t : ℕ) :
    MeasurableSet {ω : ℕ → Step K | τ.toFun ω ≤ t} := by
  have heq : {ω : ℕ → Step K | τ.toFun ω ≤ t} =
      Preorder.frestrictLe t ⁻¹' τ.lePrefix t := by
    ext ω; exact τ.le_iff t ω
  rw [heq]
  exact (τ.measurableSet_lePrefix t).preimage (Preorder.measurable_frestrictLe t)

lemma measurableSet_lt {K T : ℕ} (τ : AdaptedStop K T) (t : ℕ) :
    MeasurableSet {ω : ℕ → Step K | τ.toFun ω < t} := by
  cases t with
  | zero =>
    have : {ω : ℕ → Step K | τ.toFun ω < 0} = ∅ := by ext ω; simp
    rw [this]; exact MeasurableSet.empty
  | succ t =>
    have : {ω : ℕ → Step K | τ.toFun ω < t + 1} = {ω | τ.toFun ω ≤ t} := by
      ext ω; exact Nat.lt_succ_iff
    rw [this]; exact τ.measurableSet_le t

lemma measurableSet_eq {K T : ℕ} (τ : AdaptedStop K T) (t : ℕ) :
    MeasurableSet {ω : ℕ → Step K | τ.toFun ω = t} := by
  have heq : {ω : ℕ → Step K | τ.toFun ω = t} =
      {ω | τ.toFun ω ≤ t} \ {ω | τ.toFun ω < t} := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_diff]; omega
  rw [heq]
  exact (τ.measurableSet_le t).diff (τ.measurableSet_lt t)

def const (K T c : ℕ) (hc : c ≤ T) : AdaptedStop K T where
  toFun := fun _ => c
  le_bound := fun _ => hc
  lePrefix := fun t => if c ≤ t then Set.univ else ∅
  measurableSet_lePrefix := fun t => by split_ifs <;> simp
  le_iff := fun t _ => by split_ifs with h <;> simp [h]

def minStop {K T : ℕ} (τ₁ τ₂ : AdaptedStop K T) : AdaptedStop K T where
  toFun := fun ω => min (τ₁.toFun ω) (τ₂.toFun ω)
  le_bound := fun ω => le_trans (min_le_left _ _) (τ₁.le_bound ω)
  lePrefix := fun t => τ₁.lePrefix t ∪ τ₂.lePrefix t
  measurableSet_lePrefix := fun t =>
    (τ₁.measurableSet_lePrefix t).union (τ₂.measurableSet_lePrefix t)
  le_iff := fun t ω => by
    simp only [min_le_iff, Set.mem_union, τ₁.le_iff, τ₂.le_iff]

def maxStop {K T : ℕ} (τ₁ τ₂ : AdaptedStop K T) : AdaptedStop K T where
  toFun := fun ω => max (τ₁.toFun ω) (τ₂.toFun ω)
  le_bound := fun ω => max_le (τ₁.le_bound ω) (τ₂.le_bound ω)
  lePrefix := fun t => τ₁.lePrefix t ∩ τ₂.lePrefix t
  measurableSet_lePrefix := fun t =>
    (τ₁.measurableSet_lePrefix t).inter (τ₂.measurableSet_lePrefix t)
  le_iff := fun t ω => by
    simp only [max_le_iff, Set.mem_inter_iff, τ₁.le_iff, τ₂.le_iff]

open Classical in
def hitting (inst : Instance) (θ₀ : Fin inst.K → ℝ) (T : ℕ)
    (P : (Fin inst.K → ℝ) → Prop) (hP : MeasurableSet {θ | P θ}) :
    AdaptedStop inst.K T where
  toFun := fun ω =>
    if h : ∃ t ≤ T, P (inst.trajTheta θ₀ ω t) then Nat.find h else T
  le_bound := fun ω => by
    by_cases h : ∃ t ≤ T, P (inst.trajTheta θ₀ ω t)
    · simp only [h, ↓reduceDIte]
      exact (Nat.find_spec h).1
    · simp [h]
  lePrefix := fun t =>
    if T ≤ t then Set.univ
    else {h | ∃ r : Fin (t + 1),
      P (inst.prefixTheta θ₀ r.1 (prefixRestrict (Nat.le_of_lt_succ r.2) h))}
  measurableSet_lePrefix := fun t => by
    split_ifs with hT
    · exact MeasurableSet.univ
    · have heq : {h : Π _ : Finset.Iic t, Step inst.K | ∃ r : Fin (t + 1),
          P (inst.prefixTheta θ₀ r.1 (prefixRestrict (Nat.le_of_lt_succ r.2) h))} =
          ⋃ r : Fin (t + 1),
            (fun h => inst.prefixTheta θ₀ r.1 (prefixRestrict (Nat.le_of_lt_succ r.2) h)) ⁻¹'
              {θ | P θ} := by
        ext h; simp
      rw [heq]
      exact MeasurableSet.iUnion fun r =>
        hP.preimage ((inst.measurable_prefixTheta θ₀ r.1).comp
          (measurable_prefixRestrict (Nat.le_of_lt_succ r.2)))
  le_iff := fun t ω => by
    by_cases hT : T ≤ t
    · simp only [hT, ↓reduceIte, Set.mem_univ, iff_true]
      by_cases h : ∃ r ≤ T, P (inst.trajTheta θ₀ ω r)
      · simp only [h, ↓reduceDIte]; exact le_trans (Nat.find_spec h).1 hT
      · simp [h, hT]
    · simp only [hT, ↓reduceIte, Set.mem_setOf_eq]
      have hPre : ∀ r : Fin (t + 1),
          inst.prefixTheta θ₀ r.1
            (prefixRestrict (Nat.le_of_lt_succ r.2) (Preorder.frestrictLe t ω)) =
          inst.trajTheta θ₀ ω r.1 := fun r => by
        have : prefixRestrict (Nat.le_of_lt_succ r.2) (Preorder.frestrictLe t ω) =
            Preorder.frestrictLe r.1 ω := rfl
        rw [this, inst.prefixTheta_frestrictLe]
      simp_rw [hPre]
      constructor
      · intro hle
        by_cases h : ∃ r ≤ T, P (inst.trajTheta θ₀ ω r)
        · simp only [h, ↓reduceDIte] at hle
          exact ⟨⟨Nat.find h, by omega⟩, (Nat.find_spec h).2⟩
        · simp only [h, ↓reduceDIte] at hle
          omega
      · rintro ⟨r, hr⟩
        have hex : ∃ s ≤ T, P (inst.trajTheta θ₀ ω s) := ⟨r.1, by omega, hr⟩
        simp only [hex, ↓reduceDIte]
        exact le_trans (Nat.find_min' hex ⟨by omega, hr⟩) (by omega)

open Classical in
lemma hitting_le_of_holds (inst : Instance) (θ₀ : Fin inst.K → ℝ) (T : ℕ)
    (P : (Fin inst.K → ℝ) → Prop) (hP : MeasurableSet {θ | P θ})
    {ω : ℕ → Step inst.K} {t : ℕ} (ht : t ≤ T) (hhold : P (inst.trajTheta θ₀ ω t)) :
    (hitting inst θ₀ T P hP).toFun ω ≤ t := by
  have hex : ∃ r ≤ T, P (inst.trajTheta θ₀ ω r) := ⟨t, ht, hhold⟩
  change (if h : ∃ r ≤ T, P (inst.trajTheta θ₀ ω r) then Nat.find h else T) ≤ t
  rw [dif_pos hex]
  exact Nat.find_min' hex ⟨ht, hhold⟩

open Classical in
lemma hitting_lt_iff (inst : Instance) (θ₀ : Fin inst.K → ℝ) (T : ℕ)
    (P : (Fin inst.K → ℝ) → Prop) (hP : MeasurableSet {θ | P θ})
    (ω : ℕ → Step inst.K) :
    (hitting inst θ₀ T P hP).toFun ω < T ↔ ∃ t < T, P (inst.trajTheta θ₀ ω t) := by
  constructor
  · intro hlt
    by_cases hex : ∃ r ≤ T, P (inst.trajTheta θ₀ ω r)
    · change (if h : ∃ r ≤ T, P (inst.trajTheta θ₀ ω r) then Nat.find h else T) < T at hlt
      rw [dif_pos hex] at hlt
      exact ⟨Nat.find hex, hlt, (Nat.find_spec hex).2⟩
    · change (if h : ∃ r ≤ T, P (inst.trajTheta θ₀ ω r) then Nat.find h else T) < T at hlt
      rw [dif_neg hex] at hlt
      omega
  · rintro ⟨t, ht, hhold⟩
    exact lt_of_le_of_lt (hitting_le_of_holds inst θ₀ T P hP ht.le hhold) ht

end AdaptedStop

variable (inst : Instance)

lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have hb := Real.exp_bound (x := (1 : ℝ)) (n := 4) (by norm_num) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at hb
  norm_num [Nat.factorial] at hb
  linarith [(abs_le.mp hb).2]

lemma softmax_le_one (θ : Fin inst.K → ℝ) (a : Fin inst.K) : inst.softmax θ a ≤ 1 := by
  rw [← inst.sum_softmax θ]
  exact Finset.single_le_sum (fun b _ => inst.softmax_nonneg θ b) (Finset.mem_univ a)

lemma stepDelta_of_ne {z : Step inst.K} {a : Fin inst.K}
    (h1 : a ≠ z.1.1) (h2 : a ≠ z.1.2) : inst.stepDelta z a = 0 := by
  unfold stepDelta
  by_cases hij : z.1.1 = z.1.2
  · simp [hij]
  · simp [h1, h2]

lemma arm0_lt_of_ne {a : Fin inst.K} (ha : a ≠ inst.arm0) : inst.arm0 < a :=
  Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h => ha (Fin.ext h))

lemma integrable_fst_prod (i j : Fin inst.K) :
    Integrable (fun p : ℝ × ℝ => p.1) ((inst.ν i).prod (inst.ν j)) :=
  Integrable.of_bound measurable_fst.aestronglyMeasurable 1 (by
    filter_upwards [inst.ae_prod_mem_Icc i j] with p hp
    rw [Real.norm_eq_abs, abs_le]; exact hp.1)

lemma integrable_snd_prod (i j : Fin inst.K) :
    Integrable (fun p : ℝ × ℝ => p.2) ((inst.ν i).prod (inst.ν j)) :=
  Integrable.of_bound measurable_snd.aestronglyMeasurable 1 (by
    filter_upwards [inst.ae_prod_mem_Icc i j] with p hp
    rw [Real.norm_eq_abs, abs_le]; exact hp.2)

-- Section 2.1: AM-GM Exponential Moment Bound (Lemma 2.1)

def C0 : ℝ := 2 * (Real.exp inst.B - 1) / (inst.K : ℝ)

lemma C0_pos : 0 < inst.C0 := by
  unfold C0
  have hB := inst.B_pos
  have hK := inst.K_cast_pos
  have hexp : 0 < Real.exp inst.B - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hB)
  positivity

lemma softmaxZ_ge_K {θ : Fin inst.K → ℝ} (hsum : ∑ a : Fin inst.K, θ a = 0) :
    (inst.K : ℝ) ≤ inst.softmaxZ θ := by
  unfold softmaxZ
  have hle : ∑ a : Fin inst.K, (θ a + 1) ≤ ∑ a : Fin inst.K, Real.exp (θ a) :=
    Finset.sum_le_sum fun a _ => Real.add_one_le_exp (θ a)
  rw [Finset.sum_add_distrib, hsum, zero_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at hle
  exact hle

lemma origStep_exp_neg_le {θ : Fin inst.K → ℝ} (hsum : ∑ c : Fin inst.K, θ c = 0)
    (a : Fin inst.K) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (-(θ a + inst.stepDelta z a))) ∂(inst.origStepKernel θ) ≤
      ENNReal.ofReal (Real.exp (-θ a)) + ENNReal.ofReal inst.C0 := by
  have hbound_ae : ∀ᵐ z ∂(inst.origStepKernel θ),
      ENNReal.ofReal (Real.exp (-(θ a + inst.stepDelta z a))) ≤
        ENNReal.ofReal (Real.exp (-θ a) +
          (Real.exp inst.B - 1) * Real.exp (-θ a) *
            (if z.1.1 ≠ z.1.2 ∧ (z.1.1 = a ∨ z.1.2 = a) then (1 : ℝ) else 0)) := by
    have hv : ∀ᵐ z ∂(inst.origStepKernel θ), inst.ValidStep z :=
      ae_iff.mpr (inst.origStep_valid θ)
    filter_upwards [hv] with z hz
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hact : z.1.1 ≠ z.1.2 ∧ (z.1.1 = a ∨ z.1.2 = a)
    · rw [if_pos hact, mul_one]
      have hstep : -inst.stepDelta z a ≤ inst.B := by
        have := (abs_le.mp (inst.abs_stepDelta_le hz a)).1
        linarith
      have h1 : Real.exp (-(θ a + inst.stepDelta z a)) =
          Real.exp (-θ a) * Real.exp (-inst.stepDelta z a) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1]
      have h2 : Real.exp (-inst.stepDelta z a) ≤ Real.exp inst.B := Real.exp_le_exp.mpr hstep
      have h3 : Real.exp (-θ a) * Real.exp (-inst.stepDelta z a) ≤
          Real.exp (-θ a) * Real.exp inst.B :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      have hring : Real.exp (-θ a) + (Real.exp inst.B - 1) * Real.exp (-θ a) =
          Real.exp (-θ a) * Real.exp inst.B := by ring
      linarith
    · rw [if_neg hact, mul_zero, add_zero]
      have hzero : inst.stepDelta z a = 0 := by
        by_cases hdiag : z.1.1 = z.1.2
        · exact inst.stepDelta_diag hdiag a
        · push_neg at hact
          have ⟨h1, h2⟩ := hact hdiag
          exact inst.stepDelta_of_ne (Ne.symm h1) (Ne.symm h2)
      rw [hzero, add_zero]
  refine le_trans (lintegral_mono_ae hbound_ae) ?_
  have hmeas_rhs : Measurable (fun z : Step inst.K =>
      ENNReal.ofReal (Real.exp (-θ a) +
        (Real.exp inst.B - 1) * Real.exp (-θ a) *
          (if z.1.1 ≠ z.1.2 ∧ (z.1.1 = a ∨ z.1.2 = a) then (1 : ℝ) else 0))) := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_const.mul ?_))
    have hm1 : MeasurableSet {z : Step inst.K | z.1.1 ≠ z.1.2} := by
      have heq : {z : Step inst.K | z.1.1 ≠ z.1.2} =
          (⋃ c : Fin inst.K, ((fun z : Step inst.K => z.1.1) ⁻¹' {c}) ∩
            ((fun z : Step inst.K => z.1.2) ⁻¹' {c}))ᶜ := by
        ext z; simp [eq_comm]
      rw [heq]
      exact (MeasurableSet.iUnion fun c =>
        ((measurableSet_singleton c).preimage (measurable_fst.comp measurable_fst)).inter
          ((measurableSet_singleton c).preimage (measurable_snd.comp measurable_fst))).compl
    have hm2 : MeasurableSet {z : Step inst.K | z.1.1 = a ∨ z.1.2 = a} :=
      ((measurableSet_singleton a).preimage (measurable_fst.comp measurable_fst)).union
        ((measurableSet_singleton a).preimage (measurable_snd.comp measurable_fst))
    exact Measurable.ite (hm1.inter hm2) measurable_const measurable_const
  rw [origStepKernel, inst.weightedStepKernel_apply,
      inst.lintegral_weightedStepMeasure _ _ (fun _ _ => inferInstance) θ hmeas_rhs]
  have hinner : ∀ i j : Fin inst.K,
      ∫⁻ _p, ENNReal.ofReal (Real.exp (-θ a) +
          (Real.exp inst.B - 1) * Real.exp (-θ a) *
            (if i ≠ j ∧ (i = a ∨ j = a) then (1 : ℝ) else 0)) ∂((inst.ν i).prod (inst.ν j)) =
      ENNReal.ofReal (Real.exp (-θ a) +
        (Real.exp inst.B - 1) * Real.exp (-θ a) *
          (if i ≠ j ∧ (i = a ∨ j = a) then (1 : ℝ) else 0)) := fun i j => by
    rw [lintegral_const, measure_univ, mul_one]
  simp_rw [hinner]
  have hnn_term : ∀ i j : Fin inst.K,
      0 ≤ Real.exp (-θ a) +
        (Real.exp inst.B - 1) * Real.exp (-θ a) *
          (if i ≠ j ∧ (i = a ∨ j = a) then (1 : ℝ) else 0) := by
    intro i j
    have hexp1 : 0 ≤ Real.exp inst.B - 1 := by linarith [Real.one_lt_exp_iff.mpr inst.B_pos]
    have hite : (0 : ℝ) ≤ if i ≠ j ∧ (i = a ∨ j = a) then 1 else 0 := by split_ifs <;> norm_num
    positivity
  have hsum_eq :
      ∑ i : Fin inst.K, ∑ j : Fin inst.K,
        ENNReal.ofReal (inst.softmax θ i * inst.softmax θ j) *
          ENNReal.ofReal (Real.exp (-θ a) +
            (Real.exp inst.B - 1) * Real.exp (-θ a) *
              (if i ≠ j ∧ (i = a ∨ j = a) then (1 : ℝ) else 0)) =
      ENNReal.ofReal (∑ i : Fin inst.K, ∑ j : Fin inst.K,
        inst.softmax θ i * inst.softmax θ j *
          (Real.exp (-θ a) +
            (Real.exp inst.B - 1) * Real.exp (-θ a) *
              (if i ≠ j ∧ (i = a ∨ j = a) then (1 : ℝ) else 0))) := by
    have hmul : ∀ i j : Fin inst.K,
        ENNReal.ofReal (inst.softmax θ i * inst.softmax θ j) *
          ENNReal.ofReal (Real.exp (-θ a) +
            (Real.exp inst.B - 1) * Real.exp (-θ a) *
              (if i ≠ j ∧ (i = a ∨ j = a) then (1 : ℝ) else 0)) =
        ENNReal.ofReal (inst.softmax θ i * inst.softmax θ j *
          (Real.exp (-θ a) +
            (Real.exp inst.B - 1) * Real.exp (-θ a) *
              (if i ≠ j ∧ (i = a ∨ j = a) then (1 : ℝ) else 0))) := fun i j =>
      (ENNReal.ofReal_mul (mul_nonneg (inst.softmax_nonneg θ i) (inst.softmax_nonneg θ j))).symm
    simp_rw [hmul]
    have hinner_sum : ∀ i : Fin inst.K,
        ∑ j : Fin inst.K,
          ENNReal.ofReal (inst.softmax θ i * inst.softmax θ j *
            (Real.exp (-θ a) +
              (Real.exp inst.B - 1) * Real.exp (-θ a) *
                (if i ≠ j ∧ (i = a ∨ j = a) then (1 : ℝ) else 0))) =
        ENNReal.ofReal (∑ j : Fin inst.K,
          inst.softmax θ i * inst.softmax θ j *
            (Real.exp (-θ a) +
              (Real.exp inst.B - 1) * Real.exp (-θ a) *
                (if i ≠ j ∧ (i = a ∨ j = a) then (1 : ℝ) else 0))) := fun i =>
      (ENNReal.ofReal_sum_of_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (inst.softmax_nonneg θ i) (inst.softmax_nonneg θ j))
          (hnn_term i j)).symm
    simp_rw [hinner_sum]
    exact (ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (inst.softmax_nonneg θ i) (inst.softmax_nonneg θ j))
        (hnn_term i j)).symm
  rw [hsum_eq, ← ENNReal.ofReal_add (Real.exp_pos _).le inst.C0_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsplit :
      ∑ i : Fin inst.K, ∑ j : Fin inst.K,
        inst.softmax θ i * inst.softmax θ j *
          (Real.exp (-θ a) +
            (Real.exp inst.B - 1) * Real.exp (-θ a) *
              (if i ≠ j ∧ (i = a ∨ j = a) then (1 : ℝ) else 0)) =
      Real.exp (-θ a) +
        (Real.exp inst.B - 1) * Real.exp (-θ a) *
          (∑ i : Fin inst.K, ∑ j : Fin inst.K,
            if i ≠ j ∧ (i = a ∨ j = a) then inst.softmax θ i * inst.softmax θ j else 0) := by
    have h1 : ∀ i j : Fin inst.K,
        inst.softmax θ i * inst.softmax θ j *
          (Real.exp (-θ a) +
            (Real.exp inst.B - 1) * Real.exp (-θ a) *
              (if i ≠ j ∧ (i = a ∨ j = a) then (1 : ℝ) else 0)) =
        inst.softmax θ i * inst.softmax θ j * Real.exp (-θ a) +
          (Real.exp inst.B - 1) * Real.exp (-θ a) *
            (if i ≠ j ∧ (i = a ∨ j = a) then inst.softmax θ i * inst.softmax θ j else 0) := by
      intro i j; split_ifs <;> ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    simp_rw [inst.sum_softmax, mul_one]
    rw [inst.sum_softmax, one_mul]
  rw [hsplit]
  have hact_eq :
      ∑ i : Fin inst.K, ∑ j : Fin inst.K,
        (if i ≠ j ∧ (i = a ∨ j = a) then inst.softmax θ i * inst.softmax θ j else 0) =
      2 * inst.softmax θ a * (1 - inst.softmax θ a) := by
    have hpt : ∀ i j : Fin inst.K,
        (if i ≠ j ∧ (i = a ∨ j = a) then inst.softmax θ i * inst.softmax θ j else 0) =
        (if i = a ∧ j ≠ a then inst.softmax θ i * inst.softmax θ j else 0) +
        (if i ≠ a ∧ j = a then inst.softmax θ i * inst.softmax θ j else 0) := by
      intro i j
      by_cases hi : i = a
      · subst hi
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      · by_cases hj : j = a
        · subst hj; simp [hi]
        · simp [hi, hj]
    simp_rw [hpt, Finset.sum_add_distrib]
    have hA : ∑ i : Fin inst.K, ∑ j : Fin inst.K,
        (if i = a ∧ j ≠ a then inst.softmax θ i * inst.softmax θ j else 0) =
        inst.softmax θ a * (1 - inst.softmax θ a) := by
      have hrow : ∀ i : Fin inst.K,
          ∑ j : Fin inst.K, (if i = a ∧ j ≠ a then inst.softmax θ i * inst.softmax θ j else 0) =
          if i = a then inst.softmax θ a * (1 - inst.softmax θ a) else 0 := by
        intro i
        by_cases hi : i = a
        · subst hi
          simp only [true_and, ↓reduceIte]
          have hsub : ∑ j : Fin inst.K, (if j ≠ i then inst.softmax θ i * inst.softmax θ j else 0) =
              ∑ j ∈ Finset.univ.erase i, inst.softmax θ i * inst.softmax θ j := by
            rw [← Finset.sum_filter]
            congr 1; ext j; simp [Finset.mem_erase]
          rw [hsub, ← Finset.mul_sum]
          have hsum_er : ∑ j ∈ Finset.univ.erase i, inst.softmax θ j = 1 - inst.softmax θ i := by
            have := inst.sum_softmax θ
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at this
            linarith
          rw [hsum_er]
        · simp [hi]
      simp_rw [hrow]; rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ a)]
    have hB : ∑ i : Fin inst.K, ∑ j : Fin inst.K,
        (if i ≠ a ∧ j = a then inst.softmax θ i * inst.softmax θ j else 0) =
        inst.softmax θ a * (1 - inst.softmax θ a) := by
      rw [Finset.sum_comm]
      have hcol : ∀ j : Fin inst.K,
          ∑ i : Fin inst.K, (if i ≠ a ∧ j = a then inst.softmax θ i * inst.softmax θ j else 0) =
          if j = a then inst.softmax θ a * (1 - inst.softmax θ a) else 0 := by
        intro j
        by_cases hj : j = a
        · subst hj
          simp only [and_true, ↓reduceIte]
          have hsub : ∑ i : Fin inst.K, (if i ≠ j then inst.softmax θ i * inst.softmax θ j else 0) =
              ∑ i ∈ Finset.univ.erase j, inst.softmax θ i * inst.softmax θ j := by
            rw [← Finset.sum_filter]
            congr 1; ext i; simp [Finset.mem_erase]
          rw [hsub, ← Finset.sum_mul]
          have hsum_er : ∑ i ∈ Finset.univ.erase j, inst.softmax θ i = 1 - inst.softmax θ j := by
            have := inst.sum_softmax θ
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at this
            linarith
          rw [hsum_er]; ring
        · simp [hj]
      simp_rw [hcol]; rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ a)]
    rw [hA, hB]; ring
  rw [hact_eq]
  have hle1 : 2 * inst.softmax θ a * (1 - inst.softmax θ a) ≤ 2 * inst.softmax θ a := by
    have hs := inst.softmax_nonneg θ a
    nlinarith
  have hexp_soft : Real.exp (-θ a) * inst.softmax θ a = 1 / inst.softmaxZ θ := by
    unfold softmax
    rw [mul_div_assoc', ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hZ_ge : (inst.K : ℝ) ≤ inst.softmaxZ θ := inst.softmaxZ_ge_K hsum
  have hZ_inv : 1 / inst.softmaxZ θ ≤ 1 / (inst.K : ℝ) :=
    one_div_le_one_div_of_le inst.K_cast_pos hZ_ge
  have hexpB : 0 ≤ Real.exp inst.B - 1 := by linarith [Real.one_lt_exp_iff.mpr inst.B_pos]
  have hstep : (Real.exp inst.B - 1) * Real.exp (-θ a) *
        (2 * inst.softmax θ a * (1 - inst.softmax θ a)) ≤ inst.C0 := by
    calc (Real.exp inst.B - 1) * Real.exp (-θ a) *
          (2 * inst.softmax θ a * (1 - inst.softmax θ a))
        ≤ (Real.exp inst.B - 1) * Real.exp (-θ a) * (2 * inst.softmax θ a) :=
          mul_le_mul_of_nonneg_left hle1 (mul_nonneg hexpB (Real.exp_pos _).le)
      _ = 2 * (Real.exp inst.B - 1) * (Real.exp (-θ a) * inst.softmax θ a) := by ring
      _ = 2 * (Real.exp inst.B - 1) * (1 / inst.softmaxZ θ) := by rw [hexp_soft]
      _ ≤ 2 * (Real.exp inst.B - 1) * (1 / (inst.K : ℝ)) :=
          mul_le_mul_of_nonneg_left hZ_inv (by positivity)
      _ = inst.C0 := by unfold C0; ring
  linarith

-- Recursive stopped exponential process adapted to prefix filtration

private def stoppedExpPrefix (inst : Instance) {T : ℕ} (τ : AdaptedStop inst.K T) (a : Fin inst.K) :
    ∀ t : ℕ, (Π _ : Finset.Iic t, Step inst.K) → ℝ
  | 0, _ => 1
  | t + 1, h =>
      letI := Classical.propDecidable
      if prefixRestrict (Nat.le_succ t) h ∈ τ.lePrefix t then
        stoppedExpPrefix inst τ a t (prefixRestrict (Nat.le_succ t) h)
      else
        Real.exp (-inst.prefixTheta 0 (t + 1) h a)

private lemma measurable_stoppedExpPrefix (inst : Instance) {T : ℕ} (τ : AdaptedStop inst.K T)
    (a : Fin inst.K) :
    ∀ t : ℕ, Measurable (stoppedExpPrefix inst τ a t)
  | 0 => measurable_const
  | t + 1 => by
    simp only [stoppedExpPrefix]
    refine Measurable.ite
      ((τ.measurableSet_lePrefix t).preimage (measurable_prefixRestrict (Nat.le_succ t)))
      ((measurable_stoppedExpPrefix inst τ a t).comp (measurable_prefixRestrict (Nat.le_succ t)))
      (Real.measurable_exp.comp (((measurable_pi_apply a).comp (inst.measurable_prefixTheta 0 (t + 1))).neg))

private lemma stoppedExpPrefix_frestrictLe (inst : Instance) {T : ℕ} (τ : AdaptedStop inst.K T)
    (a : Fin inst.K) :
    ∀ t : ℕ, ∀ ω : ℕ → Step inst.K,
      stoppedExpPrefix inst τ a t (Preorder.frestrictLe t ω) =
        Real.exp (-inst.trajTheta 0 ω (min t (τ.toFun ω)) a)
  | 0, ω => by simp [stoppedExpPrefix, trajTheta]
  | t + 1, ω => by
    simp only [stoppedExpPrefix]
    have hpre : prefixRestrict (Nat.le_succ t) (Preorder.frestrictLe (t + 1) ω) =
        Preorder.frestrictLe t ω := rfl
    rw [hpre]
    by_cases hle : Preorder.frestrictLe t ω ∈ τ.lePrefix t
    · rw [if_pos hle, stoppedExpPrefix_frestrictLe inst τ a t ω]
      have hτ : τ.toFun ω ≤ t := (τ.le_iff t ω).mpr hle
      have hmin : min (t + 1) (τ.toFun ω) = min t (τ.toFun ω) := by omega
      rw [hmin]
    · rw [if_neg hle, inst.prefixTheta_frestrictLe]
      have hτ : ¬ τ.toFun ω ≤ t := fun h => hle ((τ.le_iff t ω).mp h)
      have hmin : min (t + 1) (τ.toFun ω) = t + 1 := by omega
      rw [hmin]

lemma am_gm_exp_moment_lintegral {T : ℕ} (τ : AdaptedStop inst.K T) (a : Fin inst.K) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-inst.trajTheta 0 ω (τ.toFun ω) a))
        ∂(inst.origMeasure 0) ≤
      ENNReal.ofReal (1 + inst.C0 * (T : ℝ)) := by
  have hind : ∀ t : ℕ,
      ∫⁻ ω, ENNReal.ofReal (stoppedExpPrefix inst τ a t (Preorder.frestrictLe t ω))
          ∂(inst.origMeasure 0) ≤
        ENNReal.ofReal (1 + inst.C0 * (t : ℝ)) := by
    intro t
    induction t with
    | zero =>
      simp [stoppedExpPrefix]
    | succ t ih =>
      have hfm : Measurable (fun h : Π _ : Finset.Iic (t + 1), Step inst.K =>
          ENNReal.ofReal (stoppedExpPrefix inst τ a (t + 1) h)) :=
        ENNReal.measurable_ofReal.comp (measurable_stoppedExpPrefix inst τ a (t + 1))
      rw [origMeasure, inst.mc_lintegral_succ inst.origStepKernel 0 t hfm]
      have hstep : ∀ ω : ℕ → Step inst.K,
          ∫⁻ z, ENNReal.ofReal (stoppedExpPrefix inst τ a (t + 1)
            (snocIic (Preorder.frestrictLe t ω) z)) ∂(inst.origStepKernel (inst.trajTheta 0 ω t)) ≤
          ENNReal.ofReal (stoppedExpPrefix inst τ a t (Preorder.frestrictLe t ω)) +
            ENNReal.ofReal inst.C0 := by
        intro ω
        have hpre : ∀ z, prefixRestrict (Nat.le_succ t) (snocIic (Preorder.frestrictLe t ω) z) =
            Preorder.frestrictLe t ω := by
          intro z; funext i; simp [prefixRestrict, Preorder.frestrictLe₂, snocIic, Finset.mem_Iic.mp i.2]
        by_cases hle : Preorder.frestrictLe t ω ∈ τ.lePrefix t
        · have hconst : ∀ z, stoppedExpPrefix inst τ a (t + 1) (snocIic (Preorder.frestrictLe t ω) z) =
              stoppedExpPrefix inst τ a t (Preorder.frestrictLe t ω) := fun z => by
            simp only [stoppedExpPrefix]; rw [hpre z, if_pos hle]
          simp_rw [hconst, lintegral_const, measure_univ, mul_one]
          exact le_self_add
        · have hnot : ∀ z, stoppedExpPrefix inst τ a (t + 1) (snocIic (Preorder.frestrictLe t ω) z) =
              Real.exp (-(inst.trajTheta 0 ω t a + inst.stepDelta z a)) := fun z => by
            simp only [stoppedExpPrefix]
            rw [hpre z, if_neg hle, inst.prefixTheta_snocIic, inst.prefixTheta_frestrictLe]
          simp_rw [hnot]
          have hcur : stoppedExpPrefix inst τ a t (Preorder.frestrictLe t ω) =
              Real.exp (-inst.trajTheta 0 ω t a) := by
            rw [stoppedExpPrefix_frestrictLe inst]
            have hτ : ¬ τ.toFun ω ≤ t := fun h => hle ((τ.le_iff t ω).mp h)
            have hmin : min t (τ.toFun ω) = t := by omega
            rw [hmin]
          rw [hcur]
          exact inst.origStep_exp_neg_le (inst.sum_trajTheta (θ₀ := 0) (by simp) ω t) a
      calc ∫⁻ ω, (∫⁻ z, ENNReal.ofReal (stoppedExpPrefix inst τ a (t + 1)
              (snocIic (Preorder.frestrictLe t ω) z))
              ∂(inst.origStepKernel (inst.trajTheta 0 ω t))) ∂(inst.origMeasure 0)
          ≤ ∫⁻ ω, (ENNReal.ofReal (stoppedExpPrefix inst τ a t (Preorder.frestrictLe t ω)) +
              ENNReal.ofReal inst.C0) ∂(inst.origMeasure 0) :=
            lintegral_mono hstep
        _ = (∫⁻ ω, ENNReal.ofReal (stoppedExpPrefix inst τ a t (Preorder.frestrictLe t ω))
              ∂(inst.origMeasure 0)) + ENNReal.ofReal inst.C0 := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        _ ≤ ENNReal.ofReal (1 + inst.C0 * (t : ℝ)) + ENNReal.ofReal inst.C0 :=
            add_le_add_right ih _
        _ = ENNReal.ofReal (1 + inst.C0 * ((t + 1 : ℕ) : ℝ)) := by
            rw [← ENNReal.ofReal_add (by have := inst.C0_pos; positivity) inst.C0_pos.le]
            congr 1; push_cast; ring
  have hT := hind T
  have heq : ∀ ω, stoppedExpPrefix inst τ a T (Preorder.frestrictLe T ω) =
      Real.exp (-inst.trajTheta 0 ω (τ.toFun ω) a) := fun ω => by
    rw [stoppedExpPrefix_frestrictLe inst, min_eq_right (τ.le_bound ω)]
  simpa only [heq] using hT

lemma measurable_trajTheta_stopped {T : ℕ} (τ : AdaptedStop inst.K T) (a : Fin inst.K) :
    Measurable (fun ω : ℕ → Step inst.K => inst.trajTheta 0 ω (τ.toFun ω) a) := by
  have heq : (fun ω : ℕ → Step inst.K => inst.trajTheta 0 ω (τ.toFun ω) a) =
      fun ω => ∑ t ∈ Finset.range (T + 1),
        if τ.toFun ω = t then inst.trajTheta 0 ω t a else 0 := by
    funext ω
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (τ.le_bound ω)))]
  rw [heq]
  refine Finset.measurable_sum _ fun t _ => ?_
  exact Measurable.ite (τ.measurableSet_eq t)
    ((measurable_pi_apply a).comp (inst.measurable_trajTheta 0 t)) measurable_const

lemma integrable_exp_neg_stopped {T : ℕ} (τ : AdaptedStop inst.K T) (a : Fin inst.K) :
    Integrable (fun ω => Real.exp (-inst.trajTheta 0 ω (τ.toFun ω) a)) (inst.origMeasure 0) := by
  refine ⟨(Real.measurable_exp.comp (inst.measurable_trajTheta_stopped τ a).neg).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => (Real.exp_pos _).le)]
  exact lt_of_le_of_lt (inst.am_gm_exp_moment_lintegral τ a) ENNReal.ofReal_lt_top

-- Lemma 2.1: AM-GM Exponential Moment Bound
theorem am_gm_exp_moment_bound {T : ℕ} (τ : AdaptedStop inst.K T) (a : Fin inst.K) :
    ∫ ω, Real.exp (-inst.trajTheta 0 ω (τ.toFun ω) a) ∂(inst.origMeasure 0) ≤
      1 + inst.C0 * (T : ℝ) := by
  have hint := inst.integrable_exp_neg_stopped τ a
  have hlin := inst.am_gm_exp_moment_lintegral τ a
  rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun ω => (Real.exp_pos _).le)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (by have := inst.C0_pos; positivity)).mp hlin

lemma integrable_neg_trajTheta_stopped {T : ℕ} (τ : AdaptedStop inst.K T) (a : Fin inst.K) :
    Integrable (fun ω => -inst.trajTheta 0 ω (τ.toFun ω) a) (inst.origMeasure 0) := by
  have hbound : ∀ᵐ ω ∂(inst.origMeasure 0),
      ‖-inst.trajTheta 0 ω (τ.toFun ω) a‖ ≤ (T : ℝ) * inst.B := by
    filter_upwards [inst.orig_ae_validTraj 0] with ω hω
    rw [Real.norm_eq_abs, abs_neg, inst.trajTheta_eq_sum, Pi.zero_apply, zero_add]
    calc |∑ r ∈ Finset.range (τ.toFun ω), inst.stepDelta (ω (r + 1)) a|
        ≤ ∑ r ∈ Finset.range (τ.toFun ω), |inst.stepDelta (ω (r + 1)) a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range (τ.toFun ω), inst.B :=
          Finset.sum_le_sum fun r _ => inst.abs_stepDelta_le (hω (r + 1)) a
      _ = (τ.toFun ω : ℝ) * inst.B := by simp
      _ ≤ (T : ℝ) * inst.B :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (τ.le_bound ω)) inst.B_pos.le
  exact Integrable.of_bound (inst.measurable_trajTheta_stopped τ a).neg.aestronglyMeasurable
    ((T : ℝ) * inst.B) hbound

-- Section 2.2: Variational Entropy Bound (Lemma 2.2)

theorem variational_entropy_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX_int : Integrable X μ)
    (hexp_int : Integrable (fun ω => Real.exp (X ω)) μ)
    {A : Set Ω} (hA : MeasurableSet A) (hq : 0 < (μ A).toReal) :
    ∫ ω in A, X ω ∂μ ≤
      (μ A).toReal * Real.log ((∫ ω, Real.exp (X ω) ∂μ) / (μ A).toReal) := by
  set q : ℝ := (μ A).toReal
  set M : ℝ := ∫ ω, Real.exp (X ω) ∂μ
  have hM_pos : 0 < M := by
    have hpos_ae : ∀ᵐ ω ∂μ, 0 < Real.exp (X ω) := Eventually.of_forall fun ω => Real.exp_pos _
    have hsupp : μ {ω | 0 < Real.exp (X ω)} ≠ 0 := by
      have : {ω | 0 < Real.exp (X ω)} = Set.univ := Set.eq_univ_of_forall fun _ => Real.exp_pos _
      rw [this, measure_univ]; exact one_ne_zero
    exact integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun ω => (Real.exp_pos _).le) hexp_int |>.mpr (by
        have hEq : Function.support (fun ω => Real.exp (X ω)) = Set.univ :=
          Set.eq_univ_of_forall fun ω => (Real.exp_pos _).ne'
        rw [hEq, measure_univ]; exact zero_lt_one)
  set c : ℝ := M / q
  have hc_pos : 0 < c := div_pos hM_pos hq
  -- Elementary inequality: x ≤ log c - 1 + exp(x) / c
  have hpt : ∀ ω : Ω, X ω ≤ (Real.log c - 1) + Real.exp (X ω) / c := by
    intro ω
    have h1 := Real.add_one_le_exp (X ω - Real.log c)
    rw [Real.exp_sub, Real.exp_log hc_pos] at h1
    linarith
  have hle1 : ∫ ω in A, X ω ∂μ ≤
      ∫ ω in A, ((Real.log c - 1) + Real.exp (X ω) / c) ∂μ :=
    setIntegral_mono_on hX_int.integrableOn
      ((integrable_const (Real.log c - 1)).add
        (hexp_int.integrableOn.div_const c)) hA (fun ω _ => hpt ω)
  rw [integral_add (integrable_const (Real.log c - 1))
        (hexp_int.integrableOn.div_const c),
      setIntegral_const, smul_eq_mul, integral_div] at hle1
  have hA_le_M : ∫ ω in A, Real.exp (X ω) ∂μ ≤ M :=
    setIntegral_le_integral hexp_int (Eventually.of_forall fun ω => (Real.exp_pos _).le)
  have hdiv_le : (∫ ω in A, Real.exp (X ω) ∂μ) / c ≤ q := by
    calc (∫ ω in A, Real.exp (X ω) ∂μ) / c
        ≤ M / c := div_le_div_of_nonneg_right hA_le_M hc_pos.le
      _ = q := by dsimp only [c]; field_simp [hM_pos.ne', hq.ne']
  have hq_eq : μ.real A = q := rfl
  rw [hq_eq] at hle1
  linarith

-- Section 2.3: Arm-0 Activity Bound (Lemma 2.3)

def arm0ActivitySum {T : ℕ} (τ : AdaptedStop inst.K T) : ℝ :=
  ∑ t ∈ Finset.range T,
    ∫ ω, (if τ.toFun ω ≤ t then
      2 * inst.softmax (inst.trajTheta 0 ω t) inst.arm0 *
        (1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0)
    else 0) ∂(inst.origMeasure 0)

def arm0Draws {T : ℕ} (τ : AdaptedStop inst.K T) (ω : ℕ → Step inst.K) : ℝ :=
  ∑ t ∈ Finset.range T,
    if τ.toFun ω ≤ t ∧ (ω (t + 1)).1.1 ≠ (ω (t + 1)).1.2 ∧
      ((ω (t + 1)).1.1 = inst.arm0 ∨ (ω (t + 1)).1.2 = inst.arm0)
    then 1 else 0

lemma integral_arm0Draws_eq_activity {T : ℕ} (τ : AdaptedStop inst.K T) :
    ∫ ω, inst.arm0Draws τ ω ∂(inst.origMeasure 0) = inst.arm0ActivitySum τ := by
  unfold arm0Draws arm0ActivitySum
  have hm_step : MeasurableSet {z : Step inst.K |
      z.1.1 ≠ z.1.2 ∧ (z.1.1 = inst.arm0 ∨ z.1.2 = inst.arm0)} := by
    have hm1 : MeasurableSet {z : Step inst.K | z.1.1 ≠ z.1.2} := by
      have heq : {z : Step inst.K | z.1.1 ≠ z.1.2} =
          (⋃ c : Fin inst.K, ((fun z : Step inst.K => z.1.1) ⁻¹' {c}) ∩
            ((fun z : Step inst.K => z.1.2) ⁻¹' {c}))ᶜ := by
        ext z; simp [eq_comm]
      rw [heq]
      exact (MeasurableSet.iUnion fun c =>
        ((measurableSet_singleton c).preimage (measurable_fst.comp measurable_fst)).inter
          ((measurableSet_singleton c).preimage (measurable_snd.comp measurable_fst))).compl
    have hm2 : MeasurableSet {z : Step inst.K | z.1.1 = inst.arm0 ∨ z.1.2 = inst.arm0} :=
      ((measurableSet_singleton inst.arm0).preimage (measurable_fst.comp measurable_fst)).union
        ((measurableSet_singleton inst.arm0).preimage (measurable_snd.comp measurable_fst))
    exact hm1.inter hm2
  have hint_t : ∀ t : ℕ, Integrable (fun ω : ℕ → Step inst.K =>
      if τ.toFun ω ≤ t ∧ (ω (t + 1)).1.1 ≠ (ω (t + 1)).1.2 ∧
        ((ω (t + 1)).1.1 = inst.arm0 ∨ (ω (t + 1)).1.2 = inst.arm0)
      then (1 : ℝ) else 0) (inst.origMeasure 0) := by
    intro t
    have hm : MeasurableSet {ω : ℕ → Step inst.K |
        τ.toFun ω ≤ t ∧ (ω (t + 1)).1.1 ≠ (ω (t + 1)).1.2 ∧
        ((ω (t + 1)).1.1 = inst.arm0 ∨ (ω (t + 1)).1.2 = inst.arm0)} :=
      (τ.measurableSet_le t).inter (hm_step.preimage (measurable_pi_apply (t + 1)))
    exact Integrable.of_bound
      (Measurable.ite hm measurable_const measurable_const).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by split_ifs <;> simp)
  rw [integral_finset_sum _ (fun t _ => hint_t t)]
  refine Finset.sum_congr rfl fun t _ => ?_
  let f : (Π _ : Finset.Iic (t + 1), Step inst.K) → ℝ := fun h =>
    letI := Classical.propDecidable
    if prefixRestrict (Nat.le_succ t) h ∈ τ.lePrefix t ∧
      (h ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩).1.1 ≠ (h ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩).1.2 ∧
      ((h ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩).1.1 = inst.arm0 ∨
        (h ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩).1.2 = inst.arm0)
    then 1 else 0
  have hf_meas : Measurable f := by
    have hm_f : MeasurableSet {h : Π _ : Finset.Iic (t + 1), Step inst.K |
        prefixRestrict (Nat.le_succ t) h ∈ τ.lePrefix t ∧
        (h ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩).1.1 ≠ (h ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩).1.2 ∧
        ((h ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩).1.1 = inst.arm0 ∨
          (h ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩).1.2 = inst.arm0)} :=
      ((τ.measurableSet_lePrefix t).preimage (measurable_prefixRestrict (Nat.le_succ t))).inter
        (hm_step.preimage (measurable_pi_apply _))
    exact Measurable.ite hm_f measurable_const measurable_const
  have hf_eq : (fun ω : ℕ → Step inst.K =>
      if τ.toFun ω ≤ t ∧ (ω (t + 1)).1.1 ≠ (ω (t + 1)).1.2 ∧
        ((ω (t + 1)).1.1 = inst.arm0 ∨ (ω (t + 1)).1.2 = inst.arm0)
      then (1 : ℝ) else 0) = fun ω => f (Preorder.frestrictLe (t + 1) ω) := by
    funext ω
    dsimp only [f]
    have hpre : prefixRestrict (Nat.le_succ t) (Preorder.frestrictLe (t + 1) ω) =
        Preorder.frestrictLe t ω := rfl
    rw [hpre, ← τ.le_iff t ω]
    simp only [Preorder.frestrictLe_apply]
    split_ifs <;> rfl
  rw [hf_eq, origMeasure, inst.mc_integral_succ inst.origStepKernel 0 t hf_meas (hf_eq ▸ hint_t t)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  have hpre : ∀ z, prefixRestrict (Nat.le_succ t) (snocIic (Preorder.frestrictLe t ω) z) =
      Preorder.frestrictLe t ω := by
    intro z; funext i; simp [prefixRestrict, Preorder.frestrictLe₂, snocIic, Finset.mem_Iic.mp i.2]
  have hnot : ¬ (t + 1 ≤ t) := by omega
  by_cases hle : τ.toFun ω ≤ t
  · rw [if_pos hle]
    have hmem : Preorder.frestrictLe t ω ∈ τ.lePrefix t := (τ.le_iff t ω).mp hle
    have hinner : (fun z => f (snocIic (Preorder.frestrictLe t ω) z)) =
        fun z => if z.1.1 ≠ z.1.2 ∧ (z.1.1 = inst.arm0 ∨ z.1.2 = inst.arm0) then (1 : ℝ) else 0 := by
      funext z; dsimp only [f]; rw [hpre z]; simp [hmem, snocIic, hnot]
    rw [hinner, origStepKernel, inst.weightedStepKernel_apply,
        inst.integral_weightedStepMeasure _ _
          (fun θ i j => mul_nonneg (inst.softmax_nonneg θ i) (inst.softmax_nonneg θ j))
          (fun _ _ => inferInstance) _
          (Measurable.ite hm_step measurable_const measurable_const)
          (fun i j => by dsimp only; exact integrable_const _)]
    dsimp only
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    set θ := inst.trajTheta 0 ω t
    have hpt : ∀ i j : Fin inst.K,
        inst.softmax θ i * inst.softmax θ j *
          (if i ≠ j ∧ (i = inst.arm0 ∨ j = inst.arm0) then (1 : ℝ) else 0) =
        (if i = inst.arm0 ∧ j ≠ inst.arm0 then inst.softmax θ i * inst.softmax θ j else 0) +
        (if i ≠ inst.arm0 ∧ j = inst.arm0 then inst.softmax θ i * inst.softmax θ j else 0) := by
      intro i j
      by_cases hi : i = inst.arm0
      · subst hi
        by_cases hj : j = inst.arm0
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      · by_cases hj : j = inst.arm0
        · subst hj; simp [hi]
        · simp [hi, hj]
    simp_rw [hpt, Finset.sum_add_distrib]
    have hA : ∑ i : Fin inst.K, ∑ j : Fin inst.K,
        (if i = inst.arm0 ∧ j ≠ inst.arm0 then inst.softmax θ i * inst.softmax θ j else 0) =
        inst.softmax θ inst.arm0 * (1 - inst.softmax θ inst.arm0) := by
      have hrow : ∀ i : Fin inst.K,
          ∑ j : Fin inst.K,
            (if i = inst.arm0 ∧ j ≠ inst.arm0 then inst.softmax θ i * inst.softmax θ j else 0) =
          if i = inst.arm0 then inst.softmax θ inst.arm0 * (1 - inst.softmax θ inst.arm0) else 0 := by
        intro i
        by_cases hi : i = inst.arm0
        · subst hi; simp only [true_and, ↓reduceIte]
          have hsub : ∑ j : Fin inst.K, (if j ≠ inst.arm0 then inst.softmax θ inst.arm0 * inst.softmax θ j else 0) =
              ∑ j ∈ Finset.univ.erase inst.arm0, inst.softmax θ inst.arm0 * inst.softmax θ j := by
            rw [← Finset.sum_filter]; congr 1; ext j; simp [Finset.mem_erase]
          rw [hsub, ← Finset.mul_sum]
          have hsum_er : ∑ j ∈ Finset.univ.erase inst.arm0, inst.softmax θ j = 1 - inst.softmax θ inst.arm0 := by
            have := inst.sum_softmax θ
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ inst.arm0)] at this; linarith
          rw [hsum_er]
        · simp [hi]
      simp_rw [hrow]; rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ inst.arm0)]
    have hB : ∑ i : Fin inst.K, ∑ j : Fin inst.K,
        (if i ≠ inst.arm0 ∧ j = inst.arm0 then inst.softmax θ i * inst.softmax θ j else 0) =
        inst.softmax θ inst.arm0 * (1 - inst.softmax θ inst.arm0) := by
      rw [Finset.sum_comm]
      have hcol : ∀ j : Fin inst.K,
          ∑ i : Fin inst.K,
            (if i ≠ inst.arm0 ∧ j = inst.arm0 then inst.softmax θ i * inst.softmax θ j else 0) =
          if j = inst.arm0 then inst.softmax θ inst.arm0 * (1 - inst.softmax θ inst.arm0) else 0 := by
        intro j
        by_cases hj : j = inst.arm0
        · subst hj; simp only [and_true, ↓reduceIte]
          have hsub : ∑ i : Fin inst.K, (if i ≠ inst.arm0 then inst.softmax θ i * inst.softmax θ inst.arm0 else 0) =
              ∑ i ∈ Finset.univ.erase inst.arm0, inst.softmax θ i * inst.softmax θ inst.arm0 := by
            rw [← Finset.sum_filter]; congr 1; ext i; simp [Finset.mem_erase]
          rw [hsub, ← Finset.sum_mul]
          have hsum_er : ∑ i ∈ Finset.univ.erase inst.arm0, inst.softmax θ i = 1 - inst.softmax θ inst.arm0 := by
            have := inst.sum_softmax θ
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ inst.arm0)] at this; linarith
          rw [hsum_er]; ring
        · simp [hj]
      simp_rw [hcol]; rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ inst.arm0)]
    rw [hA, hB]; ring
  · rw [if_neg hle]
    have hnotmem : Preorder.frestrictLe t ω ∉ τ.lePrefix t := fun h => hle ((τ.le_iff t ω).mpr h)
    have hzero : ∀ z, f (snocIic (Preorder.frestrictLe t ω) z) = 0 := fun z => by
      dsimp only [f]; rw [hpre z]; simp [hnotmem]
    simp [hzero]

open Classical in
lemma integral_origStep_stepDelta_arm0 (θ : Fin inst.K → ℝ) :
    inst.s * inst.DeltaMin * (2 * inst.softmax θ inst.arm0 * (1 - inst.softmax θ inst.arm0)) ≤
      ∫ z, (if inst.ValidStep z then inst.stepDelta z inst.arm0 else 0)
        ∂(inst.origStepKernel θ) := by
  have hmeas_g : Measurable (fun z : Step inst.K =>
      if inst.ValidStep z then inst.stepDelta z inst.arm0 else 0) :=
    Measurable.ite inst.measurableSet_validStep (inst.measurable_stepDelta inst.arm0) measurable_const
  have hint_g : ∀ i j : Fin inst.K,
      Integrable (fun p : ℝ × ℝ =>
        if inst.ValidStep ((i, j), p) then inst.stepDelta ((i, j), p) inst.arm0 else 0)
        ((inst.ν i).prod (inst.ν j)) := by
    intro i j
    refine Integrable.of_bound
      (hmeas_g.comp measurable_prodMk_left).aestronglyMeasurable inst.B
      (Eventually.of_forall fun p => by
        split_ifs with hv
        · rw [Real.norm_eq_abs]; exact inst.abs_stepDelta_le hv inst.arm0
        · simp [inst.B_pos.le])
  rw [origStepKernel, inst.weightedStepKernel_apply,
      inst.integral_weightedStepMeasure _ _
        (fun θ i j => mul_nonneg (inst.softmax_nonneg θ i) (inst.softmax_nonneg θ j))
        (fun _ _ => inferInstance) θ hmeas_g hint_g]
  have heval : ∀ i j : Fin inst.K,
      ∫ p : ℝ × ℝ,
        (if inst.ValidStep ((i, j), p) then inst.stepDelta ((i, j), p) inst.arm0 else 0)
        ∂((inst.ν i).prod (inst.ν j)) =
      if i = j then 0
      else if i = inst.arm0 then inst.s * (inst.armMean inst.arm0 - inst.armMean j)
      else if j = inst.arm0 then inst.s * (inst.armMean inst.arm0 - inst.armMean i)
      else 0 := by
    intro i j
    have hae := inst.ae_prod_mem_Icc i j
    have hcongr : ∫ p : ℝ × ℝ,
        (if inst.ValidStep ((i, j), p) then inst.stepDelta ((i, j), p) inst.arm0 else 0)
        ∂((inst.ν i).prod (inst.ν j)) =
        ∫ p : ℝ × ℝ, inst.stepDelta ((i, j), p) inst.arm0 ∂((inst.ν i).prod (inst.ν j)) := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with p hp
      rw [if_pos (show inst.ValidStep ((i, j), p) from hp)]
    rw [hcongr]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      have hz : ∀ p : ℝ × ℝ, inst.stepDelta ((j, j), p) inst.arm0 = 0 :=
        fun p => inst.stepDelta_diag (z := ((j, j), p)) rfl inst.arm0
      simp [hz]
    · simp only [hij, ↓reduceIte]
      by_cases hi : i = inst.arm0
      · subst hi
        simp only [↓reduceIte]
        have hfun : (fun p : ℝ × ℝ => inst.stepDelta ((inst.arm0, j), p) inst.arm0) =
            fun p => inst.s * (p.1 - p.2) := by
          funext p; unfold stepDelta; simp [hij]
        rw [hfun, integral_const_mul, integral_sub
              (inst.integrable_fst_prod inst.arm0 j) (inst.integrable_snd_prod inst.arm0 j)]
        have hfst : ∫ p : ℝ × ℝ, p.1 ∂((inst.ν inst.arm0).prod (inst.ν j)) = inst.armMean inst.arm0 := by
          rw [integral_prod _ (inst.integrable_fst_prod inst.arm0 j)]
          simp [armMean]
        have hsnd : ∫ p : ℝ × ℝ, p.2 ∂((inst.ν inst.arm0).prod (inst.ν j)) = inst.armMean j := by
          rw [integral_prod _ (inst.integrable_snd_prod inst.arm0 j)]
          simp [armMean]
        rw [hfst, hsnd]
      · simp only [hi, ↓reduceIte]
        by_cases hj : j = inst.arm0
        · subst hj
          simp only [↓reduceIte]
          have hfun : (fun p : ℝ × ℝ => inst.stepDelta ((i, inst.arm0), p) inst.arm0) =
              fun p => inst.s * (p.2 - p.1) := by
            funext p; unfold stepDelta; simp [Ne.symm hi]; ring
          rw [hfun, integral_const_mul, integral_sub
                (inst.integrable_snd_prod i inst.arm0) (inst.integrable_fst_prod i inst.arm0)]
          have hfst : ∫ p : ℝ × ℝ, p.1 ∂((inst.ν i).prod (inst.ν inst.arm0)) = inst.armMean i := by
            rw [integral_prod _ (inst.integrable_fst_prod i inst.arm0)]
            simp [armMean]
          have hsnd : ∫ p : ℝ × ℝ, p.2 ∂((inst.ν i).prod (inst.ν inst.arm0)) = inst.armMean inst.arm0 := by
            rw [integral_prod _ (inst.integrable_snd_prod i inst.arm0)]
            simp [armMean]
          rw [hfst, hsnd]
        · simp only [hj, ↓reduceIte]
          have hz : ∀ p : ℝ × ℝ, inst.stepDelta ((i, j), p) inst.arm0 = 0 :=
            fun p => inst.stepDelta_of_ne (Ne.symm hi) (Ne.symm hj)
          simp [hz]
  simp_rw [heval]
  have hge_term : ∀ i j : Fin inst.K,
      (if i = inst.arm0 ∧ j ≠ inst.arm0 then
        inst.s * inst.DeltaMin * (inst.softmax θ i * inst.softmax θ j)
      else 0) +
      (if i ≠ inst.arm0 ∧ j = inst.arm0 then
        inst.s * inst.DeltaMin * (inst.softmax θ i * inst.softmax θ j)
      else 0) ≤
      inst.softmax θ i * inst.softmax θ j *
        (if i = j then 0
        else if i = inst.arm0 then inst.s * (inst.armMean inst.arm0 - inst.armMean j)
        else if j = inst.arm0 then inst.s * (inst.armMean inst.arm0 - inst.armMean i)
        else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hi : i = inst.arm0
      · subst hi
        have hjne : j ≠ inst.arm0 := Ne.symm hij
        rw [if_pos ⟨rfl, hjne⟩, if_neg (by simp), add_zero, if_neg hij, if_pos rfl]
        have hgap : inst.DeltaMin ≤ inst.armMean inst.arm0 - inst.armMean j :=
          inst.DeltaMin_le (inst.arm0_lt_of_ne hjne)
        have hnn : 0 ≤ inst.s * (inst.softmax θ inst.arm0 * inst.softmax θ j) :=
          mul_nonneg inst.s_pos.le (mul_nonneg (inst.softmax_nonneg θ _) (inst.softmax_nonneg θ _))
        nlinarith
      · by_cases hj : j = inst.arm0
        · subst hj
          rw [if_neg (by simp [hi]), if_pos ⟨hi, rfl⟩, zero_add, if_neg hij, if_neg hi, if_pos rfl]
          have hgap : inst.DeltaMin ≤ inst.armMean inst.arm0 - inst.armMean i :=
            inst.DeltaMin_le (inst.arm0_lt_of_ne hi)
          have hnn : 0 ≤ inst.s * (inst.softmax θ i * inst.softmax θ inst.arm0) :=
            mul_nonneg inst.s_pos.le (mul_nonneg (inst.softmax_nonneg θ _) (inst.softmax_nonneg θ _))
          nlinarith
        · simp [hij, hi, hj]
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hge_term i j
  refine le_trans ?_ hsum_le
  simp_rw [Finset.sum_add_distrib]
  have hA : ∑ i : Fin inst.K, ∑ j : Fin inst.K,
      (if i = inst.arm0 ∧ j ≠ inst.arm0 then
        inst.s * inst.DeltaMin * (inst.softmax θ i * inst.softmax θ j) else 0) =
      inst.s * inst.DeltaMin * (inst.softmax θ inst.arm0 * (1 - inst.softmax θ inst.arm0)) := by
    have hrow : ∀ i : Fin inst.K,
        ∑ j : Fin inst.K,
          (if i = inst.arm0 ∧ j ≠ inst.arm0 then
            inst.s * inst.DeltaMin * (inst.softmax θ i * inst.softmax θ j) else 0) =
        if i = inst.arm0 then
          inst.s * inst.DeltaMin * (inst.softmax θ inst.arm0 * (1 - inst.softmax θ inst.arm0))
        else 0 := by
      intro i
      by_cases hi : i = inst.arm0
      · subst hi; simp only [true_and, ↓reduceIte]
        have hsub : ∑ j : Fin inst.K,
              (if j ≠ inst.arm0 then inst.s * inst.DeltaMin * (inst.softmax θ inst.arm0 * inst.softmax θ j) else 0) =
            ∑ j ∈ Finset.univ.erase inst.arm0,
              inst.s * inst.DeltaMin * (inst.softmax θ inst.arm0 * inst.softmax θ j) := by
          rw [← Finset.sum_filter]; congr 1; ext j; simp [Finset.mem_erase]
        rw [hsub, ← Finset.mul_sum, ← Finset.mul_sum]
        have hsum_er : ∑ j ∈ Finset.univ.erase inst.arm0, inst.softmax θ j = 1 - inst.softmax θ inst.arm0 := by
          have := inst.sum_softmax θ
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ inst.arm0)] at this; linarith
        rw [hsum_er]
      · simp [hi]
    simp_rw [hrow]; rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ inst.arm0)]
  have hB : ∑ i : Fin inst.K, ∑ j : Fin inst.K,
      (if i ≠ inst.arm0 ∧ j = inst.arm0 then
        inst.s * inst.DeltaMin * (inst.softmax θ i * inst.softmax θ j) else 0) =
      inst.s * inst.DeltaMin * (inst.softmax θ inst.arm0 * (1 - inst.softmax θ inst.arm0)) := by
    rw [Finset.sum_comm]
    have hcol : ∀ j : Fin inst.K,
        ∑ i : Fin inst.K,
          (if i ≠ inst.arm0 ∧ j = inst.arm0 then
            inst.s * inst.DeltaMin * (inst.softmax θ i * inst.softmax θ j) else 0) =
        if j = inst.arm0 then
          inst.s * inst.DeltaMin * (inst.softmax θ inst.arm0 * (1 - inst.softmax θ inst.arm0))
        else 0 := by
      intro j
      by_cases hj : j = inst.arm0
      · subst hj; simp only [and_true, ↓reduceIte]
        have hsub : ∑ i : Fin inst.K,
              (if i ≠ inst.arm0 then inst.s * inst.DeltaMin * (inst.softmax θ i * inst.softmax θ inst.arm0) else 0) =
            ∑ i ∈ Finset.univ.erase inst.arm0,
              inst.s * inst.DeltaMin * (inst.softmax θ i * inst.softmax θ inst.arm0) := by
          rw [← Finset.sum_filter]; congr 1; ext i; simp [Finset.mem_erase]
        rw [hsub, ← Finset.mul_sum, ← Finset.sum_mul]
        have hsum_er : ∑ i ∈ Finset.univ.erase inst.arm0, inst.softmax θ i = 1 - inst.softmax θ inst.arm0 := by
          have := inst.sum_softmax θ
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ inst.arm0)] at this; linarith
        rw [hsum_er]; ring
      · simp [hj]
    simp_rw [hcol]; rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ inst.arm0)]
  rw [hA, hB]; linarith

open Classical in
lemma arm0_activity_le_diff {T : ℕ} (τ : AdaptedStop inst.K T) :
    inst.s * inst.DeltaMin * inst.arm0ActivitySum τ ≤
      ∫ ω in {ω | τ.toFun ω < T},
        (inst.trajTheta 0 ω T inst.arm0 - inst.trajTheta 0 ω (τ.toFun ω) inst.arm0)
        ∂(inst.origMeasure 0) := by
  unfold arm0ActivitySum
  rw [Finset.mul_sum]
  have hterm_le : ∀ t ∈ Finset.range T,
      inst.s * inst.DeltaMin *
        (∫ ω, (if τ.toFun ω ≤ t then
            2 * inst.softmax (inst.trajTheta 0 ω t) inst.arm0 *
              (1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0)
          else 0) ∂(inst.origMeasure 0)) ≤
      ∫ ω, (if τ.toFun ω ≤ t then
          (if inst.ValidStep (ω (t + 1)) then inst.stepDelta (ω (t + 1)) inst.arm0 else 0)
        else 0) ∂(inst.origMeasure 0) := by
    intro t _
    let f : (Π _ : Finset.Iic (t + 1), Step inst.K) → ℝ := fun h =>
      letI := Classical.propDecidable
      if prefixRestrict (Nat.le_succ t) h ∈ τ.lePrefix t then
        if inst.ValidStep (h ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩) then
          inst.stepDelta (h ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩) inst.arm0
        else 0
      else 0
    have hf_meas : Measurable f := by
      refine Measurable.ite
        ((τ.measurableSet_lePrefix t).preimage (measurable_prefixRestrict (Nat.le_succ t))) ?_
        measurable_const
      exact Measurable.ite
        (inst.measurableSet_validStep.preimage (measurable_pi_apply _))
        ((inst.measurable_stepDelta inst.arm0).comp (measurable_pi_apply _)) measurable_const
    have hf_eq : (fun ω : ℕ → Step inst.K =>
        if τ.toFun ω ≤ t then
          if inst.ValidStep (ω (t + 1)) then inst.stepDelta (ω (t + 1)) inst.arm0 else 0
        else 0) = fun ω => f (Preorder.frestrictLe (t + 1) ω) := by
      funext ω; dsimp only [f]
      have hpre : prefixRestrict (Nat.le_succ t) (Preorder.frestrictLe (t + 1) ω) =
          Preorder.frestrictLe t ω := rfl
      rw [hpre, ← τ.le_iff t ω]
      simp only [Preorder.frestrictLe_apply]
    have hf_int : Integrable (fun ω => f (Preorder.frestrictLe (t + 1) ω)) (inst.origMeasure 0) :=
      Integrable.of_bound
        (hf_meas.comp (Preorder.measurable_frestrictLe (t + 1))).aestronglyMeasurable inst.B
        (Eventually.of_forall fun ω => by
          have hω := congrFun hf_eq ω
          rw [← hω]
          by_cases h1 : τ.toFun ω ≤ t
          · rw [if_pos h1]
            by_cases hv : inst.ValidStep (ω (t + 1))
            · rw [if_pos hv, Real.norm_eq_abs]; exact inst.abs_stepDelta_le hv inst.arm0
            · rw [if_neg hv]; simp [inst.B_pos.le]
          · rw [if_neg h1]; simp [inst.B_pos.le])
    rw [hf_eq, origMeasure, inst.mc_integral_succ inst.origStepKernel 0 t hf_meas hf_int,
        ← integral_const_mul]
    have hint_lhs : Integrable (fun ω : ℕ → Step inst.K =>
        inst.s * inst.DeltaMin *
          (if τ.toFun ω ≤ t then
            2 * inst.softmax (inst.trajTheta 0 ω t) inst.arm0 *
              (1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0)
          else 0)) (inst.origMeasure 0) := by
      refine Integrable.of_bound
        (measurable_const.mul (Measurable.ite (τ.measurableSet_le t)
          ((measurable_const.mul ((inst.measurable_softmax inst.arm0).comp
            (inst.measurable_trajTheta 0 t))).mul
            (measurable_const.sub ((inst.measurable_softmax inst.arm0).comp
              (inst.measurable_trajTheta 0 t)))) measurable_const)).aestronglyMeasurable
        (inst.s * inst.DeltaMin * 2)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]
          have hpos : 0 ≤ inst.s * inst.DeltaMin := mul_nonneg inst.s_pos.le inst.DeltaMin_pos.le
          split_ifs
          · have hs0 := inst.softmax_nonneg (inst.trajTheta 0 ω t) inst.arm0
            have hs1 := inst.softmax_le_one (inst.trajTheta 0 ω t) inst.arm0
            have hprod_nn : 0 ≤ 2 * inst.softmax (inst.trajTheta 0 ω t) inst.arm0 *
                (1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0) := by nlinarith
            have hprod_le : 2 * inst.softmax (inst.trajTheta 0 ω t) inst.arm0 *
                (1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0) ≤ 2 := by nlinarith
            rw [abs_of_nonneg (mul_nonneg hpos hprod_nn)]
            exact mul_le_mul_of_nonneg_left hprod_le hpos
          · rw [mul_zero, abs_zero]; positivity)
    have hint_rhs : Integrable (fun ω : ℕ → Step inst.K =>
        ∫ z, f (snocIic (Preorder.frestrictLe t ω) z)
          ∂(inst.origStepKernel (inst.trajTheta 0 ω t))) (inst.origMeasure 0) := by
      have hm_rhs : StronglyMeasurable (fun ω : ℕ → Step inst.K =>
          ∫ z, f (snocIic (Preorder.frestrictLe t ω) z)
            ∂(inst.origStepKernel (inst.trajTheta 0 ω t))) := by
        have hm_unc : StronglyMeasurable (Function.uncurry
            (fun (h : Π _ : Finset.Iic t, Step inst.K) (z : Step inst.K) => f (snocIic h z))) :=
          (hf_meas.comp measurable_snocIic).stronglyMeasurable
        have hm_h := hm_unc.integral_kernel_prod_right
          (κ := inst.trajKernel inst.origStepKernel 0 t)
        have hcomp : StronglyMeasurable (fun ω : ℕ → Step inst.K =>
            ∫ z, f (snocIic (Preorder.frestrictLe t ω) z)
              ∂(inst.trajKernel inst.origStepKernel 0 t (Preorder.frestrictLe t ω))) :=
          hm_h.comp_measurable
            (Preorder.measurable_frestrictLe (X := fun _ : ℕ => Step inst.K) t)
        have hfun : (fun ω : ℕ → Step inst.K =>
            ∫ z, f (snocIic (Preorder.frestrictLe t ω) z)
              ∂(inst.trajKernel inst.origStepKernel 0 t (Preorder.frestrictLe t ω))) =
            (fun ω => ∫ z, f (snocIic (Preorder.frestrictLe t ω) z)
              ∂(inst.origStepKernel (inst.trajTheta 0 ω t))) := by
          funext ω; simp [trajKernel, Kernel.comap_apply, inst.prefixTheta_frestrictLe]
        rwa [hfun] at hcomp
      refine Integrable.of_bound hm_rhs.aestronglyMeasurable inst.B
        (Eventually.of_forall fun ω => ?_)
      have hbound_z : ∀ z, ‖f (snocIic (Preorder.frestrictLe t ω) z)‖ ≤ inst.B := fun z => by
        dsimp only [f]
        have hnot : ¬ (t + 1 ≤ t) := by omega
        simp only [snocIic, hnot, ↓reduceDIte]
        by_cases h1 : prefixRestrict (Nat.le_succ t) (snocIic (Preorder.frestrictLe t ω) z) ∈ τ.lePrefix t
        · rw [if_pos h1]
          by_cases hv : inst.ValidStep z
          · rw [if_pos hv, Real.norm_eq_abs]; exact inst.abs_stepDelta_le hv inst.arm0
          · rw [if_neg hv]; simp [inst.B_pos.le]
        · rw [if_neg h1]; simp [inst.B_pos.le]
      calc ‖∫ z, f (snocIic (Preorder.frestrictLe t ω) z)
              ∂(inst.origStepKernel (inst.trajTheta 0 ω t))‖
          ≤ ∫ z, ‖f (snocIic (Preorder.frestrictLe t ω) z)‖
              ∂(inst.origStepKernel (inst.trajTheta 0 ω t)) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _z, inst.B ∂(inst.origStepKernel (inst.trajTheta 0 ω t)) := by
            refine integral_mono ?_ (integrable_const inst.B) hbound_z
            exact Integrable.of_bound
              (hf_meas.comp (measurable_snocIic_right _)).norm.aestronglyMeasurable inst.B
              (Eventually.of_forall fun z => by simpa using hbound_z z)
        _ = inst.B := by simp
    refine integral_mono hint_lhs hint_rhs fun ω => ?_
    have hpre : ∀ z, prefixRestrict (Nat.le_succ t) (snocIic (Preorder.frestrictLe t ω) z) =
        Preorder.frestrictLe t ω := by
      intro z; funext i; simp [prefixRestrict, Preorder.frestrictLe₂, snocIic, Finset.mem_Iic.mp i.2]
    have hnot : ¬ (t + 1 ≤ t) := by omega
    by_cases hle : τ.toFun ω ≤ t
    · rw [if_pos hle]
      have hmem : Preorder.frestrictLe t ω ∈ τ.lePrefix t := (τ.le_iff t ω).mp hle
      have hinner : (fun z => f (snocIic (Preorder.frestrictLe t ω) z)) =
          fun z => if inst.ValidStep z then inst.stepDelta z inst.arm0 else 0 := by
        funext z; dsimp only [f]; rw [hpre z]; simp [hmem, snocIic, hnot]
      rw [hinner]
      exact inst.integral_origStep_stepDelta_arm0 (inst.trajTheta 0 ω t)
    · rw [if_neg hle, mul_zero]
      have hnotmem : Preorder.frestrictLe t ω ∉ τ.lePrefix t := fun h => hle ((τ.le_iff t ω).mpr h)
      have hzero : ∀ z, f (snocIic (Preorder.frestrictLe t ω) z) = 0 := fun z => by
        dsimp only [f]; rw [hpre z]; simp [hnotmem]
      simp [hzero]
  have hsum_le := Finset.sum_le_sum hterm_le
  have hint_t : ∀ t ∈ Finset.range T,
      Integrable (fun ω : ℕ → Step inst.K =>
        if τ.toFun ω ≤ t then
          if inst.ValidStep (ω (t + 1)) then inst.stepDelta (ω (t + 1)) inst.arm0 else 0
        else 0) (inst.origMeasure 0) := by
    intro t _
    exact Integrable.of_bound
      (Measurable.ite (τ.measurableSet_le t)
        (Measurable.ite (inst.measurableSet_validStep.preimage (measurable_pi_apply (t + 1)))
          ((inst.measurable_stepDelta inst.arm0).comp (measurable_pi_apply (t + 1)))
          measurable_const) measurable_const).aestronglyMeasurable inst.B
      (Eventually.of_forall fun ω => by
        by_cases h1 : τ.toFun ω ≤ t
        · rw [if_pos h1]
          by_cases hv : inst.ValidStep (ω (t + 1))
          · rw [if_pos hv, Real.norm_eq_abs]; exact inst.abs_stepDelta_le hv inst.arm0
          · rw [if_neg hv]; simp [inst.B_pos.le]
        · rw [if_neg h1]; simp [inst.B_pos.le])
  rw [← integral_finset_sum _ hint_t] at hsum_le
  refine le_trans hsum_le (le_of_eq ?_)
  rw [← integral_indicator (τ.measurableSet_lt T)]
  refine integral_congr_ae ?_
  filter_upwards [inst.orig_ae_validTraj 0] with ω hω
  have hv : ∀ t ∈ Finset.range T,
      (if τ.toFun ω ≤ t then
        if inst.ValidStep (ω (t + 1)) then inst.stepDelta (ω (t + 1)) inst.arm0 else 0
      else 0) = if τ.toFun ω ≤ t then inst.stepDelta (ω (t + 1)) inst.arm0 else 0 :=
    fun t _ => by rw [if_pos (hω (t + 1))]
  rw [Finset.sum_congr rfl hv]
  have htelesc : ∑ t ∈ Finset.range T,
      (if τ.toFun ω ≤ t then inst.stepDelta (ω (t + 1)) inst.arm0 else 0) =
      inst.trajTheta 0 ω T inst.arm0 - inst.trajTheta 0 ω (τ.toFun ω) inst.arm0 := by
    rw [inst.trajTheta_eq_sum, inst.trajTheta_eq_sum, Pi.zero_apply, zero_add, zero_add]
    have hsplit : ∑ r ∈ Finset.range T, inst.stepDelta (ω (r + 1)) inst.arm0 =
        (∑ r ∈ Finset.range (τ.toFun ω), inst.stepDelta (ω (r + 1)) inst.arm0) +
        (∑ r ∈ Finset.range T,
          if τ.toFun ω ≤ r then inst.stepDelta (ω (r + 1)) inst.arm0 else 0) := by
      have h1 : ∑ r ∈ Finset.range T, inst.stepDelta (ω (r + 1)) inst.arm0 =
          (∑ r ∈ Finset.range T,
            if r < τ.toFun ω then inst.stepDelta (ω (r + 1)) inst.arm0 else 0) +
          (∑ r ∈ Finset.range T,
            if τ.toFun ω ≤ r then inst.stepDelta (ω (r + 1)) inst.arm0 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : r < τ.toFun ω
        · have hnot : ¬ τ.toFun ω ≤ r := by omega
          simp [hr, hnot]
        · have hle : τ.toFun ω ≤ r := by omega
          simp [hr, hle]
      rw [h1]; congr 1
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range T).filter (fun r => r < τ.toFun ω) =
          Finset.range (τ.toFun ω) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range]
        have := τ.le_bound ω
        omega
      rw [hfilt]
    linarith
  rw [htelesc]
  by_cases hlt : τ.toFun ω < T
  · rw [Set.indicator_of_mem (show ω ∈ {ω | τ.toFun ω < T} from hlt)]
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | τ.toFun ω < T} from hlt)]
    have heq : τ.toFun ω = T := le_antisymm (τ.le_bound ω) (by omega)
    rw [heq, sub_self]

-- Lemma 2.3: Arm-0 Activity Bound
theorem arm0_activity_bound {T : ℕ} (τ : AdaptedStop inst.K T)
    (hq : 0 < (inst.origMeasure 0 {ω | τ.toFun ω < T}).toReal) :
    inst.arm0ActivitySum τ ≤
      ((inst.K : ℝ) / (inst.s * inst.DeltaMin)) *
        (inst.origMeasure 0 {ω | τ.toFun ω < T}).toReal *
        Real.log ((1 + inst.C0 * (T : ℝ)) /
          (inst.origMeasure 0 {ω | τ.toFun ω < T}).toReal) := by
  set A : Set (ℕ → Step inst.K) := {ω | τ.toFun ω < T}
  have hA : MeasurableSet A := τ.measurableSet_lt T
  set q : ℝ := (inst.origMeasure 0 A).toReal
  have hdiff := inst.arm0_activity_le_diff τ
  -- Rewrite θ_T(arm0) - θ_τ(arm0) = ∑_{a ≠ arm0} (-θ_T(a)) + (-θ_τ(arm0))
  have hrew : ∀ ω : ℕ → Step inst.K,
      inst.trajTheta 0 ω T inst.arm0 - inst.trajTheta 0 ω (τ.toFun ω) inst.arm0 =
      (∑ a ∈ Finset.univ.erase inst.arm0, (-inst.trajTheta 0 ω T a)) +
        (-inst.trajTheta 0 ω (τ.toFun ω) inst.arm0) := by
    intro ω
    have hsum0 := inst.sum_trajTheta (θ₀ := 0) (by simp) ω T
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ inst.arm0)] at hsum0
    have hθ0 : inst.trajTheta 0 ω T inst.arm0 =
        ∑ a ∈ Finset.univ.erase inst.arm0, (-inst.trajTheta 0 ω T a) := by
      rw [Finset.sum_neg_distrib]; linarith
    linarith
  let hconstT : AdaptedStop inst.K T := AdaptedStop.const inst.K T T le_rfl
  have hint_T : ∀ a : Fin inst.K,
      Integrable (fun ω => -inst.trajTheta 0 ω T a) (inst.origMeasure 0) :=
    fun a => inst.integrable_neg_trajTheta_stopped hconstT a
  have hint_τ : Integrable (fun ω => -inst.trajTheta 0 ω (τ.toFun ω) inst.arm0)
      (inst.origMeasure 0) :=
    inst.integrable_neg_trajTheta_stopped τ inst.arm0
  have hint_sum : ∫ ω in A,
      (inst.trajTheta 0 ω T inst.arm0 - inst.trajTheta 0 ω (τ.toFun ω) inst.arm0)
        ∂(inst.origMeasure 0) =
      (∑ a ∈ Finset.univ.erase inst.arm0,
        ∫ ω in A, (-inst.trajTheta 0 ω T a) ∂(inst.origMeasure 0)) +
      ∫ ω in A, (-inst.trajTheta 0 ω (τ.toFun ω) inst.arm0) ∂(inst.origMeasure 0) := by
    simp_rw [hrew]
    rw [integral_add (integrable_finset_sum _ fun a _ => (hint_T a).integrableOn)
          hint_τ.integrableOn,
        integral_finset_sum _ fun a _ => (hint_T a).integrableOn]
  have hbound_each : ∀ a ∈ Finset.univ.erase inst.arm0,
      ∫ ω in A, (-inst.trajTheta 0 ω T a) ∂(inst.origMeasure 0) ≤
        q * Real.log ((1 + inst.C0 * (T : ℝ)) / q) := by
    intro a _
    have hv := variational_entropy_bound (hint_T a)
      (inst.integrable_exp_neg_stopped hconstT a) hA hq
    have hm := inst.am_gm_exp_moment_bound hconstT a
    have hM_pos : 0 < ∫ ω, Real.exp (-inst.trajTheta 0 ω T a) ∂(inst.origMeasure 0) := by
      exact integral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun ω => (Real.exp_pos _).le)
        (inst.integrable_exp_neg_stopped hconstT a) |>.mpr (by
          have : Function.support (fun ω => Real.exp (-inst.trajTheta 0 ω (hconstT.toFun ω) a)) = Set.univ :=
            Set.eq_univ_of_forall fun ω => (Real.exp_pos _).ne'
          rw [this, measure_univ]; exact zero_lt_one)
    refine le_trans hv (mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos hM_pos hq) (div_le_div_of_nonneg_right hm hq.le)) hq.le)
  have hbound_τ :
      ∫ ω in A, (-inst.trajTheta 0 ω (τ.toFun ω) inst.arm0) ∂(inst.origMeasure 0) ≤
        q * Real.log ((1 + inst.C0 * (T : ℝ)) / q) := by
    have hv := variational_entropy_bound hint_τ
      (inst.integrable_exp_neg_stopped τ inst.arm0) hA hq
    have hm := inst.am_gm_exp_moment_bound τ inst.arm0
    have hM_pos : 0 < ∫ ω, Real.exp (-inst.trajTheta 0 ω (τ.toFun ω) inst.arm0)
        ∂(inst.origMeasure 0) := by
      exact integral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun ω => (Real.exp_pos _).le)
        (inst.integrable_exp_neg_stopped τ inst.arm0) |>.mpr (by
          have : Function.support (fun ω => Real.exp (-inst.trajTheta 0 ω (τ.toFun ω) inst.arm0)) =
              Set.univ :=
            Set.eq_univ_of_forall fun ω => (Real.exp_pos _).ne'
          rw [this, measure_univ]; exact zero_lt_one)
    refine le_trans hv (mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos hM_pos hq) (div_le_div_of_nonneg_right hm hq.le)) hq.le)
  have hsum_K :
      ∫ ω in A,
        (inst.trajTheta 0 ω T inst.arm0 - inst.trajTheta 0 ω (τ.toFun ω) inst.arm0)
        ∂(inst.origMeasure 0) ≤
      (inst.K : ℝ) * (q * Real.log ((1 + inst.C0 * (T : ℝ)) / q)) := by
    rw [hint_sum]
    have h1 := Finset.sum_le_sum hbound_each
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ inst.arm0),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hK1 : ((inst.K - 1 : ℕ) : ℝ) + 1 = (inst.K : ℝ) := by
      have := inst.hK
      rw [Nat.cast_sub (by omega : 1 ≤ inst.K), Nat.cast_one]; ring
    have hmulK : ((inst.K - 1 : ℕ) : ℝ) * (q * Real.log ((1 + inst.C0 * (T : ℝ)) / q)) +
        q * Real.log ((1 + inst.C0 * (T : ℝ)) / q) =
        (inst.K : ℝ) * (q * Real.log ((1 + inst.C0 * (T : ℝ)) / q)) := by
      rw [← hK1]; ring
    linarith
  have hsD_pos : 0 < inst.s * inst.DeltaMin := mul_pos inst.s_pos inst.DeltaMin_pos
  have hfinal := le_trans hdiff hsum_K
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hsD_pos]
  linarith

lemma arm0_activity_eq_zero_of_q_zero {T : ℕ} (τ : AdaptedStop inst.K T)
    (hq : (inst.origMeasure 0 {ω | τ.toFun ω < T}).toReal = 0) :
    inst.arm0ActivitySum τ = 0 := by
  have hmeas0 : inst.origMeasure 0 {ω | τ.toFun ω < T} = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hq |>.resolve_right (measure_ne_top (inst.origMeasure 0) _)
  unfold arm0ActivitySum
  refine Finset.sum_eq_zero fun t ht => ?_
  have htT : t < T := Finset.mem_range.mp ht
  have hae : ∀ᵐ ω ∂(inst.origMeasure 0), ¬ (τ.toFun ω ≤ t) := by
    have hae_not : ∀ᵐ ω ∂(inst.origMeasure 0), ¬ (τ.toFun ω < T) := by
      rw [ae_iff]; simpa using hmeas0
    filter_upwards [hae_not] with ω hω
    omega
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with ω hω
  simp [hω]

-- Section 2.4: Regret-to-Ruin Reduction (Proposition 2.4)

private lemma q_log_div_mono {E q₁ q₂ : ℝ} (hE : Real.exp 1 ≤ E)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hq₂ : q₂ ≤ 1) :
    q₁ * Real.log (E / q₁) ≤ q₂ * Real.log (E / q₂) := by
  have hq₂_pos : 0 < q₂ := lt_of_lt_of_le hq₁ hq₁₂
  have hE_pos : 0 < E := lt_of_lt_of_le (Real.exp_pos 1) hE
  -- Elementary proof without derivatives:
  -- q₂ log(E/q₂) - q₁ log(E/q₁) = (q₂ - q₁) log(E/q₂) + q₁ log(q₁/q₂)
  -- Since log(q₂/q₁) ≤ q₂/q₁ - 1 (from add_one_le_exp), q₁ log(q₁/q₂) ≥ -(q₂ - q₁),
  -- while log(E/q₂) ≥ log(e / 1) = 1!
  have hlog_ge : 1 ≤ Real.log (E / q₂) := by
    rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) ?_
    exact (le_div_iff₀ hq₂_pos).mpr (by nlinarith)
  have hlog_ratio : Real.log (q₂ / q₁) ≤ q₂ / q₁ - 1 := by
    have h1 := Real.add_one_le_exp (Real.log (q₂ / q₁))
    rw [Real.exp_log (div_pos hq₂_pos hq₁)] at h1
    linarith
  have hlog_q1_q2 : q₁ * Real.log (q₁ / q₂) ≥ -(q₂ - q₁) := by
    have hinv : Real.log (q₁ / q₂) = -Real.log (q₂ / q₁) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]
    have hmul : q₁ * Real.log (q₂ / q₁) ≤ q₁ * (q₂ / q₁ - 1) :=
      mul_le_mul_of_nonneg_left hlog_ratio hq₁.le
    have hrhs : q₁ * (q₂ / q₁ - 1) = q₂ - q₁ := by field_simp [hq₁.ne']
    linarith
  have halg : q₂ * Real.log (E / q₂) - q₁ * Real.log (E / q₁) =
      (q₂ - q₁) * Real.log (E / q₂) + q₁ * Real.log (q₁ / q₂) := by
    have h1 : Real.log (E / q₁) = Real.log (E / q₂) - Real.log (q₁ / q₂) := by
      rw [Real.log_div hE_pos.ne' hq₁.ne', Real.log_div hE_pos.ne' hq₂_pos.ne',
          Real.log_div hq₁.ne' hq₂_pos.ne']; ring
    rw [h1]; ring
  have hge0 : 0 ≤ (q₂ - q₁) * Real.log (E / q₂) + q₁ * Real.log (q₁ / q₂) := by
    have h2 : q₂ - q₁ ≤ (q₂ - q₁) * Real.log (E / q₂) := by nlinarith
    linarith
  linarith

lemma softmax_arm0_ge_of_Dgap_le_zero {θ : Fin inst.K → ℝ} (hD : inst.Dgap θ ≤ 0) :
    1 / (inst.K : ℝ) ≤ inst.softmax θ inst.arm0 := by
  have hmax : ∀ a : Fin inst.K, θ a ≤ θ inst.arm0 := by
    intro a
    rcases eq_or_lt_of_le (Nat.zero_le a.1) with h0 | hpos
    · have ha : a = inst.arm0 := Fin.ext h0.symm; rw [ha]
    · have hle : θ a - θ inst.arm0 ≤ inst.Dgap θ := by
        unfold Dgap
        have hlt : inst.arm0 < a := Fin.lt_def.mpr hpos
        have hmem : a ∈ Finset.univ.filter (fun j : Fin inst.K => inst.arm0 < j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩
        linarith [Finset.le_sup' (f := θ) hmem]
      linarith
  unfold softmax
  have hZ_le : inst.softmaxZ θ ≤ (inst.K : ℝ) * Real.exp (θ inst.arm0) := by
    unfold softmaxZ
    calc ∑ a : Fin inst.K, Real.exp (θ a)
        ≤ ∑ _a : Fin inst.K, Real.exp (θ inst.arm0) :=
          Finset.sum_le_sum fun a _ => Real.exp_le_exp.mpr (hmax a)
      _ = (inst.K : ℝ) * Real.exp (θ inst.arm0) := by simp
  rw [div_le_div_iff₀ inst.K_cast_pos (inst.softmaxZ_pos θ)]
  linarith

lemma softmax_arm0_bounds_of_Dgap {θ : Fin inst.K → ℝ} {m : ℝ}
    (hlo : 0 ≤ inst.Dgap θ) (hhi : inst.Dgap θ ≤ m + 1) :
    1 / (2 : ℝ) ≤ 1 - inst.softmax θ inst.arm0 ∧
      (1 / (inst.K : ℝ)) * Real.exp (-(m + 1)) ≤ inst.softmax θ inst.arm0 := by
  set S := Finset.univ.filter (fun j : Fin inst.K => inst.arm0 < j)
  have hSne : S.Nonempty := ⟨inst.arm1, by simp [S, arm0, arm1]⟩
  obtain ⟨jstar, hjstar_mem, hjstar_eq⟩ := Finset.exists_mem_eq_sup' hSne θ
  have hjstar_ne : jstar ≠ inst.arm0 := by
    have := (Finset.mem_filter.mp hjstar_mem).2
    exact ne_of_gt this
  have hD_eq : inst.Dgap θ = θ jstar - θ inst.arm0 := by
    unfold Dgap; rw [← hjstar_eq]
  constructor
  · have hθ_ge : θ inst.arm0 ≤ θ jstar := by linarith
    have hsoft_le : inst.softmax θ inst.arm0 ≤ inst.softmax θ jstar := by
      unfold softmax
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hθ_ge) (inst.softmaxZ_pos θ).le
    have hsum2 : inst.softmax θ inst.arm0 + inst.softmax θ jstar ≤ 1 := by
      rw [← inst.sum_softmax θ]
      have hpair : ({inst.arm0, jstar} : Finset (Fin inst.K)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun a _ _ => inst.softmax_nonneg θ a)
      rwa [Finset.sum_pair (Ne.symm hjstar_ne)] at hle
    linarith
  · have hmax_all : ∀ a : Fin inst.K, θ a ≤ θ jstar := by
      intro a
      rcases eq_or_lt_of_le (Nat.zero_le a.1) with h0 | hpos
      · have ha : a = inst.arm0 := Fin.ext h0.symm; rw [ha]; linarith
      · have hlt : inst.arm0 < a := Fin.lt_def.mpr hpos
        have ha_mem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩
        rw [← hjstar_eq]; exact Finset.le_sup' (f := θ) ha_mem
    have hZ_le : inst.softmaxZ θ ≤ (inst.K : ℝ) * Real.exp (θ jstar) := by
      unfold softmaxZ
      calc ∑ a : Fin inst.K, Real.exp (θ a)
          ≤ ∑ _a : Fin inst.K, Real.exp (θ jstar) :=
            Finset.sum_le_sum fun a _ => Real.exp_le_exp.mpr (hmax_all a)
        _ = (inst.K : ℝ) * Real.exp (θ jstar) := by simp
    unfold softmax
    calc (1 / (inst.K : ℝ)) * Real.exp (-(m + 1))
        ≤ (1 / (inst.K : ℝ)) * Real.exp (-(θ jstar - θ inst.arm0)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          linarith
      _ = Real.exp (θ inst.arm0) / ((inst.K : ℝ) * Real.exp (θ jstar)) := by
          rw [neg_sub, Real.exp_sub]; field_simp [inst.K_cast_pos.ne', (Real.exp_pos _).ne']
      _ ≤ Real.exp (θ inst.arm0) / inst.softmaxZ θ :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (inst.softmaxZ_pos θ) hZ_le

-- Proposition 2.4 (Non-asymptotic + Asymptotic Regret-to-Ruin Reduction)

private lemma regret_decomp_le (T L : ℕ) :
    inst.regret T ≤
      2 * (∑ t ∈ Finset.range T,
        ∫ ω, (if inst.Dgap (inst.trajTheta 0 ω t) ≤ 0 then
          1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0 else 0) ∂(inst.origMeasure 0)) +
      2 * (∑ m ∈ Finset.range L, ∑ t ∈ Finset.range T,
        (inst.origMeasure 0 {ω | (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
          inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1}).toReal) +
      2 * (∑ t ∈ Finset.range T,
        (inst.origMeasure 0 {ω | (L : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t)}).toReal) := by
  rw [inst.regret_eq_sum_stateRegret]
  have hmeas_sr : Measurable inst.stateRegret := by
    unfold stateRegret
    exact Finset.measurable_sum _ fun a _ => measurable_const.mul (inst.measurable_softmax a)
  have hpt_t : ∀ t : ℕ,
      ∫ ω, inst.stateRegret (inst.trajTheta 0 ω t) ∂(inst.origMeasure 0) ≤
      2 * (∫ ω, (if inst.Dgap (inst.trajTheta 0 ω t) ≤ 0 then
          1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0 else 0) ∂(inst.origMeasure 0)) +
      2 * (∑ m ∈ Finset.range L,
        (inst.origMeasure 0 {ω | (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
          inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1}).toReal) +
      2 * (inst.origMeasure 0 {ω | (L : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t)}).toReal := by
    intro t
    have hmD : Measurable (fun ω : ℕ → Step inst.K => inst.Dgap (inst.trajTheta 0 ω t)) :=
      inst.measurable_Dgap.comp (inst.measurable_trajTheta 0 t)
    have hm0 : MeasurableSet {ω : ℕ → Step inst.K | inst.Dgap (inst.trajTheta 0 ω t) ≤ 0} :=
      measurableSet_le hmD measurable_const
    have hm_m : ∀ m : ℕ, MeasurableSet {ω : ℕ → Step inst.K |
        (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
        inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1} := fun m =>
      (measurableSet_le measurable_const hmD).inter (measurableSet_lt hmD measurable_const)
    have hmL : MeasurableSet {ω : ℕ → Step inst.K | (L : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t)} :=
      measurableSet_le measurable_const hmD
    have hpt : ∀ ω : ℕ → Step inst.K,
        inst.stateRegret (inst.trajTheta 0 ω t) ≤
        2 * (if inst.Dgap (inst.trajTheta 0 ω t) ≤ 0 then
            1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0 else 0) +
        2 * (∑ m ∈ Finset.range L,
          if (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
            inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1 then (1 : ℝ) else 0) +
        2 * (if (L : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) then (1 : ℝ) else 0) := by
      intro ω
      set d := inst.Dgap (inst.trajTheta 0 ω t)
      have hsr := inst.stateRegret_le (inst.trajTheta 0 ω t)
      have hsoft_nn := inst.softmax_nonneg (inst.trajTheta 0 ω t) inst.arm0
      by_cases hd0 : d ≤ 0
      · rw [if_pos hd0]
        have hnn1 : 0 ≤ ∑ m ∈ Finset.range L,
            if (m : ℝ) ≤ d ∧ d < (m : ℝ) + 1 then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun m _ => by split_ifs <;> norm_num
        have hnn2 : (0 : ℝ) ≤ if (L : ℝ) ≤ d then 1 else 0 := by split_ifs <;> norm_num
        linarith
      · push_neg at hd0
        rw [if_neg (not_le.mpr hd0)]
        by_cases hdL : (L : ℝ) ≤ d
        · rw [if_pos hdL]
          have hnn1 : 0 ≤ ∑ m ∈ Finset.range L,
              if (m : ℝ) ≤ d ∧ d < (m : ℝ) + 1 then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun m _ => by split_ifs <;> norm_num
          linarith
        · push_neg at hdL
          rw [if_neg (not_le.mpr hdL)]
          set m0 : ℕ := Nat.floor d
          have hm0_lt : m0 < L := by
            have h1 : (m0 : ℝ) ≤ d := Nat.floor_le hd0.le
            exact_mod_cast (lt_of_le_of_lt h1 hdL)
          have hm0_mem : m0 ∈ Finset.range L := Finset.mem_range.mpr hm0_lt
          have hm0_in : (m0 : ℝ) ≤ d ∧ d < (m0 : ℝ) + 1 :=
            ⟨Nat.floor_le hd0.le, Nat.lt_floor_add_one d⟩
          have hge1 : (1 : ℝ) ≤ ∑ m ∈ Finset.range L,
              if (m : ℝ) ≤ d ∧ d < (m : ℝ) + 1 then (1 : ℝ) else 0 := by
            have hsingle := Finset.single_le_sum
              (f := fun m : ℕ => if (m : ℝ) ≤ d ∧ d < (m : ℝ) + 1 then (1 : ℝ) else 0)
              (fun m _ => by dsimp only; split_ifs <;> norm_num) hm0_mem
            simpa [hm0_in] using hsingle
          linarith
    have hint_sr : Integrable (fun ω => inst.stateRegret (inst.trajTheta 0 ω t))
        (inst.origMeasure 0) :=
      Integrable.of_bound
        (hmeas_sr.comp (inst.measurable_trajTheta 0 t)).aestronglyMeasurable 2
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (inst.stateRegret_nonneg _)]
          linarith [inst.stateRegret_le (inst.trajTheta 0 ω t),
                    inst.softmax_nonneg (inst.trajTheta 0 ω t) inst.arm0])
    have hint1 : Integrable (fun ω => if inst.Dgap (inst.trajTheta 0 ω t) ≤ 0 then
        1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0 else 0) (inst.origMeasure 0) :=
      Integrable.of_bound
        (Measurable.ite hm0 (measurable_const.sub ((inst.measurable_softmax inst.arm0).comp
          (inst.measurable_trajTheta 0 t))) measurable_const).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => by
          split_ifs
          · rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [inst.softmax_le_one (inst.trajTheta 0 ω t) inst.arm0])]
            linarith [inst.softmax_nonneg (inst.trajTheta 0 ω t) inst.arm0]
          · simp)
    have hint2_m : ∀ m : ℕ, Integrable (fun ω =>
        if (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
          inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1 then (1 : ℝ) else 0)
        (inst.origMeasure 0) := fun m =>
      Integrable.of_bound (Measurable.ite (hm_m m) measurable_const measurable_const).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => by split_ifs <;> simp)
    have hint3 : Integrable (fun ω =>
        if (L : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) then (1 : ℝ) else 0)
        (inst.origMeasure 0) :=
      Integrable.of_bound (Measurable.ite hmL measurable_const measurable_const).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => by split_ifs <;> simp)
    have hint_2 : Integrable (fun ω =>
        ∑ m ∈ Finset.range L,
          if (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
            inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1 then (1 : ℝ) else 0)
        (inst.origMeasure 0) := integrable_finset_sum _ fun m _ => hint2_m m
    have hint_rhs : Integrable (fun ω =>
        (2 * (if inst.Dgap (inst.trajTheta 0 ω t) ≤ 0 then
            1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0 else 0) +
        2 * (∑ m ∈ Finset.range L,
          if (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
            inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1 then (1 : ℝ) else 0)) +
        2 * (if (L : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) then (1 : ℝ) else 0))
        (inst.origMeasure 0) :=
      ((hint1.const_mul 2).add (hint_2.const_mul 2)).add (hint3.const_mul 2)
    have hmono := integral_mono hint_sr hint_rhs hpt
    have hsplit_int :
        ∫ ω, ((2 * (if inst.Dgap (inst.trajTheta 0 ω t) ≤ 0 then
            1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0 else 0) +
        2 * (∑ m ∈ Finset.range L,
          if (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
            inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1 then (1 : ℝ) else 0)) +
        2 * (if (L : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) then (1 : ℝ) else 0))
          ∂(inst.origMeasure 0) =
        (2 * (∫ ω, (if inst.Dgap (inst.trajTheta 0 ω t) ≤ 0 then
            1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0 else 0) ∂(inst.origMeasure 0)) +
        2 * (∑ m ∈ Finset.range L,
          ∫ ω, (if (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
            inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1 then (1 : ℝ) else 0)
            ∂(inst.origMeasure 0))) +
        2 * (∫ ω, (if (L : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) then (1 : ℝ) else 0)
          ∂(inst.origMeasure 0)) := by
      have ha1 := integral_add ((hint1.const_mul 2).add (hint_2.const_mul 2)) (hint3.const_mul 2)
      have ha2 := integral_add (hint1.const_mul 2) (hint_2.const_mul 2)
      dsimp only [Pi.add_apply] at ha1 ha2
      rw [ha1, ha2, integral_const_mul, integral_const_mul, integral_const_mul,
          integral_finset_sum _ fun m _ => hint2_m m]
    rw [hsplit_int] at hmono
    have hind_toReal : ∀ (P : (ℕ → Step inst.K) → Prop) [DecidablePred P],
        MeasurableSet {ω | P ω} →
        ∫ ω, (if P ω then (1 : ℝ) else 0) ∂(inst.origMeasure 0) =
          (inst.origMeasure 0 {ω | P ω}).toReal := fun P _ hP => by
      have hrew : (fun ω => if P ω then (1 : ℝ) else 0) =
          {ω | P ω}.indicator (1 : (ℕ → Step inst.K) → ℝ) := by
        funext ω; by_cases h : P ω <;> simp [h]
      rw [hrew, integral_indicator_one hP]; rfl
    have hm_eq : ∀ m ∈ Finset.range L,
        ∫ ω, (if (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
          inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1 then (1 : ℝ) else 0)
          ∂(inst.origMeasure 0) =
        (inst.origMeasure 0 {ω | (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
          inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1}).toReal :=
      fun m _ => hind_toReal _ (hm_m m)
    have hL_eq := hind_toReal _ hmL
    rw [Finset.sum_congr rfl hm_eq, hL_eq] at hmono
    exact hmono
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) => hpt_t t
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [Finset.sum_comm (s := Finset.range T) (t := Finset.range L)] at hsum
  exact hsum

private lemma regret_term1_le {T : ℕ} (hT : 1 ≤ T) :
    2 * (∑ t ∈ Finset.range T,
      ∫ ω, (if inst.Dgap (inst.trajTheta 0 ω t) ≤ 0 then
        1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0 else 0) ∂(inst.origMeasure 0)) ≤
    ((inst.K : ℝ) ^ 2 / (inst.s * inst.DeltaMin)) * Real.log (1 + inst.C0 * (T : ℝ)) := by
  let τ0 : AdaptedStop inst.K T := AdaptedStop.const inst.K T 0 (Nat.zero_le T)
  have hle_act : ∑ t ∈ Finset.range T,
      ∫ ω, (if inst.Dgap (inst.trajTheta 0 ω t) ≤ 0 then
        1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0 else 0) ∂(inst.origMeasure 0) ≤
      ((inst.K : ℝ) / 2) * inst.arm0ActivitySum τ0 := by
    unfold arm0ActivitySum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← integral_const_mul]
    have hmD : Measurable (fun ω : ℕ → Step inst.K => inst.Dgap (inst.trajTheta 0 ω t)) :=
      inst.measurable_Dgap.comp (inst.measurable_trajTheta 0 t)
    have hm0 : MeasurableSet {ω : ℕ → Step inst.K | inst.Dgap (inst.trajTheta 0 ω t) ≤ 0} :=
      measurableSet_le hmD measurable_const
    refine integral_mono ?_ ?_ fun ω => ?_
    · exact Integrable.of_bound
        (Measurable.ite hm0 (measurable_const.sub ((inst.measurable_softmax inst.arm0).comp
          (inst.measurable_trajTheta 0 t))) measurable_const).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => by
          split_ifs
          · rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [inst.softmax_le_one (inst.trajTheta 0 ω t) inst.arm0])]
            linarith [inst.softmax_nonneg (inst.trajTheta 0 ω t) inst.arm0]
          · simp)
    · exact Integrable.of_bound
        (measurable_const.mul (Measurable.ite (τ0.measurableSet_le t)
          ((measurable_const.mul ((inst.measurable_softmax inst.arm0).comp
            (inst.measurable_trajTheta 0 t))).mul
            (measurable_const.sub ((inst.measurable_softmax inst.arm0).comp
              (inst.measurable_trajTheta 0 t)))) measurable_const)).aestronglyMeasurable
        ((inst.K : ℝ) / 2 * 2)
        (Eventually.of_forall fun ω => by
          have hKpos := inst.K_cast_pos
          have hs0 := inst.softmax_nonneg (inst.trajTheta 0 ω t) inst.arm0
          have hs1 := inst.softmax_le_one (inst.trajTheta 0 ω t) inst.arm0
          have h1s : 0 ≤ 1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0 := by linarith
          have hprod_le : 2 * inst.softmax (inst.trajTheta 0 ω t) inst.arm0 *
              (1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0) ≤ 2 := by
            have hmul1 : inst.softmax (inst.trajTheta 0 ω t) inst.arm0 *
                (1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0) ≤ 1 := by
              calc inst.softmax (inst.trajTheta 0 ω t) inst.arm0 *
                    (1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0)
                  ≤ 1 * 1 := mul_le_mul hs1 (by linarith) h1s zero_le_one
                _ = 1 := one_mul 1
            linarith
          rw [Real.norm_eq_abs]; split_ifs
          · rw [abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
          · rw [mul_zero, abs_zero]; positivity)
    · have hτ0 : τ0.toFun ω ≤ t := Nat.zero_le t
      rw [if_pos hτ0]
      by_cases hD : inst.Dgap (inst.trajTheta 0 ω t) ≤ 0
      · rw [if_pos hD]
        have hge := inst.softmax_arm0_ge_of_Dgap_le_zero hD
        have h1s : 0 ≤ 1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0 := by
          linarith [inst.softmax_le_one (inst.trajTheta 0 ω t) inst.arm0]
        have hKpos := inst.K_cast_pos
        have hK_mul : 1 ≤ (inst.K : ℝ) * inst.softmax (inst.trajTheta 0 ω t) inst.arm0 := by
          rwa [one_div, inv_le_iff_one_le_mul₀' hKpos] at hge
        have heq_rhs : (inst.K : ℝ) / 2 *
            (2 * inst.softmax (inst.trajTheta 0 ω t) inst.arm0 *
              (1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0)) =
            ((inst.K : ℝ) * inst.softmax (inst.trajTheta 0 ω t) inst.arm0) *
              (1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0) := by ring
        rw [heq_rhs]
        exact le_mul_of_one_le_left h1s hK_mul
      · rw [if_neg hD]
        have hs0 := inst.softmax_nonneg (inst.trajTheta 0 ω t) inst.arm0
        have h1s : 0 ≤ 1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0 := by
          linarith [inst.softmax_le_one (inst.trajTheta 0 ω t) inst.arm0]
        have hKpos := inst.K_cast_pos
        positivity
  have hq0 : (inst.origMeasure 0 {ω | τ0.toFun ω < T}).toReal = 1 := by
    have : {ω : ℕ → Step inst.K | τ0.toFun ω < T} = Set.univ :=
      Set.eq_univ_of_forall fun _ => by change 0 < T; omega
    rw [this, measure_univ, ENNReal.toReal_one]
  have hact := inst.arm0_activity_bound τ0 (by rw [hq0]; exact zero_lt_one)
  rw [hq0, mul_one, div_one] at hact
  have hKpos := inst.K_cast_pos
  calc 2 * (∑ t ∈ Finset.range T,
        ∫ ω, (if inst.Dgap (inst.trajTheta 0 ω t) ≤ 0 then
          1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0 else 0) ∂(inst.origMeasure 0))
      ≤ 2 * (((inst.K : ℝ) / 2) * inst.arm0ActivitySum τ0) := by linarith
    _ = (inst.K : ℝ) * inst.arm0ActivitySum τ0 := by ring
    _ ≤ (inst.K : ℝ) * (((inst.K : ℝ) / (inst.s * inst.DeltaMin)) *
          Real.log (1 + inst.C0 * (T : ℝ))) :=
        mul_le_mul_of_nonneg_left hact hKpos.le
    _ = ((inst.K : ℝ) ^ 2 / (inst.s * inst.DeltaMin)) * Real.log (1 + inst.C0 * (T : ℝ)) := by ring

theorem regret_to_ruin_nonasymptotic {ρ ε C_R : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hερ : ε < ρ) (hε1 : ε < 1 - ρ)
    (hCR : 1 ≤ C_R)
    (hruin : ∀ m : ℕ,
      (inst.origMeasure 0 {ω | ∃ t : ℕ, (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t)}).toReal ≤
        C_R * Real.exp (-(m : ℝ) * (ρ - ε))) :
    ∃ C_reg > 0, ∀ T : ℕ, 3 ≤ T → Real.exp 1 ≤ 1 + inst.C0 * (T : ℝ) →
      inst.regret T ≤ C_reg * (1 + Real.log (T : ℝ)) * (T : ℝ) ^ (1 - ρ + ε) := by
  have h1mρ_pos : 0 < 1 - ρ + ε := by linarith
  have hρmε_pos : 0 < ρ - ε := by linarith
  have _ := hρ0
  have _ := hρ1
  have hsD_pos : 0 < inst.s * inst.DeltaMin := mul_pos inst.s_pos inst.DeltaMin_pos
  have hC0_pos := inst.C0_pos
  -- Constant C_reg independent of T
  let C_log : ℝ := max 2 (1 + Real.log (1 + inst.C0))
  have hC_log_pos : 0 < C_log := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let C_reg : ℝ :=
    ((inst.K : ℝ) ^ 2 / (inst.s * inst.DeltaMin)) * C_log +
    (2 * (inst.K : ℝ) ^ 2 * Real.exp 1 / (inst.s * inst.DeltaMin)) * C_R *
      (C_log + 1) / (1 - ρ + ε) +
    2 * C_R * Real.exp (ρ - ε)
  refine ⟨C_reg, by positivity, ?_⟩
  intro T hT3 hET
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT_ge3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT3
  have hlogT_ge1 : 1 ≤ Real.log (T : ℝ) := by
    rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) ?_
    linarith [exp_one_lt_three]
  have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith
  set E_T : ℝ := 1 + inst.C0 * (T : ℝ)
  have hET_pos : 0 < E_T := lt_of_lt_of_le (Real.exp_pos 1) hET
  have hlogET_le : Real.log E_T ≤ C_log * (1 + Real.log (T : ℝ)) := by
    have h1 : E_T ≤ (1 + inst.C0) * (T : ℝ) := by dsimp only [E_T]; nlinarith
    have h2 : Real.log E_T ≤ Real.log (1 + inst.C0) + Real.log (T : ℝ) := by
      rw [← Real.log_mul (by linarith) hT_pos.ne']
      exact Real.log_le_log hET_pos h1
    have hCl1 : 1 ≤ C_log := le_trans (by norm_num) (le_max_left _ _)
    have hCl2 : 1 + Real.log (1 + inst.C0) ≤ C_log := le_max_right _ _
    nlinarith
  set L : ℕ := Nat.floor (Real.log (T : ℝ))
  have hL_ge1 : 1 ≤ L := Nat.le_floor (by exact_mod_cast hlogT_ge1)
  have hL_le : (L : ℝ) ≤ Real.log (T : ℝ) := Nat.floor_le hlogT_pos.le
  have hL_gt : Real.log (T : ℝ) - 1 < (L : ℝ) := by
    have := Nat.lt_floor_add_one (Real.log (T : ℝ))
    linarith
  -- Step 0 & Term 1
  have hreg_decomp := inst.regret_decomp_le T L
  have hterm1 :
      2 * (∑ t ∈ Finset.range T,
        ∫ ω, (if inst.Dgap (inst.trajTheta 0 ω t) ≤ 0 then
          1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0 else 0) ∂(inst.origMeasure 0)) ≤
      ((inst.K : ℝ) ^ 2 / (inst.s * inst.DeltaMin)) * Real.log E_T :=
    inst.regret_term1_le (by omega)
  -- Term 2: Rounds with D_t ∈ [m, m + 1) for m = 0, ..., L - 1
  have hterm2_m : ∀ m ∈ Finset.range L,
      ∑ t ∈ Finset.range T,
        (inst.origMeasure 0 {ω | (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
          inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1}).toReal ≤
      ((inst.K : ℝ) ^ 2 * Real.exp 1 / (inst.s * inst.DeltaMin)) * C_R *
        (Real.log E_T + Real.log (T : ℝ)) * Real.exp ((m : ℝ) * (1 - ρ + ε)) := by
    intro m hm
    have hm_lt_L : m < L := Finset.mem_range.mp hm
    have hm_le_logT : (m : ℝ) ≤ Real.log (T : ℝ) :=
      le_trans (by exact_mod_cast hm_lt_L.le) hL_le
    let τm : AdaptedStop inst.K T :=
      AdaptedStop.hitting inst 0 T (fun θ => (m : ℝ) ≤ inst.Dgap θ)
        (measurableSet_le measurable_const inst.measurable_Dgap)
    have hle_act : ∑ t ∈ Finset.range T,
        (inst.origMeasure 0 {ω | (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
          inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1}).toReal ≤
        (inst.K : ℝ) * Real.exp ((m : ℝ) + 1) * inst.arm0ActivitySum τm := by
      unfold arm0ActivitySum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht => ?_
      have htT : t < T := Finset.mem_range.mp ht
      have hmD : Measurable (fun ω : ℕ → Step inst.K => inst.Dgap (inst.trajTheta 0 ω t)) :=
        inst.measurable_Dgap.comp (inst.measurable_trajTheta 0 t)
      have hm_set : MeasurableSet {ω : ℕ → Step inst.K |
          (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
          inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1} :=
        (measurableSet_le measurable_const hmD).inter (measurableSet_lt hmD measurable_const)
      have hrew : (inst.origMeasure 0 {ω | (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
            inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1}).toReal =
          ∫ ω, (if (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
            inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1 then (1 : ℝ) else 0)
            ∂(inst.origMeasure 0) := by
        have h1 : (fun ω : ℕ → Step inst.K =>
            if (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
              inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1 then (1 : ℝ) else 0) =
            ({ω | (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
              inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1}).indicator
              (1 : (ℕ → Step inst.K) → ℝ) := by
          funext ω; by_cases h : (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
            inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1 <;> simp [h]
        rw [h1, integral_indicator_one hm_set]; rfl
      rw [hrew, ← integral_const_mul]
      refine integral_mono ?_ ?_ fun ω => ?_
      · exact Integrable.of_bound
          (Measurable.ite hm_set measurable_const measurable_const).aestronglyMeasurable 1
          (Eventually.of_forall fun ω => by split_ifs <;> simp)
      · exact Integrable.of_bound
          (measurable_const.mul (Measurable.ite (τm.measurableSet_le t)
            ((measurable_const.mul ((inst.measurable_softmax inst.arm0).comp
              (inst.measurable_trajTheta 0 t))).mul
              (measurable_const.sub ((inst.measurable_softmax inst.arm0).comp
                (inst.measurable_trajTheta 0 t)))) measurable_const)).aestronglyMeasurable
          ((inst.K : ℝ) * Real.exp ((m : ℝ) + 1) * 2)
          (Eventually.of_forall fun ω => by
            have hKpos := inst.K_cast_pos
            have hexp := Real.exp_pos ((m : ℝ) + 1)
            have hs0 := inst.softmax_nonneg (inst.trajTheta 0 ω t) inst.arm0
            have hs1 := inst.softmax_le_one (inst.trajTheta 0 ω t) inst.arm0
            have h1s : 0 ≤ 1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0 := by linarith
            have hprod_le : 2 * inst.softmax (inst.trajTheta 0 ω t) inst.arm0 *
                (1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0) ≤ 2 := by
              have hmul1 : inst.softmax (inst.trajTheta 0 ω t) inst.arm0 *
                  (1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0) ≤ 1 := by
                calc inst.softmax (inst.trajTheta 0 ω t) inst.arm0 *
                      (1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0)
                    ≤ 1 * 1 := mul_le_mul hs1 (by linarith) h1s zero_le_one
                  _ = 1 := one_mul 1
              linarith
            rw [Real.norm_eq_abs]; split_ifs
            · rw [abs_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
            · rw [mul_zero, abs_zero]; positivity)
      · by_cases hmem : (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
            inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1
        · rw [if_pos hmem]
          have hτle : τm.toFun ω ≤ t :=
            AdaptedStop.hitting_le_of_holds inst 0 T _ _ htT.le hmem.1
          rw [if_pos hτle]
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have ⟨h1s, hs⟩ := inst.softmax_arm0_bounds_of_Dgap
            (le_trans hm0 hmem.1) hmem.2.le
          have h2s : (1 / (inst.K : ℝ)) * Real.exp (-((m : ℝ) + 1)) ≤
              2 * inst.softmax (inst.trajTheta 0 ω t) inst.arm0 *
                (1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0) := by
            have hs_nn := inst.softmax_nonneg (inst.trajTheta 0 ω t) inst.arm0
            calc (1 / (inst.K : ℝ)) * Real.exp (-((m : ℝ) + 1))
                = 2 * ((1 / (inst.K : ℝ)) * Real.exp (-((m : ℝ) + 1))) * (1 / 2) := by ring
              _ ≤ 2 * inst.softmax (inst.trajTheta 0 ω t) inst.arm0 *
                  (1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) h1s (by norm_num) (by positivity)
          have hKe_pos : 0 < (inst.K : ℝ) * Real.exp ((m : ℝ) + 1) :=
            mul_pos inst.K_cast_pos (Real.exp_pos _)
          have hcancel : (inst.K : ℝ) * Real.exp ((m : ℝ) + 1) *
              ((1 / (inst.K : ℝ)) * Real.exp (-((m : ℝ) + 1))) = 1 := by
            rw [Real.exp_neg]; field_simp [inst.K_cast_pos.ne', (Real.exp_pos _).ne']
          have hmul := mul_le_mul_of_nonneg_left h2s hKe_pos.le
          linarith
        · rw [if_neg hmem]
          have hs0 := inst.softmax_nonneg (inst.trajTheta 0 ω t) inst.arm0
          have h1s : 0 ≤ 1 - inst.softmax (inst.trajTheta 0 ω t) inst.arm0 := by
            linarith [inst.softmax_le_one (inst.trajTheta 0 ω t) inst.arm0]
          have hKe_pos : 0 < (inst.K : ℝ) * Real.exp ((m : ℝ) + 1) :=
            mul_pos inst.K_cast_pos (Real.exp_pos _)
          split_ifs
          · positivity
          · rw [mul_zero]
    set qm : ℝ := (inst.origMeasure 0 {ω | τm.toFun ω < T}).toReal
    by_cases hqm : qm = 0
    · rw [inst.arm0_activity_eq_zero_of_q_zero τm hqm, mul_zero] at hle_act
      have hrhs_nn : 0 ≤ ((inst.K : ℝ) ^ 2 * Real.exp 1 / (inst.s * inst.DeltaMin)) * C_R *
          (Real.log E_T + Real.log (T : ℝ)) * Real.exp ((m : ℝ) * (1 - ρ + ε)) := by
        have hlogET_nn : 0 ≤ Real.log E_T := Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ), hET])
        positivity
      exact le_trans hle_act hrhs_nn
    · have hqm_pos : 0 < qm := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hqm)
      have hact := inst.arm0_activity_bound τm hqm_pos
      have hqm_le_1 : qm ≤ 1 := by
        dsimp only [qm]
        have hle := prob_le_one (μ := inst.origMeasure 0) (s := {ω | τm.toFun ω < T})
        exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hle
      have hqm_le_ruin : qm ≤ C_R * Real.exp (-(m : ℝ) * (ρ - ε)) := by
        have hsub : {ω : ℕ → Step inst.K | τm.toFun ω < T} ⊆
            {ω | ∃ t : ℕ, (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t)} := by
          intro ω hω
          obtain ⟨t, _, ht⟩ := (AdaptedStop.hitting_lt_iff inst 0 T _ _ ω).mp hω
          exact ⟨t, ht⟩
        have hle_m := measure_mono (μ := inst.origMeasure 0) hsub
        have hle_r := (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr hle_m
        exact le_trans hle_r (hruin m)
      set qbar : ℝ := min 1 (C_R * Real.exp (-(m : ℝ) * (ρ - ε)))
      have hqm_le_qbar : qm ≤ qbar := le_min hqm_le_1 hqm_le_ruin
      have hqbar_le_1 : qbar ≤ 1 := min_le_left _ _
      have hf_mono : qm * Real.log (E_T / qm) ≤ qbar * Real.log (E_T / qbar) :=
        q_log_div_mono hET hqm_pos hqm_le_qbar hqbar_le_1
      have hf_qbar : qbar * Real.log (E_T / qbar) ≤
          C_R * Real.exp (-(m : ℝ) * (ρ - ε)) * (Real.log E_T + Real.log (T : ℝ)) := by
        have hlogET_nn : 0 ≤ Real.log E_T := by
          have : (1 : ℝ) ≤ E_T := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hET
          exact Real.log_nonneg this
        by_cases h1 : 1 ≤ C_R * Real.exp (-(m : ℝ) * (ρ - ε))
        · have hqb : qbar = 1 := min_eq_left h1
          rw [hqb, one_mul, div_one]
          calc Real.log E_T ≤ Real.log E_T + Real.log (T : ℝ) := by linarith
            _ ≤ C_R * Real.exp (-(m : ℝ) * (ρ - ε)) * (Real.log E_T + Real.log (T : ℝ)) :=
                le_mul_of_one_le_left (by linarith) h1
        · push_neg at h1
          have hqb : qbar = C_R * Real.exp (-(m : ℝ) * (ρ - ε)) := min_eq_right h1.le
          rw [hqb]
          have hqb_pos : 0 < C_R * Real.exp (-(m : ℝ) * (ρ - ε)) :=
            mul_pos (by linarith) (Real.exp_pos _)
          have hlog_eq : Real.log (E_T / (C_R * Real.exp (-(m : ℝ) * (ρ - ε)))) =
              Real.log E_T - Real.log C_R + (m : ℝ) * (ρ - ε) := by
            rw [Real.log_div hET_pos.ne' hqb_pos.ne',
                Real.log_mul (by linarith) (Real.exp_pos _).ne',
                Real.log_exp]; ring
          rw [hlog_eq]
          have hlogCR : 0 ≤ Real.log C_R := Real.log_nonneg hCR
          have hmρε : (m : ℝ) * (ρ - ε) ≤ Real.log (T : ℝ) := by
            calc (m : ℝ) * (ρ - ε) ≤ (m : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
              _ = (m : ℝ) := mul_one _
              _ ≤ Real.log (T : ℝ) := hm_le_logT
          exact mul_le_mul_of_nonneg_left (by linarith) hqb_pos.le
      have hK_nn : 0 ≤ (inst.K : ℝ) * Real.exp ((m : ℝ) + 1) := by positivity
      calc ∑ t ∈ Finset.range T,
            (inst.origMeasure 0 {ω | (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
              inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1}).toReal
          ≤ (inst.K : ℝ) * Real.exp ((m : ℝ) + 1) * inst.arm0ActivitySum τm := hle_act
        _ ≤ (inst.K : ℝ) * Real.exp ((m : ℝ) + 1) *
            (((inst.K : ℝ) / (inst.s * inst.DeltaMin)) * (qm * Real.log (E_T / qm))) := by
            refine mul_le_mul_of_nonneg_left ?_ hK_nn
            linarith
        _ ≤ (inst.K : ℝ) * Real.exp ((m : ℝ) + 1) *
            (((inst.K : ℝ) / (inst.s * inst.DeltaMin)) *
              (C_R * Real.exp (-(m : ℝ) * (ρ - ε)) * (Real.log E_T + Real.log (T : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (le_trans hf_mono hf_qbar) (by positivity)) hK_nn
        _ = ((inst.K : ℝ) ^ 2 * Real.exp 1 / (inst.s * inst.DeltaMin)) * C_R *
            (Real.log E_T + Real.log (T : ℝ)) * Real.exp ((m : ℝ) * (1 - ρ + ε)) := by
            have hexp_comb : Real.exp ((m : ℝ) + 1) * Real.exp (-(m : ℝ) * (ρ - ε)) =
                Real.exp 1 * Real.exp ((m : ℝ) * (1 - ρ + ε)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc (inst.K : ℝ) * Real.exp ((m : ℝ) + 1) *
                  ((inst.K : ℝ) / (inst.s * inst.DeltaMin) *
                    (C_R * Real.exp (-(m : ℝ) * (ρ - ε)) * (Real.log E_T + Real.log (T : ℝ))))
                = ((inst.K : ℝ) ^ 2 / (inst.s * inst.DeltaMin)) * C_R *
                  (Real.log E_T + Real.log (T : ℝ)) *
                  (Real.exp ((m : ℝ) + 1) * Real.exp (-(m : ℝ) * (ρ - ε))) := by ring
              _ = ((inst.K : ℝ) ^ 2 / (inst.s * inst.DeltaMin)) * C_R *
                  (Real.log E_T + Real.log (T : ℝ)) *
                  (Real.exp 1 * Real.exp ((m : ℝ) * (1 - ρ + ε))) := by rw [hexp_comb]
              _ = _ := by ring
  -- Geometric series sum for Term 2
  have hgeom : ∑ m ∈ Finset.range L, Real.exp ((m : ℝ) * (1 - ρ + ε)) ≤
      (T : ℝ) ^ (1 - ρ + ε) / (1 - ρ + ε) := by
    set r : ℝ := Real.exp (1 - ρ + ε)
    have hr_gt1 : 1 < r := Real.one_lt_exp_iff.mpr h1mρ_pos
    have hpow : ∀ m : ℕ, Real.exp ((m : ℝ) * (1 - ρ + ε)) = r ^ m := fun m => by
      dsimp only [r]; rw [← Real.exp_nat_mul]
    simp_rw [hpow]
    rw [geom_sum_eq hr_gt1.ne']
    have hdenom : 1 - ρ + ε ≤ r - 1 := by
      dsimp only [r]; linarith [Real.add_one_le_exp (1 - ρ + ε)]
    have hnum : r ^ L - 1 ≤ (T : ℝ) ^ (1 - ρ + ε) := by
      have h1 : r ^ L = Real.exp ((L : ℝ) * (1 - ρ + ε)) := by
        dsimp only [r]; rw [← Real.exp_nat_mul]
      have h2 : Real.exp ((L : ℝ) * (1 - ρ + ε)) ≤ (T : ℝ) ^ (1 - ρ + ε) := by
        rw [Real.rpow_def_of_pos hT_pos]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hL_le h1mρ_pos.le)
      linarith
    exact div_le_div₀ (by positivity) hnum h1mρ_pos hdenom
  have hterm2 :
      2 * (∑ m ∈ Finset.range L, ∑ t ∈ Finset.range T,
        (inst.origMeasure 0 {ω | (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
          inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1}).toReal) ≤
      (2 * (inst.K : ℝ) ^ 2 * Real.exp 1 / (inst.s * inst.DeltaMin)) * C_R *
        (Real.log E_T + Real.log (T : ℝ)) * ((T : ℝ) ^ (1 - ρ + ε) / (1 - ρ + ε)) := by
    have hsum := Finset.sum_le_sum hterm2_m
    rw [← Finset.mul_sum] at hsum
    have hcoeff_nn : 0 ≤ ((inst.K : ℝ) ^ 2 * Real.exp 1 / (inst.s * inst.DeltaMin)) * C_R *
        (Real.log E_T + Real.log (T : ℝ)) := by
      have hlogET_nn : 0 ≤ Real.log E_T := Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ), hET])
      positivity
    have hmul := mul_le_mul_of_nonneg_left hgeom hcoeff_nn
    calc 2 * (∑ m ∈ Finset.range L, ∑ t ∈ Finset.range T,
          (inst.origMeasure 0 {ω | (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t) ∧
            inst.Dgap (inst.trajTheta 0 ω t) < (m : ℝ) + 1}).toReal)
        ≤ 2 * (((inst.K : ℝ) ^ 2 * Real.exp 1 / (inst.s * inst.DeltaMin)) * C_R *
            (Real.log E_T + Real.log (T : ℝ)) * ((T : ℝ) ^ (1 - ρ + ε) / (1 - ρ + ε))) := by
          linarith [le_trans hsum hmul]
      _ = _ := by ring
  -- Term 3: Rounds with D_t ≥ L
  have hterm3 :
      2 * (∑ t ∈ Finset.range T,
        (inst.origMeasure 0 {ω | (L : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t)}).toReal) ≤
      2 * C_R * Real.exp (ρ - ε) * (T : ℝ) ^ (1 - ρ + ε) := by
    have hpt : ∀ t ∈ Finset.range T,
        (inst.origMeasure 0 {ω | (L : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t)}).toReal ≤
          C_R * Real.exp (-(L : ℝ) * (ρ - ε)) := by
      intro t _
      have hsub : {ω : ℕ → Step inst.K | (L : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t)} ⊆
          {ω | ∃ s : ℕ, (L : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω s)} := fun ω hω => ⟨t, hω⟩
      have hle_m := measure_mono (μ := inst.origMeasure 0) hsub
      exact le_trans
        ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr hle_m)
        (hruin L)
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hTexp : (T : ℝ) * Real.exp (-(L : ℝ) * (ρ - ε)) ≤
        Real.exp (ρ - ε) * (T : ℝ) ^ (1 - ρ + ε) := by
      rw [Real.rpow_def_of_pos hT_pos]
      have hT_eq : (T : ℝ) = Real.exp (Real.log (T : ℝ)) := (Real.exp_log hT_pos).symm
      conv_lhs => rw [hT_eq]
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hmul_gt : (Real.log (T : ℝ) - 1) * (ρ - ε) ≤ (L : ℝ) * (ρ - ε) :=
        mul_le_mul_of_nonneg_right hL_gt.le hρmε_pos.le
      have hring : (Real.log (T : ℝ) - 1) * (ρ - ε) = Real.log (T : ℝ) * (ρ - ε) - (ρ - ε) := by ring
      have hring2 : Real.log (T : ℝ) * (1 - ρ + ε) = Real.log (T : ℝ) - Real.log (T : ℝ) * (ρ - ε) := by ring
      linarith
    have h2CR : 0 ≤ 2 * C_R := by linarith
    calc 2 * ∑ t ∈ Finset.range T,
          ((inst.origMeasure 0) {ω | (L : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t)}).toReal
        ≤ 2 * ((T : ℝ) * (C_R * Real.exp (-(L : ℝ) * (ρ - ε)))) := by linarith
      _ = (2 * C_R) * ((T : ℝ) * Real.exp (-(L : ℝ) * (ρ - ε))) := by ring
      _ ≤ (2 * C_R) * (Real.exp (ρ - ε) * (T : ℝ) ^ (1 - ρ + ε)) :=
          mul_le_mul_of_nonneg_left hTexp h2CR
      _ = 2 * C_R * Real.exp (ρ - ε) * (T : ℝ) ^ (1 - ρ + ε) := by ring
  -- Combine Terms 1, 2, 3
  have hTpow_ge1 : (1 : ℝ) ≤ (T : ℝ) ^ (1 - ρ + ε) :=
    Real.one_le_rpow (by linarith) h1mρ_pos.le
  have h1 : ((inst.K : ℝ) ^ 2 / (inst.s * inst.DeltaMin)) * Real.log E_T ≤
      ((inst.K : ℝ) ^ 2 / (inst.s * inst.DeltaMin)) * C_log *
        (1 + Real.log (T : ℝ)) * (T : ℝ) ^ (1 - ρ + ε) := by
    have hcoeff_nn : 0 ≤ (inst.K : ℝ) ^ 2 / (inst.s * inst.DeltaMin) := by positivity
    calc ((inst.K : ℝ) ^ 2 / (inst.s * inst.DeltaMin)) * Real.log E_T
        ≤ ((inst.K : ℝ) ^ 2 / (inst.s * inst.DeltaMin)) * (C_log * (1 + Real.log (T : ℝ))) :=
          mul_le_mul_of_nonneg_left hlogET_le hcoeff_nn
      _ ≤ ((inst.K : ℝ) ^ 2 / (inst.s * inst.DeltaMin)) * (C_log * (1 + Real.log (T : ℝ))) *
            (T : ℝ) ^ (1 - ρ + ε) :=
          le_mul_of_one_le_right (by positivity) hTpow_ge1
      _ = _ := by ring
  have h2 : (2 * (inst.K : ℝ) ^ 2 * Real.exp 1 / (inst.s * inst.DeltaMin)) * C_R *
        (Real.log E_T + Real.log (T : ℝ)) * ((T : ℝ) ^ (1 - ρ + ε) / (1 - ρ + ε)) ≤
      ((2 * (inst.K : ℝ) ^ 2 * Real.exp 1 / (inst.s * inst.DeltaMin)) * C_R *
        (C_log + 1) / (1 - ρ + ε)) * (1 + Real.log (T : ℝ)) * (T : ℝ) ^ (1 - ρ + ε) := by
    have hlogsum : Real.log E_T + Real.log (T : ℝ) ≤ (C_log + 1) * (1 + Real.log (T : ℝ)) := by
      have hring : (C_log + 1) * (1 + Real.log (T : ℝ)) =
          C_log * (1 + Real.log (T : ℝ)) + 1 + Real.log (T : ℝ) := by ring
      linarith
    have hfac_nn : 0 ≤ (2 * (inst.K : ℝ) ^ 2 * Real.exp 1 / (inst.s * inst.DeltaMin)) * C_R := by
      positivity
    have hpow_nn : 0 ≤ (T : ℝ) ^ (1 - ρ + ε) / (1 - ρ + ε) := by positivity
    calc (2 * (inst.K : ℝ) ^ 2 * Real.exp 1 / (inst.s * inst.DeltaMin)) * C_R *
          (Real.log E_T + Real.log (T : ℝ)) * ((T : ℝ) ^ (1 - ρ + ε) / (1 - ρ + ε))
        ≤ (2 * (inst.K : ℝ) ^ 2 * Real.exp 1 / (inst.s * inst.DeltaMin)) * C_R *
          ((C_log + 1) * (1 + Real.log (T : ℝ))) * ((T : ℝ) ^ (1 - ρ + ε) / (1 - ρ + ε)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogsum hfac_nn) hpow_nn
      _ = _ := by ring
  have h3 : 2 * C_R * Real.exp (ρ - ε) * (T : ℝ) ^ (1 - ρ + ε) ≤
      (2 * C_R * Real.exp (ρ - ε)) * (1 + Real.log (T : ℝ)) * (T : ℝ) ^ (1 - ρ + ε) := by
    have hfac_nn : 0 ≤ 2 * C_R * Real.exp (ρ - ε) * (T : ℝ) ^ (1 - ρ + ε) := by positivity
    have h1l : (1 : ℝ) ≤ 1 + Real.log (T : ℝ) := by linarith
    calc 2 * C_R * Real.exp (ρ - ε) * (T : ℝ) ^ (1 - ρ + ε)
        ≤ 2 * C_R * Real.exp (ρ - ε) * (T : ℝ) ^ (1 - ρ + ε) * (1 + Real.log (T : ℝ)) :=
          le_mul_of_one_le_right hfac_nn h1l
      _ = _ := by ring
  have hfinal : inst.regret T ≤
      (((inst.K : ℝ) ^ 2 / (inst.s * inst.DeltaMin)) * C_log +
       (2 * (inst.K : ℝ) ^ 2 * Real.exp 1 / (inst.s * inst.DeltaMin)) * C_R *
         (C_log + 1) / (1 - ρ + ε) +
       2 * C_R * Real.exp (ρ - ε)) * (1 + Real.log (T : ℝ)) * (T : ℝ) ^ (1 - ρ + ε) := by
    have hsum3 : inst.regret T ≤
        ((inst.K : ℝ) ^ 2 / (inst.s * inst.DeltaMin)) * C_log *
          (1 + Real.log (T : ℝ)) * (T : ℝ) ^ (1 - ρ + ε) +
        ((2 * (inst.K : ℝ) ^ 2 * Real.exp 1 / (inst.s * inst.DeltaMin)) * C_R *
          (C_log + 1) / (1 - ρ + ε)) * (1 + Real.log (T : ℝ)) * (T : ℝ) ^ (1 - ρ + ε) +
        (2 * C_R * Real.exp (ρ - ε)) * (1 + Real.log (T : ℝ)) * (T : ℝ) ^ (1 - ρ + ε) :=
      le_trans hreg_decomp (add_le_add (add_le_add (le_trans hterm1 h1) (le_trans hterm2 h2)) (le_trans hterm3 h3))
    calc inst.regret T ≤ _ := hsum3
      _ = _ := by ring
  exact hfinal

-- Proposition 2.4 (Asymptotic Form): ∀ δ > 0, eventually log R_T / log T ≤ 1 - ρ + ε + δ
theorem regret_to_ruin_reduction {ρ ε C_R : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hερ : ε < ρ) (hε1 : ε < 1 - ρ)
    (hCR : 1 ≤ C_R)
    (hruin : ∀ m : ℕ,
      (inst.origMeasure 0 {ω | ∃ t : ℕ, (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t)}).toReal ≤
        C_R * Real.exp (-(m : ℝ) * (ρ - ε))) :
    ∀ δ > 0, ∀ᶠ T : ℕ in atTop,
      Real.log (inst.regret T) / Real.log (T : ℝ) ≤ 1 - ρ + ε + δ := by
  obtain ⟨C_reg, hC_pos, hbound⟩ :=
    inst.regret_to_ruin_nonasymptotic hρ0 hρ1 hε0 hερ hε1 hCR hruin
  intro δ hδ
  have hlim : Tendsto (fun T : ℕ =>
      (Real.log C_reg + Real.log (1 + Real.log (T : ℝ))) / Real.log (T : ℝ)) atTop (nhds 0) := by
    have hlogT : Tendsto (fun T : ℕ => Real.log (T : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun T : ℕ => Real.log C_reg / Real.log (T : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlogT
    have h2 : Tendsto (fun T : ℕ => Real.log (1 + Real.log (T : ℝ)) / Real.log (T : ℝ))
        atTop (nhds 0) := by
      have haux : Tendsto (fun x : ℝ => Real.log (1 + x) / x) atTop (nhds 0) := by
        have hcomp : Tendsto (fun x : ℝ => Real.log (1 + x) / (1 + x)) atTop (nhds 0) := by
          have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
          have hlog_div : Tendsto (fun y : ℝ => Real.log y / y) atTop (nhds 0) := by
            simpa using this
          exact hlog_div.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
        have hrat : Tendsto (fun x : ℝ => (1 + x) / x) atTop (nhds 1) := by
          have heq : ∀ᶠ x : ℝ in atTop, (1 + x) / x = 1 / x + 1 := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
            field_simp [hx.ne']
          refine Tendsto.congr' (EventuallyEq.symm heq) ?_
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).add
            (tendsto_const_nhds (x := (1 : ℝ)))
        have hmul := hcomp.mul hrat
        rw [zero_mul] at hmul
        refine Tendsto.congr' ?_ hmul
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have h1x : 1 + x ≠ 0 := by linarith
        field_simp [h1x, hx.ne']
      exact haux.comp hlogT
    have hadd := h1.add h2
    rw [add_zero] at hadd
    refine Tendsto.congr' ?_ hadd
    filter_upwards [eventually_ge_atTop 3] with T _
    ring
  have hev_small : ∀ᶠ T : ℕ in atTop,
      (Real.log C_reg + Real.log (1 + Real.log (T : ℝ))) / Real.log (T : ℝ) < δ :=
    hlim.eventually (gt_mem_nhds hδ)
  have hT_ET : ∀ᶠ T : ℕ in atTop, Real.exp 1 ≤ 1 + inst.C0 * (T : ℝ) := by
    have hlimET : Tendsto (fun T : ℕ => 1 + inst.C0 * (T : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1
        (Tendsto.const_mul_atTop inst.C0_pos tendsto_natCast_atTop_atTop)
    exact hlimET.eventually (eventually_ge_atTop (Real.exp 1))
  filter_upwards [eventually_ge_atTop 3, hT_ET, hev_small] with T hT3 hET hsmall
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hreg_pos : 0 < inst.regret T :=
    lt_of_lt_of_le (div_pos inst.DeltaMin_pos inst.K_cast_pos) (inst.regret_pos (by omega))
  have h1log_pos : 0 < 1 + Real.log (T : ℝ) := by linarith
  have hle := hbound T hT3 hET
  have hlog_le : Real.log (inst.regret T) ≤
      Real.log C_reg + Real.log (1 + Real.log (T : ℝ)) + (1 - ρ + ε) * Real.log (T : ℝ) := by
    have hlog_rhs : Real.log (C_reg * (1 + Real.log (T : ℝ)) * (T : ℝ) ^ (1 - ρ + ε)) =
        Real.log C_reg + Real.log (1 + Real.log (T : ℝ)) + (1 - ρ + ε) * Real.log (T : ℝ) := by
      rw [Real.log_mul (mul_pos hC_pos h1log_pos).ne' (Real.rpow_pos_of_pos hT_pos _).ne',
          Real.log_mul hC_pos.ne' h1log_pos.ne',
          Real.log_rpow hT_pos]
    rw [← hlog_rhs]
    exact Real.log_le_log hreg_pos hle
  have hdiv := div_le_div_of_nonneg_right hlog_le hlogT_pos.le
  have hrhs_eq :
      (Real.log C_reg + Real.log (1 + Real.log (T : ℝ)) + (1 - ρ + ε) * Real.log (T : ℝ)) /
        Real.log (T : ℝ) =
      (Real.log C_reg + Real.log (1 + Real.log (T : ℝ))) / Real.log (T : ℝ) + (1 - ρ + ε) := by
    field_simp [hlogT_pos.ne']
  rw [hrhs_eq] at hdiv
  linarith

end Instance

end

end FrontierRL.TwoDrawPG578

end Stage2

section Stage3a

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology

namespace FrontierRL.TwoDrawPG578

noncomputable section

namespace Instance

variable (inst : Instance)

-- Section 3.0: Azuma-Hoeffding, Maximal Upward Excursion, and Order Statistics

lemma mc_azuma_hoeffding_lower
    (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K)) [IsMarkovKernel stepK]
    (θ₀ : Fin inst.K → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (Δ : Step inst.K → ℝ) (hΔ_meas : Measurable Δ)
    {a b μ_lo u : ℝ} (hab : a < b) (hu : 0 < u)
    (hΔ_bdd : ∀ θ, ∀ᵐ z ∂(stepK θ), Δ z ∈ Set.Icc a b)
    (hΔ_mean : ∀ θ, μ_lo ≤ ∫ z, Δ z ∂(stepK θ)) :
    inst.mcMeasure stepK θ₀
      {ω | ∑ k ∈ Finset.range n, Δ (ω (k + 1)) ≤ (n : ℝ) * μ_lo - u} ≤
      ENNReal.ofReal (Real.exp (-2 * u ^ 2 / ((n : ℝ) * (b - a) ^ 2))) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set lam : ℝ := 4 * u / ((n : ℝ) * (b - a) ^ 2)
  have hlam_pos : 0 < lam := by positivity
  set c_step : ℝ := (b - a) ^ 2 * lam ^ 2 / 8
  -- One-step Hoeffding bound via Mathlib's hasSubgaussianMGF_of_mem_Icc
  have hone : ∀ θ : Fin inst.K → ℝ,
      ∫⁻ z, ENNReal.ofReal (Real.exp (-lam * (Δ z - μ_lo) - c_step)) ∂(stepK θ) ≤ 1 := by
    intro θ
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
      (μ := stepK θ) (X := Δ) (a := a) (b := b) hΔ_meas.aemeasurable (hΔ_bdd θ)
    have hmgf := hsg.mgf_le (-lam)
    rw [ProbabilityTheory.mgf] at hmgf
    have hnn_eq : (((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * (-lam) ^ 2 / 2 = c_step := by
      push_cast
      rw [Real.norm_eq_abs, abs_of_pos hba_pos]
      dsimp only [c_step]
      ring
    rw [hnn_eq] at hmgf
    set m : ℝ := ∫ z, Δ z ∂(stepK θ)
    have hm_ge : μ_lo ≤ m := hΔ_mean θ
    have hfac : ∀ z : Step inst.K,
        Real.exp (-lam * (Δ z - μ_lo) - c_step) =
          Real.exp (-lam * (m - μ_lo) - c_step) * Real.exp (-lam * (Δ z - m)) := fun z => by
      rw [← Real.exp_add]; congr 1; ring
    have hint_cen : Integrable (fun z => Real.exp (-lam * (Δ z - m))) (stepK θ) :=
      hsg.integrable_exp_mul (-lam)
    have hint : Integrable (fun z => Real.exp (-lam * (Δ z - μ_lo) - c_step)) (stepK θ) := by
      have heq : (fun z => Real.exp (-lam * (Δ z - μ_lo) - c_step)) =
          fun z => Real.exp (-lam * (m - μ_lo) - c_step) * Real.exp (-lam * (Δ z - m)) :=
        funext hfac
      rw [heq]
      exact hint_cen.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq_int : ∫ z, Real.exp (-lam * (Δ z - μ_lo) - c_step) ∂(stepK θ) =
        Real.exp (-lam * (m - μ_lo) - c_step) * ∫ z, Real.exp (-lam * (Δ z - m)) ∂(stepK θ) := by
      simp_rw [hfac]; exact integral_const_mul _ _
    rw [heq_int]
    have hexp_le : Real.exp (-lam * (m - μ_lo) - c_step) ≤ Real.exp (-c_step) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc Real.exp (-lam * (m - μ_lo) - c_step) * ∫ z, Real.exp (-lam * (Δ z - m)) ∂(stepK θ)
        ≤ Real.exp (-c_step) * Real.exp c_step :=
          mul_le_mul hexp_le hmgf (integral_nonneg fun _ => (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  let F : ∀ k : ℕ, (Π _ : Finset.Iic (k + 1), Step inst.K) → ℝ≥0∞ := fun k h =>
    ENNReal.ofReal (Real.exp (-lam * (Δ (h ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩) - μ_lo) - c_step))
  have hF_meas : ∀ k, Measurable (F k) := fun k =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul ((hΔ_meas.comp
        (measurable_pi_apply (⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (k + 1)))).sub
        measurable_const)).sub measurable_const))
  have hF_le : ∀ k (h : Π _ : Finset.Iic k, Step inst.K),
      ∫⁻ z, F k (snocIic h z) ∂(stepK (inst.prefixTheta θ₀ k h)) ≤ 1 := by
    intro k h
    have hnot : ¬ (k + 1 ≤ k) := by omega
    have hrew : (fun z => F k (snocIic h z)) =
        fun z => ENNReal.ofReal (Real.exp (-lam * (Δ z - μ_lo) - c_step)) := by
      funext z; dsimp only [F, snocIic]; simp [hnot]
    rw [hrew]
    exact hone _
  have hprod_le := inst.mc_prod_supermartingale_le_one stepK θ₀ n F hF_meas hF_le
  set E : ℝ := lam * u - (n : ℝ) * c_step
  have hE_eq : E = 2 * u ^ 2 / ((n : ℝ) * (b - a) ^ 2) := by
    dsimp only [E, c_step, lam]
    field_simp [hn_pos.ne', hba_pos.ne']
    ring
  have hprod_eval : ∀ ω : ℕ → Step inst.K,
      ∏ k ∈ Finset.range n, F k (Preorder.frestrictLe (k + 1) ω) =
        ENNReal.ofReal (Real.exp (-lam * ((∑ k ∈ Finset.range n, Δ (ω (k + 1))) - (n : ℝ) * μ_lo) -
          (n : ℝ) * c_step)) := by
    intro ω
    have hterm : ∀ k ∈ Finset.range n,
        F k (Preorder.frestrictLe (k + 1) ω) =
          ENNReal.ofReal (Real.exp (-lam * (Δ (ω (k + 1)) - μ_lo) - c_step)) :=
      fun _ _ => rfl
    rw [Finset.prod_congr rfl hterm,
        ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
        ← Real.exp_sum]
    congr 2
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
  have hsub : {ω : ℕ → Step inst.K | ∑ k ∈ Finset.range n, Δ (ω (k + 1)) ≤ (n : ℝ) * μ_lo - u} ⊆
      {ω | ENNReal.ofReal (Real.exp E) ≤
        ∏ k ∈ Finset.range n, F k (Preorder.frestrictLe (k + 1) ω)} := by
    intro ω hω
    have hω' : ∑ k ∈ Finset.range n, Δ (ω (k + 1)) ≤ (n : ℝ) * μ_lo - u := hω
    rw [Set.mem_setOf_eq, hprod_eval ω]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    dsimp only [E]
    have hdiff : (∑ k ∈ Finset.range n, Δ (ω (k + 1))) - (n : ℝ) * μ_lo ≤ -u := by linarith
    have hmul : lam * u ≤ -lam * ((∑ k ∈ Finset.range n, Δ (ω (k + 1))) - (n : ℝ) * μ_lo) := by
      nlinarith
    linarith
  have hmeas_prod : AEMeasurable
      (fun ω => ∏ k ∈ Finset.range n, F k (Preorder.frestrictLe (k + 1) ω))
      (inst.mcMeasure stepK θ₀) :=
    (Finset.measurable_prod _ fun k _ =>
      (hF_meas k).comp (Preorder.measurable_frestrictLe (k + 1))).aemeasurable
  have hmarkov := mul_meas_ge_le_lintegral₀ hmeas_prod (ENNReal.ofReal (Real.exp E))
  have hmul_le : ENNReal.ofReal (Real.exp E) *
      inst.mcMeasure stepK θ₀
        {ω | ∑ k ∈ Finset.range n, Δ (ω (k + 1)) ≤ (n : ℝ) * μ_lo - u} ≤ 1 :=
    le_trans (mul_le_mul_left' (measure_mono hsub) _) (le_trans hmarkov hprod_le)
  have hpos_e : ENNReal.ofReal (Real.exp E) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos E)).ne'
  have hle_div : inst.mcMeasure stepK θ₀
      {ω | ∑ k ∈ Finset.range n, Δ (ω (k + 1)) ≤ (n : ℝ) * μ_lo - u} ≤
      1 / ENNReal.ofReal (Real.exp E) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hpos_e) (Or.inl ENNReal.ofReal_ne_top)).mpr
      (by rwa [mul_comm])
  have hdiv_eq : 1 / ENNReal.ofReal (Real.exp E) =
      ENNReal.ofReal (Real.exp (-2 * u ^ 2 / ((n : ℝ) * (b - a) ^ 2))) := by
    rw [one_div, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos E), ← Real.exp_neg, hE_eq]
    congr 2; ring
  rwa [hdiv_eq] at hle_div

open Classical in
lemma mc_exp_max_upper
    (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K)) [IsMarkovKernel stepK]
    (θ₀ : Fin inst.K → ℝ) (n0 N : ℕ)
    (Δ : Step inst.K → ℝ) (hΔ_meas : Measurable Δ)
    {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hone : ∀ θ : Fin inst.K → ℝ,
      ∫⁻ z, ENNReal.ofReal (Real.exp (c * Δ z)) ∂(stepK θ) ≤ 1) :
    inst.mcMeasure stepK θ₀
      {ω | ∃ n, n0 ≤ n ∧ n ≤ N ∧ h ≤ ∑ k ∈ Finset.Ico n0 n, Δ (ω (k + 1))} ≤
      ENNReal.ofReal (Real.exp (-c * h)) := by
  -- Stopped multiplicative supermartingale at the first time sum ≥ h
  let active : ∀ k : ℕ, Set (Π _ : Finset.Iic k, Step inst.K) := fun k =>
    {p | n0 ≤ k ∧ ∀ r : {r // r ∈ Finset.Icc n0 k},
      ∑ i ∈ (Finset.Ico n0 r.1).attach,
        Δ (p ⟨i.1 + 1, Finset.mem_Iic.mpr (by
          have h1 := Finset.mem_Ico.mp i.2
          have h2 := Finset.mem_Icc.mp r.2
          omega)⟩) < h}
  have hact_meas : ∀ k, MeasurableSet (active k) := fun k => by
    have heq : active k =
        {p | n0 ≤ k} ∩ ⋂ r : {r // r ∈ Finset.Icc n0 k},
          {p : Π _ : Finset.Iic k, Step inst.K |
            ∑ i ∈ (Finset.Ico n0 r.1).attach,
              Δ (p ⟨i.1 + 1, Finset.mem_Iic.mpr (by
                have h1 := Finset.mem_Ico.mp i.2
                have h2 := Finset.mem_Icc.mp r.2
                omega)⟩) < h} := by
      ext p; simp [active]
    rw [heq]
    refine MeasurableSet.inter (MeasurableSet.const _) ?_
    refine MeasurableSet.iInter fun r => ?_
    refine measurableSet_lt ?_ measurable_const
    exact Finset.measurable_sum _ fun i _ => hΔ_meas.comp (measurable_pi_apply _)
  let F : ∀ k : ℕ, (Π _ : Finset.Iic (k + 1), Step inst.K) → ℝ≥0∞ := fun k p =>
    if prefixRestrict (Nat.le_succ k) p ∈ active k then
      ENNReal.ofReal (Real.exp (c * Δ (p ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩)))
    else 1
  have hF_meas : ∀ k, Measurable (F k) := fun k =>
    Measurable.ite
      ((hact_meas k).preimage (measurable_prefixRestrict (Nat.le_succ k)))
      (ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul (hΔ_meas.comp (measurable_pi_apply _)))))
      measurable_const
  have hF_le : ∀ k (p : Π _ : Finset.Iic k, Step inst.K),
      ∫⁻ z, F k (snocIic p z) ∂(stepK (inst.prefixTheta θ₀ k p)) ≤ 1 := by
    intro k p
    have hpre : ∀ z, prefixRestrict (Nat.le_succ k) (snocIic p z) = p := by
      intro z; funext i; simp [prefixRestrict, Preorder.frestrictLe₂, snocIic, Finset.mem_Iic.mp i.2]
    have hnot : ¬ (k + 1 ≤ k) := by omega
    by_cases hp : p ∈ active k
    · have hrew : (fun z => F k (snocIic p z)) =
          fun z => ENNReal.ofReal (Real.exp (c * Δ z)) := by
        funext z; dsimp only [F]; rw [hpre z, if_pos hp]; simp [snocIic, hnot]
      rw [hrew]
      exact hone _
    · have hrew : (fun z => F k (snocIic p z)) = fun _ => 1 := by
        funext z; dsimp only [F]; rw [hpre z, if_neg hp]
      rw [hrew, lintegral_const, measure_univ, one_mul]
  have hprod_le := inst.mc_prod_supermartingale_le_one stepK θ₀ N F hF_meas hF_le
  have hsub : {ω : ℕ → Step inst.K |
        ∃ n, n0 ≤ n ∧ n ≤ N ∧ h ≤ ∑ k ∈ Finset.Ico n0 n, Δ (ω (k + 1))} ⊆
      {ω | ENNReal.ofReal (Real.exp (c * h)) ≤
        ∏ k ∈ Finset.range N, F k (Preorder.frestrictLe (k + 1) ω)} := by
    intro ω hω
    rw [Set.mem_setOf_eq] at hω ⊢
    let P : ℕ → Prop := fun n => n0 ≤ n ∧ n ≤ N ∧ h ≤ ∑ k ∈ Finset.Ico n0 n, Δ (ω (k + 1))
    have hex : ∃ n, P n := hω
    set nstar : ℕ := Nat.find hex
    have hns_spec : P nstar := Nat.find_spec hex
    have hns_min : ∀ r < nstar, ¬ P r := fun r hr => Nat.find_min hex hr
    have hns_gt : n0 < nstar := by
      by_contra hle
      have heq : nstar = n0 := by have := hns_spec.1; omega
      have h0 : ∑ k ∈ Finset.Ico n0 nstar, Δ (ω (k + 1)) = 0 := by rw [heq, Finset.Ico_self, Finset.sum_empty]
      linarith [hns_spec.2.2]
    have hact_eval : ∀ k : ℕ,
        Preorder.frestrictLe k ω ∈ active k ↔
          n0 ≤ k ∧ ∀ r ∈ Finset.Icc n0 k, ∑ i ∈ Finset.Ico n0 r, Δ (ω (i + 1)) < h := by
      intro k
      dsimp only [active]
      constructor
      · rintro ⟨hk1, hk2⟩
        refine ⟨hk1, fun r hr => ?_⟩
        have h2 := hk2 ⟨r, hr⟩
        have hsum_eq : ∑ i ∈ (Finset.Ico n0 r).attach,
            Δ (Preorder.frestrictLe k ω ⟨i.1 + 1, Finset.mem_Iic.mpr (by
              have h1 := Finset.mem_Ico.mp i.2; have h3 := Finset.mem_Icc.mp hr; omega)⟩) =
            ∑ i ∈ Finset.Ico n0 r, Δ (ω (i + 1)) := by
          rw [← Finset.sum_attach (Finset.Ico n0 r) (fun i => Δ (ω (i + 1)))]
          rfl
        rwa [← hsum_eq]
      · rintro ⟨hk1, hk2⟩
        refine ⟨hk1, fun r => ?_⟩
        have h2 := hk2 r.1 r.2
        have hsum_eq : ∑ i ∈ (Finset.Ico n0 r.1).attach,
            Δ (Preorder.frestrictLe k ω ⟨i.1 + 1, Finset.mem_Iic.mpr (by
              have h1 := Finset.mem_Ico.mp i.2; have h3 := Finset.mem_Icc.mp r.2; omega)⟩) =
            ∑ i ∈ Finset.Ico n0 r.1, Δ (ω (i + 1)) := by
          rw [← Finset.sum_attach (Finset.Ico n0 r.1) (fun i => Δ (ω (i + 1)))]
          rfl
        rwa [hsum_eq]
    have hF_eval : ∀ k ∈ Finset.range N,
        F k (Preorder.frestrictLe (k + 1) ω) =
          if n0 ≤ k ∧ k < nstar then ENNReal.ofReal (Real.exp (c * Δ (ω (k + 1)))) else 1 := by
      intro k hk
      dsimp only [F]
      have hpre : prefixRestrict (Nat.le_succ k) (Preorder.frestrictLe (k + 1) ω) =
          Preorder.frestrictLe k ω := rfl
      rw [hpre]
      by_cases hkn : n0 ≤ k ∧ k < nstar
      · have hact_k : Preorder.frestrictLe k ω ∈ active k := by
          rw [hact_eval k]
          refine ⟨hkn.1, fun r hr => ?_⟩
          have hr_lt : r < nstar := by have := (Finset.mem_Icc.mp hr).2; omega
          have hnotP := hns_min r hr_lt
          have hr1 : n0 ≤ r := (Finset.mem_Icc.mp hr).1
          have hr2 : r ≤ N := by have := hns_spec.2.1; omega
          by_contra hge; push_neg at hge
          exact hnotP ⟨hr1, hr2, hge⟩
        rw [if_pos hkn, if_pos hact_k]; rfl
      · have hact_k : Preorder.frestrictLe k ω ∉ active k := by
          rw [hact_eval k]
          intro ⟨hk1, hk2⟩
          have hns_le : nstar ≤ k := by omega
          have hlt := hk2 nstar (Finset.mem_Icc.mpr ⟨hns_spec.1, hns_le⟩)
          linarith [hns_spec.2.2]
        rw [if_neg hkn, if_neg hact_k]
    rw [Finset.prod_congr rfl hF_eval]
    have hprod_eq : ∏ k ∈ Finset.range N,
          (if n0 ≤ k ∧ k < nstar then ENNReal.ofReal (Real.exp (c * Δ (ω (k + 1)))) else 1) =
        ∏ k ∈ Finset.Ico n0 nstar, ENNReal.ofReal (Real.exp (c * Δ (ω (k + 1)))) := by
      rw [← Finset.prod_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      have := hns_spec.2.1
      omega
    rw [hprod_eq, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
        ← Real.exp_sum, ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hns_spec.2.2 hc.le))
  have hmeas_prod : AEMeasurable
      (fun ω => ∏ k ∈ Finset.range N, F k (Preorder.frestrictLe (k + 1) ω))
      (inst.mcMeasure stepK θ₀) :=
    (Finset.measurable_prod _ fun k _ =>
      (hF_meas k).comp (Preorder.measurable_frestrictLe (k + 1))).aemeasurable
  have hmarkov := mul_meas_ge_le_lintegral₀ hmeas_prod (ENNReal.ofReal (Real.exp (c * h)))
  have hmul_le : ENNReal.ofReal (Real.exp (c * h)) *
      inst.mcMeasure stepK θ₀
        {ω | ∃ n, n0 ≤ n ∧ n ≤ N ∧ h ≤ ∑ k ∈ Finset.Ico n0 n, Δ (ω (k + 1))} ≤ 1 :=
    le_trans (mul_le_mul_left' (measure_mono hsub) _) (le_trans hmarkov hprod_le)
  have hpos_e : ENNReal.ofReal (Real.exp (c * h)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hle_div : inst.mcMeasure stepK θ₀
      {ω | ∃ n, n0 ≤ n ∧ n ≤ N ∧ h ≤ ∑ k ∈ Finset.Ico n0 n, Δ (ω (k + 1))} ≤
      1 / ENNReal.ofReal (Real.exp (c * h)) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hpos_e) (Or.inl ENNReal.ofReal_ne_top)).mpr
      (by rwa [mul_comm])
  have hdiv_eq : 1 / ENNReal.ofReal (Real.exp (c * h)) = ENNReal.ofReal (Real.exp (-c * h)) := by
    rw [one_div, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]; congr 2; ring
  rwa [hdiv_eq] at hle_div

-- Order statistics θ_(1), θ_(2), and ‖θ‖_∞ without Finset.Sort

lemma erase_univ_nonempty (a : Fin inst.K) : (Finset.univ.erase a).Nonempty := by
  refine Finset.card_pos.mp ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  have := inst.hK
  omega

def thetaMax1 (θ : Fin inst.K → ℝ) : ℝ :=
  Finset.univ.sup' ⟨inst.arm0, Finset.mem_univ _⟩ θ

def thetaMax2 (θ : Fin inst.K → ℝ) : ℝ :=
  Finset.univ.inf' ⟨inst.arm0, Finset.mem_univ _⟩ fun a =>
    (Finset.univ.erase a).sup' (inst.erase_univ_nonempty a) θ

def thetaNormInf (θ : Fin inst.K → ℝ) : ℝ :=
  Finset.univ.sup' ⟨inst.arm0, Finset.mem_univ _⟩ fun a => |θ a|

private lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x => s.sup' hs (fun i => f i x)) := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    by_cases hs' : s.Nonempty
    · have hrew : (fun x => (insert a s).sup' hs (fun i => f i x)) =
          fun x => max (f a x) (s.sup' hs' (fun i => f i x)) := by
        funext x; exact Finset.sup'_insert hs' _
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hs' fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      subst hs'
      simpa using hf a (Finset.mem_singleton_self a)

private lemma measurable_finset_inf' {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x => s.inf' hs (fun i => f i x)) := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    by_cases hs' : s.Nonempty
    · have hrew : (fun x => (insert a s).inf' hs (fun i => f i x)) =
          fun x => min (f a x) (s.inf' hs' (fun i => f i x)) := by
        funext x; exact Finset.inf'_insert hs' _
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a s)).min
        (ih hs' fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      subst hs'
      simpa using hf a (Finset.mem_singleton_self a)

lemma measurable_thetaMax1 : Measurable inst.thetaMax1 :=
  measurable_finset_sup' Finset.univ ⟨inst.arm0, Finset.mem_univ _⟩
    (fun a (θ : Fin inst.K → ℝ) => θ a) fun a _ => measurable_pi_apply a

lemma measurable_thetaMax2 : Measurable inst.thetaMax2 :=
  measurable_finset_inf' Finset.univ ⟨inst.arm0, Finset.mem_univ _⟩
    (fun a (θ : Fin inst.K → ℝ) => (Finset.univ.erase a).sup' (inst.erase_univ_nonempty a) θ) fun a _ =>
      measurable_finset_sup' (Finset.univ.erase a) (inst.erase_univ_nonempty a)
        (fun b (θ : Fin inst.K → ℝ) => θ b) fun b _ => measurable_pi_apply b

lemma measurable_thetaNormInf : Measurable inst.thetaNormInf :=
  measurable_finset_sup' Finset.univ ⟨inst.arm0, Finset.mem_univ _⟩
    (fun a (θ : Fin inst.K → ℝ) => |θ a|) fun a _ => measurable_abs.comp (measurable_pi_apply a)

lemma le_thetaMax1 (θ : Fin inst.K → ℝ) (a : Fin inst.K) : θ a ≤ inst.thetaMax1 θ :=
  Finset.le_sup' (f := θ) (Finset.mem_univ a)

lemma exists_eq_thetaMax1 (θ : Fin inst.K → ℝ) : ∃ a : Fin inst.K, θ a = inst.thetaMax1 θ := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' ⟨inst.arm0, Finset.mem_univ _⟩ θ
  exact ⟨a, ha.symm⟩

lemma thetaMax2_le_thetaMax1 (θ : Fin inst.K → ℝ) : inst.thetaMax2 θ ≤ inst.thetaMax1 θ := by
  calc inst.thetaMax2 θ
      ≤ (Finset.univ.erase inst.arm0).sup' (inst.erase_univ_nonempty inst.arm0) θ :=
        Finset.inf'_le _ (Finset.mem_univ inst.arm0)
    _ ≤ inst.thetaMax1 θ := Finset.sup'_le _ _ fun b _ => inst.le_thetaMax1 θ b

lemma thetaMax2_eq_sup'_erase {θ : Fin inst.K → ℝ} {a₁ : Fin inst.K}
    (h1 : θ a₁ = inst.thetaMax1 θ) :
    inst.thetaMax2 θ = (Finset.univ.erase a₁).sup' (inst.erase_univ_nonempty a₁) θ := by
  apply le_antisymm
  · exact Finset.inf'_le _ (Finset.mem_univ a₁)
  · refine Finset.le_inf' _ _ fun a _ => ?_
    by_cases ha : a = a₁
    · subst ha; exact le_rfl
    · have hmem : a₁ ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm ha, Finset.mem_univ a₁⟩
      calc (Finset.univ.erase a₁).sup' (inst.erase_univ_nonempty a₁) θ
          ≤ inst.thetaMax1 θ := Finset.sup'_le _ _ fun b _ => inst.le_thetaMax1 θ b
        _ = θ a₁ := h1.symm
        _ ≤ (Finset.univ.erase a).sup' (inst.erase_univ_nonempty a) θ :=
            Finset.le_sup' (f := θ) hmem

lemma exists_distinct_eq_max1_max2 (θ : Fin inst.K → ℝ) :
    ∃ a₁ a₂ : Fin inst.K, a₁ ≠ a₂ ∧ θ a₁ = inst.thetaMax1 θ ∧ θ a₂ = inst.thetaMax2 θ := by
  obtain ⟨a₁, h1⟩ := inst.exists_eq_thetaMax1 θ
  obtain ⟨a₂, ha₂_mem, h2⟩ := Finset.exists_mem_eq_sup' (inst.erase_univ_nonempty a₁) θ
  refine ⟨a₁, a₂, (Finset.mem_erase.mp ha₂_mem).1.symm, h1, ?_⟩
  rw [inst.thetaMax2_eq_sup'_erase h1, h2]

lemma add_le_thetaMax1_add_thetaMax2 (θ : Fin inst.K → ℝ) {a b : Fin inst.K} (hab : a ≠ b) :
    θ a + θ b ≤ inst.thetaMax1 θ + inst.thetaMax2 θ := by
  obtain ⟨a₁, h1⟩ := inst.exists_eq_thetaMax1 θ
  have h2 := inst.thetaMax2_eq_sup'_erase h1
  by_cases ha : a = a₁
  · subst ha
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    have hle_b : θ b ≤ inst.thetaMax2 θ := by rw [h2]; exact Finset.le_sup' (f := θ) hb
    linarith
  · by_cases hb : b = a₁
    · subst hb
      have ha_m : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
      have hle_a : θ a ≤ inst.thetaMax2 θ := by rw [h2]; exact Finset.le_sup' (f := θ) ha_m
      linarith
    · have ha_m : a ∈ Finset.univ.erase a₁ := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
      have hb_m : b ∈ Finset.univ.erase a₁ := Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩
      have hle_a : θ a ≤ inst.thetaMax2 θ := by rw [h2]; exact Finset.le_sup' (f := θ) ha_m
      have hle_b : θ b ≤ inst.thetaMax2 θ := by rw [h2]; exact Finset.le_sup' (f := θ) hb_m
      linarith [inst.thetaMax2_le_thetaMax1 θ]

lemma eq_thetaMax1_of_thetaMax2_lt {θ : Fin inst.K → ℝ} {j : Fin inst.K}
    (hj : inst.thetaMax2 θ < θ j) :
    θ j = inst.thetaMax1 θ ∧ ∀ a : Fin inst.K, a ≠ j → θ a ≤ inst.thetaMax2 θ := by
  obtain ⟨a₁, h1⟩ := inst.exists_eq_thetaMax1 θ
  have hj_eq : j = a₁ := by
    by_contra hne
    have hmem : j ∈ Finset.univ.erase a₁ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩
    have hle : θ j ≤ inst.thetaMax2 θ := by
      rw [inst.thetaMax2_eq_sup'_erase h1]; exact Finset.le_sup' (f := θ) hmem
    linarith
  subst hj_eq
  refine ⟨h1, fun a ha => ?_⟩
  rw [inst.thetaMax2_eq_sup'_erase h1]
  exact Finset.le_sup' (f := θ) (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)

lemma unique_leader_of_thetaMax2_lt {θ : Fin inst.K → ℝ} {j₁ j₂ : Fin inst.K}
    (h1 : inst.thetaMax2 θ < θ j₁) (h2 : inst.thetaMax2 θ < θ j₂) : j₁ = j₂ := by
  by_contra hne
  have hle := (inst.eq_thetaMax1_of_thetaMax2_lt h1).2 j₂ (Ne.symm hne)
  linarith

lemma abs_le_thetaNormInf (θ : Fin inst.K → ℝ) (a : Fin inst.K) : |θ a| ≤ inst.thetaNormInf θ :=
  Finset.le_sup' (f := fun b => |θ b|) (Finset.mem_univ a)

lemma thetaNormInf_nonneg (θ : Fin inst.K → ℝ) : 0 ≤ inst.thetaNormInf θ :=
  le_trans (abs_nonneg (θ inst.arm0)) (inst.abs_le_thetaNormInf θ inst.arm0)

lemma thetaNormInf_le_iff (θ : Fin inst.K → ℝ) (M : ℝ) :
    inst.thetaNormInf θ ≤ M ↔ ∀ a : Fin inst.K, |θ a| ≤ M := by
  unfold thetaNormInf
  simp

lemma thetaMax1_nonneg_of_sum_zero {θ : Fin inst.K → ℝ} (h0 : ∑ a : Fin inst.K, θ a = 0) :
    0 ≤ inst.thetaMax1 θ := by
  by_contra hneg; push_neg at hneg
  have hsum : ∑ a : Fin inst.K, θ a < 0 := by
    simpa using Finset.sum_lt_sum_of_nonempty ⟨inst.arm0, Finset.mem_univ _⟩
      (fun a _ => lt_of_le_of_lt (inst.le_thetaMax1 θ a) hneg)
  linarith

lemma neg_thetaMax2_le_thetaNormInf (θ : Fin inst.K → ℝ) :
    -inst.thetaMax2 θ ≤ inst.thetaNormInf θ := by
  obtain ⟨_, a₂, _, _, h2⟩ := inst.exists_distinct_eq_max1_max2 θ
  rw [← h2]
  have := (abs_le.mp (inst.abs_le_thetaNormInf θ a₂)).1
  linarith

lemma abs_thetaMax2_sub_le (θ₁ θ₂ : Fin inst.K → ℝ) :
    |inst.thetaMax2 θ₁ - inst.thetaMax2 θ₂| ≤ inst.thetaNormInf (fun a => θ₁ a - θ₂ a) := by
  have hone : ∀ u v : Fin inst.K → ℝ,
      inst.thetaMax2 u - inst.thetaMax2 v ≤ inst.thetaNormInf (fun a => u a - v a) := by
    intro u v
    set M := inst.thetaNormInf (fun a => u a - v a)
    have hpt : ∀ a : Fin inst.K, u a ≤ v a + M := fun a => by
      have := (abs_le.mp (inst.abs_le_thetaNormInf (fun b => u b - v b) a)).2
      linarith
    have hle : inst.thetaMax2 u ≤ inst.thetaMax2 v + M := by
      obtain ⟨a, _, ha_eq⟩ := Finset.exists_mem_eq_inf' ⟨inst.arm0, Finset.mem_univ _⟩
        (fun a => (Finset.univ.erase a).sup' (inst.erase_univ_nonempty a) v)
      have hsup : (Finset.univ.erase a).sup' (inst.erase_univ_nonempty a) u ≤
          (Finset.univ.erase a).sup' (inst.erase_univ_nonempty a) v + M :=
        Finset.sup'_le _ _ fun b hb => by linarith [hpt b, Finset.le_sup' (f := v) hb]
      have hinf : inst.thetaMax2 u ≤ (Finset.univ.erase a).sup' (inst.erase_univ_nonempty a) u :=
        Finset.inf'_le (f := fun c => (Finset.univ.erase c).sup' (inst.erase_univ_nonempty c) u)
          (Finset.mem_univ a)
      have hv_eq : inst.thetaMax2 v = (Finset.univ.erase a).sup' (inst.erase_univ_nonempty a) v := ha_eq
      linarith
    linarith
  rw [abs_le]
  constructor
  · have h2 := hone θ₂ θ₁
    have hsym : inst.thetaNormInf (fun a => θ₂ a - θ₁ a) =
        inst.thetaNormInf (fun a => θ₁ a - θ₂ a) := by
      unfold thetaNormInf; refine Finset.sup'_congr _ rfl fun a _ => abs_sub_comm _ _
    linarith
  · exact hone θ₁ θ₂

lemma pairProb_unordered_le_exp (θ : Fin inst.K → ℝ) {a b : Fin inst.K} (hab : a ≠ b) :
    inst.pairProb θ a b + inst.pairProb θ b a ≤
      Real.exp (θ a + θ b - (inst.thetaMax1 θ + inst.thetaMax2 θ)) := by
  rw [inst.pairProb_eq_exp_ratio hab, inst.pairProb_eq_exp_ratio hab.symm, add_comm (θ b) (θ a)]
  set S : ℝ := ∑ i : Fin inst.K, ∑ j : Fin inst.K, if i ≠ j then Real.exp (θ i + θ j) else 0
  have hS_pos : 0 < S := by
    refine lt_of_lt_of_le (Real.exp_pos (θ a + θ b)) ?_
    have hsingle : Real.exp (θ a + θ b) ≤
        ∑ j : Fin inst.K, if a ≠ j then Real.exp (θ a + θ j) else 0 := by
      have h1 := Finset.single_le_sum
        (f := fun j : Fin inst.K => if a ≠ j then Real.exp (θ a + θ j) else 0)
        (fun j _ => by dsimp only; split_ifs <;> positivity) (Finset.mem_univ b)
      simpa [hab] using h1
    refine le_trans hsingle ?_
    exact Finset.single_le_sum
      (f := fun i : Fin inst.K => ∑ j : Fin inst.K, if i ≠ j then Real.exp (θ i + θ j) else 0)
      (fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity) (Finset.mem_univ a)
  obtain ⟨a₁, a₂, hne12, h1, h2⟩ := inst.exists_distinct_eq_max1_max2 θ
  have hS_ge : 2 * Real.exp (inst.thetaMax1 θ + inst.thetaMax2 θ) ≤ S := by
    have hrow1 : Real.exp (θ a₁ + θ a₂) ≤
        ∑ j : Fin inst.K, if a₁ ≠ j then Real.exp (θ a₁ + θ j) else 0 := by
      have := Finset.single_le_sum
        (f := fun j : Fin inst.K => if a₁ ≠ j then Real.exp (θ a₁ + θ j) else 0)
        (fun j _ => by dsimp only; split_ifs <;> positivity) (Finset.mem_univ a₂)
      simpa [hne12] using this
    have hrow2 : Real.exp (θ a₂ + θ a₁) ≤
        ∑ j : Fin inst.K, if a₂ ≠ j then Real.exp (θ a₂ + θ j) else 0 := by
      have := Finset.single_le_sum
        (f := fun j : Fin inst.K => if a₂ ≠ j then Real.exp (θ a₂ + θ j) else 0)
        (fun j _ => by dsimp only; split_ifs <;> positivity) (Finset.mem_univ a₁)
      simpa [hne12.symm] using this
    have hpair : ({a₁, a₂} : Finset (Fin inst.K)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hpair
      (f := fun i : Fin inst.K => ∑ j : Fin inst.K, if i ≠ j then Real.exp (θ i + θ j) else 0)
      (fun i _ _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity)
    rw [Finset.sum_pair hne12] at hsum2
    rw [← h1, ← h2]
    have heq2 : θ a₂ + θ a₁ = θ a₁ + θ a₂ := add_comm _ _
    rw [heq2] at hrow2
    linarith
  calc Real.exp (θ a + θ b) / S + Real.exp (θ a + θ b) / S
      = (2 * Real.exp (θ a + θ b)) / S := by ring
    _ ≤ (2 * Real.exp (θ a + θ b)) / (2 * Real.exp (inst.thetaMax1 θ + inst.thetaMax2 θ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hS_ge
    _ = Real.exp (θ a + θ b - (inst.thetaMax1 θ + inst.thetaMax2 θ)) := by
        rw [Real.exp_sub]; field_simp [(Real.exp_pos _).ne']

lemma thetaMax2_zero : inst.thetaMax2 0 = 0 := by
  unfold thetaMax2
  simp

-- Section 3.1: Uniformly Drifting Energy Ψ and Inactive-Pair Suppression (Lemmas 3.2 & 3.3)

def Psi (θ : Fin inst.K → ℝ) : ℝ := ∑ a : Fin inst.K, inst.armMean a * θ a

def c0_psi : ℝ := inst.DeltaMin ^ 4 / 128

def C1_psi : ℝ := 2 * (inst.K : ℝ) / (inst.s * inst.DeltaMin ^ 2) +
    10 * inst.Lambda / (inst.c0_psi * inst.η)

def Nmax (M : ℝ) : ℕ := Nat.ceil (inst.C1_psi * M)

lemma c0_psi_pos : 0 < inst.c0_psi := by
  unfold c0_psi; have := inst.DeltaMin_pos; positivity

lemma C1_psi_pos : 0 < inst.C1_psi := by
  unfold C1_psi
  have hK := inst.K_cast_pos
  have hs := inst.s_pos
  have hD := inst.DeltaMin_pos
  have hc0 := inst.c0_psi_pos
  have hη := inst.hη_pos
  have hΛ : 0 ≤ inst.Lambda := ENNReal.toReal_nonneg
  have h1 : 0 < 2 * (inst.K : ℝ) / (inst.s * inst.DeltaMin ^ 2) := by positivity
  have h2 : 0 ≤ 10 * inst.Lambda / (inst.c0_psi * inst.η) := by positivity
  linarith

lemma Nmax_pos {M : ℝ} (hM : 0 < M) : 1 ≤ inst.Nmax M :=
  Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos inst.C1_psi_pos hM)).ne'

lemma Psi_stepDelta_eq {z : Step inst.K} (hne : z.1.1 ≠ z.1.2) :
    inst.Psi (inst.stepDelta z) =
      inst.s * (inst.armMean z.1.1 - inst.armMean z.1.2) * (z.2.1 - z.2.2) := by
  unfold Psi stepDelta
  have hterm : ∀ a : Fin inst.K,
      inst.armMean a *
        ((if a = z.1.1 then inst.s * (z.2.1 - z.2.2) else 0) -
         (if a = z.1.2 then inst.s * (z.2.1 - z.2.2) else 0)) =
      (if a = z.1.1 then inst.armMean z.1.1 * (inst.s * (z.2.1 - z.2.2)) else 0) +
      (if a = z.1.2 then inst.armMean z.1.2 * (-inst.s * (z.2.1 - z.2.2)) else 0) := by
    intro a
    by_cases h1 : a = z.1.1
    · subst h1; simp [hne]
    · by_cases h2 : a = z.1.2
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

lemma Psi_trajTheta (ω : ℕ → Step inst.K) (n : ℕ) :
    inst.Psi (inst.trajTheta 0 ω n) = ∑ k ∈ Finset.range n, inst.Psi (inst.stepDelta (ω (k + 1))) := by
  unfold Psi
  simp_rw [inst.trajTheta_eq_sum, Pi.zero_apply, zero_add, Finset.mul_sum]
  exact Finset.sum_comm

lemma Psi_le_K_mul_normInf (θ : Fin inst.K → ℝ) :
    inst.Psi θ ≤ (inst.K : ℝ) * inst.thetaNormInf θ := by
  unfold Psi
  calc ∑ a : Fin inst.K, inst.armMean a * θ a
      ≤ ∑ a : Fin inst.K, |inst.armMean a * θ a| := Finset.sum_le_sum fun a _ => le_abs_self _
    _ ≤ ∑ _a : Fin inst.K, inst.thetaNormInf θ := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul]
        calc |inst.armMean a| * |θ a|
            ≤ 1 * inst.thetaNormInf θ :=
              mul_le_mul (inst.abs_armMean_le_one a) (inst.abs_le_thetaNormInf θ a)
                (abs_nonneg _) zero_le_one
          _ = inst.thetaNormInf θ := one_mul _
    _ = (inst.K : ℝ) * inst.thetaNormInf θ := by simp

-- Lemma 3.2: Uniformly Positive Drift of Ψ and Ball-Exit Bound
open Classical in
theorem psi_ball_exit_bound {M : ℝ} (hM : 0 < M) :
    inst.jumpMeasure 0 {ω | ∃ n ≥ inst.Nmax M, inst.thetaNormInf (inst.trajTheta 0 ω n) ≤ M} ≤
      ENNReal.ofReal ((1 / (1 - Real.exp (-inst.c0_psi))) *
        Real.exp (-10 * inst.Lambda / inst.η * M)) := by
  let Δ : Step inst.K → ℝ := fun z =>
    if inst.ValidStep z ∧ z.1.1 ≠ z.1.2 then inst.Psi (inst.stepDelta z) else 0
  have hΔ_meas : Measurable Δ := by
    have hm1 : MeasurableSet {z : Step inst.K | inst.ValidStep z ∧ z.1.1 ≠ z.1.2} := by
      have hm_ne : MeasurableSet {z : Step inst.K | z.1.1 ≠ z.1.2} := by
        have heq : {z : Step inst.K | z.1.1 ≠ z.1.2} =
            (⋃ c : Fin inst.K, ((fun z : Step inst.K => z.1.1) ⁻¹' {c}) ∩
              ((fun z : Step inst.K => z.1.2) ⁻¹' {c}))ᶜ := by
          ext z; simp [eq_comm]
        rw [heq]
        exact (MeasurableSet.iUnion fun c =>
          ((measurableSet_singleton c).preimage (measurable_fst.comp measurable_fst)).inter
            ((measurableSet_singleton c).preimage (measurable_snd.comp measurable_fst))).compl
      exact inst.measurableSet_validStep.inter hm_ne
    have hPsi_m : Measurable (fun z : Step inst.K => inst.Psi (inst.stepDelta z)) :=
      Finset.measurable_sum _ fun a _ => measurable_const.mul (inst.measurable_stepDelta a)
    exact Measurable.ite hm1 hPsi_m measurable_const
  have hΔ_bdd_all : ∀ z : Step inst.K, Δ z ∈ Set.Icc (-4 * inst.s) (4 * inst.s) := by
    intro z
    dsimp only [Δ]
    by_cases hz : inst.ValidStep z ∧ z.1.1 ≠ z.1.2
    · rw [if_pos hz, inst.Psi_stepDelta_eq hz.2]
      have h1 : |inst.armMean z.1.1 - inst.armMean z.1.2| ≤ 2 := by
        calc |inst.armMean z.1.1 - inst.armMean z.1.2|
            ≤ |inst.armMean z.1.1| + |inst.armMean z.1.2| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (inst.abs_armMean_le_one _) (inst.abs_armMean_le_one _)
          _ = 2 := by norm_num
      have h2 : |z.2.1 - z.2.2| ≤ 2 := by
        have hv1 := abs_le.mpr hz.1.1
        have hv2 := abs_le.mpr hz.1.2
        calc |z.2.1 - z.2.2| ≤ |z.2.1| + |z.2.2| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add hv1 hv2
          _ = 2 := by norm_num
      have habs : |inst.s * (inst.armMean z.1.1 - inst.armMean z.1.2) * (z.2.1 - z.2.2)| ≤
          4 * inst.s := by
        rw [abs_mul, abs_mul, abs_of_pos inst.s_pos]
        calc inst.s * |inst.armMean z.1.1 - inst.armMean z.1.2| * |z.2.1 - z.2.2|
            ≤ inst.s * 2 * 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 inst.s_pos.le) h2 (abs_nonneg _)
                (mul_nonneg inst.s_pos.le (by norm_num))
          _ = 4 * inst.s := by ring
      have := abs_le.mp habs
      exact ⟨by linarith, by linarith⟩
    · rw [if_neg hz]; exact ⟨by linarith [inst.s_pos], by linarith [inst.s_pos]⟩
  have hΔ_mean : ∀ θ : Fin inst.K → ℝ,
      inst.s * inst.DeltaMin ^ 2 ≤ ∫ z, Δ z ∂(inst.jumpStepKernel θ) := by
    intro θ
    have hint_ij : ∀ i j : Fin inst.K,
        Integrable (fun p : ℝ × ℝ => Δ ((i, j), p)) ((inst.ν i).prod (inst.ν j)) := fun i j =>
      Integrable.of_bound
        (hΔ_meas.comp measurable_prodMk_left).aestronglyMeasurable (4 * inst.s)
        (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_le]
          have := hΔ_bdd_all ((i, j), p)
          exact ⟨by linarith [this.1], this.2⟩)
    rw [jumpStepKernel, inst.weightedStepKernel_apply,
        inst.integral_weightedStepMeasure _ _ inst.pairProb_nonneg
          (fun _ _ => inferInstance) θ hΔ_meas hint_ij]
    have hterm_ge : ∀ i j : Fin inst.K,
        inst.pairProb θ i j * (inst.s * inst.DeltaMin ^ 2) ≤
          inst.pairProb θ i j * ∫ p : ℝ × ℝ, Δ ((i, j), p) ∂((inst.ν i).prod (inst.ν j)) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [pairProb]
      · refine mul_le_mul_of_nonneg_left ?_ (inst.pairProb_nonneg θ i j)
        have heq_ae : ∫ p : ℝ × ℝ, Δ ((i, j), p) ∂((inst.ν i).prod (inst.ν j)) =
            ∫ p : ℝ × ℝ, inst.s * (inst.armMean i - inst.armMean j) * (p.1 - p.2)
              ∂((inst.ν i).prod (inst.ν j)) := by
          refine integral_congr_ae ?_
          filter_upwards [inst.ae_prod_mem_Icc i j] with p hp
          dsimp only [Δ]
          rw [if_pos ⟨hp, hij⟩, inst.Psi_stepDelta_eq hij]
        rw [heq_ae, integral_const_mul,
            integral_sub (inst.integrable_fst_prod i j) (inst.integrable_snd_prod i j)]
        have hfst : ∫ p : ℝ × ℝ, p.1 ∂((inst.ν i).prod (inst.ν j)) = inst.armMean i := by
          rw [integral_prod _ (inst.integrable_fst_prod i j)]; simp [armMean]
        have hsnd : ∫ p : ℝ × ℝ, p.2 ∂((inst.ν i).prod (inst.ν j)) = inst.armMean j := by
          rw [integral_prod _ (inst.integrable_snd_prod i j)]; simp [armMean]
        rw [hfst, hsnd]
        have hsq : inst.DeltaMin ^ 2 ≤ (inst.armMean i - inst.armMean j) ^ 2 := by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hgap := inst.DeltaMin_le hlt
            nlinarith [inst.DeltaMin_pos]
          · have hgap := inst.DeltaMin_le hgt
            nlinarith [inst.DeltaMin_pos]
        calc inst.s * inst.DeltaMin ^ 2
            ≤ inst.s * (inst.armMean i - inst.armMean j) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq inst.s_pos.le
          _ = inst.s * (inst.armMean i - inst.armMean j) * (inst.armMean i - inst.armMean j) := by
              ring
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm_ge i j
    simp_rw [← Finset.sum_mul] at hsum
    rw [inst.sum_pairProb θ, one_mul] at hsum
    exact hsum
  -- Tail bound for each n ≥ Nmax M
  have htail_n : ∀ n : ℕ, inst.Nmax M ≤ n →
      inst.jumpMeasure 0 {ω | inst.thetaNormInf (inst.trajTheta 0 ω n) ≤ M} ≤
        ENNReal.ofReal (Real.exp (-inst.c0_psi * (n : ℝ))) := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans (inst.Nmax_pos hM) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge : inst.C1_psi * M ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
    have hKM_le : (inst.K : ℝ) * M ≤ (1 / 2) * inst.s * inst.DeltaMin ^ 2 * (n : ℝ) := by
      have hC1_ge : 2 * (inst.K : ℝ) / (inst.s * inst.DeltaMin ^ 2) ≤ inst.C1_psi := by
        unfold C1_psi
        have hc0 := inst.c0_psi_pos
        have hη := inst.hη_pos
        have hΛ : 0 ≤ inst.Lambda := ENNReal.toReal_nonneg
        have : 0 ≤ 10 * inst.Lambda / (inst.c0_psi * inst.η) := by positivity
        linarith
      have hmul : (2 * (inst.K : ℝ) / (inst.s * inst.DeltaMin ^ 2)) * M ≤ (n : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right hC1_ge hM.le) hn_ge
      have hsD2 : 0 < inst.s * inst.DeltaMin ^ 2 := mul_pos inst.s_pos (sq_pos_of_pos inst.DeltaMin_pos)
      have hmul2 := mul_le_mul_of_nonneg_left hmul hsD2.le
      have hcancel : inst.s * inst.DeltaMin ^ 2 *
          (2 * (inst.K : ℝ) / (inst.s * inst.DeltaMin ^ 2) * M) = 2 * (inst.K : ℝ) * M := by
        have hs := inst.s_pos.ne'; have hD := inst.DeltaMin_pos.ne'
        field_simp [hs, hD]
      linarith
    have hsub_ae : inst.jumpMeasure 0 {ω | inst.thetaNormInf (inst.trajTheta 0 ω n) ≤ M} ≤
        inst.jumpMeasure 0 {ω | ∑ k ∈ Finset.range n, Δ (ω (k + 1)) ≤
          (n : ℝ) * (inst.s * inst.DeltaMin ^ 2) - (1 / 2) * inst.s * inst.DeltaMin ^ 2 * (n : ℝ)} := by
      refine measure_mono_ae ?_
      filter_upwards [inst.jump_ae_validTraj 0, inst.jump_ae_nonDiag 0] with ω hv hnd hω
      change ∑ k ∈ Finset.range n, Δ (ω (k + 1)) ≤ _
      have hsum_eq : ∑ k ∈ Finset.range n, Δ (ω (k + 1)) = inst.Psi (inst.trajTheta 0 ω n) := by
        rw [inst.Psi_trajTheta]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [Δ]
        rw [if_pos ⟨hv (k + 1), hnd k⟩]
      rw [hsum_eq]
      have hpsi_le : inst.Psi (inst.trajTheta 0 ω n) ≤ (inst.K : ℝ) * M :=
        le_trans (inst.Psi_le_K_mul_normInf _)
          (mul_le_mul_of_nonneg_left hω inst.K_cast_pos.le)
      linarith
    have haz := inst.mc_azuma_hoeffding_lower inst.jumpStepKernel 0 n hn1 Δ hΔ_meas
      (a := -4 * inst.s) (b := 4 * inst.s)
      (μ_lo := inst.s * inst.DeltaMin ^ 2)
      (u := (1 / 2) * inst.s * inst.DeltaMin ^ 2 * (n : ℝ))
      (by linarith [inst.s_pos])
      (by have := inst.s_pos; have := inst.DeltaMin_pos; positivity)
      (fun _ => Eventually.of_forall hΔ_bdd_all) hΔ_mean
    have hexp_eq : -2 * ((1 / 2) * inst.s * inst.DeltaMin ^ 2 * (n : ℝ)) ^ 2 /
        ((n : ℝ) * (4 * inst.s - -4 * inst.s) ^ 2) = -inst.c0_psi * (n : ℝ) := by
      unfold c0_psi
      have hs := inst.s_pos.ne'
      field_simp [hs, hn_pos.ne']
      ring
    rw [hexp_eq] at haz
    exact le_trans hsub_ae haz
  -- Union bound over n = Nmax M + k (k : ℕ)
  have hunion : {ω : ℕ → Step inst.K |
        ∃ n ≥ inst.Nmax M, inst.thetaNormInf (inst.trajTheta 0 ω n) ≤ M} =
      ⋃ k : ℕ, {ω | inst.thetaNormInf (inst.trajTheta 0 ω (inst.Nmax M + k)) ≤ M} := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn, hle⟩; exact ⟨n - inst.Nmax M, by rwa [Nat.add_sub_of_le hn]⟩
    · rintro ⟨k, hle⟩; exact ⟨inst.Nmax M + k, Nat.le_add_right _ _, hle⟩
  rw [hunion]
  refine le_trans (measure_iUnion_le _) ?_
  refine le_trans (ENNReal.tsum_le_tsum fun k => htail_n (inst.Nmax M + k) (Nat.le_add_right _ _)) ?_
  set r : ℝ := Real.exp (-inst.c0_psi)
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr inst.c0_psi_pos)
  have hterm_eq : ∀ k : ℕ,
      ENNReal.ofReal (Real.exp (-inst.c0_psi * ((inst.Nmax M + k : ℕ) : ℝ))) =
        ENNReal.ofReal (Real.exp (-inst.c0_psi * (inst.Nmax M : ℝ)) * r ^ k) := fun k => by
    congr 1
    dsimp only [r]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  simp_rw [hterm_eq]
  have hsum_r : Summable (fun k : ℕ => Real.exp (-inst.c0_psi * (inst.Nmax M : ℝ)) * r ^ k) :=
    (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_r,
      tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1]
  refine ENNReal.ofReal_le_ofReal ?_
  have hN_exp : Real.exp (-inst.c0_psi * (inst.Nmax M : ℝ)) ≤
      Real.exp (-10 * inst.Lambda / inst.η * M) := by
    refine Real.exp_le_exp.mpr ?_
    have hn_ge : inst.C1_psi * M ≤ (inst.Nmax M : ℝ) := Nat.le_ceil _
    have hC1_ge : 10 * inst.Lambda / (inst.c0_psi * inst.η) ≤ inst.C1_psi := by
      unfold C1_psi
      have h1 : 0 ≤ 2 * (inst.K : ℝ) / (inst.s * inst.DeltaMin ^ 2) := by
        have := inst.K_cast_pos; have := inst.s_pos; have := inst.DeltaMin_pos; positivity
      linarith
    have hmul : (10 * inst.Lambda / (inst.c0_psi * inst.η)) * M ≤ (inst.Nmax M : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hC1_ge hM.le) hn_ge
    have hmul2 := mul_le_mul_of_nonneg_left hmul inst.c0_psi_pos.le
    have hcancel : inst.c0_psi * (10 * inst.Lambda / (inst.c0_psi * inst.η) * M) =
        10 * inst.Lambda / inst.η * M := by
      field_simp [inst.c0_psi_pos.ne', inst.hη_pos.ne']
    have hneg_eq : -10 * inst.Lambda / inst.η * M = -(10 * inst.Lambda / inst.η * M) := by ring
    linarith
  have hdenom_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  calc Real.exp (-inst.c0_psi * (inst.Nmax M : ℝ)) * (1 - r)⁻¹
      ≤ Real.exp (-10 * inst.Lambda / inst.η * M) * (1 - r)⁻¹ :=
        mul_le_mul_of_nonneg_right hN_exp (inv_nonneg.mpr hdenom_pos.le)
    _ = (1 / (1 - Real.exp (-inst.c0_psi))) * Real.exp (-10 * inst.Lambda / inst.η * M) := by
        dsimp only [r]; ring

-- Inactive pairs and bad events (Lemma 3.3)

def isInactivePair (M δ₀ : ℝ) (a b : Fin inst.K) (θ : Fin inst.K → ℝ) : Prop :=
  θ a + θ b ≤ inst.thetaMax1 θ + inst.thetaMax2 θ - δ₀ * M

abbrev isUnorderedPair (a b : Fin inst.K) (z : Step inst.K) : Prop :=
  (z.1.1 = a ∧ z.1.2 = b) ∨ (z.1.1 = b ∧ z.1.2 = a)

def badEvent1 (M : ℝ) : Set (ℕ → Step inst.K) :=
  {ω | ∃ n ≥ inst.Nmax M, inst.thetaNormInf (inst.trajTheta 0 ω n) ≤ M}

open Classical in
def badEvent2 (M δ₀ : ℝ) : Set (ℕ → Step inst.K) :=
  {ω | ∃ a b : Fin inst.K, a < b ∧
    δ₀ * M / inst.B ≤
      ∑ k ∈ Finset.range (inst.Nmax M),
        if inst.isInactivePair M δ₀ a b (inst.trajTheta 0 ω k) ∧
          inst.isUnorderedPair a b (ω (k + 1)) then (1 : ℝ) else 0}

def badEvent (M δ₀ : ℝ) : Set (ℕ → Step inst.K) :=
  inst.badEvent1 M ∪ inst.badEvent2 M δ₀

def Mstar (δ₀ : ℝ) : ℝ :=
  max 1 (2 * (Real.log (max 1 (3 * (inst.C1_psi + 1) * inst.B / δ₀)) + 1) / δ₀)

lemma Mstar_ge_one (δ₀ : ℝ) : 1 ≤ inst.Mstar δ₀ := le_max_left _ _

lemma strictPairs_card : inst.strictPairs.card = Nat.choose inst.K 2 := by
  have hbi : inst.strictPairs =
      Finset.univ.biUnion fun j : Fin inst.K =>
        (Finset.univ.filter (fun i : Fin inst.K => i < j)).map
          ⟨fun i => (i, j), fun _ _ h => (Prod.mk.inj h).1⟩ := by
    ext ⟨i, j⟩
    simp [strictPairs]
  rw [hbi, Finset.card_biUnion]
  · simp only [Finset.card_map]
    have hcard_j : ∀ j : Fin inst.K, (Finset.univ.filter (fun i : Fin inst.K => i < j)).card = j.1 := by
      intro j
      have heq : (Finset.univ.filter (fun i : Fin inst.K => i < j)).map
          ⟨Fin.val, Fin.val_injective⟩ = Finset.range j.1 := by
        ext n
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Finset.mem_range]
        constructor
        · rintro ⟨i, hij, rfl⟩; exact hij
        · intro hn; exact ⟨⟨n, lt_trans hn j.2⟩, hn, rfl⟩
      rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, heq, Finset.card_range]
    simp_rw [hcard_j]
    have hsum_fin : ∑ j : Fin inst.K, j.1 = ∑ j ∈ Finset.range inst.K, j := by
      rw [← Fin.sum_univ_eq_sum_range (fun n => n)]
    rw [hsum_fin, Finset.sum_range_id, Nat.choose_two_right]
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩
    rcases hp2 with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).2.symm

-- Lemma 3.3: Inactive-Pair Suppression
open Classical in
theorem inactive_pair_suppression {δ₀ M : ℝ} (hδ₀ : 0 < δ₀) (hM : inst.Mstar δ₀ ≤ M) :
    inst.jumpMeasure 0 (inst.badEvent M δ₀) ≤
      ENNReal.ofReal ((1 / (1 - Real.exp (-inst.c0_psi))) *
          Real.exp (-10 * inst.Lambda / inst.η * M)) +
      ENNReal.ofReal ((Nat.choose inst.K 2 : ℝ) *
          Real.exp (-(δ₀ ^ 2 / (2 * inst.B)) * M ^ 2)) := by
  have hM1 : 1 ≤ M := le_trans (inst.Mstar_ge_one δ₀) hM
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have h1 := inst.psi_ball_exit_bound hM_pos
  -- Bound badEvent2 via union bound over strictPairs and Lemma 1.5
  have h2_pair : ∀ p ∈ inst.strictPairs,
      inst.jumpMeasure 0
        {ω | δ₀ * M / inst.B ≤ ∑ k ∈ Finset.range (inst.Nmax M),
          if inst.isInactivePair M δ₀ p.1 p.2 (inst.trajTheta 0 ω k) ∧
            inst.isUnorderedPair p.1 p.2 (ω (k + 1)) then (1 : ℝ) else 0} ≤
        ENNReal.ofReal (Real.exp (-(δ₀ ^ 2 / (2 * inst.B)) * M ^ 2)) := by
    intro p hp
    have hab : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : p.1 ≠ p.2 := ne_of_lt hab
    set K_c : ℝ := max 1 (3 * (inst.C1_psi + 1) * inst.B / δ₀)
    have hKc_ge1 : 1 ≤ K_c := le_max_left _ _
    have hKc_ge : 3 * (inst.C1_psi + 1) * inst.B / δ₀ ≤ K_c := le_max_right _ _
    have hN_le : (inst.Nmax M : ℝ) ≤ (inst.C1_psi + 1) * M := by
      have hceil : (inst.Nmax M : ℝ) < inst.C1_psi * M + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg inst.C1_psi_pos.le hM_pos.le)
      nlinarith
    have hlog_le : Real.log K_c + 1 ≤ δ₀ * M / 2 := by
      have hM_ge2 : 2 * (Real.log K_c + 1) / δ₀ ≤ M := le_trans (le_max_right _ _) hM
      have hmul := mul_le_mul_of_nonneg_left hM_ge2 hδ₀.le
      have hcancel : δ₀ * (2 * (Real.log K_c + 1) / δ₀) = 2 * (Real.log K_c + 1) := by
        field_simp [hδ₀.ne']
      linarith
    have hKc_lt_exp : K_c < Real.exp (δ₀ * M / 2) := by
      rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one hKc_ge1)]
      exact Real.exp_lt_exp.mpr (by linarith)
    set prob : ℝ := Real.exp (-δ₀ * M)
    set q : ℝ := δ₀ * M / inst.B
    have hq_pos : 0 < q := div_pos (mul_pos hδ₀ hM_pos) inst.B_pos
    have hratio_le : Real.exp 1 * (inst.Nmax M : ℝ) * prob / q ≤ Real.exp (-δ₀ * M / 2) := by
      have h1_le : Real.exp 1 * (inst.Nmax M : ℝ) / q ≤ K_c := by
        have he3 : Real.exp 1 ≤ 3 := exp_one_lt_three.le
        have hnum : Real.exp 1 * (inst.Nmax M : ℝ) ≤ 3 * ((inst.C1_psi + 1) * M) :=
          mul_le_mul he3 hN_le (Nat.cast_nonneg _) (by norm_num)
        calc Real.exp 1 * (inst.Nmax M : ℝ) / q
            ≤ 3 * ((inst.C1_psi + 1) * M) / (δ₀ * M / inst.B) :=
              div_le_div_of_nonneg_right hnum hq_pos.le
          _ = 3 * (inst.C1_psi + 1) * inst.B / δ₀ := by field_simp [hδ₀.ne', hM_pos.ne', inst.B_pos.ne']
          _ ≤ K_c := hKc_ge
      calc Real.exp 1 * (inst.Nmax M : ℝ) * prob / q
          = (Real.exp 1 * (inst.Nmax M : ℝ) / q) * Real.exp (-δ₀ * M) := by ring
        _ ≤ K_c * Real.exp (-δ₀ * M) :=
            mul_le_mul_of_nonneg_right h1_le (Real.exp_pos _).le
        _ ≤ Real.exp (δ₀ * M / 2) * Real.exp (-δ₀ * M) :=
            mul_le_mul_of_nonneg_right hKc_lt_exp.le (Real.exp_pos _).le
        _ = Real.exp (-δ₀ * M / 2) := by rw [← Real.exp_add]; congr 1; ring
    have hNp_lt_q : (inst.Nmax M : ℝ) * prob < q := by
      have hlt1 : Real.exp 1 * (inst.Nmax M : ℝ) * prob / q < 1 :=
        lt_of_le_of_lt hratio_le (Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hδ₀ hM_pos]))
      have hlt2 : Real.exp 1 * ((inst.Nmax M : ℝ) * prob) < q := by
        have := (div_lt_one hq_pos).mp hlt1; linarith
      have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hnn : 0 ≤ (inst.Nmax M : ℝ) * prob := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
      nlinarith
    let A : ∀ k : ℕ, Set (Π _ : Finset.Iic k, Step inst.K) := fun k =>
      {h | inst.isInactivePair M δ₀ p.1 p.2 (inst.prefixTheta 0 k h)}
    let E : ∀ k : ℕ, Set (Π _ : Finset.Iic (k + 1), Step inst.K) := fun k =>
      {h | inst.isUnorderedPair p.1 p.2 (h ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩)}
    have hA_meas : ∀ k, MeasurableSet (A k) := fun k => by
      dsimp only [A, isInactivePair]
      refine measurableSet_le ?_ ?_
      · exact ((measurable_pi_apply p.1).comp (inst.measurable_prefixTheta 0 k)).add
          ((measurable_pi_apply p.2).comp (inst.measurable_prefixTheta 0 k))
      · exact ((inst.measurable_thetaMax1.comp (inst.measurable_prefixTheta 0 k)).add
          (inst.measurable_thetaMax2.comp (inst.measurable_prefixTheta 0 k))).sub measurable_const
    have hm_pair : MeasurableSet {z : Step inst.K | inst.isUnorderedPair p.1 p.2 z} := by
      dsimp only [isUnorderedPair]
      exact (((measurableSet_singleton p.1).preimage (measurable_fst.comp measurable_fst)).inter
          ((measurableSet_singleton p.2).preimage (measurable_snd.comp measurable_fst))).union
        (((measurableSet_singleton p.2).preimage (measurable_fst.comp measurable_fst)).inter
          ((measurableSet_singleton p.1).preimage (measurable_snd.comp measurable_fst)))
    have hE_meas : ∀ k, MeasurableSet (E k) := fun k =>
      hm_pair.preimage (measurable_pi_apply _)
    have hcond : ∀ k < inst.Nmax M, ∀ h ∈ A k,
        inst.jumpStepKernel (inst.prefixTheta 0 k h) {z | snocIic h z ∈ E k} ≤
          ENNReal.ofReal prob := by
      intro k _ h hh
      set θ := inst.prefixTheta 0 k h
      have hnot : ¬ (k + 1 ≤ k) := by omega
      have hset_eq : {z : Step inst.K | snocIic h z ∈ E k} =
          {z : Step inst.K | inst.isUnorderedPair p.1 p.2 z} := by
        ext z; simp only [Set.mem_setOf_eq, E, snocIic, dif_neg hnot]
      rw [hset_eq, ← lintegral_indicator_one hm_pair, jumpStepKernel, inst.weightedStepKernel_apply]
      rw [inst.lintegral_weightedStepMeasure _ _ (fun _ _ => inferInstance) θ
            (f := {z : Step inst.K | inst.isUnorderedPair p.1 p.2 z}.indicator (1 : Step inst.K → ℝ≥0∞))
            (measurable_const.indicator hm_pair)]
      have hinner : ∀ i j : Fin inst.K,
          ∫⁻ _r, {z : Step inst.K | inst.isUnorderedPair p.1 p.2 z}.indicator 1 ((i, j), _r)
            ∂((inst.ν i).prod (inst.ν j)) =
          if (i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1) then 1 else 0 := fun i j => by
        by_cases hcond_ij : (i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1)
        · rw [if_pos hcond_ij]
          have h1 : ∀ r : ℝ × ℝ,
              {z : Step inst.K | inst.isUnorderedPair p.1 p.2 z}.indicator (1 : Step inst.K → ℝ≥0∞) ((i, j), r) = 1 :=
            fun r => Set.indicator_of_mem (show ((i, j), r) ∈ {z : Step inst.K | inst.isUnorderedPair p.1 p.2 z} from hcond_ij) _
          simp_rw [h1]; rw [lintegral_const, measure_univ, one_mul]
        · rw [if_neg hcond_ij]
          have h0 : ∀ r : ℝ × ℝ,
              {z : Step inst.K | inst.isUnorderedPair p.1 p.2 z}.indicator (1 : Step inst.K → ℝ≥0∞) ((i, j), r) = 0 :=
            fun r => Set.indicator_of_notMem (show ((i, j), r) ∉ {z : Step inst.K | inst.isUnorderedPair p.1 p.2 z} from hcond_ij) _
          simp_rw [h0]; simp
      simp_rw [hinner]
      have hsum_pair : ∑ i : Fin inst.K, ∑ j : Fin inst.K,
          ENNReal.ofReal (inst.pairProb θ i j) *
            (if (i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1) then (1 : ℝ≥0∞) else 0) =
          ENNReal.ofReal (inst.pairProb θ p.1 p.2 + inst.pairProb θ p.2 p.1) := by
        have hpt : ∀ i j : Fin inst.K,
            ENNReal.ofReal (inst.pairProb θ i j) *
              (if (i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1) then (1 : ℝ≥0∞) else 0) =
            (if i = p.1 ∧ j = p.2 then ENNReal.ofReal (inst.pairProb θ p.1 p.2) else 0) +
            (if i = p.2 ∧ j = p.1 then ENNReal.ofReal (inst.pairProb θ p.2 p.1) else 0) := by
          intro i j
          by_cases h1 : i = p.1 ∧ j = p.2
          · rcases h1 with ⟨rfl, rfl⟩; simp [hne]
          · by_cases h2 : i = p.2 ∧ j = p.1
            · rcases h2 with ⟨rfl, rfl⟩; simp [hne.symm]
            · simp [h1, h2]
        simp_rw [hpt, Finset.sum_add_distrib]
        have hS1 : ∑ i : Fin inst.K, ∑ j : Fin inst.K,
            (if i = p.1 ∧ j = p.2 then ENNReal.ofReal (inst.pairProb θ p.1 p.2) else 0) =
            ENNReal.ofReal (inst.pairProb θ p.1 p.2) := by
          have hrow : ∀ i : Fin inst.K,
              ∑ j : Fin inst.K,
                (if i = p.1 ∧ j = p.2 then ENNReal.ofReal (inst.pairProb θ p.1 p.2) else 0) =
              if i = p.1 then ENNReal.ofReal (inst.pairProb θ p.1 p.2) else 0 := fun i => by
            by_cases hi : i = p.1
            · subst hi; simp [Finset.sum_ite_eq']
            · simp [hi]
          simp_rw [hrow]; rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ p.1)]
        have hS2 : ∑ i : Fin inst.K, ∑ j : Fin inst.K,
            (if i = p.2 ∧ j = p.1 then ENNReal.ofReal (inst.pairProb θ p.2 p.1) else 0) =
            ENNReal.ofReal (inst.pairProb θ p.2 p.1) := by
          have hrow : ∀ i : Fin inst.K,
              ∑ j : Fin inst.K,
                (if i = p.2 ∧ j = p.1 then ENNReal.ofReal (inst.pairProb θ p.2 p.1) else 0) =
              if i = p.2 then ENNReal.ofReal (inst.pairProb θ p.2 p.1) else 0 := fun i => by
            by_cases hi : i = p.2
            · subst hi; simp [Finset.sum_ite_eq']
            · simp [hi]
          simp_rw [hrow]; rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ p.2)]
        rw [hS1, hS2, ENNReal.ofReal_add (inst.pairProb_nonneg θ _ _) (inst.pairProb_nonneg θ _ _)]
      rw [hsum_pair]
      refine ENNReal.ofReal_le_ofReal ?_
      refine le_trans (inst.pairProb_unordered_le_exp θ hne) (Real.exp_le_exp.mpr ?_)
      have hact : θ p.1 + θ p.2 ≤ inst.thetaMax1 θ + inst.thetaMax2 θ - δ₀ * M := hh
      linarith
    have hbin := inst.mc_adapted_binomial_tail inst.jumpStepKernel 0 (inst.Nmax M)
      (inst.Nmax_pos hM_pos) (Real.exp_pos _) hNp_lt_q A E hA_meas hE_meas hcond
    have hle_bin : inst.jumpMeasure 0
        {ω : ℕ → Step inst.K | q ≤ ∑ k ∈ Finset.range (inst.Nmax M),
          if inst.isInactivePair M δ₀ p.1 p.2 (inst.trajTheta 0 ω k) ∧
            inst.isUnorderedPair p.1 p.2 (ω (k + 1)) then (1 : ℝ) else 0} ≤
        ENNReal.ofReal ((Real.exp 1 * (inst.Nmax M : ℝ) * prob / q) ^ q) := by
      rw [jumpMeasure]
      refine le_trans (measure_mono ?_) hbin
      intro ω hω
      rw [Set.mem_setOf_eq] at hω ⊢
      refine le_trans hω (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
      have hiff : (inst.isInactivePair M δ₀ p.1 p.2 (inst.trajTheta 0 ω k) ∧
          inst.isUnorderedPair p.1 p.2 (ω (k + 1))) ↔
          (Preorder.frestrictLe k ω ∈ A k ∧ Preorder.frestrictLe (k + 1) ω ∈ E k) := by
        simp only [A, E, Set.mem_setOf_eq, inst.prefixTheta_frestrictLe, Preorder.frestrictLe_apply]
      by_cases h1 : inst.isInactivePair M δ₀ p.1 p.2 (inst.trajTheta 0 ω k) ∧
          inst.isUnorderedPair p.1 p.2 (ω (k + 1))
      · rw [if_pos h1, if_pos (hiff.mp h1)]
      · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]
    refine le_trans hle_bin (ENNReal.ofReal_le_ofReal ?_)
    calc (Real.exp 1 * (inst.Nmax M : ℝ) * prob / q) ^ q
        ≤ (Real.exp (-δ₀ * M / 2)) ^ q :=
          Real.rpow_le_rpow (by positivity) hratio_le hq_pos.le
      _ = Real.exp (-(δ₀ ^ 2 / (2 * inst.B)) * M ^ 2) := by
          rw [← Real.exp_mul]; congr 1; dsimp only [q]; ring
  have h2_union : inst.badEvent2 M δ₀ =
      ⋃ p ∈ inst.strictPairs,
        {ω | δ₀ * M / inst.B ≤ ∑ k ∈ Finset.range (inst.Nmax M),
          if inst.isInactivePair M δ₀ p.1 p.2 (inst.trajTheta 0 ω k) ∧
            inst.isUnorderedPair p.1 p.2 (ω (k + 1)) then (1 : ℝ) else 0} := by
    ext ω
    simp only [badEvent2, Set.mem_setOf_eq, Set.mem_iUnion, strictPairs, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.exists, exists_prop]
  have h2 : inst.jumpMeasure 0 (inst.badEvent2 M δ₀) ≤
      ENNReal.ofReal ((Nat.choose inst.K 2 : ℝ) *
        Real.exp (-(δ₀ ^ 2 / (2 * inst.B)) * M ^ 2)) := by
    rw [h2_union]
    refine le_trans (measure_biUnion_finset_le _ _) ?_
    refine le_trans (Finset.sum_le_sum h2_pair) ?_
    rw [Finset.sum_const, inst.strictPairs_card, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact le_trans (measure_union_le _ _) (add_le_add h1 h2)

-- Deterministic displacement bound on badEvent2ᶜ (second part of Lemma 3.3)
open Classical in
lemma inactive_displacement_le {M δ₀ : ℝ} {ω : ℕ → Step inst.K}
    (hv : inst.ValidTraj ω) (hnot2 : ω ∉ inst.badEvent2 M δ₀)
    {a b : Fin inst.K} (hab : a ≠ b)
    (S : Finset ℕ) (hSN : ∀ k ∈ S, k < inst.Nmax M)
    (hinact : ∀ k ∈ S, inst.isInactivePair M δ₀ a b (inst.trajTheta 0 ω k)) :
    ∑ k ∈ S, (if inst.isUnorderedPair a b (ω (k + 1)) then |inst.stepDelta (ω (k + 1)) a| else 0) ≤
      δ₀ * M := by
  have hlt_cnt : ∑ k ∈ Finset.range (inst.Nmax M),
      (if inst.isInactivePair M δ₀ a b (inst.trajTheta 0 ω k) ∧
        inst.isUnorderedPair a b (ω (k + 1)) then (1 : ℝ) else 0) < δ₀ * M / inst.B := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · by_contra hge; push_neg at hge
      exact hnot2 ⟨a, b, hlt, hge⟩
    · by_contra hge; push_neg at hge
      have hsym : ∑ k ∈ Finset.range (inst.Nmax M),
          (if inst.isInactivePair M δ₀ b a (inst.trajTheta 0 ω k) ∧
            inst.isUnorderedPair b a (ω (k + 1)) then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.range (inst.Nmax M),
          (if inst.isInactivePair M δ₀ a b (inst.trajTheta 0 ω k) ∧
            inst.isUnorderedPair a b (ω (k + 1)) then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : inst.isInactivePair M δ₀ b a (inst.trajTheta 0 ω k) ↔
            inst.isInactivePair M δ₀ a b (inst.trajTheta 0 ω k) := by
          unfold isInactivePair; rw [add_comm]
        have h2 : inst.isUnorderedPair b a (ω (k + 1)) ↔
            inst.isUnorderedPair a b (ω (k + 1)) := by
          unfold isUnorderedPair; exact or_comm
        simp [h1, h2]
      exact hnot2 ⟨b, a, hgt, hsym ▸ hge⟩
  have hsub : S ⊆ Finset.range (inst.Nmax M) := fun k hk => Finset.mem_range.mpr (hSN k hk)
  calc ∑ k ∈ S, (if inst.isUnorderedPair a b (ω (k + 1)) then |inst.stepDelta (ω (k + 1)) a| else 0)
      ≤ ∑ k ∈ S, (if inst.isInactivePair M δ₀ a b (inst.trajTheta 0 ω k) ∧
          inst.isUnorderedPair a b (ω (k + 1)) then inst.B else 0) := by
        refine Finset.sum_le_sum fun k hk => ?_
        by_cases hp : inst.isUnorderedPair a b (ω (k + 1))
        · rw [if_pos hp, if_pos ⟨hinact k hk, hp⟩]
          exact inst.abs_stepDelta_le (hv (k + 1)) a
        · rw [if_neg hp, if_neg (fun h => hp h.2)]
    _ ≤ ∑ k ∈ Finset.range (inst.Nmax M),
        (if inst.isInactivePair M δ₀ a b (inst.trajTheta 0 ω k) ∧
          inst.isUnorderedPair a b (ω (k + 1)) then inst.B else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by
          split_ifs <;> linarith [inst.B_pos]
    _ = inst.B * ∑ k ∈ Finset.range (inst.Nmax M),
        (if inst.isInactivePair M δ₀ a b (inst.trajTheta 0 ω k) ∧
          inst.isUnorderedPair a b (ω (k + 1)) then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    _ ≤ inst.B * (δ₀ * M / inst.B) := mul_le_mul_of_nonneg_left hlt_cnt.le inst.B_pos.le
    _ = δ₀ * M := by field_simp [inst.B_pos.ne']

-- Section 3.2: The Stochastic Running-Record Invariant (Lemma 3.4)

def runningRecord (ω : ℕ → Step inst.K) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    fun k => -inst.thetaMax2 (inst.trajTheta 0 ω k)

lemma runningRecord_zero (ω : ℕ → Step inst.K) : inst.runningRecord ω 0 = 0 := by
  unfold runningRecord
  simp [trajTheta, inst.thetaMax2_zero]

lemma neg_thetaMax2_le_runningRecord (ω : ℕ → Step inst.K) {k n : ℕ} (hkn : k ≤ n) :
    -inst.thetaMax2 (inst.trajTheta 0 ω k) ≤ inst.runningRecord ω n :=
  Finset.le_sup' (f := fun r => -inst.thetaMax2 (inst.trajTheta 0 ω r))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))

lemma runningRecord_nonneg (ω : ℕ → Step inst.K) (n : ℕ) : 0 ≤ inst.runningRecord ω n := by
  have := inst.neg_thetaMax2_le_runningRecord ω (Nat.zero_le n)
  simpa [trajTheta, inst.thetaMax2_zero] using this

lemma runningRecord_mono (ω : ℕ → Step inst.K) {m n : ℕ} (hmn : m ≤ n) :
    inst.runningRecord ω m ≤ inst.runningRecord ω n :=
  Finset.sup'_le _ _ fun _ hk =>
    inst.neg_thetaMax2_le_runningRecord ω (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hmn)

lemma runningRecord_le_max_normInf (ω : ℕ → Step inst.K) {n : ℕ} {M : ℝ}
    (hM : ∀ k ≤ n, inst.thetaNormInf (inst.trajTheta 0 ω k) ≤ M) :
    inst.runningRecord ω n ≤ M :=
  Finset.sup'_le _ _ fun k hk =>
    le_trans (inst.neg_thetaMax2_le_thetaNormInf _)
      (hM k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

lemma measurable_runningRecord (n : ℕ) : Measurable (fun ω => inst.runningRecord ω n) :=
  measurable_finset_sup' (Finset.range (n + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    (fun k ω => -inst.thetaMax2 (inst.trajTheta 0 ω k))
    fun k _ => (inst.measurable_thetaMax2.comp (inst.measurable_trajTheta 0 k)).neg

-- Lemma 3.4: Running-Record Invariant and Shell Lower Bounds
open Classical in
theorem running_record_invariant {M δ₀ m : ℝ} (hδ₀ : 0 < δ₀) (hM : 0 < M)
    {ω : ℕ → Step inst.K} (hv : inst.ValidTraj ω) (hnotB : ω ∉ inst.badEvent M δ₀)
    {σ : ℕ} (hDσ : m ≤ inst.Dgap (inst.trajTheta 0 ω σ))
    (hnorm : ∀ n ≤ σ, inst.thetaNormInf (inst.trajTheta 0 ω n) ≤ M) :
    let E₀ : ℝ := (inst.K : ℝ) * δ₀ * M + 2 * inst.B
    σ < inst.Nmax M ∧
    (∀ n ≤ σ, ∀ a : Fin inst.K,
      -inst.runningRecord ω n - (inst.K : ℝ) * δ₀ * M - inst.B ≤ inst.trajTheta 0 ω n a) ∧
    (∀ n ≤ σ, inst.thetaNormInf (inst.trajTheta 0 ω n) ≤
      ((inst.K : ℝ) - 1) * (inst.runningRecord ω n + E₀)) ∧
    (m / (inst.K : ℝ) - E₀ ≤ inst.runningRecord ω σ) ∧
    (∀ M' : ℝ, (∃ n ≤ σ, M' ≤ inst.thetaNormInf (inst.trajTheta 0 ω n)) →
      M' / ((inst.K : ℝ) - 1) - E₀ ≤ inst.runningRecord ω σ) := by
  have hnot1 : ω ∉ inst.badEvent1 M := fun h => hnotB (Or.inl h)
  have hnot2 : ω ∉ inst.badEvent2 M δ₀ := fun h => hnotB (Or.inr h)
  -- (1) σ < Nmax M
  have hσ_lt : σ < inst.Nmax M := by
    by_contra hge; push_neg at hge
    exact hnot1 ⟨σ, hge, hnorm σ le_rfl⟩
  -- (2) Lower bound on θ_n(a)
  have h2 : ∀ n ≤ σ, ∀ a : Fin inst.K,
      -inst.runningRecord ω n - (inst.K : ℝ) * δ₀ * M - inst.B ≤ inst.trajTheta 0 ω n a := by
    intro n hn a
    let S := (Finset.range (n + 1)).filter fun k =>
      -inst.runningRecord ω k - δ₀ * M ≤ inst.trajTheta 0 ω k a
    have h0S : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range, Nat.succ_pos, true_and,
        inst.runningRecord_zero, trajTheta, Pi.zero_apply]
      nlinarith [mul_pos hδ₀ hM]
    let n0 := S.max' ⟨0, h0S⟩
    have hn0_mem : n0 ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hn0_le : n0 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hn0_mem).1)
    have hn0_ge : -inst.runningRecord ω n0 - δ₀ * M ≤ inst.trajTheta 0 ω n0 a :=
      (Finset.mem_filter.mp hn0_mem).2
    by_cases heq : n0 = n
    · rw [heq] at hn0_ge
      have hK1 : (1 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast (by have := inst.hK; omega : 1 ≤ inst.K)
      have hδM : 0 ≤ δ₀ * M := mul_nonneg hδ₀.le hM.le
      nlinarith [inst.B_pos]
    · have hn0_lt : n0 < n := lt_of_le_of_ne hn0_le heq
      have hmid_inact : ∀ k ∈ Finset.Ico (n0 + 1) n, ∀ b : Fin inst.K, b ≠ a →
          inst.isInactivePair M δ₀ a b (inst.trajTheta 0 ω k) := by
        intro k hk b hba
        have hk1 : n0 < k := by have := (Finset.mem_Ico.mp hk).1; omega
        have hk2 : k ≤ n := (Finset.mem_Ico.mp hk).2.le
        have hnotS : k ∉ S := fun hmem => absurd (Finset.le_max' S k hmem) (not_le.mpr hk1)
        have hlt_a : inst.trajTheta 0 ω k a < -inst.runningRecord ω k - δ₀ * M := by
          by_contra hge; push_neg at hge
          exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk2), hge⟩)
        have hle_R : -inst.runningRecord ω k ≤ inst.thetaMax2 (inst.trajTheta 0 ω k) := by
          have := inst.neg_thetaMax2_le_runningRecord ω (k := k) (n := k) le_rfl; linarith
        have hle_b : inst.trajTheta 0 ω k b ≤ inst.thetaMax1 (inst.trajTheta 0 ω k) :=
          inst.le_thetaMax1 _ b
        unfold isInactivePair; linarith
      -- Decompose θ_n(a) - θ_{n0+1}(a) over inactive pairs {a, b}
      have hdiff_tail : |inst.trajTheta 0 ω n a - inst.trajTheta 0 ω (n0 + 1) a| ≤
          ((inst.K : ℝ) - 1) * δ₀ * M := by
        have htel : inst.trajTheta 0 ω n a - inst.trajTheta 0 ω (n0 + 1) a =
            ∑ k ∈ Finset.Ico (n0 + 1) n, inst.stepDelta (ω (k + 1)) a := by
          rw [inst.trajTheta_eq_sum, inst.trajTheta_eq_sum, Pi.zero_apply, zero_add, zero_add]
          have hsplit := Finset.sum_range_add_sum_Ico (f := fun k => inst.stepDelta (ω (k + 1)) a)
            (Nat.succ_le_of_lt hn0_lt)
          linarith
        rw [htel]
        have hpt : ∀ k ∈ Finset.Ico (n0 + 1) n,
            |inst.stepDelta (ω (k + 1)) a| ≤
              ∑ b ∈ Finset.univ.erase a,
                if inst.isUnorderedPair a b (ω (k + 1)) then |inst.stepDelta (ω (k + 1)) a| else 0 := by
          intro k _
          by_cases hdiag : (ω (k + 1)).1.1 = (ω (k + 1)).1.2
          · rw [inst.stepDelta_diag hdiag a, abs_zero]
            exact Finset.sum_nonneg fun b _ => by split_ifs <;> positivity
          · by_cases h1 : (ω (k + 1)).1.1 = a
            · have hb_mem : (ω (k + 1)).1.2 ∈ Finset.univ.erase a :=
                Finset.mem_erase.mpr ⟨by rw [← h1]; exact Ne.symm hdiag, Finset.mem_univ _⟩
              have hpair : inst.isUnorderedPair a (ω (k + 1)).1.2 (ω (k + 1)) := Or.inl ⟨h1, rfl⟩
              have hsing := Finset.single_le_sum
                (f := fun b => if inst.isUnorderedPair a b (ω (k + 1)) then |inst.stepDelta (ω (k + 1)) a| else 0)
                (fun b _ => by dsimp only; split_ifs <;> positivity) hb_mem
              simpa [hpair] using hsing
            · by_cases h2 : (ω (k + 1)).1.2 = a
              · have hb_mem : (ω (k + 1)).1.1 ∈ Finset.univ.erase a :=
                  Finset.mem_erase.mpr ⟨by rw [← h2]; exact hdiag, Finset.mem_univ _⟩
                have hpair : inst.isUnorderedPair a (ω (k + 1)).1.1 (ω (k + 1)) := Or.inr ⟨rfl, h2⟩
                have hsing := Finset.single_le_sum
                  (f := fun b => if inst.isUnorderedPair a b (ω (k + 1)) then |inst.stepDelta (ω (k + 1)) a| else 0)
                  (fun b _ => by dsimp only; split_ifs <;> positivity) hb_mem
                simpa [hpair] using hsing
              · rw [inst.stepDelta_of_ne (Ne.symm h1) (Ne.symm h2), abs_zero]
                exact Finset.sum_nonneg fun b _ => by split_ifs <;> positivity
        calc |∑ k ∈ Finset.Ico (n0 + 1) n, inst.stepDelta (ω (k + 1)) a|
            ≤ ∑ k ∈ Finset.Ico (n0 + 1) n, |inst.stepDelta (ω (k + 1)) a| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Ico (n0 + 1) n, ∑ b ∈ Finset.univ.erase a,
                if inst.isUnorderedPair a b (ω (k + 1)) then |inst.stepDelta (ω (k + 1)) a| else 0 :=
              Finset.sum_le_sum hpt
          _ = ∑ b ∈ Finset.univ.erase a, ∑ k ∈ Finset.Ico (n0 + 1) n,
                if inst.isUnorderedPair a b (ω (k + 1)) then |inst.stepDelta (ω (k + 1)) a| else 0 :=
              Finset.sum_comm
          _ ≤ ∑ _b ∈ Finset.univ.erase a, δ₀ * M := by
              refine Finset.sum_le_sum fun b hb => ?_
              have hba : b ≠ a := (Finset.mem_erase.mp hb).1
              exact inst.inactive_displacement_le hv hnot2 hba.symm (Finset.Ico (n0 + 1) n)
                (fun k hk => lt_trans (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hn) hσ_lt)
                (fun k hk => hmid_inact k hk b hba)
          _ = ((inst.K : ℝ) - 1) * δ₀ * M := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  Nat.cast_sub (by have := inst.hK; omega : 1 ≤ inst.K), Nat.cast_one]
              ring
      have hstep0 : |inst.trajTheta 0 ω (n0 + 1) a - inst.trajTheta 0 ω n0 a| ≤ inst.B := by
        simp only [trajTheta, add_sub_cancel_left]
        exact inst.abs_stepDelta_le (hv (n0 + 1)) a
      have hR_mono : inst.runningRecord ω n0 ≤ inst.runningRecord ω n :=
        inst.runningRecord_mono ω hn0_le
      have htail1 := (abs_le.mp hdiff_tail).1
      have hstep1 := (abs_le.mp hstep0).1
      linarith
  set E₀ : ℝ := (inst.K : ℝ) * δ₀ * M + 2 * inst.B
  have h2E : ∀ n ≤ σ, ∀ a : Fin inst.K, -(inst.runningRecord ω n + E₀) ≤ inst.trajTheta 0 ω n a :=
    fun n hn a => by linarith [h2 n hn a, inst.B_pos]
  -- (3) ‖θ_n‖_∞ ≤ (K - 1)(R_n + E₀)
  have h3 : ∀ n ≤ σ, inst.thetaNormInf (inst.trajTheta 0 ω n) ≤
      ((inst.K : ℝ) - 1) * (inst.runningRecord ω n + E₀) := by
    intro n hn
    rw [inst.thetaNormInf_le_iff]
    intro a
    have hsum0 := inst.sum_trajTheta (θ₀ := 0) (by simp) ω n
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hsum0
    have hupper : inst.trajTheta 0 ω n a ≤ ((inst.K : ℝ) - 1) * (inst.runningRecord ω n + E₀) := by
      have hsum_er : ∑ b ∈ Finset.univ.erase a, -(inst.runningRecord ω n + E₀) ≤
          ∑ b ∈ Finset.univ.erase a, inst.trajTheta 0 ω n b :=
        Finset.sum_le_sum fun b _ => h2E n hn b
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by have := inst.hK; omega : 1 ≤ inst.K), Nat.cast_one] at hsum_er
      linarith
    have hK2 : (1 : ℝ) ≤ (inst.K : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
      linarith
    have hRnn : 0 ≤ inst.runningRecord ω n + E₀ := by
      have := inst.runningRecord_nonneg ω n
      have := inst.K_cast_pos; have := inst.B_pos; positivity
    rw [abs_le]
    exact ⟨by nlinarith [h2E n hn a], hupper⟩
  -- (4a) R_σ ≥ m / K - E₀
  have h4a : m / (inst.K : ℝ) - E₀ ≤ inst.runningRecord ω σ := by
    set S := Finset.univ.filter (fun j : Fin inst.K => inst.arm0 < j)
    have hSne : S.Nonempty := ⟨inst.arm1, by simp [S, arm0, arm1]⟩
    obtain ⟨j, _, hj_eq⟩ := Finset.exists_mem_eq_sup' hSne (inst.trajTheta 0 ω σ)
    have hgap : m ≤ inst.trajTheta 0 ω σ j - inst.trajTheta 0 ω σ inst.arm0 := by
      unfold Dgap at hDσ; linarith
    have hj_le : inst.trajTheta 0 ω σ j ≤ ((inst.K : ℝ) - 1) * (inst.runningRecord ω σ + E₀) :=
      le_trans (le_abs_self _) (le_trans (inst.abs_le_thetaNormInf _ j) (h3 σ le_rfl))
    have h0_ge : -(inst.runningRecord ω σ + E₀) ≤ inst.trajTheta 0 ω σ inst.arm0 :=
      h2E σ le_rfl inst.arm0
    have hm_le : m ≤ (inst.K : ℝ) * (inst.runningRecord ω σ + E₀) := by linarith
    have hdiv := (div_le_iff₀ inst.K_cast_pos).mpr (by linarith : m ≤ (inst.runningRecord ω σ + E₀) * (inst.K : ℝ))
    linarith
  -- (4b) Shell lower bound
  have h4b : ∀ M' : ℝ, (∃ n ≤ σ, M' ≤ inst.thetaNormInf (inst.trajTheta 0 ω n)) →
      M' / ((inst.K : ℝ) - 1) - E₀ ≤ inst.runningRecord ω σ := by
    rintro M' ⟨n, hn, hMn⟩
    have hK1_pos : (0 : ℝ) < (inst.K : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
      linarith
    have hle1 : M' ≤ ((inst.K : ℝ) - 1) * (inst.runningRecord ω n + E₀) :=
      le_trans hMn (h3 n hn)
    have hle2 : M' ≤ ((inst.K : ℝ) - 1) * (inst.runningRecord ω σ + E₀) :=
      le_trans hle1 (mul_le_mul_of_nonneg_left (by linarith [inst.runningRecord_mono ω hn]) hK1_pos.le)
    have hdiv := (div_le_iff₀ hK1_pos).mpr (by linarith : M' ≤ (inst.runningRecord ω σ + E₀) * ((inst.K : ℝ) - 1))
    linarith
  exact ⟨hσ_lt, h2, h3, h4a, h4b⟩

-- Section 3.3: One-Step MGF Bounds for the Four Building-Block Supermartingales (Lemma 3.5)

private lemma lintegral_exp_swap_eq_pairMGF (i j : Fin inst.K) (u : ℝ) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (-u * (p.2 - p.1))) ∂((inst.ν j).prod (inst.ν i)) =
      ENNReal.ofReal (inst.pairMGF i j u) := by
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-u * (p.1 - p.2)))) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul (measurable_fst.sub measurable_snd)))
  have hswap : ((inst.ν j).prod (inst.ν i)).map Prod.swap = (inst.ν i).prod (inst.ν j) :=
    Measure.prod_swap
  have h1 : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (-u * (p.2 - p.1))) ∂((inst.ν j).prod (inst.ν i)) =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (-u * (p.1 - p.2))) ∂((inst.ν i).prod (inst.ν j)) := by
    rw [← hswap, lintegral_map hmeas measurable_swap]
    rfl
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal (inst.integrable_exp_pair i j u)
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  rfl

-- 3.5(1): Filtered leader-stay one-step MGF
lemma jumpStep_stay_mgf_le_one (j : Fin inst.K)
    (hfin : ∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤) (θ : Fin inst.K → ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (-∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j),
      if inst.isUnorderedPair i j z then
        ((inst.lambdaPair i j).toReal / inst.η) * inst.stepDelta z i
      else 0)) ∂(inst.jumpStepKernel θ) ≤ 1 := by
  have hm_pair : ∀ i : Fin inst.K, MeasurableSet {z : Step inst.K | inst.isUnorderedPair i j z} := fun i =>
    (((measurableSet_singleton i).preimage (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_singleton j).preimage (measurable_snd.comp measurable_fst))).union
      (((measurableSet_singleton j).preimage (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_singleton i).preimage (measurable_snd.comp measurable_fst)))
  have hmeas : Measurable (fun z : Step inst.K =>
      ENNReal.ofReal (Real.exp (-∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j),
        if inst.isUnorderedPair i j z then
          ((inst.lambdaPair i j).toReal / inst.η) * inst.stepDelta z i
        else 0))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Finset.measurable_sum _ fun i _ =>
      Measurable.ite (hm_pair i) (measurable_const.mul (inst.measurable_stepDelta i))
        measurable_const).neg)
  rw [jumpStepKernel, inst.weightedStepKernel_apply,
      inst.lintegral_weightedStepMeasure _ _ (fun _ _ => inferInstance) θ hmeas]
  have hinner_le : ∀ a b : Fin inst.K,
      ENNReal.ofReal (inst.pairProb θ a b) *
        (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (-∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j),
          if inst.isUnorderedPair i j ((a, b), p) then
            ((inst.lambdaPair i j).toReal / inst.η) * inst.stepDelta ((a, b), p) i
          else 0)) ∂((inst.ν a).prod (inst.ν b))) ≤
      ENNReal.ofReal (inst.pairProb θ a b) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp [pairProb]
    · refine mul_le_of_le_one_right' ?_
      by_cases h1 : a < j ∧ b = j
      · rcases h1 with ⟨haj, rfl⟩
        have hsum_eq : ∀ p : ℝ × ℝ,
            (-∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < b),
              if inst.isUnorderedPair i b ((a, b), p) then
                ((inst.lambdaPair i b).toReal / inst.η) * inst.stepDelta ((a, b), p) i
              else 0) =
            -(inst.d * (inst.lambdaPair a b).toReal / 2) * (p.1 - p.2) := by
          intro p
          have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < b),
              (if inst.isUnorderedPair i b ((a, b), p) then
                ((inst.lambdaPair i b).toReal / inst.η) * inst.stepDelta ((a, b), p) i
              else 0) =
              if i = a then ((inst.lambdaPair a b).toReal / inst.η) * (inst.s * (p.1 - p.2)) else 0 := by
            intro i hi
            have hib : i < b := (Finset.mem_filter.mp hi).2
            by_cases hia : i = a
            · subst hia
              rw [if_pos (Or.inl ⟨rfl, rfl⟩), if_pos rfl]
              unfold stepDelta; simp [hab]
            · rw [if_neg hia, if_neg]
              rintro (⟨h1, _⟩ | ⟨h1, _⟩)
              · exact hia h1.symm
              · exact hab h1
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
              if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ a, haj⟩)]
          unfold s; field_simp [inst.hη_pos.ne']
        simp_rw [hsum_eq]
        rw [← ofReal_integral_eq_lintegral_ofReal (inst.integrable_exp_pair a b _)
              (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
        change ENNReal.ofReal (inst.pairMGF a b (inst.d * (inst.lambdaPair a b).toReal / 2)) ≤ 1
        rw [(inst.pairMGF_lambdaPair_eq_one (hfin a haj)).2, ENNReal.ofReal_one]
      · by_cases h2 : a = j ∧ b < j
        · rcases h2 with ⟨rfl, hbj⟩
          have hsum_eq : ∀ p : ℝ × ℝ,
              (-∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < a),
                if inst.isUnorderedPair i a ((a, b), p) then
                  ((inst.lambdaPair i a).toReal / inst.η) * inst.stepDelta ((a, b), p) i
                else 0) =
              -(inst.d * (inst.lambdaPair b a).toReal / 2) * (p.2 - p.1) := by
            intro p
            have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < a),
                (if inst.isUnorderedPair i a ((a, b), p) then
                  ((inst.lambdaPair i a).toReal / inst.η) * inst.stepDelta ((a, b), p) i
                else 0) =
                if i = b then ((inst.lambdaPair b a).toReal / inst.η) * (-inst.s * (p.1 - p.2)) else 0 := by
              intro i hi
              have hia : i < a := (Finset.mem_filter.mp hi).2
              by_cases hib : i = b
              · subst hib
                rw [if_pos (Or.inr ⟨rfl, rfl⟩), if_pos rfl]
                unfold stepDelta; simp [Ne.symm hab]
              · rw [if_neg hib, if_neg]
                rintro (⟨h1, _⟩ | ⟨_, h2⟩)
                · exact (ne_of_lt hia) h1.symm
                · exact hib h2.symm
            rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
                if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbj⟩)]
            unfold s; field_simp [inst.hη_pos.ne']; ring
          simp_rw [hsum_eq]
          rw [inst.lintegral_exp_swap_eq_pairMGF b a _,
              (inst.pairMGF_lambdaPair_eq_one (hfin b hbj)).2, ENNReal.ofReal_one]
        · have hzero : ∀ p : ℝ × ℝ,
              (-∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j),
                if inst.isUnorderedPair i j ((a, b), p) then
                  ((inst.lambdaPair i j).toReal / inst.η) * inst.stepDelta ((a, b), p) i
                else 0) = 0 := by
            intro p
            rw [neg_eq_zero]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hij : i < j := (Finset.mem_filter.mp hi).2
            rw [if_neg]
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact h1 ⟨hij, rfl⟩
            · exact h2 ⟨rfl, hij⟩
          simp_rw [hzero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, measure_univ, one_mul]
          exact le_rfl
  calc ∑ a : Fin inst.K, ∑ b : Fin inst.K,
        ENNReal.ofReal (inst.pairProb θ a b) * _
      ≤ ∑ a : Fin inst.K, ∑ b : Fin inst.K, ENNReal.ofReal (inst.pairProb θ a b) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hinner_le a b
    _ = ENNReal.ofReal (∑ a : Fin inst.K, ∑ b : Fin inst.K, inst.pairProb θ a b) := by
        have hrow : ∀ a : Fin inst.K,
            ∑ b : Fin inst.K, ENNReal.ofReal (inst.pairProb θ a b) =
              ENNReal.ofReal (∑ b : Fin inst.K, inst.pairProb θ a b) := fun a =>
          (ENNReal.ofReal_sum_of_nonneg fun b _ => inst.pairProb_nonneg θ a b).symm
        simp_rw [hrow]
        exact (ENNReal.ofReal_sum_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => inst.pairProb_nonneg θ a b).symm
    _ = 1 := by rw [inst.sum_pairProb θ, ENNReal.ofReal_one]

-- 3.5(2): Filtered worse-arm escape one-step MGF
lemma jumpStep_esc_mgf_le_one {j c : Fin inst.K} (hjc : j < c)
    (hfin : inst.lambdaPair j c ≠ ⊤) (θ : Fin inst.K → ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (
      if inst.isUnorderedPair j c z then
        ((inst.lambdaPair j c).toReal / inst.η) * inst.stepDelta z c
      else 0)) ∂(inst.jumpStepKernel θ) ≤ 1 := by
  have hm_pair : MeasurableSet {z : Step inst.K | inst.isUnorderedPair j c z} :=
    (((measurableSet_singleton j).preimage (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_singleton c).preimage (measurable_snd.comp measurable_fst))).union
      (((measurableSet_singleton c).preimage (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_singleton j).preimage (measurable_snd.comp measurable_fst)))
  have hmeas : Measurable (fun z : Step inst.K =>
      ENNReal.ofReal (Real.exp (
        if inst.isUnorderedPair j c z then
          ((inst.lambdaPair j c).toReal / inst.η) * inst.stepDelta z c
        else 0))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (Measurable.ite hm_pair (measurable_const.mul (inst.measurable_stepDelta c)) measurable_const))
  rw [jumpStepKernel, inst.weightedStepKernel_apply,
      inst.lintegral_weightedStepMeasure _ _ (fun _ _ => inferInstance) θ hmeas]
  have hne : j ≠ c := ne_of_lt hjc
  have hinner_le : ∀ a b : Fin inst.K,
      ENNReal.ofReal (inst.pairProb θ a b) *
        (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (
          if inst.isUnorderedPair j c ((a, b), p) then
            ((inst.lambdaPair j c).toReal / inst.η) * inst.stepDelta ((a, b), p) c
          else 0)) ∂((inst.ν a).prod (inst.ν b))) ≤
      ENNReal.ofReal (inst.pairProb θ a b) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp [pairProb]
    · refine mul_le_of_le_one_right' ?_
      by_cases h1 : a = j ∧ b = c
      · rcases h1 with ⟨rfl, rfl⟩
        have heq : ∀ p : ℝ × ℝ,
            (if inst.isUnorderedPair a b ((a, b), p) then
              ((inst.lambdaPair a b).toReal / inst.η) * inst.stepDelta ((a, b), p) b else 0) =
            -(inst.d * (inst.lambdaPair a b).toReal / 2) * (p.1 - p.2) := fun p => by
          rw [if_pos (Or.inl ⟨rfl, rfl⟩)]
          unfold stepDelta s; simp [Ne.symm hab]; field_simp [inst.hη_pos.ne']
        simp_rw [heq]
        rw [← ofReal_integral_eq_lintegral_ofReal (inst.integrable_exp_pair a b _)
              (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
        change ENNReal.ofReal (inst.pairMGF a b (inst.d * (inst.lambdaPair a b).toReal / 2)) ≤ 1
        rw [(inst.pairMGF_lambdaPair_eq_one hfin).2, ENNReal.ofReal_one]
      · by_cases h2 : a = c ∧ b = j
        · rcases h2 with ⟨rfl, rfl⟩
          have heq : ∀ p : ℝ × ℝ,
              (if inst.isUnorderedPair b a ((a, b), p) then
                ((inst.lambdaPair b a).toReal / inst.η) * inst.stepDelta ((a, b), p) a else 0) =
              -(inst.d * (inst.lambdaPair b a).toReal / 2) * (p.2 - p.1) := fun p => by
            rw [if_pos (Or.inr ⟨rfl, rfl⟩)]
            unfold stepDelta s; simp [hab]; field_simp [inst.hη_pos.ne']; ring
          simp_rw [heq]
          rw [inst.lintegral_exp_swap_eq_pairMGF b a _,
              (inst.pairMGF_lambdaPair_eq_one hfin).2, ENNReal.ofReal_one]
        · have hzero : ∀ p : ℝ × ℝ,
              (if inst.isUnorderedPair j c ((a, b), p) then
                ((inst.lambdaPair j c).toReal / inst.η) * inst.stepDelta ((a, b), p) c else 0) = 0 :=
            fun p => if_neg (by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact h1 ⟨rfl, rfl⟩; exact h2 ⟨rfl, rfl⟩)
          simp_rw [hzero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, measure_univ, one_mul]
          exact le_rfl
  calc ∑ a : Fin inst.K, ∑ b : Fin inst.K,
        ENNReal.ofReal (inst.pairProb θ a b) * _
      ≤ ∑ a : Fin inst.K, ∑ b : Fin inst.K, ENNReal.ofReal (inst.pairProb θ a b) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hinner_le a b
    _ = ENNReal.ofReal (∑ a : Fin inst.K, ∑ b : Fin inst.K, inst.pairProb θ a b) := by
        have hrow : ∀ a : Fin inst.K,
            ∑ b : Fin inst.K, ENNReal.ofReal (inst.pairProb θ a b) =
              ENNReal.ofReal (∑ b : Fin inst.K, inst.pairProb θ a b) := fun a =>
          (ENNReal.ofReal_sum_of_nonneg fun b _ => inst.pairProb_nonneg θ a b).symm
        simp_rw [hrow]
        exact (ENNReal.ofReal_sum_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => inst.pairProb_nonneg θ a b).symm
    _ = 1 := by rw [inst.sum_pairProb θ, ENNReal.ofReal_one]

-- 3.5(3): Global order supermartingale one-step MGF
lemma jumpStep_order_mgf_le_one (hΛ : inst.LambdaENN ≠ ⊤) (θ : Fin inst.K → ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp ((inst.lambdaMinAll / ((inst.K : ℝ) * inst.η)) *
      ∑ a : Fin inst.K, ((a.1 + 1 : ℕ) : ℝ) * inst.stepDelta z a)) ∂(inst.jumpStepKernel θ) ≤ 1 := by
  have hmeas : Measurable (fun z : Step inst.K =>
      ENNReal.ofReal (Real.exp ((inst.lambdaMinAll / ((inst.K : ℝ) * inst.η)) *
        ∑ a : Fin inst.K, ((a.1 + 1 : ℕ) : ℝ) * inst.stepDelta z a))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (Finset.measurable_sum _ fun a _ =>
        measurable_const.mul (inst.measurable_stepDelta a))))
  rw [jumpStepKernel, inst.weightedStepKernel_apply,
      inst.lintegral_weightedStepMeasure _ _ (fun _ _ => inferInstance) θ hmeas]
  have hsum_step : ∀ (a b : Fin inst.K) (p : ℝ × ℝ), a ≠ b →
      ∑ r : Fin inst.K, ((r.1 + 1 : ℕ) : ℝ) * inst.stepDelta ((a, b), p) r =
        (((a.1 + 1 : ℕ) : ℝ) - ((b.1 + 1 : ℕ) : ℝ)) * (inst.s * (p.1 - p.2)) := by
    intro a b p hab
    have hpt : ∀ r : Fin inst.K,
        ((r.1 + 1 : ℕ) : ℝ) * inst.stepDelta ((a, b), p) r =
        (if r = a then ((a.1 + 1 : ℕ) : ℝ) * (inst.s * (p.1 - p.2)) else 0) +
        (if r = b then ((b.1 + 1 : ℕ) : ℝ) * (-inst.s * (p.1 - p.2)) else 0) := by
      intro r; unfold stepDelta
      by_cases h1 : r = a
      · subst h1; simp [hab]
      · by_cases h2 : r = b
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp_rw [hpt, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hmgf_le : ∀ {i j : Fin inst.K} (hij : i < j),
      inst.pairMGF i j (inst.d * ((((j.1 : ℝ) - (i.1 : ℝ)) / (inst.K : ℝ)) * inst.lambdaMinAll) / 2) ≤ 1 := by
    intro i j hij
    set v : ℝ := (((j.1 : ℝ) - (i.1 : ℝ)) / (inst.K : ℝ)) * inst.lambdaMinAll
    have hji_pos : (0 : ℝ) < (j.1 : ℝ) - (i.1 : ℝ) := by
      have : i.1 < j.1 := hij; exact sub_pos.mpr (by exact_mod_cast this)
    have hji_le_K : (j.1 : ℝ) - (i.1 : ℝ) ≤ (inst.K : ℝ) := by
      have : j.1 < inst.K := j.2
      have h1 : (j.1 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast this.le
      linarith [Nat.cast_nonneg (α := ℝ) i.1]
    have hv_nn : 0 ≤ v := by
      have := inst.K_cast_pos; have := inst.lambdaMinAll_pos hΛ; positivity
    rw [inst.pairMGF_le_one_iff hij hv_nn]
    have hfrac_le : ((j.1 : ℝ) - (i.1 : ℝ)) / (inst.K : ℝ) ≤ 1 :=
      (div_le_one inst.K_cast_pos).mpr hji_le_K
    have hle_min : v ≤ inst.lambdaMinAll :=
      mul_le_of_le_one_left (inst.lambdaMinAll_pos hΛ).le hfrac_le
    calc ENNReal.ofReal v
        ≤ ENNReal.ofReal inst.lambdaMinAll := ENNReal.ofReal_le_ofReal hle_min
      _ = inst.lambdaMinAllENN := ENNReal.ofReal_toReal (inst.lambdaMinAllENN_ne_top hΛ)
      _ ≤ inst.lambdaPair i j := inst.lambdaMinAllENN_le hij
  have hinner_le : ∀ a b : Fin inst.K,
      ENNReal.ofReal (inst.pairProb θ a b) *
        (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp ((inst.lambdaMinAll / ((inst.K : ℝ) * inst.η)) *
          ∑ r : Fin inst.K, ((r.1 + 1 : ℕ) : ℝ) * inst.stepDelta ((a, b), p) r))
          ∂((inst.ν a).prod (inst.ν b))) ≤
      ENNReal.ofReal (inst.pairProb θ a b) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp [pairProb]
    · refine mul_le_of_le_one_right' ?_
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hexp : ∀ p : ℝ × ℝ,
            (inst.lambdaMinAll / ((inst.K : ℝ) * inst.η)) *
              ∑ r : Fin inst.K, ((r.1 + 1 : ℕ) : ℝ) * inst.stepDelta ((a, b), p) r =
            -(inst.d * ((((b.1 : ℝ) - (a.1 : ℝ)) / (inst.K : ℝ)) * inst.lambdaMinAll) / 2) *
              (p.1 - p.2) := fun p => by
          rw [hsum_step a b p hab]; unfold s; push_cast
          field_simp [inst.K_cast_pos.ne', inst.hη_pos.ne']; ring
        simp_rw [hexp]
        rw [← ofReal_integral_eq_lintegral_ofReal (inst.integrable_exp_pair a b _)
              (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hmgf_le hlt)
      · have hexp : ∀ p : ℝ × ℝ,
            (inst.lambdaMinAll / ((inst.K : ℝ) * inst.η)) *
              ∑ r : Fin inst.K, ((r.1 + 1 : ℕ) : ℝ) * inst.stepDelta ((a, b), p) r =
            -(inst.d * ((((a.1 : ℝ) - (b.1 : ℝ)) / (inst.K : ℝ)) * inst.lambdaMinAll) / 2) *
              (p.2 - p.1) := fun p => by
          rw [hsum_step a b p hab]; unfold s; push_cast
          field_simp [inst.K_cast_pos.ne', inst.hη_pos.ne']; ring
        simp_rw [hexp]
        rw [inst.lintegral_exp_swap_eq_pairMGF b a _, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hmgf_le hgt)
  calc ∑ a : Fin inst.K, ∑ b : Fin inst.K,
        ENNReal.ofReal (inst.pairProb θ a b) * _
      ≤ ∑ a : Fin inst.K, ∑ b : Fin inst.K, ENNReal.ofReal (inst.pairProb θ a b) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hinner_le a b
    _ = ENNReal.ofReal (∑ a : Fin inst.K, ∑ b : Fin inst.K, inst.pairProb θ a b) := by
        have hrow : ∀ a : Fin inst.K,
            ∑ b : Fin inst.K, ENNReal.ofReal (inst.pairProb θ a b) =
              ENNReal.ofReal (∑ b : Fin inst.K, inst.pairProb θ a b) := fun a =>
          (ENNReal.ofReal_sum_of_nonneg fun b _ => inst.pairProb_nonneg θ a b).symm
        simp_rw [hrow]
        exact (ENNReal.ofReal_sum_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => inst.pairProb_nonneg θ a b).symm
    _ = 1 := by rw [inst.sum_pairProb θ, ENNReal.ofReal_one]

-- 3.5(4): Global optimal-arm drop supermartingale one-step MGF
lemma jumpStep_drop1_mgf_le_one (hΛ : inst.LambdaENN ≠ ⊤) (θ : Fin inst.K → ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (-(inst.lambdaMin / inst.η) * inst.stepDelta z inst.arm0))
      ∂(inst.jumpStepKernel θ) ≤ 1 := by
  have hmeas : Measurable (fun z : Step inst.K =>
      ENNReal.ofReal (Real.exp (-(inst.lambdaMin / inst.η) * inst.stepDelta z inst.arm0))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (inst.measurable_stepDelta inst.arm0)))
  rw [jumpStepKernel, inst.weightedStepKernel_apply,
      inst.lintegral_weightedStepMeasure _ _ (fun _ _ => inferInstance) θ hmeas]
  have hmgf_le : ∀ {j : Fin inst.K} (hj : inst.arm0 < j),
      inst.pairMGF inst.arm0 j (inst.d * inst.lambdaMin / 2) ≤ 1 := by
    intro j hj
    rw [inst.pairMGF_le_one_iff hj (inst.lambdaMin_pos hΛ).le]
    unfold lambdaMin
    rw [ENNReal.ofReal_toReal (inst.lambdaMinENN_ne_top hΛ)]
    exact inst.lambdaMinENN_le hj
  have hinner_le : ∀ a b : Fin inst.K,
      ENNReal.ofReal (inst.pairProb θ a b) *
        (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp
          (-(inst.lambdaMin / inst.η) * inst.stepDelta ((a, b), p) inst.arm0))
          ∂((inst.ν a).prod (inst.ν b))) ≤
      ENNReal.ofReal (inst.pairProb θ a b) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp [pairProb]
    · refine mul_le_of_le_one_right' ?_
      by_cases ha : a = inst.arm0
      · subst ha
        have hb : inst.arm0 < b := inst.arm0_lt_of_ne (Ne.symm hab)
        have hexp : ∀ p : ℝ × ℝ,
            -(inst.lambdaMin / inst.η) * inst.stepDelta ((inst.arm0, b), p) inst.arm0 =
            -(inst.d * inst.lambdaMin / 2) * (p.1 - p.2) := fun p => by
          unfold stepDelta s; simp [hab]; field_simp [inst.hη_pos.ne']
        simp_rw [hexp]
        rw [← ofReal_integral_eq_lintegral_ofReal (inst.integrable_exp_pair inst.arm0 b _)
              (Eventually.of_forall fun _ => (Real.exp_pos _).le), ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hmgf_le hb)
      · by_cases hb : b = inst.arm0
        · subst hb
          have ha' : inst.arm0 < a := inst.arm0_lt_of_ne ha
          have hexp : ∀ p : ℝ × ℝ,
              -(inst.lambdaMin / inst.η) * inst.stepDelta ((a, inst.arm0), p) inst.arm0 =
              -(inst.d * inst.lambdaMin / 2) * (p.2 - p.1) := fun p => by
            unfold stepDelta s; simp [Ne.symm ha]; field_simp [inst.hη_pos.ne']; ring
          simp_rw [hexp]
          rw [inst.lintegral_exp_swap_eq_pairMGF inst.arm0 a _, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hmgf_le ha')
        · have hzero : ∀ p : ℝ × ℝ,
              -(inst.lambdaMin / inst.η) * inst.stepDelta ((a, b), p) inst.arm0 = 0 := fun p => by
            rw [inst.stepDelta_of_ne (Ne.symm ha) (Ne.symm hb), mul_zero]
          simp_rw [hzero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, measure_univ, one_mul]
          exact le_rfl
  calc ∑ a : Fin inst.K, ∑ b : Fin inst.K,
        ENNReal.ofReal (inst.pairProb θ a b) * _
      ≤ ∑ a : Fin inst.K, ∑ b : Fin inst.K, ENNReal.ofReal (inst.pairProb θ a b) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hinner_le a b
    _ = ENNReal.ofReal (∑ a : Fin inst.K, ∑ b : Fin inst.K, inst.pairProb θ a b) := by
        have hrow : ∀ a : Fin inst.K,
            ∑ b : Fin inst.K, ENNReal.ofReal (inst.pairProb θ a b) =
              ENNReal.ofReal (∑ b : Fin inst.K, inst.pairProb θ a b) := fun a =>
          (ENNReal.ofReal_sum_of_nonneg fun b _ => inst.pairProb_nonneg θ a b).symm
        simp_rw [hrow]
        exact (ENNReal.ofReal_sum_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => inst.pairProb_nonneg θ a b).symm
    _ = 1 := by rw [inst.sum_pairProb θ, ENNReal.ofReal_one]

end Instance

end

end FrontierRL.TwoDrawPG578

end Stage3a

section Stage3b

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology

namespace FrontierRL.TwoDrawPG578

noncomputable section

namespace Instance

variable (inst : Instance)

-- Section 3.4a: Adapted Hitting-After Stopping Times and Switched Supermartingales

namespace AdaptedStop

open Classical in
def hittingAfter (inst : Instance) (θ₀ : Fin inst.K → ℝ) {N : ℕ}
    (τ₁ τ₂ : AdaptedStop inst.K N) (h12 : ∀ ω, τ₁.toFun ω ≤ τ₂.toFun ω)
    (P : (Fin inst.K → ℝ) → Prop) (hP : MeasurableSet {θ | P θ}) :
    AdaptedStop inst.K N where
  toFun := fun ω =>
    if h : ∃ t, τ₁.toFun ω ≤ t ∧ t ≤ τ₂.toFun ω ∧ P (inst.trajTheta θ₀ ω t)
    then Nat.find h else τ₂.toFun ω
  le_bound := fun ω => by
    have _ := h12
    by_cases h : ∃ t, τ₁.toFun ω ≤ t ∧ t ≤ τ₂.toFun ω ∧ P (inst.trajTheta θ₀ ω t)
    · rw [dif_pos h]; exact le_trans (Nat.find_spec h).2.1 (τ₂.le_bound ω)
    · rw [dif_neg h]; exact τ₂.le_bound ω
  lePrefix := fun t =>
    τ₂.lePrefix t ∪
      {h | ∃ r : Fin (t + 1),
        prefixRestrict (Nat.le_of_lt_succ r.2) h ∈ τ₁.lePrefix r.1 ∧
        P (inst.prefixTheta θ₀ r.1 (prefixRestrict (Nat.le_of_lt_succ r.2) h))}
  measurableSet_lePrefix := fun t => by
    refine (τ₂.measurableSet_lePrefix t).union ?_
    have heq : {h : Π _ : Finset.Iic t, Step inst.K |
        ∃ r : Fin (t + 1),
          prefixRestrict (Nat.le_of_lt_succ r.2) h ∈ τ₁.lePrefix r.1 ∧
          P (inst.prefixTheta θ₀ r.1 (prefixRestrict (Nat.le_of_lt_succ r.2) h))} =
        ⋃ r : Fin (t + 1),
          ((prefixRestrict (Nat.le_of_lt_succ r.2)) ⁻¹' τ₁.lePrefix r.1) ∩
          ((fun h => inst.prefixTheta θ₀ r.1 (prefixRestrict (Nat.le_of_lt_succ r.2) h)) ⁻¹'
            {θ | P θ}) := by
      ext h; simp
    rw [heq]
    exact MeasurableSet.iUnion fun r =>
      ((τ₁.measurableSet_lePrefix r.1).preimage (measurable_prefixRestrict _)).inter
        (hP.preimage ((inst.measurable_prefixTheta θ₀ r.1).comp (measurable_prefixRestrict _)))
  le_iff := fun t ω => by
    simp only [Set.mem_union, Set.mem_setOf_eq, ← τ₂.le_iff t ω]
    have hPre : ∀ r : Fin (t + 1),
        (prefixRestrict (Nat.le_of_lt_succ r.2) (Preorder.frestrictLe t ω) ∈ τ₁.lePrefix r.1 ∧
         P (inst.prefixTheta θ₀ r.1
           (prefixRestrict (Nat.le_of_lt_succ r.2) (Preorder.frestrictLe t ω)))) ↔
        (τ₁.toFun ω ≤ r.1 ∧ P (inst.trajTheta θ₀ ω r.1)) := fun r => by
      have h1 : prefixRestrict (Nat.le_of_lt_succ r.2) (Preorder.frestrictLe t ω) =
          Preorder.frestrictLe r.1 ω := rfl
      rw [h1, ← τ₁.le_iff r.1 ω, inst.prefixTheta_frestrictLe]
    simp_rw [hPre]
    by_cases h2 : τ₂.toFun ω ≤ t
    · simp only [h2, true_or, iff_true]
      by_cases h : ∃ r, τ₁.toFun ω ≤ r ∧ r ≤ τ₂.toFun ω ∧ P (inst.trajTheta θ₀ ω r)
      · rw [dif_pos h]; exact le_trans (Nat.find_spec h).2.1 h2
      · rw [dif_neg h]; exact h2
    · simp only [h2, false_or]
      constructor
      · intro hle
        by_cases h : ∃ r, τ₁.toFun ω ≤ r ∧ r ≤ τ₂.toFun ω ∧ P (inst.trajTheta θ₀ ω r)
        · rw [dif_pos h] at hle
          exact ⟨⟨Nat.find h, Nat.lt_succ_of_le hle⟩, (Nat.find_spec h).1, (Nat.find_spec h).2.2⟩
        · rw [dif_neg h] at hle; exact (h2 hle).elim
      · rintro ⟨r, hr1, hrP⟩
        have hlt2 : r.1 ≤ τ₂.toFun ω := by
          have := Nat.lt_succ_iff.mp r.2; omega
        have hex : ∃ s, τ₁.toFun ω ≤ s ∧ s ≤ τ₂.toFun ω ∧ P (inst.trajTheta θ₀ ω s) :=
          ⟨r.1, hr1, hlt2, hrP⟩
        rw [dif_pos hex]
        exact le_trans (Nat.find_min' hex ⟨hr1, hlt2, hrP⟩) (Nat.lt_succ_iff.mp r.2)

open Classical in
lemma hittingAfter_ge (inst : Instance) (θ₀ : Fin inst.K → ℝ) {N : ℕ}
    (τ₁ τ₂ : AdaptedStop inst.K N) (h12 : ∀ ω, τ₁.toFun ω ≤ τ₂.toFun ω)
    (P : (Fin inst.K → ℝ) → Prop) (hP : MeasurableSet {θ | P θ}) (ω : ℕ → Step inst.K) :
    τ₁.toFun ω ≤ (hittingAfter inst θ₀ τ₁ τ₂ h12 P hP).toFun ω := by
  change τ₁.toFun ω ≤ if h : _ then Nat.find h else τ₂.toFun ω
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact h12 ω

open Classical in
lemma hittingAfter_le (inst : Instance) (θ₀ : Fin inst.K → ℝ) {N : ℕ}
    (τ₁ τ₂ : AdaptedStop inst.K N) (h12 : ∀ ω, τ₁.toFun ω ≤ τ₂.toFun ω)
    (P : (Fin inst.K → ℝ) → Prop) (hP : MeasurableSet {θ | P θ}) (ω : ℕ → Step inst.K) :
    (hittingAfter inst θ₀ τ₁ τ₂ h12 P hP).toFun ω ≤ τ₂.toFun ω := by
  change (if h : _ then Nat.find h else τ₂.toFun ω) ≤ τ₂.toFun ω
  split_ifs with h
  · exact (Nat.find_spec h).2.1
  · exact le_rfl

open Classical in
lemma hittingAfter_not_of_lt (inst : Instance) (θ₀ : Fin inst.K → ℝ) {N : ℕ}
    (τ₁ τ₂ : AdaptedStop inst.K N) (h12 : ∀ ω, τ₁.toFun ω ≤ τ₂.toFun ω)
    (P : (Fin inst.K → ℝ) → Prop) (hP : MeasurableSet {θ | P θ})
    {ω : ℕ → Step inst.K} {k : ℕ} (hk1 : τ₁.toFun ω ≤ k)
    (hk2 : k < (hittingAfter inst θ₀ τ₁ τ₂ h12 P hP).toFun ω) :
    ¬ P (inst.trajTheta θ₀ ω k) := by
  have hk_le2 : k ≤ τ₂.toFun ω :=
    le_trans hk2.le (hittingAfter_le inst θ₀ τ₁ τ₂ h12 P hP ω)
  change k < if h : _ then Nat.find h else τ₂.toFun ω at hk2
  by_cases h : ∃ t, τ₁.toFun ω ≤ t ∧ t ≤ τ₂.toFun ω ∧ P (inst.trajTheta θ₀ ω t)
  · rw [dif_pos h] at hk2
    intro hPk
    exact Nat.find_min h hk2 ⟨hk1, hk_le2, hPk⟩
  · intro hPk
    exact h ⟨k, hk1, hk_le2, hPk⟩

open Classical in
lemma hittingAfter_holds_of_lt (inst : Instance) (θ₀ : Fin inst.K → ℝ) {N : ℕ}
    (τ₁ τ₂ : AdaptedStop inst.K N) (h12 : ∀ ω, τ₁.toFun ω ≤ τ₂.toFun ω)
    (P : (Fin inst.K → ℝ) → Prop) (hP : MeasurableSet {θ | P θ})
    {ω : ℕ → Step inst.K}
    (hlt : (hittingAfter inst θ₀ τ₁ τ₂ h12 P hP).toFun ω < τ₂.toFun ω) :
    P (inst.trajTheta θ₀ ω ((hittingAfter inst θ₀ τ₁ τ₂ h12 P hP).toFun ω)) := by
  change (if h : _ then Nat.find h else τ₂.toFun ω) < τ₂.toFun ω at hlt
  by_cases h : ∃ t, τ₁.toFun ω ≤ t ∧ t ≤ τ₂.toFun ω ∧ P (inst.trajTheta θ₀ ω t)
  · change P (inst.trajTheta θ₀ ω (if h' : _ then Nat.find h' else τ₂.toFun ω))
    rw [dif_pos h]
    exact (Nat.find_spec h).2.2
  · rw [dif_neg h] at hlt; exact (lt_irrefl _ hlt).elim

open Classical in
lemma hitting_not_of_lt (inst : Instance) (θ₀ : Fin inst.K → ℝ) {N : ℕ}
    (P : (Fin inst.K → ℝ) → Prop) (hP : MeasurableSet {θ | P θ})
    {ω : ℕ → Step inst.K} {k : ℕ}
    (hk : k < (hitting inst θ₀ N P hP).toFun ω) :
    ¬ P (inst.trajTheta θ₀ ω k) := by
  have hkN : k ≤ N := le_trans hk.le ((hitting inst θ₀ N P hP).le_bound ω)
  change k < if h : ∃ t ≤ N, P (inst.trajTheta θ₀ ω t) then Nat.find h else N at hk
  by_cases h : ∃ t ≤ N, P (inst.trajTheta θ₀ ω t)
  · rw [dif_pos h] at hk
    intro hPk; exact Nat.find_min h hk ⟨hkN, hPk⟩
  · intro hPk; exact h ⟨k, hkN, hPk⟩

open Classical in
lemma hitting_holds_of_lt (inst : Instance) (θ₀ : Fin inst.K → ℝ) {N : ℕ}
    (P : (Fin inst.K → ℝ) → Prop) (hP : MeasurableSet {θ | P θ})
    {ω : ℕ → Step inst.K}
    (hlt : (hitting inst θ₀ N P hP).toFun ω < N) :
    P (inst.trajTheta θ₀ ω ((hitting inst θ₀ N P hP).toFun ω)) := by
  change (if h : ∃ t ≤ N, P (inst.trajTheta θ₀ ω t) then Nat.find h else N) < N at hlt
  by_cases h : ∃ t ≤ N, P (inst.trajTheta θ₀ ω t)
  · change P (inst.trajTheta θ₀ ω (if h' : _ then Nat.find h' else N))
    rw [dif_pos h]; exact (Nat.find_spec h).2
  · rw [dif_neg h] at hlt; exact (lt_irrefl _ hlt).elim

end AdaptedStop

-- Master Switched-Interval Product Supermartingale Inequality (unifies Cases A, B, and C)

open Classical in
lemma jump_switched_prod_le_one {N G : ℕ}
    (a b : Fin G → AdaptedStop inst.K N)
    (hab : ∀ g ω, (a g).toFun ω ≤ (b g).toFun ω)
    (hdisj : ∀ g₁ g₂ : Fin G, g₁ ≠ g₂ → ∀ ω k,
      ¬ ((a g₁).toFun ω ≤ k ∧ k < (b g₁).toFun ω ∧ (a g₂).toFun ω ≤ k ∧ k < (b g₂).toFun ω))
    (ψ : Fin G → Step inst.K → ℝ)
    (hψ_meas : ∀ g, Measurable (ψ g))
    (hψ_mgf : ∀ g θ, ∫⁻ z, ENNReal.ofReal (Real.exp (ψ g z)) ∂(inst.jumpStepKernel θ) ≤ 1)
    (L : ℝ) :
    inst.jumpMeasure 0
      {ω | L ≤ ∑ g : Fin G, ∑ k ∈ Finset.Ico ((a g).toFun ω) ((b g).toFun ω), ψ g (ω (k + 1))} ≤
      ENNReal.ofReal (Real.exp (-L)) := by
  have _ := hab
  let F : ∀ k : ℕ, (Π _ : Finset.Iic (k + 1), Step inst.K) → ℝ≥0∞ := fun k h =>
    ∏ g : Fin G,
      if prefixRestrict (Nat.le_succ k) h ∈ (a g).lePrefix k ∧
         prefixRestrict (Nat.le_succ k) h ∉ (b g).lePrefix k
      then ENNReal.ofReal (Real.exp (ψ g (h ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩)))
      else 1
  have hF_meas : ∀ k, Measurable (F k) := fun k => by
    refine Finset.measurable_prod _ fun g _ => ?_
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (((a g).measurableSet_lePrefix k).preimage (measurable_prefixRestrict _)).inter
        (((b g).measurableSet_lePrefix k).compl.preimage (measurable_prefixRestrict _))
    · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((hψ_meas g).comp (measurable_pi_apply
          (⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (k + 1)))))
  have hF_le : ∀ k (h : Π _ : Finset.Iic k, Step inst.K),
      ∫⁻ z, F k (snocIic h z) ∂(inst.jumpStepKernel (inst.prefixTheta 0 k h)) ≤ 1 := by
    intro k h
    have hpre : ∀ z, prefixRestrict (Nat.le_succ k) (snocIic h z) = h := by
      intro z; funext i; simp [prefixRestrict, Preorder.frestrictLe₂, snocIic, Finset.mem_Iic.mp i.2]
    have hnot : ¬ (k + 1 ≤ k) := by omega
    -- Extend prefix h to an infinite trajectory ω_ext to invoke hdisj
    let ω_ext : ℕ → Step inst.K := fun n =>
      if hn : n ≤ k then h ⟨n, Finset.mem_Iic.mpr hn⟩ else inst.defaultStep
    have hω_pre : Preorder.frestrictLe k ω_ext = h := by
      funext i; simp [Preorder.frestrictLe_apply, ω_ext, Finset.mem_Iic.mp i.2]
    have hact_iff : ∀ g : Fin G,
        (h ∈ (a g).lePrefix k ∧ h ∉ (b g).lePrefix k) ↔
          ((a g).toFun ω_ext ≤ k ∧ k < (b g).toFun ω_ext) := fun g => by
      rw [← hω_pre, ← (a g).le_iff k ω_ext, ← (b g).le_iff k ω_ext]
      omega
    by_cases hex : ∃ g₀ : Fin G, h ∈ (a g₀).lePrefix k ∧ h ∉ (b g₀).lePrefix k
    · rcases hex with ⟨g₀, hg₀⟩
      have huniq : ∀ g : Fin G, g ≠ g₀ → ¬ (h ∈ (a g).lePrefix k ∧ h ∉ (b g).lePrefix k) := by
        intro g hne hg
        have h1 := (hact_iff g).mp hg
        have h2 := (hact_iff g₀).mp hg₀
        exact hdisj g g₀ hne ω_ext k ⟨h1.1, h1.2, h2.1, h2.2⟩
      have hrew : (fun z => F k (snocIic h z)) =
          fun z => ENNReal.ofReal (Real.exp (ψ g₀ z)) := by
        funext z
        dsimp only [F]
        simp_rw [hpre z]
        rw [Finset.prod_eq_single g₀]
        · rw [if_pos hg₀]; simp [snocIic, hnot]
        · intro g _ hne; rw [if_neg (huniq g hne)]
        · intro hmem; exact (hmem (Finset.mem_univ g₀)).elim
      rw [hrew]
      exact hψ_mgf g₀ _
    · push_neg at hex
      have hrew : (fun z => F k (snocIic h z)) = fun _ => 1 := by
        funext z
        dsimp only [F]
        simp_rw [hpre z]
        refine Finset.prod_eq_one fun g _ => ?_
        rw [if_neg (fun hg => hg.2 (hex g hg.1))]
      rw [hrew, lintegral_const, measure_univ, one_mul]
  have hprod_le := inst.mc_prod_supermartingale_le_one inst.jumpStepKernel 0 N F hF_meas hF_le
  have hprod_eval : ∀ ω : ℕ → Step inst.K,
      ∏ k ∈ Finset.range N, F k (Preorder.frestrictLe (k + 1) ω) =
        ENNReal.ofReal (Real.exp (∑ g : Fin G,
          ∑ k ∈ Finset.Ico ((a g).toFun ω) ((b g).toFun ω), ψ g (ω (k + 1)))) := by
    intro ω
    have hterm : ∀ k ∈ Finset.range N,
        F k (Preorder.frestrictLe (k + 1) ω) =
          ∏ g : Fin G,
            if (a g).toFun ω ≤ k ∧ k < (b g).toFun ω then
              ENNReal.ofReal (Real.exp (ψ g (ω (k + 1))))
            else 1 := by
      intro k _
      dsimp only [F]
      refine Finset.prod_congr rfl fun g _ => ?_
      have hpre : prefixRestrict (Nat.le_succ k) (Preorder.frestrictLe (k + 1) ω) =
          Preorder.frestrictLe k ω := rfl
      rw [hpre]
      have hiff : (Preorder.frestrictLe k ω ∈ (a g).lePrefix k ∧
          Preorder.frestrictLe k ω ∉ (b g).lePrefix k) ↔
          ((a g).toFun ω ≤ k ∧ k < (b g).toFun ω) := by
        rw [← (a g).le_iff k ω, ← (b g).le_iff k ω]; omega
      by_cases h1 : (a g).toFun ω ≤ k ∧ k < (b g).toFun ω
      · rw [if_pos (hiff.mpr h1), if_pos h1]; rfl
      · rw [if_neg (fun h2 => h1 (hiff.mp h2)), if_neg h1]
    rw [Finset.prod_congr rfl hterm, Finset.prod_comm]
    have hinner : ∀ g : Fin G,
        ∏ k ∈ Finset.range N,
          (if (a g).toFun ω ≤ k ∧ k < (b g).toFun ω then
            ENNReal.ofReal (Real.exp (ψ g (ω (k + 1)))) else 1) =
        ENNReal.ofReal (Real.exp (∑ k ∈ Finset.Ico ((a g).toFun ω) ((b g).toFun ω),
          ψ g (ω (k + 1)))) := by
      intro g
      rw [← Finset.prod_filter]
      have hfilt : (Finset.range N).filter (fun k => (a g).toFun ω ≤ k ∧ k < (b g).toFun ω) =
          Finset.Ico ((a g).toFun ω) ((b g).toFun ω) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        have hbN := (b g).le_bound ω
        omega
      rw [hfilt, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
    simp_rw [hinner]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
  have hsub : {ω : ℕ → Step inst.K | L ≤ ∑ g : Fin G,
        ∑ k ∈ Finset.Ico ((a g).toFun ω) ((b g).toFun ω), ψ g (ω (k + 1))} ⊆
      {ω | ENNReal.ofReal (Real.exp L) ≤
        ∏ k ∈ Finset.range N, F k (Preorder.frestrictLe (k + 1) ω)} := by
    intro ω hω
    rw [Set.mem_setOf_eq, hprod_eval ω]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hω)
  have hmeas_prod : AEMeasurable
      (fun ω => ∏ k ∈ Finset.range N, F k (Preorder.frestrictLe (k + 1) ω))
      (inst.jumpMeasure 0) :=
    (Finset.measurable_prod _ fun k _ =>
      (hF_meas k).comp (Preorder.measurable_frestrictLe (k + 1))).aemeasurable
  have hmarkov := mul_meas_ge_le_lintegral₀ hmeas_prod (ENNReal.ofReal (Real.exp L))
  have hmul_le : ENNReal.ofReal (Real.exp L) *
      inst.jumpMeasure 0
        {ω | L ≤ ∑ g : Fin G, ∑ k ∈ Finset.Ico ((a g).toFun ω) ((b g).toFun ω), ψ g (ω (k + 1))} ≤
      1 :=
    le_trans (mul_le_mul_left' (measure_mono hsub) _) (le_trans hmarkov hprod_le)
  have hpos_e : ENNReal.ofReal (Real.exp L) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos L)).ne'
  have hle_div : inst.jumpMeasure 0
      {ω | L ≤ ∑ g : Fin G, ∑ k ∈ Finset.Ico ((a g).toFun ω) ((b g).toFun ω), ψ g (ω (k + 1))} ≤
      1 / ENNReal.ofReal (Real.exp L) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hpos_e) (Or.inl ENNReal.ofReal_ne_top)).mpr
      (by rwa [mul_comm])
  have hdiv_eq : 1 / ENNReal.ofReal (Real.exp L) = ENNReal.ofReal (Real.exp (-L)) := by
    rw [one_div, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos L), ← Real.exp_neg]
  rwa [hdiv_eq] at hle_div

-- Almost-sure good trajectory event (ValidTraj, non-diagonal steps, and infinite-λ monotonicity)

lemma jumpStep_top_pair_null {i j : Fin inst.K} (hij : i < j)
    (htop : inst.lambdaPair i j = ⊤) (θ : Fin inst.K → ℝ) :
    inst.jumpStepKernel θ {z : Step inst.K | inst.isUnorderedPair i j z ∧ inst.stepDelta z i < 0} = 0 := by
  have hne : i ≠ j := ne_of_lt hij
  have hm_pair : MeasurableSet {z : Step inst.K | inst.isUnorderedPair i j z} :=
    (((measurableSet_singleton i).preimage (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_singleton j).preimage (measurable_snd.comp measurable_fst))).union
      (((measurableSet_singleton j).preimage (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_singleton i).preimage (measurable_snd.comp measurable_fst)))
  have hm : MeasurableSet {z : Step inst.K | inst.isUnorderedPair i j z ∧ inst.stepDelta z i < 0} :=
    hm_pair.inter (measurableSet_lt (inst.measurable_stepDelta i) measurable_const)
  rw [← lintegral_indicator_one hm, jumpStepKernel, inst.weightedStepKernel_apply]
  rw [inst.lintegral_weightedStepMeasure _ _ (fun _ _ => inferInstance) θ
        (f := {z : Step inst.K | inst.isUnorderedPair i j z ∧ inst.stepDelta z i < 0}.indicator
          (1 : Step inst.K → ℝ≥0∞))
        (measurable_const.indicator hm)]
  have hnull_ij : ((inst.ν i).prod (inst.ν j)) {p : ℝ × ℝ | p.1 < p.2} = 0 :=
    (inst.lambdaPair_eq_top_iff hij).mp htop
  have hnull_ji : ((inst.ν j).prod (inst.ν i)) {p : ℝ × ℝ | p.2 < p.1} = 0 := by
    have hswap : ((inst.ν j).prod (inst.ν i)).map Prod.swap = (inst.ν i).prod (inst.ν j) :=
      Measure.prod_swap
    have hm_lt : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      measurableSet_lt measurable_fst measurable_snd
    rw [← hswap, Measure.map_apply measurable_swap hm_lt] at hnull_ij
    exact hnull_ij
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases h1 : a = i ∧ b = j
  · rcases h1 with ⟨rfl, rfl⟩
    have hae : ∀ᵐ p : ℝ × ℝ ∂((inst.ν a).prod (inst.ν b)),
        {z : Step inst.K | inst.isUnorderedPair a b z ∧ inst.stepDelta z a < 0}.indicator
          (1 : Step inst.K → ℝ≥0∞) ((a, b), p) = 0 := by
      have hp : ∀ᵐ p : ℝ × ℝ ∂((inst.ν a).prod (inst.ν b)), ¬ (p.1 < p.2) := by
        rw [ae_iff]; simpa using hnull_ij
      filter_upwards [hp] with p hge
      refine Set.indicator_of_notMem ?_ _
      intro ⟨_, hlt⟩
      have hΔ : inst.stepDelta ((a, b), p) a = inst.s * (p.1 - p.2) := by
        unfold stepDelta; simp [hne]
      rw [hΔ] at hlt
      have : p.1 - p.2 < 0 := by nlinarith [inst.s_pos]
      exact hge (by linarith)
    rw [lintegral_congr_ae hae, lintegral_zero, mul_zero]
  · by_cases h2 : a = j ∧ b = i
    · rcases h2 with ⟨rfl, rfl⟩
      have hae : ∀ᵐ p : ℝ × ℝ ∂((inst.ν a).prod (inst.ν b)),
          {z : Step inst.K | inst.isUnorderedPair b a z ∧ inst.stepDelta z b < 0}.indicator
            (1 : Step inst.K → ℝ≥0∞) ((a, b), p) = 0 := by
        have hp : ∀ᵐ p : ℝ × ℝ ∂((inst.ν a).prod (inst.ν b)), ¬ (p.2 < p.1) := by
          rw [ae_iff]; simpa using hnull_ji
        filter_upwards [hp] with p hge
        refine Set.indicator_of_notMem ?_ _
        intro ⟨_, hlt⟩
        have hΔ : inst.stepDelta ((a, b), p) b = inst.s * (p.2 - p.1) := by
          unfold stepDelta; simp [hne]; ring
        rw [hΔ] at hlt
        have : p.2 - p.1 < 0 := by nlinarith [inst.s_pos]
        exact hge (by linarith)
      rw [lintegral_congr_ae hae, lintegral_zero, mul_zero]
    · have h0 : ∀ p : ℝ × ℝ,
          {z : Step inst.K | inst.isUnorderedPair i j z ∧ inst.stepDelta z i < 0}.indicator
            (1 : Step inst.K → ℝ≥0∞) ((a, b), p) = 0 := fun p =>
        Set.indicator_of_notMem (show ((a, b), p) ∉
            {z : Step inst.K | inst.isUnorderedPair i j z ∧ inst.stepDelta z i < 0} by
          rintro ⟨hp, _⟩
          rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h1 ⟨rfl, rfl⟩
          · exact h2 ⟨rfl, rfl⟩) _
      simp_rw [h0]; simp

lemma jump_ae_stepDelta_nonneg_of_lambda_top {i j : Fin inst.K} (hij : i < j)
    (htop : inst.lambdaPair i j = ⊤) :
    ∀ᵐ ω ∂(inst.jumpMeasure 0), ∀ k : ℕ,
      inst.isUnorderedPair i j (ω (k + 1)) → 0 ≤ inst.stepDelta (ω (k + 1)) i := by
  rw [ae_all_iff]
  intro k
  rw [ae_iff]
  have hm_pair : MeasurableSet {z : Step inst.K | inst.isUnorderedPair i j z} :=
    (((measurableSet_singleton i).preimage (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_singleton j).preimage (measurable_snd.comp measurable_fst))).union
      (((measurableSet_singleton j).preimage (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_singleton i).preimage (measurable_snd.comp measurable_fst)))
  have hm_z : MeasurableSet {z : Step inst.K | inst.isUnorderedPair i j z ∧ inst.stepDelta z i < 0} :=
    hm_pair.inter (measurableSet_lt (inst.measurable_stepDelta i) measurable_const)
  have hm_h : MeasurableSet {h : Π _ : Finset.Iic (k + 1), Step inst.K |
      inst.isUnorderedPair i j (h ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩) ∧
      inst.stepDelta (h ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩) i < 0} :=
    hm_z.preimage (measurable_pi_apply (⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (k + 1)))
  have hset : {ω : ℕ → Step inst.K | ¬ (inst.isUnorderedPair i j (ω (k + 1)) →
        0 ≤ inst.stepDelta (ω (k + 1)) i)} =
      {ω | inst.isUnorderedPair i j (ω (k + 1)) ∧ inst.stepDelta (ω (k + 1)) i < 0} := by
    ext ω; simp [not_le]
  have hm_ω : MeasurableSet {ω : ℕ → Step inst.K |
      inst.isUnorderedPair i j (ω (k + 1)) ∧ inst.stepDelta (ω (k + 1)) i < 0} :=
    hm_z.preimage (measurable_pi_apply (k + 1))
  rw [hset, ← lintegral_indicator_one hm_ω]
  let g_ind : (Π _ : Finset.Iic (k + 1), Step inst.K) → ℝ≥0∞ :=
    {h : Π _ : Finset.Iic (k + 1), Step inst.K |
      inst.isUnorderedPair i j (h ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩) ∧
      inst.stepDelta (h ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩) i < 0}.indicator 1
  have hfun : {ω : ℕ → Step inst.K | inst.isUnorderedPair i j (ω (k + 1)) ∧
        inst.stepDelta (ω (k + 1)) i < 0}.indicator (1 : (ℕ → Step inst.K) → ℝ≥0∞) =
      fun ω => g_ind (Preorder.frestrictLe (k + 1) ω) := by
    funext ω; dsimp only [g_ind]
    by_cases h : inst.isUnorderedPair i j (ω (k + 1)) ∧ inst.stepDelta (ω (k + 1)) i < 0
    · rw [Set.indicator_of_mem (show ω ∈ _ from h),
          Set.indicator_of_mem (show Preorder.frestrictLe (k + 1) ω ∈ _ from h)]; rfl
    · rw [Set.indicator_of_notMem (show ω ∉ _ from h),
          Set.indicator_of_notMem (show Preorder.frestrictLe (k + 1) ω ∉ _ from h)]
  have hg_meas : Measurable g_ind := measurable_const.indicator hm_h
  rw [hfun, jumpMeasure, inst.mc_lintegral_succ inst.jumpStepKernel 0 k hg_meas]
  have hinner0 : ∀ ω : ℕ → Step inst.K,
      ∫⁻ z, g_ind (snocIic (Preorder.frestrictLe k ω) z)
        ∂(inst.jumpStepKernel (inst.trajTheta 0 ω k)) = 0 := by
    intro ω
    have hnot : ¬ (k + 1 ≤ k) := by omega
    have hrew : (fun z => g_ind (snocIic (Preorder.frestrictLe k ω) z)) =
        {z : Step inst.K | inst.isUnorderedPair i j z ∧ inst.stepDelta z i < 0}.indicator 1 := by
      funext z; dsimp only [g_ind]
      have hsn : snocIic (Preorder.frestrictLe k ω) z ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩ = z := by
        simp [snocIic, hnot]
      by_cases hz : inst.isUnorderedPair i j z ∧ inst.stepDelta z i < 0
      · rw [Set.indicator_of_mem (show z ∈ _ from hz),
            Set.indicator_of_mem (show snocIic (Preorder.frestrictLe k ω) z ∈ _ by
              rw [Set.mem_setOf_eq, hsn]; exact hz)]; rfl
      · rw [Set.indicator_of_notMem (show z ∉ _ from hz),
            Set.indicator_of_notMem (show snocIic (Preorder.frestrictLe k ω) z ∉ _ by
              rw [Set.mem_setOf_eq, hsn]; exact hz)]
    rw [hrew, lintegral_indicator_one hm_z]
    exact inst.jumpStep_top_pair_null hij htop _
  simp_rw [hinner0, lintegral_zero]

def jumpGoodTraj : Set (ℕ → Step inst.K) :=
  {ω | inst.ValidTraj ω ∧
    (∀ k : ℕ, (ω (k + 1)).1.1 ≠ (ω (k + 1)).1.2) ∧
    (∀ i j : Fin inst.K, i < j → inst.lambdaPair i j = ⊤ →
      ∀ k : ℕ, inst.isUnorderedPair i j (ω (k + 1)) → 0 ≤ inst.stepDelta (ω (k + 1)) i)}

lemma jump_ae_goodTraj : ∀ᵐ ω ∂(inst.jumpMeasure 0), ω ∈ inst.jumpGoodTraj := by
  have htop_all : ∀ᵐ ω ∂(inst.jumpMeasure 0),
      ∀ p : Fin inst.K × Fin inst.K, p.1 < p.2 → inst.lambdaPair p.1 p.2 = ⊤ →
        ∀ k : ℕ, inst.isUnorderedPair p.1 p.2 (ω (k + 1)) → 0 ≤ inst.stepDelta (ω (k + 1)) p.1 := by
    rw [ae_all_iff]
    rintro ⟨i, j⟩
    by_cases h : i < j ∧ inst.lambdaPair i j = ⊤
    · filter_upwards [inst.jump_ae_stepDelta_nonneg_of_lambda_top h.1 h.2] with ω hω _ _
      exact hω
    · exact Eventually.of_forall fun _ h1 h2 => (h ⟨h1, h2⟩).elim
  filter_upwards [inst.jump_ae_validTraj 0, inst.jump_ae_nonDiag 0, htop_all] with ω hv hnd ht
  exact ⟨hv, hnd, fun i j hij htop => ht (i, j) hij htop⟩

lemma stepDelta_neg_of_unorderedPair {a b : Fin inst.K} (hab : a ≠ b) {z : Step inst.K}
    (hp : inst.isUnorderedPair a b z) :
    inst.stepDelta z b = -inst.stepDelta z a := by
  unfold stepDelta
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; simp [hab, hab.symm]
  · rw [h1, h2]; simp [hab, hab.symm]

-- Section 3.4b: Section 3.4 Constants and Properties (1)-(5)

def eps1 (ε : ℝ) : ℝ :=
  min (ε / (20 * max 1 (inst.Lambda / ((inst.K : ℝ) * inst.η))))
      (1 / (20 * (inst.K : ℝ) ^ 2))

def gamma0 (ε : ℝ) : ℝ :=
  inst.lambdaMinAll / (4 * (inst.K : ℝ) ^ 3 * inst.η) * inst.eps1 ε

def S0 (ε : ℝ) : ℕ :=
  Nat.ceil (2 * inst.Lambda / (inst.η * inst.gamma0 ε))

def G_lev (ε : ℝ) : ℕ :=
  max (Nat.ceil ((((inst.K + 1) * inst.S0 ε + inst.K + 2 : ℕ) : ℝ) / inst.eps1 ε))
      (max (Nat.ceil (100 * (inst.K : ℝ) ^ 2 / inst.eps1 ε))
           (Nat.ceil (2 / inst.eps1 ε) + 2))

def g0_lev (ε : ℝ) : ℕ :=
  Nat.ceil (inst.eps1 ε * (inst.G_lev ε : ℝ))

def delta0 (ε : ℝ) : ℝ :=
  min (inst.eps1 ε / (1000 * (inst.K : ℝ) ^ 5 * (inst.G_lev ε : ℝ)))
      (inst.eps1 ε * inst.Lambda /
        (1000 * (inst.K : ℝ) ^ 4 * (inst.G_lev ε : ℝ) * inst.LambdaFin))

def m0_thresh (ε : ℝ) : ℝ :=
  max (4 * inst.B / inst.delta0 ε) (max (inst.Mstar (inst.delta0 ε)) 1)

lemma eps1_pos {ε : ℝ} (hε : 0 < ε) : 0 < inst.eps1 ε := by
  unfold eps1
  refine lt_min ?_ ?_
  · have hm : (0 : ℝ) < max 1 (inst.Lambda / ((inst.K : ℝ) * inst.η)) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  · have := inst.K_cast_pos; positivity

lemma eps1_le_inv_20K2 (ε : ℝ) : inst.eps1 ε ≤ 1 / (20 * (inst.K : ℝ) ^ 2) :=
  min_le_right _ _

lemma eps1_le_eps_bound (ε : ℝ) :
    inst.eps1 ε ≤ ε / (20 * max 1 (inst.Lambda / ((inst.K : ℝ) * inst.η))) :=
  min_le_left _ _

lemma eps1_le_inv_180 (ε : ℝ) : inst.eps1 ε ≤ 1 / 180 := by
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  calc inst.eps1 ε ≤ 1 / (20 * (inst.K : ℝ) ^ 2) := inst.eps1_le_inv_20K2 ε
    _ ≤ 1 / 180 := by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        nlinarith

lemma gamma0_pos (hΛ : inst.LambdaENN ≠ ⊤) {ε : ℝ} (hε : 0 < ε) : 0 < inst.gamma0 ε := by
  unfold gamma0
  have := inst.lambdaMinAll_pos hΛ
  have := inst.K_cast_pos
  have := inst.hη_pos
  have := inst.eps1_pos hε
  positivity

lemma G_lev_ge_100K2 {ε : ℝ} (hε : 0 < ε) :
    100 * (inst.K : ℝ) ^ 2 / inst.eps1 ε ≤ (inst.G_lev ε : ℝ) := by
  have _ := hε
  unfold G_lev
  have h1 : Nat.ceil (100 * (inst.K : ℝ) ^ 2 / inst.eps1 ε) ≤
      max (Nat.ceil ((((inst.K + 1) * inst.S0 ε + inst.K + 2 : ℕ) : ℝ) / inst.eps1 ε))
        (max (Nat.ceil (100 * (inst.K : ℝ) ^ 2 / inst.eps1 ε))
             (Nat.ceil (2 / inst.eps1 ε) + 2)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)

lemma G_lev_ge_S0 {ε : ℝ} (hε : 0 < ε) :
    (((inst.K + 1) * inst.S0 ε + inst.K + 2 : ℕ) : ℝ) / inst.eps1 ε ≤ (inst.G_lev ε : ℝ) := by
  have _ := hε
  unfold G_lev
  have h1 : Nat.ceil ((((inst.K + 1) * inst.S0 ε + inst.K + 2 : ℕ) : ℝ) / inst.eps1 ε) ≤
      max (Nat.ceil ((((inst.K + 1) * inst.S0 ε + inst.K + 2 : ℕ) : ℝ) / inst.eps1 ε))
        (max (Nat.ceil (100 * (inst.K : ℝ) ^ 2 / inst.eps1 ε))
             (Nat.ceil (2 / inst.eps1 ε) + 2)) := le_max_left _ _
  exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)

lemma G_lev_ge_two_div {ε : ℝ} (hε : 0 < ε) :
    2 / inst.eps1 ε + 2 ≤ (inst.G_lev ε : ℝ) := by
  have _ := hε
  have h1 : Nat.ceil (2 / inst.eps1 ε) + 2 ≤ inst.G_lev ε :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have h2 : (Nat.ceil (2 / inst.eps1 ε) : ℝ) + 2 ≤ (inst.G_lev ε : ℝ) := by exact_mod_cast h1
  linarith [Nat.le_ceil (2 / inst.eps1 ε)]

lemma G_lev_ge_360 {ε : ℝ} (hε : 0 < ε) : 360 ≤ inst.G_lev ε := by
  have h1 := inst.G_lev_ge_two_div hε
  have h2 : (360 : ℝ) ≤ 2 / inst.eps1 ε := by
    rw [le_div_iff₀ (inst.eps1_pos hε)]
    linarith [inst.eps1_le_inv_180 ε]
  have h3 : (360 : ℝ) ≤ (inst.G_lev ε : ℝ) := by linarith
  exact_mod_cast h3

lemma G_lev_pos {ε : ℝ} (hε : 0 < ε) : 0 < inst.G_lev ε := by
  have := inst.G_lev_ge_360 hε; omega

lemma g0_lev_ge_two {ε : ℝ} (hε : 0 < ε) : 2 ≤ inst.g0_lev ε := by
  unfold g0_lev
  have h1 : (2 : ℝ) ≤ inst.eps1 ε * (inst.G_lev ε : ℝ) := by
    have hG := inst.G_lev_ge_two_div hε
    have he := inst.eps1_pos hε
    have hmul := mul_le_mul_of_nonneg_left hG he.le
    have hcancel : inst.eps1 ε * (2 / inst.eps1 ε + 2) = 2 + 2 * inst.eps1 ε := by
      field_simp [he.ne']
    linarith
  exact Nat.le_ceil _ |> fun h => by
    have : (2 : ℝ) ≤ (Nat.ceil (inst.eps1 ε * (inst.G_lev ε : ℝ)) : ℝ) := le_trans h1 h
    exact_mod_cast this

lemma g0_lev_le_G_sub_two {ε : ℝ} (hε : 0 < ε) : inst.g0_lev ε + 2 ≤ inst.G_lev ε := by
  unfold g0_lev
  have hG360 : (360 : ℝ) ≤ (inst.G_lev ε : ℝ) := by exact_mod_cast inst.G_lev_ge_360 hε
  have he : inst.eps1 ε ≤ 1 / 180 := inst.eps1_le_inv_180 ε
  have hlt : (Nat.ceil (inst.eps1 ε * (inst.G_lev ε : ℝ)) : ℝ) <
      inst.eps1 ε * (inst.G_lev ε : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (inst.eps1_pos hε).le (Nat.cast_nonneg _))
  have hbound : (Nat.ceil (inst.eps1 ε * (inst.G_lev ε : ℝ)) : ℝ) + 2 ≤ (inst.G_lev ε : ℝ) := by
    have hmul : inst.eps1 ε * (inst.G_lev ε : ℝ) ≤ (1 / 180) * (inst.G_lev ε : ℝ) :=
      mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)
    linarith
  exact_mod_cast hbound

lemma delta0_pos (hΛ : inst.LambdaENN ≠ ⊤) {ε : ℝ} (hε : 0 < ε) : 0 < inst.delta0 ε := by
  unfold delta0
  have := inst.eps1_pos hε
  have := inst.K_cast_pos
  have hG : (0 : ℝ) < (inst.G_lev ε : ℝ) := by exact_mod_cast inst.G_lev_pos hε
  have := inst.Lambda_pos hΛ
  have := inst.LambdaFin_pos hΛ
  refine lt_min (by positivity) (by positivity)

lemma m0_thresh_ge_one (ε : ℝ) : 1 ≤ inst.m0_thresh ε :=
  le_trans (le_max_right _ _) (le_max_right _ _)

lemma m0_thresh_ge_Mstar (ε : ℝ) : inst.Mstar (inst.delta0 ε) ≤ inst.m0_thresh ε :=
  le_trans (le_max_left _ _) (le_max_right _ _)

lemma E0_le_bound (hΛ : inst.LambdaENN ≠ ⊤) {ε M : ℝ} (hε : 0 < ε)
    (hM : inst.m0_thresh ε ≤ M) :
    (inst.K : ℝ) * inst.delta0 ε * M + 2 * inst.B ≤
      ((inst.K : ℝ) + 1) * inst.delta0 ε * M := by
  have hδ := inst.delta0_pos hΛ hε
  have h4 : 4 * inst.B / inst.delta0 ε ≤ M := le_trans (le_max_left _ _) hM
  have hmul := mul_le_mul_of_nonneg_left h4 hδ.le
  have hcancel : inst.delta0 ε * (4 * inst.B / inst.delta0 ε) = 4 * inst.B := by
    field_simp [hδ.ne']
  linarith [inst.B_pos]

-- Properties (1)-(5) for M ≥ m0_thresh ε and r0 ∈ [M / (2K), M]

lemma prop_E0_le_4K2 (hΛ : inst.LambdaENN ≠ ⊤) {ε M r0 : ℝ} (hε : 0 < ε)
    (hM : inst.m0_thresh ε ≤ M) (hr0_lo : M / (2 * (inst.K : ℝ)) ≤ r0) :
    let E0 := (inst.K : ℝ) * inst.delta0 ε * M + 2 * inst.B
    E0 ≤ 4 * (inst.K : ℝ) ^ 2 * inst.delta0 ε * r0 := by
  have hδ := inst.delta0_pos hΛ hε
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  have hM_le : M ≤ 2 * (inst.K : ℝ) * r0 := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (inst.K : ℝ))).mp hr0_lo
    linarith
  have hr0_pos : 0 < r0 := by
    have hM1 : 1 ≤ M := le_trans (inst.m0_thresh_ge_one ε) hM
    exact lt_of_lt_of_le (by positivity) hr0_lo
  have h1 := inst.E0_le_bound hΛ hε hM
  have h2 : ((inst.K : ℝ) + 1) * inst.delta0 ε * M ≤
      ((inst.K : ℝ) + 1) * inst.delta0 ε * (2 * (inst.K : ℝ) * r0) :=
    mul_le_mul_of_nonneg_left hM_le (by positivity)
  have h3 : 2 * (inst.K : ℝ) * ((inst.K : ℝ) + 1) ≤ 4 * (inst.K : ℝ) ^ 2 := by nlinarith
  have h4 : ((inst.K : ℝ) + 1) * inst.delta0 ε * (2 * (inst.K : ℝ) * r0) ≤
      4 * (inst.K : ℝ) ^ 2 * inst.delta0 ε * r0 := by
    have hfac : 0 ≤ inst.delta0 ε * r0 := by positivity
    calc ((inst.K : ℝ) + 1) * inst.delta0 ε * (2 * (inst.K : ℝ) * r0)
        = (2 * (inst.K : ℝ) * ((inst.K : ℝ) + 1)) * (inst.delta0 ε * r0) := by ring
      _ ≤ (4 * (inst.K : ℝ) ^ 2) * (inst.delta0 ε * r0) := mul_le_mul_of_nonneg_right h3 hfac
      _ = 4 * (inst.K : ℝ) ^ 2 * inst.delta0 ε * r0 := by ring
  linarith

lemma props_1_to_5 (hΛ : inst.LambdaENN ≠ ⊤) {ε M r0 : ℝ} (hε : 0 < ε)
    (hM : inst.m0_thresh ε ≤ M) (hr0_lo : M / (2 * (inst.K : ℝ)) ≤ r0) :
    let δ₀ := inst.delta0 ε
    let E0 := (inst.K : ℝ) * δ₀ * M + 2 * inst.B
    let G : ℝ := (inst.G_lev ε : ℝ)
    let Δl := r0 / G
    let ζ := Δl + 2 * E0
    (2 * δ₀ * M < 10 * E0 ∧ 10 * E0 < Δl) ∧
    (2 * (inst.K : ℝ) ^ 2 * E0 ≤ (1 / 4) * inst.eps1 ε * r0) ∧
    ((inst.K : ℝ) * δ₀ * M ≤ (1 / (4 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0) ∧
    ((inst.K : ℝ) ^ 2 * Δl + 2 * (inst.K : ℝ) ^ 2 * ζ + (inst.K : ℝ) ^ 3 * E0 ≤
      (1 / 4) * inst.eps1 ε * r0) ∧
    (G * ((inst.K : ℝ) * inst.LambdaFin / inst.η) * (2 * E0) ≤
      inst.eps1 ε * (inst.Lambda / inst.η) * r0 ∧
     (inst.lambdaMin / inst.η) * (2 * (inst.K : ℝ) * E0) ≤
      inst.eps1 ε * (inst.Lambda / inst.η) * r0) := by
  intro δ₀ E0 G Δl ζ
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  have hK_pos := inst.K_cast_pos
  have hK2 : (9 : ℝ) ≤ (inst.K : ℝ) ^ 2 := by nlinarith
  have hK3 : (27 : ℝ) ≤ (inst.K : ℝ) ^ 3 := by
    calc (27 : ℝ) = 3 * 9 := by norm_num
      _ ≤ (inst.K : ℝ) * (inst.K : ℝ) ^ 2 := mul_le_mul hK hK2 (by norm_num) hK_pos.le
      _ = (inst.K : ℝ) ^ 3 := by ring
  have hδ := inst.delta0_pos hΛ hε
  have he := inst.eps1_pos hε
  have hG_ge : (360 : ℝ) ≤ G := by dsimp only [G]; exact_mod_cast inst.G_lev_ge_360 hε
  have hG_pos : 0 < G := by linarith
  have hM1 : 1 ≤ M := le_trans (inst.m0_thresh_ge_one ε) hM
  have hM_pos : 0 < M := by linarith
  have hr0_pos : 0 < r0 := lt_of_lt_of_le (by positivity) hr0_lo
  have hM_le : M ≤ 2 * (inst.K : ℝ) * r0 := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (inst.K : ℝ))).mp hr0_lo; linarith
  have hE0_le : E0 ≤ 4 * (inst.K : ℝ) ^ 2 * δ₀ * r0 := inst.prop_E0_le_4K2 hΛ hε hM hr0_lo
  have hδ_le1 : δ₀ ≤ inst.eps1 ε / (1000 * (inst.K : ℝ) ^ 5 * G) := min_le_left _ _
  have hδ_le2 : δ₀ ≤ inst.eps1 ε * inst.Lambda / (1000 * (inst.K : ℝ) ^ 4 * G * inst.LambdaFin) :=
    min_le_right _ _
  have hδ_mul1 : 1000 * (inst.K : ℝ) ^ 5 * G * δ₀ ≤ inst.eps1 ε := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 1000 * (inst.K : ℝ) ^ 5 * G)).mp hδ_le1
    linarith
  have hδ_mul2 : 1000 * (inst.K : ℝ) ^ 4 * G * inst.LambdaFin * δ₀ ≤ inst.eps1 ε * inst.Lambda := by
    have hLf := inst.LambdaFin_pos hΛ
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 1000 * (inst.K : ℝ) ^ 4 * G * inst.LambdaFin)).mp hδ_le2
    linarith
  -- Bound E0 * G cleanly
  have hE0_G : E0 * G ≤ (4 / (1000 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0 := by
    have h1 : E0 * G ≤ 4 * (inst.K : ℝ) ^ 2 * G * δ₀ * r0 := by
      have := mul_le_mul_of_nonneg_right hE0_le hG_pos.le; linarith
    have h2 : 1000 * (inst.K : ℝ) ^ 3 * (4 * (inst.K : ℝ) ^ 2 * G * δ₀ * r0) ≤
        4 * inst.eps1 ε * r0 := by
      calc 1000 * (inst.K : ℝ) ^ 3 * (4 * (inst.K : ℝ) ^ 2 * G * δ₀ * r0)
          = (4 * r0) * (1000 * (inst.K : ℝ) ^ 5 * G * δ₀) := by ring
        _ ≤ (4 * r0) * inst.eps1 ε := mul_le_mul_of_nonneg_left hδ_mul1 (by positivity)
        _ = 4 * inst.eps1 ε * r0 := by ring
    have h3 : 4 * (inst.K : ℝ) ^ 2 * G * δ₀ * r0 ≤ (4 / (1000 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    linarith
  -- (1) 2 δ₀ M < 10 E0 < Δl
  have hp1 : 2 * δ₀ * M < 10 * E0 ∧ 10 * E0 < Δl := by
    constructor
    · dsimp only [E0]
      have hδM : 0 < δ₀ * M := mul_pos hδ hM_pos
      have hKM : 2 * (δ₀ * M) ≤ (inst.K : ℝ) * (δ₀ * M) :=
        mul_le_mul_of_nonneg_right (by linarith) hδM.le
      linarith [inst.B_pos]
    · dsimp only [Δl]
      rw [lt_div_iff₀ hG_pos]
      have h4 : 10 * (E0 * G) ≤ (40 / (1000 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0 := by
        calc 10 * (E0 * G) ≤ 10 * ((4 / (1000 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0) := by linarith
          _ = (40 / (1000 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0 := by ring
      have hfrac : 40 / (1000 * (inst.K : ℝ) ^ 3) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have he1 : inst.eps1 ε < 1 := lt_of_le_of_lt (inst.eps1_le_inv_180 ε) (by norm_num)
      have hprod : (40 / (1000 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε < 1 := by
        calc (40 / (1000 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε
            < 1 * 1 := mul_lt_mul'' hfrac he1 (by positivity) he.le
          _ = 1 := one_mul 1
      have hlt_r0 : (40 / (1000 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0 < 1 * r0 :=
        mul_lt_mul_of_pos_right hprod hr0_pos
      linarith
  -- (2) 2 K² E0 ≤ (1/4) ε₁ r0
  have hp2 : 2 * (inst.K : ℝ) ^ 2 * E0 ≤ (1 / 4) * inst.eps1 ε * r0 := by
    have h1 : 1000 * (inst.K : ℝ) * G * (2 * (inst.K : ℝ) ^ 2 * E0) ≤
        8 * inst.eps1 ε * r0 := by
      have h2 : 2 * (inst.K : ℝ) ^ 2 * E0 ≤ 8 * (inst.K : ℝ) ^ 4 * δ₀ * r0 := by
        have := mul_le_mul_of_nonneg_left hE0_le (by positivity : (0 : ℝ) ≤ 2 * (inst.K : ℝ) ^ 2)
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1000 * (inst.K : ℝ) * G)
      calc 1000 * (inst.K : ℝ) * G * (2 * (inst.K : ℝ) ^ 2 * E0)
          ≤ 1000 * (inst.K : ℝ) * G * (8 * (inst.K : ℝ) ^ 4 * δ₀ * r0) := h3
        _ = (8 * r0) * (1000 * (inst.K : ℝ) ^ 5 * G * δ₀) := by ring
        _ ≤ (8 * r0) * inst.eps1 ε := mul_le_mul_of_nonneg_left hδ_mul1 (by positivity)
        _ = 8 * inst.eps1 ε * r0 := by ring
    have hG_K : (32 : ℝ) ≤ 1000 * (inst.K : ℝ) * G := by
      have : (32 : ℝ) ≤ 1000 * 3 * 360 := by norm_num
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hK (by norm_num : (0 : ℝ) ≤ 1000)) hG_ge
        (by norm_num) (by positivity)
      linarith
    have hE0_nn : 0 ≤ 2 * (inst.K : ℝ) ^ 2 * E0 := by dsimp only [E0]; have := inst.B_pos; positivity
    have h32 : 32 * (2 * (inst.K : ℝ) ^ 2 * E0) ≤ 8 * inst.eps1 ε * r0 :=
      le_trans (mul_le_mul_of_nonneg_right hG_K hE0_nn) h1
    linarith
  -- (3) K δ₀ M ≤ (1 / (4 K³)) ε₁ r0
  have hp3 : (inst.K : ℝ) * δ₀ * M ≤ (1 / (4 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0 := by
    have h1 : (inst.K : ℝ) * δ₀ * M ≤ 2 * (inst.K : ℝ) ^ 2 * δ₀ * r0 := by
      have := mul_le_mul_of_nonneg_left hM_le (by positivity : (0 : ℝ) ≤ (inst.K : ℝ) * δ₀)
      linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (inst.K : ℝ) ^ 3)]
    have h2 : (2 * (inst.K : ℝ) ^ 2 * δ₀ * r0) * (4 * (inst.K : ℝ) ^ 3) =
        8 * (inst.K : ℝ) ^ 5 * δ₀ * r0 := by ring
    have h3 : 8 * (inst.K : ℝ) ^ 5 * δ₀ * r0 ≤ inst.eps1 ε * r0 := by
      have h4 : 8 * (inst.K : ℝ) ^ 5 * δ₀ ≤ 1000 * (inst.K : ℝ) ^ 5 * G * δ₀ := by
        have h8 : (8 : ℝ) ≤ 1000 * G := by linarith
        calc 8 * (inst.K : ℝ) ^ 5 * δ₀
            = 8 * ((inst.K : ℝ) ^ 5 * δ₀) := by ring
          _ ≤ (1000 * G) * ((inst.K : ℝ) ^ 5 * δ₀) := mul_le_mul_of_nonneg_right h8 (by positivity)
          _ = 1000 * (inst.K : ℝ) ^ 5 * G * δ₀ := by ring
      exact mul_le_mul_of_nonneg_right (le_trans h4 hδ_mul1) hr0_pos.le
    have h1_mul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * (inst.K : ℝ) ^ 3)
    linarith
  -- (4) K² Δl + 2 K² ζ + K³ E0 ≤ (1/4) ε₁ r0
  have hp4 : (inst.K : ℝ) ^ 2 * Δl + 2 * (inst.K : ℝ) ^ 2 * ζ + (inst.K : ℝ) ^ 3 * E0 ≤
      (1 / 4) * inst.eps1 ε * r0 := by
    have hrew : (inst.K : ℝ) ^ 2 * Δl + 2 * (inst.K : ℝ) ^ 2 * ζ + (inst.K : ℝ) ^ 3 * E0 =
        3 * (inst.K : ℝ) ^ 2 * Δl + (4 * (inst.K : ℝ) ^ 2 + (inst.K : ℝ) ^ 3) * E0 := by
      dsimp only [ζ]; ring
    rw [hrew]
    have hΔ_le : 3 * (inst.K : ℝ) ^ 2 * Δl ≤ (3 / 100) * inst.eps1 ε * r0 := by
      dsimp only [Δl]
      have hG100 := inst.G_lev_ge_100K2 hε
      have h100 : 100 * (inst.K : ℝ) ^ 2 ≤ G * inst.eps1 ε := (div_le_iff₀ he).mp hG100
      have hmul := mul_le_mul_of_nonneg_right h100 hr0_pos.le
      have hdiv : 3 * (inst.K : ℝ) ^ 2 * (r0 / G) = (3 * (inst.K : ℝ) ^ 2 * r0) / G := by ring
      rw [hdiv, div_le_iff₀ hG_pos]
      have hring : (3 / 100) * inst.eps1 ε * r0 * G = (3 / 100) * (G * inst.eps1 ε * r0) := by ring
      linarith
    have hE_le : (4 * (inst.K : ℝ) ^ 2 + (inst.K : ℝ) ^ 3) * E0 ≤ (1 / 10) * inst.eps1 ε * r0 := by
      have hK23 : (inst.K : ℝ) ^ 2 ≤ (inst.K : ℝ) ^ 3 := by
        calc (inst.K : ℝ) ^ 2 = 1 * (inst.K : ℝ) ^ 2 := (one_mul _).symm
          _ ≤ (inst.K : ℝ) * (inst.K : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
          _ = (inst.K : ℝ) ^ 3 := by ring
      have hK3_le : 4 * (inst.K : ℝ) ^ 2 + (inst.K : ℝ) ^ 3 ≤ 5 * (inst.K : ℝ) ^ 3 := by linarith
      have hE0_nn : 0 ≤ E0 := by dsimp only [E0]; have := inst.B_pos; positivity
      have h1 : (4 * (inst.K : ℝ) ^ 2 + (inst.K : ℝ) ^ 3) * E0 ≤ 20 * (inst.K : ℝ) ^ 5 * δ₀ * r0 := by
        calc (4 * (inst.K : ℝ) ^ 2 + (inst.K : ℝ) ^ 3) * E0
            ≤ (5 * (inst.K : ℝ) ^ 3) * (4 * (inst.K : ℝ) ^ 2 * δ₀ * r0) :=
              mul_le_mul hK3_le hE0_le hE0_nn (by positivity)
          _ = 20 * (inst.K : ℝ) ^ 5 * δ₀ * r0 := by ring
      have h2 : 20 * (inst.K : ℝ) ^ 5 * δ₀ ≤ (1 / 10) * (1000 * (inst.K : ℝ) ^ 5 * G * δ₀) := by
        have h20 : (20 : ℝ) ≤ 100 * G := by linarith
        calc 20 * (inst.K : ℝ) ^ 5 * δ₀ = 20 * ((inst.K : ℝ) ^ 5 * δ₀) := by ring
          _ ≤ (100 * G) * ((inst.K : ℝ) ^ 5 * δ₀) := mul_le_mul_of_nonneg_right h20 (by positivity)
          _ = (1 / 10) * (1000 * (inst.K : ℝ) ^ 5 * G * δ₀) := by ring
      have h3 := mul_le_mul_of_nonneg_right (le_trans h2 (mul_le_mul_of_nonneg_left hδ_mul1 (by norm_num))) hr0_pos.le
      linarith
    have her0 : 0 ≤ inst.eps1 ε * r0 := mul_nonneg he.le hr0_pos.le
    linarith
  -- (5) Finite-λ and λ_min error budgets
  have hp5 :
      G * ((inst.K : ℝ) * inst.LambdaFin / inst.η) * (2 * E0) ≤
        inst.eps1 ε * (inst.Lambda / inst.η) * r0 ∧
      (inst.lambdaMin / inst.η) * (2 * (inst.K : ℝ) * E0) ≤
        inst.eps1 ε * (inst.Lambda / inst.η) * r0 := by
    have hLf := inst.LambdaFin_pos hΛ
    have hη := inst.hη_pos
    have h5a : G * ((inst.K : ℝ) * inst.LambdaFin / inst.η) * (2 * E0) ≤
        inst.eps1 ε * (inst.Lambda / inst.η) * r0 := by
      have h1 : G * ((inst.K : ℝ) * inst.LambdaFin / inst.η) * (2 * E0) ≤
          8 * (inst.K : ℝ) ^ 3 * G * inst.LambdaFin * δ₀ * r0 / inst.η := by
        have hmul := mul_le_mul_of_nonneg_left hE0_le
          (by positivity : (0 : ℝ) ≤ 2 * G * ((inst.K : ℝ) * inst.LambdaFin / inst.η))
        have heq1 : G * ((inst.K : ℝ) * inst.LambdaFin / inst.η) * (2 * E0) =
            2 * G * ((inst.K : ℝ) * inst.LambdaFin / inst.η) * E0 := by ring
        have heq2 : 2 * G * ((inst.K : ℝ) * inst.LambdaFin / inst.η) * (4 * (inst.K : ℝ) ^ 2 * δ₀ * r0) =
            8 * (inst.K : ℝ) ^ 3 * G * inst.LambdaFin * δ₀ * r0 / inst.η := by ring
        linarith
      have h2 : 8 * (inst.K : ℝ) ^ 3 * G * inst.LambdaFin * δ₀ ≤
          1000 * (inst.K : ℝ) ^ 4 * G * inst.LambdaFin * δ₀ := by
        have h8K : 8 * (inst.K : ℝ) ^ 3 ≤ 1000 * (inst.K : ℝ) ^ 4 := by
          calc 8 * (inst.K : ℝ) ^ 3 = 8 * (inst.K : ℝ) ^ 3 := rfl
            _ ≤ (1000 * (inst.K : ℝ)) * (inst.K : ℝ) ^ 3 :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = 1000 * (inst.K : ℝ) ^ 4 := by ring
        have hnn : 0 ≤ G * inst.LambdaFin * δ₀ := by positivity
        calc 8 * (inst.K : ℝ) ^ 3 * G * inst.LambdaFin * δ₀
            = (8 * (inst.K : ℝ) ^ 3) * (G * inst.LambdaFin * δ₀) := by ring
          _ ≤ (1000 * (inst.K : ℝ) ^ 4) * (G * inst.LambdaFin * δ₀) :=
              mul_le_mul_of_nonneg_right h8K hnn
          _ = 1000 * (inst.K : ℝ) ^ 4 * G * inst.LambdaFin * δ₀ := by ring
      have h3 : 8 * (inst.K : ℝ) ^ 3 * G * inst.LambdaFin * δ₀ * r0 / inst.η ≤
          inst.eps1 ε * (inst.Lambda / inst.η) * r0 := by
        have hnum := mul_le_mul_of_nonneg_right (le_trans h2 hδ_mul2) hr0_pos.le
        have hdiv := div_le_div_of_nonneg_right hnum hη.le
        calc 8 * (inst.K : ℝ) ^ 3 * G * inst.LambdaFin * δ₀ * r0 / inst.η
            ≤ inst.eps1 ε * inst.Lambda * r0 / inst.η := hdiv
          _ = inst.eps1 ε * (inst.Lambda / inst.η) * r0 := by ring
      exact le_trans h1 h3
    refine ⟨h5a, ?_⟩
    have hlm : inst.lambdaMin ≤ inst.LambdaFin := inst.lambdaMin_le_LambdaFin hΛ
    have hE0_nn : 0 ≤ E0 := by dsimp only [E0]; have := inst.B_pos; positivity
    have hG1 : (1 : ℝ) ≤ G := by linarith
    calc (inst.lambdaMin / inst.η) * (2 * (inst.K : ℝ) * E0)
        ≤ (inst.LambdaFin / inst.η) * (2 * (inst.K : ℝ) * E0) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlm hη.le) (by positivity)
      _ ≤ G * ((inst.LambdaFin / inst.η) * (2 * (inst.K : ℝ) * E0)) :=
          le_mul_of_one_le_left (by positivity) hG1
      _ = G * ((inst.K : ℝ) * inst.LambdaFin / inst.η) * (2 * E0) := by ring
      _ ≤ inst.eps1 ε * (inst.Lambda / inst.η) * r0 := h5a
  exact ⟨hp1, hp2, hp3, hp4, hp5⟩

-- Section 3.4c: Finite Profile Type and Cardinality (K(K + 4))^G

inductive ProfileMode (K : ℕ) : Type
  | skip
  | up
  | stay
  | rebound
  | drop1
  | esc (c : Fin (K - 1))
  deriving DecidableEq

def ProfileMode.equivSum (K : ℕ) : ProfileMode K ≃ Fin 5 ⊕ Fin (K - 1) where
  toFun
    | .skip => Sum.inl 0
    | .up => Sum.inl 1
    | .stay => Sum.inl 2
    | .rebound => Sum.inl 3
    | .drop1 => Sum.inl 4
    | .esc c => Sum.inr c
  invFun
    | Sum.inl ⟨0, _⟩ => .skip
    | Sum.inl ⟨1, _⟩ => .up
    | Sum.inl ⟨2, _⟩ => .stay
    | Sum.inl ⟨3, _⟩ => .rebound
    | Sum.inl ⟨4, _⟩ => .drop1
    | Sum.inr c => .esc c
  left_inv m := by cases m <;> rfl
  right_inv x := by
    rcases x with ⟨n, hn⟩ | c
    · interval_cases n <;> rfl
    · rfl

instance instFintypeProfileMode (K : ℕ) : Fintype (ProfileMode K) :=
  Fintype.ofEquiv _ (ProfileMode.equivSum K).symm

lemma card_ProfileMode {K : ℕ} (hK : 1 ≤ K) : Fintype.card (ProfileMode K) = K + 4 := by
  rw [Fintype.card_congr (ProfileMode.equivSum K), Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
  omega

abbrev Profile (K G : ℕ) : Type := (Fin G → Fin K) × (Fin G → ProfileMode K)

lemma card_Profile {K : ℕ} (hK : 1 ≤ K) (G : ℕ) :
    Fintype.card (Profile K G) = (K * (K + 4)) ^ G := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, card_ProfileMode hK, ← mul_pow]

def escArm (c : Fin (inst.K - 1)) : Fin inst.K :=
  ⟨c.1 + 1, by have := c.2; have := inst.hK; omega⟩

def armToEsc {c : Fin inst.K} (hc : inst.arm0 < c) : Fin (inst.K - 1) :=
  ⟨c.1 - 1, by have h1 : 0 < c.1 := hc; have h2 := c.2; omega⟩

lemma escArm_armToEsc {c : Fin inst.K} (hc : inst.arm0 < c) :
    inst.escArm (inst.armToEsc hc) = c := by
  apply Fin.ext
  have h1 : 0 < c.1 := hc
  dsimp only [escArm, armToEsc]
  omega

-- Section 3.4d: Level Stopping Times and Deterministic Mode Lower Bounds

def levelVal (_ : Instance) (G : ℕ) (r0 : ℝ) (g : ℕ) : ℝ := (g : ℝ) / (G : ℝ) * r0

def tauTilde (M : ℝ) (G : ℕ) (r0 : ℝ) (g : ℕ) : AdaptedStop inst.K (inst.Nmax M) :=
  AdaptedStop.hitting inst 0 (inst.Nmax M)
    (fun θ => inst.levelVal G r0 g ≤ -inst.thetaMax2 θ)
    (measurableSet_le measurable_const inst.measurable_thetaMax2.neg)

def sigmaTilde (M m : ℝ) : AdaptedStop inst.K (inst.Nmax M) :=
  AdaptedStop.hitting inst 0 (inst.Nmax M)
    (fun θ => m ≤ inst.Dgap θ)
    (measurableSet_le measurable_const inst.measurable_Dgap)

lemma tauTilde_zero (M : ℝ) (G : ℕ) (r0 : ℝ) (ω : ℕ → Step inst.K) :
    (inst.tauTilde M G r0 0).toFun ω = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact AdaptedStop.hitting_le_of_holds inst 0 (inst.Nmax M) _ _ (Nat.zero_le _)
    (by unfold levelVal; simp [trajTheta, inst.thetaMax2_zero])

lemma tauTilde_mono (M : ℝ) (G : ℕ) {r0 : ℝ} (hr0 : 0 ≤ r0) {g₁ g₂ : ℕ} (hg : g₁ ≤ g₂)
    (ω : ℕ → Step inst.K) :
    (inst.tauTilde M G r0 g₁).toFun ω ≤ (inst.tauTilde M G r0 g₂).toFun ω := by
  by_cases hlt : (inst.tauTilde M G r0 g₂).toFun ω < inst.Nmax M
  · have hhold2 := AdaptedStop.hitting_holds_of_lt inst 0 _ _ hlt
    have hle_val : inst.levelVal G r0 g₁ ≤ inst.levelVal G r0 g₂ := by
      unfold levelVal
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hg) (Nat.cast_nonneg _)) hr0
    exact AdaptedStop.hitting_le_of_holds inst 0 (inst.Nmax M) _ _ hlt.le (le_trans hle_val hhold2)
  · have heq : (inst.tauTilde M G r0 g₂).toFun ω = inst.Nmax M :=
      le_antisymm ((inst.tauTilde M G r0 g₂).le_bound ω) (not_lt.mp hlt)
    rw [heq]; exact (inst.tauTilde M G r0 g₁).le_bound ω

def nuTilde (M δ₀ : ℝ) (G : ℕ) {r0 : ℝ} (hr0 : 0 ≤ r0) (g : ℕ) (j : Fin inst.K) :
    AdaptedStop inst.K (inst.Nmax M) :=
  AdaptedStop.hittingAfter inst 0
    (inst.tauTilde M G r0 (g - 1)) (inst.tauTilde M G r0 g)
    (fun ω => inst.tauTilde_mono M G hr0 (Nat.sub_le g 1) ω)
    (fun θ => θ j ≤ inst.thetaMax2 θ + 2 * δ₀ * M)
    (measurableSet_le (measurable_pi_apply j) (inst.measurable_thetaMax2.add measurable_const))

-- Property (★) at level g ∈ {1, ..., G}
lemma level_star_bounds {M δ₀ m r0 : ℝ} {G : ℕ}
    (hδ₀ : 0 < δ₀) (hM : 0 < M) (hr0 : 0 < r0) (hG : 1 ≤ G)
    (h10E0 : 10 * ((inst.K : ℝ) * δ₀ * M + 2 * inst.B) < r0 / (G : ℝ))
    (h2δM : 2 * δ₀ * M < 10 * ((inst.K : ℝ) * δ₀ * M + 2 * inst.B))
    {ω : ℕ → Step inst.K} (hv : inst.ValidTraj ω) (hnotB : ω ∉ inst.badEvent M δ₀)
    {σ : ℕ} (hDσ : m ≤ inst.Dgap (inst.trajTheta 0 ω σ))
    (hnorm : ∀ n ≤ σ, inst.thetaNormInf (inst.trajTheta 0 ω n) ≤ M)
    (hRσ : r0 ≤ inst.runningRecord ω σ)
    {g : ℕ} (hg1 : 1 ≤ g) (hgG : g ≤ G) :
    let E0 := (inst.K : ℝ) * δ₀ * M + 2 * inst.B
    let τg := (inst.tauTilde M G r0 g).toFun ω
    let lg := inst.levelVal G r0 g
    τg ≤ σ ∧ τg < inst.Nmax M ∧
    lg ≤ -inst.thetaMax2 (inst.trajTheta 0 ω τg) ∧
    -inst.thetaMax2 (inst.trajTheta 0 ω τg) ≤ lg + inst.B ∧
    inst.runningRecord ω τg = -inst.thetaMax2 (inst.trajTheta 0 ω τg) ∧
    ∃ J : Fin inst.K,
      inst.thetaMax2 (inst.trajTheta 0 ω τg) + 2 * δ₀ * M < inst.trajTheta 0 ω τg J ∧
      (∀ a : Fin inst.K, a ≠ J →
        -lg - E0 ≤ inst.trajTheta 0 ω τg a ∧ inst.trajTheta 0 ω τg a ≤ -lg) ∧
      ((inst.K : ℝ) - 1) * lg ≤ inst.trajTheta 0 ω τg J ∧
      inst.trajTheta 0 ω τg J ≤ ((inst.K : ℝ) - 1) * lg + ((inst.K : ℝ) - 1) * E0 := by
  intro E0 τg lg
  obtain ⟨hσ_lt, hinv2, _, _, _⟩ := inst.running_record_invariant hδ₀ hM hv hnotB hDσ hnorm
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (by omega : 0 < G)
  have hlg_ge_Δ : r0 / (G : ℝ) ≤ lg := by
    dsimp only [lg, levelVal]
    have hg1' : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
    calc r0 / (G : ℝ) = (1 : ℝ) / (G : ℝ) * r0 := by ring
      _ ≤ (g : ℝ) / (G : ℝ) * r0 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hg1' hG_pos.le) hr0.le
  have hlg_le_r0 : lg ≤ r0 := by
    dsimp only [lg, levelVal]
    have hgG' : (g : ℝ) ≤ (G : ℝ) := by exact_mod_cast hgG
    have hdiv : (g : ℝ) / (G : ℝ) ≤ 1 := (div_le_one hG_pos).mpr hgG'
    calc (g : ℝ) / (G : ℝ) * r0 ≤ 1 * r0 := mul_le_mul_of_nonneg_right hdiv hr0.le
      _ = r0 := one_mul r0
  -- τg ≤ σ < Nmax M
  obtain ⟨k0, hk0_mem, hk0_eq⟩ := Finset.exists_mem_eq_sup'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos σ)⟩
    (fun k => -inst.thetaMax2 (inst.trajTheta 0 ω k))
  have hk0_le_σ : k0 ≤ σ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk0_mem)
  have hk0_hold : lg ≤ -inst.thetaMax2 (inst.trajTheta 0 ω k0) := by
    have : inst.runningRecord ω σ = -inst.thetaMax2 (inst.trajTheta 0 ω k0) := hk0_eq
    linarith
  have hτg_le_k0 : τg ≤ k0 :=
    AdaptedStop.hitting_le_of_holds inst 0 (inst.Nmax M) _ _ (le_trans hk0_le_σ hσ_lt.le) hk0_hold
  have hτg_le_σ : τg ≤ σ := le_trans hτg_le_k0 hk0_le_σ
  have hτg_lt_N : τg < inst.Nmax M := lt_of_le_of_lt hτg_le_σ hσ_lt
  have hhold : lg ≤ -inst.thetaMax2 (inst.trajTheta 0 ω τg) :=
    AdaptedStop.hitting_holds_of_lt inst 0 _ _ hτg_lt_N
  have hlg_pos : 0 < lg := lt_of_lt_of_le (by positivity) hlg_ge_Δ
  have hτg_pos : 1 ≤ τg := by
    by_contra h0
    have hτ0 : τg = 0 := by omega
    rw [hτ0, trajTheta, inst.thetaMax2_zero, neg_zero] at hhold
    linarith
  have hprev_lt : -inst.thetaMax2 (inst.trajTheta 0 ω (τg - 1)) < lg := by
    have hlt_prev : τg - 1 < (inst.tauTilde M G r0 g).toFun ω := by dsimp only [τg]; omega
    exact not_le.mp (AdaptedStop.hitting_not_of_lt inst 0 _ _ hlt_prev)
  have hstep_B : |inst.thetaMax2 (inst.trajTheta 0 ω τg) -
      inst.thetaMax2 (inst.trajTheta 0 ω (τg - 1))| ≤ inst.B := by
    refine le_trans (inst.abs_thetaMax2_sub_le _ _) ?_
    rw [inst.thetaNormInf_le_iff]
    intro a
    have hsucc : (τg - 1) + 1 = τg := by omega
    have hdiff : inst.trajTheta 0 ω τg a - inst.trajTheta 0 ω (τg - 1) a =
        inst.stepDelta (ω τg) a := by
      conv_lhs => rw [← hsucc]
      simp [trajTheta, hsucc]
    rw [hdiff]
    exact inst.abs_stepDelta_le (hv τg) a
  have hupper_m2 : -inst.thetaMax2 (inst.trajTheta 0 ω τg) ≤ lg + inst.B := by
    have := (abs_le.mp hstep_B).1; linarith
  have hR_eq : inst.runningRecord ω τg = -inst.thetaMax2 (inst.trajTheta 0 ω τg) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun k hk => ?_
      have hk_le : k ≤ τg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases eq_or_lt_of_le hk_le with rfl | hlt
      · exact le_rfl
      · have hnot := AdaptedStop.hitting_not_of_lt inst 0 _ _ hlt
        linarith [not_le.mp hnot]
    · exact inst.neg_thetaMax2_le_runningRecord ω le_rfl
  -- Unique leader J
  obtain ⟨J, hJ_eq⟩ := inst.exists_eq_thetaMax1 (inst.trajTheta 0 ω τg)
  have hJ_nn : 0 ≤ inst.trajTheta 0 ω τg J := by
    rw [hJ_eq]; exact inst.thetaMax1_nonneg_of_sum_zero (inst.sum_trajTheta (θ₀ := 0) (by simp) ω τg)
  have hJ_gt : inst.thetaMax2 (inst.trajTheta 0 ω τg) + 2 * δ₀ * M < inst.trajTheta 0 ω τg J := by
    linarith
  have hne_bounds : ∀ a : Fin inst.K, a ≠ J →
      -lg - E0 ≤ inst.trajTheta 0 ω τg a ∧ inst.trajTheta 0 ω τg a ≤ -lg := by
    intro a ha
    have hle_m2 : inst.trajTheta 0 ω τg a ≤ inst.thetaMax2 (inst.trajTheta 0 ω τg) :=
      (inst.eq_thetaMax1_of_thetaMax2_lt (by linarith [mul_pos hδ₀ hM])).2 a ha
    have hlow := hinv2 τg hτg_le_σ a
    rw [hR_eq] at hlow
    exact ⟨by dsimp only [E0]; linarith, by linarith⟩
  have hsum0 := inst.sum_trajTheta (θ₀ := 0) (by simp) ω τg
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ J)] at hsum0
  have hsum_er_lo : ∑ a ∈ Finset.univ.erase J, (-lg - E0) ≤
      ∑ a ∈ Finset.univ.erase J, inst.trajTheta 0 ω τg a :=
    Finset.sum_le_sum fun a ha => (hne_bounds a (Finset.mem_erase.mp ha).1).1
  have hsum_er_hi : ∑ a ∈ Finset.univ.erase J, inst.trajTheta 0 ω τg a ≤
      ∑ a ∈ Finset.univ.erase J, (-lg) :=
    Finset.sum_le_sum fun a ha => (hne_bounds a (Finset.mem_erase.mp ha).1).2
  have hcard : ((Finset.univ.erase J).card : ℝ) = (inst.K : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ J), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by have := inst.hK; omega : 1 ≤ inst.K), Nat.cast_one]
  simp only [Finset.sum_const, nsmul_eq_mul, hcard] at hsum_er_lo hsum_er_hi
  refine ⟨hτg_le_σ, hτg_lt_N, hhold, hupper_m2, hR_eq, J, hJ_gt, hne_bounds,
    by linarith, by linarith⟩

-- Weighted order potential ∑ (a + 1) θ(a) and its level bounds

def orderPot (θ : Fin inst.K → ℝ) : ℝ :=
  ∑ a : Fin inst.K, ((a.1 + 1 : ℕ) : ℝ) * θ a

lemma orderPot_diff_eq_sum (ω : ℕ → Step inst.K) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) :
    inst.orderPot (inst.trajTheta 0 ω t₂) - inst.orderPot (inst.trajTheta 0 ω t₁) =
      ∑ k ∈ Finset.Ico t₁ t₂, ∑ a : Fin inst.K, ((a.1 + 1 : ℕ) : ℝ) * inst.stepDelta (ω (k + 1)) a := by
  unfold orderPot
  rw [← Finset.sum_sub_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_sub, ← Finset.mul_sum]
  congr 1
  rw [inst.trajTheta_eq_sum, inst.trajTheta_eq_sum, Pi.zero_apply, zero_add, zero_add]
  have hsplit := Finset.sum_range_add_sum_Ico (f := fun k => inst.stepDelta (ω (k + 1)) a) h12
  linarith

lemma sum_arm_weights :
    ∑ a : Fin inst.K, ((a.1 + 1 : ℕ) : ℝ) = (inst.K : ℝ) * ((inst.K : ℝ) + 1) / 2 := by
  have hnat : 2 * ∑ a : Fin inst.K, (a.1 + 1) = inst.K * (inst.K + 1) := by
    have h1 : ∑ a : Fin inst.K, (a.1 + 1) = ∑ i ∈ Finset.range inst.K, (i + 1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => i + 1)]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have h2 := Finset.sum_range_id_mul_two inst.K
    have hK := inst.hK
    zify [show 1 ≤ inst.K by omega] at h2 ⊢
    nlinarith
  have hcast : (2 : ℝ) * ∑ a : Fin inst.K, ((a.1 + 1 : ℕ) : ℝ) =
      (inst.K : ℝ) * ((inst.K : ℝ) + 1) := by
    exact_mod_cast hnat
  linarith

lemma orderPot_bounds_at_level {θ : Fin inst.K → ℝ} (hsum : ∑ a : Fin inst.K, θ a = 0)
    {lg E0 : ℝ} (hE0 : 0 ≤ E0) {j : Fin inst.K}
    (hne : ∀ a : Fin inst.K, a ≠ j → -lg - E0 ≤ θ a ∧ θ a ≤ -lg) :
    (inst.K : ℝ) * lg * (((j.1 + 1 : ℕ) : ℝ) - ((inst.K : ℝ) + 1) / 2) -
        (inst.K : ℝ) ^ 2 * E0 ≤ inst.orderPot θ ∧
    inst.orderPot θ ≤
      (inst.K : ℝ) * lg * (((j.1 + 1 : ℕ) : ℝ) - ((inst.K : ℝ) + 1) / 2) +
        (inst.K : ℝ) ^ 2 * E0 := by
  have hsum_er : ∑ a ∈ Finset.univ.erase j, (-lg - E0) ≤ ∑ a ∈ Finset.univ.erase j, θ a ∧
      ∑ a ∈ Finset.univ.erase j, θ a ≤ ∑ a ∈ Finset.univ.erase j, (-lg) :=
    ⟨Finset.sum_le_sum fun a ha => (hne a (Finset.mem_erase.mp ha).1).1,
     Finset.sum_le_sum fun a ha => (hne a (Finset.mem_erase.mp ha).1).2⟩
  have hcard : ((Finset.univ.erase j).card : ℝ) = (inst.K : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by have := inst.hK; omega : 1 ≤ inst.K), Nat.cast_one]
  simp only [Finset.sum_const, nsmul_eq_mul, hcard] at hsum_er
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum
  have hj_lo : ((inst.K : ℝ) - 1) * lg ≤ θ j := by linarith [hsum_er.2]
  have hj_hi : θ j ≤ ((inst.K : ℝ) - 1) * lg + ((inst.K : ℝ) - 1) * E0 := by linarith [hsum_er.1]
  have hdecomp : inst.orderPot θ =
      -((inst.K : ℝ) * ((inst.K : ℝ) + 1) / 2) * lg +
      ((j.1 + 1 : ℕ) : ℝ) * (θ j + lg) +
      ∑ a ∈ Finset.univ.erase j, ((a.1 + 1 : ℕ) : ℝ) * (θ a + lg) := by
    unfold orderPot
    have hadd : ∑ a : Fin inst.K, ((a.1 + 1 : ℕ) : ℝ) * θ a =
        ∑ a : Fin inst.K, ((a.1 + 1 : ℕ) : ℝ) * (θ a + lg) -
        (∑ a : Fin inst.K, ((a.1 + 1 : ℕ) : ℝ)) * lg := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hadd, inst.sum_arm_weights, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    ring
  have hw_le : ∀ a : Fin inst.K, ((a.1 + 1 : ℕ) : ℝ) ≤ (inst.K : ℝ) := fun a => by
    exact_mod_cast (Nat.succ_le_of_lt a.2)
  have hw_nn : ∀ a : Fin inst.K, (0 : ℝ) ≤ ((a.1 + 1 : ℕ) : ℝ) := fun a => Nat.cast_nonneg _
  have her_lo : -((inst.K : ℝ) ^ 2 * E0) ≤
      ∑ a ∈ Finset.univ.erase j, ((a.1 + 1 : ℕ) : ℝ) * (θ a + lg) := by
    calc -((inst.K : ℝ) ^ 2 * E0)
        ≤ -(((inst.K : ℝ) - 1) * ((inst.K : ℝ) * E0)) := by
          have := inst.K_cast_pos; nlinarith
      _ = ∑ _a ∈ Finset.univ.erase j, -((inst.K : ℝ) * E0) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ ∑ a ∈ Finset.univ.erase j, ((a.1 + 1 : ℕ) : ℝ) * (θ a + lg) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have h1 : -E0 ≤ θ a + lg := by linarith [(hne a (Finset.mem_erase.mp ha).1).1]
          have h2 : -((inst.K : ℝ) * E0) ≤ ((a.1 + 1 : ℕ) : ℝ) * (-E0) := by nlinarith [hw_le a]
          have h3 : ((a.1 + 1 : ℕ) : ℝ) * (-E0) ≤ ((a.1 + 1 : ℕ) : ℝ) * (θ a + lg) :=
            mul_le_mul_of_nonneg_left h1 (hw_nn a)
          linarith
  have her_hi : ∑ a ∈ Finset.univ.erase j, ((a.1 + 1 : ℕ) : ℝ) * (θ a + lg) ≤ 0 :=
    Finset.sum_nonpos fun a ha =>
      mul_nonpos_of_nonneg_of_nonpos (hw_nn a) (by linarith [(hne a (Finset.mem_erase.mp ha).1).2])
  have hj_term_lo : ((j.1 + 1 : ℕ) : ℝ) * ((inst.K : ℝ) * lg) ≤
      ((j.1 + 1 : ℕ) : ℝ) * (θ j + lg) :=
    mul_le_mul_of_nonneg_left (by linarith) (hw_nn j)
  have hj_term_hi : ((j.1 + 1 : ℕ) : ℝ) * (θ j + lg) ≤
      ((j.1 + 1 : ℕ) : ℝ) * ((inst.K : ℝ) * lg) + (inst.K : ℝ) ^ 2 * E0 := by
    have h1 : θ j + lg ≤ (inst.K : ℝ) * lg + ((inst.K : ℝ) - 1) * E0 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (hw_nn j)
    have h3 : ((j.1 + 1 : ℕ) : ℝ) * (((inst.K : ℝ) - 1) * E0) ≤ (inst.K : ℝ) ^ 2 * E0 := by
      have hK := inst.K_cast_pos; nlinarith [hw_le j]
    linarith
  have halg : -((inst.K : ℝ) * ((inst.K : ℝ) + 1) / 2) * lg +
      ((j.1 + 1 : ℕ) : ℝ) * ((inst.K : ℝ) * lg) =
      (inst.K : ℝ) * lg * (((j.1 + 1 : ℕ) : ℝ) - ((inst.K : ℝ) + 1) / 2) := by ring
  rw [hdecomp]
  exact ⟨by linarith, by linarith⟩

-- Deterministic mode lower bounds for Lemma 3.6:
-- (1) Mode `up`
lemma mode_up_lower (hΛ : inst.LambdaENN ≠ ⊤) {ε M r0 : ℝ} (hε : 0 < ε)
    (hM : inst.m0_thresh ε ≤ M) (hr0_lo : M / (2 * (inst.K : ℝ)) ≤ r0)
    {ω : ℕ → Step inst.K} {g : ℕ} (hg0 : inst.g0_lev ε ≤ g - 1) (hg1 : 1 ≤ g)
    {jprev jcur : Fin inst.K} (hj_lt : jprev < jcur)
    {tprev tcur : ℕ} (ht_le : tprev ≤ tcur)
    (hstar_prev : ∀ a : Fin inst.K, a ≠ jprev →
      -inst.levelVal (inst.G_lev ε) r0 (g - 1) - ((inst.K : ℝ) * inst.delta0 ε * M + 2 * inst.B) ≤
        inst.trajTheta 0 ω tprev a ∧
      inst.trajTheta 0 ω tprev a ≤ -inst.levelVal (inst.G_lev ε) r0 (g - 1))
    (hstar_cur : ∀ a : Fin inst.K, a ≠ jcur →
      -inst.levelVal (inst.G_lev ε) r0 g - ((inst.K : ℝ) * inst.delta0 ε * M + 2 * inst.B) ≤
        inst.trajTheta 0 ω tcur a ∧
      inst.trajTheta 0 ω tcur a ≤ -inst.levelVal (inst.G_lev ε) r0 g) :
    inst.gamma0 ε * r0 ≤
      (inst.lambdaMinAll / ((inst.K : ℝ) * inst.η)) *
        (inst.orderPot (inst.trajTheta 0 ω tcur) - inst.orderPot (inst.trajTheta 0 ω tprev)) := by
  have _ := ht_le
  set E0 := (inst.K : ℝ) * inst.delta0 ε * M + 2 * inst.B
  set G : ℝ := (inst.G_lev ε : ℝ)
  have hG_pos : 0 < G := by dsimp only [G]; exact_mod_cast inst.G_lev_pos hε
  have hM1 : 1 ≤ M := le_trans (inst.m0_thresh_ge_one ε) hM
  have hr0_pos : 0 < r0 := lt_of_lt_of_le (by have := inst.K_cast_pos; positivity) hr0_lo
  have hE0_nn : 0 ≤ E0 := by dsimp only [E0]; have := inst.delta0_pos hΛ hε; have := inst.B_pos; positivity
  have hlo := (inst.orderPot_bounds_at_level (inst.sum_trajTheta (θ₀ := 0) (by simp) ω tcur)
    hE0_nn hstar_cur).1
  have hhi := (inst.orderPot_bounds_at_level (inst.sum_trajTheta (θ₀ := 0) (by simp) ω tprev)
    hE0_nn hstar_prev).2
  set lprev := inst.levelVal (inst.G_lev ε) r0 (g - 1)
  set lcur := inst.levelVal (inst.G_lev ε) r0 g
  set Δl := r0 / G
  have hl_diff : lcur = lprev + Δl := by
    dsimp only [lcur, lprev, Δl, levelVal]
    have hgcast : ((g - 1 : ℕ) : ℝ) + 1 = (g : ℝ) := by
      rw [Nat.cast_sub hg1, Nat.cast_one]; ring
    rw [← hgcast]; ring
  have hlprev_ge : inst.eps1 ε * r0 ≤ lprev := by
    dsimp only [lprev, levelVal]
    have hg0_le : inst.eps1 ε * G ≤ ((g - 1 : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hg0)
    have hdiv : inst.eps1 ε ≤ ((g - 1 : ℕ) : ℝ) / G := (le_div_iff₀ hG_pos).mpr hg0_le
    exact mul_le_mul_of_nonneg_right hdiv hr0_pos.le
  have hj_diff : (1 : ℝ) ≤ ((jcur.1 + 1 : ℕ) : ℝ) - ((jprev.1 + 1 : ℕ) : ℝ) := by
    have hnat : jprev.1 + 1 ≤ jcur.1 := hj_lt
    have hcast : (jprev.1 : ℝ) + 1 ≤ (jcur.1 : ℝ) := by exact_mod_cast hnat
    push_cast; linarith
  have hj_abs : -((inst.K : ℝ)) ≤ ((jcur.1 + 1 : ℕ) : ℝ) - ((inst.K : ℝ) + 1) / 2 := by
    have : (1 : ℝ) ≤ ((jcur.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos jcur.1
    linarith [inst.K_cast_pos]
  have hΔl_le : (inst.K : ℝ) ^ 2 * Δl ≤ (1 / 100) * inst.eps1 ε * r0 := by
    dsimp only [Δl]
    have hG100 := inst.G_lev_ge_100K2 hε
    have h100 : 100 * (inst.K : ℝ) ^ 2 ≤ G * inst.eps1 ε := (div_le_iff₀ (inst.eps1_pos hε)).mp hG100
    have hmul := mul_le_mul_of_nonneg_right h100 hr0_pos.le
    rw [show (inst.K : ℝ) ^ 2 * (r0 / G) = ((inst.K : ℝ) ^ 2 * r0) / G by ring,
        div_le_iff₀ hG_pos]
    have hring : (1 / 100) * inst.eps1 ε * r0 * G = (1 / 100) * (G * inst.eps1 ε * r0) := by ring
    linarith
  have hp2 := (inst.props_1_to_5 hΛ hε hM hr0_lo).2.1
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  have hdiff_ge : (1 / 2) * (inst.K : ℝ) * inst.eps1 ε * r0 ≤
      inst.orderPot (inst.trajTheta 0 ω tcur) - inst.orderPot (inst.trajTheta 0 ω tprev) := by
    have halg : (inst.K : ℝ) * lcur * (((jcur.1 + 1 : ℕ) : ℝ) - ((inst.K : ℝ) + 1) / 2) -
        (inst.K : ℝ) * lprev * (((jprev.1 + 1 : ℕ) : ℝ) - ((inst.K : ℝ) + 1) / 2) =
        (inst.K : ℝ) * lprev * (((jcur.1 + 1 : ℕ) : ℝ) - ((jprev.1 + 1 : ℕ) : ℝ)) +
        (inst.K : ℝ) * Δl * (((jcur.1 + 1 : ℕ) : ℝ) - ((inst.K : ℝ) + 1) / 2) := by
      rw [hl_diff]; ring
    have hterm1 : (inst.K : ℝ) * (inst.eps1 ε * r0) ≤
        (inst.K : ℝ) * lprev * (((jcur.1 + 1 : ℕ) : ℝ) - ((jprev.1 + 1 : ℕ) : ℝ)) := by
      have hKl : (inst.K : ℝ) * (inst.eps1 ε * r0) ≤ (inst.K : ℝ) * lprev :=
        mul_le_mul_of_nonneg_left hlprev_ge inst.K_cast_pos.le
      have hlprev_nn : 0 ≤ lprev := le_trans (mul_nonneg (inst.eps1_pos hε).le hr0_pos.le) hlprev_ge
      exact le_trans hKl (le_mul_of_one_le_right (mul_nonneg inst.K_cast_pos.le hlprev_nn) hj_diff)
    have hterm2 : -((inst.K : ℝ) ^ 2 * Δl) ≤
        (inst.K : ℝ) * Δl * (((jcur.1 + 1 : ℕ) : ℝ) - ((inst.K : ℝ) + 1) / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hj_abs (by positivity : (0 : ℝ) ≤ (inst.K : ℝ) * Δl)
      linarith
    have he_r0 : 0 ≤ inst.eps1 ε * r0 := mul_nonneg (inst.eps1_pos hε).le hr0_pos.le
    have h1K : 1 * (inst.eps1 ε * r0) ≤ (inst.K : ℝ) * (inst.eps1 ε * r0) :=
      mul_le_mul_of_nonneg_right (by linarith) he_r0
    have hhalf_eq : (1 / 2) * (inst.K : ℝ) * inst.eps1 ε * r0 =
        (1 / 2) * ((inst.K : ℝ) * (inst.eps1 ε * r0)) := by ring
    have hp2' : 2 * (inst.K : ℝ) ^ 2 * E0 ≤ (1 / 4) * (inst.eps1 ε * r0) := by
      have : 2 * (inst.K : ℝ) ^ 2 * E0 ≤ (1 / 4) * inst.eps1 ε * r0 := hp2
      linarith only [this]
    have hΔl' : (inst.K : ℝ) ^ 2 * Δl ≤ (1 / 100) * (inst.eps1 ε * r0) := by
      linarith only [hΔl_le]
    linarith only [hlo, hhi, halg, hterm1, hterm2, hp2', hΔl', h1K, hhalf_eq, he_r0]
  have hcoeff_nn : 0 ≤ inst.lambdaMinAll / ((inst.K : ℝ) * inst.η) := by
    have := inst.lambdaMinAll_pos hΛ; have := inst.K_cast_pos; have := inst.hη_pos; positivity
  have hmul := mul_le_mul_of_nonneg_left hdiff_ge hcoeff_nn
  have hsimp : (inst.lambdaMinAll / ((inst.K : ℝ) * inst.η)) *
      ((1 / 2) * (inst.K : ℝ) * inst.eps1 ε * r0) =
      (inst.lambdaMinAll / (2 * inst.η)) * inst.eps1 ε * r0 := by
    field_simp [inst.K_cast_pos.ne', inst.hη_pos.ne']
  have hγ_le : inst.gamma0 ε * r0 ≤ (inst.lambdaMinAll / (2 * inst.η)) * inst.eps1 ε * r0 := by
    unfold gamma0
    have hK3 : (2 : ℝ) ≤ 4 * (inst.K : ℝ) ^ 3 := by nlinarith
    have hdiv : inst.lambdaMinAll / (4 * (inst.K : ℝ) ^ 3 * inst.η) ≤
        inst.lambdaMinAll / (2 * inst.η) :=
      div_le_div_of_nonneg_left (inst.lambdaMinAll_pos hΛ).le (by have := inst.hη_pos; positivity)
        (by nlinarith [inst.hη_pos])
    have he_r0 : 0 ≤ inst.eps1 ε * r0 := mul_nonneg (inst.eps1_pos hε).le hr0_pos.le
    calc inst.lambdaMinAll / (4 * (inst.K : ℝ) ^ 3 * inst.η) * inst.eps1 ε * r0
        = (inst.lambdaMinAll / (4 * (inst.K : ℝ) ^ 3 * inst.η)) * (inst.eps1 ε * r0) := by ring
      _ ≤ (inst.lambdaMinAll / (2 * inst.η)) * (inst.eps1 ε * r0) :=
          mul_le_mul_of_nonneg_right hdiv he_r0
      _ = (inst.lambdaMinAll / (2 * inst.η)) * inst.eps1 ε * r0 := by ring
  linarith

-- (2) Helper: total displacement of arm `a ≠ j` from all pairs avoiding `j` while `j` strictly leads
lemma inactive_other_pairs_disp {M δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hM : 0 < M)
    {ω : ℕ → Step inst.K} (hv : inst.ValidTraj ω) (hnot2 : ω ∉ inst.badEvent2 M δ₀)
    {a j : Fin inst.K} (haj : a ≠ j)
    {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (ht2N : t₂ ≤ inst.Nmax M)
    (hdom : ∀ k ∈ Finset.Ico t₁ t₂,
      inst.thetaMax2 (inst.trajTheta 0 ω k) + 2 * δ₀ * M < inst.trajTheta 0 ω k j) :
    |(inst.trajTheta 0 ω t₂ a - inst.trajTheta 0 ω t₁ a) -
      ∑ k ∈ Finset.Ico t₁ t₂,
        if inst.isUnorderedPair a j (ω (k + 1)) then inst.stepDelta (ω (k + 1)) a else 0| ≤
      ((inst.K : ℝ) - 1) * δ₀ * M := by
  have htel : inst.trajTheta 0 ω t₂ a - inst.trajTheta 0 ω t₁ a =
      ∑ k ∈ Finset.Ico t₁ t₂, inst.stepDelta (ω (k + 1)) a := by
    rw [inst.trajTheta_eq_sum, inst.trajTheta_eq_sum, Pi.zero_apply, zero_add, zero_add]
    have hsplit := Finset.sum_range_add_sum_Ico (f := fun k => inst.stepDelta (ω (k + 1)) a) h12
    linarith
  rw [htel, ← Finset.sum_sub_distrib]
  have hpt : ∀ k ∈ Finset.Ico t₁ t₂,
      |inst.stepDelta (ω (k + 1)) a -
        (if inst.isUnorderedPair a j (ω (k + 1)) then inst.stepDelta (ω (k + 1)) a else 0)| ≤
      ∑ b ∈ (Finset.univ.erase a).erase j,
        if inst.isUnorderedPair a b (ω (k + 1)) then |inst.stepDelta (ω (k + 1)) a| else 0 := by
    intro k _
    by_cases hpj : inst.isUnorderedPair a j (ω (k + 1))
    · rw [if_pos hpj, sub_self, abs_zero]
      exact Finset.sum_nonneg fun b _ => by split_ifs <;> positivity
    · rw [if_neg hpj, sub_zero]
      by_cases hdiag : (ω (k + 1)).1.1 = (ω (k + 1)).1.2
      · rw [inst.stepDelta_diag hdiag a, abs_zero]
        exact Finset.sum_nonneg fun b _ => by split_ifs <;> positivity
      · by_cases h1 : (ω (k + 1)).1.1 = a
        · have hb_ne_a : (ω (k + 1)).1.2 ≠ a := by rw [← h1]; exact Ne.symm hdiag
          have hb_ne_j : (ω (k + 1)).1.2 ≠ j := fun h => hpj (Or.inl ⟨h1, h⟩)
          have hb_mem : (ω (k + 1)).1.2 ∈ (Finset.univ.erase a).erase j :=
            Finset.mem_erase.mpr ⟨hb_ne_j, Finset.mem_erase.mpr ⟨hb_ne_a, Finset.mem_univ _⟩⟩
          have hpair : inst.isUnorderedPair a (ω (k + 1)).1.2 (ω (k + 1)) := Or.inl ⟨h1, rfl⟩
          have hsing := Finset.single_le_sum
            (f := fun b => if inst.isUnorderedPair a b (ω (k + 1)) then |inst.stepDelta (ω (k + 1)) a| else 0)
            (fun b _ => by dsimp only; split_ifs <;> positivity) hb_mem
          simpa [hpair] using hsing
        · by_cases h2 : (ω (k + 1)).1.2 = a
          · have hb_ne_a : (ω (k + 1)).1.1 ≠ a := by rw [← h2]; exact hdiag
            have hb_ne_j : (ω (k + 1)).1.1 ≠ j := fun h => hpj (Or.inr ⟨h, h2⟩)
            have hb_mem : (ω (k + 1)).1.1 ∈ (Finset.univ.erase a).erase j :=
              Finset.mem_erase.mpr ⟨hb_ne_j, Finset.mem_erase.mpr ⟨hb_ne_a, Finset.mem_univ _⟩⟩
            have hpair : inst.isUnorderedPair a (ω (k + 1)).1.1 (ω (k + 1)) := Or.inr ⟨rfl, h2⟩
            have hsing := Finset.single_le_sum
              (f := fun b => if inst.isUnorderedPair a b (ω (k + 1)) then |inst.stepDelta (ω (k + 1)) a| else 0)
              (fun b _ => by dsimp only; split_ifs <;> positivity) hb_mem
            simpa [hpair] using hsing
          · rw [inst.stepDelta_of_ne (Ne.symm h1) (Ne.symm h2), abs_zero]
            exact Finset.sum_nonneg fun b _ => by split_ifs <;> positivity
  have hinact : ∀ b ∈ (Finset.univ.erase a).erase j, ∀ k ∈ Finset.Ico t₁ t₂,
      inst.isInactivePair M δ₀ a b (inst.trajTheta 0 ω k) := by
    intro b hb k hk
    have hbj : b ≠ j := (Finset.mem_erase.mp hb).1
    have hgt := hdom k hk
    have hδM : 0 < δ₀ * M := mul_pos hδ₀ hM
    have hlead := inst.eq_thetaMax1_of_thetaMax2_lt (by linarith : inst.thetaMax2 (inst.trajTheta 0 ω k) < inst.trajTheta 0 ω k j)
    have ha_le : inst.trajTheta 0 ω k a ≤ inst.thetaMax2 (inst.trajTheta 0 ω k) := hlead.2 a haj
    have hb_le : inst.trajTheta 0 ω k b ≤ inst.thetaMax2 (inst.trajTheta 0 ω k) := hlead.2 b hbj
    unfold isInactivePair
    linarith [hlead.1]
  have hcard_le : (((Finset.univ.erase a).erase j).card : ℝ) ≤ (inst.K : ℝ) - 1 := by
    have hsub : (Finset.univ.erase a).erase j ⊆ Finset.univ.erase a := Finset.erase_subset _ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at hc
    have hcast : (((Finset.univ.erase a).erase j).card : ℝ) ≤ ((inst.K - 1 : ℕ) : ℝ) := by
      exact_mod_cast hc
    rw [Nat.cast_sub (by have := inst.hK; omega : 1 ≤ inst.K), Nat.cast_one] at hcast
    exact hcast
  calc |∑ k ∈ Finset.Ico t₁ t₂, (inst.stepDelta (ω (k + 1)) a -
          if inst.isUnorderedPair a j (ω (k + 1)) then inst.stepDelta (ω (k + 1)) a else 0)|
      ≤ ∑ k ∈ Finset.Ico t₁ t₂, |inst.stepDelta (ω (k + 1)) a -
          if inst.isUnorderedPair a j (ω (k + 1)) then inst.stepDelta (ω (k + 1)) a else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Ico t₁ t₂, ∑ b ∈ (Finset.univ.erase a).erase j,
          if inst.isUnorderedPair a b (ω (k + 1)) then |inst.stepDelta (ω (k + 1)) a| else 0 :=
        Finset.sum_le_sum hpt
    _ = ∑ b ∈ (Finset.univ.erase a).erase j, ∑ k ∈ Finset.Ico t₁ t₂,
          if inst.isUnorderedPair a b (ω (k + 1)) then |inst.stepDelta (ω (k + 1)) a| else 0 :=
        Finset.sum_comm
    _ ≤ ∑ _b ∈ (Finset.univ.erase a).erase j, δ₀ * M := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hba : b ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        exact inst.inactive_displacement_le hv hnot2 hba.symm (Finset.Ico t₁ t₂)
          (fun k hk => lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 ht2N)
          (fun k hk => hinact b hb k hk)
    _ = (((Finset.univ.erase a).erase j).card : ℝ) * (δ₀ * M) := by simp
    _ ≤ ((inst.K : ℝ) - 1) * δ₀ * M := by
        have := mul_le_mul_of_nonneg_right hcard_le (mul_nonneg hδ₀.le hM.le)
        linarith

-- (2a) Null-set elimination for `stay` when some λ(i, j) = ⊤
lemma mode_stay_contra_of_top (hΛ : inst.LambdaENN ≠ ⊤) {ε M r0 : ℝ} (hε : 0 < ε)
    (hM : inst.m0_thresh ε ≤ M) (hr0_lo : M / (2 * (inst.K : ℝ)) ≤ r0)
    {ω : ℕ → Step inst.K} (hgood : ω ∈ inst.jumpGoodTraj)
    (hnot2 : ω ∉ inst.badEvent2 M (inst.delta0 ε))
    {g : ℕ} (hg1 : 1 ≤ g) {i j : Fin inst.K} (hij : i < j) (htop : inst.lambdaPair i j = ⊤)
    {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (ht2N : t₂ ≤ inst.Nmax M)
    (hdom : ∀ k ∈ Finset.Ico t₁ t₂,
      inst.thetaMax2 (inst.trajTheta 0 ω k) + 2 * inst.delta0 ε * M < inst.trajTheta 0 ω k j)
    (hi_prev : -inst.levelVal (inst.G_lev ε) r0 (g - 1) -
      ((inst.K : ℝ) * inst.delta0 ε * M + 2 * inst.B) ≤ inst.trajTheta 0 ω t₁ i)
    (hi_cur : inst.trajTheta 0 ω t₂ i ≤ -inst.levelVal (inst.G_lev ε) r0 g) :
    False := by
  have hδ := inst.delta0_pos hΛ hε
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (inst.m0_thresh_ge_one ε) hM)
  have hdisp := inst.inactive_other_pairs_disp hδ hM_pos hgood.1 hnot2 (ne_of_lt hij) h12 ht2N hdom
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico t₁ t₂,
      if inst.isUnorderedPair i j (ω (k + 1)) then inst.stepDelta (ω (k + 1)) i else 0 :=
    Finset.sum_nonneg fun k _ => by
      split_ifs with hp
      · exact hgood.2.2 i j hij htop k hp
      · exact le_rfl
  have hdiff_ge : -(((inst.K : ℝ) - 1) * inst.delta0 ε * M) ≤
      inst.trajTheta 0 ω t₂ i - inst.trajTheta 0 ω t₁ i := by
    have := (abs_le.mp hdisp).1
    linarith
  set E0 := (inst.K : ℝ) * inst.delta0 ε * M + 2 * inst.B
  have hKm1 : ((inst.K : ℝ) - 1) * inst.delta0 ε * M ≤ E0 := by
    dsimp only [E0]; nlinarith [mul_pos hδ hM_pos, inst.B_pos]
  have hp1 := (inst.props_1_to_5 hΛ hε hM hr0_lo).1.2
  have hl_diff : inst.levelVal (inst.G_lev ε) r0 g =
      inst.levelVal (inst.G_lev ε) r0 (g - 1) + r0 / (inst.G_lev ε : ℝ) := by
    unfold levelVal
    have hgcast : ((g - 1 : ℕ) : ℝ) + 1 = (g : ℝ) := by
      rw [Nat.cast_sub hg1, Nat.cast_one]; ring
    rw [← hgcast]; ring
  have hE0_pos : 0 < E0 := by dsimp only [E0]; have := inst.K_cast_pos; have := inst.B_pos; positivity
  linarith

-- (2b) Mode `stay` lower bound (when all λ(i, j) < ⊤ for i < j)
lemma mode_stay_lower (hΛ : inst.LambdaENN ≠ ⊤) {ε M r0 : ℝ} (hε : 0 < ε)
    (hM : inst.m0_thresh ε ≤ M) (hr0_lo : M / (2 * (inst.K : ℝ)) ≤ r0)
    {ω : ℕ → Step inst.K} (hv : inst.ValidTraj ω) (hnot2 : ω ∉ inst.badEvent2 M (inst.delta0 ε))
    {g : ℕ} (hg1 : 1 ≤ g) {j : Fin inst.K} (hj : inst.arm0 < j)
    (hfin : ∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤)
    {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (ht2N : t₂ ≤ inst.Nmax M)
    (hdom : ∀ k ∈ Finset.Ico t₁ t₂,
      inst.thetaMax2 (inst.trajTheta 0 ω k) + 2 * inst.delta0 ε * M < inst.trajTheta 0 ω k j)
    (hstar_prev : ∀ i : Fin inst.K, i < j →
      -inst.levelVal (inst.G_lev ε) r0 (g - 1) - ((inst.K : ℝ) * inst.delta0 ε * M + 2 * inst.B) ≤
        inst.trajTheta 0 ω t₁ i)
    (hstar_cur : ∀ i : Fin inst.K, i < j →
      inst.trajTheta 0 ω t₂ i ≤ -inst.levelVal (inst.G_lev ε) r0 g) :
    (inst.Lambda / inst.η) * (r0 / (inst.G_lev ε : ℝ)) -
      ((inst.K : ℝ) * inst.LambdaFin / inst.η) * (2 * ((inst.K : ℝ) * inst.delta0 ε * M + 2 * inst.B)) ≤
      ∑ k ∈ Finset.Ico t₁ t₂,
        (-∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j),
          if inst.isUnorderedPair i j (ω (k + 1)) then
            ((inst.lambdaPair i j).toReal / inst.η) * inst.stepDelta (ω (k + 1)) i
          else 0) := by
  have _ := hr0_lo
  have hδ := inst.delta0_pos hΛ hε
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (inst.m0_thresh_ge_one ε) hM)
  set E0 := (inst.K : ℝ) * inst.delta0 ε * M + 2 * inst.B
  set Δl := r0 / (inst.G_lev ε : ℝ)
  have hl_diff : inst.levelVal (inst.G_lev ε) r0 g =
      inst.levelVal (inst.G_lev ε) r0 (g - 1) + Δl := by
    unfold levelVal; dsimp only [Δl]
    have hgcast : ((g - 1 : ℕ) : ℝ) + 1 = (g : ℝ) := by
      rw [Nat.cast_sub hg1, Nat.cast_one]; ring
    rw [← hgcast]; ring
  rw [Finset.sum_neg_distrib, Finset.sum_comm, ← Finset.sum_neg_distrib]
  have hterm_ge : ∀ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j),
      ((inst.lambdaPair i j).toReal / inst.η) * Δl -
        ((inst.lambdaPair i j).toReal / inst.η) * (2 * E0) ≤
      -(∑ k ∈ Finset.Ico t₁ t₂,
        if inst.isUnorderedPair i j (ω (k + 1)) then
          ((inst.lambdaPair i j).toReal / inst.η) * inst.stepDelta (ω (k + 1)) i
        else 0) := by
    intro i hi
    have hij : i < j := (Finset.mem_filter.mp hi).2
    have hdisp := inst.inactive_other_pairs_disp hδ hM_pos hv hnot2 (ne_of_lt hij) h12 ht2N hdom
    have hKm1 : ((inst.K : ℝ) - 1) * inst.delta0 ε * M ≤ E0 := by
      dsimp only [E0]; nlinarith [mul_pos hδ hM_pos, inst.B_pos]
    have hneg_sum_ge : Δl - 2 * E0 ≤
        -(∑ k ∈ Finset.Ico t₁ t₂,
          if inst.isUnorderedPair i j (ω (k + 1)) then inst.stepDelta (ω (k + 1)) i else 0) := by
      have h1 := (abs_le.mp hdisp).1
      have hp := hstar_prev i hij
      have hc := hstar_cur i hij
      linarith only [h1, hKm1, hp, hc, hl_diff]
    have hpull : -(∑ k ∈ Finset.Ico t₁ t₂,
          if inst.isUnorderedPair i j (ω (k + 1)) then
            ((inst.lambdaPair i j).toReal / inst.η) * inst.stepDelta (ω (k + 1)) i
          else 0) =
        ((inst.lambdaPair i j).toReal / inst.η) *
          -(∑ k ∈ Finset.Ico t₁ t₂,
            if inst.isUnorderedPair i j (ω (k + 1)) then inst.stepDelta (ω (k + 1)) i else 0) := by
      rw [mul_neg, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [hpull]
    have hcoeff_nn : 0 ≤ (inst.lambdaPair i j).toReal / inst.η :=
      div_nonneg ENNReal.toReal_nonneg inst.hη_pos.le
    have hmul := mul_le_mul_of_nonneg_left hneg_sum_ge hcoeff_nn
    linarith
  have hsum_ge := Finset.sum_le_sum hterm_ge
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum_ge
  have hsum_lam_ge : inst.Lambda ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j),
      (inst.lambdaPair i j).toReal := by
    have hle_enn := inst.LambdaENN_le_lambdaSum hj
    unfold lambdaSum at hle_enn
    have hfin_sum : (∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j), inst.lambdaPair i j) ≠ ⊤ :=
      ne_of_lt (ENNReal.sum_lt_top.mpr fun i hi => lt_top_iff_ne_top.mpr (hfin i (Finset.mem_filter.mp hi).2))
    have htoReal := (ENNReal.toReal_le_toReal hΛ hfin_sum).mpr hle_enn
    rwa [ENNReal.toReal_sum fun i hi => hfin i (Finset.mem_filter.mp hi).2] at htoReal
  have hsum_lam_le : ∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j),
      (inst.lambdaPair i j).toReal ≤ (inst.K : ℝ) * inst.LambdaFin := by
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j), (inst.lambdaPair i j).toReal
        ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j), inst.LambdaFin :=
          Finset.sum_le_sum fun i hi =>
            inst.le_LambdaFin (Finset.mem_filter.mp hi).2 (hfin i (Finset.mem_filter.mp hi).2)
      _ = ((Finset.univ.filter (fun i : Fin inst.K => i < j)).card : ℝ) * inst.LambdaFin := by simp
      _ ≤ (inst.K : ℝ) * inst.LambdaFin := by
          refine mul_le_mul_of_nonneg_right ?_ (inst.LambdaFin_pos hΛ).le
          have hcard : (Finset.univ.filter (fun i : Fin inst.K => i < j)).card ≤ inst.K := by
            calc (Finset.univ.filter (fun i : Fin inst.K => i < j)).card
                ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = inst.K := Fintype.card_fin inst.K
          exact_mod_cast hcard
  have hΔl_nn : 0 ≤ Δl := by
    have hG_pos : (0 : ℝ) < (inst.G_lev ε : ℝ) := by exact_mod_cast inst.G_lev_pos hε
    have hr0_nn : 0 ≤ r0 := le_trans (by have := inst.K_cast_pos; positivity) hr0_lo
    positivity
  have hE0_nn : 0 ≤ 2 * E0 := by dsimp only [E0]; have := inst.K_cast_pos; have := inst.B_pos; positivity
  have hdiv_ge : inst.Lambda / inst.η ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j), (inst.lambdaPair i j).toReal / inst.η := by
    rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hsum_lam_ge inst.hη_pos.le
  have hdiv_le : ∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j),
        (inst.lambdaPair i j).toReal / inst.η ≤ (inst.K : ℝ) * inst.LambdaFin / inst.η := by
    rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hsum_lam_le inst.hη_pos.le
  have h1 := mul_le_mul_of_nonneg_right hdiv_ge hΔl_nn
  have h2 := mul_le_mul_of_nonneg_right hdiv_le hE0_nn
  linarith

-- (3a) Null-set elimination for `esc_c` when λ(j, c) = ⊤
lemma mode_esc_contra_of_top (hΛ : inst.LambdaENN ≠ ⊤) {ε M r0 : ℝ} (hε : 0 < ε)
    (hM : inst.m0_thresh ε ≤ M) (hr0_lo : M / (2 * (inst.K : ℝ)) ≤ r0)
    {ω : ℕ → Step inst.K} (hgood : ω ∈ inst.jumpGoodTraj)
    (hnot2 : ω ∉ inst.badEvent2 M (inst.delta0 ε))
    {g : ℕ} {j c : Fin inst.K} (hjc : j < c) (htop : inst.lambdaPair j c = ⊤)
    {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (ht2N : t₂ ≤ inst.Nmax M)
    (hdom : ∀ k ∈ Finset.Ico t₁ t₂,
      inst.thetaMax2 (inst.trajTheta 0 ω k) + 2 * inst.delta0 ε * M < inst.trajTheta 0 ω k j)
    (hc_prev : inst.trajTheta 0 ω t₁ c ≤ -inst.levelVal (inst.G_lev ε) r0 (g - 1))
    (hc_cur : -inst.levelVal (inst.G_lev ε) r0 (g - 1) +
      (1 / (2 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0 ≤ inst.trajTheta 0 ω t₂ c) :
    False := by
  have hδ := inst.delta0_pos hΛ hε
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (inst.m0_thresh_ge_one ε) hM)
  have hdisp := inst.inactive_other_pairs_disp hδ hM_pos hgood.1 hnot2 (ne_of_gt hjc) h12 ht2N hdom
  have hsum_np : ∑ k ∈ Finset.Ico t₁ t₂,
      (if inst.isUnorderedPair c j (ω (k + 1)) then inst.stepDelta (ω (k + 1)) c else 0) ≤ 0 :=
    Finset.sum_nonpos fun k _ => by
      split_ifs with hp
      · have hp' : inst.isUnorderedPair j c (ω (k + 1)) := hp.symm
        have hnn := hgood.2.2 j c hjc htop k hp'
        rw [inst.stepDelta_neg_of_unorderedPair (ne_of_lt hjc) hp']
        linarith
      · exact le_rfl
  have hdiff_le : inst.trajTheta 0 ω t₂ c - inst.trajTheta 0 ω t₁ c ≤
      ((inst.K : ℝ) - 1) * inst.delta0 ε * M := by
    have := (abs_le.mp hdisp).2
    linarith
  have hp3 := (inst.props_1_to_5 hΛ hε hM hr0_lo).2.2.1
  have hr0_pos : 0 < r0 := lt_of_lt_of_le (by have := inst.K_cast_pos; positivity) hr0_lo
  have hpos_gap : (1 / (4 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0 <
      (1 / (2 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0 := by
    have hK := inst.K_cast_pos; have he := inst.eps1_pos hε
    have h1 : (1 / (4 * (inst.K : ℝ) ^ 3)) < (1 / (2 * (inst.K : ℝ) ^ 3)) := by
      refine one_div_lt_one_div_of_lt (by positivity) ?_; nlinarith [pow_pos hK 3]
    have hmul := mul_lt_mul_of_pos_right h1 (mul_pos he hr0_pos)
    linarith
  have hKm1 : ((inst.K : ℝ) - 1) * inst.delta0 ε * M ≤ (inst.K : ℝ) * inst.delta0 ε * M := by
    nlinarith [mul_pos hδ hM_pos]
  linarith

-- (3b) Mode `esc_c` lower bound (when λ(j, c) < ⊤)
lemma mode_esc_lower (hΛ : inst.LambdaENN ≠ ⊤) {ε M r0 : ℝ} (hε : 0 < ε)
    (hM : inst.m0_thresh ε ≤ M) (hr0_lo : M / (2 * (inst.K : ℝ)) ≤ r0)
    {ω : ℕ → Step inst.K} (hv : inst.ValidTraj ω) (hnot2 : ω ∉ inst.badEvent2 M (inst.delta0 ε))
    {g : ℕ} {j c : Fin inst.K} (hjc : j < c) (hfin : inst.lambdaPair j c ≠ ⊤)
    {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (ht2N : t₂ ≤ inst.Nmax M)
    (hdom : ∀ k ∈ Finset.Ico t₁ t₂,
      inst.thetaMax2 (inst.trajTheta 0 ω k) + 2 * inst.delta0 ε * M < inst.trajTheta 0 ω k j)
    (hc_prev : inst.trajTheta 0 ω t₁ c ≤ -inst.levelVal (inst.G_lev ε) r0 (g - 1))
    (hc_cur : -inst.levelVal (inst.G_lev ε) r0 (g - 1) +
      (1 / (2 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0 ≤ inst.trajTheta 0 ω t₂ c) :
    inst.gamma0 ε * r0 ≤
      ∑ k ∈ Finset.Ico t₁ t₂,
        if inst.isUnorderedPair j c (ω (k + 1)) then
          ((inst.lambdaPair j c).toReal / inst.η) * inst.stepDelta (ω (k + 1)) c
        else 0 := by
  have hδ := inst.delta0_pos hΛ hε
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (inst.m0_thresh_ge_one ε) hM)
  have hr0_pos : 0 < r0 := lt_of_lt_of_le (by have := inst.K_cast_pos; positivity) hr0_lo
  have hdisp := inst.inactive_other_pairs_disp hδ hM_pos hv hnot2 (ne_of_gt hjc) h12 ht2N hdom
  have hsym : ∑ k ∈ Finset.Ico t₁ t₂,
        (if inst.isUnorderedPair j c (ω (k + 1)) then
          ((inst.lambdaPair j c).toReal / inst.η) * inst.stepDelta (ω (k + 1)) c else 0) =
      ((inst.lambdaPair j c).toReal / inst.η) *
        ∑ k ∈ Finset.Ico t₁ t₂,
          if inst.isUnorderedPair c j (ω (k + 1)) then inst.stepDelta (ω (k + 1)) c else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiff : inst.isUnorderedPair j c (ω (k + 1)) ↔ inst.isUnorderedPair c j (ω (k + 1)) := or_comm
    by_cases hp : inst.isUnorderedPair c j (ω (k + 1))
    · rw [if_pos (hiff.mpr hp), if_pos hp]
    · rw [if_neg (fun h => hp (hiff.mp h)), if_neg hp, mul_zero]
  rw [hsym]
  have hp3 := (inst.props_1_to_5 hΛ hε hM hr0_lo).2.2.1
  have hKm1 : ((inst.K : ℝ) - 1) * inst.delta0 ε * M ≤ (inst.K : ℝ) * inst.delta0 ε * M := by
    nlinarith [mul_pos hδ hM_pos]
  have hsum_ge : (1 / (4 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0 ≤
      ∑ k ∈ Finset.Ico t₁ t₂,
        if inst.isUnorderedPair c j (ω (k + 1)) then inst.stepDelta (ω (k + 1)) c else 0 := by
    have h1 := (abs_le.mp hdisp).2
    have hhalf : (1 / (2 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0 -
        (1 / (4 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0 =
        (1 / (4 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0 := by ring
    linarith
  have hlam_ge : inst.lambdaMinAll ≤ (inst.lambdaPair j c).toReal :=
    (ENNReal.toReal_le_toReal (inst.lambdaMinAllENN_ne_top hΛ) hfin).mpr (inst.lambdaMinAllENN_le hjc)
  have hcoeff_ge : inst.lambdaMinAll / inst.η ≤ (inst.lambdaPair j c).toReal / inst.η :=
    div_le_div_of_nonneg_right hlam_ge inst.hη_pos.le
  have hpos_rhs : 0 ≤ (1 / (4 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0 := by
    have := inst.K_cast_pos; have := inst.eps1_pos hε; positivity
  calc inst.gamma0 ε * r0
      = (inst.lambdaMinAll / inst.η) * ((1 / (4 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0) := by
        unfold gamma0; ring
    _ ≤ ((inst.lambdaPair j c).toReal / inst.η) *
        ((1 / (4 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0) :=
        mul_le_mul_of_nonneg_right hcoeff_ge hpos_rhs
    _ ≤ ((inst.lambdaPair j c).toReal / inst.η) *
        ∑ k ∈ Finset.Ico t₁ t₂,
          if inst.isUnorderedPair c j (ω (k + 1)) then inst.stepDelta (ω (k + 1)) c else 0 :=
        mul_le_mul_of_nonneg_left hsum_ge (div_nonneg ENNReal.toReal_nonneg inst.hη_pos.le)

-- (4) Mode `rebound` lower bound (with extracted weighted-sum helper)
private lemma rebound_weighted_y_bound {j b : Fin inst.K} (hb_lt_j : b < j)
    {y : Fin inst.K → ℝ} {lprev ζ er : ℝ} (hζ_nn : 0 ≤ ζ) (her_pos : 0 < er)
    (hy_sum : ∑ a : Fin inst.K, y a = (inst.K : ℝ) * lprev)
    (hy_ge : ∀ a : Fin inst.K, -ζ ≤ y a)
    (hy_b : (3 / 4) * er ≤ y b)
    (hy_c : ∀ c : Fin inst.K, j < c → y c < (1 / (2 * (inst.K : ℝ) ^ 3)) * er) :
    ∑ a : Fin inst.K, ((a.1 + 1 : ℕ) : ℝ) * y a ≤
      ((j.1 + 1 : ℕ) : ℝ) * ((inst.K : ℝ) * lprev) -
        (1 / 2) * er + (inst.K : ℝ) ^ 2 * ζ := by
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  have hK_pos := inst.K_cast_pos
  have hsplit : ∑ a : Fin inst.K, ((a.1 + 1 : ℕ) : ℝ) * y a =
      ((j.1 + 1 : ℕ) : ℝ) * (∑ a : Fin inst.K, y a) -
      (∑ a ∈ Finset.univ.filter (fun a : Fin inst.K => a < j),
        (((j.1 + 1 : ℕ) : ℝ) - ((a.1 + 1 : ℕ) : ℝ)) * y a) +
      (∑ c ∈ Finset.univ.filter (fun c : Fin inst.K => j < c),
        (((c.1 + 1 : ℕ) : ℝ) - ((j.1 + 1 : ℕ) : ℝ)) * y c) := by
    rw [Finset.mul_sum]
    have hdecomp : ∀ a : Fin inst.K,
        ((a.1 + 1 : ℕ) : ℝ) * y a =
          ((j.1 + 1 : ℕ) : ℝ) * y a -
          (if a < j then (((j.1 + 1 : ℕ) : ℝ) - ((a.1 + 1 : ℕ) : ℝ)) * y a else 0) +
          (if j < a then (((a.1 + 1 : ℕ) : ℝ) - ((j.1 + 1 : ℕ) : ℝ)) * y a else 0) := by
      intro a
      rcases lt_trichotomy a j with hlt | rfl | hgt
      · rw [if_pos hlt, if_neg (not_lt.mpr hlt.le)]; ring
      · simp
      · rw [if_neg (not_lt.mpr hgt.le), if_pos hgt]; ring
    conv_lhs => rw [Finset.sum_congr rfl fun a _ => hdecomp a]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  rw [hsplit, hy_sum]
  have hlt_ge : y b - (inst.K : ℝ) ^ 2 * ζ ≤
      ∑ a ∈ Finset.univ.filter (fun a : Fin inst.K => a < j),
        (((j.1 + 1 : ℕ) : ℝ) - ((a.1 + 1 : ℕ) : ℝ)) * y a := by
    have hb_f : b ∈ Finset.univ.filter (fun a : Fin inst.K => a < j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb_lt_j⟩
    rw [← Finset.add_sum_erase _ _ hb_f]
    have hjb_ge1 : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) - ((b.1 + 1 : ℕ) : ℝ) := by
      have hnat : b.1 + 1 ≤ j.1 := hb_lt_j
      have hcast : (b.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hnat
      push_cast; linarith
    have hb_term : y b ≤ (((j.1 + 1 : ℕ) : ℝ) - ((b.1 + 1 : ℕ) : ℝ)) * y b :=
      le_mul_of_one_le_left (by linarith) hjb_ge1
    have hrest : -((inst.K : ℝ) ^ 2 * ζ) ≤
        ∑ a ∈ (Finset.univ.filter (fun a : Fin inst.K => a < j)).erase b,
          (((j.1 + 1 : ℕ) : ℝ) - ((a.1 + 1 : ℕ) : ℝ)) * y a := by
      have hterm_lo : ∀ a ∈ (Finset.univ.filter (fun a : Fin inst.K => a < j)).erase b,
          -((inst.K : ℝ) * ζ) ≤ (((j.1 + 1 : ℕ) : ℝ) - ((a.1 + 1 : ℕ) : ℝ)) * y a := by
        intro a ha
        have haj : a < j := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
        have hdiff_nn : 0 ≤ ((j.1 + 1 : ℕ) : ℝ) - ((a.1 + 1 : ℕ) : ℝ) := by
          push_cast; linarith [show (a.1 : ℝ) ≤ (j.1 : ℝ) by exact_mod_cast haj.le]
        have hdiff_le : ((j.1 + 1 : ℕ) : ℝ) - ((a.1 + 1 : ℕ) : ℝ) ≤ (inst.K : ℝ) := by
          have hjK : (j.1 + 1 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) a.1]
        have h1 := mul_le_mul_of_nonneg_left (hy_ge a) hdiff_nn
        have h2 : (((j.1 + 1 : ℕ) : ℝ) - ((a.1 + 1 : ℕ) : ℝ)) * ζ ≤ (inst.K : ℝ) * ζ :=
          mul_le_mul_of_nonneg_right hdiff_le hζ_nn
        linarith
      have hcard_le : (((Finset.univ.filter (fun a : Fin inst.K => a < j)).erase b).card : ℝ) ≤
          (inst.K : ℝ) := by
        have hc : ((Finset.univ.filter (fun a : Fin inst.K => a < j)).erase b).card ≤ inst.K :=
          le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
        exact_mod_cast hc
      have hcmul : (((Finset.univ.filter (fun a : Fin inst.K => a < j)).erase b).card : ℝ) *
          ((inst.K : ℝ) * ζ) ≤ (inst.K : ℝ) * ((inst.K : ℝ) * ζ) :=
        mul_le_mul_of_nonneg_right hcard_le (mul_nonneg hK_pos.le hζ_nn)
      calc -((inst.K : ℝ) ^ 2 * ζ)
          = -((inst.K : ℝ) * ((inst.K : ℝ) * ζ)) := by ring
        _ ≤ -((((Finset.univ.filter (fun a : Fin inst.K => a < j)).erase b).card : ℝ) *
              ((inst.K : ℝ) * ζ)) := by linarith
        _ = ∑ _a ∈ (Finset.univ.filter (fun a : Fin inst.K => a < j)).erase b, -((inst.K : ℝ) * ζ) := by
            simp
        _ ≤ _ := Finset.sum_le_sum hterm_lo
    linarith
  have hgt_le : ∑ c ∈ Finset.univ.filter (fun c : Fin inst.K => j < c),
        (((c.1 + 1 : ℕ) : ℝ) - ((j.1 + 1 : ℕ) : ℝ)) * y c ≤
      (1 / (2 * (inst.K : ℝ))) * er := by
    have hterm_hi : ∀ c ∈ Finset.univ.filter (fun c : Fin inst.K => j < c),
        (((c.1 + 1 : ℕ) : ℝ) - ((j.1 + 1 : ℕ) : ℝ)) * y c ≤
          (inst.K : ℝ) * ((1 / (2 * (inst.K : ℝ) ^ 3)) * er) := by
      intro c hc
      have hjc : j < c := (Finset.mem_filter.mp hc).2
      have hdiff_nn : 0 ≤ ((c.1 + 1 : ℕ) : ℝ) - ((j.1 + 1 : ℕ) : ℝ) := by
        push_cast; linarith [show (j.1 : ℝ) ≤ (c.1 : ℝ) by exact_mod_cast hjc.le]
      have hdiff_le : ((c.1 + 1 : ℕ) : ℝ) - ((j.1 + 1 : ℕ) : ℝ) ≤ (inst.K : ℝ) := by
        have hcK : (c.1 + 1 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt c.2
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) j.1]
      have h1 : (((c.1 + 1 : ℕ) : ℝ) - ((j.1 + 1 : ℕ) : ℝ)) * y c ≤
          (((c.1 + 1 : ℕ) : ℝ) - ((j.1 + 1 : ℕ) : ℝ)) *
            ((1 / (2 * (inst.K : ℝ) ^ 3)) * er) :=
        mul_le_mul_of_nonneg_left (hy_c c hjc).le hdiff_nn
      have h2 := mul_le_mul_of_nonneg_right hdiff_le
        (by positivity : (0 : ℝ) ≤ (1 / (2 * (inst.K : ℝ) ^ 3)) * er)
      linarith
    have hcard_le : ((Finset.univ.filter (fun c : Fin inst.K => j < c)).card : ℝ) ≤ (inst.K : ℝ) := by
      have hc : (Finset.univ.filter (fun c : Fin inst.K => j < c)).card ≤ inst.K :=
        le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
      exact_mod_cast hc
    calc ∑ c ∈ Finset.univ.filter (fun c : Fin inst.K => j < c),
          (((c.1 + 1 : ℕ) : ℝ) - ((j.1 + 1 : ℕ) : ℝ)) * y c
        ≤ ∑ _c ∈ Finset.univ.filter (fun c : Fin inst.K => j < c),
            (inst.K : ℝ) * ((1 / (2 * (inst.K : ℝ) ^ 3)) * er) :=
          Finset.sum_le_sum hterm_hi
      _ = ((Finset.univ.filter (fun c : Fin inst.K => j < c)).card : ℝ) *
            ((inst.K : ℝ) * ((1 / (2 * (inst.K : ℝ) ^ 3)) * er)) := by simp
      _ ≤ (inst.K : ℝ) * ((inst.K : ℝ) * ((1 / (2 * (inst.K : ℝ) ^ 3)) * er)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (1 / (2 * (inst.K : ℝ))) * er := by field_simp [hK_pos.ne']
  have hK_inv : (1 / (2 * (inst.K : ℝ))) * er ≤ (1 / 4) * er := by
    have hfrac : 1 / (2 * (inst.K : ℝ)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact mul_le_mul_of_nonneg_right hfrac her_pos.le
  linarith

lemma mode_rebound_lower (hΛ : inst.LambdaENN ≠ ⊤) {ε M r0 : ℝ} (hε : 0 < ε)
    (hM : inst.m0_thresh ε ≤ M) (hr0_lo : M / (2 * (inst.K : ℝ)) ≤ r0)
    {ω : ℕ → Step inst.K} {g : ℕ} (hg0 : inst.g0_lev ε ≤ g - 1) (hg1 : 1 ≤ g)
    {j : Fin inst.K} {ν τ : ℕ}
    (hθν_j : inst.trajTheta 0 ω ν j ≤ inst.thetaMax2 (inst.trajTheta 0 ω ν) + 2 * inst.delta0 ε * M)
    (hθν_low : ∀ a : Fin inst.K,
      -inst.levelVal (inst.G_lev ε) r0 g - 2 * ((inst.K : ℝ) * inst.delta0 ε * M + 2 * inst.B) ≤
        inst.trajTheta 0 ω ν a)
    (hθν_esc_neg : ∀ c : Fin inst.K, j < c →
      inst.trajTheta 0 ω ν c < -inst.levelVal (inst.G_lev ε) r0 (g - 1) +
        (1 / (2 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0)
    (hstar_cur : ∀ a : Fin inst.K, a ≠ j →
      -inst.levelVal (inst.G_lev ε) r0 g - ((inst.K : ℝ) * inst.delta0 ε * M + 2 * inst.B) ≤
        inst.trajTheta 0 ω τ a ∧
      inst.trajTheta 0 ω τ a ≤ -inst.levelVal (inst.G_lev ε) r0 g) :
    inst.gamma0 ε * r0 ≤
      (inst.lambdaMinAll / ((inst.K : ℝ) * inst.η)) *
        (inst.orderPot (inst.trajTheta 0 ω τ) - inst.orderPot (inst.trajTheta 0 ω ν)) := by
  set δ₀ := inst.delta0 ε
  set E0 := (inst.K : ℝ) * δ₀ * M + 2 * inst.B
  set G : ℝ := (inst.G_lev ε : ℝ)
  set Δl := r0 / G
  set ζ := Δl + 2 * E0
  set lprev := inst.levelVal (inst.G_lev ε) r0 (g - 1)
  set lcur := inst.levelVal (inst.G_lev ε) r0 g
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  have hK_pos := inst.K_cast_pos
  have hK2 : (9 : ℝ) ≤ (inst.K : ℝ) ^ 2 := by nlinarith
  have hK3_27 : (27 : ℝ) ≤ (inst.K : ℝ) ^ 3 := by
    calc (27 : ℝ) = 3 * 9 := by norm_num
      _ ≤ (inst.K : ℝ) * (inst.K : ℝ) ^ 2 := mul_le_mul hK hK2 (by norm_num) hK_pos.le
      _ = (inst.K : ℝ) ^ 3 := by ring
  have hG_pos : 0 < G := by dsimp only [G]; exact_mod_cast inst.G_lev_pos hε
  have he := inst.eps1_pos hε
  have hδ := inst.delta0_pos hΛ hε
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (inst.m0_thresh_ge_one ε) hM)
  have hr0_pos : 0 < r0 := lt_of_lt_of_le (by positivity) hr0_lo
  have hE0_nn : 0 ≤ E0 := by dsimp only [E0]; have := inst.B_pos; positivity
  have hζ_nn : 0 ≤ ζ := by dsimp only [ζ, Δl]; positivity
  have hl_diff : lcur = lprev + Δl := by
    dsimp only [lcur, lprev, Δl, levelVal]
    have hgcast : ((g - 1 : ℕ) : ℝ) + 1 = (g : ℝ) := by
      rw [Nat.cast_sub hg1, Nat.cast_one]; ring
    rw [← hgcast]; ring
  have hlprev_ge : inst.eps1 ε * r0 ≤ lprev := by
    dsimp only [lprev, levelVal]
    have hg0_le : inst.eps1 ε * G ≤ ((g - 1 : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hg0)
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hG_pos).mpr hg0_le) hr0_pos.le
  have hprops := inst.props_1_to_5 hΛ hε hM hr0_lo
  have h2δM_le : 2 * δ₀ * M ≤ (1 / 4) * inst.eps1 ε * r0 := by
    have hp3 := hprops.2.2.1
    have hδM : 0 < δ₀ * M := mul_pos hδ hM_pos
    have h2K : 2 * (δ₀ * M) ≤ (inst.K : ℝ) * (δ₀ * M) :=
      mul_le_mul_of_nonneg_right (by linarith) hδM.le
    have hfrac : 1 / (4 * (inst.K : ℝ) ^ 3) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hfrac (mul_pos he hr0_pos).le
    linarith
  obtain ⟨b, hb_mem, hb_eq⟩ := Finset.exists_mem_eq_sup' (inst.erase_univ_nonempty j) (inst.trajTheta 0 ω ν)
  have hbj_ne : b ≠ j := (Finset.mem_erase.mp hb_mem).1
  have hb_ge : -2 * δ₀ * M ≤ inst.trajTheta 0 ω ν b := by
    obtain ⟨a₁, ha₁⟩ := inst.exists_eq_thetaMax1 (inst.trajTheta 0 ω ν)
    have hmax1_nn : 0 ≤ inst.thetaMax1 (inst.trajTheta 0 ω ν) :=
      inst.thetaMax1_nonneg_of_sum_zero (inst.sum_trajTheta (θ₀ := 0) (by simp) ω ν)
    by_cases h1 : a₁ = j
    · subst h1
      have hm2 : inst.thetaMax2 (inst.trajTheta 0 ω ν) = inst.trajTheta 0 ω ν b := by
        rw [inst.thetaMax2_eq_sup'_erase ha₁, hb_eq]
      linarith
    · have ha₁_er : a₁ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨h1, Finset.mem_univ a₁⟩
      have hle : inst.trajTheta 0 ω ν a₁ ≤ inst.trajTheta 0 ω ν b := by
        rw [← hb_eq]; exact Finset.le_sup' (f := inst.trajTheta 0 ω ν) ha₁_er
      linarith [mul_pos hδ hM_pos]
  have hb_lt_j : b < j := by
    rcases lt_or_gt_of_ne hbj_ne with hlt | hgt
    · exact hlt
    · exfalso
      have hbc := hθν_esc_neg b hgt
      have hsmall : (1 / (2 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0 ≤ (1 / 4) * inst.eps1 ε * r0 := by
        have hfrac : 1 / (2 * (inst.K : ℝ) ^ 3) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        have := mul_le_mul_of_nonneg_right hfrac (mul_pos he hr0_pos).le
        linarith
      linarith [mul_pos he hr0_pos]
  let y : Fin inst.K → ℝ := fun a => inst.trajTheta 0 ω ν a + lprev
  have hy_sum : ∑ a : Fin inst.K, y a = (inst.K : ℝ) * lprev := by
    dsimp only [y]; rw [Finset.sum_add_distrib, inst.sum_trajTheta (θ₀ := 0) (by simp) ω ν, zero_add]
    simp
  have hy_ge : ∀ a : Fin inst.K, -ζ ≤ y a := fun a => by
    dsimp only [y, ζ]; linarith [hθν_low a, hl_diff]
  have hy_b : (3 / 4) * (inst.eps1 ε * r0) ≤ y b := by dsimp only [y]; linarith
  have hy_c : ∀ c : Fin inst.K, j < c → y c < (1 / (2 * (inst.K : ℝ) ^ 3)) * (inst.eps1 ε * r0) :=
    fun c hc => by dsimp only [y]; linarith [hθν_esc_neg c hc]
  have hsum_y_le : ∑ a : Fin inst.K, ((a.1 + 1 : ℕ) : ℝ) * y a ≤
      ((j.1 + 1 : ℕ) : ℝ) * ((inst.K : ℝ) * lprev) -
        (1 / 2) * (inst.eps1 ε * r0) + (inst.K : ℝ) ^ 2 * ζ :=
    inst.rebound_weighted_y_bound hb_lt_j hζ_nn (mul_pos he hr0_pos) hy_sum hy_ge hy_b hy_c
  have hpot_ν_le : inst.orderPot (inst.trajTheta 0 ω ν) ≤
      (inst.K : ℝ) * lprev * (((j.1 + 1 : ℕ) : ℝ) - ((inst.K : ℝ) + 1) / 2) -
        (1 / 2) * inst.eps1 ε * r0 + (inst.K : ℝ) ^ 2 * ζ := by
    have hrel : inst.orderPot (inst.trajTheta 0 ω ν) =
        (∑ a : Fin inst.K, ((a.1 + 1 : ℕ) : ℝ) * y a) -
        ((inst.K : ℝ) * ((inst.K : ℝ) + 1) / 2) * lprev := by
      unfold orderPot; dsimp only [y]
      rw [← inst.sum_arm_weights, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hrel]
    have halg : ((j.1 + 1 : ℕ) : ℝ) * ((inst.K : ℝ) * lprev) -
        ((inst.K : ℝ) * ((inst.K : ℝ) + 1) / 2) * lprev =
        (inst.K : ℝ) * lprev * (((j.1 + 1 : ℕ) : ℝ) - ((inst.K : ℝ) + 1) / 2) := by ring
    linarith only [hsum_y_le, halg]
  have hpot_τ_ge := (inst.orderPot_bounds_at_level (inst.sum_trajTheta (θ₀ := 0) (by simp) ω τ)
    hE0_nn hstar_cur).1
  have hp4 : (inst.K : ℝ) ^ 2 * Δl + 2 * (inst.K : ℝ) ^ 2 * ζ + (inst.K : ℝ) ^ 3 * E0 ≤
      (1 / 4) * inst.eps1 ε * r0 := hprops.2.2.2.1
  have hdiff_ge : (1 / 4) * inst.eps1 ε * r0 ≤
      inst.orderPot (inst.trajTheta 0 ω τ) - inst.orderPot (inst.trajTheta 0 ω ν) := by
    have hj_abs : -((inst.K : ℝ)) ≤ ((j.1 + 1 : ℕ) : ℝ) - ((inst.K : ℝ) + 1) / 2 := by
      have : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j.1
      linarith only [this, hK]
    have hΔl_nn : 0 ≤ (inst.K : ℝ) * Δl := mul_nonneg hK_pos.le (div_nonneg hr0_pos.le hG_pos.le)
    have hKΔ : -((inst.K : ℝ) ^ 2 * Δl) ≤
        (inst.K : ℝ) * Δl * (((j.1 + 1 : ℕ) : ℝ) - ((inst.K : ℝ) + 1) / 2) := by
      have h1 := mul_le_mul_of_nonneg_left hj_abs hΔl_nn
      have h2 : (inst.K : ℝ) * Δl * -(inst.K : ℝ) = -((inst.K : ℝ) ^ 2 * Δl) := by ring
      linarith only [h1, h2]
    have halg : (inst.K : ℝ) * lcur * (((j.1 + 1 : ℕ) : ℝ) - ((inst.K : ℝ) + 1) / 2) -
        (inst.K : ℝ) * lprev * (((j.1 + 1 : ℕ) : ℝ) - ((inst.K : ℝ) + 1) / 2) =
        (inst.K : ℝ) * Δl * (((j.1 + 1 : ℕ) : ℝ) - ((inst.K : ℝ) + 1) / 2) := by
      rw [hl_diff]; ring
    have hK2E0 : (inst.K : ℝ) ^ 2 * E0 ≤ (inst.K : ℝ) ^ 3 * E0 := by
      have hK23 : (inst.K : ℝ) ^ 2 ≤ (inst.K : ℝ) ^ 3 := by
        calc (inst.K : ℝ) ^ 2 = 1 * (inst.K : ℝ) ^ 2 := (one_mul _).symm
          _ ≤ (inst.K : ℝ) * (inst.K : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hK]) (sq_nonneg _)
          _ = (inst.K : ℝ) ^ 3 := by ring
      exact mul_le_mul_of_nonneg_right hK23 hE0_nn
    have hK2ζ : (inst.K : ℝ) ^ 2 * ζ ≤ 2 * (inst.K : ℝ) ^ 2 * ζ := by
      have : 0 ≤ (inst.K : ℝ) ^ 2 * ζ := mul_nonneg (sq_nonneg _) hζ_nn
      linarith only [this]
    have hstep1 :
        (inst.K : ℝ) * Δl * (((j.1 + 1 : ℕ) : ℝ) - ((inst.K : ℝ) + 1) / 2) -
          (inst.K : ℝ) ^ 2 * E0 + (1 / 2) * inst.eps1 ε * r0 - (inst.K : ℝ) ^ 2 * ζ ≤
        inst.orderPot (inst.trajTheta 0 ω τ) - inst.orderPot (inst.trajTheta 0 ω ν) := by
      linarith only [hpot_τ_ge, hpot_ν_le, halg]
    have hstep2 :
        (1 / 4) * inst.eps1 ε * r0 ≤
        (inst.K : ℝ) * Δl * (((j.1 + 1 : ℕ) : ℝ) - ((inst.K : ℝ) + 1) / 2) -
          (inst.K : ℝ) ^ 2 * E0 + (1 / 2) * inst.eps1 ε * r0 - (inst.K : ℝ) ^ 2 * ζ := by
      linarith only [hp4, hKΔ, hK2E0, hK2ζ]
    exact le_trans hstep2 hstep1
  have hcoeff_nn : 0 ≤ inst.lambdaMinAll / ((inst.K : ℝ) * inst.η) := by
    have := inst.lambdaMinAll_pos hΛ; have := inst.hη_pos; positivity
  have hmul := mul_le_mul_of_nonneg_left hdiff_ge hcoeff_nn
  have hγ_le : inst.gamma0 ε * r0 ≤
      (inst.lambdaMinAll / ((inst.K : ℝ) * inst.η)) * ((1 / 4) * inst.eps1 ε * r0) := by
    unfold gamma0
    have hK13 : (inst.K : ℝ) ≤ (inst.K : ℝ) ^ 3 := by
      calc (inst.K : ℝ) = (inst.K : ℝ) * 1 := (mul_one _).symm
        _ ≤ (inst.K : ℝ) * (inst.K : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hK_pos.le
        _ = (inst.K : ℝ) ^ 3 := by ring
    have hdiv : inst.lambdaMinAll / (4 * (inst.K : ℝ) ^ 3 * inst.η) ≤
        inst.lambdaMinAll / (4 * (inst.K : ℝ) * inst.η) :=
      div_le_div_of_nonneg_left (inst.lambdaMinAll_pos hΛ).le
        (by have := inst.hη_pos; positivity)
        (by
          have h1 := mul_le_mul_of_nonneg_left hK13 (by norm_num : (0 : ℝ) ≤ 4)
          exact mul_le_mul_of_nonneg_right h1 inst.hη_pos.le)
    calc inst.lambdaMinAll / (4 * (inst.K : ℝ) ^ 3 * inst.η) * inst.eps1 ε * r0
        = (inst.lambdaMinAll / (4 * (inst.K : ℝ) ^ 3 * inst.η)) * (inst.eps1 ε * r0) := by ring
      _ ≤ (inst.lambdaMinAll / (4 * (inst.K : ℝ) * inst.η)) * (inst.eps1 ε * r0) :=
          mul_le_mul_of_nonneg_right hdiv (mul_pos he hr0_pos).le
      _ = (inst.lambdaMinAll / ((inst.K : ℝ) * inst.η)) * ((1 / 4) * inst.eps1 ε * r0) := by ring
  linarith

-- (5) Mode `drop1` lower bound
lemma mode_drop1_lower (hΛ : inst.LambdaENN ≠ ⊤) {lgstar : ℝ} (hlg : 0 ≤ lgstar)
    {θ_prev θ_cur : Fin inst.K → ℝ}
    (hprev : ((inst.K : ℝ) - 1) * lgstar ≤ θ_prev inst.arm0)
    (hcur : θ_cur inst.arm0 ≤ -lgstar) :
    (inst.Lambda / inst.η) * lgstar ≤
      (inst.lambdaMin / inst.η) * (θ_prev inst.arm0 - θ_cur inst.arm0) := by
  have hbot := inst.optimal_arm_bottleneck hΛ
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  have hLam_le : inst.Lambda ≤ (inst.K : ℝ) * inst.lambdaMin := by
    nlinarith [inst.lambdaMin_pos hΛ]
  have hdiv : inst.Lambda / inst.η ≤ (inst.lambdaMin / inst.η) * (inst.K : ℝ) := by
    have := div_le_div_of_nonneg_right hLam_le inst.hη_pos.le
    linarith [show ((inst.K : ℝ) * inst.lambdaMin) / inst.η =
      (inst.lambdaMin / inst.η) * (inst.K : ℝ) by ring]
  have hdiff : (inst.K : ℝ) * lgstar ≤ θ_prev inst.arm0 - θ_cur inst.arm0 := by linarith
  calc (inst.Lambda / inst.η) * lgstar
      ≤ ((inst.lambdaMin / inst.η) * (inst.K : ℝ)) * lgstar :=
        mul_le_mul_of_nonneg_right hdiv hlg
    _ = (inst.lambdaMin / inst.η) * ((inst.K : ℝ) * lgstar) := by ring
    _ ≤ (inst.lambdaMin / inst.η) * (θ_prev inst.arm0 - θ_cur inst.arm0) :=
        mul_le_mul_of_nonneg_left hdiff (div_nonneg (inst.lambdaMin_pos hΛ).le inst.hη_pos.le)

-- (6) Case C drop1 lower bound
lemma caseC_drop1_lower (hΛ : inst.LambdaENN ≠ ⊤) {ε M m r0 : ℝ} (hε : 0 < ε)
    (hm : 0 ≤ m) (hM : inst.m0_thresh ε ≤ M) (hr0_lo : M / (2 * (inst.K : ℝ)) ≤ r0)
    {θ_G θ_σ : Fin inst.K → ℝ} (hsum_σ : ∑ a : Fin inst.K, θ_σ a = 0)
    (hθG : ((inst.K : ℝ) - 1) * r0 ≤ θ_G inst.arm0)
    (hDσ : m ≤ inst.Dgap θ_σ)
    (hlow_σ : ∀ a : Fin inst.K,
      -((1 + inst.eps1 ε) * r0 + ((inst.K : ℝ) * inst.delta0 ε * M + 2 * inst.B)) ≤ θ_σ a) :
    (inst.Lambda / (((inst.K : ℝ) - 1) * inst.η)) *
        ((((inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * inst.eps1 ε) * r0) + m / 2) -
      inst.eps1 ε * (inst.Lambda / inst.η) * r0 ≤
      (inst.lambdaMin / inst.η) * (θ_G inst.arm0 - θ_σ inst.arm0) := by
  set E0 := (inst.K : ℝ) * inst.delta0 ε * M + 2 * inst.B
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  have hK1_pos : (0 : ℝ) < (inst.K : ℝ) - 1 := by linarith
  have hη := inst.hη_pos
  have hlm_pos := inst.lambdaMin_pos hΛ
  have hM1 : 1 ≤ M := le_trans (inst.m0_thresh_ge_one ε) hM
  have hr0_pos : 0 < r0 := lt_of_lt_of_le (by have := inst.K_cast_pos; positivity) hr0_lo
  have hE0_nn : 0 ≤ E0 := by
    dsimp only [E0]; have := inst.delta0_pos hΛ hε; have := inst.B_pos; positivity
  -- Pick j > arm0 attaining Dgap θ_σ
  set S := Finset.univ.filter (fun j : Fin inst.K => inst.arm0 < j)
  have hSne : S.Nonempty := ⟨inst.arm1, by simp [S, arm0, arm1]⟩
  obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_sup' hSne θ_σ
  have hj_ne : j ≠ inst.arm0 := ne_of_gt (Finset.mem_filter.mp hj_mem).2
  have hgap : m ≤ θ_σ j - θ_σ inst.arm0 := by unfold Dgap at hDσ; linarith
  -- Sum over a ∉ {arm0, j}
  have hsum_er : θ_σ inst.arm0 + θ_σ j +
      ∑ a ∈ (Finset.univ.erase inst.arm0).erase j, θ_σ a = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ inst.arm0)] at hsum_σ
    have hj_er : j ∈ Finset.univ.erase inst.arm0 :=
      Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj_er] at hsum_σ
    linarith
  have hcard_er : (((Finset.univ.erase inst.arm0).erase j).card : ℝ) = (inst.K : ℝ) - 2 := by
    have hj_er : j ∈ Finset.univ.erase inst.arm0 :=
      Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj_er, Finset.card_erase_of_mem (Finset.mem_univ inst.arm0),
        Finset.card_univ, Fintype.card_fin]
    have hK_nat := inst.hK
    rw [Nat.cast_sub (by omega : 1 ≤ inst.K - 1), Nat.cast_sub (by omega : 1 ≤ inst.K),
        Nat.cast_one]
    ring
  have hsum_lo : -(((inst.K : ℝ) - 2) * ((1 + inst.eps1 ε) * r0 + E0)) ≤
      ∑ a ∈ (Finset.univ.erase inst.arm0).erase j, θ_σ a := by
    calc -(((inst.K : ℝ) - 2) * ((1 + inst.eps1 ε) * r0 + E0))
        = ∑ _a ∈ (Finset.univ.erase inst.arm0).erase j, -((1 + inst.eps1 ε) * r0 + E0) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_er]; ring
      _ ≤ _ := Finset.sum_le_sum fun a _ => hlow_σ a
  have hθ0_hi : θ_σ inst.arm0 ≤
      (((inst.K : ℝ) - 2) / 2) * ((1 + inst.eps1 ε) * r0 + E0) - m / 2 := by linarith
  have hdiff_ge : (((inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * inst.eps1 ε) * r0 + m / 2) -
      (((inst.K : ℝ) - 2) / 2) * E0 ≤ θ_G inst.arm0 - θ_σ inst.arm0 := by linarith
  have hbot : inst.Lambda / ((inst.K : ℝ) - 1) ≤ inst.lambdaMin := by
    have := inst.optimal_arm_bottleneck hΛ
    exact (div_le_iff₀ hK1_pos).mpr (by linarith)
  have hcoeff_ge : inst.Lambda / (((inst.K : ℝ) - 1) * inst.η) ≤ inst.lambdaMin / inst.η := by
    have := div_le_div_of_nonneg_right hbot hη.le
    rwa [div_div] at this
  have hpos_br : 0 ≤ ((inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * inst.eps1 ε) * r0 + m / 2 := by
    have he1 : inst.eps1 ε ≤ 1 / 180 := inst.eps1_le_inv_180 ε
    have hcoeff : 0 ≤ (inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * inst.eps1 ε := by nlinarith
    have h1 : 0 ≤ ((inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * inst.eps1 ε) * r0 :=
      mul_nonneg hcoeff hr0_pos.le
    linarith
  have hp5b := (inst.props_1_to_5 hΛ hε hM hr0_lo).2.2.2.2.2
  have herr_le : (inst.lambdaMin / inst.η) * ((((inst.K : ℝ) - 2) / 2) * E0) ≤
      inst.eps1 ε * (inst.Lambda / inst.η) * r0 := by
    have hle1 : (((inst.K : ℝ) - 2) / 2) * E0 ≤ 2 * (inst.K : ℝ) * E0 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hle1 (div_nonneg hlm_pos.le hη.le)
    linarith
  have hmul1 := mul_le_mul_of_nonneg_right hcoeff_ge hpos_br
  have hmul2 := mul_le_mul_of_nonneg_left hdiff_ge (div_nonneg hlm_pos.le hη.le)
  linarith

end Instance

end

end FrontierRL.TwoDrawPG578

end Stage3b

section Stage3c

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology

namespace FrontierRL.TwoDrawPG578

noncomputable section

namespace Instance

variable (inst : Instance)

-- Section 3.4e: Core Event, Deterministic Profile Assignment, and Lemma 3.6

def coreEvent (ε m M r0 : ℝ) : Set (ℕ → Step inst.K) :=
  {ω | ω ∈ inst.jumpGoodTraj ∧ ω ∉ inst.badEvent M (inst.delta0 ε) ∧
    ∃ σ : ℕ, m ≤ inst.Dgap (inst.trajTheta 0 ω σ) ∧
      (∀ n < σ, inst.Dgap (inst.trajTheta 0 ω n) < m) ∧
      (∀ n ≤ σ, inst.thetaNormInf (inst.trajTheta 0 ω n) ≤ M) ∧
      r0 ≤ inst.runningRecord ω σ ∧ inst.runningRecord ω σ ≤ (1 + inst.eps1 ε) * r0}

open Classical in
def levelLeader (M : ℝ) (G : ℕ) (r0 : ℝ) (ω : ℕ → Step inst.K) (g : Fin G) : Fin inst.K :=
  Classical.choose (inst.exists_eq_thetaMax1
    (inst.trajTheta 0 ω ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω)))

def gStarOf {G : ℕ} (j : Fin G → Fin inst.K) : ℕ :=
  (Finset.univ.filter (fun g : Fin G => j g = inst.arm0)).sup (fun g => g.1 + 1)

lemma gStarOf_le {G : ℕ} (j : Fin G → Fin inst.K) : inst.gStarOf j ≤ G := by
  unfold gStarOf
  rw [Finset.sup_le_iff]
  intro g _
  exact g.2

lemma gStarOf_pos_exists {G : ℕ} {j : Fin G → Fin inst.K} (hpos : 0 < inst.gStarOf j) :
    ∃ g : Fin G, g.1 + 1 = inst.gStarOf j ∧ j g = inst.arm0 := by
  have hne : (Finset.univ.filter (fun g : Fin G => j g = inst.arm0)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    unfold gStarOf at hpos
    rw [hemp] at hpos
    simp at hpos
  obtain ⟨g, hg_mem, hg_eq⟩ := Finset.exists_mem_eq_sup _ hne (fun g : Fin G => g.1 + 1)
  exact ⟨g, hg_eq.symm, (Finset.mem_filter.mp hg_mem).2⟩

lemma gStarOf_gt_arm0_lt {G : ℕ} {j : Fin G → Fin inst.K} {g : Fin G}
    (hgt : inst.gStarOf j < g.1 + 1) : inst.arm0 < j g := by
  apply inst.arm0_lt_of_ne
  intro heq
  have hle : g.1 + 1 ≤ inst.gStarOf j :=
    Finset.le_sup (f := fun x : Fin G => x.1 + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ g, heq⟩)
  omega

open Classical in
def assignMode (ε M r0 : ℝ) (hr0 : 0 ≤ r0) (ω : ℕ → Step inst.K)
    (j : Fin (inst.G_lev ε) → Fin inst.K) (g : Fin (inst.G_lev ε)) : ProfileMode inst.K :=
  let G := inst.G_lev ε
  let gstar := inst.gStarOf j
  let gstart := max (inst.g0_lev ε) (gstar + 1)
  let k := g.1 + 1
  if gstar = G then .skip
  else if k ≤ gstart then
    if k = gstar + 1 ∧ inst.g0_lev ε ≤ gstar then .drop1 else .skip
  else
    let gprev : Fin G := ⟨g.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.2⟩
    if j gprev < j g then .up
    else if j g < j gprev then .skip
    else
      let τg := (inst.tauTilde M G r0 k).toFun ω
      let νg := (inst.nuTilde M (inst.delta0 ε) G hr0 k (j g)).toFun ω
      if νg = τg ∧ inst.thetaMax2 (inst.trajTheta 0 ω τg) + 2 * inst.delta0 ε * M <
          inst.trajTheta 0 ω τg (j g) then .stay
      else if hc : ∃ c : Fin inst.K, j g < c ∧
          -inst.levelVal G r0 (k - 1) + (1 / (2 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0 ≤
            inst.trajTheta 0 ω νg c then
        .esc (inst.armToEsc (Nat.lt_of_le_of_lt (Nat.zero_le _) (Classical.choose_spec hc).1))
      else .rebound

open Classical in
def assignProfile (ε M r0 : ℝ) (hr0 : 0 ≤ r0) (ω : ℕ → Step inst.K) :
    Profile inst.K (inst.G_lev ε) :=
  let j := inst.levelLeader M (inst.G_lev ε) r0 ω
  (j, inst.assignMode ε M r0 hr0 ω j)

-- Core event structural properties at stopping time σ and every level g
lemma coreEvent_sigma_eq (hΛ : inst.LambdaENN ≠ ⊤) {ε m M r0 : ℝ} (hε : 0 < ε)
    (hM : inst.m0_thresh ε ≤ M) {ω : ℕ → Step inst.K}
    (hω : ω ∈ inst.coreEvent ε m M r0) :
    let σ := (inst.sigmaTilde M m).toFun ω
    σ < inst.Nmax M ∧
    m ≤ inst.Dgap (inst.trajTheta 0 ω σ) ∧
    (∀ n ≤ σ, inst.thetaNormInf (inst.trajTheta 0 ω n) ≤ M) ∧
    r0 ≤ inst.runningRecord ω σ ∧
    inst.runningRecord ω σ ≤ (1 + inst.eps1 ε) * r0 ∧
    (∀ n ≤ σ, ∀ a : Fin inst.K,
      -inst.runningRecord ω n - (inst.K : ℝ) * inst.delta0 ε * M - inst.B ≤
        inst.trajTheta 0 ω n a) := by
  rcases hω with ⟨hgood, hnotB, σ₀, hDσ, hmin, hnorm, hr0_le, hr0_hi⟩
  have hδ := inst.delta0_pos hΛ hε
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (inst.m0_thresh_ge_one ε) hM)
  obtain ⟨hσ₀_lt, hinv2, _, _, _⟩ :=
    inst.running_record_invariant hδ hM_pos hgood.1 hnotB hDσ hnorm
  have hσ_eq : (inst.sigmaTilde M m).toFun ω = σ₀ := by
    apply le_antisymm
    · exact AdaptedStop.hitting_le_of_holds inst 0 (inst.Nmax M) _ _ hσ₀_lt.le hDσ
    · by_contra hlt; push_neg at hlt
      have hhold := AdaptedStop.hitting_holds_of_lt inst 0 _ _ (lt_trans hlt hσ₀_lt)
      exact absurd hhold (not_le.mpr (hmin _ hlt))
  dsimp only
  rw [hσ_eq]
  exact ⟨hσ₀_lt, hDσ, hnorm, hr0_le, hr0_hi, hinv2⟩

lemma coreEvent_level_star (hΛ : inst.LambdaENN ≠ ⊤) {ε m M r0 : ℝ} (hε : 0 < ε)
    (hM : inst.m0_thresh ε ≤ M) (hr0_lo : M / (2 * (inst.K : ℝ)) ≤ r0)
    {ω : ℕ → Step inst.K} (hω : ω ∈ inst.coreEvent ε m M r0) (g : Fin (inst.G_lev ε)) :
    let E0 := (inst.K : ℝ) * inst.delta0 ε * M + 2 * inst.B
    let G := inst.G_lev ε
    let τg := (inst.tauTilde M G r0 (g.1 + 1)).toFun ω
    let lg := inst.levelVal G r0 (g.1 + 1)
    let J := inst.levelLeader M G r0 ω g
    τg ≤ (inst.sigmaTilde M m).toFun ω ∧ τg < inst.Nmax M ∧
    lg ≤ -inst.thetaMax2 (inst.trajTheta 0 ω τg) ∧
    -inst.thetaMax2 (inst.trajTheta 0 ω τg) ≤ lg + inst.B ∧
    inst.runningRecord ω τg = -inst.thetaMax2 (inst.trajTheta 0 ω τg) ∧
    inst.thetaMax2 (inst.trajTheta 0 ω τg) + 2 * inst.delta0 ε * M < inst.trajTheta 0 ω τg J ∧
    (∀ a : Fin inst.K, a ≠ J →
      -lg - E0 ≤ inst.trajTheta 0 ω τg a ∧ inst.trajTheta 0 ω τg a ≤ -lg) ∧
    ((inst.K : ℝ) - 1) * lg ≤ inst.trajTheta 0 ω τg J ∧
    inst.trajTheta 0 ω τg J ≤ ((inst.K : ℝ) - 1) * lg + ((inst.K : ℝ) - 1) * E0 := by
  have hδ := inst.delta0_pos hΛ hε
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (inst.m0_thresh_ge_one ε) hM)
  have hr0_pos : 0 < r0 := lt_of_lt_of_le (by have := inst.K_cast_pos; positivity) hr0_lo
  have hG1 : 1 ≤ inst.G_lev ε := inst.G_lev_pos hε
  have hp1 := (inst.props_1_to_5 hΛ hε hM hr0_lo).1
  obtain ⟨_, hDσ, hnorm, hr0_le, _, _⟩ := inst.coreEvent_sigma_eq hΛ hε hM hω
  obtain ⟨hτle, hτlt, hlo, hhi, hR, J₀, hJ₀_gt, hJ₀_ne, hJ₀_lo, hJ₀_hi⟩ :=
    inst.level_star_bounds hδ hM_pos hr0_pos hG1 hp1.2 hp1.1 hω.1.1 hω.2.1 hDσ hnorm hr0_le
      (Nat.succ_pos g.1) g.2
  have hJ_eq : inst.levelLeader M (inst.G_lev ε) r0 ω g = J₀ := by
    have hL_max : inst.trajTheta 0 ω ((inst.tauTilde M (inst.G_lev ε) r0 (g.1 + 1)).toFun ω)
        (inst.levelLeader M (inst.G_lev ε) r0 ω g) =
        inst.thetaMax1 (inst.trajTheta 0 ω ((inst.tauTilde M (inst.G_lev ε) r0 (g.1 + 1)).toFun ω)) :=
      Classical.choose_spec (inst.exists_eq_thetaMax1 _)
    have hJ₀_lt : inst.thetaMax2 (inst.trajTheta 0 ω ((inst.tauTilde M (inst.G_lev ε) r0 (g.1 + 1)).toFun ω)) <
        inst.trajTheta 0 ω ((inst.tauTilde M (inst.G_lev ε) r0 (g.1 + 1)).toFun ω) J₀ := by
      linarith [mul_pos hδ hM_pos]
    have hJ₀_max := inst.eq_thetaMax1_of_thetaMax2_lt hJ₀_lt
    by_contra hne
    have hle := hJ₀_max.2 _ hne
    linarith
  dsimp only
  rw [hJ_eq]
  exact ⟨hτle, hτlt, hlo, hhi, hR, hJ₀_gt, hJ₀_ne, hJ₀_lo, hJ₀_hi⟩

-- Helper: Case C probability bound (g_* = G)
private lemma profile_caseC_bound (hΛ : inst.LambdaENN ≠ ⊤) {ε m M r0 : ℝ} (hε : 0 < ε)
    (hm : 0 ≤ m) (hM : inst.m0_thresh ε ≤ M) (hr0_lo : M / (2 * (inst.K : ℝ)) ≤ r0)
    (hr0_nn : 0 ≤ r0) (P : Profile inst.K (inst.G_lev ε))
    (hC : inst.gStarOf P.1 = inst.G_lev ε) :
    inst.jumpMeasure 0 {ω ∈ inst.coreEvent ε m M r0 | inst.assignProfile ε M r0 hr0_nn ω = P} ≤
      ENNReal.ofReal (Real.exp (-(
        (inst.Lambda / (((inst.K : ℝ) - 1) * inst.η)) *
          ((((inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * inst.eps1 ε) * r0) + m / 2) -
        inst.eps1 ε * (inst.Lambda / inst.η) * r0))) := by
  let G := inst.G_lev ε
  set L_C :=
    (inst.Lambda / (((inst.K : ℝ) - 1) * inst.η)) *
      ((((inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * inst.eps1 ε) * r0) + m / 2) -
    inst.eps1 ε * (inst.Lambda / inst.η) * r0
  have hG_pos : 0 < G := inst.G_lev_pos hε
  obtain ⟨gG, hgG_val, hgG_arm⟩ := inst.gStarOf_pos_exists (by rw [hC]; exact hG_pos)
  let aStop : Fin 1 → AdaptedStop inst.K (inst.Nmax M) := fun _ => inst.tauTilde M G r0 G
  let bStop : Fin 1 → AdaptedStop inst.K (inst.Nmax M) := fun _ =>
    AdaptedStop.maxStop (inst.tauTilde M G r0 G) (inst.sigmaTilde M m)
  let ψ : Fin 1 → Step inst.K → ℝ := fun _ z => -(inst.lambdaMin / inst.η) * inst.stepDelta z inst.arm0
  have hbound := inst.jump_switched_prod_le_one aStop bStop
    (fun _ ω => le_max_left _ _)
    (fun g₁ g₂ hne => (hne (Subsingleton.elim g₁ g₂)).elim)
    ψ
    (fun _ => (inst.measurable_stepDelta inst.arm0).const_mul _)
    (fun _ θ => inst.jumpStep_drop1_mgf_le_one hΛ θ)
    L_C
  refine le_trans (measure_mono ?_) hbound
  intro ω ⟨hω_core, hω_prof⟩
  have hj_eq : inst.levelLeader M G r0 ω = P.1 := congrArg Prod.fst hω_prof
  have hstarG := inst.coreEvent_level_star hΛ hε hM hr0_lo hω_core gG
  obtain ⟨_, hDσ, _, _, hr0_hi, hinv2⟩ := inst.coreEvent_sigma_eq hΛ hε hM hω_core
  have hgG_eq_G : gG.1 + 1 = G := hgG_val.trans hC
  have hτ_le_σ : (inst.tauTilde M G r0 G).toFun ω ≤ (inst.sigmaTilde M m).toFun ω := by
    have h1 : (inst.tauTilde M G r0 (gG.1 + 1)).toFun ω ≤ (inst.sigmaTilde M m).toFun ω := hstarG.1
    rwa [hgG_eq_G] at h1
  have hmax_eq : (bStop 0).toFun ω = (inst.sigmaTilde M m).toFun ω := max_eq_right hτ_le_σ
  have hsum_tel : ∑ g : Fin 1, ∑ k ∈ Finset.Ico ((aStop g).toFun ω) ((bStop g).toFun ω),
      ψ g (ω (k + 1)) =
      (inst.lambdaMin / inst.η) *
        (inst.trajTheta 0 ω ((inst.tauTilde M G r0 G).toFun ω) inst.arm0 -
         inst.trajTheta 0 ω ((inst.sigmaTilde M m).toFun ω) inst.arm0) := by
    rw [Fin.sum_univ_one, hmax_eq]
    dsimp only [aStop, ψ]
    rw [← Finset.mul_sum]
    have hdiff : ∑ k ∈ Finset.Ico ((inst.tauTilde M G r0 G).toFun ω) ((inst.sigmaTilde M m).toFun ω),
        inst.stepDelta (ω (k + 1)) inst.arm0 =
        inst.trajTheta 0 ω ((inst.sigmaTilde M m).toFun ω) inst.arm0 -
        inst.trajTheta 0 ω ((inst.tauTilde M G r0 G).toFun ω) inst.arm0 := by
      rw [inst.trajTheta_eq_sum, inst.trajTheta_eq_sum, Pi.zero_apply, zero_add, zero_add]
      have hsp := Finset.sum_range_add_sum_Ico
        (f := fun k => inst.stepDelta (ω (k + 1)) inst.arm0) hτ_le_σ
      linarith
    rw [hdiff]; ring
  rw [Set.mem_setOf_eq, hsum_tel]
  have hθG_arm0 : ((inst.K : ℝ) - 1) * r0 ≤
      inst.trajTheta 0 ω ((inst.tauTilde M G r0 G).toFun ω) inst.arm0 := by
    have hlgG : inst.levelVal G r0 G = r0 := by
      unfold levelVal
      have hGne : (G : ℝ) ≠ 0 := by exact_mod_cast hG_pos.ne'
      field_simp [hGne]
    have hJ0 : inst.levelLeader M G r0 ω gG = inst.arm0 := by rw [hj_eq, hgG_arm]
    have h1 := hstarG.2.2.2.2.2.2.2.1
    change ((inst.K : ℝ) - 1) * inst.levelVal G r0 (gG.1 + 1) ≤
      inst.trajTheta 0 ω ((inst.tauTilde M G r0 (gG.1 + 1)).toFun ω)
        (inst.levelLeader M G r0 ω gG) at h1
    rw [hgG_eq_G, hlgG, hJ0] at h1
    exact h1
  have hlow_σ : ∀ a : Fin inst.K,
      -((1 + inst.eps1 ε) * r0 + ((inst.K : ℝ) * inst.delta0 ε * M + 2 * inst.B)) ≤
        inst.trajTheta 0 ω ((inst.sigmaTilde M m).toFun ω) a := fun a => by
    linarith [hinv2 _ le_rfl a, hr0_hi, inst.B_pos]
  exact inst.caseC_drop1_lower hΛ hε hm hM hr0_lo
    (inst.sum_trajTheta (θ₀ := 0) (by simp) ω _) hθG_arm0 hDσ hlow_σ

-- Helper: Check if a mode is a "bad" mode in Case A
def isBadMode {K : ℕ} : ProfileMode K → Bool
  | .up => true
  | .rebound => true
  | .esc _ => true
  | _ => false

-- Helper: Disjointness of per-level subintervals [a g, b g) ⊆ [tauTilde g.1, tauTilde (g.1+1)]
private lemma level_subintervals_disjoint {M : ℝ} {G : ℕ} {r0 : ℝ} (hr0 : 0 ≤ r0)
    (a b : Fin G → AdaptedStop inst.K (inst.Nmax M))
    (ha : ∀ g ω, (inst.tauTilde M G r0 g.1).toFun ω ≤ (a g).toFun ω)
    (hb : ∀ g ω, (b g).toFun ω ≤ (inst.tauTilde M G r0 (g.1 + 1)).toFun ω) :
    ∀ g₁ g₂ : Fin G, g₁ ≠ g₂ → ∀ ω k,
      ¬ ((a g₁).toFun ω ≤ k ∧ k < (b g₁).toFun ω ∧ (a g₂).toFun ω ≤ k ∧ k < (b g₂).toFun ω) := by
  intro g₁ g₂ hne ω k ⟨h1, h2, h3, h4⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (b g₁).toFun ω ≤ (a g₂).toFun ω :=
      le_trans (hb g₁ ω) (le_trans (inst.tauTilde_mono M G hr0 hlt ω) (ha g₂ ω))
    omega
  · have hle : (b g₂).toFun ω ≤ (a g₁).toFun ω :=
      le_trans (hb g₂ ω) (le_trans (inst.tauTilde_mono M G hr0 hgt ω) (ha g₁ ω))
    omega

-- Helper: Case A probability bound (g_* < G and |B(P)| ≥ S0)
open Classical in
private lemma profile_caseA_bound (hΛ : inst.LambdaENN ≠ ⊤) {ε m M r0 : ℝ} (hε : 0 < ε)
    (hM : inst.m0_thresh ε ≤ M) (hr0_lo : M / (2 * (inst.K : ℝ)) ≤ r0)
    (hr0_nn : 0 ≤ r0) (P : Profile inst.K (inst.G_lev ε))
    (hltG : inst.gStarOf P.1 < inst.G_lev ε)
    (hbad_ge : inst.S0 ε ≤
      (Finset.univ.filter (fun g : Fin (inst.G_lev ε) =>
        max (inst.g0_lev ε) (inst.gStarOf P.1 + 1) < g.1 + 1 ∧ isBadMode (P.2 g) = true)).card) :
    inst.jumpMeasure 0 {ω ∈ inst.coreEvent ε m M r0 | inst.assignProfile ε M r0 hr0_nn ω = P} ≤
      ENNReal.ofReal (Real.exp (-(1 - 3 * inst.eps1 ε) * (inst.Lambda / inst.η) * r0)) := by
  let G := inst.G_lev ε
  let gstar := inst.gStarOf P.1
  let gstart := max (inst.g0_lev ε) (gstar + 1)
  let Bset := Finset.univ.filter (fun g : Fin G => gstart < g.1 + 1 ∧ isBadMode (P.2 g) = true)
  let EP := {ω ∈ inst.coreEvent ε m M r0 | inst.assignProfile ε M r0 hr0_nn ω = P}
  by_cases hemp : EP = ∅
  · change inst.jumpMeasure 0 EP ≤ _; rw [hemp, measure_empty]; exact zero_le _
  obtain ⟨ω₀, hω₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (inst.m0_thresh_ge_one ε) hM)
  have hr0_pos : 0 < r0 := lt_of_lt_of_le (by have := inst.K_cast_pos; positivity) hr0_lo
  -- Check if any esc mode in Bset has infinite λ (if so, EP = ∅ via mode_esc_contra_of_top)
  by_cases htop : ∃ g ∈ Bset, ∃ c : Fin (inst.K - 1),
      P.2 g = .esc c ∧ (P.1 g < inst.escArm c → inst.lambdaPair (P.1 g) (inst.escArm c) = ⊤)
  · exfalso
    rcases htop with ⟨g, hgB, c, hmode_c, hlam_top⟩
    have hg_gt : gstart < g.1 + 1 := (Finset.mem_filter.mp hgB).2.1
    have hnot_eqG : gstar ≠ G := ne_of_lt hltG
    have hnot_le : ¬ (g.1 + 1 ≤ gstart) := not_le.mpr hg_gt
    have hj_eq : inst.levelLeader M G r0 ω₀ = P.1 := congrArg Prod.fst hω₀.2
    have hμ_eq : inst.assignMode ε M r0 hr0_nn ω₀ P.1 g = .esc c := by
      have h1 := congrFun (congrArg Prod.snd hω₀.2) g
      dsimp only [assignProfile] at h1
      rw [hj_eq] at h1
      rw [h1, hmode_c]
    let gprev : Fin G := ⟨g.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.2⟩
    have hmode_unfold : inst.assignMode ε M r0 hr0_nn ω₀ P.1 g = .esc c := hμ_eq
    unfold assignMode at hmode_unfold
    dsimp only at hmode_unfold
    rw [if_neg hnot_eqG, if_neg hnot_le] at hmode_unfold
    by_cases hup : P.1 gprev < P.1 g
    · rw [if_pos hup] at hmode_unfold; cases hmode_unfold
    · rw [if_neg hup] at hmode_unfold
      by_cases hdn : P.1 g < P.1 gprev
      · rw [if_pos hdn] at hmode_unfold; cases hmode_unfold
      · rw [if_neg hdn] at hmode_unfold
        have hj_same : P.1 gprev = P.1 g := le_antisymm (not_lt.mp hdn) (not_lt.mp hup)
        by_cases hstay :
            (inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).toFun ω₀ =
              (inst.tauTilde M G r0 (g.1 + 1)).toFun ω₀ ∧
            inst.thetaMax2 (inst.trajTheta 0 ω₀ ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω₀)) +
              2 * inst.delta0 ε * M <
              inst.trajTheta 0 ω₀ ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω₀) (P.1 g)
        · rw [if_pos hstay] at hmode_unfold; cases hmode_unfold
        · rw [if_neg hstay] at hmode_unfold
          by_cases hesc : ∃ c' : Fin inst.K, P.1 g < c' ∧
              -inst.levelVal G r0 (g.1 + 1 - 1) +
                (1 / (2 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0 ≤
                inst.trajTheta 0 ω₀
                  ((inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).toFun ω₀) c'
          · rw [dif_pos hesc] at hmode_unfold
            have hc_eq : inst.escArm c = Classical.choose hesc := by
              have hinj : inst.armToEsc (Nat.lt_of_le_of_lt (Nat.zero_le _) (Classical.choose_spec hesc).1) = c := by
                injection hmode_unfold
              rw [← hinj, inst.escArm_armToEsc]
            have hspec := Classical.choose_spec hesc
            rw [← hc_eq] at hspec
            have hstar_prev := inst.coreEvent_level_star hΛ hε hM hr0_lo hω₀.1 gprev
            have hstar_cur := inst.coreEvent_level_star hΛ hε hM hr0_lo hω₀.1 g
            have hgprev_val : gprev.1 + 1 = g.1 := by
              dsimp only [gprev]; have := inst.g0_lev_ge_two hε; omega
            have hprev_c : inst.trajTheta 0 ω₀ ((inst.tauTilde M G r0 g.1).toFun ω₀) (inst.escArm c) ≤
                -inst.levelVal G r0 g.1 := by
              have hne_prev : inst.escArm c ≠ inst.levelLeader M G r0 ω₀ gprev := by
                rw [hj_eq, hj_same]; exact ne_of_gt hspec.1
              have h1 := (hstar_prev.2.2.2.2.2.2.1 _ hne_prev).2
              rwa [hgprev_val] at h1
            have h12 : (inst.tauTilde M G r0 g.1).toFun ω₀ ≤
                (inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).toFun ω₀ :=
              AdaptedStop.hittingAfter_ge inst 0 _ _ _ _ _ ω₀
            have h2N : (inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).toFun ω₀ ≤
                inst.Nmax M :=
              (inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).le_bound ω₀
            have hdom : ∀ k ∈ Finset.Ico ((inst.tauTilde M G r0 g.1).toFun ω₀)
                ((inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).toFun ω₀),
                inst.thetaMax2 (inst.trajTheta 0 ω₀ k) + 2 * inst.delta0 ε * M <
                  inst.trajTheta 0 ω₀ k (P.1 g) := by
              intro k hk
              have hnot := AdaptedStop.hittingAfter_not_of_lt inst 0 _ _ _ _ _
                (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
              exact lt_of_not_ge hnot
            exact inst.mode_esc_contra_of_top hΛ hε hM hr0_lo hω₀.1.1
              (fun h => hω₀.1.2.1 (Or.inr h)) (g := g.1 + 1) hspec.1 (hlam_top hspec.1)
              h12 h2N hdom hprev_c hspec.2
          · rw [dif_neg hesc] at hmode_unfold; cases hmode_unfold
  -- Now every esc mode in Bset has P.1 g < escArm c and lambdaPair ≠ ⊤
  push_neg at htop
  have hesc_valid : ∀ g ∈ Bset, ∀ c : Fin (inst.K - 1), P.2 g = .esc c →
      P.1 g < inst.escArm c ∧ inst.lambdaPair (P.1 g) (inst.escArm c) ≠ ⊤ := by
    intro g hgB c hmode_c
    have h1 := htop g hgB c hmode_c
    exact ⟨h1.1, h1.2⟩
  -- Build switched stops and step functions for each g : Fin G
  let aStop : Fin G → AdaptedStop inst.K (inst.Nmax M) := fun g =>
    if g ∈ Bset then
      match P.2 g with
      | .up => inst.tauTilde M G r0 g.1
      | .rebound => inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)
      | .esc _ => inst.tauTilde M G r0 g.1
      | _ => inst.tauTilde M G r0 g.1
    else inst.tauTilde M G r0 g.1
  let bStop : Fin G → AdaptedStop inst.K (inst.Nmax M) := fun g =>
    if g ∈ Bset then
      match P.2 g with
      | .up => inst.tauTilde M G r0 (g.1 + 1)
      | .rebound => inst.tauTilde M G r0 (g.1 + 1)
      | .esc _ => inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)
      | _ => inst.tauTilde M G r0 g.1
    else inst.tauTilde M G r0 g.1
  let ψ : Fin G → Step inst.K → ℝ := fun g z =>
    if g ∈ Bset then
      match P.2 g with
      | .up => (inst.lambdaMinAll / ((inst.K : ℝ) * inst.η)) *
          ∑ a : Fin inst.K, ((a.1 + 1 : ℕ) : ℝ) * inst.stepDelta z a
      | .rebound => (inst.lambdaMinAll / ((inst.K : ℝ) * inst.η)) *
          ∑ a : Fin inst.K, ((a.1 + 1 : ℕ) : ℝ) * inst.stepDelta z a
      | .esc c => if inst.isUnorderedPair (P.1 g) (inst.escArm c) z then
          ((inst.lambdaPair (P.1 g) (inst.escArm c)).toReal / inst.η) *
            inst.stepDelta z (inst.escArm c) else 0
      | _ => 0
    else 0
  have ha_ge : ∀ g ω, (inst.tauTilde M G r0 g.1).toFun ω ≤ (aStop g).toFun ω := by
    intro g ω; dsimp only [aStop]
    split_ifs
    · cases P.2 g with
      | rebound => exact AdaptedStop.hittingAfter_ge inst 0 _ _ _ _ _ ω
      | _ => exact le_rfl
    · exact le_rfl
  have hb_le : ∀ g ω, (bStop g).toFun ω ≤ (inst.tauTilde M G r0 (g.1 + 1)).toFun ω := by
    intro g ω; dsimp only [bStop]
    split_ifs
    · cases P.2 g with
      | up | rebound => exact le_rfl
      | esc _ => exact AdaptedStop.hittingAfter_le inst 0 _ _ _ _ _ ω
      | _ => exact inst.tauTilde_mono M G hr0_nn (Nat.le_succ g.1) ω
    · exact inst.tauTilde_mono M G hr0_nn (Nat.le_succ g.1) ω
  have hab : ∀ g ω, (aStop g).toFun ω ≤ (bStop g).toFun ω := by
    intro g ω; dsimp only [aStop, bStop]
    split_ifs
    · cases P.2 g with
      | up => exact inst.tauTilde_mono M G hr0_nn (Nat.le_succ g.1) ω
      | rebound => exact AdaptedStop.hittingAfter_le inst 0 _ _ _ _ _ ω
      | esc _ => exact AdaptedStop.hittingAfter_ge inst 0 _ _ _ _ _ ω
      | _ => exact le_rfl
    · exact le_rfl
  have hψ_meas : ∀ g, Measurable (ψ g) := by
    intro g; dsimp only [ψ]
    by_cases hgB : g ∈ Bset
    · simp_rw [if_pos hgB]
      cases P.2 g with
      | up | rebound =>
        exact measurable_const.mul (Finset.measurable_sum _ fun a _ =>
          measurable_const.mul (inst.measurable_stepDelta a))
      | esc c =>
        have hm_pair : MeasurableSet {z : Step inst.K | inst.isUnorderedPair (P.1 g) (inst.escArm c) z} :=
          (((measurableSet_singleton _).preimage (measurable_fst.comp measurable_fst)).inter
              ((measurableSet_singleton _).preimage (measurable_snd.comp measurable_fst))).union
            (((measurableSet_singleton _).preimage (measurable_fst.comp measurable_fst)).inter
              ((measurableSet_singleton _).preimage (measurable_snd.comp measurable_fst)))
        exact Measurable.ite hm_pair (measurable_const.mul (inst.measurable_stepDelta _)) measurable_const
      | _ => exact measurable_const
    · simp_rw [if_neg hgB]; exact measurable_const
  have hψ_mgf : ∀ g θ, ∫⁻ z, ENNReal.ofReal (Real.exp (ψ g z)) ∂(inst.jumpStepKernel θ) ≤ 1 := by
    intro g θ; dsimp only [ψ]
    by_cases hgB : g ∈ Bset
    · simp_rw [if_pos hgB]
      cases hmode : P.2 g with
      | up | rebound => exact inst.jumpStep_order_mgf_le_one hΛ θ
      | esc c =>
        obtain ⟨hjc, hfin⟩ := hesc_valid g hgB c hmode
        exact inst.jumpStep_esc_mgf_le_one hjc hfin θ
      | _ => simp [lintegral_const]
    · simp_rw [if_neg hgB]; simp [lintegral_const]
  set L_A := (1 - 3 * inst.eps1 ε) * (inst.Lambda / inst.η) * r0
  have hbound := inst.jump_switched_prod_le_one aStop bStop hab
    (inst.level_subintervals_disjoint hr0_nn aStop bStop ha_ge hb_le) ψ hψ_meas hψ_mgf L_A
  have hnegLA : -L_A = -(1 - 3 * inst.eps1 ε) * (inst.Lambda / inst.η) * r0 := by
    dsimp only [L_A]; ring
  rw [hnegLA] at hbound
  refine le_trans (measure_mono ?_) hbound
  intro ω ⟨hω_core, hω_prof⟩
  have hj_eq : inst.levelLeader M G r0 ω = P.1 := congrArg Prod.fst hω_prof
  have hterm_ge : ∀ g : Fin G,
      (if g ∈ Bset then inst.gamma0 ε * r0 else 0) ≤
        ∑ k ∈ Finset.Ico ((aStop g).toFun ω) ((bStop g).toFun ω), ψ g (ω (k + 1)) := by
    intro g
    by_cases hgB : g ∈ Bset
    · rw [if_pos hgB]
      have hg_gt : gstart < g.1 + 1 := (Finset.mem_filter.mp hgB).2.1
      have hg0_le : inst.g0_lev ε ≤ g.1 := by
        have : inst.g0_lev ε ≤ gstart := le_max_left _ _; omega
      have hnot_eqG : gstar ≠ G := ne_of_lt hltG
      have hnot_le : ¬ (g.1 + 1 ≤ gstart) := not_le.mpr hg_gt
      have hμ_eq : inst.assignMode ε M r0 hr0_nn ω P.1 g = P.2 g := by
        have h1 := congrFun (congrArg Prod.snd hω_prof) g
        dsimp only [assignProfile] at h1
        rwa [hj_eq] at h1
      let gprev : Fin G := ⟨g.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.2⟩
      have hgprev_val : gprev.1 + 1 = g.1 := by
        dsimp only [gprev]; have := inst.g0_lev_ge_two hε; omega
      have hstar_prev := inst.coreEvent_level_star hΛ hε hM hr0_lo hω_core gprev
      have hstar_cur := inst.coreEvent_level_star hΛ hε hM hr0_lo hω_core g
      have hstar_prev_ne : ∀ a : Fin inst.K, a ≠ P.1 gprev →
          -inst.levelVal G r0 g.1 - ((inst.K : ℝ) * inst.delta0 ε * M + 2 * inst.B) ≤
            inst.trajTheta 0 ω ((inst.tauTilde M G r0 g.1).toFun ω) a ∧
          inst.trajTheta 0 ω ((inst.tauTilde M G r0 g.1).toFun ω) a ≤ -inst.levelVal G r0 g.1 := by
        intro a ha
        have h1 := hstar_prev.2.2.2.2.2.2.1 a (by rwa [hj_eq])
        rwa [hgprev_val] at h1
      have hstar_cur_ne : ∀ a : Fin inst.K, a ≠ P.1 g →
          -inst.levelVal G r0 (g.1 + 1) - ((inst.K : ℝ) * inst.delta0 ε * M + 2 * inst.B) ≤
            inst.trajTheta 0 ω ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω) a ∧
          inst.trajTheta 0 ω ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω) a ≤
            -inst.levelVal G r0 (g.1 + 1) := fun a ha =>
        hstar_cur.2.2.2.2.2.2.1 a (by rwa [hj_eq])
      unfold assignMode at hμ_eq
      dsimp only at hμ_eq
      rw [if_neg hnot_eqG, if_neg hnot_le] at hμ_eq
      cases hmode : P.2 g with
      | skip | stay | drop1 =>
        have hbad_m := (Finset.mem_filter.mp hgB).2.2
        rw [hmode] at hbad_m; simp [isBadMode] at hbad_m
      | up =>
        have hup : P.1 gprev < P.1 g := by
          by_contra hnot
          rw [if_neg hnot] at hμ_eq
          split_ifs at hμ_eq <;> rw [hmode] at hμ_eq <;> cases hμ_eq
        dsimp only [aStop, bStop, ψ]; simp_rw [if_pos hgB, hmode]
        have hle := inst.tauTilde_mono M G hr0_nn (Nat.le_succ g.1) ω
        rw [← Finset.mul_sum, ← inst.orderPot_diff_eq_sum ω hle]
        exact inst.mode_up_lower hΛ hε hM hr0_lo (g := g.1 + 1) hg0_le (Nat.succ_pos g.1)
          hup hle hstar_prev_ne hstar_cur_ne
      | esc c =>
        have hnot_up : ¬ (P.1 gprev < P.1 g) := fun h => by
          rw [if_pos h, hmode] at hμ_eq; cases hμ_eq
        have hnot_dn : ¬ (P.1 g < P.1 gprev) := fun h => by
          rw [if_neg hnot_up, if_pos h, hmode] at hμ_eq; cases hμ_eq
        have hj_same : P.1 gprev = P.1 g := le_antisymm (not_lt.mp hnot_dn) (not_lt.mp hnot_up)
        rw [if_neg hnot_up, if_neg hnot_dn] at hμ_eq
        have hnot_stay : ¬ ((inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).toFun ω =
            (inst.tauTilde M G r0 (g.1 + 1)).toFun ω ∧
            inst.thetaMax2 (inst.trajTheta 0 ω ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω)) +
              2 * inst.delta0 ε * M <
              inst.trajTheta 0 ω ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω) (P.1 g)) := fun h => by
          rw [if_pos h, hmode] at hμ_eq; cases hμ_eq
        rw [if_neg hnot_stay] at hμ_eq
        have hesc : ∃ c' : Fin inst.K, P.1 g < c' ∧
            -inst.levelVal G r0 (g.1 + 1 - 1) +
              (1 / (2 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0 ≤
              inst.trajTheta 0 ω
                ((inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).toFun ω) c' := by
          by_contra hno; rw [dif_neg hno, hmode] at hμ_eq; cases hμ_eq
        rw [dif_pos hesc, hmode] at hμ_eq
        have hc_eq : inst.escArm c = Classical.choose hesc := by
          have hinj : inst.armToEsc (Nat.lt_of_le_of_lt (Nat.zero_le _) (Classical.choose_spec hesc).1) = c := by
            injection hμ_eq
          rw [← hinj, inst.escArm_armToEsc]
        have hspec := Classical.choose_spec hesc
        rw [← hc_eq] at hspec
        obtain ⟨_, hfin⟩ := hesc_valid g hgB c hmode
        have h12 : (inst.tauTilde M G r0 g.1).toFun ω ≤
            (inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).toFun ω :=
          AdaptedStop.hittingAfter_ge inst 0 _ _ _ _ _ ω
        have h2N : (inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).toFun ω ≤
            inst.Nmax M :=
          (inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).le_bound ω
        have hdom : ∀ k ∈ Finset.Ico ((inst.tauTilde M G r0 g.1).toFun ω)
            ((inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).toFun ω),
            inst.thetaMax2 (inst.trajTheta 0 ω k) + 2 * inst.delta0 ε * M <
              inst.trajTheta 0 ω k (P.1 g) := fun k hk =>
          lt_of_not_ge (AdaptedStop.hittingAfter_not_of_lt inst 0 _ _ _ _ _
            (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2)
        have hc_prev : inst.trajTheta 0 ω ((inst.tauTilde M G r0 g.1).toFun ω) (inst.escArm c) ≤
            -inst.levelVal G r0 g.1 :=
          (hstar_prev_ne _ (by rw [hj_same]; exact ne_of_gt hspec.1)).2
        dsimp only [aStop, bStop, ψ]; simp_rw [if_pos hgB, hmode]
        exact inst.mode_esc_lower hΛ hε hM hr0_lo hω_core.1.1
          (fun h => hω_core.2.1 (Or.inr h)) (g := g.1 + 1) hspec.1 hfin h12 h2N hdom hc_prev hspec.2
      | rebound =>
        have hnot_up : ¬ (P.1 gprev < P.1 g) := fun h => by
          rw [if_pos h, hmode] at hμ_eq; cases hμ_eq
        have hnot_dn : ¬ (P.1 g < P.1 gprev) := fun h => by
          rw [if_neg hnot_up, if_pos h, hmode] at hμ_eq; cases hμ_eq
        rw [if_neg hnot_up, if_neg hnot_dn] at hμ_eq
        have hnot_stay : ¬ ((inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).toFun ω =
            (inst.tauTilde M G r0 (g.1 + 1)).toFun ω ∧
            inst.thetaMax2 (inst.trajTheta 0 ω ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω)) +
              2 * inst.delta0 ε * M <
              inst.trajTheta 0 ω ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω) (P.1 g)) := fun h => by
          rw [if_pos h, hmode] at hμ_eq; cases hμ_eq
        rw [if_neg hnot_stay] at hμ_eq
        have hnot_esc : ¬ (∃ c' : Fin inst.K, P.1 g < c' ∧
            -inst.levelVal G r0 (g.1 + 1 - 1) +
              (1 / (2 * (inst.K : ℝ) ^ 3)) * inst.eps1 ε * r0 ≤
              inst.trajTheta 0 ω
                ((inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).toFun ω) c') := fun h => by
          rw [dif_pos h, hmode] at hμ_eq; cases hμ_eq
        push_neg at hnot_esc
        have hν_le_τ : (inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).toFun ω ≤
            (inst.tauTilde M G r0 (g.1 + 1)).toFun ω :=
          AdaptedStop.hittingAfter_le inst 0 _ _ _ _ _ ω
        have hθν_j : inst.trajTheta 0 ω
            ((inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).toFun ω) (P.1 g) ≤
            inst.thetaMax2 (inst.trajTheta 0 ω
              ((inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).toFun ω)) +
              2 * inst.delta0 ε * M := by
          rcases eq_or_lt_of_le hν_le_τ with heq | hlt
          · rw [heq]; exact not_lt.mp (fun hgt => hnot_stay ⟨heq, hgt⟩)
          · exact AdaptedStop.hittingAfter_holds_of_lt inst 0 _ _ _ _ _ hlt
        obtain ⟨_, _, _, _, _, hinv2⟩ := inst.coreEvent_sigma_eq hΛ hε hM hω_core
        have hθν_low : ∀ a : Fin inst.K,
            -inst.levelVal G r0 (g.1 + 1) - 2 * ((inst.K : ℝ) * inst.delta0 ε * M + 2 * inst.B) ≤
              inst.trajTheta 0 ω
                ((inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).toFun ω) a := by
          intro a
          have h1 := hinv2 _ (le_trans hν_le_τ hstar_cur.1) a
          have h2 := inst.runningRecord_mono ω hν_le_τ
          have h3 := hstar_cur.2.2.2.2.1
          have h4 := hstar_cur.2.2.2.1
          have hδ := inst.delta0_pos hΛ hε
          have hKM : 0 ≤ (inst.K : ℝ) * inst.delta0 ε * M := by
            have := inst.K_cast_pos; positivity
          linarith [inst.B_pos]
        dsimp only [aStop, bStop, ψ]; simp_rw [if_pos hgB, hmode]
        rw [← Finset.mul_sum, ← inst.orderPot_diff_eq_sum ω hν_le_τ]
        exact inst.mode_rebound_lower hΛ hε hM hr0_lo (g := g.1 + 1) hg0_le (Nat.succ_pos g.1)
          hθν_j hθν_low hnot_esc hstar_cur_ne
    · rw [if_neg hgB]
      dsimp only [aStop, bStop, ψ]; rw [if_neg hgB, if_neg hgB, Finset.Ico_self, Finset.sum_empty]
  have hsum_ge := Finset.sum_le_sum (s := Finset.univ) fun g _ => hterm_ge g
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul] at hsum_ge
  have hS0_le : 2 * inst.Lambda / (inst.η * inst.gamma0 ε) ≤ (Bset.card : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hbad_ge)
  have hγ_pos := inst.gamma0_pos hΛ hε
  have h2L : 2 * (inst.Lambda / inst.η) * r0 ≤ (Bset.card : ℝ) * (inst.gamma0 ε * r0) := by
    have hmul := mul_le_mul_of_nonneg_right hS0_le (mul_pos hγ_pos hr0_pos).le
    have hsimp : (2 * inst.Lambda / (inst.η * inst.gamma0 ε)) * (inst.gamma0 ε * r0) =
        2 * (inst.Lambda / inst.η) * r0 := by
      field_simp [inst.hη_pos.ne', hγ_pos.ne']
    linarith
  have hLA_le : L_A ≤ 2 * (inst.Lambda / inst.η) * r0 := by
    dsimp only [L_A]
    have hfac : 1 - 3 * inst.eps1 ε ≤ 2 := by linarith [inst.eps1_pos hε]
    have hnn : 0 ≤ (inst.Lambda / inst.η) * r0 :=
      mul_nonneg (div_nonneg (inst.Lambda_pos hΛ).le inst.hη_pos.le) hr0_pos.le
    calc (1 - 3 * inst.eps1 ε) * (inst.Lambda / inst.η) * r0
        = (1 - 3 * inst.eps1 ε) * ((inst.Lambda / inst.η) * r0) := by ring
      _ ≤ 2 * ((inst.Lambda / inst.η) * r0) := mul_le_mul_of_nonneg_right hfac hnn
      _ = 2 * (inst.Lambda / inst.η) * r0 := by ring
  exact le_trans hLA_le (le_trans h2L hsum_ge)

-- Helper: Combinatorial count of downward leader switches D ≤ (K - 1) + (K - 1) * U
private lemma down_switches_le {G : ℕ} (j : Fin G → Fin inst.K) {gstart : ℕ}
    (hgstart_pos : 1 ≤ gstart) (hgstart_le : gstart ≤ G) :
    let downSet := Finset.univ.filter fun g : Fin G =>
      gstart < g.1 + 1 ∧ j g < j ⟨g.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.2⟩
    let upSet := Finset.univ.filter fun g : Fin G =>
      gstart < g.1 + 1 ∧ j ⟨g.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.2⟩ < j g
    (downSet.card : ℝ) ≤ ((inst.K : ℝ) - 1) + ((inst.K : ℝ) - 1) * (upSet.card : ℝ) := by
  intro downSet upSet
  -- Telescope over k ∈ Ico gstart G in ℤ
  let f : ℕ → ℤ := fun k => if hk : k < G then (j ⟨k, hk⟩).1 else 0
  have htel : ∑ k ∈ Finset.Ico gstart G, (f k - f (k - 1)) = f (G - 1) - f (gstart - 1) := by
    have hshift : ∀ n : ℕ, gstart ≤ n → n ≤ G →
        ∑ k ∈ Finset.Ico gstart n, (f k - f (k - 1)) = f (n - 1) - f (gstart - 1) := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        intro hmG
        rcases eq_or_lt_of_le hn with heq | hlt
        · rw [heq, Finset.Ico_self, Finset.sum_empty, sub_self]
        · have hm_ge : gstart ≤ m := Nat.le_of_lt_succ hlt
          rw [Finset.sum_Ico_succ_top hm_ge, ih hm_ge (Nat.le_of_succ_le hmG)]
          have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          have hsub2 : m - 1 + 1 = m := by omega
          rw [hsub]
          ring
    exact hshift G hgstart_le le_rfl
  -- Map Fin G filter to Finset.Ico gstart G via g ↦ g.1
  let gtSet := Finset.univ.filter (fun g : Fin G => gstart < g.1 + 1)
  have hsum_eq : ∑ g ∈ gtSet,
      (((j g).1 : ℤ) - ((j ⟨g.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.2⟩).1 : ℤ)) =
      f (G - 1) - f (gstart - 1) := by
    rw [← htel]
    refine Finset.sum_bij (fun g _ => g.1) ?_ ?_ ?_ ?_
    · intro g hg
      have hgt : gstart < g.1 + 1 := (Finset.mem_filter.mp hg).2
      exact Finset.mem_Ico.mpr ⟨Nat.le_of_lt_succ hgt, g.2⟩
    · intro g₁ _ g₂ _ h; exact Fin.ext h
    · intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
      exact ⟨⟨k, hk2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_le hk1⟩, rfl⟩
    · intro g hg
      have hgt := (Finset.mem_filter.mp hg).2
      dsimp only [f]
      rw [dif_pos g.2, dif_pos (Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.2)]
  -- Split into positive and negative terms
  have hpt : ∀ g ∈ gtSet,
      (if g ∈ downSet then (1 : ℤ) else 0) +
      (((j g).1 : ℤ) - ((j ⟨g.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.2⟩).1 : ℤ)) ≤
      (if g ∈ upSet then ((inst.K : ℤ) - 1) else 0) := by
    intro g hg
    have hgt := (Finset.mem_filter.mp hg).2
    set jp := j ⟨g.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.2⟩
    rcases lt_trichotomy (j g) jp with hdn | heq | hup
    · have hmd : g ∈ downSet := Finset.mem_filter.mpr ⟨Finset.mem_univ g, hgt, hdn⟩
      have hnu : g ∉ upSet := fun h => not_lt.mpr hdn.le (Finset.mem_filter.mp h).2.2
      rw [if_pos hmd, if_neg hnu]
      have : (j g).1 + 1 ≤ jp.1 := hdn
      omega
    · have hnd : g ∉ downSet := fun h => lt_irrefl _ (heq ▸ (Finset.mem_filter.mp h).2.2)
      have hnu : g ∉ upSet := fun h => lt_irrefl _ (heq ▸ (Finset.mem_filter.mp h).2.2)
      rw [if_neg hnd, if_neg hnu, heq]; simp
    · have hnd : g ∉ downSet := fun h => not_lt.mpr hup.le (Finset.mem_filter.mp h).2.2
      have hmu : g ∈ upSet := Finset.mem_filter.mpr ⟨Finset.mem_univ g, hgt, hup⟩
      rw [if_neg hnd, if_pos hmu]
      have hltK := (j g).2
      omega
  have hsum_le := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, hsum_eq] at hsum_le
  have hdown_sub : downSet ⊆ gtSet := fun g hg =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ g, (Finset.mem_filter.mp hg).2.1⟩
  have hup_sub : upSet ⊆ gtSet := fun g hg =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ g, (Finset.mem_filter.mp hg).2.1⟩
  have hsum_down : ∑ g ∈ gtSet, (if g ∈ downSet then (1 : ℤ) else 0) = (downSet.card : ℤ) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hdown_sub,
        Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum_up : ∑ g ∈ gtSet, (if g ∈ upSet then ((inst.K : ℤ) - 1) else 0) =
      (upSet.card : ℤ) * ((inst.K : ℤ) - 1) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hup_sub,
        Finset.sum_const, nsmul_eq_mul]
  rw [hsum_down, hsum_up] at hsum_le
  have hdiff_ge : -((inst.K : ℤ) - 1) ≤ f (G - 1) - f (gstart - 1) := by
    dsimp only [f]
    have h1 : G - 1 < G := by omega
    have h2 : gstart - 1 < G := by omega
    rw [dif_pos h1, dif_pos h2]
    have hltK := (j ⟨gstart - 1, h2⟩).2
    omega
  have hint : (downSet.card : ℤ) ≤ ((inst.K : ℤ) - 1) + ((inst.K : ℤ) - 1) * (upSet.card : ℤ) := by
    linarith
  have hcast : ((downSet.card : ℤ) : ℝ) ≤
      (((inst.K : ℤ) - 1) + ((inst.K : ℤ) - 1) * (upSet.card : ℤ) : ℤ) := by
    exact_mod_cast hint
  push_cast at hcast
  exact hcast

-- Helper: Case B probability bound (g_* < G and |B(P)| < S0)
open Classical in
private lemma profile_caseB_bound (hΛ : inst.LambdaENN ≠ ⊤) {ε m M r0 : ℝ} (hε : 0 < ε)
    (hM : inst.m0_thresh ε ≤ M) (hr0_lo : M / (2 * (inst.K : ℝ)) ≤ r0)
    (hr0_nn : 0 ≤ r0) (P : Profile inst.K (inst.G_lev ε))
    (hltG : inst.gStarOf P.1 < inst.G_lev ε)
    (hbad_lt : (Finset.univ.filter (fun g : Fin (inst.G_lev ε) =>
        max (inst.g0_lev ε) (inst.gStarOf P.1 + 1) < g.1 + 1 ∧ isBadMode (P.2 g) = true)).card <
      inst.S0 ε) :
    inst.jumpMeasure 0 {ω ∈ inst.coreEvent ε m M r0 | inst.assignProfile ε M r0 hr0_nn ω = P} ≤
      ENNReal.ofReal (Real.exp (-(1 - 3 * inst.eps1 ε) * (inst.Lambda / inst.η) * r0)) := by
  let G := inst.G_lev ε
  let gstar := inst.gStarOf P.1
  let gstart := max (inst.g0_lev ε) (gstar + 1)
  let Bset := Finset.univ.filter (fun g : Fin G => gstart < g.1 + 1 ∧ isBadMode (P.2 g) = true)
  let staySet := Finset.univ.filter (fun g : Fin G => gstart < g.1 + 1 ∧ P.2 g = .stay)
  let EP := {ω ∈ inst.coreEvent ε m M r0 | inst.assignProfile ε M r0 hr0_nn ω = P}
  by_cases hemp : EP = ∅
  · change inst.jumpMeasure 0 EP ≤ _; rw [hemp, measure_empty]; exact zero_le _
  obtain ⟨ω₀, hω₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
  have hG_pos : 0 < G := inst.G_lev_pos hε
  have hG_pos_r : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG_pos
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (inst.m0_thresh_ge_one ε) hM)
  have hr0_pos : 0 < r0 := lt_of_lt_of_le (by have := inst.K_cast_pos; positivity) hr0_lo
  -- Check if any stay level in staySet has some i < P.1 g with lambdaPair i (P.1 g) = ⊤
  by_cases htop : ∃ g ∈ staySet, ∃ i : Fin inst.K, i < P.1 g ∧ inst.lambdaPair i (P.1 g) = ⊤
  · exfalso
    rcases htop with ⟨g, hgS, i, hij, hlam_top⟩
    have hg_gt : gstart < g.1 + 1 := (Finset.mem_filter.mp hgS).2.1
    have hmode_s : P.2 g = .stay := (Finset.mem_filter.mp hgS).2.2
    have hnot_eqG : gstar ≠ G := ne_of_lt hltG
    have hnot_le : ¬ (g.1 + 1 ≤ gstart) := not_le.mpr hg_gt
    have hj_eq : inst.levelLeader M G r0 ω₀ = P.1 := congrArg Prod.fst hω₀.2
    have hμ_eq : inst.assignMode ε M r0 hr0_nn ω₀ P.1 g = .stay := by
      have h1 := congrFun (congrArg Prod.snd hω₀.2) g
      dsimp only [assignProfile] at h1
      rw [hj_eq] at h1
      rw [h1, hmode_s]
    let gprev : Fin G := ⟨g.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.2⟩
    unfold assignMode at hμ_eq; dsimp only at hμ_eq
    rw [if_neg hnot_eqG, if_neg hnot_le] at hμ_eq
    have hnot_up : ¬ (P.1 gprev < P.1 g) := fun h => by rw [if_pos h] at hμ_eq; cases hμ_eq
    have hnot_dn : ¬ (P.1 g < P.1 gprev) := fun h => by
      rw [if_neg hnot_up, if_pos h] at hμ_eq; cases hμ_eq
    have hj_same : P.1 gprev = P.1 g := le_antisymm (not_lt.mp hnot_dn) (not_lt.mp hnot_up)
    rw [if_neg hnot_up, if_neg hnot_dn] at hμ_eq
    have hstay_cond :
        (inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).toFun ω₀ =
          (inst.tauTilde M G r0 (g.1 + 1)).toFun ω₀ ∧
        inst.thetaMax2 (inst.trajTheta 0 ω₀ ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω₀)) +
          2 * inst.delta0 ε * M <
          inst.trajTheta 0 ω₀ ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω₀) (P.1 g) := by
      by_contra hno; rw [if_neg hno] at hμ_eq; split_ifs at hμ_eq
    have hstar_prev := inst.coreEvent_level_star hΛ hε hM hr0_lo hω₀.1 gprev
    have hstar_cur := inst.coreEvent_level_star hΛ hε hM hr0_lo hω₀.1 g
    have hgprev_val : gprev.1 + 1 = g.1 := by
      dsimp only [gprev]; have := inst.g0_lev_ge_two hε; omega
    have hi_prev : -inst.levelVal G r0 g.1 - ((inst.K : ℝ) * inst.delta0 ε * M + 2 * inst.B) ≤
        inst.trajTheta 0 ω₀ ((inst.tauTilde M G r0 g.1).toFun ω₀) i := by
      have h1 := (hstar_prev.2.2.2.2.2.2.1 i (by rw [hj_eq, hj_same]; exact ne_of_lt hij)).1
      rwa [hgprev_val] at h1
    have hi_cur : inst.trajTheta 0 ω₀ ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω₀) i ≤
        -inst.levelVal G r0 (g.1 + 1) :=
      (hstar_cur.2.2.2.2.2.2.1 i (by rw [hj_eq]; exact ne_of_lt hij)).2
    have hdom : ∀ k ∈ Finset.Ico ((inst.tauTilde M G r0 g.1).toFun ω₀)
        ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω₀),
        inst.thetaMax2 (inst.trajTheta 0 ω₀ k) + 2 * inst.delta0 ε * M <
          inst.trajTheta 0 ω₀ k (P.1 g) := by
      intro k hk
      have hk' : k < (inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).toFun ω₀ := by
        rw [hstay_cond.1]; exact (Finset.mem_Ico.mp hk).2
      exact lt_of_not_ge (AdaptedStop.hittingAfter_not_of_lt inst 0 _ _ _ _ _
        (Finset.mem_Ico.mp hk).1 hk')
    exact inst.mode_stay_contra_of_top hΛ hε hM hr0_lo hω₀.1.1
      (fun h => hω₀.1.2.1 (Or.inr h)) (g := g.1 + 1) (Nat.succ_pos g.1) hij hlam_top
      (inst.tauTilde_mono M G hr0_nn (Nat.le_succ g.1) ω₀)
      ((inst.tauTilde M G r0 (g.1 + 1)).le_bound ω₀) hdom hi_prev hi_cur
  -- Now every g ∈ staySet has all i < P.1 g finite
  push_neg at htop
  -- Build switched stops and step functions for staySet and drop1
  let isDrop1 : Fin G → Prop := fun g =>
    inst.g0_lev ε ≤ gstar ∧ g.1 + 1 = gstar + 1
  let aStop : Fin G → AdaptedStop inst.K (inst.Nmax M) := fun g =>
    inst.tauTilde M G r0 g.1
  let bStop : Fin G → AdaptedStop inst.K (inst.Nmax M) := fun g =>
    if g ∈ staySet ∨ isDrop1 g then inst.tauTilde M G r0 (g.1 + 1)
    else inst.tauTilde M G r0 g.1
  let ψ : Fin G → Step inst.K → ℝ := fun g z =>
    if g ∈ staySet then
      -∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < P.1 g),
        if inst.isUnorderedPair i (P.1 g) z then
          ((inst.lambdaPair i (P.1 g)).toReal / inst.η) * inst.stepDelta z i
        else 0
    else if isDrop1 g then
      -(inst.lambdaMin / inst.η) * inst.stepDelta z inst.arm0
    else 0
  have hab : ∀ g ω, (aStop g).toFun ω ≤ (bStop g).toFun ω := fun g ω => by
    dsimp only [aStop, bStop]
    split_ifs
    · exact inst.tauTilde_mono M G hr0_nn (Nat.le_succ g.1) ω
    · exact le_rfl
  have hb_le : ∀ g ω, (bStop g).toFun ω ≤ (inst.tauTilde M G r0 (g.1 + 1)).toFun ω := fun g ω => by
    dsimp only [bStop]
    split_ifs
    · exact le_rfl
    · exact inst.tauTilde_mono M G hr0_nn (Nat.le_succ g.1) ω
  have hψ_meas : ∀ g, Measurable (ψ g) := fun g => by
    dsimp only [ψ]
    by_cases h1 : g ∈ staySet
    · simp_rw [if_pos h1]
      refine (Finset.measurable_sum _ fun i _ => ?_).neg
      have hm_pair : MeasurableSet {z : Step inst.K | inst.isUnorderedPair i (P.1 g) z} :=
        (((measurableSet_singleton _).preimage (measurable_fst.comp measurable_fst)).inter
            ((measurableSet_singleton _).preimage (measurable_snd.comp measurable_fst))).union
          (((measurableSet_singleton _).preimage (measurable_fst.comp measurable_fst)).inter
            ((measurableSet_singleton _).preimage (measurable_snd.comp measurable_fst)))
      exact Measurable.ite hm_pair (measurable_const.mul (inst.measurable_stepDelta i)) measurable_const
    · simp_rw [if_neg h1]
      by_cases h2 : isDrop1 g
      · simp_rw [if_pos h2]; exact (inst.measurable_stepDelta inst.arm0).const_mul _
      · simp_rw [if_neg h2]; exact measurable_const
  have hψ_mgf : ∀ g θ, ∫⁻ z, ENNReal.ofReal (Real.exp (ψ g z)) ∂(inst.jumpStepKernel θ) ≤ 1 := by
    intro g θ; dsimp only [ψ]
    by_cases h1 : g ∈ staySet
    · simp_rw [if_pos h1]
      exact inst.jumpStep_stay_mgf_le_one (P.1 g) (htop g h1) θ
    · simp_rw [if_neg h1]
      by_cases h2 : isDrop1 g
      · simp_rw [if_pos h2]; exact inst.jumpStep_drop1_mgf_le_one hΛ θ
      · simp_rw [if_neg h2]; simp [lintegral_const]
  -- Combinatorial lower bound on staySet.card
  have hgstart_pos : 1 ≤ gstart := by dsimp only [gstart]; omega
  have hgstart_le : gstart ≤ G := by
    dsimp only [gstart]; have := inst.g0_lev_le_G_sub_two hε; omega
  have hNstay_ge : (G : ℝ) - (gstart : ℝ) - inst.eps1 ε * (G : ℝ) + 2 ≤ (staySet.card : ℝ) := by
    set gtSet := Finset.univ.filter (fun g : Fin G => gstart < g.1 + 1)
    set downSet := Finset.univ.filter fun g : Fin G =>
      gstart < g.1 + 1 ∧ P.1 g < P.1 ⟨g.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.2⟩
    set upSet := Finset.univ.filter fun g : Fin G =>
      gstart < g.1 + 1 ∧ P.1 ⟨g.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.2⟩ < P.1 g
    have hgt_card : gtSet.card = G - gstart := by
      have heq : gtSet.map ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico gstart G := by
        ext k
        simp only [Finset.mem_map, gtSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Finset.mem_Ico]
        constructor
        · rintro ⟨g, hg, rfl⟩; exact ⟨Nat.le_of_lt_succ hg, g.2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨k, h2⟩, Nat.lt_succ_of_le h1, rfl⟩
      rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, heq, Nat.card_Ico]
    have hgt_sub : gtSet ⊆ Bset ∪ downSet ∪ staySet := by
      intro g hg
      have hgt := (Finset.mem_filter.mp hg).2
      have hnot_eqG : gstar ≠ G := ne_of_lt hltG
      have hnot_le : ¬ (g.1 + 1 ≤ gstart) := not_le.mpr hgt
      have hj_eq : inst.levelLeader M G r0 ω₀ = P.1 := congrArg Prod.fst hω₀.2
      have hμ_eq : inst.assignMode ε M r0 hr0_nn ω₀ P.1 g = P.2 g := by
        have h1 := congrFun (congrArg Prod.snd hω₀.2) g
        dsimp only [assignProfile] at h1; rwa [hj_eq] at h1
      unfold assignMode at hμ_eq; dsimp only at hμ_eq
      rw [if_neg hnot_eqG, if_neg hnot_le] at hμ_eq
      by_cases hup : P.1 ⟨g.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.2⟩ < P.1 g
      · rw [if_pos hup] at hμ_eq
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hgt, by rw [← hμ_eq]; rfl⟩))
      · rw [if_neg hup] at hμ_eq
        by_cases hdn : P.1 g < P.1 ⟨g.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.2⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hgt, hdn⟩))
        · rw [if_neg hdn] at hμ_eq
          by_cases hst : P.2 g = .stay
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hgt, hst⟩)
          · have hbad_m : isBadMode (P.2 g) = true := by
              rw [← hμ_eq] at hst ⊢
              split_ifs at hst ⊢ <;> first | exact (hst rfl).elim | rfl
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hgt, hbad_m⟩))
    have hcard_nat : G - gstart ≤ Bset.card + downSet.card + staySet.card := by
      rw [← hgt_card]
      exact le_trans (Finset.card_le_card hgt_sub)
        (le_trans (Finset.card_union_le _ _) (add_le_add_right (Finset.card_union_le _ _) _))
    have hup_sub_B : upSet ⊆ Bset := by
      intro g hg
      obtain ⟨hgt, hup⟩ := (Finset.mem_filter.mp hg).2
      have hj_eq : inst.levelLeader M G r0 ω₀ = P.1 := congrArg Prod.fst hω₀.2
      have hμ_eq : inst.assignMode ε M r0 hr0_nn ω₀ P.1 g = P.2 g := by
        have h1 := congrFun (congrArg Prod.snd hω₀.2) g
        dsimp only [assignProfile] at h1; rwa [hj_eq] at h1
      unfold assignMode at hμ_eq; dsimp only at hμ_eq
      rw [if_neg (ne_of_lt hltG), if_neg (not_le.mpr hgt), if_pos hup] at hμ_eq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, hgt, by rw [← hμ_eq]; rfl⟩
    have hup_le_S0 : (upSet.card : ℝ) ≤ (inst.S0 ε : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hup_sub_B) hbad_lt.le
    have hB_le_S0 : (Bset.card : ℝ) ≤ (inst.S0 ε : ℝ) := by exact_mod_cast hbad_lt.le
    have hD_le := inst.down_switches_le P.1 hgstart_pos hgstart_le
    have hG_S0 : (((inst.K + 1) * inst.S0 ε + inst.K + 2 : ℕ) : ℝ) ≤ inst.eps1 ε * (G : ℝ) := by
      have h1 := inst.G_lev_ge_S0 hε
      have h2 := (div_le_iff₀ (inst.eps1_pos hε)).mp h1
      linarith
    have hcard_r : (G : ℝ) - (gstart : ℝ) ≤ (Bset.card : ℝ) + (downSet.card : ℝ) + (staySet.card : ℝ) := by
      have h1 : ((G - gstart : ℕ) : ℝ) ≤ (Bset.card : ℝ) + (downSet.card : ℝ) + (staySet.card : ℝ) := by
        exact_mod_cast hcard_nat
      rwa [Nat.cast_sub hgstart_le] at h1
    have hK_nn : (0 : ℝ) ≤ (inst.K : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
      linarith
    have hD_le2 : (downSet.card : ℝ) ≤ ((inst.K : ℝ) - 1) + ((inst.K : ℝ) - 1) * (inst.S0 ε : ℝ) :=
      le_trans hD_le (add_le_add_left (mul_le_mul_of_nonneg_left hup_le_S0 hK_nn) _)
    push_cast at hG_S0
    linarith [Nat.cast_nonneg (α := ℝ) (inst.S0 ε)]
  set L_B := (1 - 3 * inst.eps1 ε) * (inst.Lambda / inst.η) * r0
  have hbound := inst.jump_switched_prod_le_one aStop bStop hab
    (inst.level_subintervals_disjoint hr0_nn aStop bStop (fun _ _ => le_rfl) hb_le)
    ψ hψ_meas hψ_mgf L_B
  have hnegLB : -L_B = -(1 - 3 * inst.eps1 ε) * (inst.Lambda / inst.η) * r0 := by
    dsimp only [L_B]; ring
  rw [hnegLB] at hbound
  refine le_trans (measure_mono ?_) hbound
  intro ω ⟨hω_core, hω_prof⟩
  have hj_eq : inst.levelLeader M G r0 ω = P.1 := congrArg Prod.fst hω_prof
  set E0 := (inst.K : ℝ) * inst.delta0 ε * M + 2 * inst.B
  set Δl := r0 / (G : ℝ)
  have hterm_ge : ∀ g : Fin G,
      (if g ∈ staySet then
          (inst.Lambda / inst.η) * Δl - ((inst.K : ℝ) * inst.LambdaFin / inst.η) * (2 * E0)
        else if isDrop1 g then
          (inst.Lambda / inst.η) * inst.levelVal G r0 gstar
        else 0) ≤
        ∑ k ∈ Finset.Ico ((aStop g).toFun ω) ((bStop g).toFun ω), ψ g (ω (k + 1)) := by
    intro g
    by_cases hgS : g ∈ staySet
    · rw [if_pos hgS]
      have hg_gt : gstart < g.1 + 1 := (Finset.mem_filter.mp hgS).2.1
      have hmode_s : P.2 g = .stay := (Finset.mem_filter.mp hgS).2.2
      have hμ_eq : inst.assignMode ε M r0 hr0_nn ω P.1 g = .stay := by
        have h1 := congrFun (congrArg Prod.snd hω_prof) g
        dsimp only [assignProfile] at h1; rw [hj_eq] at h1; rw [h1, hmode_s]
      let gprev : Fin G := ⟨g.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.2⟩
      unfold assignMode at hμ_eq; dsimp only at hμ_eq
      rw [if_neg (ne_of_lt hltG), if_neg (not_le.mpr hg_gt)] at hμ_eq
      have hnot_up : ¬ (P.1 gprev < P.1 g) := fun h => by rw [if_pos h] at hμ_eq; cases hμ_eq
      have hnot_dn : ¬ (P.1 g < P.1 gprev) := fun h => by
        rw [if_neg hnot_up, if_pos h] at hμ_eq; cases hμ_eq
      have hj_same : P.1 gprev = P.1 g := le_antisymm (not_lt.mp hnot_dn) (not_lt.mp hnot_up)
      rw [if_neg hnot_up, if_neg hnot_dn] at hμ_eq
      have hstay_cond :
          (inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).toFun ω =
            (inst.tauTilde M G r0 (g.1 + 1)).toFun ω ∧
          inst.thetaMax2 (inst.trajTheta 0 ω ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω)) +
            2 * inst.delta0 ε * M <
            inst.trajTheta 0 ω ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω) (P.1 g) := by
        by_contra hno; rw [if_neg hno] at hμ_eq; split_ifs at hμ_eq
      have hstar_prev := inst.coreEvent_level_star hΛ hε hM hr0_lo hω_core gprev
      have hstar_cur := inst.coreEvent_level_star hΛ hε hM hr0_lo hω_core g
      have hgprev_val : gprev.1 + 1 = g.1 := by
        dsimp only [gprev]; have := inst.g0_lev_ge_two hε; omega
      have hj_gt0 : inst.arm0 < P.1 g := inst.gStarOf_gt_arm0_lt (by
        have : gstar + 1 ≤ gstart := le_max_right _ _; omega)
      have hdom : ∀ k ∈ Finset.Ico ((inst.tauTilde M G r0 g.1).toFun ω)
          ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω),
          inst.thetaMax2 (inst.trajTheta 0 ω k) + 2 * inst.delta0 ε * M <
            inst.trajTheta 0 ω k (P.1 g) := by
        intro k hk
        have hk' : k < (inst.nuTilde M (inst.delta0 ε) G hr0_nn (g.1 + 1) (P.1 g)).toFun ω := by
          rw [hstay_cond.1]; exact (Finset.mem_Ico.mp hk).2
        exact lt_of_not_ge (AdaptedStop.hittingAfter_not_of_lt inst 0 _ _ _ _ _
          (Finset.mem_Ico.mp hk).1 hk')
      have hprev_i : ∀ i : Fin inst.K, i < P.1 g →
          -inst.levelVal G r0 g.1 - E0 ≤ inst.trajTheta 0 ω ((inst.tauTilde M G r0 g.1).toFun ω) i := by
        intro i hi
        have h1 : -inst.levelVal G r0 (gprev.1 + 1) - E0 ≤
            inst.trajTheta 0 ω ((inst.tauTilde M G r0 (gprev.1 + 1)).toFun ω) i :=
          (hstar_prev.2.2.2.2.2.2.1 i (by rw [hj_eq, hj_same]; exact ne_of_lt hi)).1
        rwa [hgprev_val] at h1
      have hcur_i : ∀ i : Fin inst.K, i < P.1 g →
          inst.trajTheta 0 ω ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω) i ≤
            -inst.levelVal G r0 (g.1 + 1) := fun i hi =>
        (hstar_cur.2.2.2.2.2.2.1 i (by rw [hj_eq]; exact ne_of_lt hi)).2
      dsimp only [aStop, bStop, ψ]; simp_rw [if_pos (Or.inl hgS), if_pos hgS]
      exact inst.mode_stay_lower hΛ hε hM hr0_lo hω_core.1.1
        (fun h => hω_core.2.1 (Or.inr h)) (g := g.1 + 1) (Nat.succ_pos g.1) hj_gt0 (htop g hgS)
        (inst.tauTilde_mono M G hr0_nn (Nat.le_succ g.1) ω)
        ((inst.tauTilde M G r0 (g.1 + 1)).le_bound ω) hdom hprev_i hcur_i
    · rw [if_neg hgS]
      by_cases hdp : isDrop1 g
      · rw [if_pos hdp]
        rcases hdp with ⟨hg0_le_gs, hg_val⟩
        have hgs_pos : 0 < gstar := lt_of_lt_of_le (by have := inst.g0_lev_ge_two hε; omega) hg0_le_gs
        obtain ⟨ggs, hggs_val, hggs_arm⟩ := inst.gStarOf_pos_exists hgs_pos
        have hstar_prev := inst.coreEvent_level_star hΛ hε hM hr0_lo hω_core ggs
        have hstar_cur := inst.coreEvent_level_star hΛ hε hM hr0_lo hω_core g
        have hprev_arm0 : ((inst.K : ℝ) - 1) * inst.levelVal G r0 gstar ≤
            inst.trajTheta 0 ω ((inst.tauTilde M G r0 g.1).toFun ω) inst.arm0 := by
          have h1 : ((inst.K : ℝ) - 1) * inst.levelVal G r0 (ggs.1 + 1) ≤
              inst.trajTheta 0 ω ((inst.tauTilde M G r0 (ggs.1 + 1)).toFun ω)
                (inst.levelLeader M G r0 ω ggs) := hstar_prev.2.2.2.2.2.2.2.1
          have hg1_eq : g.1 = gstar := by omega
          rw [hggs_val, hj_eq, hggs_arm] at h1
          rwa [hg1_eq]
        have hcur_arm0 : inst.trajTheta 0 ω ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω) inst.arm0 ≤
            -inst.levelVal G r0 gstar := by
          have hj_gt0 : inst.arm0 < P.1 g := inst.gStarOf_gt_arm0_lt (by omega)
          have h1 := (hstar_cur.2.2.2.2.2.2.1 inst.arm0 (by rw [hj_eq]; exact ne_of_lt hj_gt0)).2
          have hle_val : inst.levelVal G r0 gstar ≤ inst.levelVal G r0 (g.1 + 1) := by
            unfold levelVal
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : gstar ≤ g.1 + 1)) hG_pos_r.le)
              hr0_pos.le
          linarith
        have hdp' : isDrop1 g := ⟨hg0_le_gs, hg_val⟩
        dsimp only [aStop, bStop, ψ]
        simp_rw [if_pos (Or.inr hdp'), if_neg hgS, if_pos hdp']
        rw [← Finset.mul_sum]
        have hle := inst.tauTilde_mono M G hr0_nn (Nat.le_succ g.1) ω
        have htel : ∑ k ∈ Finset.Ico ((inst.tauTilde M G r0 g.1).toFun ω)
            ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω), inst.stepDelta (ω (k + 1)) inst.arm0 =
            inst.trajTheta 0 ω ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω) inst.arm0 -
            inst.trajTheta 0 ω ((inst.tauTilde M G r0 g.1).toFun ω) inst.arm0 := by
          rw [inst.trajTheta_eq_sum, inst.trajTheta_eq_sum, Pi.zero_apply, zero_add, zero_add]
          have hsp := Finset.sum_range_add_sum_Ico
            (f := fun k => inst.stepDelta (ω (k + 1)) inst.arm0) hle
          linarith
        rw [htel]
        have hrew : -(inst.lambdaMin / inst.η) *
            (inst.trajTheta 0 ω ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω) inst.arm0 -
             inst.trajTheta 0 ω ((inst.tauTilde M G r0 g.1).toFun ω) inst.arm0) =
            (inst.lambdaMin / inst.η) *
            (inst.trajTheta 0 ω ((inst.tauTilde M G r0 g.1).toFun ω) inst.arm0 -
             inst.trajTheta 0 ω ((inst.tauTilde M G r0 (g.1 + 1)).toFun ω) inst.arm0) := by ring
        rw [hrew]
        have hlg_nn : 0 ≤ inst.levelVal G r0 gstar := by
          unfold levelVal; positivity
        exact inst.mode_drop1_lower hΛ hlg_nn hprev_arm0 hcur_arm0
      · rw [if_neg hdp]
        dsimp only [aStop, bStop]
        rw [if_neg (by tauto), Finset.Ico_self, Finset.sum_empty]
  have hsum_ge := Finset.sum_le_sum (s := Finset.univ) fun g _ => hterm_ge g
  have hdisj_sd : ∀ g : Fin G, g ∈ staySet → ¬ isDrop1 g := fun g hgS hdp => by
    have hgt := (Finset.mem_filter.mp hgS).2.1
    have : gstar + 1 ≤ gstart := le_max_right _ _
    have := hdp.2; omega
  have hsum_lhs : ∑ g : Fin G,
      (if g ∈ staySet then
          (inst.Lambda / inst.η) * Δl - ((inst.K : ℝ) * inst.LambdaFin / inst.η) * (2 * E0)
        else if isDrop1 g then
          (inst.Lambda / inst.η) * inst.levelVal G r0 gstar
        else 0) =
      (staySet.card : ℝ) *
        ((inst.Lambda / inst.η) * Δl - ((inst.K : ℝ) * inst.LambdaFin / inst.η) * (2 * E0)) +
      (if inst.g0_lev ε ≤ gstar then (inst.Lambda / inst.η) * inst.levelVal G r0 gstar else 0) := by
    have hsplit : ∀ g : Fin G,
        (if g ∈ staySet then
            (inst.Lambda / inst.η) * Δl - ((inst.K : ℝ) * inst.LambdaFin / inst.η) * (2 * E0)
          else if isDrop1 g then
            (inst.Lambda / inst.η) * inst.levelVal G r0 gstar
          else 0) =
        (if g ∈ staySet then
            (inst.Lambda / inst.η) * Δl - ((inst.K : ℝ) * inst.LambdaFin / inst.η) * (2 * E0)
          else 0) +
        (if isDrop1 g then (inst.Lambda / inst.η) * inst.levelVal G r0 gstar else 0) := by
      intro g
      by_cases h1 : g ∈ staySet
      · rw [if_pos h1, if_pos h1, if_neg (hdisj_sd g h1), add_zero]
      · rw [if_neg h1, if_neg h1, zero_add]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    congr 1
    · rw [Finset.sum_const, nsmul_eq_mul]
    · by_cases hge : inst.g0_lev ε ≤ gstar
      · rw [if_pos hge]
        let gd : Fin G := ⟨gstar, hltG⟩
        have hfilt : Finset.univ.filter (fun g : Fin G => isDrop1 g) = {gd} := by
          ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            isDrop1, gd, Fin.ext_iff]
          constructor
          · rintro ⟨_, h2⟩; omega
          · intro h; exact ⟨hge, by omega⟩
        rw [hfilt, Finset.sum_singleton]
      · rw [if_neg hge]
        have hfilt : Finset.univ.filter (fun g : Fin G => isDrop1 g) = ∅ := by
          ext g; simp [isDrop1, hge]
        rw [hfilt, Finset.sum_empty]
  rw [hsum_lhs] at hsum_ge
  -- Lower bound the RHS using property (5)
  have hp5a := (inst.props_1_to_5 hΛ hε hM hr0_lo).2.2.2.2.1
  have hstay_le_G : (staySet.card : ℝ) ≤ (G : ℝ) := by
    have h1 : staySet.card ≤ G := le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
    exact_mod_cast h1
  have herr_nn : 0 ≤ ((inst.K : ℝ) * inst.LambdaFin / inst.η) * (2 * E0) := by
    dsimp only [E0]
    have := inst.K_cast_pos; have := inst.LambdaFin_pos hΛ; have := inst.hη_pos
    have := inst.delta0_pos hΛ hε; have := inst.B_pos; have hM1 := le_trans (inst.m0_thresh_ge_one ε) hM
    positivity
  have herr_le : (staySet.card : ℝ) * (((inst.K : ℝ) * inst.LambdaFin / inst.η) * (2 * E0)) ≤
      inst.eps1 ε * (inst.Lambda / inst.η) * r0 := by
    calc (staySet.card : ℝ) * (((inst.K : ℝ) * inst.LambdaFin / inst.η) * (2 * E0))
        ≤ (G : ℝ) * (((inst.K : ℝ) * inst.LambdaFin / inst.η) * (2 * E0)) :=
          mul_le_mul_of_nonneg_right hstay_le_G herr_nn
      _ = (G : ℝ) * ((inst.K : ℝ) * inst.LambdaFin / inst.η) * (2 * E0) := by ring
      _ ≤ inst.eps1 ε * (inst.Lambda / inst.η) * r0 := hp5a
  have hLη_nn : 0 ≤ inst.Lambda / inst.η := div_nonneg (inst.Lambda_pos hΛ).le inst.hη_pos.le
  have hmain_ge : (1 - 2 * inst.eps1 ε) * (inst.Lambda / inst.η) * r0 ≤
      (staySet.card : ℝ) * ((inst.Lambda / inst.η) * Δl) +
      (if inst.g0_lev ε ≤ gstar then (inst.Lambda / inst.η) * inst.levelVal G r0 gstar else 0) := by
    by_cases hge : inst.g0_lev ε ≤ gstar
    · rw [if_pos hge]
      have hgstart_eq : gstart = gstar + 1 := max_eq_right (by omega)
      have hcast_gs : (gstart : ℝ) = (gstar : ℝ) + 1 := by rw [hgstart_eq]; push_cast; rfl
      have hsum_num : (1 - 2 * inst.eps1 ε) * (G : ℝ) ≤ (staySet.card : ℝ) + (gstar : ℝ) := by
        linarith [hNstay_ge, hcast_gs, mul_pos (inst.eps1_pos hε) hG_pos_r]
      have hdiv := div_le_div_of_nonneg_right hsum_num hG_pos_r.le
      have hsimp1 : (1 - 2 * inst.eps1 ε) * (G : ℝ) / (G : ℝ) = 1 - 2 * inst.eps1 ε := by
        field_simp [hG_pos_r.ne']
      rw [hsimp1] at hdiv
      have hmul := mul_le_mul_of_nonneg_left hdiv (mul_nonneg hLη_nn hr0_pos.le)
      have hrew : (inst.Lambda / inst.η) * r0 * (((staySet.card : ℝ) + (gstar : ℝ)) / (G : ℝ)) =
          (staySet.card : ℝ) * ((inst.Lambda / inst.η) * Δl) +
          (inst.Lambda / inst.η) * inst.levelVal G r0 gstar := by
        unfold levelVal; dsimp only [Δl]; ring
      linarith
    · rw [if_neg hge, add_zero]
      have hgstart_eq : gstart = inst.g0_lev ε := max_eq_left (by omega)
      have hg0_lt : (inst.g0_lev ε : ℝ) < inst.eps1 ε * (G : ℝ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (inst.eps1_pos hε).le hG_pos_r.le)
      have hN_ge : (1 - 2 * inst.eps1 ε) * (G : ℝ) ≤ (staySet.card : ℝ) := by
        rw [hgstart_eq] at hNstay_ge; linarith
      have hdiv := div_le_div_of_nonneg_right hN_ge hG_pos_r.le
      have hsimp1 : (1 - 2 * inst.eps1 ε) * (G : ℝ) / (G : ℝ) = 1 - 2 * inst.eps1 ε := by
        field_simp [hG_pos_r.ne']
      rw [hsimp1] at hdiv
      have hmul := mul_le_mul_of_nonneg_left hdiv (mul_nonneg hLη_nn hr0_pos.le)
      have hrew : (inst.Lambda / inst.η) * r0 * ((staySet.card : ℝ) / (G : ℝ)) =
          (staySet.card : ℝ) * ((inst.Lambda / inst.η) * Δl) := by
        dsimp only [Δl]; ring
      linarith
  have hcombine : L_B ≤
      (staySet.card : ℝ) *
        ((inst.Lambda / inst.η) * Δl - ((inst.K : ℝ) * inst.LambdaFin / inst.η) * (2 * E0)) +
      (if inst.g0_lev ε ≤ gstar then (inst.Lambda / inst.η) * inst.levelVal G r0 gstar else 0) := by
    dsimp only [L_B]
    have hexp : (staySet.card : ℝ) *
        ((inst.Lambda / inst.η) * Δl - ((inst.K : ℝ) * inst.LambdaFin / inst.η) * (2 * E0)) =
        (staySet.card : ℝ) * ((inst.Lambda / inst.η) * Δl) -
        (staySet.card : ℝ) * (((inst.K : ℝ) * inst.LambdaFin / inst.η) * (2 * E0)) := by ring
    linarith
  exact le_trans hcombine hsum_ge

-- Lemma 3.6: Core Shell-and-Subinterval Bound
theorem core_shell_subinterval_bound (hΛ : inst.LambdaENN ≠ ⊤) {ε m M r0 : ℝ}
    (hε : 0 < ε) (hm : 0 ≤ m) (hM : inst.m0_thresh ε ≤ M)
    (hr0_lo : M / (2 * (inst.K : ℝ)) ≤ r0) :
    inst.jumpMeasure 0 (inst.coreEvent ε m M r0) ≤
      ENNReal.ofReal ((((inst.K * (inst.K + 4)) ^ (inst.G_lev ε) : ℕ) : ℝ)) *
        (ENNReal.ofReal (Real.exp (-(1 - 3 * inst.eps1 ε) * (inst.Lambda / inst.η) * r0)) +
         ENNReal.ofReal (Real.exp (-(
           (inst.Lambda / (((inst.K : ℝ) - 1) * inst.η)) *
             ((((inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * inst.eps1 ε) * r0) + m / 2) -
           inst.eps1 ε * (inst.Lambda / inst.η) * r0)))) := by
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (inst.m0_thresh_ge_one ε) hM)
  have hr0_nn : 0 ≤ r0 := le_trans (by have := inst.K_cast_pos; positivity) hr0_lo
  have hcov : inst.coreEvent ε m M r0 ⊆
      ⋃ P : Profile inst.K (inst.G_lev ε),
        {ω ∈ inst.coreEvent ε m M r0 | inst.assignProfile ε M r0 hr0_nn ω = P} := by
    intro ω hω
    exact Set.mem_iUnion.mpr ⟨inst.assignProfile ε M r0 hr0_nn ω, hω, rfl⟩
  set t1 := ENNReal.ofReal (Real.exp (-(1 - 3 * inst.eps1 ε) * (inst.Lambda / inst.η) * r0))
  set t2 := ENNReal.ofReal (Real.exp (-(
    (inst.Lambda / (((inst.K : ℝ) - 1) * inst.η)) *
      ((((inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * inst.eps1 ε) * r0) + m / 2) -
    inst.eps1 ε * (inst.Lambda / inst.η) * r0)))
  have hprof_le : ∀ P : Profile inst.K (inst.G_lev ε),
      inst.jumpMeasure 0 {ω ∈ inst.coreEvent ε m M r0 | inst.assignProfile ε M r0 hr0_nn ω = P} ≤
        t1 + t2 := by
    intro P
    rcases eq_or_lt_of_le (inst.gStarOf_le P.1) with hC | hltG
    · exact le_trans (inst.profile_caseC_bound hΛ hε hm hM hr0_lo hr0_nn P hC) (le_add_self)
    · by_cases hA : inst.S0 ε ≤
        (Finset.univ.filter (fun g : Fin (inst.G_lev ε) =>
          max (inst.g0_lev ε) (inst.gStarOf P.1 + 1) < g.1 + 1 ∧ isBadMode (P.2 g) = true)).card
      · exact le_trans (inst.profile_caseA_bound hΛ hε hM hr0_lo hr0_nn P hltG hA) le_self_add
      · exact le_trans (inst.profile_caseB_bound hΛ hε hM hr0_lo hr0_nn P hltG (not_le.mp hA)) le_self_add
  calc inst.jumpMeasure 0 (inst.coreEvent ε m M r0)
      ≤ inst.jumpMeasure 0 (⋃ P : Profile inst.K (inst.G_lev ε),
          {ω ∈ inst.coreEvent ε m M r0 | inst.assignProfile ε M r0 hr0_nn ω = P}) :=
        measure_mono hcov
    _ ≤ ∑ P : Profile inst.K (inst.G_lev ε),
          inst.jumpMeasure 0 {ω ∈ inst.coreEvent ε m M r0 | inst.assignProfile ε M r0 hr0_nn ω = P} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _P : Profile inst.K (inst.G_lev ε), (t1 + t2) :=
        Finset.sum_le_sum fun P _ => hprof_le P
    _ = (Fintype.card (Profile inst.K (inst.G_lev ε)) : ℝ≥0∞) * (t1 + t2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ENNReal.ofReal ((((inst.K * (inst.K + 4)) ^ (inst.G_lev ε) : ℕ) : ℝ)) * (t1 + t2) := by
        rw [card_Profile (by have := inst.hK; omega : 1 ≤ inst.K), ENNReal.ofReal_natCast]

-- Section 3.4f: Geometric Shell Summation and Theorem 3.1

-- Helper: Dyadic/geometric covering of [a, b] by Q intervals [a (1+e)^q, a (1+e)^(q+1)]
private lemma geometric_interval_cover {a b e : ℝ} {Q : ℕ}
    (hQ : 1 ≤ Q) (hb : b ≤ a * (1 + e) ^ Q)
    {x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    ∃ q ∈ Finset.range Q, a * (1 + e) ^ q ≤ x ∧ x ≤ (1 + e) * (a * (1 + e) ^ q) := by
  let S := (Finset.range Q).filter (fun q => a * (1 + e) ^ q ≤ x)
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hQ, by simpa using hax⟩
  let q := S.max' ⟨0, h0S⟩
  have hq_mem : q ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hq_lt : q < Q := Finset.mem_range.mp (Finset.mem_filter.mp hq_mem).1
  have hq_le : a * (1 + e) ^ q ≤ x := (Finset.mem_filter.mp hq_mem).2
  refine ⟨q, Finset.mem_range.mpr hq_lt, hq_le, ?_⟩
  have hpow : (1 + e) * (a * (1 + e) ^ q) = a * (1 + e) ^ (q + 1) := by
    rw [pow_succ]; ring
  rw [hpow]
  by_cases hq1 : q + 1 < Q
  · by_contra hgt; push_neg at hgt
    have hmem1 : q + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq1, hgt.le⟩
    have hle1 := Finset.le_max' S (q + 1) hmem1
    omega
  · have heq : q + 1 = Q := by omega
    rw [heq]; exact le_trans hxb hb

-- Helper: Exponent lower bounds for Shell k = 0 and Shell k ≥ 1
private lemma shell0_exponents (hΛ : inst.LambdaENN ≠ ⊤) {ε m r0 : ℝ}
    (hε : 0 < ε) (hm : 0 ≤ m) (hr0 : (1 - inst.eps1 ε) * (m / (inst.K : ℝ)) ≤ r0) :
    m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε) ≤
      (1 - 3 * inst.eps1 ε) * (inst.Lambda / inst.η) * r0 ∧
    m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε) ≤
      (inst.Lambda / (((inst.K : ℝ) - 1) * inst.η)) *
        ((((inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * inst.eps1 ε) * r0) + m / 2) -
      inst.eps1 ε * (inst.Lambda / inst.η) * r0 := by
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  have hK_pos := inst.K_cast_pos
  have hK1_pos : (0 : ℝ) < (inst.K : ℝ) - 1 := by linarith
  have he := inst.eps1_pos hε
  have he20 : inst.eps1 ε ≤ 1 / (20 * (inst.K : ℝ) ^ 2) := inst.eps1_le_inv_20K2 ε
  have he180 : inst.eps1 ε ≤ 1 / 180 := inst.eps1_le_inv_180 ε
  have hL := inst.Lambda_pos hΛ
  have hη := inst.hη_pos
  have hLη : 0 < inst.Lambda / inst.η := div_pos hL hη
  -- First exponent
  have h1 : m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε) ≤
      (1 - 3 * inst.eps1 ε) * (inst.Lambda / inst.η) * r0 := by
    have h13 : 0 ≤ 1 - 3 * inst.eps1 ε := by linarith
    have hprod : 1 - 4 * inst.eps1 ε ≤ (1 - 3 * inst.eps1 ε) * (1 - inst.eps1 ε) := by nlinarith
    have h4ε : 4 * inst.eps1 ε * (inst.Lambda / ((inst.K : ℝ) * inst.η)) ≤ ε := by
      have hle_e := inst.eps1_le_eps_bound ε
      have hmax : inst.Lambda / ((inst.K : ℝ) * inst.η) ≤
          max 1 (inst.Lambda / ((inst.K : ℝ) * inst.η)) := le_max_right _ _
      have hm_pos : (0 : ℝ) < max 1 (inst.Lambda / ((inst.K : ℝ) * inst.η)) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hmul : 20 * inst.eps1 ε * max 1 (inst.Lambda / ((inst.K : ℝ) * inst.η)) ≤ ε := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 20 * max 1 (inst.Lambda / ((inst.K : ℝ) * inst.η)))).mp hle_e
        linarith
      have h4le : 4 * inst.eps1 ε * (inst.Lambda / ((inst.K : ℝ) * inst.η)) ≤
          20 * inst.eps1 ε * max 1 (inst.Lambda / ((inst.K : ℝ) * inst.η)) := by
        have h1' : 4 * inst.eps1 ε ≤ 20 * inst.eps1 ε := by linarith
        exact mul_le_mul h1' hmax (by positivity) (by positivity)
      linarith
    have hcoeff : inst.Lambda / ((inst.K : ℝ) * inst.η) - ε ≤
        (1 - 4 * inst.eps1 ε) * (inst.Lambda / ((inst.K : ℝ) * inst.η)) := by linarith
    calc m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε)
        ≤ m * ((1 - 4 * inst.eps1 ε) * (inst.Lambda / ((inst.K : ℝ) * inst.η))) :=
          mul_le_mul_of_nonneg_left hcoeff hm
      _ ≤ m * ((1 - 3 * inst.eps1 ε) * (1 - inst.eps1 ε) * (inst.Lambda / ((inst.K : ℝ) * inst.η))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hprod (by positivity)) hm
      _ = (1 - 3 * inst.eps1 ε) * (inst.Lambda / inst.η) * ((1 - inst.eps1 ε) * (m / (inst.K : ℝ))) := by
          ring
      _ ≤ (1 - 3 * inst.eps1 ε) * (inst.Lambda / inst.η) * r0 :=
          mul_le_mul_of_nonneg_left hr0 (mul_nonneg h13 hLη.le)
  -- Second exponent
  have h2 : m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε) ≤
      (inst.Lambda / (((inst.K : ℝ) - 1) * inst.η)) *
        ((((inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * inst.eps1 ε) * r0) + m / 2) -
      inst.eps1 ε * (inst.Lambda / inst.η) * r0 := by
    set α := ((inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * inst.eps1 ε) / ((inst.K : ℝ) - 1) -
      inst.eps1 ε
    have hrew : (inst.Lambda / (((inst.K : ℝ) - 1) * inst.η)) *
          ((((inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * inst.eps1 ε) * r0) + m / 2) -
        inst.eps1 ε * (inst.Lambda / inst.η) * r0 =
        (inst.Lambda / inst.η) * (α * r0 + m / (2 * ((inst.K : ℝ) - 1))) := by
      dsimp only [α]; field_simp [hK1_pos.ne', inst.hη_pos.ne']; ring
    rw [hrew]
    have hα_ge : (inst.K : ℝ) / (2 * ((inst.K : ℝ) - 1)) - (3 / 2) * inst.eps1 ε ≤ α := by
      dsimp only [α]
      have hdiv : ((inst.K : ℝ) - 2) / (2 * ((inst.K : ℝ) - 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hrew1 : ((inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * inst.eps1 ε) / ((inst.K : ℝ) - 1) =
          (inst.K : ℝ) / (2 * ((inst.K : ℝ) - 1)) -
          (((inst.K : ℝ) - 2) / (2 * ((inst.K : ℝ) - 1))) * inst.eps1 ε := by
        field_simp [hK1_pos.ne']
      rw [hrew1]
      have := mul_le_mul_of_nonneg_right hdiv he.le
      linarith
    have hα_pos : 0 < α := by
      have hhalf : (1 / 2 : ℝ) ≤ (inst.K : ℝ) / (2 * ((inst.K : ℝ) - 1)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      linarith
    have hα_prod : (inst.K : ℝ) / (2 * ((inst.K : ℝ) - 1)) - 3 * inst.eps1 ε ≤
        α * (1 - inst.eps1 ε) := by
      have hK34 : (inst.K : ℝ) / (2 * ((inst.K : ℝ) - 1)) ≤ 3 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h1 : ((inst.K : ℝ) / (2 * ((inst.K : ℝ) - 1)) - (3 / 2) * inst.eps1 ε) *
          (1 - inst.eps1 ε) ≤ α * (1 - inst.eps1 ε) :=
        mul_le_mul_of_nonneg_right hα_ge (by linarith)
      have h2' : (inst.K : ℝ) / (2 * ((inst.K : ℝ) - 1)) - 3 * inst.eps1 ε ≤
          ((inst.K : ℝ) / (2 * ((inst.K : ℝ) - 1)) - (3 / 2) * inst.eps1 ε) * (1 - inst.eps1 ε) := by
        nlinarith [he]
      linarith
    have h3e_lt : 3 * inst.eps1 ε / (inst.K : ℝ) ≤ 1 / ((inst.K : ℝ) * ((inst.K : ℝ) - 1)) := by
      have h1 : 3 * inst.eps1 ε * ((inst.K : ℝ) - 1) ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left he20 (by positivity : (0 : ℝ) ≤ 3 * ((inst.K : ℝ) - 1))
        have hle1 : 3 * ((inst.K : ℝ) - 1) * (1 / (20 * (inst.K : ℝ) ^ 2)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]; nlinarith
        linarith
      rw [div_le_div_iff₀ hK_pos (by positivity)]
      have h2 := mul_le_mul_of_nonneg_right h1 hK_pos.le
      linarith
    have hcomb : 1 / (inst.K : ℝ) ≤ α * (1 - inst.eps1 ε) / (inst.K : ℝ) + 1 / (2 * ((inst.K : ℝ) - 1)) := by
      have hdiv := div_le_div_of_nonneg_right hα_prod hK_pos.le
      have hident : ((inst.K : ℝ) / (2 * ((inst.K : ℝ) - 1)) - 3 * inst.eps1 ε) / (inst.K : ℝ) +
          1 / (2 * ((inst.K : ℝ) - 1)) =
          1 / ((inst.K : ℝ) - 1) - 3 * inst.eps1 ε / (inst.K : ℝ) := by
        field_simp [hK_pos.ne', hK1_pos.ne']; ring
      have hdiff : 1 / ((inst.K : ℝ) - 1) - 1 / (inst.K : ℝ) =
          1 / ((inst.K : ℝ) * ((inst.K : ℝ) - 1)) := by
        field_simp [hK_pos.ne', hK1_pos.ne']; ring
      linarith
    calc m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε)
        ≤ m * (inst.Lambda / ((inst.K : ℝ) * inst.η)) :=
          mul_le_mul_of_nonneg_left (by linarith) hm
      _ = (inst.Lambda / inst.η) * (m * (1 / (inst.K : ℝ))) := by ring
      _ ≤ (inst.Lambda / inst.η) *
            (m * (α * (1 - inst.eps1 ε) / (inst.K : ℝ) + 1 / (2 * ((inst.K : ℝ) - 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb hm) hLη.le
      _ = (inst.Lambda / inst.η) *
            (α * ((1 - inst.eps1 ε) * (m / (inst.K : ℝ))) + m / (2 * ((inst.K : ℝ) - 1))) := by ring
      _ ≤ (inst.Lambda / inst.η) * (α * r0 + m / (2 * ((inst.K : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add_right (mul_le_mul_of_nonneg_left hr0 hα_pos.le) _) hLη.le
  exact ⟨h1, h2⟩

private lemma shellk_exp1 (hΛ : inst.LambdaENN ≠ ⊤) {ε m z r0 : ℝ}
    (hε : 0 < ε) (hm : 0 ≤ m) (hz : 1 ≤ z)
    (hr0 : (1 - inst.eps1 ε) * (z * m / ((inst.K : ℝ) - 1)) ≤ r0) :
    (inst.Lambda / ((inst.K : ℝ) * inst.η)) * m +
        (inst.Lambda / (4 * (inst.K : ℝ) * inst.η)) * (z - 1) * m ≤
      (1 - 3 * inst.eps1 ε) * (inst.Lambda / inst.η) * r0 := by
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  have hK_pos := inst.K_cast_pos
  have hK1_pos : (0 : ℝ) < (inst.K : ℝ) - 1 := by linarith
  have he := inst.eps1_pos hε
  have he20 : inst.eps1 ε ≤ 1 / (20 * (inst.K : ℝ) ^ 2) := inst.eps1_le_inv_20K2 ε
  have he180 : inst.eps1 ε ≤ 1 / 180 := inst.eps1_le_inv_180 ε
  have hLη : 0 < inst.Lambda / inst.η := div_pos (inst.Lambda_pos hΛ) inst.hη_pos
  have h13 : 0 ≤ 1 - 3 * inst.eps1 ε := by linarith
  have hprod : 1 - 4 * inst.eps1 ε ≤ (1 - 3 * inst.eps1 ε) * (1 - inst.eps1 ε) := by nlinarith
  have hbase : 1 / (inst.K : ℝ) ≤ (1 - 4 * inst.eps1 ε) / ((inst.K : ℝ) - 1) := by
    rw [div_le_div_iff₀ hK_pos hK1_pos]
    have h4K : 4 * inst.eps1 ε * (inst.K : ℝ) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left he20 (by positivity : (0 : ℝ) ≤ 4 * (inst.K : ℝ))
      have hle1 : 4 * (inst.K : ℝ) * (1 / (20 * (inst.K : ℝ) ^ 2)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; nlinarith
      linarith
    linarith
  have hslope : 1 / (4 * (inst.K : ℝ)) ≤ (1 - 4 * inst.eps1 ε) / ((inst.K : ℝ) - 1) := by
    have : 1 / (4 * (inst.K : ℝ)) ≤ 1 / (inst.K : ℝ) :=
      one_div_le_one_div_of_le hK_pos (by linarith)
    linarith
  have hz_ineq : 1 / (inst.K : ℝ) + (z - 1) / (4 * (inst.K : ℝ)) ≤
      (1 - 4 * inst.eps1 ε) * z / ((inst.K : ℝ) - 1) := by
    have hdecomp : (1 - 4 * inst.eps1 ε) * z / ((inst.K : ℝ) - 1) =
        (1 - 4 * inst.eps1 ε) / ((inst.K : ℝ) - 1) +
        (z - 1) * ((1 - 4 * inst.eps1 ε) / ((inst.K : ℝ) - 1)) := by ring
    rw [hdecomp]
    have hmul := mul_le_mul_of_nonneg_left hslope (by linarith : 0 ≤ z - 1)
    have heq : (z - 1) / (4 * (inst.K : ℝ)) = (z - 1) * (1 / (4 * (inst.K : ℝ))) := by ring
    linarith
  calc (inst.Lambda / ((inst.K : ℝ) * inst.η)) * m +
        (inst.Lambda / (4 * (inst.K : ℝ) * inst.η)) * (z - 1) * m
      = (inst.Lambda / inst.η) * m * (1 / (inst.K : ℝ) + (z - 1) / (4 * (inst.K : ℝ))) := by ring
    _ ≤ (inst.Lambda / inst.η) * m * ((1 - 4 * inst.eps1 ε) * z / ((inst.K : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hz_ineq (mul_nonneg hLη.le hm)
    _ ≤ (inst.Lambda / inst.η) * m *
          (((1 - 3 * inst.eps1 ε) * (1 - inst.eps1 ε)) * z / ((inst.K : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprod (by linarith)) hK1_pos.le)
          (mul_nonneg hLη.le hm)
    _ = (1 - 3 * inst.eps1 ε) * (inst.Lambda / inst.η) *
          ((1 - inst.eps1 ε) * (z * m / ((inst.K : ℝ) - 1))) := by ring
    _ ≤ (1 - 3 * inst.eps1 ε) * (inst.Lambda / inst.η) * r0 :=
        mul_le_mul_of_nonneg_left hr0 (mul_nonneg h13 hLη.le)

private lemma shellk_exp2 (hΛ : inst.LambdaENN ≠ ⊤) {ε m z r0 : ℝ}
    (hε : 0 < ε) (hm : 0 ≤ m) (hz : 1 ≤ z)
    (hr0 : (1 - inst.eps1 ε) * (z * m / ((inst.K : ℝ) - 1)) ≤ r0) :
    (inst.Lambda / ((inst.K : ℝ) * inst.η)) * m +
        (inst.Lambda / (4 * (inst.K : ℝ) * inst.η)) * (z - 1) * m ≤
      (inst.Lambda / (((inst.K : ℝ) - 1) * inst.η)) *
        ((((inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * inst.eps1 ε) * r0) + m / 2) -
      inst.eps1 ε * (inst.Lambda / inst.η) * r0 := by
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  have hK_pos := inst.K_cast_pos
  have hK1_pos : (0 : ℝ) < (inst.K : ℝ) - 1 := by linarith
  have he := inst.eps1_pos hε
  have he20 : inst.eps1 ε ≤ 1 / (20 * (inst.K : ℝ) ^ 2) := inst.eps1_le_inv_20K2 ε
  have he180 : inst.eps1 ε ≤ 1 / 180 := inst.eps1_le_inv_180 ε
  have hLη : 0 < inst.Lambda / inst.η := div_pos (inst.Lambda_pos hΛ) inst.hη_pos
  set α := ((inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * inst.eps1 ε) / ((inst.K : ℝ) - 1) -
    inst.eps1 ε
  have hrew : (inst.Lambda / (((inst.K : ℝ) - 1) * inst.η)) *
        ((((inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * inst.eps1 ε) * r0) + m / 2) -
      inst.eps1 ε * (inst.Lambda / inst.η) * r0 =
      (inst.Lambda / inst.η) * (α * r0 + m / (2 * ((inst.K : ℝ) - 1))) := by
    dsimp only [α]; field_simp [hK1_pos.ne', inst.hη_pos.ne']; ring
  rw [hrew]
  have hα_ge : (inst.K : ℝ) / (2 * ((inst.K : ℝ) - 1)) - (3 / 2) * inst.eps1 ε ≤ α := by
    dsimp only [α]
    have hdiv : ((inst.K : ℝ) - 2) / (2 * ((inst.K : ℝ) - 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hrew1 : ((inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * inst.eps1 ε) / ((inst.K : ℝ) - 1) =
        (inst.K : ℝ) / (2 * ((inst.K : ℝ) - 1)) -
        (((inst.K : ℝ) - 2) / (2 * ((inst.K : ℝ) - 1))) * inst.eps1 ε := by
      field_simp [hK1_pos.ne']
    rw [hrew1]
    linarith [mul_le_mul_of_nonneg_right hdiv he.le]
  have hhalf : (1 / 2 : ℝ) ≤ (inst.K : ℝ) / (2 * ((inst.K : ℝ) - 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hα_pos : 0 < α := by linarith
  have hα_prod : (inst.K : ℝ) / (2 * ((inst.K : ℝ) - 1)) - 3 * inst.eps1 ε ≤
      α * (1 - inst.eps1 ε) := by
    have hK34 : (inst.K : ℝ) / (2 * ((inst.K : ℝ) - 1)) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h1' := mul_le_mul_of_nonneg_right hα_ge (by linarith : 0 ≤ 1 - inst.eps1 ε)
    nlinarith [he]
  have hslope : 1 / (4 * (inst.K : ℝ)) ≤ α * (1 - inst.eps1 ε) / ((inst.K : ℝ) - 1) := by
    have h1' : ((inst.K : ℝ) - 1) / (4 * (inst.K : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [le_div_iff₀ hK1_pos]
    have hrew1 : 1 / (4 * (inst.K : ℝ)) * ((inst.K : ℝ) - 1) =
        ((inst.K : ℝ) - 1) / (4 * (inst.K : ℝ)) := by ring
    linarith only [h1', hhalf, hα_prod, he180, hrew1]
  have hbase : 1 / (inst.K : ℝ) ≤
      α * (1 - inst.eps1 ε) / ((inst.K : ℝ) - 1) + 1 / (2 * ((inst.K : ℝ) - 1)) := by
    have hdiv : 1 / (inst.K : ℝ) ≤ 1 / ((inst.K : ℝ) - 1) :=
      one_div_le_one_div_of_le hK1_pos (by linarith)
    have hK_half : (inst.K : ℝ) / (2 * ((inst.K : ℝ) - 1)) =
        1 / 2 + 1 / (2 * ((inst.K : ℝ) - 1)) := by
      rw [show (1 / 2 : ℝ) = ((inst.K : ℝ) - 1) / (2 * ((inst.K : ℝ) - 1)) by
        field_simp [hK1_pos.ne'], ← add_div]; ring
    have h3e_le : 3 * inst.eps1 ε ≤ 1 / (2 * ((inst.K : ℝ) - 1)) := by
      have hmul := mul_le_mul_of_nonneg_left he20 (by positivity : (0 : ℝ) ≤ 6 * ((inst.K : ℝ) - 1))
      have hle1 : 6 * ((inst.K : ℝ) - 1) * (1 / (20 * (inst.K : ℝ) ^ 2)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; nlinarith
      rw [le_div_iff₀ (by positivity)]; linarith
    have h1' : (1 : ℝ) ≤ α * (1 - inst.eps1 ε) + 1 / 2 := by
      linarith only [hα_prod, hK_half, h3e_le]
    have hdiv2 := div_le_div_of_nonneg_right h1' hK1_pos.le
    have hrew2 : (α * (1 - inst.eps1 ε) + 1 / 2) / ((inst.K : ℝ) - 1) =
        α * (1 - inst.eps1 ε) / ((inst.K : ℝ) - 1) + 1 / (2 * ((inst.K : ℝ) - 1)) := by
      rw [add_div, div_div, mul_comm 2]
    linarith only [hdiv, hdiv2, hrew2]
  have hz_ineq : 1 / (inst.K : ℝ) + (z - 1) / (4 * (inst.K : ℝ)) ≤
      α * (1 - inst.eps1 ε) * z / ((inst.K : ℝ) - 1) + 1 / (2 * ((inst.K : ℝ) - 1)) := by
    have hdecomp : α * (1 - inst.eps1 ε) * z / ((inst.K : ℝ) - 1) =
        α * (1 - inst.eps1 ε) / ((inst.K : ℝ) - 1) +
        (z - 1) * (α * (1 - inst.eps1 ε) / ((inst.K : ℝ) - 1)) := by ring
    rw [hdecomp]
    have hmul := mul_le_mul_of_nonneg_left hslope (by linarith : 0 ≤ z - 1)
    have heq : (z - 1) / (4 * (inst.K : ℝ)) = (z - 1) * (1 / (4 * (inst.K : ℝ))) := by ring
    linarith only [hbase, hmul, heq]
  calc (inst.Lambda / ((inst.K : ℝ) * inst.η)) * m +
        (inst.Lambda / (4 * (inst.K : ℝ) * inst.η)) * (z - 1) * m
      = (inst.Lambda / inst.η) * m * (1 / (inst.K : ℝ) + (z - 1) / (4 * (inst.K : ℝ))) := by ring
    _ ≤ (inst.Lambda / inst.η) * m *
          (α * (1 - inst.eps1 ε) * z / ((inst.K : ℝ) - 1) + 1 / (2 * ((inst.K : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hz_ineq (mul_nonneg hLη.le hm)
    _ = (inst.Lambda / inst.η) *
          (α * ((1 - inst.eps1 ε) * (z * m / ((inst.K : ℝ) - 1))) + m / (2 * ((inst.K : ℝ) - 1))) := by
        ring
    _ ≤ (inst.Lambda / inst.η) * (α * r0 + m / (2 * ((inst.K : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_left hr0 hα_pos.le) _) hLη.le

-- Extracted shell-0, shell-(k+1), and bad-event bounds for Theorem 3.1
private def ruinShell (ε m : ℝ) (k : ℕ) : Set (ℕ → Step inst.K) :=
  let Mk : ℕ → ℝ := fun j => (1 + inst.eps1 ε) ^ j * m
  {ω | ω ∈ inst.jumpGoodTraj ∧ ∃ σ : ℕ, m ≤ inst.Dgap (inst.trajTheta 0 ω σ) ∧
    (∀ n < σ, inst.Dgap (inst.trajTheta 0 ω n) < m) ∧
    (∀ n ≤ σ, inst.thetaNormInf (inst.trajTheta 0 ω n) ≤ Mk k) ∧
    (if k = 0 then True else ∃ n ≤ σ, Mk (k - 1) ≤ inst.thetaNormInf (inst.trajTheta 0 ω n))}

private lemma shell0_measure_bound (hΛ : inst.LambdaENN ≠ ⊤) {ε m : ℝ} {Q0 : ℕ}
    (hε0 : 0 < ε) (hm_thresh : inst.m0_thresh ε ≤ m)
    (hQ0 : 1 ≤ Q0) (hQ0_pow : (inst.K : ℝ) / (1 - inst.eps1 ε) ≤ (1 + inst.eps1 ε) ^ Q0) :
    inst.jumpMeasure 0 (inst.ruinShell ε m 0 \ inst.badEvent m (inst.delta0 ε)) ≤
      ENNReal.ofReal (2 * (Q0 : ℝ) * (((inst.K * (inst.K + 4)) ^ (inst.G_lev ε) : ℕ) : ℝ) *
        Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε))) := by
  let ε₁ := inst.eps1 ε
  let δ₀ := inst.delta0 ε
  let G := inst.G_lev ε
  let Pcard : ℝ := (((inst.K * (inst.K + 4)) ^ G : ℕ) : ℝ)
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  have hK_pos := inst.K_cast_pos
  have he_pos : 0 < ε₁ := inst.eps1_pos hε0
  have he180 : ε₁ ≤ 1 / 180 := inst.eps1_le_inv_180 ε
  have hδ_pos : 0 < δ₀ := inst.delta0_pos hΛ hε0
  have hm_ge1 : 1 ≤ m := le_trans (inst.m0_thresh_ge_one ε) hm_thresh
  have hm_pos : 0 < m := by linarith
  have hm_nn : 0 ≤ m := hm_pos.le
  set rmin0 := (1 - ε₁) * (m / (inst.K : ℝ))
  have hrmin0_pos : 0 < rmin0 := mul_pos (by linarith) (div_pos hm_pos hK_pos)
  have hsub0 : inst.ruinShell ε m 0 \ inst.badEvent m δ₀ ⊆
      ⋃ q ∈ Finset.range Q0, inst.coreEvent ε m m (rmin0 * (1 + ε₁) ^ q) := by
    intro ω ⟨⟨hgood, σ, hDσ, hmin, hnorm0, _⟩, hnotB⟩
    have hnorm : ∀ n ≤ σ, inst.thetaNormInf (inst.trajTheta 0 ω n) ≤ m := by
      intro n hn; simpa [pow_zero, one_mul] using hnorm0 n hn
    obtain ⟨_, _, _, hR_lo, _⟩ :=
      inst.running_record_invariant hδ_pos hm_pos hgood.1 hnotB hDσ hnorm
    have hE0_le : (inst.K : ℝ) * δ₀ * m + 2 * inst.B ≤ ε₁ * (m / (inst.K : ℝ)) := by
      have h1 := inst.prop_E0_le_4K2 hΛ hε0 hm_thresh (r0 := m / (2 * (inst.K : ℝ))) le_rfl
      have hδ1 : δ₀ ≤ ε₁ / (1000 * (inst.K : ℝ) ^ 5 * (G : ℝ)) := min_le_left _ _
      have hG1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast inst.G_lev_pos hε0
      have hδ_le : 2 * (inst.K : ℝ) ^ 2 * δ₀ ≤ ε₁ := by
        have hmul := mul_le_mul_of_nonneg_left hδ1 (by positivity : (0 : ℝ) ≤ 2 * (inst.K : ℝ) ^ 2)
        have hK5 : (inst.K : ℝ) ^ 2 ≤ (inst.K : ℝ) ^ 5 := by
          have h1' : (1 : ℝ) ≤ (inst.K : ℝ) ^ 3 := one_le_pow₀ (by linarith)
          calc (inst.K : ℝ) ^ 2 = (inst.K : ℝ) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (inst.K : ℝ) ^ 2 * (inst.K : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h1' (sq_nonneg _)
            _ = (inst.K : ℝ) ^ 5 := by ring
        have h1000 : 2 * (inst.K : ℝ) ^ 2 ≤ 1000 * (inst.K : ℝ) ^ 5 * (G : ℝ) := by
          calc 2 * (inst.K : ℝ) ^ 2 ≤ (1000 * (G : ℝ)) * (inst.K : ℝ) ^ 5 :=
                mul_le_mul (by linarith) hK5 (sq_nonneg _) (by positivity)
            _ = 1000 * (inst.K : ℝ) ^ 5 * (G : ℝ) := by ring
        have hfrac : 2 * (inst.K : ℝ) ^ 2 * (ε₁ / (1000 * (inst.K : ℝ) ^ 5 * (G : ℝ))) ≤ ε₁ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          linarith [mul_le_mul_of_nonneg_right h1000 he_pos.le]
        linarith
      have h2 : 4 * (inst.K : ℝ) ^ 2 * δ₀ * (m / (2 * (inst.K : ℝ))) =
          (2 * (inst.K : ℝ) ^ 2 * δ₀) * (m / (inst.K : ℝ)) := by
        field_simp [hK_pos.ne']; ring
      have h3 := mul_le_mul_of_nonneg_right hδ_le (div_nonneg hm_nn hK_pos.le)
      linarith
    have hR_ge : rmin0 ≤ inst.runningRecord ω σ := by dsimp only [rmin0]; linarith
    have hR_le : inst.runningRecord ω σ ≤ m := inst.runningRecord_le_max_normInf ω hnorm
    have hm_le : m ≤ rmin0 * (1 + ε₁) ^ Q0 := by
      have hmul := mul_le_mul_of_nonneg_left hQ0_pow hrmin0_pos.le
      have hsimp : rmin0 * ((inst.K : ℝ) / (1 - ε₁)) = m := by
        dsimp only [rmin0]; field_simp [hK_pos.ne', (show 1 - ε₁ ≠ 0 by linarith)]
      linarith
    obtain ⟨q, hq, hlo, hhi⟩ := geometric_interval_cover hQ0 hm_le hR_ge hR_le
    exact Set.mem_biUnion hq ⟨hgood, hnotB, σ, hDσ, hmin, hnorm, hlo, hhi⟩
  refine le_trans (measure_mono hsub0) (le_trans (measure_biUnion_finset_le _ _) ?_)
  have hq_le : ∀ q ∈ Finset.range Q0,
      inst.jumpMeasure 0 (inst.coreEvent ε m m (rmin0 * (1 + ε₁) ^ q)) ≤
        ENNReal.ofReal (2 * Pcard *
          Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε))) := by
    intro q _
    set r0 := rmin0 * (1 + ε₁) ^ q
    have hr0_ge_min : rmin0 ≤ r0 := le_mul_of_one_le_right hrmin0_pos.le (one_le_pow₀ (by linarith))
    have hr0_lo : m / (2 * (inst.K : ℝ)) ≤ r0 := by
      have h1 : m / (2 * (inst.K : ℝ)) ≤ rmin0 := by
        dsimp only [rmin0]
        have := mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ 1 - ε₁) (div_nonneg hm_nn hK_pos.le)
        linarith [show 1 / 2 * (m / (inst.K : ℝ)) = m / (2 * (inst.K : ℝ)) by ring]
      exact le_trans h1 hr0_ge_min
    have hcore := inst.core_shell_subinterval_bound hΛ hε0 hm_nn hm_thresh hr0_lo
    obtain ⟨hexp1, hexp2⟩ := inst.shell0_exponents hΛ hε0 hm_nn hr0_ge_min
    refine le_trans hcore ?_
    have hsum_le :
        ENNReal.ofReal (Real.exp (-(1 - 3 * ε₁) * (inst.Lambda / inst.η) * r0)) +
        ENNReal.ofReal (Real.exp (-(
          (inst.Lambda / (((inst.K : ℝ) - 1) * inst.η)) *
            ((((inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * ε₁) * r0) + m / 2) -
          ε₁ * (inst.Lambda / inst.η) * r0))) ≤
        ENNReal.ofReal (2 * Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε))) := by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : Real.exp (-(1 - 3 * ε₁) * (inst.Lambda / inst.η) * r0) ≤
          Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε)) :=
        Real.exp_le_exp.mpr (by dsimp only [ε₁]; linarith [hexp1])
      have h2 : Real.exp (-(
            (inst.Lambda / (((inst.K : ℝ) - 1) * inst.η)) *
              ((((inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * ε₁) * r0) + m / 2) -
            ε₁ * (inst.Lambda / inst.η) * r0)) ≤
          Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε)) :=
        Real.exp_le_exp.mpr (by dsimp only [ε₁]; linarith [hexp2])
      linarith only [h1, h2]
    calc ENNReal.ofReal Pcard * _
        ≤ ENNReal.ofReal Pcard *
            ENNReal.ofReal (2 * Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε))) :=
          mul_le_mul_left' hsum_le _
      _ = ENNReal.ofReal (2 * Pcard *
            Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε))) := by
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; ring
  refine le_trans (Finset.sum_le_sum hq_le) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp only [Pcard, G]; ring))

private lemma shellk_subset_core (hΛ : inst.LambdaENN ≠ ⊤) {ε m : ℝ} {Q1 : ℕ}
    (hε0 : 0 < ε) (hm_thresh : inst.m0_thresh ε ≤ m)
    (hQ1 : 1 ≤ Q1)
    (hQ1_pow : ((inst.K : ℝ) - 1) * (1 + inst.eps1 ε) / (1 - inst.eps1 ε) ≤ (1 + inst.eps1 ε) ^ Q1)
    (k : ℕ) :
    let ε₁ := inst.eps1 ε
    let rmink := (1 - ε₁) * ((1 + ε₁) ^ k * m / ((inst.K : ℝ) - 1))
    inst.ruinShell ε m (k + 1) \ inst.badEvent ((1 + ε₁) ^ (k + 1) * m) (inst.delta0 ε) ⊆
      ⋃ q ∈ Finset.range Q1, inst.coreEvent ε m ((1 + ε₁) ^ (k + 1) * m) (rmink * (1 + ε₁) ^ q) := by
  let ε₁ := inst.eps1 ε
  let δ₀ := inst.delta0 ε
  let G := inst.G_lev ε
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  have hK_pos := inst.K_cast_pos
  have hK1_pos : (0 : ℝ) < (inst.K : ℝ) - 1 := by linarith
  have he_pos : 0 < ε₁ := inst.eps1_pos hε0
  have he180 : ε₁ ≤ 1 / 180 := inst.eps1_le_inv_180 ε
  have hδ_pos : 0 < δ₀ := inst.delta0_pos hΛ hε0
  have hm_ge1 : 1 ≤ m := le_trans (inst.m0_thresh_ge_one ε) hm_thresh
  have hm_pos : 0 < m := by linarith
  have hm_nn : 0 ≤ m := hm_pos.le
  set z := (1 + ε₁) ^ k
  have hz_ge1 : 1 ≤ z := one_le_pow₀ (by linarith)
  set Mk1 := (1 + ε₁) ^ (k + 1) * m
  have hMk1_eq : Mk1 = (1 + ε₁) * (z * m) := by dsimp only [Mk1, z]; rw [pow_succ]; ring
  have hMk1_thresh : inst.m0_thresh ε ≤ Mk1 :=
    le_trans hm_thresh (le_mul_of_one_le_left hm_nn (one_le_pow₀ (by linarith)))
  set rmink := (1 - ε₁) * (z * m / ((inst.K : ℝ) - 1))
  have hrmink_pos : 0 < rmink := mul_pos (by linarith) (div_pos (mul_pos (by linarith) hm_pos) hK1_pos)
  dsimp only
  intro ω ⟨⟨hgood, σ, hDσ, hmin, hnorm, hhit⟩, hnotB⟩
  have hhit' : ∃ n ≤ σ, z * m ≤ inst.thetaNormInf (inst.trajTheta 0 ω n) := by
    have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    rw [if_neg hne, Nat.add_sub_cancel] at hhit
    exact hhit
  obtain ⟨_, _, _, _, hR_sh⟩ :=
    inst.running_record_invariant hδ_pos
      (lt_of_lt_of_le hm_pos (le_mul_of_one_le_left hm_nn (one_le_pow₀ (by linarith))))
      hgood.1 hnotB hDσ hnorm
  have hR_lo := hR_sh (z * m) hhit'
  have hE0_le : (inst.K : ℝ) * δ₀ * Mk1 + 2 * inst.B ≤ ε₁ * (z * m / ((inst.K : ℝ) - 1)) := by
    have h1 := inst.prop_E0_le_4K2 hΛ hε0 hMk1_thresh (r0 := Mk1 / (2 * (inst.K : ℝ))) le_rfl
    have hδ1 : δ₀ ≤ ε₁ / (1000 * (inst.K : ℝ) ^ 5 * (G : ℝ)) := min_le_left _ _
    have hG1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast inst.G_lev_pos hε0
    have hcoef : 2 * (inst.K : ℝ) * ((inst.K : ℝ) - 1) * (1 + ε₁) * δ₀ ≤ ε₁ := by
      have hmul := mul_le_mul_of_nonneg_left hδ1
        (by positivity : (0 : ℝ) ≤ 2 * (inst.K : ℝ) * ((inst.K : ℝ) - 1) * (1 + ε₁))
      have hK2 : (inst.K : ℝ) * ((inst.K : ℝ) - 1) ≤ (inst.K : ℝ) ^ 2 := by nlinarith
      have hK5 : (inst.K : ℝ) ^ 2 ≤ (inst.K : ℝ) ^ 5 := by
        have h1' : (1 : ℝ) ≤ (inst.K : ℝ) ^ 3 := one_le_pow₀ (by linarith)
        calc (inst.K : ℝ) ^ 2 = (inst.K : ℝ) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (inst.K : ℝ) ^ 2 * (inst.K : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h1' (sq_nonneg _)
          _ = (inst.K : ℝ) ^ 5 := by ring
      have h1000 : 2 * (inst.K : ℝ) * ((inst.K : ℝ) - 1) * (1 + ε₁) ≤
          1000 * (inst.K : ℝ) ^ 5 * (G : ℝ) := by
        calc 2 * (inst.K : ℝ) * ((inst.K : ℝ) - 1) * (1 + ε₁)
            = (2 * (1 + ε₁)) * ((inst.K : ℝ) * ((inst.K : ℝ) - 1)) := by ring
          _ ≤ (1000 * (G : ℝ)) * (inst.K : ℝ) ^ 5 :=
              mul_le_mul (by linarith) (le_trans hK2 hK5) (by positivity) (by positivity)
          _ = 1000 * (inst.K : ℝ) ^ 5 * (G : ℝ) := by ring
      have hfrac : 2 * (inst.K : ℝ) * ((inst.K : ℝ) - 1) * (1 + ε₁) *
          (ε₁ / (1000 * (inst.K : ℝ) ^ 5 * (G : ℝ))) ≤ ε₁ := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        linarith [mul_le_mul_of_nonneg_right h1000 he_pos.le]
      linarith
    have hrew : 4 * (inst.K : ℝ) ^ 2 * δ₀ * (Mk1 / (2 * (inst.K : ℝ))) =
        (2 * (inst.K : ℝ) * ((inst.K : ℝ) - 1) * (1 + ε₁) * δ₀) *
          (z * m / ((inst.K : ℝ) - 1)) := by
      rw [hMk1_eq]; field_simp [hK_pos.ne', hK1_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_right hcoef
      (div_nonneg (mul_nonneg (by linarith only [hz_ge1] : 0 ≤ z) hm_nn) hK1_pos.le)
    dsimp only [δ₀] at h1 hrew hmul ⊢
    linarith only [h1, hrew, hmul]
  have hR_ge : rmink ≤ inst.runningRecord ω σ := by
    dsimp only [rmink]
    have hsub : (1 - ε₁) * (z * m / ((inst.K : ℝ) - 1)) =
        z * m / ((inst.K : ℝ) - 1) - ε₁ * (z * m / ((inst.K : ℝ) - 1)) := by ring
    linarith only [hsub, hR_lo, hE0_le]
  have hR_le : inst.runningRecord ω σ ≤ Mk1 := inst.runningRecord_le_max_normInf ω hnorm
  have hMk_le : Mk1 ≤ rmink * (1 + ε₁) ^ Q1 := by
    rw [hMk1_eq]
    have hmul := mul_le_mul_of_nonneg_left hQ1_pow hrmink_pos.le
    have hsimp : rmink * (((inst.K : ℝ) - 1) * (1 + ε₁) / (1 - ε₁)) = (1 + ε₁) * (z * m) := by
      dsimp only [rmink]; field_simp [hK1_pos.ne', (show 1 - ε₁ ≠ 0 by linarith)]
    linarith
  obtain ⟨q, hq, hlo, hhi⟩ := geometric_interval_cover hQ1 hMk_le hR_ge hR_le
  exact Set.mem_biUnion hq ⟨hgood, hnotB, σ, hDσ, hmin, hnorm, hlo, hhi⟩

private lemma shellk_measure_bound (hΛ : inst.LambdaENN ≠ ⊤) {ε m : ℝ} {Q1 : ℕ}
    (hε0 : 0 < ε) (hm_thresh : inst.m0_thresh ε ≤ m)
    (hQ1 : 1 ≤ Q1)
    (hQ1_pow : ((inst.K : ℝ) - 1) * (1 + inst.eps1 ε) / (1 - inst.eps1 ε) ≤ (1 + inst.eps1 ε) ^ Q1)
    (k : ℕ) :
    inst.jumpMeasure 0
        (inst.ruinShell ε m (k + 1) \ inst.badEvent ((1 + inst.eps1 ε) ^ (k + 1) * m) (inst.delta0 ε)) ≤
      ENNReal.ofReal (2 * (Q1 : ℝ) * (((inst.K * (inst.K + 4)) ^ (inst.G_lev ε) : ℕ) : ℝ) *
        Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε)) *
        (Real.exp (-(inst.Lambda * inst.eps1 ε / (4 * (inst.K : ℝ) * inst.η)))) ^ k) := by
  let ε₁ := inst.eps1 ε
  let G := inst.G_lev ε
  let Pcard : ℝ := (((inst.K * (inst.K + 4)) ^ G : ℕ) : ℝ)
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  have hK_pos := inst.K_cast_pos
  have hK1_pos : (0 : ℝ) < (inst.K : ℝ) - 1 := by linarith
  have he_pos : 0 < ε₁ := inst.eps1_pos hε0
  have he180 : ε₁ ≤ 1 / 180 := inst.eps1_le_inv_180 ε
  have hm_ge1 : 1 ≤ m := le_trans (inst.m0_thresh_ge_one ε) hm_thresh
  have hm_pos : 0 < m := by linarith
  have hm_nn : 0 ≤ m := hm_pos.le
  set z := (1 + ε₁) ^ k
  have hz_ge1 : 1 ≤ z := one_le_pow₀ (by linarith)
  set Mk1 := (1 + ε₁) ^ (k + 1) * m
  have hMk1_eq : Mk1 = (1 + ε₁) * (z * m) := by dsimp only [Mk1, z]; rw [pow_succ]; ring
  have hMk1_thresh : inst.m0_thresh ε ≤ Mk1 :=
    le_trans hm_thresh (le_mul_of_one_le_left hm_nn (one_le_pow₀ (by linarith)))
  set rmink := (1 - ε₁) * (z * m / ((inst.K : ℝ) - 1))
  have hrmink_pos : 0 < rmink := mul_pos (by linarith) (div_pos (mul_pos (by linarith) hm_pos) hK1_pos)
  have hsubk := inst.shellk_subset_core hΛ hε0 hm_thresh hQ1 hQ1_pow k
  refine le_trans (measure_mono hsubk) (le_trans (measure_biUnion_finset_le _ _) ?_)
  set r1 : ℝ := Real.exp (-(inst.Lambda * ε₁ / (4 * (inst.K : ℝ) * inst.η)))
  have hq_le : ∀ q ∈ Finset.range Q1,
      inst.jumpMeasure 0 (inst.coreEvent ε m Mk1 (rmink * (1 + ε₁) ^ q)) ≤
        ENNReal.ofReal (2 * Pcard *
          Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε)) * r1 ^ k) := by
    intro q _
    set r0 := rmink * (1 + ε₁) ^ q
    have hr0_ge_min : rmink ≤ r0 := le_mul_of_one_le_right hrmink_pos.le (one_le_pow₀ (by linarith))
    have hr0_lo : Mk1 / (2 * (inst.K : ℝ)) ≤ r0 := by
      have h1 : Mk1 / (2 * (inst.K : ℝ)) ≤ rmink := by
        rw [hMk1_eq]; dsimp only [rmink]
        have hfrac : (1 + ε₁) / (2 * (inst.K : ℝ)) ≤ (1 - ε₁) / ((inst.K : ℝ) - 1) := by
          rw [div_le_div_iff₀ (by positivity) hK1_pos]; nlinarith
        have hmul := mul_le_mul_of_nonneg_right hfrac (mul_nonneg (by linarith : 0 ≤ z) hm_nn)
        have hrew1 : (1 + ε₁) * (z * m) / (2 * (inst.K : ℝ)) =
            (1 + ε₁) / (2 * (inst.K : ℝ)) * (z * m) := by ring
        have hrew2 : (1 - ε₁) * (z * m / ((inst.K : ℝ) - 1)) =
            (1 - ε₁) / ((inst.K : ℝ) - 1) * (z * m) := by ring
        linarith
      exact le_trans h1 hr0_ge_min
    have hcore := inst.core_shell_subinterval_bound hΛ hε0 hm_nn hMk1_thresh hr0_lo
    have hexp1 := inst.shellk_exp1 hΛ hε0 hm_nn hz_ge1 hr0_ge_min
    have hexp2 := inst.shellk_exp2 hΛ hε0 hm_nn hz_ge1 hr0_ge_min
    have hbernoulli : 1 + (k : ℝ) * ε₁ ≤ z :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ε₁) k
    have hdec : (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε) * m +
          (k : ℝ) * (inst.Lambda * ε₁ / (4 * (inst.K : ℝ) * inst.η)) ≤
        (inst.Lambda / ((inst.K : ℝ) * inst.η)) * m +
          (inst.Lambda / (4 * (inst.K : ℝ) * inst.η)) * (z - 1) * m := by
      have h1 : (k : ℝ) * ε₁ ≤ (z - 1) * m := by
        calc (k : ℝ) * ε₁ ≤ z - 1 := by linarith
          _ = (z - 1) * 1 := (mul_one _).symm
          _ ≤ (z - 1) * m := mul_le_mul_of_nonneg_left hm_ge1 (by linarith)
      have hL := inst.Lambda_pos hΛ
      have hη := inst.hη_pos
      have h2 := mul_le_mul_of_nonneg_left h1
        (by positivity : 0 ≤ inst.Lambda / (4 * (inst.K : ℝ) * inst.η))
      have hrew : (inst.Lambda / (4 * (inst.K : ℝ) * inst.η)) * ((k : ℝ) * ε₁) =
          (k : ℝ) * (inst.Lambda * ε₁ / (4 * (inst.K : ℝ) * inst.η)) := by ring
      nlinarith [hε0, hm_nn]
    have hr1_pow : Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε)) * r1 ^ k =
        Real.exp (-((inst.Lambda / ((inst.K : ℝ) * inst.η) - ε) * m +
          (k : ℝ) * (inst.Lambda * ε₁ / (4 * (inst.K : ℝ) * inst.η)))) := by
      dsimp only [r1]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    refine le_trans hcore ?_
    have hsum_le :
        ENNReal.ofReal (Real.exp (-(1 - 3 * ε₁) * (inst.Lambda / inst.η) * r0)) +
        ENNReal.ofReal (Real.exp (-(
          (inst.Lambda / (((inst.K : ℝ) - 1) * inst.η)) *
            ((((inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * ε₁) * r0) + m / 2) -
          ε₁ * (inst.Lambda / inst.η) * r0))) ≤
        ENNReal.ofReal (2 * (Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε)) * r1 ^ k)) := by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, hr1_pow]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : Real.exp (-(1 - 3 * ε₁) * (inst.Lambda / inst.η) * r0) ≤
          Real.exp (-((inst.Lambda / ((inst.K : ℝ) * inst.η) - ε) * m +
            (k : ℝ) * (inst.Lambda * ε₁ / (4 * (inst.K : ℝ) * inst.η)))) :=
        Real.exp_le_exp.mpr (by dsimp only [ε₁]; linarith [hexp1, hdec])
      have h2 : Real.exp (-(
            (inst.Lambda / (((inst.K : ℝ) - 1) * inst.η)) *
              ((((inst.K : ℝ) / 2 - ((inst.K : ℝ) - 2) / 2 * ε₁) * r0) + m / 2) -
            ε₁ * (inst.Lambda / inst.η) * r0)) ≤
          Real.exp (-((inst.Lambda / ((inst.K : ℝ) * inst.η) - ε) * m +
            (k : ℝ) * (inst.Lambda * ε₁ / (4 * (inst.K : ℝ) * inst.η)))) :=
        Real.exp_le_exp.mpr (by dsimp only [ε₁]; linarith [hexp2, hdec])
      linarith only [h1, h2]
    calc ENNReal.ofReal Pcard * _
        ≤ ENNReal.ofReal Pcard *
            ENNReal.ofReal (2 * (Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε)) * r1 ^ k)) :=
          mul_le_mul_left' hsum_le _
      _ = ENNReal.ofReal (2 * Pcard *
            Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε)) * r1 ^ k) := by
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; ring
  refine le_trans (Finset.sum_le_sum hq_le) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  change ENNReal.ofReal ((Q1 : ℝ) * (2 * Pcard *
      Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε)) * r1 ^ k)) ≤
    ENNReal.ofReal (2 * (Q1 : ℝ) * Pcard *
      Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε)) * r1 ^ k)
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

private lemma badEvent_Mk_bound (hΛ : inst.LambdaENN ≠ ⊤) {ε m : ℝ}
    (hε0 : 0 < ε) (hm_thresh : inst.m0_thresh ε ≤ m)
    (hm_quad : 4 * inst.B * (inst.Lambda / ((inst.K : ℝ) * inst.η)) / (inst.delta0 ε) ^ 2 ≤ m)
    (k : ℕ) :
    inst.jumpMeasure 0 (inst.badEvent ((1 + inst.eps1 ε) ^ k * m) (inst.delta0 ε)) ≤
      ENNReal.ofReal ((1 / (1 - Real.exp (-inst.c0_psi))) *
        Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε)) *
        (Real.exp (-(10 * inst.Lambda * inst.eps1 ε / inst.η))) ^ k) +
      ENNReal.ofReal ((Nat.choose inst.K 2 : ℝ) *
        Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε)) *
        (Real.exp (-((inst.delta0 ε) ^ 2 * inst.eps1 ε / (2 * inst.B)))) ^ k) := by
  let ε₁ := inst.eps1 ε
  let δ₀ := inst.delta0 ε
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  have hK_pos := inst.K_cast_pos
  have he_pos : 0 < ε₁ := inst.eps1_pos hε0
  have hδ_pos : 0 < δ₀ := inst.delta0_pos hΛ hε0
  have hL_pos := inst.Lambda_pos hΛ
  have hη_pos := inst.hη_pos
  have hB_pos := inst.B_pos
  have hm_ge1 : 1 ≤ m := le_trans (inst.m0_thresh_ge_one ε) hm_thresh
  have hm_nn : 0 ≤ m := by linarith
  have hc0_pos : 0 < 1 - Real.exp (-inst.c0_psi) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr inst.c0_psi_pos)]
  have hMk_Mstar : inst.Mstar δ₀ ≤ (1 + ε₁) ^ k * m :=
    le_trans (inst.m0_thresh_ge_Mstar ε)
      (le_trans hm_thresh (le_mul_of_one_le_left hm_nn (one_le_pow₀ (by linarith))))
  have hbern : 1 + (k : ℝ) * ε₁ ≤ (1 + ε₁) ^ k :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ε₁) k
  refine le_trans (inst.inactive_pair_suppression hδ_pos hMk_Mstar) (add_le_add ?_ ?_)
  · refine ENNReal.ofReal_le_ofReal ?_
    have hr2_pow : Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε)) *
        (Real.exp (-(10 * inst.Lambda * ε₁ / inst.η))) ^ k =
        Real.exp (-(m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε) +
          (k : ℝ) * (10 * inst.Lambda * ε₁ / inst.η))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [mul_assoc, hr2_pow]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h1 : m + (k : ℝ) * ε₁ ≤ (1 + ε₁) ^ k * m := by
      have h1' : (1 + (k : ℝ) * ε₁) * m ≤ (1 + ε₁) ^ k * m :=
        mul_le_mul_of_nonneg_right hbern hm_nn
      have h2' : (k : ℝ) * ε₁ ≤ (k : ℝ) * ε₁ * m :=
        le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg k) he_pos.le) hm_ge1
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 10 * inst.Lambda / inst.η)
    have h10 : inst.Lambda / ((inst.K : ℝ) * inst.η) - ε ≤ 10 * inst.Lambda / inst.η := by
      have hdiv : inst.Lambda / ((inst.K : ℝ) * inst.η) ≤ inst.Lambda / inst.η :=
        div_le_div_of_nonneg_left hL_pos.le hη_pos (by nlinarith)
      have h10eq : 10 * inst.Lambda / inst.η = 10 * (inst.Lambda / inst.η) := by ring
      linarith [div_pos hL_pos hη_pos]
    have h3 := mul_le_mul_of_nonneg_left h10 hm_nn
    have hrew : 10 * inst.Lambda / inst.η * ((k : ℝ) * ε₁) =
        (k : ℝ) * (10 * inst.Lambda * ε₁ / inst.η) := by ring
    have hneg_eq : -10 * inst.Lambda / inst.η * ((1 + inst.eps1 ε) ^ k * m) =
        -(10 * inst.Lambda / inst.η * ((1 + inst.eps1 ε) ^ k * m)) := by ring
    dsimp only [ε₁] at h2 hrew ⊢
    linarith only [h2, h3, hrew, hneg_eq]
  · refine ENNReal.ofReal_le_ofReal ?_
    have hsq : 1 + (k : ℝ) * ε₁ ≤ ((1 + ε₁) ^ k) ^ 2 := by
      calc 1 + (k : ℝ) * ε₁ ≤ (1 + ε₁) ^ k := hbern
        _ ≤ (1 + ε₁) ^ k * (1 + ε₁) ^ k :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
        _ = ((1 + ε₁) ^ k) ^ 2 := (sq _).symm
    have hr3_pow : Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε)) *
        (Real.exp (-(δ₀ ^ 2 * ε₁ / (2 * inst.B)))) ^ k =
        Real.exp (-(m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε) +
          (k : ℝ) * (δ₀ ^ 2 * ε₁ / (2 * inst.B)))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [mul_assoc, hr3_pow]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
    have hbase_quad : m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε) ≤
        (δ₀ ^ 2 / (2 * inst.B)) * m ^ 2 := by
      have h1 : 4 * inst.B * (inst.Lambda / ((inst.K : ℝ) * inst.η)) ≤ m * δ₀ ^ 2 := by
        have := (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp hm_quad; linarith
      have h2 : 2 * (inst.Lambda / ((inst.K : ℝ) * inst.η)) ≤ (δ₀ ^ 2 / (2 * inst.B)) * m := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      have h3 : inst.Lambda / ((inst.K : ℝ) * inst.η) - ε ≤ (δ₀ ^ 2 / (2 * inst.B)) * m := by
        linarith [show 0 < inst.Lambda / ((inst.K : ℝ) * inst.η) by positivity]
      have h4 := mul_le_mul_of_nonneg_left h3 hm_nn
      linarith [show m * ((δ₀ ^ 2 / (2 * inst.B)) * m) = (δ₀ ^ 2 / (2 * inst.B)) * m ^ 2 by ring]
    have hMk2 : ((1 + ε₁) ^ k * m) ^ 2 = ((1 + ε₁) ^ k) ^ 2 * m ^ 2 := by ring
    have hstep1 : (1 + (k : ℝ) * ε₁) * m ^ 2 ≤ ((1 + ε₁) ^ k * m) ^ 2 := by
      rw [hMk2]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg m)
    have hstep2 : (k : ℝ) * ε₁ ≤ (k : ℝ) * ε₁ * m ^ 2 :=
      le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg k) he_pos.le) (one_le_pow₀ hm_ge1)
    have hstep3 := mul_le_mul_of_nonneg_left
      (by linarith : m ^ 2 + (k : ℝ) * ε₁ ≤ ((1 + ε₁) ^ k * m) ^ 2)
      (by positivity : 0 ≤ δ₀ ^ 2 / (2 * inst.B))
    have hrew : (δ₀ ^ 2 / (2 * inst.B)) * ((k : ℝ) * ε₁) =
        (k : ℝ) * (δ₀ ^ 2 * ε₁ / (2 * inst.B)) := by ring
    linarith

private lemma ennreal_tsum_eq_zero_add (f : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, f k) = f 0 + ∑' k : ℕ, f (k + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  apply le_antisymm
  · refine iSup_le fun n => ?_
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ']
      exact le_iSup_of_le n (by rw [add_comm])
  · refine iSup_le fun n => ?_
    exact le_iSup_of_le (n + 1) (by rw [Finset.sum_range_succ', add_comm])

private lemma ennreal_tsum_geom {A r : ℝ} (hA : 0 ≤ A) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, ENNReal.ofReal (A * r ^ k)) = ENNReal.ofReal (A / (1 - r)) := by
  have hsum := (summable_geometric_of_lt_one hr0 hr1).mul_left A
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hA (pow_nonneg hr0 k)) hsum,
      tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

-- Theorem 3.1: Infinite-Horizon Ruin Tail Bound
theorem infinite_horizon_ruin_bound (hΛ : inst.LambdaENN ≠ ⊤) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    ∃ C_R : ℝ, 1 ≤ C_R ∧ ∀ m : ℝ, 0 ≤ m →
      (inst.jumpMeasure 0 {ω | ∃ n : ℕ, m ≤ inst.Dgap (inst.trajTheta 0 ω n)}).toReal ≤
        C_R * Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε)) := by
  have _ := hε1
  let ε₁ := inst.eps1 ε
  let δ₀ := inst.delta0 ε
  let G := inst.G_lev ε
  let Pcard : ℝ := (((inst.K * (inst.K + 4)) ^ G : ℕ) : ℝ)
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  have hK_pos := inst.K_cast_pos
  have hK1_pos : (0 : ℝ) < (inst.K : ℝ) - 1 := by linarith
  have he_pos : 0 < ε₁ := inst.eps1_pos hε0
  have he180 : ε₁ ≤ 1 / 180 := inst.eps1_le_inv_180 ε
  have hδ_pos : 0 < δ₀ := inst.delta0_pos hΛ hε0
  have hL_pos := inst.Lambda_pos hΛ
  have hη_pos := inst.hη_pos
  have hB_pos := inst.B_pos
  have h1m_pos : 0 < 1 - ε₁ := by linarith
  have hlog1_pos : 0 < Real.log (1 + ε₁) := Real.log_pos (by linarith)
  set Q0 : ℕ := Nat.ceil (Real.log ((inst.K : ℝ) / (1 - ε₁)) / Real.log (1 + ε₁)) + 1
  set Q1 : ℕ := Nat.ceil (Real.log (((inst.K : ℝ) - 1) * (1 + ε₁) / (1 - ε₁)) / Real.log (1 + ε₁)) + 1
  have hQ0_pow : (inst.K : ℝ) / (1 - ε₁) ≤ (1 + ε₁) ^ Q0 := by
    have hrat_pos : 0 < (inst.K : ℝ) / (1 - ε₁) := div_pos hK_pos h1m_pos
    have hle : Real.log ((inst.K : ℝ) / (1 - ε₁)) ≤ (Q0 : ℝ) * Real.log (1 + ε₁) := by
      have h1 : Real.log ((inst.K : ℝ) / (1 - ε₁)) / Real.log (1 + ε₁) ≤ (Q0 : ℝ) := by
        have hc := Nat.le_ceil (Real.log ((inst.K : ℝ) / (1 - ε₁)) / Real.log (1 + ε₁))
        have hq : (Nat.ceil (Real.log ((inst.K : ℝ) / (1 - ε₁)) / Real.log (1 + ε₁)) : ℝ) ≤ (Q0 : ℝ) := by
          dsimp only [Q0]; push_cast; linarith
        exact le_trans hc hq
      exact (div_le_iff₀ hlog1_pos).mp h1
    rw [← Real.exp_log hrat_pos, ← Real.exp_log (pow_pos (by linarith : 0 < 1 + ε₁) Q0), Real.log_pow]
    exact Real.exp_le_exp.mpr hle
  have hQ1_pow : ((inst.K : ℝ) - 1) * (1 + ε₁) / (1 - ε₁) ≤ (1 + ε₁) ^ Q1 := by
    have hrat_pos : 0 < ((inst.K : ℝ) - 1) * (1 + ε₁) / (1 - ε₁) :=
      div_pos (mul_pos hK1_pos (by linarith)) h1m_pos
    have hle : Real.log (((inst.K : ℝ) - 1) * (1 + ε₁) / (1 - ε₁)) ≤ (Q1 : ℝ) * Real.log (1 + ε₁) := by
      have h1 : Real.log (((inst.K : ℝ) - 1) * (1 + ε₁) / (1 - ε₁)) / Real.log (1 + ε₁) ≤ (Q1 : ℝ) := by
        have hc := Nat.le_ceil (Real.log (((inst.K : ℝ) - 1) * (1 + ε₁) / (1 - ε₁)) / Real.log (1 + ε₁))
        have hq : (Nat.ceil (Real.log (((inst.K : ℝ) - 1) * (1 + ε₁) / (1 - ε₁)) / Real.log (1 + ε₁)) : ℝ) ≤ (Q1 : ℝ) := by
          dsimp only [Q1]; push_cast; linarith
        exact le_trans hc hq
      exact (div_le_iff₀ hlog1_pos).mp h1
    rw [← Real.exp_log hrat_pos, ← Real.exp_log (pow_pos (by linarith : 0 < 1 + ε₁) Q1), Real.log_pow]
    exact Real.exp_le_exp.mpr hle
  set m0_eff : ℝ :=
    max (inst.m0_thresh ε) (4 * inst.B * (inst.Lambda / ((inst.K : ℝ) * inst.η)) / δ₀ ^ 2)
  set r1 : ℝ := Real.exp (-(inst.Lambda * ε₁ / (4 * (inst.K : ℝ) * inst.η)))
  set r2 : ℝ := Real.exp (-(10 * inst.Lambda * ε₁ / inst.η))
  set r3 : ℝ := Real.exp (-(δ₀ ^ 2 * ε₁ / (2 * inst.B)))
  have hr1_lt : r1 < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hr2_lt : r2 < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hr3_lt : r3 < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hr1_nn : 0 ≤ r1 := (Real.exp_pos _).le
  have hr2_nn : 0 ≤ r2 := (Real.exp_pos _).le
  have hr3_nn : 0 ≤ r3 := (Real.exp_pos _).le
  have hc0_pos : 0 < 1 - Real.exp (-inst.c0_psi) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr inst.c0_psi_pos)]
  set C_ser : ℝ :=
    2 * (Q0 : ℝ) * Pcard +
    2 * (Q1 : ℝ) * Pcard / (1 - r1) +
    (1 / (1 - Real.exp (-inst.c0_psi))) / (1 - r2) +
    (Nat.choose inst.K 2 : ℝ) / (1 - r3)
  set C_R : ℝ := max 1 (max (Real.exp (m0_eff * (inst.Lambda / ((inst.K : ℝ) * inst.η)))) C_ser)
  refine ⟨C_R, le_max_left _ _, fun m hm => ?_⟩
  set ruinSet := {ω : ℕ → Step inst.K | ∃ n : ℕ, m ≤ inst.Dgap (inst.trajTheta 0 ω n)}
  by_cases hm_lt : m < m0_eff
  · have hprob1 : (inst.jumpMeasure 0 ruinSet).toReal ≤ 1 := by
      have hle : inst.jumpMeasure 0 ruinSet ≤ 1 := by
        calc inst.jumpMeasure 0 ruinSet ≤ inst.jumpMeasure 0 Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
    have hexp_ge : 1 ≤ Real.exp (m0_eff * (inst.Lambda / ((inst.K : ℝ) * inst.η))) *
        Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have h1 : m * (inst.Lambda / ((inst.K : ℝ) * inst.η)) ≤
          m0_eff * (inst.Lambda / ((inst.K : ℝ) * inst.η)) :=
        mul_le_mul_of_nonneg_right hm_lt.le (by positivity)
      nlinarith
    have hCR_ge : Real.exp (m0_eff * (inst.Lambda / ((inst.K : ℝ) * inst.η))) ≤ C_R :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    calc (inst.jumpMeasure 0 ruinSet).toReal ≤ 1 := hprob1
      _ ≤ Real.exp (m0_eff * (inst.Lambda / ((inst.K : ℝ) * inst.η))) *
            Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε)) := hexp_ge
      _ ≤ C_R * Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε)) :=
          mul_le_mul_of_nonneg_right hCR_ge (Real.exp_pos _).le
  · push_neg at hm_lt
    have hm_thresh : inst.m0_thresh ε ≤ m := le_trans (le_max_left _ _) hm_lt
    have hm_quad : 4 * inst.B * (inst.Lambda / ((inst.K : ℝ) * inst.η)) / δ₀ ^ 2 ≤ m :=
      le_trans (le_max_right _ _) hm_lt
    have hm_ge1 : 1 ≤ m := le_trans (inst.m0_thresh_ge_one ε) hm_thresh
    let Mk : ℕ → ℝ := fun k => (1 + ε₁) ^ k * m
    have hcov_ruin : ruinSet ⊆ (inst.jumpGoodTraj)ᶜ ∪ ⋃ k : ℕ, inst.ruinShell ε m k := by
      intro ω hω
      by_cases hgood : ω ∈ inst.jumpGoodTraj
      · right
        open Classical in
        let σ := Nat.find hω
        have hDσ : m ≤ inst.Dgap (inst.trajTheta 0 ω σ) := Nat.find_spec hω
        have hmin : ∀ n < σ, inst.Dgap (inst.trajTheta 0 ω n) < m := fun n hn =>
          not_le.mp (Nat.find_min hω hn)
        let maxN := (Finset.range (σ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos σ)⟩
          (fun n => inst.thetaNormInf (inst.trajTheta 0 ω n))
        have hmax_ge : ∀ n ≤ σ, inst.thetaNormInf (inst.trajTheta 0 ω n) ≤ maxN := fun n hn =>
          Finset.le_sup' (f := fun n => inst.thetaNormInf (inst.trajTheta 0 ω n))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
        obtain ⟨n0, hn0_mem, hn0_eq⟩ := Finset.exists_mem_eq_sup'
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos σ)⟩
          (fun n => inst.thetaNormInf (inst.trajTheta 0 ω n))
        have hn0_le : n0 ≤ σ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn0_mem)
        have hex_k : ∃ k : ℕ, maxN ≤ Mk k := by
          have hlim : Tendsto (fun k : ℕ => (1 + ε₁) ^ k * m) atTop atTop :=
            Tendsto.atTop_mul_const (by linarith) (tendsto_pow_atTop_atTop_of_one_lt (by linarith))
          exact (hlim.eventually (eventually_ge_atTop maxN)).exists
        open Classical in
        let k := Nat.find hex_k
        have hk_le : maxN ≤ Mk k := Nat.find_spec hex_k
        refine Set.mem_iUnion.mpr ⟨k, hgood, σ, hDσ, hmin,
          fun n hn => le_trans (hmax_ge n hn) hk_le, ?_⟩
        by_cases hk0 : k = 0
        · rw [if_pos hk0]; trivial
        · rw [if_neg hk0]
          have hprev : Mk (k - 1) < maxN :=
            not_le.mp (Nat.find_min hex_k (by omega : k - 1 < k))
          exact ⟨n0, hn0_le, by linarith⟩
      · exact Or.inl hgood
    have hgood_null : inst.jumpMeasure 0 (inst.jumpGoodTraj)ᶜ = 0 := by
      simpa [ae_iff] using inst.jump_ae_goodTraj
    set exp_m := Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε))
    have hsum_ruin : inst.jumpMeasure 0 ruinSet ≤ ENNReal.ofReal (C_ser * exp_m) := by
      have h1 : inst.jumpMeasure 0 ruinSet ≤ ∑' k : ℕ, inst.jumpMeasure 0 (inst.ruinShell ε m k) := by
        calc inst.jumpMeasure 0 ruinSet
            ≤ inst.jumpMeasure 0 ((inst.jumpGoodTraj)ᶜ ∪ ⋃ k : ℕ, inst.ruinShell ε m k) :=
              measure_mono hcov_ruin
          _ ≤ inst.jumpMeasure 0 (inst.jumpGoodTraj)ᶜ +
                inst.jumpMeasure 0 (⋃ k : ℕ, inst.ruinShell ε m k) := measure_union_le _ _
          _ = inst.jumpMeasure 0 (⋃ k : ℕ, inst.ruinShell ε m k) := by rw [hgood_null, zero_add]
          _ ≤ ∑' k : ℕ, inst.jumpMeasure 0 (inst.ruinShell ε m k) := measure_iUnion_le _
      have htsum_split : (∑' k : ℕ, inst.jumpMeasure 0 (inst.ruinShell ε m k)) ≤
          (∑' k : ℕ, inst.jumpMeasure 0 (inst.ruinShell ε m k \ inst.badEvent (Mk k) δ₀)) +
          (∑' k : ℕ, inst.jumpMeasure 0 (inst.badEvent (Mk k) δ₀)) := by
        rw [← ENNReal.tsum_add]
        exact ENNReal.tsum_le_tsum fun k =>
          le_trans (measure_mono fun ω hω => by
            by_cases hb : ω ∈ inst.badEvent (Mk k) δ₀
            · exact Or.inr hb
            · exact Or.inl ⟨hω, hb⟩) (measure_union_le _ _)
      have hpart1 : (∑' k : ℕ, inst.jumpMeasure 0 (inst.ruinShell ε m k \ inst.badEvent (Mk k) δ₀)) ≤
          ENNReal.ofReal (2 * (Q0 : ℝ) * Pcard * exp_m) +
          ENNReal.ofReal (2 * (Q1 : ℝ) * Pcard * exp_m / (1 - r1)) := by
        rw [ennreal_tsum_eq_zero_add]
        refine add_le_add ?_ ?_
        · have hMk0 : Mk 0 = m := by dsimp only [Mk]; simp
          rw [hMk0]
          exact inst.shell0_measure_bound hΛ hε0 hm_thresh (by omega) hQ0_pow
        · have hsk : ∀ k : ℕ,
              inst.jumpMeasure 0 (inst.ruinShell ε m (k + 1) \ inst.badEvent (Mk (k + 1)) δ₀) ≤
                ENNReal.ofReal (2 * (Q1 : ℝ) * Pcard * exp_m * r1 ^ k) := fun k => by
            dsimp only [Mk, Pcard, G, exp_m, r1, ε₁, δ₀]
            exact inst.shellk_measure_bound hΛ hε0 hm_thresh (by omega) hQ1_pow k
          calc (∑' k : ℕ, inst.jumpMeasure 0
                  (inst.ruinShell ε m (k + 1) \ inst.badEvent (Mk (k + 1)) δ₀))
              ≤ ∑' k : ℕ, ENNReal.ofReal (2 * (Q1 : ℝ) * Pcard * exp_m * r1 ^ k) :=
                ENNReal.tsum_le_tsum hsk
            _ = ENNReal.ofReal (2 * (Q1 : ℝ) * Pcard * exp_m / (1 - r1)) :=
                ennreal_tsum_geom (by positivity) hr1_nn hr1_lt
      have hpart2 : (∑' k : ℕ, inst.jumpMeasure 0 (inst.badEvent (Mk k) δ₀)) ≤
          ENNReal.ofReal ((1 / (1 - Real.exp (-inst.c0_psi))) * exp_m / (1 - r2)) +
          ENNReal.ofReal ((Nat.choose inst.K 2 : ℝ) * exp_m / (1 - r3)) := by
        have hbk : ∀ k : ℕ,
            inst.jumpMeasure 0 (inst.badEvent (Mk k) δ₀) ≤
              ENNReal.ofReal ((1 / (1 - Real.exp (-inst.c0_psi))) * exp_m * r2 ^ k) +
              ENNReal.ofReal ((Nat.choose inst.K 2 : ℝ) * exp_m * r3 ^ k) := fun k => by
          dsimp only [Mk, exp_m, r2, r3, ε₁, δ₀]
          exact inst.badEvent_Mk_bound hΛ hε0 hm_thresh hm_quad k
        calc (∑' k : ℕ, inst.jumpMeasure 0 (inst.badEvent (Mk k) δ₀))
            ≤ ∑' k : ℕ, (ENNReal.ofReal ((1 / (1 - Real.exp (-inst.c0_psi))) * exp_m * r2 ^ k) +
                ENNReal.ofReal ((Nat.choose inst.K 2 : ℝ) * exp_m * r3 ^ k)) :=
              ENNReal.tsum_le_tsum hbk
          _ = (∑' k : ℕ, ENNReal.ofReal ((1 / (1 - Real.exp (-inst.c0_psi))) * exp_m * r2 ^ k)) +
              (∑' k : ℕ, ENNReal.ofReal ((Nat.choose inst.K 2 : ℝ) * exp_m * r3 ^ k)) :=
              ENNReal.tsum_add
          _ = _ := by
              rw [ennreal_tsum_geom (by positivity) hr2_nn hr2_lt,
                  ennreal_tsum_geom (by positivity) hr3_nn hr3_lt]
      refine le_trans h1 (le_trans htsum_split (le_trans (add_le_add hpart1 hpart2) ?_))
      have h1mr1 : 0 < 1 - r1 := by linarith
      have h1mr2 : 0 < 1 - r2 := by linarith
      have h1mr3 : 0 < 1 - r3 := by linarith
      have hexpm_nn : 0 ≤ exp_m := (Real.exp_pos _).le
      have hP_nn : 0 ≤ Pcard := Nat.cast_nonneg _
      have ha1 : 0 ≤ 2 * (Q0 : ℝ) * Pcard * exp_m := by positivity
      have ha2 : 0 ≤ 2 * (Q1 : ℝ) * Pcard * exp_m / (1 - r1) := by positivity
      have ha3 : 0 ≤ (1 / (1 - Real.exp (-inst.c0_psi))) * exp_m / (1 - r2) := by positivity
      have ha4 : 0 ≤ (Nat.choose inst.K 2 : ℝ) * exp_m / (1 - r3) := by positivity
      rw [← ENNReal.ofReal_add ha1 ha2, ← ENNReal.ofReal_add ha3 ha4,
          ← ENNReal.ofReal_add (add_nonneg ha1 ha2) (add_nonneg ha3 ha4)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp only [C_ser]; ring))
    have hCR_ge : C_ser ≤ C_R := le_trans (le_max_right _ _) (le_max_right _ _)
    have hCser_nn : 0 ≤ C_ser := by
      dsimp only [C_ser]
      have : 0 < 1 - r1 := by linarith
      have : 0 < 1 - r2 := by linarith
      have : 0 < 1 - r3 := by linarith
      positivity
    calc (inst.jumpMeasure 0 ruinSet).toReal
        ≤ C_ser * exp_m := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCser_nn (Real.exp_pos _).le) hsum_ruin
      _ ≤ C_R * exp_m := mul_le_mul_of_nonneg_right hCR_ge (Real.exp_pos _).le

-- Corollary 3.7: Upper Regret Exponent
theorem upper_regret_exponent (hΛ : inst.LambdaENN ≠ ⊤)
    (hη : inst.Lambda / (inst.K : ℝ) < inst.η) :
    ∀ ε > 0, ∀ᶠ T : ℕ in atTop,
      Real.log (inst.regret T) / Real.log (T : ℝ) ≤
        1 - inst.Lambda / ((inst.K : ℝ) * inst.η) + ε := by
  intro ε hε
  set ρ := inst.Lambda / ((inst.K : ℝ) * inst.η)
  have hρ0 : 0 < ρ := div_pos (inst.Lambda_pos hΛ) (mul_pos inst.K_cast_pos inst.hη_pos)
  have hρ1 : ρ < 1 := by
    dsimp only [ρ]
    rw [div_lt_one (mul_pos inst.K_cast_pos inst.hη_pos)]
    exact (div_lt_iff₀ inst.K_cast_pos).mp hη |> fun h => by linarith
  set ε' := min (ε / 2) (min (ρ / 2) (min ((1 - ρ) / 2) (1 / 20)))
  have hε'0 : 0 < ε' := by
    dsimp only [ε']
    exact lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by norm_num)))
  have hε'10 : ε' < 1 / 10 := lt_of_le_of_lt
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))) (by norm_num)
  have hε'ρ : ε' < ρ := lt_of_le_of_lt
    (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
  have hε'1ρ : ε' < 1 - ρ := lt_of_le_of_lt
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))) (by linarith)
  have hε'_half : ε' ≤ ε / 2 := min_le_left _ _
  obtain ⟨C_R, hCR, hjump_ruin⟩ := inst.infinite_horizon_ruin_bound hΛ hε'0 hε'10
  have horig_ruin : ∀ m : ℕ,
      (inst.origMeasure 0 {ω | ∃ t : ℕ, (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t)}).toReal ≤
        C_R * Real.exp (-(m : ℝ) * (ρ - ε')) := by
    intro m
    have hle := inst.orig_ruin_le_jump_ruin (m : ℝ)
    have htr := ENNReal.toReal_mono (measure_ne_top _ _) hle
    exact le_trans htr (hjump_ruin (m : ℝ) (Nat.cast_nonneg m))
  have hred := inst.regret_to_ruin_reduction hρ0 hρ1 hε'0 hε'ρ hε'1ρ hCR horig_ruin
    (ε / 2) (by linarith)
  filter_upwards [hred] with T hT
  linarith

end Instance

end

end FrontierRL.TwoDrawPG578

end Stage3c

section Stage4a

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology

namespace FrontierRL.TwoDrawPG578

noncomputable section

namespace Instance

variable (inst : Instance)

-- Section 4.0: Minimizing Starvation Arm Properties

lemma lambdaPair_ne_top_of_minArm (hΛ : inst.LambdaENN ≠ ⊤)
    {j : Fin inst.K} (hj_eq : inst.lambdaSum j = inst.LambdaENN)
    {i : Fin inst.K} (hij : i < j) :
    inst.lambdaPair i j ≠ ⊤ := by
  have hmem : i ∈ Finset.univ.filter (fun a : Fin inst.K => a < j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩
  have hle : inst.lambdaPair i j ≤ inst.LambdaENN := by
    rw [← hj_eq]; unfold lambdaSum
    exact Finset.single_le_sum (f := fun a => inst.lambdaPair a j) (fun _ _ => zero_le _) hmem
  exact ne_top_of_le_ne_top hΛ hle

lemma sum_lambdaPair_toReal_eq_Lambda (hΛ : inst.LambdaENN ≠ ⊤)
    {j : Fin inst.K} (hj_eq : inst.lambdaSum j = inst.LambdaENN) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j), (inst.lambdaPair i j).toReal =
      inst.Lambda := by
  unfold Lambda
  rw [← hj_eq, lambdaSum, ENNReal.toReal_sum]
  intro i hi
  exact inst.lambdaPair_ne_top_of_minArm hΛ hj_eq (Finset.mem_filter.mp hi).2

-- Section 4.1: Phase 1 — Warm-Start to a Distant Cone Slice (Lemma 4.1)

def coneSlice (j : Fin inst.K) (C_cone : ℝ) : Set (Fin inst.K → ℝ) :=
  {θ | (∑ a : Fin inst.K, θ a = 0) ∧
    ∀ a : Fin inst.K, a ≠ j → -C_cone - inst.B ≤ θ a ∧ θ a ≤ -C_cone}

lemma exists_uniform_pos_gap {j : Fin inst.K}
    (hfin : ∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤) :
    ∃ δs > 0, ∃ qs > 0, qs ≤ 1 ∧ ∀ a : Fin inst.K, a ≠ j →
      ENNReal.ofReal qs ≤
        ((inst.ν a).prod (inst.ν j))
          {p : ℝ × ℝ | δs ≤ p.2 - p.1 ∧ p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (-1) 1} := by
  have hpos_each : ∀ a : Fin inst.K, a ≠ j →
      0 < ((inst.ν a).prod (inst.ν j)) {p : ℝ × ℝ | 0 < p.2 - p.1} := by
    intro a haj
    have hset : {p : ℝ × ℝ | 0 < p.2 - p.1} = {p : ℝ × ℝ | p.1 < p.2} := by
      ext p; simp [sub_pos]
    rw [hset]
    rcases lt_or_gt_of_ne haj with hlt | hgt
    · have hne0 : ((inst.ν a).prod (inst.ν j)) {p : ℝ × ℝ | p.1 < p.2} ≠ 0 := fun h0 =>
        hfin a hlt ((inst.lambdaPair_eq_top_iff hlt).mpr h0)
      exact pos_iff_ne_zero.mpr hne0
    · by_contra hle0
      have h0 : ((inst.ν a).prod (inst.ν j)) {p : ℝ × ℝ | p.1 < p.2} = 0 :=
        le_antisymm (not_lt.mp hle0) (zero_le _)
      have hae : ∀ᵐ p : ℝ × ℝ ∂((inst.ν a).prod (inst.ν j)), p.2 ≤ p.1 := by
        rw [ae_iff]; simpa [not_le] using h0
      have hle_int : ∫ p : ℝ × ℝ, p.2 ∂((inst.ν a).prod (inst.ν j)) ≤
          ∫ p : ℝ × ℝ, p.1 ∂((inst.ν a).prod (inst.ν j)) :=
        integral_mono_ae (inst.integrable_snd_prod a j) (inst.integrable_fst_prod a j) hae
      have hfst : ∫ p : ℝ × ℝ, p.1 ∂((inst.ν a).prod (inst.ν j)) = inst.armMean a := by
        haveI := inst.hprob a; haveI := inst.hprob j
        rw [integral_prod _ (inst.integrable_fst_prod a j)]; simp [armMean]
      have hsnd : ∫ p : ℝ × ℝ, p.2 ∂((inst.ν a).prod (inst.ν j)) = inst.armMean j := by
        haveI := inst.hprob a; haveI := inst.hprob j
        rw [integral_prod _ (inst.integrable_snd_prod a j)]; simp [armMean]
      rw [hfst, hsnd] at hle_int
      exact absurd hle_int (not_le.mpr (inst.hmean hgt))
  have hex_each : ∀ a : Fin inst.K, a ≠ j →
      ∃ n : ℕ, 0 < ((inst.ν a).prod (inst.ν j)) {p : ℝ × ℝ | 1 / ((n : ℝ) + 1) ≤ p.2 - p.1} := by
    intro a haj
    have hunion : {p : ℝ × ℝ | 0 < p.2 - p.1} =
        ⋃ n : ℕ, {p : ℝ × ℝ | 1 / ((n : ℝ) + 1) ≤ p.2 - p.1} := by
      ext p; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · intro hp; obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp; exact ⟨n, hn.le⟩
      · rintro ⟨n, hn⟩; exact lt_of_lt_of_le (by positivity) hn
    by_contra hall; push_neg at hall
    have hzero : ∀ n : ℕ,
        ((inst.ν a).prod (inst.ν j)) {p : ℝ × ℝ | 1 / ((n : ℝ) + 1) ≤ p.2 - p.1} = 0 :=
      fun n => le_antisymm (hall n) (zero_le _)
    have hnull : ((inst.ν a).prod (inst.ν j)) {p : ℝ × ℝ | 0 < p.2 - p.1} = 0 := by
      rw [hunion, measure_iUnion_null_iff]; exact hzero
    exact (ne_of_gt (hpos_each a haj)) hnull
  open Classical in
  let n_of : Fin inst.K → ℕ := fun a =>
    if h : a ≠ j then Classical.choose (hex_each a h) else 0
  let n_max : ℕ := (Finset.univ.erase j).sup' (inst.erase_univ_nonempty j) n_of
  let δs : ℝ := 1 / ((n_max : ℝ) + 1)
  have hδs_pos : 0 < δs := by dsimp only [δs]; positivity
  have hpos_δs : ∀ a : Fin inst.K, a ≠ j →
      0 < (((inst.ν a).prod (inst.ν j))
        {p : ℝ × ℝ | δs ≤ p.2 - p.1 ∧ p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (-1) 1}).toReal := by
    intro a haj
    have hn_le : n_of a ≤ n_max :=
      Finset.le_sup' (f := n_of) (Finset.mem_erase.mpr ⟨haj, Finset.mem_univ a⟩)
    have hδ_le : δs ≤ 1 / ((n_of a : ℝ) + 1) := by
      dsimp only [δs]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn_le 1)
    have hspec : 0 < ((inst.ν a).prod (inst.ν j))
        {p : ℝ × ℝ | 1 / ((n_of a : ℝ) + 1) ≤ p.2 - p.1} := by
      dsimp only [n_of]; rw [dif_pos haj]; exact Classical.choose_spec (hex_each a haj)
    have hpos1 : 0 < ((inst.ν a).prod (inst.ν j)) {p : ℝ × ℝ | δs ≤ p.2 - p.1} :=
      lt_of_lt_of_le hspec (measure_mono fun p hp => le_trans hδ_le hp)
    have hnull_supp : ((inst.ν a).prod (inst.ν j))
        ({p : ℝ × ℝ | p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (-1) 1})ᶜ = 0 :=
      ae_iff.mp (inst.ae_prod_mem_Icc a j)
    have heq_m : ((inst.ν a).prod (inst.ν j))
        {p : ℝ × ℝ | δs ≤ p.2 - p.1 ∧ p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (-1) 1} =
        ((inst.ν a).prod (inst.ν j)) {p : ℝ × ℝ | δs ≤ p.2 - p.1} := by
      apply le_antisymm
      · exact measure_mono fun p hp => hp.1
      · calc ((inst.ν a).prod (inst.ν j)) {p : ℝ × ℝ | δs ≤ p.2 - p.1}
            ≤ ((inst.ν a).prod (inst.ν j))
                ({p : ℝ × ℝ | δs ≤ p.2 - p.1 ∧ p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (-1) 1} ∪
                 ({p : ℝ × ℝ | p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (-1) 1})ᶜ) :=
              measure_mono fun p hp => by
                by_cases hs : p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (-1) 1
                · exact Or.inl ⟨hp, hs⟩
                · exact Or.inr hs
          _ ≤ _ + _ := measure_union_le _ _
          _ = _ := by rw [hnull_supp, add_zero]
    rw [heq_m]
    haveI := inst.hprob a; haveI := inst.hprob j
    exact ENNReal.toReal_pos hpos1.ne' (measure_ne_top _ _)
  let qs : ℝ := (Finset.univ.erase j).inf' (inst.erase_univ_nonempty j) fun a =>
    (((inst.ν a).prod (inst.ν j))
      {p : ℝ × ℝ | δs ≤ p.2 - p.1 ∧ p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (-1) 1}).toReal
  have hqs_pos : 0 < qs := by
    dsimp only [qs]; rw [Finset.lt_inf'_iff]
    intro a ha; exact hpos_δs a (Finset.mem_erase.mp ha).1
  have hqs_le_one : qs ≤ 1 := by
    obtain ⟨a0, ha0⟩ := inst.erase_univ_nonempty j
    have h1 := Finset.inf'_le (s := Finset.univ.erase j)
      (f := fun a => (((inst.ν a).prod (inst.ν j))
        {p : ℝ × ℝ | δs ≤ p.2 - p.1 ∧ p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (-1) 1}).toReal) ha0
    haveI := inst.hprob a0; haveI := inst.hprob j
    have h2 : (((inst.ν a0).prod (inst.ν j))
        {p : ℝ × ℝ | δs ≤ p.2 - p.1 ∧ p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (-1) 1}).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa [measure_univ] using measure_mono (μ := (inst.ν a0).prod (inst.ν j)) (Set.subset_univ _))
    exact le_trans h1 h2
  refine ⟨δs, hδs_pos, qs, hqs_pos, hqs_le_one, fun a haj => ?_⟩
  have hle : qs ≤ (((inst.ν a).prod (inst.ν j))
      {p : ℝ × ℝ | δs ≤ p.2 - p.1 ∧ p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (-1) 1}).toReal :=
    Finset.inf'_le _ (Finset.mem_erase.mpr ⟨haj, Finset.mem_univ a⟩)
  haveI := inst.hprob a; haveI := inst.hprob j
  calc ENNReal.ofReal qs
      ≤ ENNReal.ofReal ((((inst.ν a).prod (inst.ν j))
          {p : ℝ × ℝ | δs ≤ p.2 - p.1 ∧ p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (-1) 1}).toReal) :=
        ENNReal.ofReal_le_ofReal hle
    _ = ((inst.ν a).prod (inst.ν j))
          {p : ℝ × ℝ | δs ≤ p.2 - p.1 ∧ p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (-1) 1} :=
        ENNReal.ofReal_toReal (measure_ne_top _ _)

def M_warm (C_cone : ℝ) : ℝ := ((inst.K : ℝ) - 1) * (C_cone + inst.B)

def tauWarm (j : Fin inst.K) (C_cone : ℝ) (N : ℕ) : AdaptedStop inst.K N :=
  AdaptedStop.hitting inst 0 N
    (fun θ => ∀ a : Fin inst.K, a ≠ j → θ a ≤ -C_cone)
    (by
      have heq : {θ : Fin inst.K → ℝ | ∀ a : Fin inst.K, a ≠ j → θ a ≤ -C_cone} =
          ⋂ a : {a : Fin inst.K // a ≠ j}, {θ | θ a.1 ≤ -C_cone} := by ext θ; simp
      rw [heq]
      exact MeasurableSet.iInter fun a => measurableSet_le (measurable_pi_apply a.1) measurable_const)

def warmPrefixSet (j : Fin inst.K) (C_cone : ℝ) (N m : ℕ) :
    Set (Π _ : Finset.Iic m, Step inst.K) :=
  {h | m ≤ N ∧
    h ∈ (inst.tauWarm j C_cone N).lePrefix m ∧
    (0 < m → prefixRestrict (Nat.sub_le m 1) h ∉ (inst.tauWarm j C_cone N).lePrefix (m - 1)) ∧
    inst.prefixTheta 0 m h ∈ inst.coneSlice j C_cone ∧
    ∀ r : Fin (m + 1),
      inst.thetaNormInf (inst.prefixTheta 0 r.1 (prefixRestrict (Nat.le_of_lt_succ r.2) h)) ≤
        inst.M_warm C_cone}

lemma measurableSet_warmPrefixSet (j : Fin inst.K) (C_cone : ℝ) (N m : ℕ) :
    MeasurableSet (inst.warmPrefixSet j C_cone N m) := by
  have hcone_meas : MeasurableSet (inst.coneSlice j C_cone) := by
    have heq : inst.coneSlice j C_cone =
        {θ : Fin inst.K → ℝ | ∑ a : Fin inst.K, θ a = 0} ∩
        ⋂ a : {a : Fin inst.K // a ≠ j},
          ({θ | -C_cone - inst.B ≤ θ a.1} ∩ {θ | θ a.1 ≤ -C_cone}) := by
      ext θ; simp [coneSlice]
    rw [heq]
    refine (measurableSet_eq_fun (Finset.measurable_sum _ fun a _ => measurable_pi_apply a)
      measurable_const).inter ?_
    exact MeasurableSet.iInter fun a =>
      (measurableSet_le measurable_const (measurable_pi_apply a.1)).inter
        (measurableSet_le (measurable_pi_apply a.1) measurable_const)
  have heq : inst.warmPrefixSet j C_cone N m =
      {h | m ≤ N} ∩
      (inst.tauWarm j C_cone N).lePrefix m ∩
      (⋂ _ : PLift (0 < m), (prefixRestrict (Nat.sub_le m 1)) ⁻¹'
        ((inst.tauWarm j C_cone N).lePrefix (m - 1))ᶜ) ∩
      ((inst.prefixTheta 0 m) ⁻¹' inst.coneSlice j C_cone) ∩
      (⋂ r : Fin (m + 1),
        {h | inst.thetaNormInf (inst.prefixTheta 0 r.1 (prefixRestrict (Nat.le_of_lt_succ r.2) h)) ≤
          inst.M_warm C_cone}) := by
    ext h
    simp only [warmPrefixSet, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_compl_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨⟨⟨h1, h2⟩, fun ⟨hm⟩ => h3 hm⟩, h4⟩, h5⟩
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      exact ⟨h1, h2, fun hm => h3 ⟨hm⟩, h4, h5⟩
  rw [heq]
  refine ((((MeasurableSet.const _).inter ((inst.tauWarm j C_cone N).measurableSet_lePrefix m)).inter
    (MeasurableSet.iInter fun _ =>
      ((inst.tauWarm j C_cone N).measurableSet_lePrefix (m - 1)).compl.preimage
        (measurable_prefixRestrict _))).inter
    (hcone_meas.preimage (inst.measurable_prefixTheta 0 m))).inter
    (MeasurableSet.iInter fun r =>
      measurableSet_le
        (inst.measurable_thetaNormInf.comp
          ((inst.measurable_prefixTheta 0 r.1).comp (measurable_prefixRestrict _)))
        measurable_const)

def warmEvent (j : Fin inst.K) (C_cone : ℝ) (N : ℕ) : Set (ℕ → Step inst.K) :=
  ⋃ m ∈ Finset.range (N + 1), (Preorder.frestrictLe m) ⁻¹' (inst.warmPrefixSet j C_cone N m)

lemma mem_warmPrefixSet_iff (j : Fin inst.K) (C_cone : ℝ) (N m : ℕ) (ω : ℕ → Step inst.K) :
    Preorder.frestrictLe m ω ∈ inst.warmPrefixSet j C_cone N m ↔
      (inst.tauWarm j C_cone N).toFun ω = m ∧
      inst.trajTheta 0 ω m ∈ inst.coneSlice j C_cone ∧
      ∀ n ≤ m, inst.thetaNormInf (inst.trajTheta 0 ω n) ≤ inst.M_warm C_cone := by
  simp only [warmPrefixSet, Set.mem_setOf_eq, inst.prefixTheta_frestrictLe]
  have hpre : ∀ hlt : 0 < m,
      prefixRestrict (Nat.sub_le m 1) (Preorder.frestrictLe m ω) =
        Preorder.frestrictLe (m - 1) ω := fun _ => rfl
  have hle_iff := ((inst.tauWarm j C_cone N).le_iff m ω).symm
  have hlt_iff : (∀ hlt : 0 < m, prefixRestrict (Nat.sub_le m 1) (Preorder.frestrictLe m ω) ∉
      (inst.tauWarm j C_cone N).lePrefix (m - 1)) ↔
      (0 < m → m ≤ (inst.tauWarm j C_cone N).toFun ω) := by
    constructor
    · intro h hm
      have hnot := h hm
      rw [hpre hm, ← (inst.tauWarm j C_cone N).le_iff (m - 1) ω] at hnot; omega
    · intro h hm
      rw [hpre hm, ← (inst.tauWarm j C_cone N).le_iff (m - 1) ω]
      have := h hm; omega
  have hnorm_iff : (∀ r : Fin (m + 1),
      inst.thetaNormInf (inst.prefixTheta 0 r.1
        (prefixRestrict (Nat.le_of_lt_succ r.2) (Preorder.frestrictLe m ω))) ≤
        inst.M_warm C_cone) ↔
      (∀ n ≤ m, inst.thetaNormInf (inst.trajTheta 0 ω n) ≤ inst.M_warm C_cone) := by
    constructor
    · intro h n hn
      have h1 := h ⟨n, Nat.lt_succ_of_le hn⟩
      have hp : prefixRestrict (Nat.le_of_lt_succ (Nat.lt_succ_of_le hn))
          (Preorder.frestrictLe m ω) = Preorder.frestrictLe n ω := rfl
      rw [hp, inst.prefixTheta_frestrictLe] at h1; exact h1
    · intro h r
      have hp : prefixRestrict (Nat.le_of_lt_succ r.2) (Preorder.frestrictLe m ω) =
          Preorder.frestrictLe r.1 ω := rfl
      rw [hp, inst.prefixTheta_frestrictLe]; exact h r.1 (Nat.le_of_lt_succ r.2)
  rw [hle_iff, hlt_iff, hnorm_iff]
  constructor
  · rintro ⟨_, h1, h2, h3, h4⟩
    have heq : (inst.tauWarm j C_cone N).toFun ω = m := by
      by_cases hm0 : m = 0
      · omega
      · have := h2 (by omega); omega
    exact ⟨heq, h3, h4⟩
  · rintro ⟨heq, h3, h4⟩
    exact ⟨heq ▸ (inst.tauWarm j C_cone N).le_bound ω, le_of_eq heq,
      fun _ => le_of_eq heq.symm, h3, h4⟩

lemma pairProb_ge_of_normInf_le {θ : Fin inst.K → ℝ} {M : ℝ}
    (hnorm : inst.thetaNormInf θ ≤ M) {a b : Fin inst.K} (hab : a ≠ b) :
    Real.exp (-4 * M) / (inst.K : ℝ) ^ 2 ≤ inst.pairProb θ a b := by
  have hK_pos := inst.K_cast_pos
  have hle_M : ∀ c : Fin inst.K, -M ≤ θ c ∧ θ c ≤ M := fun c =>
    abs_le.mp (le_trans (inst.abs_le_thetaNormInf θ c) hnorm)
  have hZ_le : inst.softmaxZ θ ≤ (inst.K : ℝ) * Real.exp M := by
    unfold softmaxZ
    calc ∑ c : Fin inst.K, Real.exp (θ c)
        ≤ ∑ _c : Fin inst.K, Real.exp M :=
          Finset.sum_le_sum fun c _ => Real.exp_le_exp.mpr (hle_M c).2
      _ = (inst.K : ℝ) * Real.exp M := by simp
  have hsm_ge : ∀ c : Fin inst.K, Real.exp (-2 * M) / (inst.K : ℝ) ≤ inst.softmax θ c := by
    intro c; unfold softmax
    have hnum : Real.exp (-M) ≤ Real.exp (θ c) := Real.exp_le_exp.mpr (hle_M c).1
    calc Real.exp (-2 * M) / (inst.K : ℝ)
        = Real.exp (-M) / ((inst.K : ℝ) * Real.exp M) := by
          rw [show Real.exp (-2 * M) = Real.exp (-M) * Real.exp (-M) by rw [← Real.exp_add]; ring_nf,
              Real.exp_neg]
          field_simp [hK_pos.ne', (Real.exp_pos M).ne']
      _ ≤ Real.exp (θ c) / ((inst.K : ℝ) * Real.exp M) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ Real.exp (θ c) / inst.softmaxZ θ :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (inst.softmaxZ_pos θ) hZ_le
  unfold pairProb; rw [if_pos hab]
  have hpnd_le : inst.pNonDiag θ ≤ 1 := (inst.pNonDiag_lt_one θ).le
  have hprod_ge : Real.exp (-4 * M) / (inst.K : ℝ) ^ 2 ≤ inst.softmax θ a * inst.softmax θ b := by
    calc Real.exp (-4 * M) / (inst.K : ℝ) ^ 2
        = (Real.exp (-2 * M) / (inst.K : ℝ)) * (Real.exp (-2 * M) / (inst.K : ℝ)) := by
          rw [div_mul_div_comm, ← Real.exp_add, sq]; congr 2; ring
      _ ≤ inst.softmax θ a * inst.softmax θ b :=
          mul_le_mul (hsm_ge a) (hsm_ge b) (by positivity) (inst.softmax_nonneg θ a)
  calc Real.exp (-4 * M) / (inst.K : ℝ) ^ 2
      = (Real.exp (-4 * M) / (inst.K : ℝ) ^ 2) / 1 := (div_one _).symm
    _ ≤ (inst.softmax θ a * inst.softmax θ b) / 1 := div_le_div_of_nonneg_right hprod_ge zero_le_one
    _ ≤ (inst.softmax θ a * inst.softmax θ b) / inst.pNonDiag θ :=
        div_le_div_of_nonneg_left
          (mul_nonneg (inst.softmax_nonneg θ a) (inst.softmax_nonneg θ b))
          (inst.pNonDiag_pos θ) hpnd_le

-- Helper: measurability of greedy warm-start move predicate
private lemma measurableSet_warmGoodMove (j : Fin inst.K) (C_cone δs : ℝ) :
    MeasurableSet {p : (Fin inst.K → ℝ) × Step inst.K |
      ∃ a : Fin inst.K, a ≠ j ∧ -C_cone < p.1 a ∧ (∀ b : Fin inst.K, b < a → b ≠ j → p.1 b ≤ -C_cone) ∧
        p.2.1.1 = a ∧ p.2.1.2 = j ∧ δs ≤ p.2.2.2 - p.2.2.1 ∧ inst.ValidStep p.2} := by
  have heq : {p : (Fin inst.K → ℝ) × Step inst.K |
      ∃ a : Fin inst.K, a ≠ j ∧ -C_cone < p.1 a ∧ (∀ b : Fin inst.K, b < a → b ≠ j → p.1 b ≤ -C_cone) ∧
        p.2.1.1 = a ∧ p.2.1.2 = j ∧ δs ≤ p.2.2.2 - p.2.2.1 ∧ inst.ValidStep p.2} =
      ⋃ a : {a : Fin inst.K // a ≠ j},
        ({p : (Fin inst.K → ℝ) × Step inst.K | -C_cone < p.1 a.1} ∩
         (⋂ b : {b : Fin inst.K // b < a.1 ∧ b ≠ j}, {p | p.1 b.1 ≤ -C_cone}) ∩
         {p | p.2.1.1 = a.1} ∩ {p | p.2.1.2 = j} ∩
         {p | δs ≤ p.2.2.2 - p.2.2.1} ∩ {p | inst.ValidStep p.2}) := by
    ext ⟨θ, z⟩
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Subtype.exists, Subtype.forall]
    constructor
    · rintro ⟨a, haj, ha1, ha2, hz1, hz2, hz3, hz4⟩
      exact ⟨a, haj, ⟨⟨⟨⟨⟨ha1, fun b hb => ha2 b hb.1 hb.2⟩, hz1⟩, hz2⟩, hz3⟩, hz4⟩⟩
    · rintro ⟨a, haj, ⟨⟨⟨⟨⟨ha1, ha2⟩, hz1⟩, hz2⟩, hz3⟩, hz4⟩⟩
      exact ⟨a, haj, ha1, fun b h1 h2 => ha2 b ⟨h1, h2⟩, hz1, hz2, hz3, hz4⟩
  rw [heq]
  refine MeasurableSet.iUnion fun a => ?_
  have h1 : MeasurableSet {p : (Fin inst.K → ℝ) × Step inst.K | -C_cone < p.1 a.1} :=
    measurableSet_lt measurable_const ((measurable_pi_apply a.1).comp measurable_fst)
  have h2 : MeasurableSet (⋂ b : {b : Fin inst.K // b < a.1 ∧ b ≠ j},
      {p : (Fin inst.K → ℝ) × Step inst.K | p.1 b.1 ≤ -C_cone}) :=
    MeasurableSet.iInter fun b =>
      measurableSet_le ((measurable_pi_apply b.1).comp measurable_fst) measurable_const
  have h3 : MeasurableSet {p : (Fin inst.K → ℝ) × Step inst.K | p.2.1.1 = a.1} :=
    (measurableSet_singleton a.1).preimage ((measurable_fst.comp measurable_fst).comp measurable_snd)
  have h4 : MeasurableSet {p : (Fin inst.K → ℝ) × Step inst.K | p.2.1.2 = j} :=
    (measurableSet_singleton j).preimage ((measurable_snd.comp measurable_fst).comp measurable_snd)
  have h5 : MeasurableSet {p : (Fin inst.K → ℝ) × Step inst.K | δs ≤ p.2.2.2 - p.2.2.1} :=
    measurableSet_le measurable_const
      (((measurable_snd.comp measurable_snd).comp measurable_snd).sub
       ((measurable_fst.comp measurable_snd).comp measurable_snd))
  have h6 : MeasurableSet {p : (Fin inst.K → ℝ) × Step inst.K | inst.ValidStep p.2} :=
    inst.measurableSet_validStep.preimage measurable_snd
  exact ((((h1.inter h2).inter h3).inter h4).inter h5).inter h6

-- Lemma 4.1: Warm-Start Lemma
theorem warm_start_lemma {j : Fin inst.K}
    (hfin : ∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤)
    {C_cone : ℝ} (hC : 0 < C_cone) :
    ∃ (N_warm : ℕ) (p0 : ℝ), 0 < p0 ∧
      ENNReal.ofReal p0 ≤ inst.jumpMeasure 0 (inst.warmEvent j C_cone N_warm) := by
  obtain ⟨δs, hδs_pos, qs, hqs_pos, hqs_le1, hgap⟩ := inst.exists_uniform_pos_gap hfin
  set Mw := inst.M_warm C_cone
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  have hMw_pos : 0 < Mw := by dsimp only [Mw, M_warm]; have := inst.B_pos; nlinarith
  set Nw : ℕ := Nat.ceil (Mw / (inst.s * δs)) + 1
  let isStopped : (Fin inst.K → ℝ) → Prop := fun θ => ∀ a : Fin inst.K, a ≠ j → θ a ≤ -C_cone
  let isGoodMove : (Fin inst.K → ℝ) → Step inst.K → Prop := fun θ z =>
    ∃ a : Fin inst.K, a ≠ j ∧ -C_cone < θ a ∧ (∀ b : Fin inst.K, b < a → b ≠ j → θ b ≤ -C_cone) ∧
      z.1.1 = a ∧ z.1.2 = j ∧ δs ≤ z.2.2 - z.2.1 ∧ inst.ValidStep z
  have hstop_meas : MeasurableSet {θ : Fin inst.K → ℝ | isStopped θ} := by
    have heq : {θ : Fin inst.K → ℝ | isStopped θ} =
        ⋂ a : {a : Fin inst.K // a ≠ j}, {θ | θ a.1 ≤ -C_cone} := by ext θ; simp [isStopped]
    rw [heq]
    exact MeasurableSet.iInter fun a => measurableSet_le (measurable_pi_apply a.1) measurable_const
  have hmove_meas : MeasurableSet {p : (Fin inst.K → ℝ) × Step inst.K | isGoodMove p.1 p.2} :=
    inst.measurableSet_warmGoodMove j C_cone δs
  -- Prefix event Wpref k: for every r < k, either stopped at some t ≤ r, or step r is a good greedy move
  let hle_tr : ∀ (k : ℕ) (r : Fin k) (t : Fin (r.1 + 1)), t.1 ≤ k := fun _ r t =>
    Nat.le_trans (Nat.le_of_lt_succ t.2) (Nat.le_of_lt r.2)
  let Wpref : ∀ k : ℕ, Set (Π _ : Finset.Iic k, Step inst.K) := fun k =>
    {h | ∀ r : Fin k,
      (∃ t : Fin (r.1 + 1), isStopped (inst.prefixTheta 0 t.1 (prefixRestrict (hle_tr k r t) h))) ∨
      isGoodMove (inst.prefixTheta 0 r.1 (prefixRestrict (Nat.le_of_lt r.2) h))
        (h ⟨r.1 + 1, Finset.mem_Iic.mpr r.2⟩)}
  have hW_meas : ∀ k, MeasurableSet (Wpref k) := fun k => by
    have heq : Wpref k = ⋂ r : Fin k,
        (⋃ t : Fin (r.1 + 1),
          (fun h : Π _ : Finset.Iic k, Step inst.K =>
            inst.prefixTheta 0 t.1 (prefixRestrict (hle_tr k r t) h)) ⁻¹' {θ | isStopped θ}) ∪
        ((fun h : Π _ : Finset.Iic k, Step inst.K =>
          (inst.prefixTheta 0 r.1 (prefixRestrict (Nat.le_of_lt r.2) h),
           h ⟨r.1 + 1, Finset.mem_Iic.mpr r.2⟩)) ⁻¹'
          {p : (Fin inst.K → ℝ) × Step inst.K | isGoodMove p.1 p.2}) := by
      ext h
      simp only [Wpref, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union, Set.mem_iUnion,
        Set.mem_preimage]
    rw [heq]
    refine MeasurableSet.iInter fun r => ?_
    refine (MeasurableSet.iUnion fun t => ?_).union ?_
    · have hm1 : Measurable (fun h : Π _ : Finset.Iic k, Step inst.K =>
          inst.prefixTheta 0 t.1 (prefixRestrict (hle_tr k r t) h)) :=
        (inst.measurable_prefixTheta 0 t.1).comp (measurable_prefixRestrict (hle_tr k r t))
      exact hstop_meas.preimage hm1
    · have hm2 : Measurable (fun h : Π _ : Finset.Iic k, Step inst.K =>
          (inst.prefixTheta 0 r.1 (prefixRestrict (Nat.le_of_lt r.2) h),
           h ⟨r.1 + 1, Finset.mem_Iic.mpr r.2⟩)) :=
        ((inst.measurable_prefixTheta 0 r.1).comp (measurable_prefixRestrict (Nat.le_of_lt r.2))).prodMk
          (measurable_pi_apply (⟨r.1 + 1, Finset.mem_Iic.mpr r.2⟩ : Finset.Iic k))
      exact hmove_meas.preimage hm2
  -- Deterministic invariant along any trajectory in Wpref k that has not stopped before k
  have hinv_unstopped : ∀ (k : ℕ) (ω : ℕ → Step inst.K),
      Preorder.frestrictLe k ω ∈ Wpref k →
      (∀ r < k, ¬ isStopped (inst.trajTheta 0 ω r)) →
      (∀ a : Fin inst.K, a ≠ j → -C_cone - inst.B ≤ inst.trajTheta 0 ω k a ∧ inst.trajTheta 0 ω k a ≤ 0) ∧
      inst.thetaNormInf (inst.trajTheta 0 ω k) ≤ Mw ∧
      (k : ℝ) * (inst.s * δs) ≤ inst.trajTheta 0 ω k j := by
    intro k
    induction k with
    | zero =>
      intro ω _ _
      refine ⟨fun a _ => ⟨by simp only [trajTheta, Pi.zero_apply]; linarith [inst.B_pos],
          by simp [trajTheta]⟩,
        by
          have h0 : inst.trajTheta 0 ω 0 = 0 := by ext a; simp [trajTheta]
          rw [h0]; unfold thetaNormInf
          exact Finset.sup'_le _ _ fun a _ => by simp [hMw_pos.le],
        by simp [trajTheta]⟩
    | succ k ih =>
      intro ω hWk1 hunst
      have hWk : Preorder.frestrictLe k ω ∈ Wpref k := by
        intro r
        have hr := hWk1 ⟨r.1, Nat.lt_succ_of_lt r.2⟩
        rcases hr with ⟨t, ht⟩ | hm
        · left; exact ⟨t, by simpa only [prefixRestrict, Preorder.frestrictLe₂, Preorder.frestrictLe] using ht⟩
        · right; simpa only [prefixRestrict, Preorder.frestrictLe₂, Preorder.frestrictLe] using hm
      obtain ⟨hbd_k, _, hdrift_k⟩ := ih ω hWk (fun r hr => hunst r (Nat.lt_succ_of_lt hr))
      have hlast_or := hWk1 ⟨k, Nat.lt_succ_self k⟩
      have hlast : isGoodMove (inst.trajTheta 0 ω k) (ω (k + 1)) := by
        rcases hlast_or with ⟨t, ht⟩ | hm
        · exfalso
          have hpre : prefixRestrict (by omega : t.1 ≤ k + 1) (Preorder.frestrictLe (k + 1) ω) =
              Preorder.frestrictLe t.1 ω := rfl
          rw [hpre, inst.prefixTheta_frestrictLe] at ht
          exact hunst t.1 t.2 ht
        · have hpre : prefixRestrict (Nat.le_of_lt (Nat.lt_succ_self k))
              (Preorder.frestrictLe (k + 1) ω) = Preorder.frestrictLe k ω := rfl
          rw [hpre, inst.prefixTheta_frestrictLe] at hm
          exact hm
      rcases hlast with ⟨a, haj, ha_gt, _, hz1, hz2, hzδ, hzv⟩
      have hΔa : inst.stepDelta (ω (k + 1)) a = inst.s * ((ω (k + 1)).2.1 - (ω (k + 1)).2.2) := by
        unfold stepDelta; rw [hz1, hz2]; simp [haj]
      have hΔj : inst.stepDelta (ω (k + 1)) j = inst.s * ((ω (k + 1)).2.2 - (ω (k + 1)).2.1) := by
        unfold stepDelta; rw [hz1, hz2]; simp [haj.symm]; ring
      have hbd_k1 : ∀ b : Fin inst.K, b ≠ j →
          -C_cone - inst.B ≤ inst.trajTheta 0 ω (k + 1) b ∧ inst.trajTheta 0 ω (k + 1) b ≤ 0 := by
        intro b hbj
        by_cases hba : b = a
        · subst hba
          have habs := (abs_le.mp (inst.abs_stepDelta_le hzv b)).1
          have hΔle : inst.stepDelta (ω (k + 1)) b ≤ -(inst.s * δs) := by
            rw [hΔa]; nlinarith [inst.s_pos]
          simp only [trajTheta]
          exact ⟨by linarith, by linarith [(hbd_k b hbj).2, mul_pos inst.s_pos hδs_pos]⟩
        · have hΔ0 : inst.stepDelta (ω (k + 1)) b = 0 :=
            inst.stepDelta_of_ne (by rw [hz1]; exact hba) (by rw [hz2]; exact hbj)
          simp only [trajTheta, hΔ0, add_zero]
          exact hbd_k b hbj
      have hsum0 := inst.sum_trajTheta (θ₀ := 0) (by simp) ω (k + 1)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum0
      have hcard : ((Finset.univ.erase j).card : ℝ) = (inst.K : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub (by have := inst.hK; omega : 1 ≤ inst.K), Nat.cast_one]
      have hj_nn : 0 ≤ inst.trajTheta 0 ω (k + 1) j := by
        have hnp : ∑ b ∈ Finset.univ.erase j, inst.trajTheta 0 ω (k + 1) b ≤ 0 :=
          Finset.sum_nonpos fun b hb => (hbd_k1 b (Finset.mem_erase.mp hb).1).2
        linarith
      have hj_le : inst.trajTheta 0 ω (k + 1) j ≤ Mw := by
        have hlo : ∑ b ∈ Finset.univ.erase j, (-C_cone - inst.B) ≤
            ∑ b ∈ Finset.univ.erase j, inst.trajTheta 0 ω (k + 1) b :=
          Finset.sum_le_sum fun b hb => (hbd_k1 b (Finset.mem_erase.mp hb).1).1
        rw [Finset.sum_const, nsmul_eq_mul, hcard] at hlo
        dsimp only [Mw, M_warm]; linarith
      have hnorm_k1 : inst.thetaNormInf (inst.trajTheta 0 ω (k + 1)) ≤ Mw := by
        rw [inst.thetaNormInf_le_iff]
        intro b
        by_cases hbj : b = j
        · subst hbj; rw [abs_of_nonneg hj_nn]; exact hj_le
        · rw [abs_le]
          have hCB : 0 ≤ C_cone + inst.B := by linarith [inst.B_pos]
          have hle_Mw : C_cone + inst.B ≤ Mw := by dsimp only [Mw, M_warm]; nlinarith
          exact ⟨by linarith [(hbd_k1 b hbj).1], by linarith [(hbd_k1 b hbj).2]⟩
      have hdrift_k1 : ((k + 1 : ℕ) : ℝ) * (inst.s * δs) ≤ inst.trajTheta 0 ω (k + 1) j := by
        simp only [trajTheta, Nat.cast_add, Nat.cast_one]
        rw [hΔj]; nlinarith [inst.s_pos]
      exact ⟨hbd_k1, hnorm_k1, hdrift_k1⟩
  -- Deterministic inclusion: Wpref Nw ⊆ warmEvent j C_cone Nw
  have hsub_warm : (Preorder.frestrictLe Nw) ⁻¹' (Wpref Nw) ⊆ inst.warmEvent j C_cone Nw := by
    intro ω hW
    have hex_stop : ∃ m ≤ Nw, isStopped (inst.trajTheta 0 ω m) := by
      by_contra hno; push_neg at hno
      have hinvN := hinv_unstopped Nw ω hW (fun r hr => hno r hr.le)
      have h1 : (Nw : ℝ) * (inst.s * δs) ≤ Mw := le_trans hinvN.2.2
        (le_trans (le_abs_self _) (le_trans (inst.abs_le_thetaNormInf _ j) hinvN.2.1))
      have hNw_gt : Mw / (inst.s * δs) < (Nw : ℝ) := by
        dsimp only [Nw]; push_cast; linarith [Nat.le_ceil (Mw / (inst.s * δs))]
      have h2 := mul_lt_mul_of_pos_right hNw_gt (mul_pos inst.s_pos hδs_pos)
      rw [div_mul_cancel₀ _ (mul_pos inst.s_pos hδs_pos).ne'] at h2
      linarith
    set m := (inst.tauWarm j C_cone Nw).toFun ω
    have hm_le : m ≤ Nw := (inst.tauWarm j C_cone Nw).le_bound ω
    have hstop_m : isStopped (inst.trajTheta 0 ω m) := by
      rcases hex_stop with ⟨m0, hm0_le, hm0_stop⟩
      have hle_m0 : m ≤ m0 := AdaptedStop.hitting_le_of_holds inst 0 Nw _ _ hm0_le hm0_stop
      by_cases hlt : m < Nw
      · exact AdaptedStop.hitting_holds_of_lt inst 0 _ _ hlt
      · have heq : m = m0 := by omega
        rwa [heq]
    have hunst_m : ∀ r < m, ¬ isStopped (inst.trajTheta 0 ω r) := fun r hr =>
      AdaptedStop.hitting_not_of_lt inst 0 _ _ hr
    have hW_le : ∀ n ≤ Nw, Preorder.frestrictLe n ω ∈ Wpref n := fun n hn r => by
      have hr := hW ⟨r.1, lt_of_lt_of_le r.2 hn⟩
      rcases hr with ⟨t, ht⟩ | hm
      · left; exact ⟨t, by simpa only [prefixRestrict, Preorder.frestrictLe₂, Preorder.frestrictLe] using ht⟩
      · right; simpa only [prefixRestrict, Preorder.frestrictLe₂, Preorder.frestrictLe] using hm
    have hinvm := hinv_unstopped m ω (hW_le m hm_le) hunst_m
    have hnorm_all : ∀ n ≤ m, inst.thetaNormInf (inst.trajTheta 0 ω n) ≤ Mw := fun n hn =>
      (hinv_unstopped n ω (hW_le n (le_trans hn hm_le))
        (fun r hr => hunst_m r (lt_of_lt_of_le hr hn))).2.1
    refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le)) ?_
    rw [Set.mem_preimage, inst.mem_warmPrefixSet_iff]
    refine ⟨rfl, ⟨inst.sum_trajTheta (θ₀ := 0) (by simp) ω m, fun a haj =>
      ⟨(hinvm.1 a haj).1, hstop_m a haj⟩⟩, hnorm_all⟩
  -- Probability lower bound on Wpref k by induction on k
  set q_step : ℝ := (Real.exp (-4 * Mw) / (inst.K : ℝ) ^ 2) * qs
  have hq_pos : 0 < q_step := by dsimp only [q_step]; have := inst.K_cast_pos; positivity
  have hq_le1 : q_step ≤ 1 := by
    have hexp1 : Real.exp (-4 * Mw) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hdiv1 : Real.exp (-4 * Mw) / (inst.K : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    dsimp only [q_step]; nlinarith
  have hprob_k : ∀ k : ℕ, ENNReal.ofReal (q_step ^ k) ≤
      inst.jumpMeasure 0 ((Preorder.frestrictLe k) ⁻¹' (Wpref k)) := by
    intro k
    induction k with
    | zero =>
      have huniv : (Preorder.frestrictLe (π := fun _ => Step inst.K) 0) ⁻¹' (Wpref 0) = Set.univ := by
        ext ω; simp [Wpref]
      rw [pow_zero, ENNReal.ofReal_one, huniv, measure_univ]
    | succ k ih =>
      rw [← lintegral_indicator_one ((hW_meas (k + 1)).preimage (Preorder.measurable_frestrictLe (k + 1)))]
      have hfun : ((Preorder.frestrictLe (k + 1)) ⁻¹' Wpref (k + 1)).indicator
            (1 : (ℕ → Step inst.K) → ℝ≥0∞) =
          fun ω => (Wpref (k + 1)).indicator (1 : (Π _ : Finset.Iic (k + 1), Step inst.K) → ℝ≥0∞)
            (Preorder.frestrictLe (k + 1) ω) := by
        funext ω
        by_cases h : Preorder.frestrictLe (k + 1) ω ∈ Wpref (k + 1)
        · rw [Set.indicator_of_mem (show ω ∈ _ from h), Set.indicator_of_mem h]; rfl
        · rw [Set.indicator_of_notMem (show ω ∉ _ from h), Set.indicator_of_notMem h]
      rw [hfun]
      dsimp only
      have hW_ind : Measurable ((Wpref (k + 1)).indicator
          (1 : (Π _ : Finset.Iic (k + 1), Step inst.K) → ℝ≥0∞)) :=
        measurable_const.indicator (hW_meas (k + 1))
      rw [jumpMeasure, inst.mc_lintegral_succ inst.jumpStepKernel 0 k hW_ind]
      have hinner : ∀ ω : ℕ → Step inst.K,
          ENNReal.ofReal q_step *
            ((Preorder.frestrictLe k) ⁻¹' Wpref k).indicator (1 : (ℕ → Step inst.K) → ℝ≥0∞) ω ≤
          ∫⁻ z, (Wpref (k + 1)).indicator (1 : (Π _ : Finset.Iic (k + 1), Step inst.K) → ℝ≥0∞)
            (snocIic (Preorder.frestrictLe k ω) z) ∂(inst.jumpStepKernel (inst.trajTheta 0 ω k)) := by
        intro ω
        by_cases hWk : Preorder.frestrictLe k ω ∈ Wpref k
        · rw [Set.indicator_of_mem (show ω ∈ _ from hWk), Pi.one_apply, mul_one]
          have hsnoc_of_step : ∀ z : Step inst.K,
              ((∃ t ≤ k, isStopped (inst.trajTheta 0 ω t)) ∨ isGoodMove (inst.trajTheta 0 ω k) z) →
              snocIic (Preorder.frestrictLe k ω) z ∈ Wpref (k + 1) := by
            intro z hz r
            by_cases hrk : r.1 < k
            · have h1 := hWk ⟨r.1, hrk⟩
              rcases h1 with ⟨t, ht⟩ | hm
              · left
                refine ⟨t, ?_⟩
                have hp : prefixRestrict (by omega : t.1 ≤ k + 1)
                    (snocIic (Preorder.frestrictLe k ω) z) =
                    prefixRestrict (by omega : t.1 ≤ k) (Preorder.frestrictLe k ω) := by
                  funext i
                  have hi : i.1 ≤ k := le_trans (Finset.mem_Iic.mp i.2) (by omega)
                  simp [prefixRestrict, Preorder.frestrictLe₂, snocIic, hi]
                rwa [hp]
              · right
                have hp : prefixRestrict (Nat.le_of_lt r.2)
                    (snocIic (Preorder.frestrictLe k ω) z) =
                    prefixRestrict (Nat.le_of_lt hrk) (Preorder.frestrictLe k ω) := by
                  funext i
                  have hi : i.1 ≤ k := le_trans (Finset.mem_Iic.mp i.2) hrk.le
                  simp [prefixRestrict, Preorder.frestrictLe₂, snocIic, hi]
                have hle : r.1 + 1 ≤ k := hrk
                rw [hp]; simpa [snocIic, hle] using hm
            · rcases r with ⟨rv, hrv⟩
              dsimp only at hrk ⊢
              have hreq : rv = k := by omega
              subst rv
              rcases hz with ⟨t, htk, ht_stop⟩ | hgm
              · left
                refine ⟨⟨t, by omega⟩, ?_⟩
                have hp : prefixRestrict (by omega : t ≤ k + 1)
                    (snocIic (Preorder.frestrictLe k ω) z) = Preorder.frestrictLe t ω := by
                  funext i
                  have hi : i.1 ≤ k := le_trans (Finset.mem_Iic.mp i.2) htk
                  simp [prefixRestrict, Preorder.frestrictLe₂, snocIic, hi, Preorder.frestrictLe]
                rwa [hp, inst.prefixTheta_frestrictLe]
              · right
                have hp : prefixRestrict (Nat.le_of_lt hrv)
                    (snocIic (Preorder.frestrictLe k ω) z) = Preorder.frestrictLe k ω := by
                  funext i; simp [prefixRestrict, Preorder.frestrictLe₂, snocIic, Finset.mem_Iic.mp i.2]
                have hnot : ¬ (k + 1 ≤ k) := by omega
                rw [hp, inst.prefixTheta_frestrictLe]
                simpa [snocIic, hnot] using hgm
          by_cases hstop_any : ∃ t ≤ k, isStopped (inst.trajTheta 0 ω t)
          · have h1_all : ∀ z : Step inst.K,
                (Wpref (k + 1)).indicator (1 : (Π _ : Finset.Iic (k + 1), Step inst.K) → ℝ≥0∞)
                  (snocIic (Preorder.frestrictLe k ω) z) = 1 := fun z =>
              Set.indicator_of_mem (hsnoc_of_step z (Or.inl hstop_any)) _
            simp_rw [h1_all, lintegral_const, measure_univ, one_mul]
            exact le_trans (ENNReal.ofReal_le_ofReal hq_le1) (by rw [ENNReal.ofReal_one])
          · push_neg at hstop_any
            have hnorm_k : inst.thetaNormInf (inst.trajTheta 0 ω k) ≤ Mw :=
              (hinv_unstopped k ω hWk (fun r hr => hstop_any r hr.le)).2.1
            have hnot_stop_k : ¬ isStopped (inst.trajTheta 0 ω k) := hstop_any k le_rfl
            have hex_gt : ∃ a : Fin inst.K, a ≠ j ∧ -C_cone < inst.trajTheta 0 ω k a := by
              by_contra hall; push_neg at hall; exact hnot_stop_k hall
            let S_gt := Finset.univ.filter (fun a : Fin inst.K => a ≠ j ∧ -C_cone < inst.trajTheta 0 ω k a)
            have hSne : S_gt.Nonempty := by
              rcases hex_gt with ⟨a, h1, h2⟩
              exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, h1, h2⟩⟩
            let a := S_gt.min' hSne
            have ha_mem := Finset.min'_mem S_gt hSne
            have haj : a ≠ j := (Finset.mem_filter.mp ha_mem).2.1
            have ha_gt : -C_cone < inst.trajTheta 0 ω k a := (Finset.mem_filter.mp ha_mem).2.2
            have ha_min : ∀ b : Fin inst.K, b < a → b ≠ j → inst.trajTheta 0 ω k b ≤ -C_cone := by
              intro b hba hbj
              by_contra hgt; push_neg at hgt
              have hbm : b ∈ S_gt := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbj, hgt⟩
              exact absurd (Finset.min'_le S_gt b hbm) (not_le.mpr hba)
            let goodZ : Set (Step inst.K) :=
              {z | z.1.1 = a ∧ z.1.2 = j ∧ δs ≤ z.2.2 - z.2.1 ∧ inst.ValidStep z}
            have hgoodZ_meas : MeasurableSet goodZ := by
              have heq : goodZ =
                  (((fun z : Step inst.K => z.1.1) ⁻¹' {a}) ∩
                   ((fun z : Step inst.K => z.1.2) ⁻¹' {j})) ∩
                  {z : Step inst.K | δs ≤ z.2.2 - z.2.1} ∩
                  {z : Step inst.K | inst.ValidStep z} := by
                ext z; simp [goodZ, and_assoc]
              rw [heq]
              exact ((((measurableSet_singleton a).preimage (measurable_fst.comp measurable_fst)).inter
                ((measurableSet_singleton j).preimage (measurable_snd.comp measurable_fst))).inter
                (measurableSet_le measurable_const
                  ((measurable_snd.comp measurable_snd).sub (measurable_fst.comp measurable_snd)))).inter
                inst.measurableSet_validStep
            have hle_ind : ∀ z : Step inst.K,
                goodZ.indicator (1 : Step inst.K → ℝ≥0∞) z ≤
                  (Wpref (k + 1)).indicator (1 : (Π _ : Finset.Iic (k + 1), Step inst.K) → ℝ≥0∞)
                    (snocIic (Preorder.frestrictLe k ω) z) := by
              intro z
              by_cases hz : z ∈ goodZ
              · rw [Set.indicator_of_mem hz,
                    Set.indicator_of_mem (hsnoc_of_step z (Or.inr ⟨a, haj, ha_gt, ha_min, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2⟩))]
                exact le_rfl
              · rw [Set.indicator_of_notMem hz]; exact zero_le _
            refine le_trans ?_ (lintegral_mono hle_ind)
            have hgoodZ_ind : Measurable (goodZ.indicator (1 : Step inst.K → ℝ≥0∞)) :=
              measurable_const.indicator hgoodZ_meas
            rw [jumpStepKernel, inst.weightedStepKernel_apply,
                inst.lintegral_weightedStepMeasure _ _ (fun _ _ => inferInstance) _ hgoodZ_ind]
            have hsing := Finset.single_le_sum (s := Finset.univ)
              (f := fun i => ∑ b : Fin inst.K, ENNReal.ofReal (inst.pairProb (inst.trajTheta 0 ω k) i b) *
                ∫⁻ p, goodZ.indicator (1 : Step inst.K → ℝ≥0∞) ((i, b), p) ∂((inst.ν i).prod (inst.ν b)))
              (fun _ _ => zero_le _) (Finset.mem_univ a)
            have hsing2 := Finset.single_le_sum (s := Finset.univ)
              (f := fun b => ENNReal.ofReal (inst.pairProb (inst.trajTheta 0 ω k) a b) *
                ∫⁻ p, goodZ.indicator (1 : Step inst.K → ℝ≥0∞) ((a, b), p) ∂((inst.ν a).prod (inst.ν b)))
              (fun _ _ => zero_le _) (Finset.mem_univ j)
            refine le_trans ?_ (le_trans hsing2 hsing)
            have hpair_ge : ENNReal.ofReal (Real.exp (-4 * Mw) / (inst.K : ℝ) ^ 2) ≤
                ENNReal.ofReal (inst.pairProb (inst.trajTheta 0 ω k) a j) :=
              ENNReal.ofReal_le_ofReal (inst.pairProb_ge_of_normInf_le hnorm_k haj)
            have hp_meas : MeasurableSet
                {p : ℝ × ℝ | δs ≤ p.2 - p.1 ∧ p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (-1) 1} :=
              (measurableSet_le measurable_const (measurable_snd.sub measurable_fst)).inter
                ((measurableSet_Icc.preimage measurable_fst).inter
                 (measurableSet_Icc.preimage measurable_snd))
            have hind_eq : (fun p : ℝ × ℝ => goodZ.indicator (1 : Step inst.K → ℝ≥0∞) ((a, j), p)) =
                {p : ℝ × ℝ | δs ≤ p.2 - p.1 ∧ p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (-1) 1}.indicator 1 := by
              funext p
              have hiff : ((a, j), p) ∈ goodZ ↔
                  (δs ≤ p.2 - p.1 ∧ p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (-1) 1) := by
                simp [goodZ, ValidStep]
              by_cases hp : δs ≤ p.2 - p.1 ∧ p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (-1) 1
              · rw [Set.indicator_of_mem (hiff.mpr hp), Set.indicator_of_mem (show p ∈ _ from hp)]; rfl
              · rw [Set.indicator_of_notMem (fun h => hp (hiff.mp h)),
                    Set.indicator_of_notMem (show p ∉ _ from hp)]
            dsimp only
            rw [hind_eq, lintegral_indicator_one hp_meas]
            calc ENNReal.ofReal q_step
                = ENNReal.ofReal (Real.exp (-4 * Mw) / (inst.K : ℝ) ^ 2) * ENNReal.ofReal qs := by
                  dsimp only [q_step]; rw [ENNReal.ofReal_mul (by positivity)]
              _ ≤ ENNReal.ofReal (inst.pairProb (inst.trajTheta 0 ω k) a j) *
                    ((inst.ν a).prod (inst.ν j))
                      {p : ℝ × ℝ | δs ≤ p.2 - p.1 ∧ p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (-1) 1} :=
                  mul_le_mul' hpair_ge (hgap a haj)
        · rw [Set.indicator_of_notMem (show ω ∉ _ from hWk), mul_zero]; exact zero_le _
      calc ENNReal.ofReal (q_step ^ (k + 1))
          = ENNReal.ofReal q_step * ENNReal.ofReal (q_step ^ k) := by
            rw [pow_succ', ENNReal.ofReal_mul hq_pos.le]
        _ ≤ ENNReal.ofReal q_step *
              inst.jumpMeasure 0 ((Preorder.frestrictLe k) ⁻¹' Wpref k) :=
            mul_le_mul_left' ih _
        _ = ∫⁻ ω, ENNReal.ofReal q_step *
              ((Preorder.frestrictLe k) ⁻¹' Wpref k).indicator (1 : (ℕ → Step inst.K) → ℝ≥0∞) ω
              ∂(inst.jumpMeasure 0) := by
            have hWk_ind : Measurable
                (((Preorder.frestrictLe k) ⁻¹' Wpref k).indicator (1 : (ℕ → Step inst.K) → ℝ≥0∞)) :=
              measurable_const.indicator ((hW_meas k).preimage (Preorder.measurable_frestrictLe k))
            rw [lintegral_const_mul _ hWk_ind,
                lintegral_indicator_one ((hW_meas k).preimage (Preorder.measurable_frestrictLe k))]
        _ ≤ _ := lintegral_mono hinner
  exact ⟨Nw, q_step ^ Nw, pow_pos hq_pos Nw, le_trans (hprob_k Nw) (measure_mono hsub_warm)⟩

-- Section 4.2a: Exponentially Tilted Measure and Exact Radon-Nikodym Identity (Lemma 4.2)

def uTilt (j a : Fin inst.K) : ℝ :=
  if a < j ∧ inst.lambdaPair a j ≠ ⊤ then inst.d * (inst.lambdaPair a j).toReal / 2 else 0

def tiltDensity (j a b : Fin inst.K) (p : ℝ × ℝ) : ℝ :=
  if a < j ∧ b = j ∧ inst.lambdaPair a j ≠ ⊤ then Real.exp (-inst.uTilt j a * (p.1 - p.2))
  else if a = j ∧ b < j ∧ inst.lambdaPair b j ≠ ⊤ then Real.exp (-inst.uTilt j b * (p.2 - p.1))
  else 1

lemma tiltDensity_pos (j a b : Fin inst.K) (p : ℝ × ℝ) : 0 < inst.tiltDensity j a b p := by
  unfold tiltDensity
  split_ifs <;> first | exact Real.exp_pos _ | exact zero_lt_one

lemma measurable_tiltDensity (j a b : Fin inst.K) : Measurable (inst.tiltDensity j a b) := by
  unfold tiltDensity
  split_ifs
  · exact Real.measurable_exp.comp (measurable_const.mul (measurable_fst.sub measurable_snd))
  · exact Real.measurable_exp.comp (measurable_const.mul (measurable_snd.sub measurable_fst))
  · exact measurable_const

def tiltedPairMeas (j a b : Fin inst.K) : Measure (ℝ × ℝ) :=
  ((inst.ν a).prod (inst.ν b)).withDensity (fun p => ENNReal.ofReal (inst.tiltDensity j a b p))

lemma tiltedPairMeas_swap (j b : Fin inst.K) (hbj : b < j) :
    (inst.tiltedPairMeas j j b).map Prod.swap = inst.tiltedPairMeas j b j := by
  ext s hs
  rw [Measure.map_apply measurable_swap hs, tiltedPairMeas, tiltedPairMeas,
      withDensity_apply _ (hs.preimage measurable_swap), withDensity_apply _ hs]
  have hrew : ∀ p : ℝ × ℝ,
      (Prod.swap ⁻¹' s).indicator (fun q => ENNReal.ofReal (inst.tiltDensity j j b q)) p =
        s.indicator (fun q => ENNReal.ofReal (inst.tiltDensity j b j q)) (Prod.swap p) := by
    intro p
    have hdens : inst.tiltDensity j j b p = inst.tiltDensity j b j (Prod.swap p) := by
      unfold tiltDensity
      by_cases hfin : inst.lambdaPair b j ≠ ⊤
      · rw [if_neg (by intro h; exact lt_irrefl _ h.1), if_pos ⟨rfl, hbj, hfin⟩,
            if_pos ⟨hbj, rfl, hfin⟩]; rfl
      · rw [if_neg (by intro h; exact lt_irrefl _ h.1), if_neg (by intro h; exact hfin h.2.2),
            if_neg (by intro h; exact hfin h.2.2), if_neg (by intro h; exact lt_irrefl _ h.2.1)]
    by_cases hp : Prod.swap p ∈ s
    · rw [Set.indicator_of_mem (show p ∈ Prod.swap ⁻¹' s from hp), Set.indicator_of_mem hp, hdens]
    · rw [Set.indicator_of_notMem (show p ∉ Prod.swap ⁻¹' s from hp), Set.indicator_of_notMem hp]
  have hm : Measurable (fun q => ENNReal.ofReal (inst.tiltDensity j b j q)) :=
    ENNReal.measurable_ofReal.comp (inst.measurable_tiltDensity j b j)
  rw [← lintegral_indicator (hs.preimage measurable_swap), lintegral_congr hrew,
      ← lintegral_map (hm.indicator hs) measurable_swap,
      Measure.prod_swap, lintegral_indicator hs]

instance tiltedPairMeas_isProb (j a b : Fin inst.K) :
    IsProbabilityMeasure (inst.tiltedPairMeas j a b) := by
  haveI := inst.hprob a; haveI := inst.hprob b
  constructor
  by_cases h1 : a < j ∧ b = j ∧ inst.lambdaPair a j ≠ ⊤
  · rcases h1 with ⟨haj, hbj, hfin⟩
    subst hbj
    rw [tiltedPairMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hrew : (fun p : ℝ × ℝ => ENNReal.ofReal (inst.tiltDensity b a b p)) =
        fun p => ENNReal.ofReal (Real.exp (-(inst.d * (inst.lambdaPair a b).toReal / 2) * (p.1 - p.2))) := by
      funext p; unfold tiltDensity uTilt; rw [if_pos ⟨haj, rfl, hfin⟩, if_pos ⟨haj, hfin⟩]
    rw [hrew, ← ofReal_integral_eq_lintegral_ofReal (inst.integrable_exp_pair a b _)
          (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    change ENNReal.ofReal (inst.pairMGF a b (inst.d * (inst.lambdaPair a b).toReal / 2)) = 1
    rw [(inst.pairMGF_lambdaPair_eq_one hfin).2, ENNReal.ofReal_one]
  · by_cases h2 : a = j ∧ b < j ∧ inst.lambdaPair b j ≠ ⊤
    · rcases h2 with ⟨haj, hbj, hfin⟩
      subst haj
      have hswap := inst.tiltedPairMeas_swap a b hbj
      have h1_bj : inst.tiltedPairMeas a b a Set.univ = 1 := by
        rw [tiltedPairMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        have hrew : (fun p : ℝ × ℝ => ENNReal.ofReal (inst.tiltDensity a b a p)) =
            fun p => ENNReal.ofReal (Real.exp (-(inst.d * (inst.lambdaPair b a).toReal / 2) * (p.1 - p.2))) := by
          funext p; unfold tiltDensity uTilt; rw [if_pos ⟨hbj, rfl, hfin⟩, if_pos ⟨hbj, hfin⟩]
        rw [hrew, ← ofReal_integral_eq_lintegral_ofReal (inst.integrable_exp_pair b a _)
              (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
        change ENNReal.ofReal (inst.pairMGF b a (inst.d * (inst.lambdaPair b a).toReal / 2)) = 1
        rw [(inst.pairMGF_lambdaPair_eq_one hfin).2, ENNReal.ofReal_one]
      have hmap : ((inst.tiltedPairMeas a a b).map Prod.swap) Set.univ =
          inst.tiltedPairMeas a a b Set.univ := by
        rw [Measure.map_apply measurable_swap MeasurableSet.univ]; rfl
      rw [← hmap, hswap, h1_bj]
    · rw [tiltedPairMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hrew : (fun p : ℝ × ℝ => ENNReal.ofReal (inst.tiltDensity j a b p)) = fun _ => 1 := by
        funext p; unfold tiltDensity; rw [if_neg h1, if_neg h2, ENNReal.ofReal_one]
      rw [hrew, lintegral_const, measure_univ, one_mul]

lemma tiltedPairMeas_ae_mem_Icc (j a b : Fin inst.K) :
    ∀ᵐ p : ℝ × ℝ ∂(inst.tiltedPairMeas j a b), p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (-1) 1 :=
  ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp (inst.ae_prod_mem_Icc a b)))

def tiltedStepKernel (j : Fin inst.K) : Kernel (Fin inst.K → ℝ) (Step inst.K) :=
  inst.weightedStepKernel inst.pairProb (inst.tiltedPairMeas j) inst.measurable_pairProb

instance tiltedStepKernel_isMarkov (j : Fin inst.K) :
    IsMarkovKernel (inst.tiltedStepKernel j) :=
  inst.weightedStepKernel_isMarkov _ _
    (fun θ a b => inst.pairProb_nonneg θ a b)
    (fun θ => inst.sum_pairProb θ)
    _ (fun a b => inst.tiltedPairMeas_isProb j a b)

def tiltedMeasure (j : Fin inst.K) (θ₀ : Fin inst.K → ℝ) : Measure (ℕ → Step inst.K) :=
  inst.mcMeasure (inst.tiltedStepKernel j) θ₀

instance tiltedMeasure_isProb (j : Fin inst.K) (θ₀ : Fin inst.K → ℝ) :
    IsProbabilityMeasure (inst.tiltedMeasure j θ₀) :=
  inst.mcMeasure_isProb (inst.tiltedStepKernel j) θ₀

lemma tiltedStep_valid (j : Fin inst.K) (θ : Fin inst.K → ℝ) :
    inst.tiltedStepKernel j θ {z | inst.ValidStep z}ᶜ = 0 := by
  change inst.weightedStepMeasure _ _ θ _ = 0
  rw [inst.weightedStepMeasure_apply]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  have hzero : ((Measure.dirac (a, b)).prod (inst.tiltedPairMeas j a b))
      {z : Step inst.K | inst.ValidStep z}ᶜ = 0 := by
    rw [dirac_prod_eq_map, Measure.map_apply measurable_prodMk_left inst.measurableSet_validStep.compl]
    exact ae_iff.mp (inst.tiltedPairMeas_ae_mem_Icc j a b)
  rw [hzero, mul_zero]

lemma tilted_ae_validTraj (j : Fin inst.K) (θ₀ : Fin inst.K → ℝ) :
    ∀ᵐ ω ∂(inst.tiltedMeasure j θ₀), inst.ValidTraj ω :=
  inst.mc_ae_validTraj (inst.tiltedStepKernel j) (inst.tiltedStep_valid j) θ₀

-- One-step likelihood ratio
def stepLR (j : Fin inst.K) (z : Step inst.K) : ℝ :=
  Real.exp (-∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j),
    if inst.isUnorderedPair i j z then
      ((inst.lambdaPair i j).toReal / inst.η) * inst.stepDelta z i
    else 0)

lemma stepLR_pos (j : Fin inst.K) (z : Step inst.K) : 0 < inst.stepLR j z := Real.exp_pos _

lemma measurable_stepLR (j : Fin inst.K) : Measurable (inst.stepLR j) := by
  unfold stepLR
  refine Real.measurable_exp.comp (Finset.measurable_sum _ fun i _ => ?_).neg
  have hm_pair : MeasurableSet {z : Step inst.K | inst.isUnorderedPair i j z} :=
    (((measurableSet_singleton i).preimage (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_singleton j).preimage (measurable_snd.comp measurable_fst))).union
      (((measurableSet_singleton j).preimage (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_singleton i).preimage (measurable_snd.comp measurable_fst)))
  exact Measurable.ite hm_pair (measurable_const.mul (inst.measurable_stepDelta i)) measurable_const

lemma stepLR_eq_tiltDensity {j a b : Fin inst.K}
    (hfin : ∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤) (hab : a ≠ b) (p : ℝ × ℝ) :
    inst.stepLR j ((a, b), p) = inst.tiltDensity j a b p := by
  unfold stepLR tiltDensity uTilt
  by_cases h1 : a < j ∧ b = j
  · rcases h1 with ⟨haj, hbj⟩
    subst hbj
    have hfa := hfin a haj
    rw [if_pos ⟨haj, rfl, hfa⟩, if_pos ⟨haj, hfa⟩]
    congr 1
    have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < b),
        (if inst.isUnorderedPair i b ((a, b), p) then
          ((inst.lambdaPair i b).toReal / inst.η) * inst.stepDelta ((a, b), p) i else 0) =
        if i = a then ((inst.lambdaPair a b).toReal / inst.η) * (inst.s * (p.1 - p.2)) else 0 := by
      intro i hi
      by_cases hia : i = a
      · subst hia; rw [if_pos (Or.inl ⟨rfl, rfl⟩), if_pos rfl]; unfold stepDelta; simp [hab]
      · rw [if_neg hia, if_neg]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hia h1.symm
        · exact hab h1
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ a, haj⟩)]
    unfold s; field_simp [inst.hη_pos.ne']
  · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩)]
    by_cases h2 : a = j ∧ b < j
    · rcases h2 with ⟨haj, hbj⟩
      subst haj
      have hfb := hfin b hbj
      rw [if_pos ⟨rfl, hbj, hfb⟩, if_pos ⟨hbj, hfb⟩]
      congr 1
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < a),
          (if inst.isUnorderedPair i a ((a, b), p) then
            ((inst.lambdaPair i a).toReal / inst.η) * inst.stepDelta ((a, b), p) i else 0) =
          if i = b then ((inst.lambdaPair b a).toReal / inst.η) * (-inst.s * (p.1 - p.2)) else 0 := by
        intro i hi
        have hia : i < a := (Finset.mem_filter.mp hi).2
        by_cases hib : i = b
        · subst hib; rw [if_pos (Or.inr ⟨rfl, rfl⟩), if_pos rfl]; unfold stepDelta; simp [Ne.symm hab]
        · rw [if_neg hib, if_neg]
          rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact (ne_of_lt hia) h1.symm
          · exact hib h2.symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
          if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbj⟩)]
      unfold s; field_simp [inst.hη_pos.ne']; ring
    · rw [if_neg (fun h => h2 ⟨h.1, h.2.1⟩)]
      have hsum0 : ∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j),
          (if inst.isUnorderedPair i j ((a, b), p) then
            ((inst.lambdaPair i j).toReal / inst.η) * inst.stepDelta ((a, b), p) i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hij : i < j := (Finset.mem_filter.mp hi).2
        rw [if_neg]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h1 ⟨hij, rfl⟩
        · exact h2 ⟨rfl, hij⟩
      rw [hsum0, neg_zero, Real.exp_zero]

lemma one_step_radon_nikodym {j : Fin inst.K}
    (hfin : ∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤)
    (θ : Fin inst.K → ℝ) {f : Step inst.K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(inst.tiltedStepKernel j θ) =
      ∫⁻ z, ENNReal.ofReal (inst.stepLR j z) * f z ∂(inst.jumpStepKernel θ) := by
  have hm_prod : Measurable (fun z : Step inst.K => ENNReal.ofReal (inst.stepLR j z) * f z) :=
    (ENNReal.measurable_ofReal.comp (inst.measurable_stepLR j)).mul hf
  rw [tiltedStepKernel, jumpStepKernel, inst.weightedStepKernel_apply, inst.weightedStepKernel_apply,
      inst.lintegral_weightedStepMeasure _ _ (fun a b => inst.tiltedPairMeas_isProb j a b) θ hf,
      inst.lintegral_weightedStepMeasure _ _ (fun _ _ => inferInstance) θ hm_prod]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst hab; simp [pairProb]
  · congr 1
    have hm_d : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (inst.tiltDensity j a b p)) :=
      ENNReal.measurable_ofReal.comp (inst.measurable_tiltDensity j a b)
    have hf_ab : Measurable (fun p : ℝ × ℝ => f ((a, b), p)) :=
      hf.comp measurable_prodMk_left
    rw [tiltedPairMeas, lintegral_withDensity_eq_lintegral_mul _ hm_d hf_ab]
    refine lintegral_congr fun p => ?_
    simp only [Pi.mul_apply, inst.stepLR_eq_tiltDensity hfin hab p]

-- Lemma 4.2 (finite-horizon prefix form)
lemma tilted_radon_nikodym_prefix {j : Fin inst.K}
    (hfin : ∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤)
    (θ₀ : Fin inst.K → ℝ) (N : ℕ)
    {F : (Π _ : Finset.Iic N, Step inst.K) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (Preorder.frestrictLe N ω) ∂(inst.tiltedMeasure j θ₀) =
      ∫⁻ ω, (∏ k ∈ Finset.range N, ENNReal.ofReal (inst.stepLR j (ω (k + 1)))) *
          F (Preorder.frestrictLe N ω) ∂(inst.jumpMeasure θ₀) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, one_mul]
    have h0 : ∀ (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K)) [IsMarkovKernel stepK],
        ∫⁻ ω, F (Preorder.frestrictLe 0 ω) ∂(inst.mcMeasure stepK θ₀) =
          ∫⁻ h, F h ∂(inst.mcPartialTraj stepK θ₀ 0 0 (fun _ => inst.defaultStep)) := by
      intro stepK _
      rw [← inst.mc_map_frestrictLe stepK θ₀ 0, lintegral_map hF (Preorder.measurable_frestrictLe 0)]
    rw [tiltedMeasure, jumpMeasure, h0, h0]
    simp [mcPartialTraj]
  | succ N ih =>
    rw [tiltedMeasure, inst.mc_lintegral_succ (inst.tiltedStepKernel j) θ₀ N hF]
    have hstep_eq : ∀ ω : ℕ → Step inst.K,
        ∫⁻ z, F (snocIic (Preorder.frestrictLe N ω) z)
          ∂(inst.tiltedStepKernel j (inst.trajTheta θ₀ ω N)) =
        ∫⁻ z, ENNReal.ofReal (inst.stepLR j z) * F (snocIic (Preorder.frestrictLe N ω) z)
          ∂(inst.jumpStepKernel (inst.trajTheta θ₀ ω N)) := fun ω =>
      inst.one_step_radon_nikodym hfin _ (hF.comp (measurable_snocIic_right _))
    simp_rw [hstep_eq]
    let G : (Π _ : Finset.Iic N, Step inst.K) → ℝ≥0∞ := fun h =>
      ∫⁻ z, ENNReal.ofReal (inst.stepLR j z) * F (snocIic h z)
        ∂(inst.jumpStepKernel (inst.prefixTheta θ₀ N h))
    have hG_meas : Measurable G := by
      have hkern : Measurable (fun p : (Π _ : Finset.Iic N, Step inst.K) × Step inst.K =>
          ENNReal.ofReal (inst.stepLR j p.2) * F (snocIic p.1 p.2)) :=
        ((ENNReal.measurable_ofReal.comp (inst.measurable_stepLR j)).comp measurable_snd).mul
          (hF.comp measurable_snocIic)
      change Measurable (fun h =>
        ∫⁻ z, ENNReal.ofReal (inst.stepLR j z) * F (snocIic h z)
          ∂(inst.trajKernel inst.jumpStepKernel θ₀ N h))
      exact Measurable.lintegral_kernel_prod_right hkern
    have hrewG : ∀ ω : ℕ → Step inst.K,
        (∫⁻ z, ENNReal.ofReal (inst.stepLR j z) * F (snocIic (Preorder.frestrictLe N ω) z)
          ∂(inst.jumpStepKernel (inst.trajTheta θ₀ ω N))) = G (Preorder.frestrictLe N ω) := fun ω => by
      dsimp only [G]; rw [inst.prefixTheta_frestrictLe]
    simp_rw [hrewG]
    rw [← tiltedMeasure, ih hG_meas]
    let H : (Π _ : Finset.Iic (N + 1), Step inst.K) → ℝ≥0∞ := fun h =>
      (∏ k : Fin (N + 1),
        ENNReal.ofReal (inst.stepLR j (h ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩))) * F h
    have hH_meas : Measurable H :=
      (Finset.measurable_prod Finset.univ fun k _ =>
        (ENNReal.measurable_ofReal.comp (inst.measurable_stepLR j)).comp
          (measurable_pi_apply (⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩ : Finset.Iic (N + 1)))).mul hF
    have hH_rhs : ∫⁻ ω, (∏ k ∈ Finset.range (N + 1), ENNReal.ofReal (inst.stepLR j (ω (k + 1)))) *
          F (Preorder.frestrictLe (N + 1) ω) ∂(inst.jumpMeasure θ₀) =
        ∫⁻ ω, H (Preorder.frestrictLe (N + 1) ω) ∂(inst.jumpMeasure θ₀) := by
      refine lintegral_congr fun ω => ?_
      dsimp only [H]
      rw [← Fin.prod_univ_eq_prod_range (fun k => ENNReal.ofReal (inst.stepLR j (ω (k + 1)))) (N + 1)]
      rfl
    rw [hH_rhs, jumpMeasure, inst.mc_lintegral_succ inst.jumpStepKernel θ₀ N hH_meas]
    refine lintegral_congr fun ω => ?_
    dsimp only [G]
    rw [inst.prefixTheta_frestrictLe]
    have hmz : Measurable (fun z : Step inst.K =>
        ENNReal.ofReal (inst.stepLR j z) * F (snocIic (Preorder.frestrictLe N ω) z)) :=
      (ENNReal.measurable_ofReal.comp (inst.measurable_stepLR j)).mul
        (hF.comp (measurable_snocIic_right _))
    rw [← lintegral_const_mul _ hmz]
    refine lintegral_congr fun z => ?_
    dsimp only [H]
    rw [Fin.prod_univ_castSucc]
    have hnot : ¬ (N + 1 ≤ N) := by omega
    have hlast_sn : snocIic (Preorder.frestrictLe N ω) z ⟨N + 1, Finset.mem_Iic.mpr le_rfl⟩ = z := by
      simp [snocIic, hnot]
    have hinit : ∏ k : Fin N, ENNReal.ofReal (inst.stepLR j
          (snocIic (Preorder.frestrictLe N ω) z ⟨k.1 + 1, Finset.mem_Iic.mpr (Nat.lt_succ_of_lt k.2)⟩)) =
        ∏ k ∈ Finset.range N, ENNReal.ofReal (inst.stepLR j (ω (k + 1))) := by
      rw [← Fin.prod_univ_eq_prod_range (fun k => ENNReal.ofReal (inst.stepLR j (ω (k + 1)))) N]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hle : k.1 + 1 ≤ N := k.2
      simp [snocIic, hle, Preorder.frestrictLe]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [hinit, hlast_sn, mul_assoc]

-- Lemma 4.2 (stopped event comparison form, directly ready for Lemma 4.3(f))
lemma tilted_radon_nikodym_stop_bound {j : Fin inst.K}
    (hfin : ∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤)
    (θ₀ : Fin inst.K → ℝ) {N : ℕ}
    (τ : AdaptedStop inst.K N)
    (A : Set (ℕ → Step inst.K))
    (Apref : ∀ m : ℕ, Set (Π _ : Finset.Iic m, Step inst.K))
    (hA_meas : ∀ m ≤ N, MeasurableSet (Apref m))
    (hA_eq : ∀ m ≤ N, ∀ ω, (τ.toFun ω = m ∧ ω ∈ A) ↔ Preorder.frestrictLe m ω ∈ Apref m)
    {L : ℝ} (hL_pos : 0 < L)
    (hLR_le : ∀ ω ∈ A, ∏ k ∈ Finset.range (τ.toFun ω), inst.stepLR j (ω (k + 1)) ≤ L) :
    ENNReal.ofReal L⁻¹ * inst.tiltedMeasure j θ₀ A ≤ inst.jumpMeasure θ₀ A := by
  have hpart : ∀ μ : Measure (ℕ → Step inst.K),
      (∀ m ≤ N, MeasurableSet ((Preorder.frestrictLe (π := fun _ => Step inst.K) m) ⁻¹' Apref m)) →
      μ A = ∑ m ∈ Finset.range (N + 1),
        μ ((Preorder.frestrictLe (π := fun _ => Step inst.K) m) ⁻¹' Apref m) := by
    intro μ hms
    have hdisj : Set.PairwiseDisjoint (Finset.range (N + 1) : Set ℕ)
        (fun m => (Preorder.frestrictLe (π := fun _ => Step inst.K) m) ⁻¹' Apref m) := by
      intro m1 hm1 m2 hm2 hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      have hm1' : m1 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_coe.mp hm1 |> Finset.mem_range.mp)
      have hm2' : m2 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_coe.mp hm2 |> Finset.mem_range.mp)
      have e1 := ((hA_eq m1 hm1' ω).mpr h1).1
      have e2 := ((hA_eq m2 hm2' ω).mpr h2).1
      exact hne (e1.symm.trans e2)
    have hunion : A = ⋃ m ∈ Finset.range (N + 1),
        (Preorder.frestrictLe (π := fun _ => Step inst.K) m) ⁻¹' Apref m := by
      ext ω
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_preimage]
      constructor
      · intro hA
        exact ⟨τ.toFun ω, Nat.lt_succ_of_le (τ.le_bound ω),
          (hA_eq (τ.toFun ω) (τ.le_bound ω) ω).mp ⟨rfl, hA⟩⟩
      · rintro ⟨m, hm, hmem⟩
        exact ((hA_eq m (Nat.lt_succ_iff.mp hm) ω).mpr hmem).2
    rw [hunion, measure_biUnion_finset hdisj (fun m hm => hms m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))]
  have hms : ∀ m ≤ N, MeasurableSet ((Preorder.frestrictLe (π := fun _ => Step inst.K) m) ⁻¹' Apref m) :=
    fun m hm => (hA_meas m hm).preimage (Preorder.measurable_frestrictLe m)
  rw [hpart (inst.tiltedMeasure j θ₀) hms, hpart (inst.jumpMeasure θ₀) hms, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hpiece : inst.tiltedMeasure j θ₀ ((Preorder.frestrictLe m) ⁻¹' Apref m) ≤
      ENNReal.ofReal L * inst.jumpMeasure θ₀ ((Preorder.frestrictLe m) ⁻¹' Apref m) := by
    rw [← lintegral_indicator_one (hms m hmN), ← lintegral_indicator_one (hms m hmN)]
    have hfun : ((Preorder.frestrictLe m) ⁻¹' Apref m).indicator (1 : (ℕ → Step inst.K) → ℝ≥0∞) =
        fun ω => (Apref m).indicator (1 : (Π _ : Finset.Iic m, Step inst.K) → ℝ≥0∞)
          (Preorder.frestrictLe m ω) := by
      funext ω
      by_cases h : Preorder.frestrictLe m ω ∈ Apref m
      · rw [Set.indicator_of_mem (show ω ∈ _ from h), Set.indicator_of_mem h]; rfl
      · rw [Set.indicator_of_notMem (show ω ∉ _ from h), Set.indicator_of_notMem h]
    rw [hfun]
    dsimp only
    have hApref_meas : Measurable
        ((Apref m).indicator (1 : (Π _ : Finset.Iic m, Step inst.K) → ℝ≥0∞)) :=
      measurable_const.indicator (hA_meas m hmN)
    have hpre_meas : Measurable
        (fun ω : ℕ → Step inst.K =>
          (Apref m).indicator (1 : (Π _ : Finset.Iic m, Step inst.K) → ℝ≥0∞)
            (Preorder.frestrictLe m ω)) :=
      hApref_meas.comp (Preorder.measurable_frestrictLe m)
    rw [inst.tilted_radon_nikodym_prefix hfin θ₀ m hApref_meas,
        ← lintegral_const_mul _ hpre_meas]
    refine lintegral_mono fun ω => ?_
    by_cases h : Preorder.frestrictLe m ω ∈ Apref m
    · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one, mul_one]
      have ⟨hτm, hAω⟩ := (hA_eq m hmN ω).mpr h
      rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => (inst.stepLR_pos j _).le)]
      exact ENNReal.ofReal_le_ofReal (hτm ▸ hLR_le ω hAω)
    · rw [Set.indicator_of_notMem h, mul_zero, mul_zero]
  calc ENNReal.ofReal L⁻¹ * inst.tiltedMeasure j θ₀ ((Preorder.frestrictLe m) ⁻¹' Apref m)
      ≤ ENNReal.ofReal L⁻¹ * (ENNReal.ofReal L * inst.jumpMeasure θ₀ ((Preorder.frestrictLe m) ⁻¹' Apref m)) :=
        mul_le_mul_left' hpiece _
    _ = (ENNReal.ofReal L⁻¹ * ENNReal.ofReal L) *
          inst.jumpMeasure θ₀ ((Preorder.frestrictLe m) ⁻¹' Apref m) := (mul_assoc _ _ _).symm
    _ = inst.jumpMeasure θ₀ ((Preorder.frestrictLe m) ⁻¹' Apref m) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hL_pos.le), inv_mul_cancel₀ hL_pos.ne',
            ENNReal.ofReal_one, one_mul]

-- Section 4.2b: Tilted Mean Gaps and One-Step Hoeffding / Drift Bounds

def tiltedDelta (j a : Fin inst.K) : ℝ :=
  if a < j then ∫ p : ℝ × ℝ, (p.2 - p.1) ∂(inst.tiltedPairMeas j a j)
  else inst.armMean j - inst.armMean a

lemma tiltedDelta_eq_integral {j a : Fin inst.K} (haj : a ≠ j) :
    inst.tiltedDelta j a = ∫ p : ℝ × ℝ, (p.2 - p.1) ∂(inst.tiltedPairMeas j a j) := by
  unfold tiltedDelta
  rcases lt_or_gt_of_ne haj with hlt | hgt
  · rw [if_pos hlt]
  · rw [if_neg (not_lt.mpr hgt.le)]
    have hdens : (fun p : ℝ × ℝ => ENNReal.ofReal (inst.tiltDensity j a j p)) = (1 : ℝ × ℝ → ℝ≥0∞) := by
      funext p; unfold tiltDensity
      rw [if_neg (fun h => not_lt.mpr hgt.le h.1), if_neg (fun h => haj h.1), ENNReal.ofReal_one]; rfl
    have hmeas_eq : inst.tiltedPairMeas j a j = (inst.ν a).prod (inst.ν j) := by
      unfold tiltedPairMeas; rw [hdens, withDensity_one]
    rw [hmeas_eq, integral_sub (inst.integrable_snd_prod a j) (inst.integrable_fst_prod a j)]
    haveI := inst.hprob a; haveI := inst.hprob j
    rw [integral_prod _ (inst.integrable_snd_prod a j),
        integral_prod _ (inst.integrable_fst_prod a j)]
    simp [armMean]

lemma tiltedDelta_pos {j : Fin inst.K}
    (hfin : ∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤)
    {a : Fin inst.K} (haj : a ≠ j) :
    0 < inst.tiltedDelta j a := by
  unfold tiltedDelta
  rcases lt_or_gt_of_ne haj with hlt | hgt
  · rw [if_pos hlt]
    unfold tiltedPairMeas
    have hflt : ∀ᵐ p : ℝ × ℝ ∂((inst.ν a).prod (inst.ν j)),
        ENNReal.ofReal (inst.tiltDensity j a j p) < ⊤ :=
      Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    have hm_d : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (inst.tiltDensity j a j p)) :=
      ENNReal.measurable_ofReal.comp (inst.measurable_tiltDensity j a j)
    rw [integral_withDensity_eq_integral_toReal_smul hm_d hflt]
    have hrew : (fun p : ℝ × ℝ => (ENNReal.ofReal (inst.tiltDensity j a j p)).toReal • (p.2 - p.1)) =
        fun p => (p.2 - p.1) *
          Real.exp (-(inst.d * (inst.lambdaPair a j).toReal / 2) * (p.1 - p.2)) := by
      funext p
      rw [ENNReal.toReal_ofReal (inst.tiltDensity_pos j a j p).le, smul_eq_mul, mul_comm]
      unfold tiltDensity uTilt
      rw [if_pos ⟨hlt, rfl, hfin a hlt⟩, if_pos ⟨hlt, hfin a hlt⟩]
    rw [hrew]
    exact inst.tilted_mean_gap_pos hlt (hfin a hlt)
  · rw [if_neg (not_lt.mpr hgt.le)]
    exact sub_pos.mpr (inst.hmean hgt)

lemma tiltedDelta_le_two {j : Fin inst.K}
    {a : Fin inst.K} (haj : a ≠ j) :
    inst.tiltedDelta j a ≤ 2 := by
  rw [inst.tiltedDelta_eq_integral haj]
  have hint : Integrable (fun p : ℝ × ℝ => p.2 - p.1) (inst.tiltedPairMeas j a j) := by
    refine Integrable.of_bound (continuous_snd.sub continuous_fst).aestronglyMeasurable 2 ?_
    filter_upwards [inst.tiltedPairMeas_ae_mem_Icc j a j] with p hp
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  calc ∫ p : ℝ × ℝ, (p.2 - p.1) ∂(inst.tiltedPairMeas j a j)
      ≤ ∫ _ : ℝ × ℝ, (2 : ℝ) ∂(inst.tiltedPairMeas j a j) := by
        refine integral_mono_ae hint (integrable_const 2) ?_
        filter_upwards [inst.tiltedPairMeas_ae_mem_Icc j a j] with p hp
        linarith [hp.1.1, hp.2.2]
    _ = 2 := by simp

def tiltedDeltaMin (j : Fin inst.K) : ℝ :=
  (Finset.univ.erase j).inf' (inst.erase_univ_nonempty j) (inst.tiltedDelta j)

lemma tiltedDeltaMin_le {j a : Fin inst.K} (haj : a ≠ j) :
    inst.tiltedDeltaMin j ≤ inst.tiltedDelta j a :=
  Finset.inf'_le _ (Finset.mem_erase.mpr ⟨haj, Finset.mem_univ a⟩)

lemma tiltedDeltaMin_pos {j : Fin inst.K}
    (hfin : ∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤) :
    0 < inst.tiltedDeltaMin j := by
  unfold tiltedDeltaMin
  rw [Finset.lt_inf'_iff]
  intro a ha
  exact inst.tiltedDelta_pos hfin (Finset.mem_erase.mp ha).1

lemma tiltedDeltaMin_le_two {j : Fin inst.K} :
    inst.tiltedDeltaMin j ≤ 2 := by
  obtain ⟨a, ha⟩ := inst.erase_univ_nonempty j
  exact le_trans (inst.tiltedDeltaMin_le (Finset.mem_erase.mp ha).1)
    (inst.tiltedDelta_le_two (Finset.mem_erase.mp ha).1)

def cMinTilt (j : Fin inst.K) : ℝ :=
  inst.s * inst.tiltedDeltaMin j / inst.B ^ 2

lemma cMinTilt_pos {j : Fin inst.K}
    (hfin : ∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤) :
    0 < inst.cMinTilt j := by
  unfold cMinTilt
  have := inst.s_pos; have := inst.tiltedDeltaMin_pos hfin; have := inst.B_pos; positivity

-- One-step Hoeffding MGF bound for Lemma 4.3(a) under tiltedStepKernel j
lemma tiltedStep_arm_mgf_le_one {j : Fin inst.K}
    (hfin : ∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤)
    {a : Fin inst.K} (haj : a ≠ j) (θ : Fin inst.K → ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (inst.cMinTilt j *
      (if inst.isUnorderedPair a j z then inst.stepDelta z a else 0)))
      ∂(inst.tiltedStepKernel j θ) ≤ 1 := by
  have hm_pair : MeasurableSet {z : Step inst.K | inst.isUnorderedPair a j z} :=
    (((measurableSet_singleton a).preimage (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_singleton j).preimage (measurable_snd.comp measurable_fst))).union
      (((measurableSet_singleton j).preimage (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_singleton a).preimage (measurable_snd.comp measurable_fst)))
  have hmeas : Measurable (fun z : Step inst.K =>
      ENNReal.ofReal (Real.exp (inst.cMinTilt j *
        (if inst.isUnorderedPair a j z then inst.stepDelta z a else 0)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (Measurable.ite hm_pair (inst.measurable_stepDelta a) measurable_const)))
  rw [tiltedStepKernel, inst.weightedStepKernel_apply,
      inst.lintegral_weightedStepMeasure _ _ (fun r t => inst.tiltedPairMeas_isProb j r t) θ hmeas]
  -- Core 1-pair Hoeffding bound on tiltedPairMeas j a j for X(p) = s * (p.1 - p.2)
  have hpair_aj : ∫⁻ p : ℝ × ℝ,
      ENNReal.ofReal (Real.exp (inst.cMinTilt j * (inst.s * (p.1 - p.2))))
      ∂(inst.tiltedPairMeas j a j) ≤ 1 := by
    let X : ℝ × ℝ → ℝ := fun p => inst.s * (p.1 - p.2)
    have hX_meas : Measurable X := measurable_const.mul (measurable_fst.sub measurable_snd)
    have hX_bdd : ∀ᵐ p : ℝ × ℝ ∂(inst.tiltedPairMeas j a j), X p ∈ Set.Icc (-inst.B) inst.B := by
      filter_upwards [inst.tiltedPairMeas_ae_mem_Icc j a j] with p hp
      dsimp only [X]
      have hB2s : inst.B = 2 * inst.s := by unfold B s; ring
      rw [hB2s]
      constructor <;> nlinarith [inst.s_pos, hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
      (μ := inst.tiltedPairMeas j a j) (X := X) (a := -inst.B) (b := inst.B)
      hX_meas.aemeasurable hX_bdd
    have hmgf := hsg.mgf_le (inst.cMinTilt j)
    rw [ProbabilityTheory.mgf] at hmgf
    have hmean_eq : ∫ p : ℝ × ℝ, X p ∂(inst.tiltedPairMeas j a j) = -inst.s * inst.tiltedDelta j a := by
      rw [inst.tiltedDelta_eq_integral haj]
      have hrew : X = fun p : ℝ × ℝ => (-inst.s) * (p.2 - p.1) := by funext p; dsimp only [X]; ring
      rw [hrew, integral_const_mul]
    have hmean_le : ∫ p : ℝ × ℝ, X p ∂(inst.tiltedPairMeas j a j) ≤ -inst.s * inst.tiltedDeltaMin j := by
      rw [hmean_eq]; nlinarith [inst.s_pos, inst.tiltedDeltaMin_le haj]
    set m := ∫ p : ℝ × ℝ, X p ∂(inst.tiltedPairMeas j a j)
    have hint_cen : Integrable (fun p => Real.exp (inst.cMinTilt j * (X p - m)))
        (inst.tiltedPairMeas j a j) := hsg.integrable_exp_mul (inst.cMinTilt j)
    have hfac : (fun p => Real.exp (inst.cMinTilt j * X p)) =
        fun p => Real.exp (inst.cMinTilt j * m) * Real.exp (inst.cMinTilt j * (X p - m)) := by
      funext p; rw [← Real.exp_add]; congr 1; ring
    have hint : Integrable (fun p => Real.exp (inst.cMinTilt j * X p))
        (inst.tiltedPairMeas j a j) := by rw [hfac]; exact hint_cen.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ => (Real.exp_pos _).le), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hfac, integral_const_mul]
    have hvar : (((‖inst.B - -inst.B‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * (inst.cMinTilt j) ^ 2 / 2 =
        inst.B ^ 2 * (inst.cMinTilt j) ^ 2 / 2 := by
      push_cast; rw [Real.norm_eq_abs, abs_of_pos (by linarith [inst.B_pos])]; ring
    rw [hvar] at hmgf
    calc Real.exp (inst.cMinTilt j * m) * ∫ p, Real.exp (inst.cMinTilt j * (X p - m)) ∂(inst.tiltedPairMeas j a j)
        ≤ Real.exp (inst.cMinTilt j * (-inst.s * inst.tiltedDeltaMin j)) *
            Real.exp (inst.B ^ 2 * (inst.cMinTilt j) ^ 2 / 2) :=
          mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmean_le (inst.cMinTilt_pos hfin).le))
            hmgf (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (-(inst.s ^ 2 * (inst.tiltedDeltaMin j) ^ 2 / (2 * inst.B ^ 2))) := by
          rw [← Real.exp_add]; congr 1; unfold cMinTilt; field_simp [inst.B_pos.ne']; ring
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by
          have := inst.s_pos; have := inst.tiltedDeltaMin_pos hfin; have := inst.B_pos
          exact neg_nonpos.mpr (by positivity))
  -- Also the swapped pair (j, a)
  have hpair_ja : ∫⁻ p : ℝ × ℝ,
      ENNReal.ofReal (Real.exp (inst.cMinTilt j * (inst.s * (p.2 - p.1))))
      ∂(inst.tiltedPairMeas j j a) ≤ 1 := by
    have hswap : (inst.tiltedPairMeas j j a).map Prod.swap = inst.tiltedPairMeas j a j := by
      rcases lt_or_gt_of_ne haj with hlt | hgt
      · exact inst.tiltedPairMeas_swap j a hlt
      · have h1 : inst.tiltedPairMeas j j a = (inst.ν j).prod (inst.ν a) := by
          unfold tiltedPairMeas
          have hd : (fun p : ℝ × ℝ => ENNReal.ofReal (inst.tiltDensity j j a p)) = (1 : ℝ × ℝ → ℝ≥0∞) := by
            funext p; unfold tiltDensity
            rw [if_neg (fun h => lt_irrefl _ h.1), if_neg (fun h => not_lt.mpr hgt.le h.2.1),
                ENNReal.ofReal_one]; rfl
          rw [hd, withDensity_one]
        have h2 : inst.tiltedPairMeas j a j = (inst.ν a).prod (inst.ν j) := by
          unfold tiltedPairMeas
          have hd : (fun p : ℝ × ℝ => ENNReal.ofReal (inst.tiltDensity j a j p)) = (1 : ℝ × ℝ → ℝ≥0∞) := by
            funext p; unfold tiltDensity
            rw [if_neg (fun h => not_lt.mpr hgt.le h.1), if_neg (fun h => haj h.1),
                ENNReal.ofReal_one]; rfl
          rw [hd, withDensity_one]
        rw [h1, h2, Measure.prod_swap]
    have hm1 : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (Real.exp (inst.cMinTilt j * (inst.s * (p.1 - p.2))))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (measurable_const.mul (measurable_fst.sub measurable_snd))))
    have heq : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (inst.cMinTilt j * (inst.s * (p.2 - p.1))))
          ∂(inst.tiltedPairMeas j j a) =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (inst.cMinTilt j * (inst.s * (p.1 - p.2))))
          ∂(inst.tiltedPairMeas j a j) := by
      rw [← hswap, lintegral_map hm1 measurable_swap]; rfl
    rw [heq]; exact hpair_aj
  have hinner_le : ∀ r t : Fin inst.K,
      ENNReal.ofReal (inst.pairProb θ r t) *
        (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (inst.cMinTilt j *
          (if inst.isUnorderedPair a j ((r, t), p) then inst.stepDelta ((r, t), p) a else 0)))
          ∂(inst.tiltedPairMeas j r t)) ≤
      ENNReal.ofReal (inst.pairProb θ r t) := by
    intro r t
    by_cases hrt : r = t
    · subst hrt; simp [pairProb]
    · refine mul_le_of_le_one_right' ?_
      by_cases h1 : r = a ∧ t = j
      · rcases h1 with ⟨rfl, rfl⟩
        have hrew : ∀ p : ℝ × ℝ,
            (if inst.isUnorderedPair r t ((r, t), p) then inst.stepDelta ((r, t), p) r else 0) =
            inst.s * (p.1 - p.2) := fun p => by
          rw [if_pos (Or.inl ⟨rfl, rfl⟩)]; unfold stepDelta; simp [hrt]
        simp_rw [hrew]; exact hpair_aj
      · by_cases h2 : r = j ∧ t = a
        · rcases h2 with ⟨rfl, rfl⟩
          have hrew : ∀ p : ℝ × ℝ,
              (if inst.isUnorderedPair t r ((r, t), p) then inst.stepDelta ((r, t), p) t else 0) =
              inst.s * (p.2 - p.1) := fun p => by
            rw [if_pos (Or.inr ⟨rfl, rfl⟩)]; unfold stepDelta; simp [Ne.symm hrt]; ring
          simp_rw [hrew]; exact hpair_ja
        · have hzero : ∀ p : ℝ × ℝ,
              (if inst.isUnorderedPair a j ((r, t), p) then inst.stepDelta ((r, t), p) a else 0) = 0 :=
            fun p => if_neg (by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact h1 ⟨rfl, rfl⟩; exact h2 ⟨rfl, rfl⟩)
          simp_rw [hzero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, measure_univ, one_mul]
          exact le_rfl
  calc ∑ r : Fin inst.K, ∑ t : Fin inst.K, ENNReal.ofReal (inst.pairProb θ r t) * _
      ≤ ∑ r : Fin inst.K, ∑ t : Fin inst.K, ENNReal.ofReal (inst.pairProb θ r t) :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun t _ => hinner_le r t
    _ = ENNReal.ofReal (∑ r : Fin inst.K, ∑ t : Fin inst.K, inst.pairProb θ r t) := by
        have hrow : ∀ r : Fin inst.K,
            ∑ t : Fin inst.K, ENNReal.ofReal (inst.pairProb θ r t) =
              ENNReal.ofReal (∑ t : Fin inst.K, inst.pairProb θ r t) := fun r =>
          (ENNReal.ofReal_sum_of_nonneg fun t _ => inst.pairProb_nonneg θ r t).symm
        simp_rw [hrow]
        exact (ENNReal.ofReal_sum_of_nonneg fun r _ =>
          Finset.sum_nonneg fun t _ => inst.pairProb_nonneg θ r t).symm
    _ = 1 := by rw [inst.sum_pairProb θ, ENNReal.ofReal_one]

-- One-step drift lower bound for Lemma 4.3(b): D_j(z) := Δθ(j) if j ∈ {I, J} else B
def stepDriftJ (j : Fin inst.K) (z : Step inst.K) : ℝ :=
  if z.1.1 = j ∨ z.1.2 = j then inst.stepDelta z j else inst.B

lemma measurable_stepDriftJ (j : Fin inst.K) : Measurable (inst.stepDriftJ j) := by
  unfold stepDriftJ
  have hm : MeasurableSet {z : Step inst.K | z.1.1 = j ∨ z.1.2 = j} :=
    ((measurableSet_singleton j).preimage (measurable_fst.comp measurable_fst)).union
      ((measurableSet_singleton j).preimage (measurable_snd.comp measurable_fst))
  exact Measurable.ite hm (inst.measurable_stepDelta j) measurable_const

lemma tiltedStep_driftJ_bdd (j : Fin inst.K) (θ : Fin inst.K → ℝ) :
    ∀ᵐ z ∂(inst.tiltedStepKernel j θ), inst.stepDriftJ j z ∈ Set.Icc (-inst.B) inst.B := by
  have hval : ∀ᵐ z ∂(inst.tiltedStepKernel j θ), inst.ValidStep z :=
    ae_iff.mpr (inst.tiltedStep_valid j θ)
  filter_upwards [hval] with z hz
  unfold stepDriftJ
  split_ifs
  · exact abs_le.mp (inst.abs_stepDelta_le hz j)
  · exact ⟨by linarith [inst.B_pos], le_rfl⟩

lemma tiltedStep_driftJ_mean_ge (j : Fin inst.K) (θ : Fin inst.K → ℝ) :
    inst.s * inst.tiltedDeltaMin j ≤ ∫ z, inst.stepDriftJ j z ∂(inst.tiltedStepKernel j θ) := by
  have hint_pair : ∀ r t : Fin inst.K,
      Integrable (fun p : ℝ × ℝ => inst.stepDriftJ j ((r, t), p)) (inst.tiltedPairMeas j r t) := by
    intro r t
    refine Integrable.of_bound
      ((inst.measurable_stepDriftJ j).comp measurable_prodMk_left).aestronglyMeasurable inst.B ?_
    filter_upwards [inst.tiltedPairMeas_ae_mem_Icc j r t] with p hp
    rw [Real.norm_eq_abs]
    unfold stepDriftJ
    split_ifs
    · exact inst.abs_stepDelta_le (z := ((r, t), p)) hp j
    · rw [abs_of_pos inst.B_pos]
  rw [tiltedStepKernel, inst.weightedStepKernel_apply,
      inst.integral_weightedStepMeasure _ _ (fun θ' r t => inst.pairProb_nonneg θ' r t)
        (fun r t => inst.tiltedPairMeas_isProb j r t) θ
        (inst.measurable_stepDriftJ j) hint_pair]
  have hterm_ge : ∀ r t : Fin inst.K,
      inst.pairProb θ r t * (inst.s * inst.tiltedDeltaMin j) ≤
        inst.pairProb θ r t * ∫ p : ℝ × ℝ, inst.stepDriftJ j ((r, t), p) ∂(inst.tiltedPairMeas j r t) := by
    intro r t
    by_cases hrt : r = t
    · subst hrt; simp [pairProb]
    · refine mul_le_mul_of_nonneg_left ?_ (inst.pairProb_nonneg θ r t)
      by_cases h1 : r = j
      · subst h1
        have htj : t ≠ r := Ne.symm hrt
        have hrew : (fun p : ℝ × ℝ => inst.stepDriftJ r ((r, t), p)) =
            fun p => inst.s * (p.1 - p.2) := by
          funext p; unfold stepDriftJ stepDelta; rw [if_pos (Or.inl rfl)]; simp [hrt]
        rw [hrew, integral_const_mul]
        have hswap : (inst.tiltedPairMeas r r t).map Prod.swap = inst.tiltedPairMeas r t r := by
          rcases lt_or_gt_of_ne htj with hlt | hgt
          · exact inst.tiltedPairMeas_swap r t hlt
          · have h1' : inst.tiltedPairMeas r r t = (inst.ν r).prod (inst.ν t) := by
              unfold tiltedPairMeas
              have hd : (fun p : ℝ × ℝ => ENNReal.ofReal (inst.tiltDensity r r t p)) = (1 : ℝ × ℝ → ℝ≥0∞) := by
                funext p; unfold tiltDensity
                rw [if_neg (fun h => lt_irrefl _ h.1), if_neg (fun h => not_lt.mpr hgt.le h.2.1),
                    ENNReal.ofReal_one]; rfl
              rw [hd, withDensity_one]
            have h2' : inst.tiltedPairMeas r t r = (inst.ν t).prod (inst.ν r) := by
              unfold tiltedPairMeas
              have hd : (fun p : ℝ × ℝ => ENNReal.ofReal (inst.tiltDensity r t r p)) = (1 : ℝ × ℝ → ℝ≥0∞) := by
                funext p; unfold tiltDensity
                rw [if_neg (fun h => not_lt.mpr hgt.le h.1), if_neg (fun h => htj h.1),
                    ENNReal.ofReal_one]; rfl
              rw [hd, withDensity_one]
            rw [h1', h2', Measure.prod_swap]
        have hint_sub : ∫ p : ℝ × ℝ, (p.1 - p.2) ∂(inst.tiltedPairMeas r r t) = inst.tiltedDelta r t := by
          rw [inst.tiltedDelta_eq_integral htj, ← hswap,
              integral_map measurable_swap.aemeasurable (continuous_snd.sub continuous_fst).aestronglyMeasurable]
          rfl
        rw [hint_sub]
        exact mul_le_mul_of_nonneg_left (inst.tiltedDeltaMin_le htj) inst.s_pos.le
      · by_cases h2 : t = j
        · subst h2
          have hrew : (fun p : ℝ × ℝ => inst.stepDriftJ t ((r, t), p)) =
              fun p => inst.s * (p.2 - p.1) := by
            funext p; unfold stepDriftJ stepDelta; rw [if_pos (Or.inr rfl)]; simp [Ne.symm hrt]; ring
          rw [hrew, integral_const_mul, ← inst.tiltedDelta_eq_integral h1]
          exact mul_le_mul_of_nonneg_left (inst.tiltedDeltaMin_le h1) inst.s_pos.le
        · have hrew : (fun p : ℝ × ℝ => inst.stepDriftJ j ((r, t), p)) = fun _ => inst.B := by
            funext p; unfold stepDriftJ; rw [if_neg (by tauto)]
          rw [hrew, integral_const]; simp
          have hB2s : inst.B = 2 * inst.s := by unfold B s; ring
          rw [hB2s]
          have := inst.tiltedDeltaMin_le_two (j := j)
          nlinarith [inst.s_pos]
  calc inst.s * inst.tiltedDeltaMin j
      = (∑ r : Fin inst.K, ∑ t : Fin inst.K, inst.pairProb θ r t) * (inst.s * inst.tiltedDeltaMin j) := by
        rw [inst.sum_pairProb θ, one_mul]
    _ = ∑ r : Fin inst.K, ∑ t : Fin inst.K, inst.pairProb θ r t * (inst.s * inst.tiltedDeltaMin j) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => Finset.sum_mul _ _ _
    _ ≤ _ := Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun t _ => hterm_ge r t

end Instance

end

end FrontierRL.TwoDrawPG578

end Stage4a

section Stage4b

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology

namespace FrontierRL.TwoDrawPG578

noncomputable section

namespace Instance

variable (inst : Instance)

-- Section 4.2b: Elementary Pair-Probability, Exponential, and Union-Bound Helpers

lemma pairProb_le_exp_sub {θ : Fin inst.K → ℝ} {a b c : Fin inst.K}
    (hab : a ≠ b) (hac : a ≠ c) :
    inst.pairProb θ a b ≤ Real.exp (θ b - θ c) := by
  rw [inst.pairProb_eq_exp_ratio hab]
  set den : ℝ := ∑ u : Fin inst.K, ∑ v : Fin inst.K, if u ≠ v then Real.exp (θ u + θ v) else 0
  have hden_ge : Real.exp (θ a + θ c) ≤ den := by
    have h1 := Finset.single_le_sum (s := Finset.univ)
      (f := fun u : Fin inst.K => ∑ v : Fin inst.K, if u ≠ v then Real.exp (θ u + θ v) else 0)
      (fun u _ => Finset.sum_nonneg fun v _ => by split_ifs; exact (Real.exp_pos _).le; exact le_rfl)
      (Finset.mem_univ a)
    have h2 := Finset.single_le_sum (s := Finset.univ)
      (f := fun v : Fin inst.K => if a ≠ v then Real.exp (θ a + θ v) else 0)
      (fun v _ => by dsimp only; split_ifs; exact (Real.exp_pos _).le; exact le_rfl)
      (Finset.mem_univ c)
    dsimp only at h2
    rw [if_pos hac] at h2
    exact le_trans h2 h1
  have hden_pos : 0 < den := lt_of_lt_of_le (Real.exp_pos _) hden_ge
  rw [div_le_iff₀ hden_pos]
  calc Real.exp (θ a + θ b)
      = Real.exp (θ b - θ c) * Real.exp (θ a + θ c) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (θ b - θ c) * den := mul_le_mul_of_nonneg_left hden_ge (Real.exp_pos _).le

lemma pairProb_unordered_le_exp_sub {θ : Fin inst.K → ℝ} {b j a : Fin inst.K}
    (hbj : b ≠ j) (haj : a ≠ j) :
    inst.pairProb θ b j + inst.pairProb θ j b ≤ Real.exp (θ b - θ a) := by
  rw [inst.pairProb_eq_exp_ratio hbj, inst.pairProb_eq_exp_ratio hbj.symm]
  set den : ℝ := ∑ u : Fin inst.K, ∑ v : Fin inst.K, if u ≠ v then Real.exp (θ u + θ v) else 0
  have hden_ge : 2 * Real.exp (θ a + θ j) ≤ den := by
    have hrow : ∀ u v : Fin inst.K, u ≠ v →
        Real.exp (θ u + θ v) ≤ ∑ w : Fin inst.K, if u ≠ w then Real.exp (θ u + θ w) else 0 := by
      intro u v huv
      have h := Finset.single_le_sum (s := Finset.univ)
        (f := fun w : Fin inst.K => if u ≠ w then Real.exp (θ u + θ w) else 0)
        (fun w _ => by dsimp only; split_ifs; exact (Real.exp_pos _).le; exact le_rfl)
        (Finset.mem_univ v)
      dsimp only at h
      rwa [if_pos huv] at h
    have hpair_sum :
        (∑ w : Fin inst.K, if a ≠ w then Real.exp (θ a + θ w) else 0) +
        (∑ w : Fin inst.K, if j ≠ w then Real.exp (θ j + θ w) else 0) ≤ den := by
      have hsub : ({a, j} : Finset (Fin inst.K)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun u : Fin inst.K => ∑ v : Fin inst.K, if u ≠ v then Real.exp (θ u + θ v) else 0)
        hsub (fun u _ _ =>
          Finset.sum_nonneg fun v _ => by split_ifs; exact (Real.exp_pos _).le; exact le_rfl)
      rw [Finset.sum_pair haj] at hle
      exact hle
    have h1 := hrow a j haj
    have h2 := hrow j a haj.symm
    have heq : Real.exp (θ j + θ a) = Real.exp (θ a + θ j) := by congr 1; ring
    linarith
  have hden_pos : 0 < den := lt_of_lt_of_le (by positivity) hden_ge
  have hnum : Real.exp (θ b + θ j) / den + Real.exp (θ j + θ b) / den =
      2 * Real.exp (θ b + θ j) / den := by
    have : θ j + θ b = θ b + θ j := add_comm _ _
    rw [this]; ring
  rw [hnum, div_le_iff₀ hden_pos]
  calc 2 * Real.exp (θ b + θ j)
      = Real.exp (θ b - θ a) * (2 * Real.exp (θ a + θ j)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (θ b - θ a) * den := mul_le_mul_of_nonneg_left hden_ge (Real.exp_pos _).le

lemma tiltedStep_avoidJ_le (j : Fin inst.K) (θ : Fin inst.K → ℝ) {C dn : ℝ}
    (hC : 0 < C)
    (hnonj : ∀ a : Fin inst.K, a ≠ j → θ a ≤ -C / 2)
    (hj : 3 * ((inst.K : ℝ) - 1) / 4 * C + dn ≤ θ j) :
    inst.tiltedStepKernel j θ {z : Step inst.K | z.1.1 ≠ j ∧ z.1.2 ≠ j} ≤
      ENNReal.ofReal ((inst.K : ℝ) ^ 2 * Real.exp (-C - dn)) := by
  have hm : MeasurableSet {z : Step inst.K | z.1.1 ≠ j ∧ z.1.2 ≠ j} :=
    ((measurableSet_singleton j).compl.preimage (measurable_fst.comp measurable_fst)).inter
      ((measurableSet_singleton j).compl.preimage (measurable_snd.comp measurable_fst))
  rw [← lintegral_indicator_one hm]
  have hind : Measurable ({z : Step inst.K | z.1.1 ≠ j ∧ z.1.2 ≠ j}.indicator (1 : Step inst.K → ℝ≥0∞)) :=
    measurable_const.indicator hm
  rw [tiltedStepKernel, inst.weightedStepKernel_apply,
      inst.lintegral_weightedStepMeasure _ _ (fun a b => inst.tiltedPairMeas_isProb j a b) θ hind]
  have hK3 : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  have hterm : ∀ a b : Fin inst.K,
      ENNReal.ofReal (inst.pairProb θ a b) *
        ∫⁻ p, ({z : Step inst.K | z.1.1 ≠ j ∧ z.1.2 ≠ j}.indicator (1 : Step inst.K → ℝ≥0∞)) ((a, b), p)
          ∂(inst.tiltedPairMeas j a b) ≤
      ENNReal.ofReal (Real.exp (-C - dn)) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp [pairProb]
    · by_cases hmem : a ≠ j ∧ b ≠ j
      · have hle1 : ∫⁻ p : ℝ × ℝ, ({z : Step inst.K | z.1.1 ≠ j ∧ z.1.2 ≠ j}.indicator (1 : Step inst.K → ℝ≥0∞))
            ((a, b), p) ∂(inst.tiltedPairMeas j a b) ≤ 1 := by
          calc ∫⁻ p : ℝ × ℝ, ({z : Step inst.K | z.1.1 ≠ j ∧ z.1.2 ≠ j}.indicator (1 : Step inst.K → ℝ≥0∞))
                ((a, b), p) ∂(inst.tiltedPairMeas j a b)
              ≤ ∫⁻ _ : ℝ × ℝ, (1 : ℝ≥0∞) ∂(inst.tiltedPairMeas j a b) :=
                lintegral_mono fun p => Set.indicator_apply_le fun _ => le_rfl
            _ = 1 := by simp
        refine le_trans (mul_le_of_le_one_right' hle1) (ENNReal.ofReal_le_ofReal ?_)
        have hp := inst.pairProb_le_exp_sub (θ := θ) hab hmem.1
        refine le_trans hp (Real.exp_le_exp.mpr ?_)
        have hb := hnonj b hmem.2
        nlinarith
      · have hzero : ∀ p : ℝ × ℝ,
            ({z : Step inst.K | z.1.1 ≠ j ∧ z.1.2 ≠ j}.indicator (1 : Step inst.K → ℝ≥0∞)) ((a, b), p) = 0 :=
          fun p => Set.indicator_of_notMem (show ((a, b), p) ∉ {z : Step inst.K | z.1.1 ≠ j ∧ z.1.2 ≠ j} from hmem) _
        simp [hzero]
  calc ∑ a : Fin inst.K, ∑ b : Fin inst.K,
        ENNReal.ofReal (inst.pairProb θ a b) *
          ∫⁻ p, ({z : Step inst.K | z.1.1 ≠ j ∧ z.1.2 ≠ j}.indicator (1 : Step inst.K → ℝ≥0∞)) ((a, b), p)
            ∂(inst.tiltedPairMeas j a b)
      ≤ ∑ _ : Fin inst.K, ∑ _ : Fin inst.K, ENNReal.ofReal (Real.exp (-C - dn)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
    _ = ENNReal.ofReal ((inst.K : ℝ) ^ 2 * Real.exp (-C - dn)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
        congr 1; ring

lemma tiltedStep_unordered_pair_le {j b a : Fin inst.K} (hbj : b ≠ j) (haj : a ≠ j)
    (θ : Fin inst.K → ℝ) :
    inst.tiltedStepKernel j θ {z : Step inst.K | inst.isUnorderedPair b j z} ≤
      ENNReal.ofReal (Real.exp (-(θ a - θ b))) := by
  have hm : MeasurableSet {z : Step inst.K | inst.isUnorderedPair b j z} :=
    (((measurableSet_singleton b).preimage (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_singleton j).preimage (measurable_snd.comp measurable_fst))).union
      (((measurableSet_singleton j).preimage (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_singleton b).preimage (measurable_snd.comp measurable_fst)))
  rw [← lintegral_indicator_one hm]
  have hind : Measurable ({z : Step inst.K | inst.isUnorderedPair b j z}.indicator (1 : Step inst.K → ℝ≥0∞)) :=
    measurable_const.indicator hm
  rw [tiltedStepKernel, inst.weightedStepKernel_apply,
      inst.lintegral_weightedStepMeasure _ _ (fun r t => inst.tiltedPairMeas_isProb j r t) θ hind]
  have hterm : ∀ r t : Fin inst.K,
      ENNReal.ofReal (inst.pairProb θ r t) *
        ∫⁻ p, ({z : Step inst.K | inst.isUnorderedPair b j z}.indicator (1 : Step inst.K → ℝ≥0∞)) ((r, t), p)
          ∂(inst.tiltedPairMeas j r t) =
      if (r = b ∧ t = j) ∨ (r = j ∧ t = b) then ENNReal.ofReal (inst.pairProb θ r t) else 0 := by
    intro r t
    by_cases h : (r = b ∧ t = j) ∨ (r = j ∧ t = b)
    · rw [if_pos h]
      have h1 : ∀ p : ℝ × ℝ,
          ({z : Step inst.K | inst.isUnorderedPair b j z}.indicator (1 : Step inst.K → ℝ≥0∞)) ((r, t), p) = 1 :=
        fun p => Set.indicator_of_mem (show ((r, t), p) ∈ {z : Step inst.K | inst.isUnorderedPair b j z} from h) _
      simp [h1]
    · rw [if_neg h]
      have h0 : ∀ p : ℝ × ℝ,
          ({z : Step inst.K | inst.isUnorderedPair b j z}.indicator (1 : Step inst.K → ℝ≥0∞)) ((r, t), p) = 0 :=
        fun p => Set.indicator_of_notMem (show ((r, t), p) ∉ {z : Step inst.K | inst.isUnorderedPair b j z} from h) _
      simp [h0]
  simp_rw [hterm]
  have hsum_eq :
      (∑ r : Fin inst.K, ∑ t : Fin inst.K,
        if (r = b ∧ t = j) ∨ (r = j ∧ t = b) then ENNReal.ofReal (inst.pairProb θ r t) else 0) =
      ENNReal.ofReal (inst.pairProb θ b j) + ENNReal.ofReal (inst.pairProb θ j b) := by
    have hinner : ∀ r : Fin inst.K,
        (∑ t : Fin inst.K, if (r = b ∧ t = j) ∨ (r = j ∧ t = b) then ENNReal.ofReal (inst.pairProb θ r t) else 0) =
        (if r = b then ENNReal.ofReal (inst.pairProb θ b j) else 0) +
        (if r = j then ENNReal.ofReal (inst.pairProb θ j b) else 0) := by
      intro r
      by_cases hrb : r = b
      · subst hrb
        have hrj : r ≠ j := hbj
        simp only [true_and, hrj, false_and, or_false, ↓reduceIte, add_zero]
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]
      · by_cases hrj : r = j
        · subst hrj
          simp only [hrb, false_and, true_and, false_or, ↓reduceIte, zero_add]
          rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ b)]
        · simp [hrb, hrj]
    simp_rw [hinner, Finset.sum_add_distrib]
    simp
  rw [hsum_eq, ← ENNReal.ofReal_add (inst.pairProb_nonneg θ b j) (inst.pairProb_nonneg θ j b)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle := inst.pairProb_unordered_le_exp_sub (θ := θ) hbj haj
  rwa [show -(θ a - θ b) = θ b - θ a by ring]

lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ h1r]
  have htel : (∑ k ∈ Finset.range N, r ^ k) * (1 - r) = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih]; ring
  rw [htel]
  linarith [pow_nonneg hr0 N]

lemma real_sq_div_two_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by
    have := Real.add_one_le_exp (2 * x); linarith
  have hprod : 1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith
  have hprod2 : 1 ≤ Real.exp (2 * x) * (1 - x) :=
    le_trans hprod (mul_le_mul_of_nonneg_right h1 (by linarith))
  calc Real.exp (-2 * x)
      = Real.exp (-2 * x) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-2 * x) * (Real.exp (2 * x) * (1 - x)) :=
        mul_le_mul_of_nonneg_left hprod2 (Real.exp_pos _).le
    _ = (Real.exp (-2 * x) * Real.exp (2 * x)) * (1 - x) := (mul_assoc _ _ _).symm
    _ = 1 - x := by rw [← Real.exp_add, show -2 * x + 2 * x = 0 by ring, Real.exp_zero, one_mul]

lemma mc_union_step_le
    (stepK : Kernel (Fin inst.K → ℝ) (Step inst.K)) [IsMarkovKernel stepK]
    (θ₀ : Fin inst.K → ℝ) (N : ℕ)
    (A : ∀ k : ℕ, Set (Π _ : Finset.Iic k, Step inst.K))
    (hA_meas : ∀ k, MeasurableSet (A k))
    (E : Set (Step inst.K)) (hE_meas : MeasurableSet E)
    (p : ℕ → ℝ) (hp_nn : ∀ k < N, 0 ≤ p k)
    (hcond : ∀ k < N, ∀ h ∈ A k, stepK (inst.prefixTheta θ₀ k h) E ≤ ENNReal.ofReal (p k)) :
    inst.mcMeasure stepK θ₀
      {ω | ∃ k < N, Preorder.frestrictLe k ω ∈ A k ∧ ω (k + 1) ∈ E} ≤
      ENNReal.ofReal (∑ k ∈ Finset.range N, p k) := by
  have hunion : {ω : ℕ → Step inst.K | ∃ k < N, Preorder.frestrictLe k ω ∈ A k ∧ ω (k + 1) ∈ E} =
      ⋃ k ∈ Finset.range N, {ω : ℕ → Step inst.K | Preorder.frestrictLe k ω ∈ A k ∧ ω (k + 1) ∈ E} := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range]; tauto
  rw [hunion, ENNReal.ofReal_sum_of_nonneg (fun k hk => hp_nn k (Finset.mem_range.mp hk))]
  refine le_trans (measure_biUnion_finset_le _ _) (Finset.sum_le_sum fun k hk => ?_)
  have hkN : k < N := Finset.mem_range.mp hk
  let S : Set (Π _ : Finset.Iic (k + 1), Step inst.K) :=
    {h | prefixRestrict (Nat.le_succ k) h ∈ A k ∧ h ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩ ∈ E}
  have hS_meas : MeasurableSet S :=
    ((hA_meas k).preimage (measurable_prefixRestrict (Nat.le_succ k))).inter
      (hE_meas.preimage (measurable_pi_apply (⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (k + 1))))
  have hpre : {ω : ℕ → Step inst.K | Preorder.frestrictLe k ω ∈ A k ∧ ω (k + 1) ∈ E} =
      Preorder.frestrictLe (k + 1) ⁻¹' S := by
    ext ω; rfl
  rw [hpre, ← lintegral_indicator_one (hS_meas.preimage (Preorder.measurable_frestrictLe (k + 1)))]
  have hfun : (Preorder.frestrictLe (k + 1) ⁻¹' S).indicator (1 : (ℕ → Step inst.K) → ℝ≥0∞) =
      fun ω => S.indicator (1 : (Π _ : Finset.Iic (k + 1), Step inst.K) → ℝ≥0∞)
        (Preorder.frestrictLe (k + 1) ω) := by
    funext ω
    by_cases h : Preorder.frestrictLe (k + 1) ω ∈ S
    · rw [Set.indicator_of_mem (show ω ∈ _ from h), Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (show ω ∉ _ from h), Set.indicator_of_notMem h]
  rw [hfun]
  dsimp only
  have hS_ind : Measurable (S.indicator (1 : (Π _ : Finset.Iic (k + 1), Step inst.K) → ℝ≥0∞)) :=
    measurable_const.indicator hS_meas
  rw [inst.mc_lintegral_succ stepK θ₀ k hS_ind]
  calc ∫⁻ ω, (∫⁻ z, S.indicator (1 : (Π _ : Finset.Iic (k + 1), Step inst.K) → ℝ≥0∞)
          (snocIic (Preorder.frestrictLe k ω) z) ∂(stepK (inst.trajTheta θ₀ ω k)))
        ∂(inst.mcMeasure stepK θ₀)
      ≤ ∫⁻ _ : ℕ → Step inst.K, ENNReal.ofReal (p k) ∂(inst.mcMeasure stepK θ₀) := by
        refine lintegral_mono fun ω => ?_
        have hpre_sn : ∀ z, prefixRestrict (Nat.le_succ k) (snocIic (Preorder.frestrictLe k ω) z) =
            Preorder.frestrictLe k ω := fun z => by
          funext i; simp [prefixRestrict, Preorder.frestrictLe₂, snocIic, Finset.mem_Iic.mp i.2]
        have hnot : ¬ (k + 1 ≤ k) := by omega
        by_cases hAω : Preorder.frestrictLe k ω ∈ A k
        · have hrew : (fun z => S.indicator (1 : (Π _ : Finset.Iic (k + 1), Step inst.K) → ℝ≥0∞)
              (snocIic (Preorder.frestrictLe k ω) z)) = E.indicator (1 : Step inst.K → ℝ≥0∞) := by
            funext z
            by_cases hz : z ∈ E
            · have hm' : snocIic (Preorder.frestrictLe k ω) z ∈ S := by
                refine ⟨by rw [hpre_sn]; exact hAω, ?_⟩
                simpa [snocIic, hnot] using hz
              rw [Set.indicator_of_mem hm', Set.indicator_of_mem hz]; rfl
            · have hm' : snocIic (Preorder.frestrictLe k ω) z ∉ S := by
                intro hm'; apply hz; simpa [snocIic, hnot] using hm'.2
              rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hz]
          rw [hrew, lintegral_indicator_one hE_meas]
          have hc := hcond k hkN (Preorder.frestrictLe k ω) hAω
          rwa [inst.prefixTheta_frestrictLe] at hc
        · have hrew : (fun z => S.indicator (1 : (Π _ : Finset.Iic (k + 1), Step inst.K) → ℝ≥0∞)
              (snocIic (Preorder.frestrictLe k ω) z)) = fun _ => 0 := by
            funext z
            have hm' : snocIic (Preorder.frestrictLe k ω) z ∉ S := by
              intro hm'; apply hAω; simpa [hpre_sn] using hm'.1
            exact Set.indicator_of_notMem hm' _
          rw [hrew, lintegral_zero]; exact zero_le _
    _ = ENNReal.ofReal (p k) := by simp

-- Section 4.2c: Phase 2 Tube Event, Survival Under Tilting, and Untilting (Lemma 4.3)

def U_tilt (ε : ℝ) (T : ℕ) : ℝ :=
  (1 - 2 * ε) / (inst.K : ℝ) * Real.log (T : ℝ)

def N_tilt (j : Fin inst.K) (ε : ℝ) (T : ℕ) : ℕ :=
  Nat.ceil (4 * (inst.K : ℝ) * inst.U_tilt ε T / (inst.s * inst.tiltedDeltaMin j)) + 1

def tauHit (j : Fin inst.K) (θ₀' : Fin inst.K → ℝ) (U : ℝ) (N : ℕ) :
    AdaptedStop inst.K N :=
  AdaptedStop.hitting inst θ₀' N (fun θ => ∀ a : Fin inst.K, a ≠ j → θ a ≤ -U) (by
    have heq : {θ : Fin inst.K → ℝ | ∀ a : Fin inst.K, a ≠ j → θ a ≤ -U} =
        ⋂ a : {a : Fin inst.K // a ≠ j}, {θ | θ a.1 ≤ -U} := by ext θ; simp
    rw [heq]
    exact MeasurableSet.iInter fun a => measurableSet_le (measurable_pi_apply a.1) measurable_const)

def tubePrefixSet (j : Fin inst.K) (θ₀' : Fin inst.K → ℝ) (C_cone ε U : ℝ) (N m : ℕ) :
    Set (Π _ : Finset.Iic m, Step inst.K) :=
  {h | m ≤ N ∧
    (∀ r : Fin m, ∃ a : Fin inst.K, a ≠ j ∧
      -U < inst.prefixTheta θ₀' r.1 (prefixRestrict (Nat.le_of_lt r.2) h) a) ∧
    (∀ a : Fin inst.K, a ≠ j → inst.prefixTheta θ₀' m h a ≤ -U) ∧
    (∀ k : Fin m,
      (h ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩).1.1 = j ∨
      (h ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩).1.2 = j) ∧
    (∀ r : Fin (m + 1), ∀ a : Fin inst.K, a ≠ j → ∀ b : Fin inst.K, b ≠ j →
      inst.prefixTheta θ₀' r.1 (prefixRestrict (Nat.le_of_lt_succ r.2) h) a -
      inst.prefixTheta θ₀' r.1 (prefixRestrict (Nat.le_of_lt_succ r.2) h) b ≤ ε * U) ∧
    (∀ r : Fin (m + 1), ∀ a : Fin inst.K, a ≠ j →
      inst.prefixTheta θ₀' r.1 (prefixRestrict (Nat.le_of_lt_succ r.2) h) a ≤ -C_cone / 2) ∧
    (∀ k : Fin m, inst.ValidStep (h ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩))}

lemma measurableSet_tubePrefixSet_uncurry (j : Fin inst.K) (C_cone ε U : ℝ) (N m : ℕ) :
    MeasurableSet {p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) |
      p.2 ∈ inst.tubePrefixSet j p.1 C_cone ε U N m} := by
  let P_eval : ∀ r : ℕ, r ≤ m →
      (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) → Fin inst.K → ℝ :=
    fun r hr p => inst.prefixTheta p.1 r (prefixRestrict hr p.2)
  have hP_meas : ∀ (r : ℕ) (hr : r ≤ m) (a : Fin inst.K),
      Measurable (fun p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) => P_eval r hr p a) :=
    fun r hr a => (measurable_pi_apply a).comp ((inst.measurable_prefixTheta_uncurry r).comp
      (measurable_fst.prodMk ((measurable_prefixRestrict hr).comp measurable_snd)))
  have h1 : MeasurableSet {p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) | m ≤ N} :=
    MeasurableSet.const _
  have h2 : MeasurableSet {p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) |
      ∀ r : Fin m, ∃ a : Fin inst.K, a ≠ j ∧ -U < P_eval r.1 (Nat.le_of_lt r.2) p a} := by
    have heq : {p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) |
        ∀ r : Fin m, ∃ a : Fin inst.K, a ≠ j ∧ -U < P_eval r.1 (Nat.le_of_lt r.2) p a} =
        ⋂ r : Fin m, ⋃ a : {a : Fin inst.K // a ≠ j},
          {p | -U < P_eval r.1 (Nat.le_of_lt r.2) p a.1} := by
      ext p; simp
    rw [heq]
    exact MeasurableSet.iInter fun r => MeasurableSet.iUnion fun a =>
      measurableSet_lt measurable_const (hP_meas r.1 (Nat.le_of_lt r.2) a.1)
  have h3 : MeasurableSet {p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) |
      ∀ a : Fin inst.K, a ≠ j → inst.prefixTheta p.1 m p.2 a ≤ -U} := by
    have heq : {p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) |
        ∀ a : Fin inst.K, a ≠ j → inst.prefixTheta p.1 m p.2 a ≤ -U} =
        ⋂ a : {a : Fin inst.K // a ≠ j}, {p | inst.prefixTheta p.1 m p.2 a.1 ≤ -U} := by
      ext p; simp
    rw [heq]
    exact MeasurableSet.iInter fun a =>
      measurableSet_le ((measurable_pi_apply a.1).comp (inst.measurable_prefixTheta_uncurry m))
        measurable_const
  have h4 : MeasurableSet {p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) |
      ∀ k : Fin m,
        (p.2 ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩).1.1 = j ∨
        (p.2 ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩).1.2 = j} := by
    have heq : {p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) |
        ∀ k : Fin m,
          (p.2 ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩).1.1 = j ∨
          (p.2 ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩).1.2 = j} =
        ⋂ k : Fin m,
          ((fun p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) =>
            (p.2 ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩).1.1) ⁻¹' {j}) ∪
          ((fun p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) =>
            (p.2 ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩).1.2) ⁻¹' {j}) := by
      ext p; simp
    rw [heq]
    refine MeasurableSet.iInter fun k => ?_
    have hk_meas : Measurable (fun p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) =>
        p.2 ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩) :=
      (measurable_pi_apply (⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩ : Finset.Iic m)).comp measurable_snd
    exact ((measurableSet_singleton j).preimage ((measurable_fst.comp measurable_fst).comp hk_meas)).union
      ((measurableSet_singleton j).preimage ((measurable_snd.comp measurable_fst).comp hk_meas))
  have h5 : MeasurableSet {p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) |
      ∀ r : Fin (m + 1), ∀ a : Fin inst.K, a ≠ j → ∀ b : Fin inst.K, b ≠ j →
        P_eval r.1 (Nat.le_of_lt_succ r.2) p a - P_eval r.1 (Nat.le_of_lt_succ r.2) p b ≤ ε * U} := by
    have heq : {p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) |
        ∀ r : Fin (m + 1), ∀ a : Fin inst.K, a ≠ j → ∀ b : Fin inst.K, b ≠ j →
          P_eval r.1 (Nat.le_of_lt_succ r.2) p a - P_eval r.1 (Nat.le_of_lt_succ r.2) p b ≤ ε * U} =
        ⋂ r : Fin (m + 1), ⋂ a : {a : Fin inst.K // a ≠ j}, ⋂ b : {b : Fin inst.K // b ≠ j},
          {p | P_eval r.1 (Nat.le_of_lt_succ r.2) p a.1 - P_eval r.1 (Nat.le_of_lt_succ r.2) p b.1 ≤ ε * U} := by
      ext p; simp
    rw [heq]
    exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
      measurableSet_le ((hP_meas r.1 (Nat.le_of_lt_succ r.2) a.1).sub
        (hP_meas r.1 (Nat.le_of_lt_succ r.2) b.1)) measurable_const
  have h6 : MeasurableSet {p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) |
      ∀ r : Fin (m + 1), ∀ a : Fin inst.K, a ≠ j →
        P_eval r.1 (Nat.le_of_lt_succ r.2) p a ≤ -C_cone / 2} := by
    have heq : {p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) |
        ∀ r : Fin (m + 1), ∀ a : Fin inst.K, a ≠ j →
          P_eval r.1 (Nat.le_of_lt_succ r.2) p a ≤ -C_cone / 2} =
        ⋂ r : Fin (m + 1), ⋂ a : {a : Fin inst.K // a ≠ j},
          {p | P_eval r.1 (Nat.le_of_lt_succ r.2) p a.1 ≤ -C_cone / 2} := by
      ext p; simp
    rw [heq]
    exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun a =>
      measurableSet_le (hP_meas r.1 (Nat.le_of_lt_succ r.2) a.1) measurable_const
  have h7 : MeasurableSet {p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) |
      ∀ k : Fin m, inst.ValidStep (p.2 ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩)} := by
    have heq : {p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) |
        ∀ k : Fin m, inst.ValidStep (p.2 ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩)} =
        ⋂ k : Fin m, (fun p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) =>
          p.2 ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩) ⁻¹' {z | inst.ValidStep z} := by
      ext p; simp
    rw [heq]
    refine MeasurableSet.iInter fun k => ?_
    have hk_meas : Measurable (fun p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) =>
        p.2 ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩) :=
      (measurable_pi_apply (⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩ : Finset.Iic m)).comp measurable_snd
    exact inst.measurableSet_validStep.preimage hk_meas
  have hall : {p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic m, Step inst.K) |
      p.2 ∈ inst.tubePrefixSet j p.1 C_cone ε U N m} =
      ((((((({p | m ≤ N} ∩
        {p | ∀ r : Fin m, ∃ a : Fin inst.K, a ≠ j ∧ -U < P_eval r.1 (Nat.le_of_lt r.2) p a}) ∩
        {p | ∀ a : Fin inst.K, a ≠ j → inst.prefixTheta p.1 m p.2 a ≤ -U}) ∩
        {p | ∀ k : Fin m, (p.2 ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩).1.1 = j ∨
          (p.2 ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩).1.2 = j}) ∩
        {p | ∀ r : Fin (m + 1), ∀ a : Fin inst.K, a ≠ j → ∀ b : Fin inst.K, b ≠ j →
          P_eval r.1 (Nat.le_of_lt_succ r.2) p a - P_eval r.1 (Nat.le_of_lt_succ r.2) p b ≤ ε * U}) ∩
        {p | ∀ r : Fin (m + 1), ∀ a : Fin inst.K, a ≠ j →
          P_eval r.1 (Nat.le_of_lt_succ r.2) p a ≤ -C_cone / 2}) ∩
        {p | ∀ k : Fin m, inst.ValidStep (p.2 ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩)})) := by
    ext p; simp [tubePrefixSet, P_eval, and_assoc]
  rw [hall]
  exact (((((h1.inter h2).inter h3).inter h4).inter h5).inter h6).inter h7

lemma measurableSet_tubePrefixSet (j : Fin inst.K) (θ₀' : Fin inst.K → ℝ) (C_cone ε U : ℝ) (N m : ℕ) :
    MeasurableSet (inst.tubePrefixSet j θ₀' C_cone ε U N m) :=
  (inst.measurableSet_tubePrefixSet_uncurry j C_cone ε U N m).preimage
    (measurable_const.prodMk measurable_id)

def tubeFullPrefix (j : Fin inst.K) (C_cone ε U : ℝ) (N : ℕ) :
    Set ((Fin inst.K → ℝ) × (Π _ : Finset.Iic N, Step inst.K)) :=
  ⋃ m : Fin (N + 1),
    {p | prefixRestrict (Nat.le_of_lt_succ m.2) p.2 ∈ inst.tubePrefixSet j p.1 C_cone ε U N m.1}

lemma measurableSet_tubeFullPrefix (j : Fin inst.K) (C_cone ε U : ℝ) (N : ℕ) :
    MeasurableSet (inst.tubeFullPrefix j C_cone ε U N) := by
  unfold tubeFullPrefix
  refine MeasurableSet.iUnion fun m => ?_
  have hm : Measurable (fun p : (Fin inst.K → ℝ) × (Π _ : Finset.Iic N, Step inst.K) =>
      (p.1, prefixRestrict (Nat.le_of_lt_succ m.2) p.2)) :=
    measurable_fst.prodMk ((measurable_prefixRestrict (Nat.le_of_lt_succ m.2)).comp measurable_snd)
  exact (inst.measurableSet_tubePrefixSet_uncurry j C_cone ε U N m.1).preimage hm

def tubeEvent (j : Fin inst.K) (θ₀' : Fin inst.K → ℝ) (C_cone ε U : ℝ) (N : ℕ) :
    Set (ℕ → Step inst.K) :=
  ⋃ m ∈ Finset.range (N + 1),
    (Preorder.frestrictLe m) ⁻¹' (inst.tubePrefixSet j θ₀' C_cone ε U N m)

lemma mem_tubeEvent_iff_tubeFullPrefix (j : Fin inst.K) (θ₀' : Fin inst.K → ℝ)
    (C_cone ε U : ℝ) (N : ℕ) (ω : ℕ → Step inst.K) :
    ω ∈ inst.tubeEvent j θ₀' C_cone ε U N ↔
      (θ₀', Preorder.frestrictLe N ω) ∈ inst.tubeFullPrefix j C_cone ε U N := by
  simp only [tubeEvent, tubeFullPrefix, Set.mem_iUnion, Finset.mem_range, Set.mem_preimage,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨m, hm, hmem⟩
    exact ⟨⟨m, hm⟩, by simpa only [prefixRestrict, Preorder.frestrictLe₂, Preorder.frestrictLe] using hmem⟩
  · rintro ⟨m, hmem⟩
    exact ⟨m.1, m.2, by simpa only [prefixRestrict, Preorder.frestrictLe₂, Preorder.frestrictLe] using hmem⟩

lemma mem_tubePrefixSet_tauHit_eq (j : Fin inst.K) (θ₀' : Fin inst.K → ℝ)
    (C_cone ε U : ℝ) (N m : ℕ) (ω : ℕ → Step inst.K)
    (hmem : Preorder.frestrictLe m ω ∈ inst.tubePrefixSet j θ₀' C_cone ε U N m) :
    (inst.tauHit j θ₀' U N).toFun ω = m := by
  rcases hmem with ⟨hmN, hbefore, hat, _, _, _, _⟩
  rw [inst.prefixTheta_frestrictLe] at hat
  have hle : (inst.tauHit j θ₀' U N).toFun ω ≤ m := by
    rw [(inst.tauHit j θ₀' U N).le_iff m ω]
    unfold tauHit AdaptedStop.hitting
    dsimp only
    split_ifs with hNm
    · exact Set.mem_univ _
    · refine ⟨⟨m, Nat.lt_succ_self m⟩, ?_⟩
      have hpre : prefixRestrict (Nat.le_of_lt_succ (Nat.lt_succ_self m)) (Preorder.frestrictLe m ω) =
          Preorder.frestrictLe m ω := rfl
      rw [hpre, inst.prefixTheta_frestrictLe]
      exact hat
  have hge : m ≤ (inst.tauHit j θ₀' U N).toFun ω := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact Nat.zero_le _
    · by_contra hlt
      have hle_m1 : (inst.tauHit j θ₀' U N).toFun ω ≤ m - 1 := by omega
      rw [(inst.tauHit j θ₀' U N).le_iff (m - 1) ω] at hle_m1
      unfold tauHit AdaptedStop.hitting at hle_m1
      dsimp only at hle_m1
      have hnot_ge : ¬ (N ≤ m - 1) := by omega
      rw [if_neg hnot_ge] at hle_m1
      rcases hle_m1 with ⟨r, hr_hit⟩
      have hr_lt : r.1 < m := by have := r.2; omega
      have hpre1 : prefixRestrict (Nat.le_of_lt_succ r.2) (Preorder.frestrictLe (m - 1) ω) =
          Preorder.frestrictLe r.1 ω := rfl
      rw [hpre1, inst.prefixTheta_frestrictLe] at hr_hit
      obtain ⟨a, haj, ha_gt⟩ := hbefore ⟨r.1, hr_lt⟩
      have hpre2 : prefixRestrict (Nat.le_of_lt hr_lt) (Preorder.frestrictLe m ω) =
          Preorder.frestrictLe r.1 ω := rfl
      rw [hpre2, inst.prefixTheta_frestrictLe] at ha_gt
      exact not_le_of_gt ha_gt (hr_hit a haj)
  exact le_antisymm hle hge

lemma tubeEvent_eq_iff_prefix (j : Fin inst.K) (θ₀' : Fin inst.K → ℝ)
    (C_cone ε U : ℝ) (N m : ℕ) (hm : m ≤ N) (ω : ℕ → Step inst.K) :
    ((inst.tauHit j θ₀' U N).toFun ω = m ∧ ω ∈ inst.tubeEvent j θ₀' C_cone ε U N) ↔
      Preorder.frestrictLe m ω ∈ inst.tubePrefixSet j θ₀' C_cone ε U N m := by
  constructor
  · rintro ⟨hτm, htube⟩
    simp only [tubeEvent, Set.mem_iUnion, Finset.mem_range, Set.mem_preimage] at htube
    rcases htube with ⟨m', _, hmem'⟩
    have hτm' := inst.mem_tubePrefixSet_tauHit_eq j θ₀' C_cone ε U N m' ω hmem'
    have heq : m' = m := hτm'.symm.trans hτm
    subst heq; exact hmem'
  · intro hmem
    refine ⟨inst.mem_tubePrefixSet_tauHit_eq j θ₀' C_cone ε U N m ω hmem, ?_⟩
    simp only [tubeEvent, Set.mem_iUnion, Finset.mem_range, Set.mem_preimage]
    exact ⟨m, Nat.lt_succ_of_le hm, hmem⟩

lemma stepDelta_eq_ite_unordered_of_mem_pair {j a : Fin inst.K} (haj : a ≠ j)
    {z : Step inst.K} (hz : z.1.1 = j ∨ z.1.2 = j) :
    inst.stepDelta z a = if inst.isUnorderedPair a j z then inst.stepDelta z a else 0 := by
  by_cases hu : inst.isUnorderedPair a j z
  · rw [if_pos hu]
  · rw [if_neg hu]
    unfold stepDelta
    have h1 : a ≠ z.1.1 := by
      intro h; apply hu; rcases hz with h1' | h2'
      · exact absurd (h.trans h1') haj
      · exact Or.inl ⟨h.symm, h2'⟩
    have h2 : a ≠ z.1.2 := by
      intro h; apply hu; rcases hz with h1' | h2'
      · exact Or.inr ⟨h1', h.symm⟩
      · exact absurd (h.trans h2') haj
    simp [h1, h2]

lemma tube_choose_C_cone {j : Fin inst.K}
    (hfin : ∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤) :
    ∃ C_cone : ℝ, inst.B < C_cone ∧
      let c4 := (inst.s * inst.tiltedDeltaMin j) ^ 2 / (8 * inst.B ^ 2)
      let c5 := inst.s * inst.tiltedDeltaMin j * ((inst.K : ℝ) - 1) / (8 * inst.B ^ 2)
      (inst.K : ℝ) * Real.exp (-inst.cMinTilt j * C_cone / 2) +
      (Real.exp (-c4) / (1 - Real.exp (-c4))) * Real.exp (-c5 * C_cone) +
      ((inst.K : ℝ) ^ 2 / (1 - Real.exp (-(inst.s * inst.tiltedDeltaMin j / 2)))) *
        Real.exp (-C_cone) ≤ 1 / 4 := by
  have hs := inst.s_pos
  have hδ := inst.tiltedDeltaMin_pos hfin
  have hB := inst.B_pos
  have hcmin := inst.cMinTilt_pos hfin
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  let c4 : ℝ := (inst.s * inst.tiltedDeltaMin j) ^ 2 / (8 * inst.B ^ 2)
  let c5 : ℝ := inst.s * inst.tiltedDeltaMin j * ((inst.K : ℝ) - 1) / (8 * inst.B ^ 2)
  have hc4_pos : 0 < c4 := by dsimp only [c4]; positivity
  have hK1 : (0 : ℝ) < (inst.K : ℝ) - 1 := by linarith
  have hc5_pos : 0 < c5 := by dsimp only [c5]; positivity
  have h1mc4 : 0 < 1 - Real.exp (-c4) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h1msd : 0 < 1 - Real.exp (-(inst.s * inst.tiltedDeltaMin j / 2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  let A1 : ℝ := (inst.K : ℝ)
  let A2 : ℝ := Real.exp (-c4) / (1 - Real.exp (-c4))
  let A3 : ℝ := (inst.K : ℝ) ^ 2 / (1 - Real.exp (-(inst.s * inst.tiltedDeltaMin j / 2)))
  have hA1_pos : 0 < A1 := by dsimp only [A1]; linarith
  have hA2_pos : 0 < A2 := by dsimp only [A2]; positivity
  have hA3_pos : 0 < A3 := by dsimp only [A3]; positivity
  let C1 : ℝ := 2 / inst.cMinTilt j * max 0 (Real.log (12 * A1))
  let C2 : ℝ := 1 / c5 * max 0 (Real.log (12 * A2))
  let C3 : ℝ := max 0 (Real.log (12 * A3))
  let C_cone : ℝ := max (inst.B + 1) (max C1 (max C2 C3))
  refine ⟨C_cone, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
  have hC1 : C1 ≤ C_cone := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC2 : C2 ≤ C_cone := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC3 : C3 ≤ C_cone := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hterm1 : A1 * Real.exp (-inst.cMinTilt j * C_cone / 2) ≤ 1 / 12 := by
    have hlog : Real.log (12 * A1) ≤ inst.cMinTilt j * C_cone / 2 := by
      have h1 : Real.log (12 * A1) ≤ max 0 (Real.log (12 * A1)) := le_max_right _ _
      have h2 : inst.cMinTilt j * C1 / 2 = max 0 (Real.log (12 * A1)) := by
        dsimp only [C1]; field_simp [hcmin.ne']
      nlinarith
    have hexp : Real.exp (-inst.cMinTilt j * C_cone / 2) ≤ (12 * A1)⁻¹ := by
      rw [← Real.exp_log (show 0 < 12 * A1 by positivity), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc A1 * Real.exp (-inst.cMinTilt j * C_cone / 2)
        ≤ A1 * (12 * A1)⁻¹ := mul_le_mul_of_nonneg_left hexp hA1_pos.le
      _ = 1 / 12 := by field_simp [hA1_pos.ne']
  have hterm2 : A2 * Real.exp (-c5 * C_cone) ≤ 1 / 12 := by
    have hlog : Real.log (12 * A2) ≤ c5 * C_cone := by
      have h1 : Real.log (12 * A2) ≤ max 0 (Real.log (12 * A2)) := le_max_right _ _
      have h2 : c5 * C2 = max 0 (Real.log (12 * A2)) := by
        dsimp only [C2]; field_simp [hc5_pos.ne']
      nlinarith
    have hexp : Real.exp (-c5 * C_cone) ≤ (12 * A2)⁻¹ := by
      rw [← Real.exp_log (show 0 < 12 * A2 by positivity), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc A2 * Real.exp (-c5 * C_cone)
        ≤ A2 * (12 * A2)⁻¹ := mul_le_mul_of_nonneg_left hexp hA2_pos.le
      _ = 1 / 12 := by field_simp [hA2_pos.ne']
  have hterm3 : A3 * Real.exp (-C_cone) ≤ 1 / 12 := by
    have hlog : Real.log (12 * A3) ≤ C_cone := le_trans (le_max_right _ _) hC3
    have hexp : Real.exp (-C_cone) ≤ (12 * A3)⁻¹ := by
      rw [← Real.exp_log (show 0 < 12 * A3 by positivity), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc A3 * Real.exp (-C_cone)
        ≤ A3 * (12 * A3)⁻¹ := mul_le_mul_of_nonneg_left hexp hA3_pos.le
      _ = 1 / 12 := by field_simp [hA3_pos.ne']
  dsimp only [A1, A2, A3, c4, c5] at hterm1 hterm2 hterm3 ⊢
  linarith

-- Parts (a), (b), (c) of Lemma 4.3
lemma tube_U1_U2_avoidJ_bound {j : Fin inst.K}
    (hfin : ∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤)
    {C_cone : ℝ} (hC : inst.B < C_cone)
    (hC_sum :
      let c4 := (inst.s * inst.tiltedDeltaMin j) ^ 2 / (8 * inst.B ^ 2)
      let c5 := inst.s * inst.tiltedDeltaMin j * ((inst.K : ℝ) - 1) / (8 * inst.B ^ 2)
      (inst.K : ℝ) * Real.exp (-inst.cMinTilt j * C_cone / 2) +
      (Real.exp (-c4) / (1 - Real.exp (-c4))) * Real.exp (-c5 * C_cone) +
      ((inst.K : ℝ) ^ 2 / (1 - Real.exp (-(inst.s * inst.tiltedDeltaMin j / 2)))) *
        Real.exp (-C_cone) ≤ 1 / 4)
    {θ₀' : Fin inst.K → ℝ} (hθ₀ : θ₀' ∈ inst.coneSlice j C_cone) (N : ℕ) :
    let U1 : Set (ℕ → Step inst.K) :=
      {ω | ∃ a : Fin inst.K, a ≠ j ∧ ∃ n ≤ N,
        (∀ k < n, (ω (k + 1)).1.1 = j ∨ (ω (k + 1)).1.2 = j) ∧
        -C_cone / 2 < inst.trajTheta θ₀' ω n a}
    let U2 : Set (ℕ → Step inst.K) :=
      {ω | ∃ n ≤ N, (∀ k < n, (ω (k + 1)).1.1 = j ∨ (ω (k + 1)).1.2 = j) ∧
        inst.trajTheta θ₀' ω n j <
          3 * ((inst.K : ℝ) - 1) / 4 * C_cone + (1 / 2) * (inst.s * inst.tiltedDeltaMin j) * (n : ℝ)}
    let AvoidJ : Set (ℕ → Step inst.K) :=
      {ω | ∃ k < N, (ω (k + 1)).1.1 ≠ j ∧ (ω (k + 1)).1.2 ≠ j}
    inst.tiltedMeasure j θ₀' (U1 ∪ U2 ∪ AvoidJ) ≤ ENNReal.ofReal (1 / 4) := by
  intro U1 U2 AvoidJ
  have hs := inst.s_pos
  have hδ := inst.tiltedDeltaMin_pos hfin
  have hB := inst.B_pos
  have hC_pos : 0 < C_cone := lt_trans hB hC
  have hcmin := inst.cMinTilt_pos hfin
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  let c4 : ℝ := (inst.s * inst.tiltedDeltaMin j) ^ 2 / (8 * inst.B ^ 2)
  let c5 : ℝ := inst.s * inst.tiltedDeltaMin j * ((inst.K : ℝ) - 1) / (8 * inst.B ^ 2)
  have hc4_pos : 0 < c4 := by dsimp only [c4]; positivity
  -- Lower bound on θ₀' j from coneSlice
  have hθ₀_j : ((inst.K : ℝ) - 1) * C_cone ≤ θ₀' j := by
    have hsum0 : ∑ a : Fin inst.K, θ₀' a = 0 := hθ₀.1
    have hsum_er : ∑ a ∈ Finset.univ.erase j, θ₀' a = -θ₀' j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum0; linarith
    have hle_er : ∑ a ∈ Finset.univ.erase j, θ₀' a ≤ ∑ _ ∈ Finset.univ.erase j, (-C_cone) :=
      Finset.sum_le_sum fun a ha => (hθ₀.2 a (Finset.mem_erase.mp ha).1).2
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hle_er
    have hKsub : ((inst.K - 1 : ℕ) : ℝ) = (inst.K : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := inst.hK; omega)]; simp
    rw [hKsub, hsum_er] at hle_er
    linarith
  -- (a) Bound on U1
  have hU1 : inst.tiltedMeasure j θ₀' U1 ≤
      ENNReal.ofReal ((inst.K : ℝ) * Real.exp (-inst.cMinTilt j * C_cone / 2)) := by
    have hsub : U1 ⊆ ⋃ a ∈ Finset.univ.erase j,
        {ω | ∃ n, 0 ≤ n ∧ n ≤ N ∧ C_cone / 2 ≤
          ∑ k ∈ Finset.Ico 0 n,
            (if inst.isUnorderedPair a j (ω (k + 1)) then inst.stepDelta (ω (k + 1)) a else 0)} := by
      intro ω ⟨a, haj, n, hnN, hpair, hgt⟩
      simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_setOf_eq]
      refine ⟨a, haj, n, Nat.zero_le n, hnN, ?_⟩
      have hsum_eq : ∑ k ∈ Finset.Ico 0 n,
            (if inst.isUnorderedPair a j (ω (k + 1)) then inst.stepDelta (ω (k + 1)) a else 0) =
          inst.trajTheta θ₀' ω n a - θ₀' a := by
        rw [Nat.Ico_zero_eq_range, inst.trajTheta_eq_sum]
        have heq : ∀ k ∈ Finset.range n,
            (if inst.isUnorderedPair a j (ω (k + 1)) then inst.stepDelta (ω (k + 1)) a else 0) =
            inst.stepDelta (ω (k + 1)) a := fun k hk =>
          (inst.stepDelta_eq_ite_unordered_of_mem_pair haj (hpair k (Finset.mem_range.mp hk))).symm
        rw [Finset.sum_congr rfl heq]; ring
      rw [hsum_eq]
      linarith [(hθ₀.2 a haj).2]
    refine le_trans (measure_mono hsub) (le_trans (measure_biUnion_finset_le _ _) ?_)
    have hterm : ∀ a ∈ Finset.univ.erase j,
        inst.tiltedMeasure j θ₀'
          {ω | ∃ n, 0 ≤ n ∧ n ≤ N ∧ C_cone / 2 ≤
            ∑ k ∈ Finset.Ico 0 n,
              (if inst.isUnorderedPair a j (ω (k + 1)) then inst.stepDelta (ω (k + 1)) a else 0)} ≤
        ENNReal.ofReal (Real.exp (-inst.cMinTilt j * C_cone / 2)) := by
      intro a ha
      have haj : a ≠ j := (Finset.mem_erase.mp ha).1
      have hm_pair : MeasurableSet {z : Step inst.K | inst.isUnorderedPair a j z} :=
        (((measurableSet_singleton a).preimage (measurable_fst.comp measurable_fst)).inter
            ((measurableSet_singleton j).preimage (measurable_snd.comp measurable_fst))).union
          (((measurableSet_singleton j).preimage (measurable_fst.comp measurable_fst)).inter
            ((measurableSet_singleton a).preimage (measurable_snd.comp measurable_fst)))
      have hΔm : Measurable (fun z : Step inst.K =>
          if inst.isUnorderedPair a j z then inst.stepDelta z a else 0) :=
        Measurable.ite hm_pair (inst.measurable_stepDelta a) measurable_const
      have hmax := inst.mc_exp_max_upper (inst.tiltedStepKernel j) θ₀' 0 N _ hΔm
        hcmin (by positivity : 0 < C_cone / 2)
        (fun θ => inst.tiltedStep_arm_mgf_le_one hfin haj θ)
      rw [show -inst.cMinTilt j * (C_cone / 2) = -inst.cMinTilt j * C_cone / 2 by ring] at hmax
      exact hmax
    calc ∑ a ∈ Finset.univ.erase j, _
        ≤ ∑ _ ∈ Finset.univ.erase j, ENNReal.ofReal (Real.exp (-inst.cMinTilt j * C_cone / 2)) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ _ : Fin inst.K, ENNReal.ofReal (Real.exp (-inst.cMinTilt j * C_cone / 2)) :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      _ = ENNReal.ofReal ((inst.K : ℝ) * Real.exp (-inst.cMinTilt j * C_cone / 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  -- (b) Bound on U2
  have hU2 : inst.tiltedMeasure j θ₀' U2 ≤
      ENNReal.ofReal ((Real.exp (-c4) / (1 - Real.exp (-c4))) * Real.exp (-c5 * C_cone)) := by
    have hsub : U2 ⊆ ⋃ n ∈ Finset.range N,
        {ω | ∑ k ∈ Finset.range (n + 1), inst.stepDriftJ j (ω (k + 1)) ≤
          ((n + 1 : ℕ) : ℝ) * (inst.s * inst.tiltedDeltaMin j) -
          ((1 / 2) * (inst.s * inst.tiltedDeltaMin j) * ((n + 1 : ℕ) : ℝ) +
            ((inst.K : ℝ) - 1) / 4 * C_cone)} := by
      intro ω ⟨n, hnN, hpair, hlt⟩
      have hn_pos : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        simp only [trajTheta, Nat.cast_zero, mul_zero, add_zero] at hlt
        have : (0 : ℝ) < (inst.K : ℝ) - 1 := by linarith
        nlinarith
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq]
      refine ⟨n - 1, by omega, ?_⟩
      have hne : n - 1 + 1 = n := by omega
      rw [hne]
      have hsum_eq : ∑ k ∈ Finset.range n, inst.stepDriftJ j (ω (k + 1)) =
          inst.trajTheta θ₀' ω n j - θ₀' j := by
        rw [inst.trajTheta_eq_sum]
        have heq : ∀ k ∈ Finset.range n,
            inst.stepDriftJ j (ω (k + 1)) = inst.stepDelta (ω (k + 1)) j := fun k hk => by
          unfold stepDriftJ; rw [if_pos (hpair k (Finset.mem_range.mp hk))]
        rw [Finset.sum_congr rfl heq]; ring
      rw [hsum_eq]
      linarith
    refine le_trans (measure_mono hsub) (le_trans (measure_biUnion_finset_le _ _) ?_)
    have hterm : ∀ n ∈ Finset.range N,
        inst.tiltedMeasure j θ₀'
          {ω | ∑ k ∈ Finset.range (n + 1), inst.stepDriftJ j (ω (k + 1)) ≤
            ((n + 1 : ℕ) : ℝ) * (inst.s * inst.tiltedDeltaMin j) -
            ((1 / 2) * (inst.s * inst.tiltedDeltaMin j) * ((n + 1 : ℕ) : ℝ) +
              ((inst.K : ℝ) - 1) / 4 * C_cone)} ≤
        ENNReal.ofReal (Real.exp (-c5 * C_cone) * Real.exp (-c4) * (Real.exp (-c4)) ^ n) := by
      intro n _
      set m := n + 1
      have hm1 : 1 ≤ m := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      set u : ℝ := (1 / 2) * (inst.s * inst.tiltedDeltaMin j) * (m : ℝ) +
        ((inst.K : ℝ) - 1) / 4 * C_cone
      have hK1 : (0 : ℝ) < (inst.K : ℝ) - 1 := by linarith
      have hu_pos : 0 < u := by dsimp only [u]; positivity
      have haz := inst.mc_azuma_hoeffding_lower (inst.tiltedStepKernel j) θ₀' m hm1
        (inst.stepDriftJ j) (inst.measurable_stepDriftJ j)
        (a := -inst.B) (b := inst.B) (μ_lo := inst.s * inst.tiltedDeltaMin j) (u := u)
        (by linarith) hu_pos
        (fun θ => inst.tiltedStep_driftJ_bdd j θ)
        (fun θ => inst.tiltedStep_driftJ_mean_ge j θ)
      refine le_trans haz (ENNReal.ofReal_le_ofReal ?_)
      have hrhs : Real.exp (-c5 * C_cone) * Real.exp (-c4) * (Real.exp (-c4)) ^ n =
          Real.exp (-c4 * (m : ℝ) - c5 * C_cone) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1; dsimp only [m]; push_cast; ring
      rw [hrhs]
      refine Real.exp_le_exp.mpr ?_
      have hden_eq : (m : ℝ) * (inst.B - -inst.B) ^ 2 = 4 * (m : ℝ) * inst.B ^ 2 := by ring
      rw [hden_eq, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (m : ℝ) * inst.B ^ 2)]
      set a1 := (1 / 2) * (inst.s * inst.tiltedDeltaMin j)
      set b1 := ((inst.K : ℝ) - 1) / 4 * C_cone
      have hu_eq : u = a1 * (m : ℝ) + b1 := rfl
      have hsq : (a1 * (m : ℝ)) ^ 2 + 2 * a1 * (m : ℝ) * b1 ≤ u ^ 2 := by
        rw [hu_eq]; nlinarith [sq_nonneg b1]
      have hgoal : (-c4 * (m : ℝ) - c5 * C_cone) * (4 * (m : ℝ) * inst.B ^ 2) =
          -2 * ((a1 * (m : ℝ)) ^ 2 + 2 * a1 * (m : ℝ) * b1) := by
        dsimp only [c4, c5, a1, b1]
        field_simp [hB.ne']; ring
      linarith
    calc ∑ n ∈ Finset.range N, _
        ≤ ∑ n ∈ Finset.range N,
            ENNReal.ofReal (Real.exp (-c5 * C_cone) * Real.exp (-c4) * (Real.exp (-c4)) ^ n) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (Real.exp (-c5 * C_cone) * Real.exp (-c4) *
            ∑ n ∈ Finset.range N, (Real.exp (-c4)) ^ n) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum]
      _ ≤ ENNReal.ofReal ((Real.exp (-c4) / (1 - Real.exp (-c4))) * Real.exp (-c5 * C_cone)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hg := geom_sum_le_inv (Real.exp_pos (-c4)).le
            (Real.exp_lt_one_iff.mpr (by linarith)) N
          calc Real.exp (-c5 * C_cone) * Real.exp (-c4) * ∑ n ∈ Finset.range N, (Real.exp (-c4)) ^ n
              ≤ Real.exp (-c5 * C_cone) * Real.exp (-c4) * (1 / (1 - Real.exp (-c4))) :=
                mul_le_mul_of_nonneg_left hg (by positivity)
            _ = (Real.exp (-c4) / (1 - Real.exp (-c4))) * Real.exp (-c5 * C_cone) := by ring
  -- (c) Bound on AvoidJ \ (U1 ∪ U2)
  let Egood : ∀ k : ℕ, Set (Π _ : Finset.Iic k, Step inst.K) := fun k =>
    {h | (∀ a : Fin inst.K, a ≠ j → inst.prefixTheta θ₀' k h a ≤ -C_cone / 2) ∧
      3 * ((inst.K : ℝ) - 1) / 4 * C_cone + (1 / 2) * (inst.s * inst.tiltedDeltaMin j) * (k : ℝ) ≤
        inst.prefixTheta θ₀' k h j}
  have hEgood_meas : ∀ k, MeasurableSet (Egood k) := fun k => by
    have heq : Egood k =
        (⋂ a : {a : Fin inst.K // a ≠ j},
          {h : Π _ : Finset.Iic k, Step inst.K | inst.prefixTheta θ₀' k h a.1 ≤ -C_cone / 2}) ∩
        {h : Π _ : Finset.Iic k, Step inst.K |
          3 * ((inst.K : ℝ) - 1) / 4 * C_cone + (1 / 2) * (inst.s * inst.tiltedDeltaMin j) * (k : ℝ) ≤
          inst.prefixTheta θ₀' k h j} := by
      ext h; simp [Egood]
    rw [heq]
    exact (MeasurableSet.iInter fun a : {a : Fin inst.K // a ≠ j} =>
      measurableSet_le ((measurable_pi_apply a.1).comp (inst.measurable_prefixTheta θ₀' k))
        measurable_const).inter
      (measurableSet_le measurable_const
        ((measurable_pi_apply j).comp (inst.measurable_prefixTheta θ₀' k)))
  have hAvoid_sub : AvoidJ \ (U1 ∪ U2) ⊆
      {ω | ∃ k < N, Preorder.frestrictLe k ω ∈ Egood k ∧
        ((ω (k + 1)).1.1 ≠ j ∧ (ω (k + 1)).1.2 ≠ j)} := by
    intro ω ⟨hAv, hnot12⟩
    have hnotU1 : ω ∉ U1 := fun h => hnot12 (Or.inl h)
    have hnotU2 : ω ∉ U2 := fun h => hnot12 (Or.inr h)
    classical
    have hex : ∃ k, k < N ∧ (ω (k + 1)).1.1 ≠ j ∧ (ω (k + 1)).1.2 ≠ j := hAv
    set k0 := Nat.find hex
    have hk0_spec := Nat.find_spec hex
    have hbefore : ∀ r < k0, (ω (r + 1)).1.1 = j ∨ (ω (r + 1)).1.2 = j := by
      intro r hr
      have hmin := Nat.find_min hex hr
      by_contra hneither
      push_neg at hneither
      exact hmin ⟨lt_trans hr hk0_spec.1, hneither⟩
    refine ⟨k0, hk0_spec.1, ?_, hk0_spec.2⟩
    refine ⟨fun a haj => ?_, ?_⟩
    · rw [inst.prefixTheta_frestrictLe]
      by_contra hgt; push_neg at hgt
      exact hnotU1 ⟨a, haj, k0, hk0_spec.1.le, hbefore, hgt⟩
    · rw [inst.prefixTheta_frestrictLe]
      by_contra hlt; push_neg at hlt
      exact hnotU2 ⟨k0, hk0_spec.1.le, hbefore, hlt⟩
  have hAvoid_bound : inst.tiltedMeasure j θ₀' (AvoidJ \ (U1 ∪ U2)) ≤
      ENNReal.ofReal (((inst.K : ℝ) ^ 2 / (1 - Real.exp (-(inst.s * inst.tiltedDeltaMin j / 2)))) *
        Real.exp (-C_cone)) := by
    have hE_meas : MeasurableSet {z : Step inst.K | z.1.1 ≠ j ∧ z.1.2 ≠ j} :=
      ((measurableSet_singleton j).compl.preimage (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_singleton j).compl.preimage (measurable_snd.comp measurable_fst))
    have hstep := inst.mc_union_step_le (inst.tiltedStepKernel j) θ₀' N Egood hEgood_meas
      {z | z.1.1 ≠ j ∧ z.1.2 ≠ j} hE_meas
      (fun k => (inst.K : ℝ) ^ 2 * Real.exp (-C_cone - (1 / 2) * (inst.s * inst.tiltedDeltaMin j) * (k : ℝ)))
      (fun _ _ => by positivity)
      (fun k _ h hh => inst.tiltedStep_avoidJ_le j (inst.prefixTheta θ₀' k h) hC_pos hh.1 hh.2)
    refine le_trans (measure_mono hAvoid_sub) (le_trans hstep (ENNReal.ofReal_le_ofReal ?_))
    set r := Real.exp (-(inst.s * inst.tiltedDeltaMin j / 2))
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    have hsum_eq : ∑ k ∈ Finset.range N,
        (inst.K : ℝ) ^ 2 * Real.exp (-C_cone - (1 / 2) * (inst.s * inst.tiltedDeltaMin j) * (k : ℝ)) =
        (inst.K : ℝ) ^ 2 * Real.exp (-C_cone) * ∑ k ∈ Finset.range N, r ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [r]
      rw [← Real.exp_nat_mul, mul_assoc ((inst.K : ℝ) ^ 2), ← Real.exp_add]
      congr 2; ring
    rw [hsum_eq]
    calc (inst.K : ℝ) ^ 2 * Real.exp (-C_cone) * ∑ k ∈ Finset.range N, r ^ k
        ≤ (inst.K : ℝ) ^ 2 * Real.exp (-C_cone) * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left (geom_sum_le_inv hr0 hr1 N) (by positivity)
      _ = ((inst.K : ℝ) ^ 2 / (1 - r)) * Real.exp (-C_cone) := by ring
  -- Combine U1, U2, AvoidJ \ (U1 ∪ U2)
  have hcov : U1 ∪ U2 ∪ AvoidJ ⊆ U1 ∪ U2 ∪ (AvoidJ \ (U1 ∪ U2)) := by
    intro ω hω
    by_cases h12 : ω ∈ U1 ∪ U2
    · exact Or.inl h12
    · rcases hω with h12' | hAv
      · exact absurd h12' h12
      · exact Or.inr ⟨hAv, h12⟩
  have h1 : inst.tiltedMeasure j θ₀' (U1 ∪ U2 ∪ AvoidJ) ≤
      inst.tiltedMeasure j θ₀' U1 + inst.tiltedMeasure j θ₀' U2 +
      inst.tiltedMeasure j θ₀' (AvoidJ \ (U1 ∪ U2)) :=
    le_trans (measure_mono hcov)
      (le_trans (measure_union_le (U1 ∪ U2) (AvoidJ \ (U1 ∪ U2)))
        (add_le_add (measure_union_le U1 U2) le_rfl))
  have h2 := le_trans h1 (add_le_add (add_le_add hU1 hU2) hAvoid_bound)
  have h1mc4 : 0 < 1 - Real.exp (-c4) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h1msd : 0 < 1 - Real.exp (-(inst.s * inst.tiltedDeltaMin j / 2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  have ha1 : 0 ≤ (inst.K : ℝ) * Real.exp (-inst.cMinTilt j * C_cone / 2) := by positivity
  have ha2 : 0 ≤ (Real.exp (-c4) / (1 - Real.exp (-c4))) * Real.exp (-c5 * C_cone) := by positivity
  have ha3 : 0 ≤ ((inst.K : ℝ) ^ 2 / (1 - Real.exp (-(inst.s * inst.tiltedDeltaMin j / 2)))) *
      Real.exp (-C_cone) := by positivity
  rw [← ENNReal.ofReal_add ha1 ha2, ← ENNReal.ofReal_add (add_nonneg ha1 ha2) ha3] at h2
  exact le_trans h2 (ENNReal.ofReal_le_ofReal hC_sum)

-- Part (d1) of Lemma 4.3: Upward-excursion bound U3
private lemma tube_U3_bound {j : Fin inst.K}
    (hfin : ∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤)
    {ε U : ℝ} (hε0 : 0 < ε) (hU_ge1 : 1 ≤ U) (N : ℕ)
    (hN_le : (N : ℝ) ≤ (4 * (inst.K : ℝ) / (inst.s * inst.tiltedDeltaMin j) + 2) * U)
    (hU_ge2 : 16 * (inst.K : ℝ) * (4 * (inst.K : ℝ) / (inst.s * inst.tiltedDeltaMin j) + 3) /
      (inst.cMinTilt j * ε / 4) ^ 2 ≤ U)
    (θ₀' : Fin inst.K → ℝ) :
    inst.tiltedMeasure j θ₀'
      {ω | ∃ a : Fin inst.K, a ≠ j ∧ ∃ n0 ≤ N, ∃ n, n0 ≤ n ∧ n ≤ N ∧
        (∀ k < n, (ω (k + 1)).1.1 = j ∨ (ω (k + 1)).1.2 = j) ∧
        ε * U / 4 ≤ inst.trajTheta θ₀' ω n a - inst.trajTheta θ₀' ω n0 a} ≤
      ENNReal.ofReal (1 / 8) := by
  have hs := inst.s_pos
  have hδ := inst.tiltedDeltaMin_pos hfin
  have hcmin := inst.cMinTilt_pos hfin
  have hU_pos : 0 < U := by linarith
  let CN : ℝ := 4 * (inst.K : ℝ) / (inst.s * inst.tiltedDeltaMin j)
  let α3 : ℝ := inst.cMinTilt j * ε / 4
  have hKpos := inst.K_cast_pos
  have hCN_pos : 0 < CN := by dsimp only [CN]; positivity
  have hα3_pos : 0 < α3 := by dsimp only [α3]; positivity
  have hsub3 : {ω : ℕ → Step inst.K | ∃ a : Fin inst.K, a ≠ j ∧ ∃ n0 ≤ N, ∃ n, n0 ≤ n ∧ n ≤ N ∧
      (∀ k < n, (ω (k + 1)).1.1 = j ∨ (ω (k + 1)).1.2 = j) ∧
      ε * U / 4 ≤ inst.trajTheta θ₀' ω n a - inst.trajTheta θ₀' ω n0 a} ⊆
      ⋃ a ∈ Finset.univ.erase j, ⋃ n0 ∈ Finset.range (N + 1),
        {ω | ∃ n, n0 ≤ n ∧ n ≤ N ∧ ε * U / 4 ≤
          ∑ k ∈ Finset.Ico n0 n,
            (if inst.isUnorderedPair a j (ω (k + 1)) then inst.stepDelta (ω (k + 1)) a else 0)} := by
    intro ω ⟨a, haj, n0, hn0N, n, hn0n, hnN, hpair, hge⟩
    simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_range,
      Set.mem_setOf_eq]
    refine ⟨a, haj, n0, Nat.lt_succ_of_le hn0N, n, hn0n, hnN, ?_⟩
    have hsum_eq : ∑ k ∈ Finset.Ico n0 n,
          (if inst.isUnorderedPair a j (ω (k + 1)) then inst.stepDelta (ω (k + 1)) a else 0) =
        inst.trajTheta θ₀' ω n a - inst.trajTheta θ₀' ω n0 a := by
      have heq : ∀ k ∈ Finset.Ico n0 n,
          (if inst.isUnorderedPair a j (ω (k + 1)) then inst.stepDelta (ω (k + 1)) a else 0) =
          inst.stepDelta (ω (k + 1)) a := fun k hk =>
        (inst.stepDelta_eq_ite_unordered_of_mem_pair haj (hpair k (Finset.mem_Ico.mp hk).2)).symm
      rw [Finset.sum_congr rfl heq, inst.trajTheta_eq_sum, inst.trajTheta_eq_sum]
      have hsplit := Finset.sum_range_add_sum_Ico (fun k => inst.stepDelta (ω (k + 1)) a) hn0n
      linarith
    rwa [hsum_eq]
  have hbound3 : inst.tiltedMeasure j θ₀'
      {ω | ∃ a : Fin inst.K, a ≠ j ∧ ∃ n0 ≤ N, ∃ n, n0 ≤ n ∧ n ≤ N ∧
        (∀ k < n, (ω (k + 1)).1.1 = j ∨ (ω (k + 1)).1.2 = j) ∧
        ε * U / 4 ≤ inst.trajTheta θ₀' ω n a - inst.trajTheta θ₀' ω n0 a} ≤
      ENNReal.ofReal ((inst.K : ℝ) * ((N : ℝ) + 1) * Real.exp (-α3 * U)) := by
    refine le_trans (measure_mono hsub3) (le_trans (measure_biUnion_finset_le _ _) ?_)
    have ha_le : ∀ a ∈ Finset.univ.erase j,
        inst.tiltedMeasure j θ₀' (⋃ n0 ∈ Finset.range (N + 1),
          {ω | ∃ n, n0 ≤ n ∧ n ≤ N ∧ ε * U / 4 ≤
            ∑ k ∈ Finset.Ico n0 n,
              (if inst.isUnorderedPair a j (ω (k + 1)) then inst.stepDelta (ω (k + 1)) a else 0)}) ≤
        ENNReal.ofReal (((N : ℝ) + 1) * Real.exp (-α3 * U)) := by
      intro a ha
      have haj : a ≠ j := (Finset.mem_erase.mp ha).1
      have hm_pair : MeasurableSet {z : Step inst.K | inst.isUnorderedPair a j z} :=
        (((measurableSet_singleton a).preimage (measurable_fst.comp measurable_fst)).inter
            ((measurableSet_singleton j).preimage (measurable_snd.comp measurable_fst))).union
          (((measurableSet_singleton j).preimage (measurable_fst.comp measurable_fst)).inter
            ((measurableSet_singleton a).preimage (measurable_snd.comp measurable_fst)))
      have hΔm : Measurable (fun z : Step inst.K =>
          if inst.isUnorderedPair a j z then inst.stepDelta z a else 0) :=
        Measurable.ite hm_pair (inst.measurable_stepDelta a) measurable_const
      refine le_trans (measure_biUnion_finset_le _ _) ?_
      calc ∑ n0 ∈ Finset.range (N + 1), _
          ≤ ∑ _ ∈ Finset.range (N + 1), ENNReal.ofReal (Real.exp (-α3 * U)) := by
            refine Finset.sum_le_sum fun n0 _ => ?_
            have hmax := inst.mc_exp_max_upper (inst.tiltedStepKernel j) θ₀' n0 N _ hΔm
              hcmin (by positivity : 0 < ε * U / 4)
              (fun θ => inst.tiltedStep_arm_mgf_le_one hfin haj θ)
            rwa [show -inst.cMinTilt j * (ε * U / 4) = -α3 * U by dsimp only [α3]; ring] at hmax
        _ = ENNReal.ofReal (((N : ℝ) + 1) * Real.exp (-α3 * U)) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            push_cast; rfl
    calc ∑ a ∈ Finset.univ.erase j, _
        ≤ ∑ _ ∈ Finset.univ.erase j, ENNReal.ofReal (((N : ℝ) + 1) * Real.exp (-α3 * U)) :=
          Finset.sum_le_sum ha_le
      _ ≤ ∑ _ : Fin inst.K, ENNReal.ofReal (((N : ℝ) + 1) * Real.exp (-α3 * U)) :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      _ = ENNReal.ofReal ((inst.K : ℝ) * ((N : ℝ) + 1) * Real.exp (-α3 * U)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
  refine le_trans hbound3 (ENNReal.ofReal_le_ofReal ?_)
  have hexp_le : Real.exp (-α3 * U) ≤ 2 / (α3 * U) ^ 2 := by
    have hsq := real_sq_div_two_le_exp (x := α3 * U) (by positivity)
    rw [show -α3 * U = -(α3 * U) by ring, Real.exp_neg, inv_eq_one_div,
        div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith
  have hN1 : (N : ℝ) + 1 ≤ (CN + 3) * U := by
    have h1 : (CN + 2) * U + 1 ≤ (CN + 3) * U := by nlinarith
    exact le_trans (add_le_add_right hN_le 1) h1
  calc (inst.K : ℝ) * ((N : ℝ) + 1) * Real.exp (-α3 * U)
      ≤ (inst.K : ℝ) * ((CN + 3) * U) * (2 / (α3 * U) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hN1 (by positivity))
          hexp_le (Real.exp_pos _).le (by positivity)
    _ = 2 * (inst.K : ℝ) * (CN + 3) / (α3 ^ 2 * U) := by
        field_simp [hα3_pos.ne', hU_pos.ne']
    _ ≤ 1 / 8 := by
        rw [div_le_iff₀ (by positivity : 0 < α3 ^ 2 * U)]
        have hα3_sq : 0 < α3 ^ 2 := sq_pos_of_pos hα3_pos
        have h1 : 16 * (inst.K : ℝ) * (CN + 3) ≤ U * α3 ^ 2 :=
          (div_le_iff₀ hα3_sq).mp hU_ge2
        linarith

-- Part (d2) of Lemma 4.3: Self-balancing binomial bound U4
open Classical in
private lemma tube_U4_bound {j : Fin inst.K}
    (hfin : ∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤)
    {C_cone ε U : ℝ} (hε0 : 0 < ε) (hU_pos : 0 < U)
    (hU_gt_8B : 2 * inst.B < ε * U / 4) (N : ℕ) (hN_ge1 : 1 ≤ N)
    (hN_le : (N : ℝ) ≤ (4 * (inst.K : ℝ) / (inst.s * inst.tiltedDeltaMin j) + 2) * U)
    (hU_ge3 : (2 / ε) * max 0 (Real.log (8 * (inst.K : ℝ) *
      (Real.exp 1 * (4 * (inst.K : ℝ) / (inst.s * inst.tiltedDeltaMin j) + 2) * (8 * inst.B / ε)))) ≤ U)
    {θ₀' : Fin inst.K → ℝ} (hθ₀ : θ₀' ∈ inst.coneSlice j C_cone) :
    let U3 : Set (ℕ → Step inst.K) :=
      {ω | ∃ a : Fin inst.K, a ≠ j ∧ ∃ n0 ≤ N, ∃ n, n0 ≤ n ∧ n ≤ N ∧
        (∀ k < n, (ω (k + 1)).1.1 = j ∨ (ω (k + 1)).1.2 = j) ∧
        ε * U / 4 ≤ inst.trajTheta θ₀' ω n a - inst.trajTheta θ₀' ω n0 a}
    inst.tiltedMeasure j θ₀'
      {ω | inst.ValidTraj ω ∧
        (∀ k < N, (ω (k + 1)).1.1 = j ∨ (ω (k + 1)).1.2 = j) ∧
        ω ∉ U3 ∧
        ∃ n ≤ N, ∃ a : Fin inst.K, a ≠ j ∧ ∃ b : Fin inst.K, b ≠ j ∧
          ε * U < inst.trajTheta θ₀' ω n a - inst.trajTheta θ₀' ω n b} ≤
      ENNReal.ofReal (1 / 8) := by
  intro U3
  have hs := inst.s_pos
  have hδ := inst.tiltedDeltaMin_pos hfin
  have hB := inst.B_pos
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  let CN : ℝ := 4 * (inst.K : ℝ) / (inst.s * inst.tiltedDeltaMin j)
  let Cbase : ℝ := Real.exp 1 * (CN + 2) * (8 * inst.B / ε)
  have hCN_pos : 0 < CN := by dsimp only [CN]; positivity
  have hCbase_pos : 0 < Cbase := by dsimp only [Cbase]; positivity
  let p_bin : ℝ := Real.exp (-(ε * U / 2))
  let q_bin : ℝ := ε * U / (8 * inst.B)
  have hp_pos : 0 < p_bin := Real.exp_pos _
  have hq_ge1 : 1 ≤ q_bin := by
    dsimp only [q_bin]; rw [one_le_div (by positivity)]; linarith
  have hq_pos : 0 < q_bin := lt_of_lt_of_le zero_lt_one hq_ge1
  have hCbase_p : Cbase * p_bin ≤ 1 / (8 * (inst.K : ℝ)) := by
    have hlog : Real.log (8 * (inst.K : ℝ) * Cbase) ≤ ε * U / 2 := by
      have h1 : Real.log (8 * (inst.K : ℝ) * Cbase) ≤ max 0 (Real.log (8 * (inst.K : ℝ) * Cbase)) :=
        le_max_right _ _
      have h2 : max 0 (Real.log (8 * (inst.K : ℝ) * Cbase)) ≤ ε * U / 2 := by
        have hm := mul_le_mul_of_nonneg_left hU_ge3 (by positivity : 0 ≤ ε / 2)
        have hcancel : ε / 2 * (2 / ε * max 0 (Real.log (8 * (inst.K : ℝ) * Cbase))) =
            max 0 (Real.log (8 * (inst.K : ℝ) * Cbase)) := by field_simp [hε0.ne']
        dsimp only [Cbase, CN] at hcancel ⊢; linarith
      linarith
    have hexp : p_bin ≤ (8 * (inst.K : ℝ) * Cbase)⁻¹ := by
      dsimp only [p_bin]
      rw [← Real.exp_log (show 0 < 8 * (inst.K : ℝ) * Cbase by positivity), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc Cbase * p_bin
        ≤ Cbase * (8 * (inst.K : ℝ) * Cbase)⁻¹ := mul_le_mul_of_nonneg_left hexp hCbase_pos.le
      _ = 1 / (8 * (inst.K : ℝ)) := by field_simp [hCbase_pos.ne', inst.K_cast_pos.ne']
  have hratio_le : Real.exp 1 * (N : ℝ) * p_bin / q_bin ≤ 1 / (8 * (inst.K : ℝ)) := by
    have h1 : Real.exp 1 * (N : ℝ) / q_bin ≤ Cbase := by
      dsimp only [Cbase, q_bin]
      rw [div_le_iff₀ (by positivity)]
      calc Real.exp 1 * (N : ℝ)
          ≤ Real.exp 1 * ((CN + 2) * U) := mul_le_mul_of_nonneg_left hN_le (Real.exp_pos _).le
        _ = Real.exp 1 * (CN + 2) * (8 * inst.B / ε) * (ε * U / (8 * inst.B)) := by
            field_simp [hε0.ne', hB.ne']
    calc Real.exp 1 * (N : ℝ) * p_bin / q_bin
        = (Real.exp 1 * (N : ℝ) / q_bin) * p_bin := by ring
      _ ≤ Cbase * p_bin := mul_le_mul_of_nonneg_right h1 hp_pos.le
      _ ≤ 1 / (8 * (inst.K : ℝ)) := hCbase_p
  have hNp_lt_q : (N : ℝ) * p_bin < q_bin := by
    have hlt1 : 1 / (8 * (inst.K : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have he1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hdiv_lt : (N : ℝ) * p_bin / q_bin < 1 := by
      have hle : (N : ℝ) * p_bin / q_bin ≤ Real.exp 1 * (N : ℝ) * p_bin / q_bin := by
        have hnn : 0 ≤ (N : ℝ) * p_bin / q_bin := by positivity
        have hm1 : (N : ℝ) * p_bin / q_bin * 1 ≤ (N : ℝ) * p_bin / q_bin * Real.exp 1 :=
          mul_le_mul_of_nonneg_left he1.le hnn
        have hrew : (N : ℝ) * p_bin / q_bin * Real.exp 1 = Real.exp 1 * (N : ℝ) * p_bin / q_bin := by ring
        linarith
      exact lt_of_le_of_lt (le_trans hle hratio_le) hlt1
    exact (div_lt_one hq_pos).mp hdiv_lt
  let A_b : Fin inst.K → ∀ k : ℕ, Set (Π _ : Finset.Iic k, Step inst.K) := fun b k =>
    {h | ∃ a : Fin inst.K, a ≠ j ∧
      ε * U / 2 < inst.prefixTheta θ₀' k h a - inst.prefixTheta θ₀' k h b}
  let E_b : Fin inst.K → ∀ k : ℕ, Set (Π _ : Finset.Iic (k + 1), Step inst.K) := fun b k =>
    {h | inst.isUnorderedPair b j (h ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩)}
  have hA_meas : ∀ b k, MeasurableSet (A_b b k) := fun b k => by
    have heq : A_b b k = ⋃ a : {a : Fin inst.K // a ≠ j},
        {h | ε * U / 2 < inst.prefixTheta θ₀' k h a.1 - inst.prefixTheta θ₀' k h b} := by
      ext h; simp [A_b]
    rw [heq]
    exact MeasurableSet.iUnion fun a => measurableSet_lt measurable_const
      (((measurable_pi_apply a.1).comp (inst.measurable_prefixTheta θ₀' k)).sub
        ((measurable_pi_apply b).comp (inst.measurable_prefixTheta θ₀' k)))
  have hE_meas : ∀ b k, MeasurableSet (E_b b k) := fun b k => by
    have hm_pair : MeasurableSet {z : Step inst.K | inst.isUnorderedPair b j z} :=
      (((measurableSet_singleton b).preimage (measurable_fst.comp measurable_fst)).inter
          ((measurableSet_singleton j).preimage (measurable_snd.comp measurable_fst))).union
        (((measurableSet_singleton j).preimage (measurable_fst.comp measurable_fst)).inter
          ((measurableSet_singleton b).preimage (measurable_snd.comp measurable_fst)))
    exact hm_pair.preimage (measurable_pi_apply (⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (k + 1)))
  have hsub4 : {ω : ℕ → Step inst.K | inst.ValidTraj ω ∧
      (∀ k < N, (ω (k + 1)).1.1 = j ∨ (ω (k + 1)).1.2 = j) ∧
      ω ∉ U3 ∧
      ∃ n ≤ N, ∃ a : Fin inst.K, a ≠ j ∧ ∃ b : Fin inst.K, b ≠ j ∧
        ε * U < inst.trajTheta θ₀' ω n a - inst.trajTheta θ₀' ω n b} ⊆
      ⋃ b ∈ Finset.univ.erase j,
        {ω | q_bin ≤ ∑ k ∈ Finset.range N,
          if Preorder.frestrictLe k ω ∈ A_b b k ∧ Preorder.frestrictLe (k + 1) ω ∈ E_b b k
          then (1 : ℝ) else 0} := by
    intro ω ⟨hval, hpair, hnotU3, n, hnN, a0, ha0j, b0, hb0j, hdiff0⟩
    simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_setOf_eq]
    have hne_er : (Finset.univ.erase j).Nonempty := inst.erase_univ_nonempty j
    obtain ⟨b, hb_mem, hb_min⟩ := Finset.exists_min_image (Finset.univ.erase j)
      (fun c => inst.trajTheta θ₀' ω n c) hne_er
    have hbj : b ≠ j := (Finset.mem_erase.mp hb_mem).1
    refine ⟨b, hbj, ?_⟩
    let M : ℕ → ℝ := fun k =>
      (Finset.univ.erase j).sup' hne_er (fun a => inst.trajTheta θ₀' ω k a)
    have hM_ge : ∀ k (a : Fin inst.K), a ≠ j → inst.trajTheta θ₀' ω k a ≤ M k := fun k a haj =>
      Finset.le_sup' (f := fun a => inst.trajTheta θ₀' ω k a) (Finset.mem_erase.mpr ⟨haj, Finset.mem_univ a⟩)
    have hM_att : ∀ k, ∃ a : Fin inst.K, a ≠ j ∧ M k = inst.trajTheta θ₀' ω k a := fun k => by
      obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_sup' hne_er (fun a => inst.trajTheta θ₀' ω k a)
      exact ⟨a, (Finset.mem_erase.mp ha).1, heq⟩
    have hM0_diff : M 0 - inst.trajTheta θ₀' ω 0 b ≤ ε * U / 2 := by
      obtain ⟨a, haj, ha_eq⟩ := hM_att 0
      rw [ha_eq]; simp only [trajTheta]
      have ha_le := (hθ₀.2 a haj).2
      have hb_ge := (hθ₀.2 b hbj).1
      linarith
    have hMn_diff : ε * U < M n - inst.trajTheta θ₀' ω n b := by
      have h1 : inst.trajTheta θ₀' ω n a0 ≤ M n := hM_ge n a0 ha0j
      have h2 : inst.trajTheta θ₀' ω n b ≤ inst.trajTheta θ₀' ω n b0 :=
        hb_min b0 (Finset.mem_erase.mpr ⟨hb0j, Finset.mem_univ b0⟩)
      linarith
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      rw [hn0] at hMn_diff
      have hεU : 0 < ε * U := mul_pos hε0 hU_pos
      linarith
    classical
    let S_le := (Finset.range n).filter (fun k => M k - inst.trajTheta θ₀' ω k b ≤ ε * U / 2)
    have h0_mem : 0 ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn_pos, hM0_diff⟩
    set n0 := S_le.max' ⟨0, h0_mem⟩
    have hn0_mem := Finset.max'_mem S_le ⟨0, h0_mem⟩
    have hn0_lt : n0 < n := Finset.mem_range.mp (Finset.mem_filter.mp hn0_mem).1
    have hn0_le_diff : M n0 - inst.trajTheta θ₀' ω n0 b ≤ ε * U / 2 :=
      (Finset.mem_filter.mp hn0_mem).2
    have hafter_gt : ∀ k, n0 < k → k < n → ε * U / 2 < M k - inst.trajTheta θ₀' ω k b := by
      intro k hk1 hk2
      by_contra hle; push_neg at hle
      have hk_mem : k ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk2, hle⟩
      exact not_le_of_gt hk1 (Finset.le_max' S_le k hk_mem)
    have hstep_n0 : M (n0 + 1) - inst.trajTheta θ₀' ω (n0 + 1) b ≤ ε * U / 2 + inst.B := by
      obtain ⟨a1, ha1j, ha1_eq⟩ := hM_att (n0 + 1)
      rw [ha1_eq]
      have hstep_a1 : inst.trajTheta θ₀' ω (n0 + 1) a1 =
          inst.trajTheta θ₀' ω n0 a1 + inst.stepDelta (ω (n0 + 1)) a1 := rfl
      have hstep_b : inst.trajTheta θ₀' ω (n0 + 1) b =
          inst.trajTheta θ₀' ω n0 b + inst.stepDelta (ω (n0 + 1)) b := rfl
      have hbound_diff : inst.stepDelta (ω (n0 + 1)) a1 - inst.stepDelta (ω (n0 + 1)) b ≤ inst.B := by
        have hp_n0 := hpair n0 (lt_of_lt_of_le hn0_lt hnN)
        have hval_n0 := hval (n0 + 1)
        by_cases hab : a1 = b
        · subst hab; linarith [inst.B_pos]
        · by_cases h1 : inst.isUnorderedPair a1 j (ω (n0 + 1))
          · have h2 : ¬ inst.isUnorderedPair b j (ω (n0 + 1)) := by
              intro h2'; rcases h1 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rcases h2' with ⟨s1, s2⟩ | ⟨s1, s2⟩
              · exact hab (r1.symm.trans s1)
              · exact ha1j (r1.symm.trans s1)
              · exact hbj (s1.symm.trans r1)
              · exact hab (r2.symm.trans s2)
            have hdb : inst.stepDelta (ω (n0 + 1)) b = 0 := by
              rw [inst.stepDelta_eq_ite_unordered_of_mem_pair hbj hp_n0, if_neg h2]
            have hda := (abs_le.mp (inst.abs_stepDelta_le hval_n0 a1)).2
            linarith
          · have hda : inst.stepDelta (ω (n0 + 1)) a1 = 0 := by
              rw [inst.stepDelta_eq_ite_unordered_of_mem_pair ha1j hp_n0, if_neg h1]
            have hdb := (abs_le.mp (inst.abs_stepDelta_le hval_n0 b)).1
            linarith
      have ha1_le := hM_ge n0 a1 ha1j
      linarith
    have hMn_le : M n ≤ M (n0 + 1) + ε * U / 4 := by
      obtain ⟨an, hanj, han_eq⟩ := hM_att n
      rw [han_eq]
      have hnot_ge : ¬ (ε * U / 4 ≤ inst.trajTheta θ₀' ω n an - inst.trajTheta θ₀' ω (n0 + 1) an) := by
        intro hge
        exact hnotU3 ⟨an, hanj, n0 + 1, by omega, n, by omega, hnN,
          fun k hk => hpair k (lt_of_lt_of_le hk hnN), hge⟩
      have hle1 : inst.trajTheta θ₀' ω (n0 + 1) an ≤ M (n0 + 1) := hM_ge (n0 + 1) an hanj
      linarith
    have hdrop_b : ε * U / 8 ≤ inst.trajTheta θ₀' ω (n0 + 1) b - inst.trajTheta θ₀' ω n b := by linarith
    have hsum_drop : inst.trajTheta θ₀' ω (n0 + 1) b - inst.trajTheta θ₀' ω n b ≤
        inst.B * ∑ k ∈ Finset.Ico (n0 + 1) n,
          if Preorder.frestrictLe k ω ∈ A_b b k ∧ Preorder.frestrictLe (k + 1) ω ∈ E_b b k
          then (1 : ℝ) else 0 := by
      have htel : inst.trajTheta θ₀' ω (n0 + 1) b - inst.trajTheta θ₀' ω n b =
          ∑ k ∈ Finset.Ico (n0 + 1) n, -inst.stepDelta (ω (k + 1)) b := by
        rw [Finset.sum_neg_distrib, inst.trajTheta_eq_sum, inst.trajTheta_eq_sum]
        have hsp := Finset.sum_range_add_sum_Ico (fun k => inst.stepDelta (ω (k + 1)) b)
          (show n0 + 1 ≤ n by omega)
        linarith
      rw [htel, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : n0 < k := by have := (Finset.mem_Ico.mp hk).1; omega
      have hk2 : k < n := (Finset.mem_Ico.mp hk).2
      have hA_hold : Preorder.frestrictLe k ω ∈ A_b b k := by
        obtain ⟨a, haj, ha_eq⟩ := hM_att k
        refine ⟨a, haj, ?_⟩
        rw [inst.prefixTheta_frestrictLe, ← ha_eq]
        exact hafter_gt k hk1 hk2
      by_cases hE_hold : inst.isUnorderedPair b j (ω (k + 1))
      · have hAE : Preorder.frestrictLe k ω ∈ A_b b k ∧ Preorder.frestrictLe (k + 1) ω ∈ E_b b k :=
          ⟨hA_hold, hE_hold⟩
        rw [if_pos hAE, mul_one]
        have := (abs_le.mp (inst.abs_stepDelta_le (hval (k + 1)) b)).1
        linarith
      · have h0 : inst.stepDelta (ω (k + 1)) b = 0 := by
          rw [inst.stepDelta_eq_ite_unordered_of_mem_pair hbj (hpair k (lt_of_lt_of_le hk2 hnN)),
              if_neg hE_hold]
        rw [h0, neg_zero]
        by_cases hAE : Preorder.frestrictLe k ω ∈ A_b b k ∧ Preorder.frestrictLe (k + 1) ω ∈ E_b b k
        · rw [if_pos hAE]; linarith
        · rw [if_neg hAE, mul_zero]
    have hIco_le_range :
        ∑ k ∈ Finset.Ico (n0 + 1) n,
          (if Preorder.frestrictLe k ω ∈ A_b b k ∧ Preorder.frestrictLe (k + 1) ω ∈ E_b b k
            then (1 : ℝ) else 0) ≤
        ∑ k ∈ Finset.range N,
          (if Preorder.frestrictLe k ω ∈ A_b b k ∧ Preorder.frestrictLe (k + 1) ω ∈ E_b b k
            then (1 : ℝ) else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hnN))
        (fun _ _ _ => by split_ifs <;> norm_num)
    have hge_q : q_bin ≤ ∑ k ∈ Finset.Ico (n0 + 1) n,
        (if Preorder.frestrictLe k ω ∈ A_b b k ∧ Preorder.frestrictLe (k + 1) ω ∈ E_b b k
          then (1 : ℝ) else 0) := by
      dsimp only [q_bin]; rw [div_le_iff₀ (by positivity)]; linarith
    exact le_trans hge_q hIco_le_range
  refine le_trans (measure_mono hsub4) (le_trans (measure_biUnion_finset_le _ _) ?_)
  have hb_bound : ∀ b ∈ Finset.univ.erase j,
      inst.tiltedMeasure j θ₀'
        {ω | q_bin ≤ ∑ k ∈ Finset.range N,
          if Preorder.frestrictLe k ω ∈ A_b b k ∧ Preorder.frestrictLe (k + 1) ω ∈ E_b b k
          then (1 : ℝ) else 0} ≤
      ENNReal.ofReal (1 / (8 * (inst.K : ℝ))) := by
    intro b hb
    have hbj : b ≠ j := (Finset.mem_erase.mp hb).1
    have hcond : ∀ k < N, ∀ h ∈ A_b b k,
        inst.tiltedStepKernel j (inst.prefixTheta θ₀' k h)
          {z | snocIic h z ∈ E_b b k} ≤ ENNReal.ofReal p_bin := by
      intro k _ h ⟨a, haj, hdiff⟩
      have hnot : ¬ (k + 1 ≤ k) := by omega
      have hset : {z : Step inst.K | snocIic h z ∈ E_b b k} =
          {z : Step inst.K | inst.isUnorderedPair b j z} := by
        ext z; simp [E_b, snocIic, hnot]
      rw [hset]
      refine le_trans (inst.tiltedStep_unordered_pair_le hbj haj _) (ENNReal.ofReal_le_ofReal ?_)
      exact Real.exp_le_exp.mpr (by linarith)
    have hbin := inst.mc_adapted_binomial_tail (inst.tiltedStepKernel j) θ₀' N hN_ge1
      hp_pos hNp_lt_q (A_b b) (E_b b) (hA_meas b) (hE_meas b) hcond
    have hbin' : inst.tiltedMeasure j θ₀'
        {ω | q_bin ≤ ∑ k ∈ Finset.range N,
          if Preorder.frestrictLe k ω ∈ A_b b k ∧ Preorder.frestrictLe (k + 1) ω ∈ E_b b k
          then (1 : ℝ) else 0} ≤
        ENNReal.ofReal ((Real.exp 1 * (N : ℝ) * p_bin / q_bin) ^ q_bin) := by
      refine le_trans (measure_mono ?_) hbin
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      refine le_trans hω (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
      by_cases h : Preorder.frestrictLe k ω ∈ A_b b k ∧ Preorder.frestrictLe (k + 1) ω ∈ E_b b k <;>
        simp [h]
    refine le_trans hbin' (ENNReal.ofReal_le_ofReal ?_)
    have hbase_nn : 0 ≤ Real.exp 1 * (N : ℝ) * p_bin / q_bin := by positivity
    have hbase_le1 : 1 / (8 * (inst.K : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc (Real.exp 1 * (N : ℝ) * p_bin / q_bin) ^ q_bin
        ≤ (1 / (8 * (inst.K : ℝ))) ^ q_bin :=
          Real.rpow_le_rpow hbase_nn hratio_le hq_pos.le
      _ ≤ (1 / (8 * (inst.K : ℝ))) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) hbase_le1 hq_ge1
      _ = 1 / (8 * (inst.K : ℝ)) := Real.rpow_one _
  calc ∑ b ∈ Finset.univ.erase j, _
      ≤ ∑ _ ∈ Finset.univ.erase j, ENNReal.ofReal (1 / (8 * (inst.K : ℝ))) :=
        Finset.sum_le_sum hb_bound
    _ ≤ ∑ _ : Fin inst.K, ENNReal.ofReal (1 / (8 * (inst.K : ℝ))) :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    _ = ENNReal.ofReal (1 / 8) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; field_simp [inst.K_cast_pos.ne']

-- Part (d) of Lemma 4.3: Combined threshold and self-balancing bounds U3 and U4
lemma tube_U3_U4_bound {j : Fin inst.K}
    (hfin : ∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤)
    {C_cone ε : ℝ} (_hC : inst.B < C_cone) (hε0 : 0 < ε) (hε10 : ε < 1 / 10) :
    ∃ T1 : ℕ, 3 ≤ T1 ∧ ∀ T ≥ T1,
      C_cone + inst.B < inst.U_tilt ε T ∧
      2 * inst.B < ε * inst.U_tilt ε T / 4 ∧
      ∀ θ₀' ∈ inst.coneSlice j C_cone,
        let U := inst.U_tilt ε T
        let N := inst.N_tilt j ε T
        let U3 : Set (ℕ → Step inst.K) :=
          {ω | ∃ a : Fin inst.K, a ≠ j ∧ ∃ n0 ≤ N, ∃ n, n0 ≤ n ∧ n ≤ N ∧
            (∀ k < n, (ω (k + 1)).1.1 = j ∨ (ω (k + 1)).1.2 = j) ∧
            ε * U / 4 ≤ inst.trajTheta θ₀' ω n a - inst.trajTheta θ₀' ω n0 a}
        let U4 : Set (ℕ → Step inst.K) :=
          {ω | inst.ValidTraj ω ∧
            (∀ k < N, (ω (k + 1)).1.1 = j ∨ (ω (k + 1)).1.2 = j) ∧
            ω ∉ U3 ∧
            ∃ n ≤ N, ∃ a : Fin inst.K, a ≠ j ∧ ∃ b : Fin inst.K, b ≠ j ∧
              ε * U < inst.trajTheta θ₀' ω n a - inst.trajTheta θ₀' ω n b}
        inst.tiltedMeasure j θ₀' U3 ≤ ENNReal.ofReal (1 / 8) ∧
        inst.tiltedMeasure j θ₀' U4 ≤ ENNReal.ofReal (1 / 8) := by
  have hs := inst.s_pos
  have hδ := inst.tiltedDeltaMin_pos hfin
  have h1m2ε : 0 < 1 - 2 * ε := by linarith
  let CN : ℝ := 4 * (inst.K : ℝ) / (inst.s * inst.tiltedDeltaMin j)
  let α3 : ℝ := inst.cMinTilt j * ε / 4
  let Cbase : ℝ := Real.exp 1 * (CN + 2) * (8 * inst.B / ε)
  let U_thr1 : ℝ := max (C_cone + inst.B + 1) (max (8 * inst.B / ε + 1) 1)
  let U_thr2 : ℝ := 16 * (inst.K : ℝ) * (CN + 3) / α3 ^ 2 + 1
  let U_thr3 : ℝ := (2 / ε) * max 0 (Real.log (8 * (inst.K : ℝ) * Cbase)) + 1
  let U_thr : ℝ := max U_thr1 (max U_thr2 U_thr3)
  let T1 : ℕ := max 3 (Nat.ceil (Real.exp ((inst.K : ℝ) / (1 - 2 * ε) * U_thr)) + 1)
  refine ⟨T1, le_max_left _ _, fun T hT => ?_⟩
  have hU_ge : U_thr ≤ inst.U_tilt ε T := by
    have hT_gt : Real.exp ((inst.K : ℝ) / (1 - 2 * ε) * U_thr) < (T : ℝ) := by
      have h1 : Nat.ceil (Real.exp ((inst.K : ℝ) / (1 - 2 * ε) * U_thr)) + 1 ≤ T :=
        le_trans (le_max_right _ _) hT
      have h2 : Real.exp ((inst.K : ℝ) / (1 - 2 * ε) * U_thr) ≤
          (Nat.ceil (Real.exp ((inst.K : ℝ) / (1 - 2 * ε) * U_thr)) : ℝ) := Nat.le_ceil _
      have h3 : ((Nat.ceil (Real.exp ((inst.K : ℝ) / (1 - 2 * ε) * U_thr)) : ℝ) + 1) ≤ (T : ℝ) := by
        exact_mod_cast h1
      linarith
    have hlog : (inst.K : ℝ) / (1 - 2 * ε) * U_thr ≤ Real.log (T : ℝ) := by
      rw [← Real.log_exp ((inst.K : ℝ) / (1 - 2 * ε) * U_thr)]
      exact Real.log_le_log (Real.exp_pos _) hT_gt.le
    unfold U_tilt
    have hKpos := inst.K_cast_pos
    calc U_thr = (1 - 2 * ε) / (inst.K : ℝ) * ((inst.K : ℝ) / (1 - 2 * ε) * U_thr) := by
          field_simp [h1m2ε.ne', hKpos.ne']
      _ ≤ (1 - 2 * ε) / (inst.K : ℝ) * Real.log (T : ℝ) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
  set U := inst.U_tilt ε T
  set N := inst.N_tilt j ε T
  have hU_ge1 : 1 ≤ U := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hU_ge)
  have hU_pos : 0 < U := by linarith
  have hU_gt_CB : C_cone + inst.B < U := by
    have : C_cone + inst.B + 1 ≤ U := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hU_ge)
    linarith
  have hU_gt_8B : 2 * inst.B < ε * U / 4 := by
    have h1 : 8 * inst.B / ε + 1 ≤ U :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hU_ge)
    have h2 : 8 * inst.B / ε < U := by linarith
    have h3 : 8 * inst.B < ε * U := (div_lt_iff₀ hε0).mp h2 |> fun h => by linarith
    linarith
  have hU_ge2 : 16 * (inst.K : ℝ) * (CN + 3) / α3 ^ 2 ≤ U := by
    have h1 : U_thr2 ≤ U := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hU_ge)
    dsimp only [U_thr2] at h1; linarith
  have hU_ge3 : (2 / ε) * max 0 (Real.log (8 * (inst.K : ℝ) * Cbase)) ≤ U := by
    have h1 : U_thr3 ≤ U := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hU_ge)
    dsimp only [U_thr3] at h1; linarith
  have hN_ge1 : 1 ≤ N := by dsimp only [N, N_tilt]; omega
  have hN_le : (N : ℝ) ≤ (CN + 2) * U := by
    have hUeq : inst.U_tilt ε T = U := rfl
    dsimp only [N, N_tilt, CN]
    rw [hUeq]
    have harg : 0 ≤ 4 * (inst.K : ℝ) * U / (inst.s * inst.tiltedDeltaMin j) := by positivity
    have hceil : (Nat.ceil (4 * (inst.K : ℝ) * U / (inst.s * inst.tiltedDeltaMin j)) : ℝ) <
        4 * (inst.K : ℝ) * U / (inst.s * inst.tiltedDeltaMin j) + 1 := Nat.ceil_lt_add_one harg
    have hrew : 4 * (inst.K : ℝ) * U / (inst.s * inst.tiltedDeltaMin j) =
        4 * (inst.K : ℝ) / (inst.s * inst.tiltedDeltaMin j) * U := by ring
    have hdist : (4 * (inst.K : ℝ) / (inst.s * inst.tiltedDeltaMin j) + 2) * U =
        4 * (inst.K : ℝ) / (inst.s * inst.tiltedDeltaMin j) * U + 2 * U := by ring
    push_cast; linarith [hceil, hrew, hdist, hU_ge1]
  refine ⟨hU_gt_CB, hU_gt_8B, fun θ₀' hθ₀ => ?_⟩
  exact ⟨inst.tube_U3_bound hfin hε0 hU_ge1 N hN_le hU_ge2 θ₀',
    inst.tube_U4_bound hfin hε0 hU_pos hU_gt_8B N hN_ge1 hN_le hU_ge3 hθ₀⟩

-- Helper (f) of Lemma 4.3: Likelihood-ratio upper bound on tubeEvent
private lemma tube_untilt_LR_bound (hΛ : inst.LambdaENN ≠ ⊤)
    {j : Fin inst.K} (hj_eq : inst.lambdaSum j = inst.LambdaENN)
    {C_cone ε U : ℝ} (hC : inst.B < C_cone) (hU_gt_CB : C_cone + inst.B < U)
    {θ₀' : Fin inst.K → ℝ} (hθ₀ : θ₀' ∈ inst.coneSlice j C_cone) (N : ℕ)
    {ω : ℕ → Step inst.K} (hω : ω ∈ inst.tubeEvent j θ₀' C_cone ε U N) :
    ∏ k ∈ Finset.range ((inst.tauHit j θ₀' U N).toFun ω), inst.stepLR j (ω (k + 1)) ≤
      Real.exp ((inst.Lambda / inst.η) * (1 + ε) * U) := by
  have hfin : ∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤ :=
    fun i hij => inst.lambdaPair_ne_top_of_minArm hΛ hj_eq hij
  set m := (inst.tauHit j θ₀' U N).toFun ω
  have hmN : m ≤ N := (inst.tauHit j θ₀' U N).le_bound ω
  have hmem : Preorder.frestrictLe m ω ∈ inst.tubePrefixSet j θ₀' C_cone ε U N m :=
    (inst.tubeEvent_eq_iff_prefix j θ₀' C_cone ε U N m hmN ω).mp ⟨rfl, hω⟩
  rcases hmem with ⟨_, hbefore, hat, hpair, hbal, _, hval⟩
  have hm_pos : 1 ≤ m := by
    by_contra h0; have hm0 : m = 0 := by omega
    obtain ⟨a, ha⟩ := inst.erase_univ_nonempty j
    have haj : a ≠ j := (Finset.mem_erase.mp ha).1
    have h1 := hat a haj
    rw [inst.prefixTheta_frestrictLe, hm0] at h1
    simp only [trajTheta] at h1
    linarith [(hθ₀.2 a haj).1]
  obtain ⟨a_star, has_ne, has_gt⟩ := hbefore ⟨m - 1, by omega⟩
  have hpre_m1 : prefixRestrict (Nat.le_of_lt (show m - 1 < m by omega)) (Preorder.frestrictLe m ω) =
      Preorder.frestrictLe (m - 1) ω := rfl
  rw [hpre_m1, inst.prefixTheta_frestrictLe] at has_gt
  have has_m : -U - inst.B ≤ inst.trajTheta θ₀' ω m a_star := by
    have hm_eq : m = (m - 1) + 1 := by omega
    have hstep : inst.trajTheta θ₀' ω m a_star =
        inst.trajTheta θ₀' ω (m - 1) a_star + inst.stepDelta (ω m) a_star := by
      conv_lhs => rw [hm_eq]
      simp only [trajTheta, ← hm_eq]
    have hval_m : inst.ValidStep (ω m) := by
      have := hval ⟨m - 1, by omega⟩
      simpa [Preorder.frestrictLe, show m - 1 + 1 = m by omega] using this
    have habs := (abs_le.mp (inst.abs_stepDelta_le hval_m a_star)).1
    linarith
  have hdrop_i : ∀ i : Fin inst.K, i < j →
      -(inst.trajTheta θ₀' ω m i - θ₀' i) ≤ (1 + ε) * U := by
    intro i hij
    have hbal_m := hbal ⟨m, Nat.lt_succ_self m⟩ a_star has_ne i hij.ne
    have hpre_m : prefixRestrict (Nat.le_of_lt_succ (Nat.lt_succ_self m)) (Preorder.frestrictLe m ω) =
        Preorder.frestrictLe m ω := rfl
    rw [hpre_m, inst.prefixTheta_frestrictLe] at hbal_m
    have hi0 := (hθ₀.2 i hij.ne).2
    linarith
  have hprod_eq : ∏ k ∈ Finset.range m, inst.stepLR j (ω (k + 1)) =
      Real.exp (∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j),
        ((inst.lambdaPair i j).toReal / inst.η) * (-(inst.trajTheta θ₀' ω m i - θ₀' i))) := by
    have hstep_exp : ∀ k ∈ Finset.range m,
        inst.stepLR j (ω (k + 1)) = Real.exp (∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j),
          -((inst.lambdaPair i j).toReal / inst.η) * inst.stepDelta (ω (k + 1)) i) := by
      intro k hk
      have hkm : k < m := Finset.mem_range.mp hk
      have hpk : (ω (k + 1)).1.1 = j ∨ (ω (k + 1)).1.2 = j := hpair ⟨k, hkm⟩
      unfold stepLR
      rw [← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij : i < j := (Finset.mem_filter.mp hi).2
      rw [inst.stepDelta_eq_ite_unordered_of_mem_pair hij.ne hpk]
      split_ifs <;> ring
    rw [Finset.prod_congr rfl hstep_exp, ← Real.exp_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, inst.trajTheta_eq_sum]; ring
  rw [hprod_eq]
  refine Real.exp_le_exp.mpr ?_
  calc ∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j),
          ((inst.lambdaPair i j).toReal / inst.η) * (-(inst.trajTheta θ₀' ω m i - θ₀' i))
      ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j),
          ((inst.lambdaPair i j).toReal / inst.η) * ((1 + ε) * U) :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hdrop_i i (Finset.mem_filter.mp hi).2)
            (div_nonneg ENNReal.toReal_nonneg inst.hη_pos.le)
    _ = (∑ i ∈ Finset.univ.filter (fun i : Fin inst.K => i < j), (inst.lambdaPair i j).toReal) /
          inst.η * ((1 + ε) * U) := by
        rw [← Finset.sum_mul, ← Finset.sum_div]
    _ = (inst.Lambda / inst.η) * (1 + ε) * U := by
        rw [inst.sum_lambdaPair_toReal_eq_Lambda hΛ hj_eq]; ring

-- Helper (g) of Lemma 4.3: Deterministic gap bounds on tubeEvent
private lemma tube_gap_bounds {j : Fin inst.K} {C_cone ε : ℝ} {T N : ℕ}
    (hC_pos : 0 < C_cone) (hε0 : 0 < ε) (hε10 : ε < 1 / 10) (hT3 : 3 ≤ T)
    {θ₀' : Fin inst.K → ℝ} (hθ₀ : θ₀' ∈ inst.coneSlice j C_cone)
    {ω : ℕ → Step inst.K} (hω : ω ∈ inst.tubeEvent j θ₀' C_cone ε (inst.U_tilt ε T) N) :
    let U := inst.U_tilt ε T
    let m := (inst.tauHit j θ₀' U N).toFun ω
    m ≤ N ∧
    (∀ n < m,
      1 / (inst.K : ℝ) < inst.softmax (inst.trajTheta θ₀' ω n) j ∧
      ∀ a : Fin inst.K, a ≠ j →
        inst.trajTheta θ₀' ω n a < inst.trajTheta θ₀' ω n j) ∧
    (∀ n < m, ∃ a : Fin inst.K, a ≠ j ∧
      inst.trajTheta θ₀' ω n j - inst.trajTheta θ₀' ω n a ≤ (1 - ε) * Real.log (T : ℝ)) ∧
    (∀ a : Fin inst.K, a ≠ j →
      (1 - 2 * ε) * Real.log (T : ℝ) ≤
        inst.trajTheta θ₀' ω m j - inst.trajTheta θ₀' ω m a) := by
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  have hKsub : ((inst.K - 1 : ℕ) : ℝ) = (inst.K : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := inst.hK; omega)]; simp
  set U := inst.U_tilt ε T
  set m := (inst.tauHit j θ₀' U N).toFun ω
  have hmN : m ≤ N := (inst.tauHit j θ₀' U N).le_bound ω
  have hmem : Preorder.frestrictLe m ω ∈ inst.tubePrefixSet j θ₀' C_cone ε U N m :=
    (inst.tubeEvent_eq_iff_prefix j θ₀' C_cone ε U N m hmN ω).mp ⟨rfl, hω⟩
  rcases hmem with ⟨_, hbefore, hat, _, hbal, hup, _⟩
  rw [inst.prefixTheta_frestrictLe] at hat
  refine ⟨hmN, ?_, ?_, ?_⟩
  · intro n hn
    have hpre : prefixRestrict (Nat.le_of_lt_succ (Nat.lt_succ_of_le hn.le)) (Preorder.frestrictLe m ω) =
        Preorder.frestrictLe n ω := rfl
    have hup_n : ∀ a : Fin inst.K, a ≠ j → inst.trajTheta θ₀' ω n a ≤ -C_cone / 2 := fun a haj => by
      have h := hup ⟨n, Nat.lt_succ_of_le hn.le⟩ a haj
      rwa [hpre, inst.prefixTheta_frestrictLe] at h
    have hsum0 : ∑ a : Fin inst.K, inst.trajTheta θ₀' ω n a = 0 :=
      inst.sum_trajTheta hθ₀.1 ω n
    have hsum_er : ∑ a ∈ Finset.univ.erase j, inst.trajTheta θ₀' ω n a = -inst.trajTheta θ₀' ω n j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum0; linarith
    have hθj_pos : 0 < inst.trajTheta θ₀' ω n j := by
      have hle_sum : ∑ a ∈ Finset.univ.erase j, inst.trajTheta θ₀' ω n a ≤
          ∑ _ ∈ Finset.univ.erase j, (-C_cone / 2) :=
        Finset.sum_le_sum fun a ha => hup_n a (Finset.mem_erase.mp ha).1
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, hKsub, hsum_er] at hle_sum
      nlinarith
    have hlt_j : ∀ a : Fin inst.K, a ≠ j → inst.trajTheta θ₀' ω n a < inst.trajTheta θ₀' ω n j :=
      fun a haj => lt_of_le_of_lt (hup_n a haj) (by linarith)
    refine ⟨?_, hlt_j⟩
    unfold softmax
    rw [div_lt_div_iff₀ inst.K_cast_pos (inst.softmaxZ_pos _), one_mul]
    unfold softmaxZ
    have hZ_lt : ∑ a : Fin inst.K, Real.exp (inst.trajTheta θ₀' ω n a) <
        (inst.K : ℝ) * Real.exp (inst.trajTheta θ₀' ω n j) := by
      have hrhs : (inst.K : ℝ) * Real.exp (inst.trajTheta θ₀' ω n j) =
          ∑ _ : Fin inst.K, Real.exp (inst.trajTheta θ₀' ω n j) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hrhs]
      obtain ⟨a0, ha0⟩ := inst.erase_univ_nonempty j
      exact Finset.sum_lt_sum
        (fun a _ => by
          by_cases haj : a = j
          · subst haj; exact le_rfl
          · exact (Real.exp_lt_exp.mpr (hlt_j a haj)).le)
        ⟨a0, Finset.mem_univ a0, Real.exp_lt_exp.mpr (hlt_j a0 (Finset.mem_erase.mp ha0).1)⟩
    linarith
  · intro n hn
    obtain ⟨a_star, has_ne, has_gt⟩ := hbefore ⟨n, hn⟩
    have hpre1 : prefixRestrict (Nat.le_of_lt hn) (Preorder.frestrictLe m ω) =
        Preorder.frestrictLe n ω := rfl
    rw [hpre1, inst.prefixTheta_frestrictLe] at has_gt
    refine ⟨a_star, has_ne, ?_⟩
    have hpre2 : prefixRestrict (Nat.le_of_lt_succ (Nat.lt_succ_of_le hn.le)) (Preorder.frestrictLe m ω) =
        Preorder.frestrictLe n ω := rfl
    have hlow_all : ∀ c : Fin inst.K, c ≠ j → -(1 + ε) * U < inst.trajTheta θ₀' ω n c := by
      intro c hcj
      have hb := hbal ⟨n, Nat.lt_succ_of_le hn.le⟩ a_star has_ne c hcj
      rw [hpre2, inst.prefixTheta_frestrictLe] at hb
      linarith
    have hsum0 : ∑ c : Fin inst.K, inst.trajTheta θ₀' ω n c = 0 :=
      inst.sum_trajTheta hθ₀.1 ω n
    have hsum_er : ∑ c ∈ Finset.univ.erase j, inst.trajTheta θ₀' ω n c = -inst.trajTheta θ₀' ω n j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum0; linarith
    have hge_sum : ∑ _ ∈ Finset.univ.erase j, (-(1 + ε) * U) ≤
        ∑ c ∈ Finset.univ.erase j, inst.trajTheta θ₀' ω n c :=
      Finset.sum_le_sum fun c hc => (hlow_all c (Finset.mem_erase.mp hc).1).le
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hKsub, hsum_er] at hge_sum
    have hdist_gap : ((inst.K : ℝ) - 1) * (-(1 + ε) * U) + (-U) =
        -(((inst.K : ℝ) + ((inst.K : ℝ) - 1) * ε) * U) := by ring
    have hgap1 : inst.trajTheta θ₀' ω n j - inst.trajTheta θ₀' ω n a_star ≤
        ((inst.K : ℝ) + ((inst.K : ℝ) - 1) * ε) * U := by linarith
    have hgap2 : ((inst.K : ℝ) + ((inst.K : ℝ) - 1) * ε) * U ≤ (1 - ε) * Real.log (T : ℝ) := by
      dsimp only [U, U_tilt]
      have heq : ((inst.K : ℝ) + ((inst.K : ℝ) - 1) * ε) * ((1 - 2 * ε) / (inst.K : ℝ) * Real.log (T : ℝ)) =
          ((1 + ((inst.K : ℝ) - 1) / (inst.K : ℝ) * ε) * (1 - 2 * ε)) * Real.log (T : ℝ) := by
        field_simp [inst.K_cast_pos.ne']
      rw [heq]
      refine mul_le_mul_of_nonneg_right ?_ hlogT_pos.le
      have hfrac : ((inst.K : ℝ) - 1) / (inst.K : ℝ) ≤ 1 := by
        rw [div_le_one inst.K_cast_pos]; linarith
      have h1 : 1 + ((inst.K : ℝ) - 1) / (inst.K : ℝ) * ε ≤ 1 + ε := by nlinarith
      nlinarith
    exact le_trans hgap1 hgap2
  · intro a haj
    have hsum0 : ∑ c : Fin inst.K, inst.trajTheta θ₀' ω m c = 0 :=
      inst.sum_trajTheta hθ₀.1 ω m
    have hsum_er : ∑ c ∈ Finset.univ.erase j, inst.trajTheta θ₀' ω m c = -inst.trajTheta θ₀' ω m j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum0; linarith
    have hle_sum : ∑ c ∈ Finset.univ.erase j, inst.trajTheta θ₀' ω m c ≤
        ∑ _ ∈ Finset.univ.erase j, (-U) :=
      Finset.sum_le_sum fun c hc => hat c (Finset.mem_erase.mp hc).1
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hKsub, hsum_er] at hle_sum
    have hKU : (inst.K : ℝ) * U = (1 - 2 * ε) * Real.log (T : ℝ) := by
      dsimp only [U, U_tilt]; field_simp [inst.K_cast_pos.ne']
    have hdist : ((inst.K : ℝ) - 1) * (-U) = -((inst.K : ℝ) * U) + U := by ring
    have ha_le := hat a haj
    linarith

-- Lemma 4.3: Full Tube Survival Under Tilting, Untilting, and Deterministic Gap Bounds
theorem tube_survival_and_untilt (hΛ : inst.LambdaENN ≠ ⊤)
    {j : Fin inst.K} (hj_eq : inst.lambdaSum j = inst.LambdaENN)
    {ε : ℝ} (hε0 : 0 < ε) (hε10 : ε < 1 / 10) :
    ∃ C_cone : ℝ, inst.B < C_cone ∧
      ∃ T1 : ℕ, 3 ≤ T1 ∧ ∀ T ≥ T1, ∀ θ₀' ∈ inst.coneSlice j C_cone,
        let U := inst.U_tilt ε T
        let N := inst.N_tilt j ε T
        ENNReal.ofReal (1 / 2) ≤
          inst.tiltedMeasure j θ₀' (inst.tubeEvent j θ₀' C_cone ε U N) ∧
        ENNReal.ofReal ((1 / 2) * Real.exp (-(inst.Lambda / inst.η) * (1 + ε) * U)) ≤
          inst.jumpMeasure θ₀' (inst.tubeEvent j θ₀' C_cone ε U N) ∧
        ∀ ω ∈ inst.tubeEvent j θ₀' C_cone ε U N,
          let m := (inst.tauHit j θ₀' U N).toFun ω
          m ≤ N ∧
          (∀ n < m,
            1 / (inst.K : ℝ) < inst.softmax (inst.trajTheta θ₀' ω n) j ∧
            ∀ a : Fin inst.K, a ≠ j →
              inst.trajTheta θ₀' ω n a < inst.trajTheta θ₀' ω n j) ∧
          (∀ n < m, ∃ a : Fin inst.K, a ≠ j ∧
            inst.trajTheta θ₀' ω n j - inst.trajTheta θ₀' ω n a ≤ (1 - ε) * Real.log (T : ℝ)) ∧
          (∀ a : Fin inst.K, a ≠ j →
            (1 - 2 * ε) * Real.log (T : ℝ) ≤
              inst.trajTheta θ₀' ω m j - inst.trajTheta θ₀' ω m a) := by
  have hfin : ∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤ :=
    fun i hij => inst.lambdaPair_ne_top_of_minArm hΛ hj_eq hij
  obtain ⟨C_cone, hC, hC_sum⟩ := inst.tube_choose_C_cone hfin
  obtain ⟨T1, hT1_3, hT1⟩ := inst.tube_U3_U4_bound hfin hC hε0 hε10
  refine ⟨C_cone, hC, T1, hT1_3, fun T hT θ₀' hθ₀ => ?_⟩
  obtain ⟨hU_gt_CB, _, hU34⟩ := hT1 T hT
  have hT3 : 3 ≤ T := le_trans hT1_3 hT
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  have hC_pos : 0 < C_cone := lt_trans inst.B_pos hC
  have hs := inst.s_pos
  have hδ := inst.tiltedDeltaMin_pos hfin
  set U := inst.U_tilt ε T
  set N := inst.N_tilt j ε T
  have hU_pos : 0 < U := lt_trans (by linarith [inst.B_pos]) hU_gt_CB
  let U1 : Set (ℕ → Step inst.K) :=
    {ω | ∃ a : Fin inst.K, a ≠ j ∧ ∃ n ≤ N,
      (∀ k < n, (ω (k + 1)).1.1 = j ∨ (ω (k + 1)).1.2 = j) ∧
      -C_cone / 2 < inst.trajTheta θ₀' ω n a}
  let U2 : Set (ℕ → Step inst.K) :=
    {ω | ∃ n ≤ N, (∀ k < n, (ω (k + 1)).1.1 = j ∨ (ω (k + 1)).1.2 = j) ∧
      inst.trajTheta θ₀' ω n j <
        3 * ((inst.K : ℝ) - 1) / 4 * C_cone + (1 / 2) * (inst.s * inst.tiltedDeltaMin j) * (n : ℝ)}
  let AvoidJ : Set (ℕ → Step inst.K) :=
    {ω | ∃ k < N, (ω (k + 1)).1.1 ≠ j ∧ (ω (k + 1)).1.2 ≠ j}
  let U3 : Set (ℕ → Step inst.K) :=
    {ω | ∃ a : Fin inst.K, a ≠ j ∧ ∃ n0 ≤ N, ∃ n, n0 ≤ n ∧ n ≤ N ∧
      (∀ k < n, (ω (k + 1)).1.1 = j ∨ (ω (k + 1)).1.2 = j) ∧
      ε * U / 4 ≤ inst.trajTheta θ₀' ω n a - inst.trajTheta θ₀' ω n0 a}
  let U4 : Set (ℕ → Step inst.K) :=
    {ω | inst.ValidTraj ω ∧
      (∀ k < N, (ω (k + 1)).1.1 = j ∨ (ω (k + 1)).1.2 = j) ∧
      ω ∉ U3 ∧
      ∃ n ≤ N, ∃ a : Fin inst.K, a ≠ j ∧ ∃ b : Fin inst.K, b ≠ j ∧
        ε * U < inst.trajTheta θ₀' ω n a - inst.trajTheta θ₀' ω n b}
  have h12A := inst.tube_U1_U2_avoidJ_bound hfin hC hC_sum hθ₀ N
  obtain ⟨hU3, hU4⟩ := hU34 θ₀' hθ₀
  have hgood_sub : ({ω | inst.ValidTraj ω} \ ((U1 ∪ U2 ∪ AvoidJ) ∪ U3 ∪ U4)) ⊆
      inst.tubeEvent j θ₀' C_cone ε U N := by
    intro ω ⟨hval, hnot_bad⟩
    have hnot12A : ω ∉ U1 ∪ U2 ∪ AvoidJ := fun h => hnot_bad (Or.inl (Or.inl h))
    have hnotU1 : ω ∉ U1 := fun h => hnot12A (Or.inl (Or.inl h))
    have hnotU2 : ω ∉ U2 := fun h => hnot12A (Or.inl (Or.inr h))
    have hnotAv : ω ∉ AvoidJ := fun h => hnot12A (Or.inr h)
    have hnotU3 : ω ∉ U3 := fun h => hnot_bad (Or.inl (Or.inr h))
    have hnotU4 : ω ∉ U4 := fun h => hnot_bad (Or.inr h)
    have hall_pair : ∀ k < N, (ω (k + 1)).1.1 = j ∨ (ω (k + 1)).1.2 = j := by
      intro k hk; by_contra h; push_neg at h; exact hnotAv ⟨k, hk, h⟩
    have hbal_all : ∀ n ≤ N, ∀ a : Fin inst.K, a ≠ j → ∀ b : Fin inst.K, b ≠ j →
        inst.trajTheta θ₀' ω n a - inst.trajTheta θ₀' ω n b ≤ ε * U := by
      intro n hn a haj b hbj
      by_contra hgt; push_neg at hgt
      exact hnotU4 ⟨hval, hall_pair, hnotU3, n, hn, a, haj, b, hbj, hgt⟩
    have hup_all : ∀ n ≤ N, ∀ a : Fin inst.K, a ≠ j → inst.trajTheta θ₀' ω n a ≤ -C_cone / 2 := by
      intro n hn a haj
      by_contra hgt; push_neg at hgt
      exact hnotU1 ⟨a, haj, n, hn, fun k hk => hall_pair k (lt_of_lt_of_le hk hn), hgt⟩
    have hθN_j : 2 * (inst.K : ℝ) * U ≤ inst.trajTheta θ₀' ω N j := by
      have hge : 3 * ((inst.K : ℝ) - 1) / 4 * C_cone +
          (1 / 2) * (inst.s * inst.tiltedDeltaMin j) * (N : ℝ) ≤ inst.trajTheta θ₀' ω N j := by
        by_contra hlt; push_neg at hlt
        exact hnotU2 ⟨N, le_rfl, hall_pair, hlt⟩
      have hN_ge : 4 * (inst.K : ℝ) * U / (inst.s * inst.tiltedDeltaMin j) ≤ (N : ℝ) := by
        have hUeq : inst.U_tilt ε T = U := rfl
        dsimp only [N, N_tilt]; rw [hUeq]
        have := Nat.le_ceil (4 * (inst.K : ℝ) * U / (inst.s * inst.tiltedDeltaMin j))
        push_cast; linarith
      have hmul : 2 * (inst.K : ℝ) * U ≤ (1 / 2) * (inst.s * inst.tiltedDeltaMin j) * (N : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hN_ge (by positivity : 0 ≤ (1 / 2) * (inst.s * inst.tiltedDeltaMin j))
        have h2 : (1 / 2) * (inst.s * inst.tiltedDeltaMin j) *
            (4 * (inst.K : ℝ) * U / (inst.s * inst.tiltedDeltaMin j)) = 2 * (inst.K : ℝ) * U := by
          field_simp [hs.ne', hδ.ne']; ring
        linarith
      have hK1 : (0 : ℝ) < (inst.K : ℝ) - 1 := by linarith
      have hC_term : 0 ≤ 3 * ((inst.K : ℝ) - 1) / 4 * C_cone := by positivity
      linarith
    have hhit_N : ∀ a : Fin inst.K, a ≠ j → inst.trajTheta θ₀' ω N a ≤ -U := by
      intro a haj
      have hsum0 : ∑ c : Fin inst.K, inst.trajTheta θ₀' ω N c = 0 :=
        inst.sum_trajTheta hθ₀.1 ω N
      have hsum_er : ∑ c ∈ Finset.univ.erase j, inst.trajTheta θ₀' ω N c = -inst.trajTheta θ₀' ω N j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum0; linarith
      have hle_sum : ∑ _ ∈ Finset.univ.erase j, (inst.trajTheta θ₀' ω N a - ε * U) ≤
          ∑ c ∈ Finset.univ.erase j, inst.trajTheta θ₀' ω N c :=
        Finset.sum_le_sum fun c hc => by
          have := hbal_all N le_rfl a haj c (Finset.mem_erase.mp hc).1; linarith
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, hsum_er] at hle_sum
      have hKsub : ((inst.K - 1 : ℕ) : ℝ) = (inst.K : ℝ) - 1 := by
        rw [Nat.cast_sub (by have := inst.hK; omega)]; simp
      rw [hKsub] at hle_sum
      have hK1 : (0 : ℝ) < (inst.K : ℝ) - 1 := by linarith
      have hdiff_id : ((inst.K : ℝ) - 1) * (-U - ε * U) - (-2 * (inst.K : ℝ) * U) =
          ((inst.K : ℝ) * (1 - ε) + 1 + ε) * U := by ring
      have hpos_coeff : 0 < (inst.K : ℝ) * (1 - ε) + 1 + ε := by nlinarith
      have hmul_gt : -2 * (inst.K : ℝ) * U < ((inst.K : ℝ) - 1) * (-U - ε * U) := by
        nlinarith [mul_pos hpos_coeff hU_pos]
      nlinarith
    classical
    have hex_hit : ∃ n, n ≤ N ∧ ∀ a : Fin inst.K, a ≠ j → inst.trajTheta θ₀' ω n a ≤ -U := ⟨N, le_rfl, hhit_N⟩
    set m := Nat.find hex_hit
    have hm_spec := Nat.find_spec hex_hit
    have hmN : m ≤ N := hm_spec.1
    simp only [tubeEvent, Set.mem_iUnion, Finset.mem_range, Set.mem_preimage]
    refine ⟨m, Nat.lt_succ_of_le hmN, hmN, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r
      have hmin := Nat.find_min hex_hit r.2
      have hnot : ¬ (∀ a : Fin inst.K, a ≠ j → inst.trajTheta θ₀' ω r.1 a ≤ -U) :=
        fun h => hmin ⟨le_trans (Nat.le_of_lt r.2) hmN, h⟩
      push_neg at hnot
      rcases hnot with ⟨a, haj, ha_gt⟩
      have hpre : prefixRestrict (Nat.le_of_lt r.2) (Preorder.frestrictLe m ω) =
          Preorder.frestrictLe r.1 ω := rfl
      refine ⟨a, haj, ?_⟩
      rwa [hpre, inst.prefixTheta_frestrictLe]
    · intro a haj; rw [inst.prefixTheta_frestrictLe]; exact hm_spec.2 a haj
    · intro k; exact hall_pair k.1 (lt_of_lt_of_le k.2 hmN)
    · intro r a haj b hbj
      have hpre : prefixRestrict (Nat.le_of_lt_succ r.2) (Preorder.frestrictLe m ω) =
          Preorder.frestrictLe r.1 ω := rfl
      rw [hpre, inst.prefixTheta_frestrictLe]
      exact hbal_all r.1 (le_trans (Nat.le_of_lt_succ r.2) hmN) a haj b hbj
    · intro r a haj
      have hpre : prefixRestrict (Nat.le_of_lt_succ r.2) (Preorder.frestrictLe m ω) =
          Preorder.frestrictLe r.1 ω := rfl
      rw [hpre, inst.prefixTheta_frestrictLe]
      exact hup_all r.1 (le_trans (Nat.le_of_lt_succ r.2) hmN) a haj
    · intro k; exact hval (k.1 + 1)
  have hbad_le : inst.tiltedMeasure j θ₀' ((U1 ∪ U2 ∪ AvoidJ) ∪ U3 ∪ U4) ≤ ENNReal.ofReal (1 / 2) := by
    have h1 : inst.tiltedMeasure j θ₀' ((U1 ∪ U2 ∪ AvoidJ) ∪ U3 ∪ U4) ≤
        inst.tiltedMeasure j θ₀' (U1 ∪ U2 ∪ AvoidJ) + inst.tiltedMeasure j θ₀' U3 +
        inst.tiltedMeasure j θ₀' U4 :=
      le_trans (measure_union_le ((U1 ∪ U2 ∪ AvoidJ) ∪ U3) U4)
        (add_le_add (measure_union_le (U1 ∪ U2 ∪ AvoidJ) U3) le_rfl)
    have h2 := le_trans h1 (add_le_add (add_le_add h12A hU3) hU4)
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at h2
    refine le_trans h2 (ENNReal.ofReal_le_ofReal (by norm_num))
  have htilt_ge : ENNReal.ofReal (1 / 2) ≤
      inst.tiltedMeasure j θ₀' (inst.tubeEvent j θ₀' C_cone ε U N) := by
    have hval_meas : MeasurableSet {ω : ℕ → Step inst.K | inst.ValidTraj ω} := by
      have heq : {ω : ℕ → Step inst.K | inst.ValidTraj ω} =
          ⋂ n : ℕ, (fun ω : ℕ → Step inst.K => ω n) ⁻¹' {z | inst.ValidStep z} := by
        ext ω; simp [ValidTraj]
      rw [heq]
      exact MeasurableSet.iInter fun n => inst.measurableSet_validStep.preimage (measurable_pi_apply n)
    have hval1 : inst.tiltedMeasure j θ₀' {ω | inst.ValidTraj ω} = 1 :=
      (prob_compl_eq_zero_iff hval_meas).mp
        (ae_iff.mp (inst.tilted_ae_validTraj j θ₀'))
    have hcov : {ω | inst.ValidTraj ω} ⊆
        inst.tubeEvent j θ₀' C_cone ε U N ∪ ((U1 ∪ U2 ∪ AvoidJ) ∪ U3 ∪ U4) := by
      intro ω hω
      by_cases hb : ω ∈ (U1 ∪ U2 ∪ AvoidJ) ∪ U3 ∪ U4
      · exact Or.inr hb
      · exact Or.inl (hgood_sub ⟨hω, hb⟩)
    have hsum1 : (1 : ℝ≥0∞) ≤
        inst.tiltedMeasure j θ₀' (inst.tubeEvent j θ₀' C_cone ε U N) + ENNReal.ofReal (1 / 2) := by
      calc (1 : ℝ≥0∞) = inst.tiltedMeasure j θ₀' {ω | inst.ValidTraj ω} := hval1.symm
        _ ≤ inst.tiltedMeasure j θ₀' (inst.tubeEvent j θ₀' C_cone ε U N ∪ ((U1 ∪ U2 ∪ AvoidJ) ∪ U3 ∪ U4)) :=
            measure_mono hcov
        _ ≤ inst.tiltedMeasure j θ₀' (inst.tubeEvent j θ₀' C_cone ε U N) +
              inst.tiltedMeasure j θ₀' ((U1 ∪ U2 ∪ AvoidJ) ∪ U3 ∪ U4) := measure_union_le _ _
        _ ≤ _ := add_le_add le_rfl hbad_le
    have h1eq : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [h1eq] at hsum1
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hsum1
  set L : ℝ := Real.exp ((inst.Lambda / inst.η) * (1 + ε) * U)
  have hL_pos : 0 < L := Real.exp_pos _
  have hRN := inst.tilted_radon_nikodym_stop_bound hfin θ₀' (inst.tauHit j θ₀' U N)
    (inst.tubeEvent j θ₀' C_cone ε U N) (inst.tubePrefixSet j θ₀' C_cone ε U N)
    (fun m _ => inst.measurableSet_tubePrefixSet j θ₀' C_cone ε U N m)
    (fun m hm ω => inst.tubeEvent_eq_iff_prefix j θ₀' C_cone ε U N m hm ω)
    hL_pos (fun ω hω => inst.tube_untilt_LR_bound hΛ hj_eq hC hU_gt_CB hθ₀ N hω)
  have hjump_ge : ENNReal.ofReal ((1 / 2) * Real.exp (-(inst.Lambda / inst.η) * (1 + ε) * U)) ≤
      inst.jumpMeasure θ₀' (inst.tubeEvent j θ₀' C_cone ε U N) := by
    refine le_trans ?_ hRN
    have heq : ENNReal.ofReal ((1 / 2) * Real.exp (-(inst.Lambda / inst.η) * (1 + ε) * U)) =
        ENNReal.ofReal L⁻¹ * ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hL_pos.le), mul_comm]
      congr 1; dsimp only [L]; rw [← Real.exp_neg]; congr 2; ring
    rw [heq]
    exact mul_le_mul_left' htilt_ge _
  exact ⟨htilt_ge, hjump_ge, fun ω hω => inst.tube_gap_bounds hC_pos hε0 hε10 hT3 hθ₀ hω⟩

-- Section 4.3a: Geometric Holding-Time Lower Bounds on geomExpect

lemma tsum_geomWeight_mul_succ_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑' k : ℕ, geomWeight p k * ENNReal.ofReal ((k : ℝ) + 1) ≤ ENNReal.ofReal p⁻¹ := by
  have h1mp : 0 ≤ 1 - p := by linarith
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  have hsum_eq : ∑ k ∈ Finset.range n, geomWeight p k * ENNReal.ofReal ((k : ℝ) + 1) =
      ENNReal.ofReal (∑ k ∈ Finset.range n, (1 - p) ^ k * p * ((k : ℝ) + 1)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold geomWeight
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 - p) ^ k * p)]
  rw [hsum_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  set q := 1 - p
  have hq0 : 0 ≤ q := h1mp
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have htel : ∑ k ∈ Finset.range n, q ^ k * p * ((k : ℝ) + 1) =
      (∑ k ∈ Finset.range n, q ^ k) - (n : ℝ) * q ^ n := by
    have hp_eq : p = 1 - q := by dsimp only [q]; ring
    rw [hp_eq]
    clear hsum_eq
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, pow_succ]
      push_cast; ring
  rw [htel]
  have hgeo := geom_sum_le_inv hq0 hq1 n
  have hinv : 1 / (1 - q) = p⁻¹ := by dsimp only [q]; rw [show 1 - (1 - p) = p by ring, one_div]
  rw [hinv] at hgeo
  have hnn : 0 ≤ (n : ℝ) * q ^ n := by positivity
  linarith

lemma tsum_geomWeight_tail_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (H : ℕ) :
    ENNReal.ofReal ((1 - p) ^ H) ≤
      ∑' k : ℕ, geomWeight p k * (if H ≤ k then (1 : ℝ≥0∞) else 0) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hshift : ∑' k : ℕ, geomWeight p (k + H) = ENNReal.ofReal ((1 - p) ^ H) := by
    have hrew : ∀ k : ℕ, geomWeight p (k + H) = ENNReal.ofReal ((1 - p) ^ H) * geomWeight p k := by
      intro k; unfold geomWeight
      rw [← ENNReal.ofReal_mul (pow_nonneg hq0 H)]
      congr 1; rw [pow_add]; ring
    simp_rw [hrew, ENNReal.tsum_mul_left, tsum_geomWeight hp0 hp1, mul_one]
  rw [← hshift]
  have hcomp := ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective H)
    (fun k => geomWeight p k * (if H ≤ k then (1 : ℝ≥0∞) else 0))
  refine le_trans ?_ hcomp
  refine le_of_eq (tsum_congr fun k => ?_)
  have hle : H ≤ k + H := Nat.le_add_left H k
  rw [if_pos hle, mul_one]

lemma geomExpect_blockStart_le : ∀ (m : ℕ) (p : Fin m → ℝ),
    (∀ r, 0 < p r ∧ p r ≤ 1) →
    geomExpect m p (fun g => ENNReal.ofReal (blockStart g m : ℝ)) ≤
      ENNReal.ofReal (∑ r : Fin m, (p r)⁻¹)
  | 0, _, _ => by simp [geomExpect, blockStart]
  | m + 1, p, hp => by
    unfold geomExpect
    have hsplit : ∀ k g,
        ENNReal.ofReal (blockStart (consNat k g) (m + 1) : ℝ) =
        ENNReal.ofReal ((k : ℝ) + 1) + ENNReal.ofReal (blockStart g m : ℝ) := by
      intro k g
      have hbs : blockStart (consNat k g) (m + 1) = (k + 1) + blockStart g m := by
        unfold blockStart
        rw [Finset.sum_range_succ']
        simp [consNat, add_comm]
      rw [hbs, Nat.cast_add, Nat.cast_add, Nat.cast_one,
          ENNReal.ofReal_add (by positivity) (Nat.cast_nonneg _)]
    simp_rw [hsplit, geomExpect_add, geomExpect_const m (fun i => p i.succ) (fun i => hp i.succ),
      mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
      tsum_geomWeight (hp 0).1 (hp 0).2, one_mul]
    have ih := geomExpect_blockStart_le m (fun i => p i.succ) (fun i => hp i.succ)
    have h1 := tsum_geomWeight_mul_succ_le (hp 0).1 (hp 0).2
    refine le_trans (add_le_add h1 ih) ?_
    rw [← ENNReal.ofReal_add (inv_nonneg.mpr (hp 0).1.le)
          (Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hp i.succ).1.le),
        Fin.sum_univ_succ]

lemma geomExpect_prod_split : ∀ (m T : ℕ) (hm : m < T) (p : Fin T → ℝ),
    (∀ r, 0 < p r ∧ p r ≤ 1) →
    ∀ (f1 : (ℕ → ℕ) → ℝ≥0∞),
      (∀ g₁ g₂, (∀ r < m, g₁ r = g₂ r) → f1 g₁ = f1 g₂) →
      ∀ (f2 : ℕ → ℝ≥0∞),
      geomExpect T p (fun g => f1 g * f2 (g m)) =
        geomExpect m (fun i => p ⟨i.1, lt_trans i.2 hm⟩) f1 *
          (∑' k : ℕ, geomWeight (p ⟨m, hm⟩) k * f2 k)
  | 0, 0, hm, _, _, _, _, _ => absurd hm (Nat.not_lt_zero 0)
  | 0, T + 1, _, p, hp, f1, hf1, f2 => by
    unfold geomExpect
    have hconst : ∀ k g, f1 (consNat k g) * f2 (consNat k g 0) = f1 (fun _ => 0) * f2 k := fun k g => by
      rw [hf1 (consNat k g) (fun _ => 0) (fun _ hr => absurd hr (Nat.not_lt_zero _))]; rfl
    simp_rw [hconst, geomExpect_const T (fun i => p i.succ) (fun i => hp i.succ)]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    change geomWeight (p 0) k * (f1 (fun _ => 0) * f2 k) = f1 (fun _ => 0) * (geomWeight (p 0) k * f2 k)
    rw [← mul_assoc, mul_comm (geomWeight (p 0) k), mul_assoc]
  | m + 1, 0, hm, _, _, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, T + 1, hm, p, hp, f1, hf1, f2 => by
    unfold geomExpect
    have hm' : m < T := Nat.lt_of_succ_lt_succ hm
    have hstep : ∀ k : ℕ,
        geomExpect T (fun i => p i.succ) (fun g => f1 (consNat k g) * f2 (consNat k g (m + 1))) =
        geomExpect m (fun i => p ⟨i.1 + 1, Nat.succ_lt_succ (lt_trans i.2 hm')⟩) (fun g => f1 (consNat k g)) *
          (∑' l : ℕ, geomWeight (p ⟨m + 1, hm⟩) l * f2 l) := fun k => by
      have h := geomExpect_prod_split m T hm' (fun i => p i.succ) (fun i => hp i.succ)
        (fun g => f1 (consNat k g))
        (fun g₁ g₂ hg => hf1 (consNat k g₁) (consNat k g₂) fun r hr => by
          cases r with
          | zero => rfl
          | succ r => exact hg r (Nat.lt_of_succ_lt_succ hr))
        f2
      exact h
    simp_rw [hstep, ← mul_assoc]
    rw [ENNReal.tsum_mul_right]
    rfl

lemma geomExpect_block_event_ge {T m H : ℕ} (hm : m < T) (hT : 1 ≤ T)
    (p : Fin T → ℝ) (hp : ∀ r, 0 < p r ∧ p r ≤ 1)
    (hmean : ∑ r : Fin m, (p ⟨r.1, lt_trans r.2 hm⟩)⁻¹ ≤ (T : ℝ) / 4) :
    ENNReal.ofReal ((1 / 2) * (1 - p ⟨m, hm⟩) ^ H) ≤
      geomExpect T p (fun g => if blockStart g m ≤ T / 2 ∧ H ≤ g m then 1 else 0) := by
  have hprod : (fun g : ℕ → ℕ => if blockStart g m ≤ T / 2 ∧ H ≤ g m then (1 : ℝ≥0∞) else 0) =
      fun g => (if blockStart g m ≤ T / 2 then (1 : ℝ≥0∞) else 0) *
        (if H ≤ g m then (1 : ℝ≥0∞) else 0) := by
    funext g; by_cases h1 : blockStart g m ≤ T / 2 <;> by_cases h2 : H ≤ g m <;> simp [h1, h2]
  rw [hprod]
  have hf1_dep : ∀ g₁ g₂ : ℕ → ℕ, (∀ r < m, g₁ r = g₂ r) →
      (if blockStart g₁ m ≤ T / 2 then (1 : ℝ≥0∞) else 0) =
      (if blockStart g₂ m ≤ T / 2 then (1 : ℝ≥0∞) else 0) := by
    intro g₁ g₂ hg
    have hbs : blockStart g₁ m = blockStart g₂ m := by
      unfold blockStart
      exact Finset.sum_congr rfl fun r hr => by rw [hg r (Finset.mem_range.mp hr)]
    rw [hbs]
  rw [geomExpect_prod_split m T hm p hp (fun g => if blockStart g m ≤ T / 2 then 1 else 0)
    hf1_dep (fun k => if H ≤ k then 1 else 0)]
  let pm : Fin m → ℝ := fun i => p ⟨i.1, lt_trans i.2 hm⟩
  have hpm : ∀ i, 0 < pm i ∧ pm i ≤ 1 := fun i => hp ⟨i.1, lt_trans i.2 hm⟩
  -- Lower bound first factor by 1/2 via Markov
  have hfac1 : ENNReal.ofReal (1 / 2) ≤
      geomExpect m pm (fun g => if blockStart g m ≤ T / 2 then 1 else 0) := by
    have hsum1 : geomExpect m pm (fun g => if blockStart g m ≤ T / 2 then 1 else 0) +
        geomExpect m pm (fun g => if T / 2 < blockStart g m then 1 else 0) = 1 := by
      rw [← geomExpect_add]
      have h1 : (fun g : ℕ → ℕ =>
          (if blockStart g m ≤ T / 2 then (1 : ℝ≥0∞) else 0) +
          (if T / 2 < blockStart g m then (1 : ℝ≥0∞) else 0)) = fun _ => 1 := by
        funext g
        by_cases h : blockStart g m ≤ T / 2
        · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
        · rw [if_neg h, if_pos (not_le.mp h), zero_add]
      rw [h1, geomExpect_const m pm hpm]
    have hmarkov : ENNReal.ofReal ((T : ℝ) / 2) *
        geomExpect m pm (fun g => if T / 2 < blockStart g m then 1 else 0) ≤
        ENNReal.ofReal ((T : ℝ) / 4) := by
      rw [← geomExpect_mul_const]
      have hpt : ∀ g : ℕ → ℕ,
          ENNReal.ofReal ((T : ℝ) / 2) * (if T / 2 < blockStart g m then (1 : ℝ≥0∞) else 0) ≤
          ENNReal.ofReal (blockStart g m : ℝ) := by
        intro g
        by_cases h : T / 2 < blockStart g m
        · rw [if_pos h, mul_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have hnat : T ≤ 2 * blockStart g m := by omega
          have hreal : (T : ℝ) ≤ 2 * (blockStart g m : ℝ) := by exact_mod_cast hnat
          linarith
        · rw [if_neg h, mul_zero]; exact zero_le _
      exact le_trans (geomExpect_mono m pm hpt)
        (le_trans (geomExpect_blockStart_le m pm hpm) (ENNReal.ofReal_le_ofReal hmean))
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hbad_le : geomExpect m pm (fun g => if T / 2 < blockStart g m then 1 else 0) ≤
        ENNReal.ofReal (1 / 2) := by
      have hne0 : ENNReal.ofReal ((T : ℝ) / 2) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hle_div : geomExpect m pm (fun g => if T / 2 < blockStart g m then 1 else 0) ≤
          ENNReal.ofReal ((T : ℝ) / 4) / ENNReal.ofReal ((T : ℝ) / 2) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top)).mpr
          (by rwa [mul_comm])
      refine le_trans hle_div ?_
      rw [← ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (T : ℝ) / 2)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp [hTpos.ne']; ring))
    have h1eq : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have hle1 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) ≤
        geomExpect m pm (fun g => if blockStart g m ≤ T / 2 then 1 else 0) +
          ENNReal.ofReal (1 / 2) := by
      calc ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2)
          = 1 := h1eq.symm
        _ = geomExpect m pm (fun g => if blockStart g m ≤ T / 2 then 1 else 0) +
              geomExpect m pm (fun g => if T / 2 < blockStart g m then 1 else 0) := hsum1.symm
        _ ≤ _ := add_le_add le_rfl hbad_le
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hle1
  have hfac2 : ENNReal.ofReal ((1 - p ⟨m, hm⟩) ^ H) ≤
      ∑' k : ℕ, geomWeight (p ⟨m, hm⟩) k * (if H ≤ k then (1 : ℝ≥0∞) else 0) :=
    tsum_geomWeight_tail_ge (hp ⟨m, hm⟩).1 (hp ⟨m, hm⟩).2 H
  rw [ENNReal.ofReal_mul (by norm_num)]
  exact mul_le_mul' hfac1 hfac2

-- Auxiliary pNonDiag bounds needed in Proposition 4.4

lemma pNonDiag_ge_of_normInf_le {θ : Fin inst.K → ℝ} {M : ℝ} (hM : inst.thetaNormInf θ ≤ M) :
    2 * Real.exp (-4 * M) / (inst.K : ℝ) ^ 2 ≤ inst.pNonDiag θ := by
  have hM0 : 0 ≤ M := le_trans (inst.thetaNormInf_nonneg θ) hM
  have hZ : inst.softmaxZ θ ≤ (inst.K : ℝ) * Real.exp M := by
    unfold softmaxZ
    calc ∑ a : Fin inst.K, Real.exp (θ a)
        ≤ ∑ _ : Fin inst.K, Real.exp M := Finset.sum_le_sum fun a _ =>
          Real.exp_le_exp.mpr (le_trans (le_abs_self _) (le_trans (inst.abs_le_thetaNormInf θ a) hM))
      _ = (inst.K : ℝ) * Real.exp M := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsoft : ∀ a : Fin inst.K, Real.exp (-2 * M) / (inst.K : ℝ) ≤ inst.softmax θ a := by
    intro a
    unfold softmax
    have hnum : Real.exp (-M) ≤ Real.exp (θ a) :=
      Real.exp_le_exp.mpr (by have := (abs_le.mp (le_trans (inst.abs_le_thetaNormInf θ a) hM)).1; linarith)
    calc Real.exp (-2 * M) / (inst.K : ℝ)
        = Real.exp (-M) / ((inst.K : ℝ) * Real.exp M) := by
          rw [show -2 * M = -M - M by ring, Real.exp_sub, div_div, mul_comm (inst.K : ℝ)]
      _ ≤ Real.exp (θ a) / inst.softmaxZ θ :=
          div_le_div₀ (Real.exp_pos _).le hnum (inst.softmaxZ_pos θ) hZ
  have h01 : inst.arm0 ≠ inst.arm1 := by intro h; have := congrArg Fin.val h; simp [arm0, arm1] at this
  have hpair_ge : 2 * (inst.softmax θ inst.arm0 * inst.softmax θ inst.arm1) ≤ inst.pNonDiag θ := by
    rw [inst.pNonDiag_eq_sum]
    have hrow : ∀ u v : Fin inst.K, u ≠ v →
        inst.softmax θ u * inst.softmax θ v ≤
          ∑ w : Fin inst.K, if u ≠ w then inst.softmax θ u * inst.softmax θ w else 0 := by
      intro u v huv
      have h := Finset.single_le_sum (s := Finset.univ)
        (f := fun w : Fin inst.K => if u ≠ w then inst.softmax θ u * inst.softmax θ w else 0)
        (fun w _ => by dsimp only; split_ifs; exact mul_nonneg (inst.softmax_nonneg _ _) (inst.softmax_nonneg _ _); exact le_rfl)
        (Finset.mem_univ v)
      dsimp only at h
      rwa [if_pos huv] at h
    have hsub : ({inst.arm0, inst.arm1} : Finset (Fin inst.K)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun u : Fin inst.K => ∑ v : Fin inst.K, if u ≠ v then inst.softmax θ u * inst.softmax θ v else 0)
      hsub (fun u _ _ =>
        Finset.sum_nonneg fun v _ => by
          split_ifs; exact mul_nonneg (inst.softmax_nonneg _ _) (inst.softmax_nonneg _ _); exact le_rfl)
    rw [Finset.sum_pair h01] at hle
    have h1 := hrow inst.arm0 inst.arm1 h01
    have h2 := hrow inst.arm1 inst.arm0 h01.symm
    linarith
  have hm := mul_le_mul (hsoft inst.arm0) (hsoft inst.arm1) (by positivity) (inst.softmax_nonneg θ inst.arm0)
  have hsq : Real.exp (-2 * M) / (inst.K : ℝ) * (Real.exp (-2 * M) / (inst.K : ℝ)) =
      Real.exp (-4 * M) / (inst.K : ℝ) ^ 2 := by
    rw [div_mul_div_comm, ← Real.exp_add, sq]; congr 2; ring
  rw [hsq] at hm
  have hrew : 2 * (Real.exp (-4 * M) / (inst.K : ℝ) ^ 2) = 2 * Real.exp (-4 * M) / (inst.K : ℝ) ^ 2 := by ring
  linarith

lemma pNonDiag_ge_of_leader_gap {θ : Fin inst.K → ℝ} {j a : Fin inst.K} (haj : a ≠ j)
    (hj_soft : 1 / (inst.K : ℝ) < inst.softmax θ j)
    (hj_max : ∀ c : Fin inst.K, c ≠ j → θ c < θ j)
    {g : ℝ} (hgap : θ j - θ a ≤ g) :
    2 / (inst.K : ℝ) ^ 2 * Real.exp (-g) ≤ inst.pNonDiag θ := by
  have hZ_le : inst.softmaxZ θ ≤ (inst.K : ℝ) * Real.exp (θ j) := by
    unfold softmaxZ
    calc ∑ c : Fin inst.K, Real.exp (θ c)
        ≤ ∑ _ : Fin inst.K, Real.exp (θ j) := Finset.sum_le_sum fun c _ => by
          by_cases hcj : c = j
          · subst hcj; exact le_rfl
          · exact Real.exp_le_exp.mpr (hj_max c hcj).le
      _ = (inst.K : ℝ) * Real.exp (θ j) := by simp [Finset.sum_const, nsmul_eq_mul]
  have ha_soft : (1 / (inst.K : ℝ)) * Real.exp (-g) ≤ inst.softmax θ a := by
    unfold softmax
    calc (1 / (inst.K : ℝ)) * Real.exp (-g)
        ≤ (1 / (inst.K : ℝ)) * Real.exp (θ a - θ j) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = Real.exp (θ a) / ((inst.K : ℝ) * Real.exp (θ j)) := by
          rw [Real.exp_sub]; field_simp [inst.K_cast_pos.ne', (Real.exp_pos _).ne']
      _ ≤ Real.exp (θ a) / inst.softmaxZ θ :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (inst.softmaxZ_pos θ) hZ_le
  have hpair_ge : 2 * (inst.softmax θ j * inst.softmax θ a) ≤ inst.pNonDiag θ := by
    rw [inst.pNonDiag_eq_sum]
    have hrow : ∀ u v : Fin inst.K, u ≠ v →
        inst.softmax θ u * inst.softmax θ v ≤
          ∑ w : Fin inst.K, if u ≠ w then inst.softmax θ u * inst.softmax θ w else 0 := by
      intro u v huv
      have h := Finset.single_le_sum (s := Finset.univ)
        (f := fun w : Fin inst.K => if u ≠ w then inst.softmax θ u * inst.softmax θ w else 0)
        (fun w _ => by dsimp only; split_ifs; exact mul_nonneg (inst.softmax_nonneg _ _) (inst.softmax_nonneg _ _); exact le_rfl)
        (Finset.mem_univ v)
      dsimp only at h
      rwa [if_pos huv] at h
    have hsub : ({j, a} : Finset (Fin inst.K)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun u : Fin inst.K => ∑ v : Fin inst.K, if u ≠ v then inst.softmax θ u * inst.softmax θ v else 0)
      hsub (fun u _ _ =>
        Finset.sum_nonneg fun v _ => by
          split_ifs; exact mul_nonneg (inst.softmax_nonneg _ _) (inst.softmax_nonneg _ _); exact le_rfl)
    rw [Finset.sum_pair haj.symm] at hle
    have h1 := hrow j a haj.symm
    have h2 := hrow a j haj
    linarith
  have hm := mul_le_mul hj_soft.le ha_soft (by positivity) (inst.softmax_nonneg θ j)
  have hrew : 1 / (inst.K : ℝ) * (1 / (inst.K : ℝ) * Real.exp (-g)) =
      1 / (inst.K : ℝ) ^ 2 * Real.exp (-g) := by ring
  rw [hrew] at hm
  have hrew2 : 2 * (1 / (inst.K : ℝ) ^ 2 * Real.exp (-g)) = 2 / (inst.K : ℝ) ^ 2 * Real.exp (-g) := by ring
  linarith

lemma pNonDiag_le_of_dominant_gap {θ : Fin inst.K → ℝ} {j : Fin inst.K} {g : ℝ}
    (hgap : ∀ a : Fin inst.K, a ≠ j → g ≤ θ j - θ a) :
    1 - inst.softmax θ j ≤ (inst.K : ℝ) * Real.exp (-g) ∧
    inst.pNonDiag θ ≤ 2 * (inst.K : ℝ) * Real.exp (-g) := by
  have h1mj : 1 - inst.softmax θ j ≤ (inst.K : ℝ) * Real.exp (-g) := by
    have hsum1 := inst.sum_softmax θ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum1
    have heq : 1 - inst.softmax θ j = ∑ a ∈ Finset.univ.erase j, inst.softmax θ a := by linarith
    rw [heq]
    have hterm : ∀ a ∈ Finset.univ.erase j, inst.softmax θ a ≤ Real.exp (-g) := by
      intro a ha
      have haj : a ≠ j := (Finset.mem_erase.mp ha).1
      unfold softmax
      have hZj : Real.exp (θ j) ≤ inst.softmaxZ θ :=
        Finset.single_le_sum (s := Finset.univ) (f := fun c => Real.exp (θ c))
          (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j)
      calc Real.exp (θ a) / inst.softmaxZ θ
          ≤ Real.exp (θ a) / Real.exp (θ j) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hZj
        _ = Real.exp (θ a - θ j) := (Real.exp_sub _ _).symm
        _ ≤ Real.exp (-g) := Real.exp_le_exp.mpr (by linarith [hgap a haj])
    calc ∑ a ∈ Finset.univ.erase j, inst.softmax θ a
        ≤ ∑ _ ∈ Finset.univ.erase j, Real.exp (-g) := Finset.sum_le_sum hterm
      _ ≤ ∑ _ : Fin inst.K, Real.exp (-g) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => (Real.exp_pos _).le)
      _ = (inst.K : ℝ) * Real.exp (-g) := by simp [Finset.sum_const, nsmul_eq_mul]
  refine ⟨h1mj, ?_⟩
  have hsq_le : (inst.softmax θ j) ^ 2 ≤ ∑ a : Fin inst.K, (inst.softmax θ a) ^ 2 :=
    Finset.single_le_sum (s := Finset.univ) (f := fun a => (inst.softmax θ a) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hpnd : inst.pNonDiag θ ≤ 1 - (inst.softmax θ j) ^ 2 := by unfold pNonDiag; linarith
  have hsoft_le1 : inst.softmax θ j ≤ 1 := by
    have := inst.sum_softmax θ
    have := Finset.single_le_sum (s := Finset.univ) (f := fun a => inst.softmax θ a)
      (fun _ _ => inst.softmax_nonneg _ _) (Finset.mem_univ j)
    linarith
  have hfac : 1 - (inst.softmax θ j) ^ 2 = (1 - inst.softmax θ j) * (1 + inst.softmax θ j) := by ring
  have h1mj_nn : 0 ≤ 1 - inst.softmax θ j := by linarith
  nlinarith

-- Section 4.3b: Proposition 4.4 (Lower Regret Exponent) and Main Theorem

-- Helper 1 for Prop 4.4: Strong Markov gluing of Phase 1 (warmEvent) and Phase 2 (tubeEvent)
private lemma lower_E_jump_measure_ge {j : Fin inst.K} {C_cone ε' U p0 q_tube : ℝ}
    {N_warm N_t : ℕ} (hq_tube_pos : 0 < q_tube)
    (hwarm : ENNReal.ofReal p0 ≤ inst.jumpMeasure 0 (inst.warmEvent j C_cone N_warm))
    (htube_prob : ∀ θ₀' ∈ inst.coneSlice j C_cone,
      ENNReal.ofReal q_tube ≤ inst.jumpMeasure θ₀' (inst.tubeEvent j θ₀' C_cone ε' U N_t)) :
    let E_jump : Set (ℕ → Step inst.K) :=
      ⋃ mw ∈ Finset.range (N_warm + 1),
        {ω | Preorder.frestrictLe mw ω ∈ inst.warmPrefixSet j C_cone N_warm mw ∧
          inst.shiftTraj mw ω ∈ inst.tubeEvent j (inst.trajTheta 0 ω mw) C_cone ε' U N_t}
    MeasurableSet E_jump ∧ ENNReal.ofReal (q_tube * p0) ≤ inst.jumpMeasure 0 E_jump := by
  let E_piece : ℕ → Set (ℕ → Step inst.K) := fun mw =>
    {ω | Preorder.frestrictLe mw ω ∈ inst.warmPrefixSet j C_cone N_warm mw ∧
      inst.shiftTraj mw ω ∈ inst.tubeEvent j (inst.trajTheta 0 ω mw) C_cone ε' U N_t}
  have hE_piece_meas : ∀ mw ≤ N_warm, MeasurableSet (E_piece mw) := by
    intro mw _
    have heq : E_piece mw =
        (Preorder.frestrictLe (π := fun _ => Step inst.K) mw ⁻¹'
          inst.warmPrefixSet j C_cone N_warm mw) ∩
        ((fun ω : ℕ → Step inst.K => (inst.trajTheta 0 ω mw,
          Preorder.frestrictLe N_t (inst.shiftTraj mw ω))) ⁻¹'
          inst.tubeFullPrefix j C_cone ε' U N_t) := by
      ext ω
      simp only [E_piece, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage,
        inst.mem_tubeEvent_iff_tubeFullPrefix]
    rw [heq]
    exact ((inst.measurableSet_warmPrefixSet j C_cone N_warm mw).preimage
        (Preorder.measurable_frestrictLe mw)).inter
      ((inst.measurableSet_tubeFullPrefix j C_cone ε' U N_t).preimage
        ((inst.measurable_trajTheta 0 mw).prodMk
          ((Preorder.measurable_frestrictLe N_t).comp (inst.measurable_shiftTraj mw))))
  have hE_jump_meas : MeasurableSet (⋃ mw ∈ Finset.range (N_warm + 1), E_piece mw) :=
    MeasurableSet.biUnion (Finset.countable_toSet _) fun mw hmw =>
      hE_piece_meas mw (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmw))
  refine ⟨hE_jump_meas, ?_⟩
  have hE_disj : Set.PairwiseDisjoint (Finset.range (N_warm + 1) : Set ℕ) E_piece := by
    intro m1 _ m2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    have e1 := ((inst.mem_warmPrefixSet_iff j C_cone N_warm m1 ω).mp h1.1).1
    have e2 := ((inst.mem_warmPrefixSet_iff j C_cone N_warm m2 ω).mp h2.1).1
    exact hne (e1.symm.trans e2)
  have hW_disj : Set.PairwiseDisjoint (Finset.range (N_warm + 1) : Set ℕ)
      (fun mw => Preorder.frestrictLe (π := fun _ => Step inst.K) mw ⁻¹'
        inst.warmPrefixSet j C_cone N_warm mw) := by
    intro m1 _ m2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    have e1 := ((inst.mem_warmPrefixSet_iff j C_cone N_warm m1 ω).mp h1).1
    have e2 := ((inst.mem_warmPrefixSet_iff j C_cone N_warm m2 ω).mp h2).1
    exact hne (e1.symm.trans e2)
  have hpiece_ge : ∀ mw ∈ Finset.range (N_warm + 1),
      ENNReal.ofReal q_tube *
        inst.jumpMeasure 0 (Preorder.frestrictLe (π := fun _ => Step inst.K) mw ⁻¹'
          inst.warmPrefixSet j C_cone N_warm mw) ≤
      inst.jumpMeasure 0 (E_piece mw) := by
    intro mw hmw
    have hmwN : mw ≤ N_warm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmw)
    let Gset : Set ((Π _ : Finset.Iic mw, Step inst.K) × (Π _ : Finset.Iic N_t, Step inst.K)) :=
      {p | p.1 ∈ inst.warmPrefixSet j C_cone N_warm mw ∧
        (inst.prefixTheta 0 mw p.1, p.2) ∈ inst.tubeFullPrefix j C_cone ε' U N_t}
    let g_ind : (Π _ : Finset.Iic mw, Step inst.K) → (Π _ : Finset.Iic N_t, Step inst.K) → ℝ≥0∞ :=
      fun hw ht => Gset.indicator (fun _ => (1 : ℝ≥0∞)) (hw, ht)
    have hg_set_meas : MeasurableSet Gset :=
      ((inst.measurableSet_warmPrefixSet j C_cone N_warm mw).preimage measurable_fst).inter
        ((inst.measurableSet_tubeFullPrefix j C_cone ε' U N_t).preimage
          (((inst.measurable_prefixTheta 0 mw).comp measurable_fst).prodMk measurable_snd))
    have hg_meas : Measurable g_ind.uncurry := by
      have heq : g_ind.uncurry = Gset.indicator (fun _ => (1 : ℝ≥0∞)) := by funext p; rfl
      rw [heq]; exact measurable_const.indicator hg_set_meas
    have hlhs_eq : inst.jumpMeasure 0 (E_piece mw) =
        ∫⁻ ω, g_ind (Preorder.frestrictLe mw ω) (Preorder.frestrictLe N_t (inst.shiftTraj mw ω))
          ∂(inst.jumpMeasure 0) := by
      rw [← lintegral_indicator_one (hE_piece_meas mw hmwN)]
      refine lintegral_congr fun ω => ?_
      dsimp only [g_ind]
      have hiff : ω ∈ E_piece mw ↔
          (Preorder.frestrictLe mw ω, Preorder.frestrictLe N_t (inst.shiftTraj mw ω)) ∈ Gset := by
        dsimp only [Gset, Set.mem_setOf_eq]
        rw [inst.prefixTheta_frestrictLe, ← inst.mem_tubeEvent_iff_tubeFullPrefix]; rfl
      by_cases h : ω ∈ E_piece mw
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]; rfl
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]
    rw [hlhs_eq, jumpMeasure, inst.mc_lintegral_shift_prefix inst.jumpStepKernel 0 mw N_t hg_meas]
    have hW_meas : MeasurableSet (Preorder.frestrictLe (π := fun _ => Step inst.K) mw ⁻¹'
        inst.warmPrefixSet j C_cone N_warm mw) :=
      (inst.measurableSet_warmPrefixSet j C_cone N_warm mw).preimage
        (Preorder.measurable_frestrictLe (X := fun _ => Step inst.K) mw)
    have hW_ind : Measurable
        ((Preorder.frestrictLe (π := fun _ => Step inst.K) mw ⁻¹'
          inst.warmPrefixSet j C_cone N_warm mw).indicator (1 : (ℕ → Step inst.K) → ℝ≥0∞)) :=
      measurable_const.indicator hW_meas
    rw [← lintegral_indicator_one hW_meas, ← lintegral_const_mul _ hW_ind]
    refine lintegral_mono fun ω => ?_
    by_cases hW : Preorder.frestrictLe mw ω ∈ inst.warmPrefixSet j C_cone N_warm mw
    · rw [Set.indicator_of_mem (show ω ∈ _ from hW), Pi.one_apply, mul_one]
      have hθ_cone : inst.trajTheta 0 ω mw ∈ inst.coneSlice j C_cone :=
        ((inst.mem_warmPrefixSet_iff j C_cone N_warm mw ω).mp hW).2.1
      have hinner_eq : ∫⁻ ω', g_ind (Preorder.frestrictLe mw ω) (Preorder.frestrictLe N_t ω')
            ∂(inst.jumpMeasure (inst.trajTheta 0 ω mw)) =
          inst.jumpMeasure (inst.trajTheta 0 ω mw)
            (inst.tubeEvent j (inst.trajTheta 0 ω mw) C_cone ε' U N_t) := by
        have htube_meas : MeasurableSet (inst.tubeEvent j (inst.trajTheta 0 ω mw) C_cone ε' U N_t) :=
          MeasurableSet.biUnion (Finset.countable_toSet _) fun m _ =>
            (inst.measurableSet_tubePrefixSet j _ C_cone ε' U N_t m).preimage
              (Preorder.measurable_frestrictLe m)
        rw [← lintegral_indicator_one htube_meas]
        refine lintegral_congr fun ω' => ?_
        dsimp only [g_ind]
        have hiff' : (Preorder.frestrictLe mw ω, Preorder.frestrictLe N_t ω') ∈ Gset ↔
            ω' ∈ inst.tubeEvent j (inst.trajTheta 0 ω mw) C_cone ε' U N_t := by
          dsimp only [Gset, Set.mem_setOf_eq]
          rw [inst.prefixTheta_frestrictLe, ← inst.mem_tubeEvent_iff_tubeFullPrefix]
          simp [hW]
        by_cases ht : ω' ∈ inst.tubeEvent j (inst.trajTheta 0 ω mw) C_cone ε' U N_t
        · rw [Set.indicator_of_mem (hiff'.mpr ht), Set.indicator_of_mem ht]; rfl
        · rw [Set.indicator_of_notMem (mt hiff'.mp ht), Set.indicator_of_notMem ht]
      change ENNReal.ofReal q_tube ≤ ∫⁻ ω', g_ind (Preorder.frestrictLe mw ω) (Preorder.frestrictLe N_t ω')
          ∂(inst.jumpMeasure (inst.trajTheta 0 ω mw))
      rw [hinner_eq]
      exact htube_prob (inst.trajTheta 0 ω mw) hθ_cone
    · rw [Set.indicator_of_notMem (show ω ∉ _ from hW), mul_zero]; exact zero_le _
  rw [measure_biUnion_finset hE_disj (fun mw hmw => hE_piece_meas mw (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmw)))]
  have hW_sum : inst.jumpMeasure 0 (inst.warmEvent j C_cone N_warm) =
      ∑ mw ∈ Finset.range (N_warm + 1),
        inst.jumpMeasure 0 (Preorder.frestrictLe (π := fun _ => Step inst.K) mw ⁻¹'
          inst.warmPrefixSet j C_cone N_warm mw) :=
    measure_biUnion_finset hW_disj (fun mw _ =>
      (inst.measurableSet_warmPrefixSet j C_cone N_warm mw).preimage
        (Preorder.measurable_frestrictLe (X := fun _ => Step inst.K) mw))
  calc ENNReal.ofReal (q_tube * p0)
      = ENNReal.ofReal q_tube * ENNReal.ofReal p0 := ENNReal.ofReal_mul hq_tube_pos.le
    _ ≤ ENNReal.ofReal q_tube * inst.jumpMeasure 0 (inst.warmEvent j C_cone N_warm) :=
        mul_le_mul_left' hwarm _
    _ = ∑ mw ∈ Finset.range (N_warm + 1),
          ENNReal.ofReal q_tube *
            inst.jumpMeasure 0 (Preorder.frestrictLe (π := fun _ => Step inst.K) mw ⁻¹'
              inst.warmPrefixSet j C_cone N_warm mw) := by
        rw [hW_sum, Finset.mul_sum]
    _ ≤ ∑ mw ∈ Finset.range (N_warm + 1), inst.jumpMeasure 0 (E_piece mw) :=
        Finset.sum_le_sum hpiece_ge

-- Helper 2 for Prop 4.4: Pointwise stuttering regret lower bound on E_jump
private lemma lower_stutter_pointwise_ge {j : Fin inst.K} (hj_gt0 : inst.arm0 < j)
    {C_cone ε' : ℝ} {T N_warm N_t : ℕ} (hT3 : 3 ≤ T) (hNtot : N_warm + N_t < T)
    (hmean_T : (N_warm : ℝ) / (2 * Real.exp (-4 * inst.M_warm C_cone) / (inst.K : ℝ) ^ 2) +
      (N_t : ℝ) * ((inst.K : ℝ) ^ 2 / 2 * (T : ℝ) ^ (1 - ε')) ≤ (T : ℝ) / 4)
    (hfreeze : 4 * (inst.K : ℝ) ≤ (T : ℝ) ^ (1 - 2 * ε'))
    (hH_le_half : Nat.floor ((T : ℝ) ^ (1 - 2 * ε') / (2 * (inst.K : ℝ))) ≤ T / 2)
    (htube_det : ∀ θ₀' ∈ inst.coneSlice j C_cone, ∀ ω' ∈ inst.tubeEvent j θ₀' C_cone ε' (inst.U_tilt ε' T) N_t,
      let m := (inst.tauHit j θ₀' (inst.U_tilt ε' T) N_t).toFun ω'
      m ≤ N_t ∧
      (∀ n < m,
        1 / (inst.K : ℝ) < inst.softmax (inst.trajTheta θ₀' ω' n) j ∧
        ∀ a : Fin inst.K, a ≠ j →
          inst.trajTheta θ₀' ω' n a < inst.trajTheta θ₀' ω' n j) ∧
      (∀ n < m, ∃ a : Fin inst.K, a ≠ j ∧
        inst.trajTheta θ₀' ω' n j - inst.trajTheta θ₀' ω' n a ≤ (1 - ε') * Real.log (T : ℝ)) ∧
      (∀ a : Fin inst.K, a ≠ j →
        (1 - 2 * ε') * Real.log (T : ℝ) ≤
          inst.trajTheta θ₀' ω' m j - inst.trajTheta θ₀' ω' m a))
    {ω : ℕ → Step inst.K} {mw : ℕ} (hmwN : mw ≤ N_warm)
    (hW_mem : Preorder.frestrictLe mw ω ∈ inst.warmPrefixSet j C_cone N_warm mw)
    (htube_mem : inst.shiftTraj mw ω ∈ inst.tubeEvent j (inst.trajTheta 0 ω mw) C_cone ε' (inst.U_tilt ε' T) N_t) :
    let H_T : ℕ := Nat.floor ((T : ℝ) ^ (1 - 2 * ε') / (2 * (inst.K : ℝ)))
    ENNReal.ofReal ((H_T : ℝ) * ((inst.armMean inst.arm0 - inst.armMean j) / 2) *
        ((1 / 2) * Real.exp (-2))) ≤
      geomExpect T (fun r => inst.pNonDiag (inst.trajTheta 0 ω r.1))
        (fun g => ENNReal.ofReal (∑ t : Fin T,
          inst.stateRegret (inst.trajTheta 0 ω (stutterIdx g t.1)))) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hKpos := inst.K_cast_pos
  have hgap_j : 0 < inst.armMean inst.arm0 - inst.armMean j :=
    sub_pos.mpr (inst.armMean_lt_of_lt hj_gt0)
  let c_warm : ℝ := 2 * Real.exp (-4 * inst.M_warm C_cone) / (inst.K : ℝ) ^ 2
  have hc_warm_pos : 0 < c_warm := by dsimp only [c_warm]; positivity
  set H_T : ℕ := Nat.floor ((T : ℝ) ^ (1 - 2 * ε') / (2 * (inst.K : ℝ)))
  have hH_le_real : (H_T : ℝ) ≤ (T : ℝ) ^ (1 - 2 * ε') / (2 * (inst.K : ℝ)) :=
    Nat.floor_le (by positivity)
  obtain ⟨_, hθ_cone, hnorm_w⟩ := (inst.mem_warmPrefixSet_iff j C_cone N_warm mw ω).mp hW_mem
  obtain ⟨hmt_le, hleader_lt, hgap_lt, hdom_m⟩ :=
    htube_det (inst.trajTheta 0 ω mw) hθ_cone (inst.shiftTraj mw ω) htube_mem
  set mt := (inst.tauHit j (inst.trajTheta 0 ω mw) (inst.U_tilt ε' T) N_t).toFun (inst.shiftTraj mw ω)
  set m := mw + mt
  have hm_lt_T : m < T := by dsimp only [m]; omega
  have hsum_inv : ∑ r : Fin m, (inst.pNonDiag (inst.trajTheta 0 ω r.1))⁻¹ ≤ (T : ℝ) / 4 := by
    have hterm_le : ∀ r : Fin m,
        (inst.pNonDiag (inst.trajTheta 0 ω r.1))⁻¹ ≤
        if r.1 < mw then c_warm⁻¹ else (inst.K : ℝ) ^ 2 / 2 * (T : ℝ) ^ (1 - ε') := by
      intro r
      by_cases hrw : r.1 < mw
      · rw [if_pos hrw]
        exact inv_anti₀ hc_warm_pos (inst.pNonDiag_ge_of_normInf_le (hnorm_w r.1 hrw.le))
      · rw [if_neg hrw]
        set n := r.1 - mw
        have hn_lt : n < mt := by dsimp only [n, m] at *; omega
        have hθ_eq : inst.trajTheta 0 ω r.1 =
            inst.trajTheta (inst.trajTheta 0 ω mw) (inst.shiftTraj mw ω) n := by
          rw [inst.trajTheta_shiftTraj, show mw + n = r.1 by omega]
        rw [hθ_eq]
        obtain ⟨hsoft_j, hmax_j⟩ := hleader_lt n hn_lt
        obtain ⟨a, haj, hgap_a⟩ := hgap_lt n hn_lt
        have hp := inst.pNonDiag_ge_of_leader_gap haj hsoft_j hmax_j hgap_a
        have hexp_eq : Real.exp (-((1 - ε') * Real.log (T : ℝ))) = ((T : ℝ) ^ (1 - ε'))⁻¹ := by
          rw [Real.rpow_def_of_pos hT_pos, ← Real.exp_neg]; congr 1; ring
        rw [hexp_eq] at hp
        have hpos_lo : 0 < 2 / (inst.K : ℝ) ^ 2 * ((T : ℝ) ^ (1 - ε'))⁻¹ := by positivity
        refine le_trans (inv_anti₀ hpos_lo hp) (le_of_eq ?_)
        field_simp [hKpos.ne', (Real.rpow_pos_of_pos hT_pos (1 - ε')).ne']
    calc ∑ r : Fin m, (inst.pNonDiag (inst.trajTheta 0 ω r.1))⁻¹
        ≤ ∑ r : Fin m, (if r.1 < mw then c_warm⁻¹ else (inst.K : ℝ) ^ 2 / 2 * (T : ℝ) ^ (1 - ε')) :=
          Finset.sum_le_sum fun r _ => hterm_le r
      _ = ∑ r ∈ Finset.range m, (if r < mw then c_warm⁻¹ else (inst.K : ℝ) ^ 2 / 2 * (T : ℝ) ^ (1 - ε')) :=
          Fin.sum_univ_eq_sum_range (fun r => if r < mw then c_warm⁻¹ else (inst.K : ℝ) ^ 2 / 2 * (T : ℝ) ^ (1 - ε')) m
      _ = (∑ r ∈ Finset.range mw, (if r < mw then c_warm⁻¹ else (inst.K : ℝ) ^ 2 / 2 * (T : ℝ) ^ (1 - ε'))) +
          (∑ r ∈ Finset.Ico mw m, (if r < mw then c_warm⁻¹ else (inst.K : ℝ) ^ 2 / 2 * (T : ℝ) ^ (1 - ε'))) :=
          (Finset.sum_range_add_sum_Ico _ (Nat.le_add_right mw mt)).symm
      _ = (mw : ℝ) * c_warm⁻¹ + (mt : ℝ) * ((inst.K : ℝ) ^ 2 / 2 * (T : ℝ) ^ (1 - ε')) := by
          have h1 : ∑ r ∈ Finset.range mw,
              (if r < mw then c_warm⁻¹ else (inst.K : ℝ) ^ 2 / 2 * (T : ℝ) ^ (1 - ε')) =
              (mw : ℝ) * c_warm⁻¹ := by
            rw [Finset.sum_congr rfl (fun r hr => if_pos (Finset.mem_range.mp hr)),
                Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have h2 : ∑ r ∈ Finset.Ico mw m,
              (if r < mw then c_warm⁻¹ else (inst.K : ℝ) ^ 2 / 2 * (T : ℝ) ^ (1 - ε')) =
              (mt : ℝ) * ((inst.K : ℝ) ^ 2 / 2 * (T : ℝ) ^ (1 - ε')) := by
            rw [Finset.sum_congr rfl (fun r hr => if_neg (not_lt.mpr (Finset.mem_Ico.mp hr).1)),
                Finset.sum_const, Nat.card_Ico, show m - mw = mt by omega, nsmul_eq_mul]
          rw [h1, h2]
      _ ≤ (N_warm : ℝ) / c_warm + (N_t : ℝ) * ((inst.K : ℝ) ^ 2 / 2 * (T : ℝ) ^ (1 - ε')) := by
          rw [div_eq_mul_inv]
          refine add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hmwN) (by positivity))
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hmt_le) (by positivity))
      _ ≤ (T : ℝ) / 4 := hmean_T
  have hθm_eq : inst.trajTheta 0 ω m =
      inst.trajTheta (inst.trajTheta 0 ω mw) (inst.shiftTraj mw ω) mt := by
    rw [inst.trajTheta_shiftTraj]
  have hdom' : ∀ a : Fin inst.K, a ≠ j →
      (1 - 2 * ε') * Real.log (T : ℝ) ≤ inst.trajTheta 0 ω m j - inst.trajTheta 0 ω m a := by
    rw [hθm_eq]; exact hdom_m
  obtain ⟨h1mj, hpnd_m⟩ := inst.pNonDiag_le_of_dominant_gap hdom'
  have hexp_m : Real.exp (-((1 - 2 * ε') * Real.log (T : ℝ))) = ((T : ℝ) ^ (1 - 2 * ε'))⁻¹ := by
    rw [Real.rpow_def_of_pos hT_pos, ← Real.exp_neg]; congr 1; ring
  rw [hexp_m] at h1mj hpnd_m
  have hx_le_half : 2 * (inst.K : ℝ) * ((T : ℝ) ^ (1 - 2 * ε'))⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hT_pos _)]; linarith
  have hsoft_m_ge : 1 / 2 ≤ inst.softmax (inst.trajTheta 0 ω m) j := by
    have : (inst.K : ℝ) * ((T : ℝ) ^ (1 - 2 * ε'))⁻¹ ≤ 1 / 4 := by linarith
    linarith
  have hsr_m_ge : (inst.armMean inst.arm0 - inst.armMean j) / 2 ≤
      inst.stateRegret (inst.trajTheta 0 ω m) := by
    unfold stateRegret
    have hsing := Finset.single_le_sum (s := Finset.univ)
      (f := fun a : Fin inst.K => (inst.armMean inst.arm0 - inst.armMean a) * inst.softmax (inst.trajTheta 0 ω m) a)
      (fun a _ => by
        dsimp only
        refine mul_nonneg ?_ (inst.softmax_nonneg _ a)
        rcases eq_or_lt_of_le (Nat.zero_le a.1) with h0 | hpos
        · rw [show a = inst.arm0 from Fin.ext h0.symm, sub_self]
        · exact sub_nonneg.mpr (inst.armMean_lt_of_lt hpos).le)
      (Finset.mem_univ j)
    dsimp only at hsing
    have hmul : (inst.armMean inst.arm0 - inst.armMean j) * (1 / 2) ≤
        (inst.armMean inst.arm0 - inst.armMean j) * inst.softmax (inst.trajTheta 0 ω m) j :=
      mul_le_mul_of_nonneg_left hsoft_m_ge hgap_j.le
    linarith
  have hpow_ge : Real.exp (-2) ≤ (1 - inst.pNonDiag (inst.trajTheta 0 ω m)) ^ H_T := by
    set x := 2 * (inst.K : ℝ) * ((T : ℝ) ^ (1 - 2 * ε'))⁻¹
    have hx0 : 0 ≤ x := by dsimp only [x]; positivity
    have h1 : Real.exp (-2 * x) ≤ 1 - inst.pNonDiag (inst.trajTheta 0 ω m) :=
      le_trans (exp_neg_two_mul_le_one_sub hx0 hx_le_half) (by linarith)
    calc Real.exp (-2)
        ≤ Real.exp (-2 * x * (H_T : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have h2xH : 2 * x * (H_T : ℝ) ≤ 2 := by
            have := mul_le_mul_of_nonneg_left hH_le_real (by positivity : 0 ≤ 2 * x)
            have hcancel : 2 * x * ((T : ℝ) ^ (1 - 2 * ε') / (2 * (inst.K : ℝ))) = 2 := by
              have hTr_ne : (T : ℝ) ^ (1 - 2 * ε') ≠ 0 := (Real.rpow_pos_of_pos hT_pos (1 - 2 * ε')).ne'
              have h2K_ne : 2 * (inst.K : ℝ) ≠ 0 := by positivity
              dsimp only [x]
              calc 2 * (2 * (inst.K : ℝ) * ((T : ℝ) ^ (1 - 2 * ε'))⁻¹) *
                    ((T : ℝ) ^ (1 - 2 * ε') / (2 * (inst.K : ℝ)))
                  = 2 * ((2 * (inst.K : ℝ)) / (2 * (inst.K : ℝ))) *
                    (((T : ℝ) ^ (1 - 2 * ε'))⁻¹ * (T : ℝ) ^ (1 - 2 * ε')) := by ring
                _ = 2 := by rw [div_self h2K_ne, inv_mul_cancel₀ hTr_ne]; ring
            linarith
          linarith
      _ = (Real.exp (-2 * x)) ^ H_T := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - inst.pNonDiag (inst.trajTheta 0 ω m)) ^ H_T :=
          pow_le_pow_left₀ (Real.exp_pos _).le h1 H_T
  have hreg_g : ∀ g : ℕ → ℕ,
      ENNReal.ofReal ((H_T : ℝ) * ((inst.armMean inst.arm0 - inst.armMean j) / 2)) *
        (if blockStart g m ≤ T / 2 ∧ H_T ≤ g m then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (∑ t : Fin T, inst.stateRegret (inst.trajTheta 0 ω (stutterIdx g t.1))) := by
    intro g
    by_cases hg : blockStart g m ≤ T / 2 ∧ H_T ≤ g m
    · rw [if_pos hg, mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Fin.sum_univ_eq_sum_range (fun t => inst.stateRegret (inst.trajTheta 0 ω (stutterIdx g t))) T]
      have hsub : Finset.Ico (blockStart g m) (blockStart g m + H_T) ⊆ Finset.range T := by
        intro t ht
        have h1 := (Finset.mem_Ico.mp ht).2
        exact Finset.mem_range.mpr (by omega)
      have hle1 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun t => inst.stateRegret (inst.trajTheta 0 ω (stutterIdx g t))) hsub
        (fun t _ _ => inst.stateRegret_nonneg _)
      have hle2 : ∑ _ ∈ Finset.Ico (blockStart g m) (blockStart g m + H_T),
          ((inst.armMean inst.arm0 - inst.armMean j) / 2) ≤
          ∑ t ∈ Finset.Ico (blockStart g m) (blockStart g m + H_T),
            inst.stateRegret (inst.trajTheta 0 ω (stutterIdx g t)) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have hst : stutterIdx g t = m :=
          stutterIdx_eq_of_mem_block g m t (Finset.mem_Ico.mp ht).1 (by have := (Finset.mem_Ico.mp ht).2; omega)
        rw [hst]; exact hsr_m_ge
      rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul] at hle2
      exact le_trans hle2 hle1
    · rw [if_neg hg, mul_zero]; exact zero_le _
  have hgeo := geomExpect_block_event_ge (H := H_T) hm_lt_T (by omega : 1 ≤ T)
    (fun r => inst.pNonDiag (inst.trajTheta 0 ω r.1))
    (fun r => ⟨inst.pNonDiag_pos _, (inst.pNonDiag_lt_one _).le⟩)
    hsum_inv
  calc ENNReal.ofReal ((H_T : ℝ) * ((inst.armMean inst.arm0 - inst.armMean j) / 2) *
          ((1 / 2) * Real.exp (-2)))
      = ENNReal.ofReal ((H_T : ℝ) * ((inst.armMean inst.arm0 - inst.armMean j) / 2)) *
          ENNReal.ofReal ((1 / 2) * Real.exp (-2)) := ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal ((H_T : ℝ) * ((inst.armMean inst.arm0 - inst.armMean j) / 2)) *
          ENNReal.ofReal ((1 / 2) * (1 - inst.pNonDiag (inst.trajTheta 0 ω m)) ^ H_T) := by
        refine mul_le_mul_left' (ENNReal.ofReal_le_ofReal ?_) _
        exact mul_le_mul_of_nonneg_left hpow_ge (by norm_num)
    _ ≤ ENNReal.ofReal ((H_T : ℝ) * ((inst.armMean inst.arm0 - inst.armMean j) / 2)) *
          geomExpect T (fun r => inst.pNonDiag (inst.trajTheta 0 ω r.1))
            (fun g => if blockStart g m ≤ T / 2 ∧ H_T ≤ g m then 1 else 0) :=
        mul_le_mul_left' hgeo _
    _ = geomExpect T (fun r => inst.pNonDiag (inst.trajTheta 0 ω r.1))
          (fun g => ENNReal.ofReal ((H_T : ℝ) * ((inst.armMean inst.arm0 - inst.armMean j) / 2)) *
            (if blockStart g m ≤ T / 2 ∧ H_T ≤ g m then 1 else 0)) :=
        (geomExpect_mul_const T _ _ _).symm
    _ ≤ geomExpect T (fun r => inst.pNonDiag (inst.trajTheta 0 ω r.1))
          (fun g => ENNReal.ofReal (∑ t : Fin T,
            inst.stateRegret (inst.trajTheta 0 ω (stutterIdx g t.1)))) :=
        geomExpect_mono T _ hreg_g

-- Helper 3 for Prop 4.4: Large-T asymptotic eventualities
private lemma lower_asymp_eventualities {j : Fin inst.K}
    (hfin : ∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤)
    (C_cone : ℝ) {ε' c_reg : ℝ} (hε'0 : 0 < ε') (hε'10 : ε' < 1 / 10)
    (N_warm T1 : ℕ) :
    let c_warm : ℝ := 2 * Real.exp (-4 * inst.M_warm C_cone) / (inst.K : ℝ) ^ 2
    ∀ᶠ T : ℕ in atTop,
      T1 ≤ T ∧ 3 ≤ T ∧
      N_warm + inst.N_tilt j ε' T < T ∧
      (N_warm : ℝ) / c_warm + (inst.N_tilt j ε' T : ℝ) * ((inst.K : ℝ) ^ 2 / 2 * (T : ℝ) ^ (1 - ε')) ≤
        (T : ℝ) / 4 ∧
      4 * (inst.K : ℝ) ≤ (T : ℝ) ^ (1 - 2 * ε') ∧
      -ε' ≤ Real.log c_reg / Real.log (T : ℝ) := by
  have hs := inst.s_pos
  have hδ := inst.tiltedDeltaMin_pos hfin
  have h1m2ε' : 0 < 1 - 2 * ε' := by linarith
  let c_warm : ℝ := 2 * Real.exp (-4 * inst.M_warm C_cone) / (inst.K : ℝ) ^ 2
  have hlogT_atTop : Tendsto (fun T : ℕ => Real.log (T : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrpow_pos_lim : ∀ a : ℝ, 0 < a → Tendsto (fun T : ℕ => (T : ℝ) ^ a) atTop atTop := fun a ha =>
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hlog_div_rpow : ∀ a : ℝ, 0 < a → Tendsto (fun T : ℕ => Real.log (T : ℝ) / (T : ℝ) ^ a) atTop (nhds 0) := by
    intro a ha
    have ho := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
    exact ho.comp tendsto_natCast_atTop_atTop
  have hev_Ntot : ∀ᶠ T : ℕ in atTop, N_warm + inst.N_tilt j ε' T < T := by
    have hlim : Tendsto (fun T : ℕ => ((N_warm : ℝ) + 4 * (inst.K : ℝ) * inst.U_tilt ε' T /
        (inst.s * inst.tiltedDeltaMin j) + 3) / (T : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun T : ℕ => ((N_warm : ℝ) + 3) / (T : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun T : ℕ => (4 * (1 - 2 * ε') / (inst.s * inst.tiltedDeltaMin j)) *
          (Real.log (T : ℝ) / (T : ℝ) ^ (1 : ℝ))) atTop (nhds 0) := by
        simpa using (hlog_div_rpow 1 zero_lt_one).const_mul (4 * (1 - 2 * ε') / (inst.s * inst.tiltedDeltaMin j))
      have hadd := h1.add h2
      rw [add_zero] at hadd
      refine Tendsto.congr' ?_ hadd
      filter_upwards [eventually_ge_atTop 1] with T hT
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
      rw [Real.rpow_one]
      unfold U_tilt
      field_simp [inst.K_cast_pos.ne', hs.ne', hδ.ne', hT_pos.ne']
      ring
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        eventually_ge_atTop 3] with T hlt hT3
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
    have harg_nn : 0 ≤ 4 * (inst.K : ℝ) * inst.U_tilt ε' T / (inst.s * inst.tiltedDeltaMin j) := by
      unfold U_tilt; positivity
    have hceil := Nat.ceil_lt_add_one harg_nn
    have hlt' : (N_warm : ℝ) + 4 * (inst.K : ℝ) * inst.U_tilt ε' T /
        (inst.s * inst.tiltedDeltaMin j) + 3 < (T : ℝ) := (div_lt_one hT_pos).mp hlt
    have hreal : ((N_warm + inst.N_tilt j ε' T : ℕ) : ℝ) < (T : ℝ) := by
      dsimp only [N_tilt]; push_cast; linarith
    exact_mod_cast hreal
  have hev_mean : ∀ᶠ T : ℕ in atTop,
      (N_warm : ℝ) / c_warm + (inst.N_tilt j ε' T : ℝ) * ((inst.K : ℝ) ^ 2 / 2 * (T : ℝ) ^ (1 - ε')) ≤
        (T : ℝ) / 4 := by
    have hlim : Tendsto (fun T : ℕ =>
        ((N_warm : ℝ) / c_warm +
          (4 * (inst.K : ℝ) * inst.U_tilt ε' T / (inst.s * inst.tiltedDeltaMin j) + 2) *
          ((inst.K : ℝ) ^ 2 / 2 * (T : ℝ) ^ (1 - ε'))) / (T : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun T : ℕ => ((N_warm : ℝ) / c_warm) / (T : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun T : ℕ => ((inst.K : ℝ) ^ 2) / (T : ℝ) ^ ε') atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (hrpow_pos_lim ε' hε'0)
      have h3 : Tendsto (fun T : ℕ => (2 * (1 - 2 * ε') * (inst.K : ℝ) ^ 2 / (inst.s * inst.tiltedDeltaMin j)) *
          (Real.log (T : ℝ) / (T : ℝ) ^ ε')) atTop (nhds 0) := by
        simpa using (hlog_div_rpow ε' hε'0).const_mul _
      have hsum := (h1.add h2).add h3
      rw [add_zero, add_zero] at hsum
      refine Tendsto.congr' ?_ hsum
      filter_upwards [eventually_ge_atTop 1] with T hT
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
      have hTe_ne : (T : ℝ) ^ ε' ≠ 0 := (Real.rpow_pos_of_pos hT_pos ε').ne'
      have hrpow_div : (T : ℝ) ^ (1 - ε') / (T : ℝ) = ((T : ℝ) ^ ε')⁻¹ := by
        rw [Real.rpow_sub hT_pos, Real.rpow_one]
        field_simp [hT_pos.ne', hTe_ne]
      have hsplit : ((N_warm : ℝ) / c_warm +
          (4 * (inst.K : ℝ) * inst.U_tilt ε' T / (inst.s * inst.tiltedDeltaMin j) + 2) *
            ((inst.K : ℝ) ^ 2 / 2 * (T : ℝ) ^ (1 - ε'))) / (T : ℝ) =
          ((N_warm : ℝ) / c_warm) / (T : ℝ) +
          (4 * (inst.K : ℝ) * inst.U_tilt ε' T / (inst.s * inst.tiltedDeltaMin j) + 2) *
            ((inst.K : ℝ) ^ 2 / 2) * ((T : ℝ) ^ (1 - ε') / (T : ℝ)) := by ring
      rw [hsplit, hrpow_div]
      unfold U_tilt
      field_simp [inst.K_cast_pos.ne', hs.ne', hδ.ne', hTe_ne]
      ring
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        eventually_ge_atTop 3] with T hlt hT3
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
    have harg_nn : 0 ≤ 4 * (inst.K : ℝ) * inst.U_tilt ε' T / (inst.s * inst.tiltedDeltaMin j) := by
      unfold U_tilt; positivity
    have hN_le : (inst.N_tilt j ε' T : ℝ) ≤
        4 * (inst.K : ℝ) * inst.U_tilt ε' T / (inst.s * inst.tiltedDeltaMin j) + 2 := by
      dsimp only [N_tilt]; push_cast; linarith [Nat.ceil_lt_add_one harg_nn]
    have h1 : ((N_warm : ℝ) / c_warm +
        (4 * (inst.K : ℝ) * inst.U_tilt ε' T / (inst.s * inst.tiltedDeltaMin j) + 2) *
          ((inst.K : ℝ) ^ 2 / 2 * (T : ℝ) ^ (1 - ε'))) ≤ (T : ℝ) / 4 := by
      have := (div_lt_iff₀ hT_pos).mp hlt; linarith
    have hpos_fac : 0 ≤ (inst.K : ℝ) ^ 2 / 2 * (T : ℝ) ^ (1 - ε') := by positivity
    nlinarith
  have hev_freeze : ∀ᶠ T : ℕ in atTop, 4 * (inst.K : ℝ) ≤ (T : ℝ) ^ (1 - 2 * ε') :=
    (hrpow_pos_lim (1 - 2 * ε') h1m2ε').eventually (eventually_ge_atTop (4 * (inst.K : ℝ)))
  have hev_creg : ∀ᶠ T : ℕ in atTop, -ε' ≤ Real.log c_reg / Real.log (T : ℝ) := by
    have hlim : Tendsto (fun T : ℕ => Real.log c_reg / Real.log (T : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlogT_atTop
    exact (hlim.eventually (Ioi_mem_nhds (by linarith : -ε' < 0))).mono fun _ h => h.le
  filter_upwards [eventually_ge_atTop T1, eventually_ge_atTop 3, hev_Ntot, hev_mean, hev_freeze, hev_creg]
    with T h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem lower_regret_exponent (hΛ : inst.LambdaENN ≠ ⊤) :
    ∀ ε > 0, ∀ᶠ T : ℕ in atTop,
      1 - inst.Lambda / ((inst.K : ℝ) * inst.η) - ε ≤
        Real.log (inst.regret T) / Real.log (T : ℝ) := by
  intro ε hε
  obtain ⟨j, hj_sub, hj_eq⟩ := inst.exists_minimizing_arm
  have hj_gt0 : inst.arm0 < j := (Finset.mem_filter.mp hj_sub).2
  have hfin : ∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤ :=
    fun i hij => inst.lambdaPair_ne_top_of_minArm hΛ hj_eq hij
  have hgap_j : 0 < inst.armMean inst.arm0 - inst.armMean j :=
    sub_pos.mpr (inst.armMean_lt_of_lt hj_gt0)
  set ε' : ℝ := min (ε / 3) (1 / 20)
  have hε'0 : 0 < ε' := lt_min (by linarith) (by norm_num)
  have hε'10 : ε' < 1 / 10 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε'_3 : ε' ≤ ε / 3 := min_le_left _ _
  obtain ⟨C_cone, hC, T1, _, htube⟩ := inst.tube_survival_and_untilt hΛ hj_eq hε'0 hε'10
  have hC_pos : 0 < C_cone := lt_trans inst.B_pos hC
  obtain ⟨N_warm, p0, hp0_pos, hwarm⟩ := inst.warm_start_lemma hfin hC_pos
  have hK : (3 : ℝ) ≤ (inst.K : ℝ) := by exact_mod_cast inst.hK
  let c_reg : ℝ := (1 / (4 * (inst.K : ℝ))) * ((inst.armMean inst.arm0 - inst.armMean j) / 2) *
      (1 / 2) * Real.exp (-2) * (p0 / 2)
  have hc_reg_pos : 0 < c_reg := by dsimp only [c_reg]; positivity
  have hev := inst.lower_asymp_eventualities hfin C_cone (c_reg := c_reg) hε'0 hε'10 N_warm T1
  filter_upwards [hev] with T ⟨hT1, hT3, hNtot, hmean_T, hfreeze, hcreg⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  set U := inst.U_tilt ε' T
  set N_t := inst.N_tilt j ε' T
  set q_tube : ℝ := (1 / 2) * Real.exp (-(inst.Lambda / inst.η) * (1 + ε') * U)
  have hq_tube_pos : 0 < q_tube := by dsimp only [q_tube]; positivity
  obtain ⟨hE_jump_meas, hE_jump_ge⟩ := inst.lower_E_jump_measure_ge hq_tube_pos hwarm
    (fun θ₀' hθ₀ => (htube T hT1 θ₀' hθ₀).2.1)
  let E_jump : Set (ℕ → Step inst.K) :=
    ⋃ mw ∈ Finset.range (N_warm + 1),
      {ω | Preorder.frestrictLe mw ω ∈ inst.warmPrefixSet j C_cone N_warm mw ∧
        inst.shiftTraj mw ω ∈ inst.tubeEvent j (inst.trajTheta 0 ω mw) C_cone ε' U N_t}
  set H_T : ℕ := Nat.floor ((T : ℝ) ^ (1 - 2 * ε') / (2 * (inst.K : ℝ)))
  have hH_ge : (T : ℝ) ^ (1 - 2 * ε') / (4 * (inst.K : ℝ)) ≤ (H_T : ℝ) := by
    have hge2 : (2 : ℝ) ≤ (T : ℝ) ^ (1 - 2 * ε') / (2 * (inst.K : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hfl := Nat.sub_one_lt_floor ((T : ℝ) ^ (1 - 2 * ε') / (2 * (inst.K : ℝ)))
    have hhalf : (T : ℝ) ^ (1 - 2 * ε') / (4 * (inst.K : ℝ)) ≤
        (T : ℝ) ^ (1 - 2 * ε') / (2 * (inst.K : ℝ)) - 1 := by
      have : (T : ℝ) ^ (1 - 2 * ε') / (2 * (inst.K : ℝ)) =
          2 * ((T : ℝ) ^ (1 - 2 * ε') / (4 * (inst.K : ℝ))) := by ring
      linarith
    linarith
  have hH_le_half : H_T ≤ T / 2 := by
    have hfl_le : (H_T : ℝ) ≤ (T : ℝ) ^ (1 - 2 * ε') / (2 * (inst.K : ℝ)) :=
      Nat.floor_le (by positivity)
    have hrpow_le : (T : ℝ) ^ (1 - 2 * ε') ≤ (T : ℝ) := by
      calc (T : ℝ) ^ (1 - 2 * ε') ≤ (T : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ T)) (by linarith)
        _ = (T : ℝ) := Real.rpow_one _
    have hlt : (H_T : ℝ) ≤ (T : ℝ) / 6 := by
      have : (T : ℝ) ^ (1 - 2 * ε') / (2 * (inst.K : ℝ)) ≤ (T : ℝ) / 6 := by
        calc (T : ℝ) ^ (1 - 2 * ε') / (2 * (inst.K : ℝ))
            ≤ (T : ℝ) / (2 * (inst.K : ℝ)) := div_le_div_of_nonneg_right hrpow_le (by positivity)
          _ ≤ (T : ℝ) / 6 := div_le_div_of_nonneg_left hT_pos.le (by norm_num) (by linarith)
      linarith
    have hnat : 2 * H_T ≤ T := by
      have : (2 * H_T : ℝ) ≤ (T : ℝ) := by linarith
      exact_mod_cast this
    omega
  set c_stut : ℝ := (H_T : ℝ) * ((inst.armMean inst.arm0 - inst.armMean j) / 2) *
      ((1 / 2) * Real.exp (-2))
  have hc_stut_nn : 0 ≤ c_stut := by dsimp only [c_stut]; positivity
  have hpointwise : ∀ ω ∈ E_jump,
      ENNReal.ofReal c_stut ≤
        geomExpect T (fun r => inst.pNonDiag (inst.trajTheta 0 ω r.1))
          (fun g => ENNReal.ofReal (∑ t : Fin T,
            inst.stateRegret (inst.trajTheta 0 ω (stutterIdx g t.1)))) := by
    intro ω hω
    simp only [E_jump, Set.mem_iUnion, Finset.mem_range] at hω
    rcases hω with ⟨mw, hmw_lt, hW_mem, htube_mem⟩
    exact inst.lower_stutter_pointwise_ge hj_gt0 hT3 hNtot hmean_T hfreeze hH_le_half
      (fun θ₀' hθ₀ => (htube T hT1 θ₀' hθ₀).2.2) (Nat.lt_succ_iff.mp hmw_lt) hW_mem htube_mem
  have hreg_enn : ENNReal.ofReal (c_stut * (q_tube * p0)) ≤ ENNReal.ofReal (inst.regret T) := by
    rw [inst.ofReal_regret_eq_stutter T]
    calc ENNReal.ofReal (c_stut * (q_tube * p0))
        = ENNReal.ofReal c_stut * ENNReal.ofReal (q_tube * p0) := ENNReal.ofReal_mul hc_stut_nn
      _ ≤ ENNReal.ofReal c_stut * inst.jumpMeasure 0 E_jump := mul_le_mul_left' hE_jump_ge _
      _ = ∫⁻ _ in E_jump, ENNReal.ofReal c_stut ∂(inst.jumpMeasure 0) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ ω in E_jump, geomExpect T (fun r => inst.pNonDiag (inst.trajTheta 0 ω r.1))
            (fun g => ENNReal.ofReal (∑ t : Fin T,
              inst.stateRegret (inst.trajTheta 0 ω (stutterIdx g t.1))))
            ∂(inst.jumpMeasure 0) :=
          lintegral_mono_ae ((ae_restrict_iff' hE_jump_meas).mpr (Eventually.of_forall hpointwise))
      _ ≤ _ := setLIntegral_le_lintegral E_jump _
  have hreg_pos : 0 < inst.regret T :=
    lt_of_lt_of_le (div_pos inst.DeltaMin_pos inst.K_cast_pos) (inst.regret_pos (by omega))
  have hreg_real : c_stut * (q_tube * p0) ≤ inst.regret T :=
    (ENNReal.ofReal_le_ofReal_iff hreg_pos.le).mp hreg_enn
  -- Simplify c_stut * (q_tube * p0) ≥ c_reg * T^{1 - 2ε' - (Λ/(Kη))(1+ε')(1-2ε')}
  set α_exp : ℝ := 1 - 2 * ε' - (inst.Lambda / ((inst.K : ℝ) * inst.η)) * (1 + ε') * (1 - 2 * ε')
  have hlow_real : c_reg * (T : ℝ) ^ α_exp ≤ inst.regret T := by
    have h1 : c_reg * (T : ℝ) ^ α_exp ≤ c_stut * (q_tube * p0) := by
      have hmul_T : (T : ℝ) ^ α_exp =
          (T : ℝ) ^ (1 - 2 * ε') * Real.exp (-(inst.Lambda / inst.η) * (1 + ε') * U) := by
        rw [Real.rpow_def_of_pos hT_pos, Real.rpow_def_of_pos hT_pos, ← Real.exp_add]
        congr 1; dsimp only [α_exp, U, U_tilt]
        field_simp [inst.K_cast_pos.ne', inst.hη_pos.ne']; ring
      rw [hmul_T]
      dsimp only [c_reg, c_stut, q_tube]
      have h1' : (T : ℝ) ^ (1 - 2 * ε') / (4 * (inst.K : ℝ)) ≤ (H_T : ℝ) := hH_ge
      have hfac_nn : 0 ≤ ((inst.armMean inst.arm0 - inst.armMean j) / 2) *
          ((1 / 2) * Real.exp (-2)) * ((1 / 2) * Real.exp (-(inst.Lambda / inst.η) * (1 + ε') * U) * p0) := by
        positivity
      calc 1 / (4 * (inst.K : ℝ)) * ((inst.armMean inst.arm0 - inst.armMean j) / 2) * (1 / 2) *
            Real.exp (-2) * (p0 / 2) *
            ((T : ℝ) ^ (1 - 2 * ε') * Real.exp (-(inst.Lambda / inst.η) * (1 + ε') * U))
          = ((T : ℝ) ^ (1 - 2 * ε') / (4 * (inst.K : ℝ))) *
              (((inst.armMean inst.arm0 - inst.armMean j) / 2) * ((1 / 2) * Real.exp (-2)) *
                ((1 / 2) * Real.exp (-(inst.Lambda / inst.η) * (1 + ε') * U) * p0)) := by ring
        _ ≤ (H_T : ℝ) *
              (((inst.armMean inst.arm0 - inst.armMean j) / 2) * ((1 / 2) * Real.exp (-2)) *
                ((1 / 2) * Real.exp (-(inst.Lambda / inst.η) * (1 + ε') * U) * p0)) :=
            mul_le_mul_of_nonneg_right h1' hfac_nn
        _ = (H_T : ℝ) * ((inst.armMean inst.arm0 - inst.armMean j) / 2) * ((1 / 2) * Real.exp (-2)) *
              ((1 / 2) * Real.exp (-(inst.Lambda / inst.η) * (1 + ε') * U) * p0) := by ring
    exact le_trans h1 hreg_real
  have hlog_le : Real.log c_reg + α_exp * Real.log (T : ℝ) ≤ Real.log (inst.regret T) := by
    have hlog_lhs : Real.log (c_reg * (T : ℝ) ^ α_exp) = Real.log c_reg + α_exp * Real.log (T : ℝ) := by
      rw [Real.log_mul hc_reg_pos.ne' (Real.rpow_pos_of_pos hT_pos α_exp).ne', Real.log_rpow hT_pos]
    rw [← hlog_lhs]
    exact Real.log_le_log (mul_pos hc_reg_pos (Real.rpow_pos_of_pos hT_pos α_exp)) hlow_real
  have hdiv : Real.log c_reg / Real.log (T : ℝ) + α_exp ≤ Real.log (inst.regret T) / Real.log (T : ℝ) := by
    have := div_le_div_of_nonneg_right hlog_le hlogT_pos.le
    rw [add_div, mul_div_cancel_right₀ _ hlogT_pos.ne'] at this
    exact this
  -- Note (1 + ε')(1 - 2ε') ≤ 1 and Lambda / (K η) ≥ 0, so α_exp ≥ 1 - Λ/(Kη) - 2ε'
  have hprod_le1 : (1 + ε') * (1 - 2 * ε') ≤ 1 := by nlinarith
  have hρ_nn : 0 ≤ inst.Lambda / ((inst.K : ℝ) * inst.η) :=
    div_nonneg ENNReal.toReal_nonneg (mul_pos inst.K_cast_pos inst.hη_pos).le
  have hα_ge : 1 - inst.Lambda / ((inst.K : ℝ) * inst.η) - 2 * ε' ≤ α_exp := by
    dsimp only [α_exp]
    have : (inst.Lambda / ((inst.K : ℝ) * inst.η)) * ((1 + ε') * (1 - 2 * ε')) ≤
        inst.Lambda / ((inst.K : ℝ) * inst.η) * 1 :=
      mul_le_mul_of_nonneg_left hprod_le1 hρ_nn
    linarith
  linarith

-- Main Theorem (FRL-578, Conjecture 5): Exact Regret Exponent of Two-Draw Policy Gradient

theorem main_regret_exponent (hΛ : inst.LambdaENN ≠ ⊤)
    (hη : inst.Lambda / (inst.K : ℝ) < inst.η) :
    Tendsto (fun T : ℕ => Real.log (inst.regret T) / Real.log (T : ℝ)) atTop
      (nhds (1 - inst.Lambda / ((inst.K : ℝ) * inst.η))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hup := inst.upper_regret_exponent hΛ hη (ε / 2) (by linarith)
  have hlo := inst.lower_regret_exponent hΛ (ε / 2) (by linarith)
  have hboth := hup.and hlo
  rw [Filter.eventually_atTop] at hboth
  obtain ⟨N0, hN0⟩ := hboth
  refine ⟨N0, fun T hT => ?_⟩
  obtain ⟨hu, hl⟩ := hN0 T hT
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Instance

end

-- Section 5: Public Certificate Targets

namespace Certificate

noncomputable section

def ultrametricAndCoupling : Prop :=
  (∀ (inst : Instance) {i k j : Fin inst.K}, i < k → k < j →
    min (inst.lambdaPair i k) (inst.lambdaPair k j) ≤ inst.lambdaPair i j) ∧
  (∀ (inst : Instance) (T : ℕ),
    ENNReal.ofReal (inst.regret T) =
      ∫⁻ ω, Instance.geomExpect T (fun r => inst.pNonDiag (inst.trajTheta 0 ω r.1))
        (fun g => ENNReal.ofReal (∑ t : Fin T,
          inst.stateRegret (inst.trajTheta 0 ω (Instance.stutterIdx g t.1))))
        ∂(inst.jumpMeasure 0)) ∧
  (∀ (inst : Instance) (m : ℝ),
    inst.origMeasure 0 {ω | ∃ t : ℕ, m ≤ inst.Dgap (inst.trajTheta 0 ω t)} ≤
      inst.jumpMeasure 0 {ω | ∃ n : ℕ, m ≤ inst.Dgap (inst.trajTheta 0 ω n)})

theorem checkedUltrametricAndCoupling : ultrametricAndCoupling :=
  ⟨fun inst _ _ _ hik hkj => inst.cauchy_schwarz_ultrametric hik hkj,
   fun inst T => inst.ofReal_regret_eq_stutter T,
   fun inst m => inst.orig_ruin_le_jump_ruin m⟩

def regretToRuinReduction : Prop :=
  ∀ (inst : Instance) {ρ ε C_R : ℝ},
    0 < ρ → ρ < 1 → 0 < ε → ε < ρ → ε < 1 - ρ → 1 ≤ C_R →
    (∀ m : ℕ, (inst.origMeasure 0
        {ω | ∃ t : ℕ, (m : ℝ) ≤ inst.Dgap (inst.trajTheta 0 ω t)}).toReal ≤
      C_R * Real.exp (-(m : ℝ) * (ρ - ε))) →
    ∀ δ > 0, ∀ᶠ T : ℕ in atTop,
      Real.log (inst.regret T) / Real.log (T : ℝ) ≤ 1 - ρ + ε + δ

theorem checkedRegretToRuinReduction : regretToRuinReduction :=
  fun inst _ _ _ hρ0 hρ1 hε0 hερ hε1ρ hCR hruin δ hδ =>
    inst.regret_to_ruin_reduction hρ0 hρ1 hε0 hερ hε1ρ hCR hruin δ hδ

def infiniteHorizonRuinBound : Prop :=
  ∀ (inst : Instance), inst.LambdaENN ≠ ⊤ →
    ∀ {ε : ℝ}, 0 < ε → ε < 1 / 10 →
      ∃ C_R : ℝ, 1 ≤ C_R ∧ ∀ m : ℝ, 0 ≤ m →
        (inst.jumpMeasure 0
          {ω | ∃ n : ℕ, m ≤ inst.Dgap (inst.trajTheta 0 ω n)}).toReal ≤
          C_R * Real.exp (-m * (inst.Lambda / ((inst.K : ℝ) * inst.η) - ε))

theorem checkedInfiniteHorizonRuinBound : infiniteHorizonRuinBound :=
  fun inst hΛ _ hε0 hε10 => inst.infinite_horizon_ruin_bound hΛ hε0 hε10

def upperRegretExponent : Prop :=
  ∀ (inst : Instance), inst.LambdaENN ≠ ⊤ →
    inst.Lambda / (inst.K : ℝ) < inst.η →
    ∀ ε > 0, ∀ᶠ T : ℕ in atTop,
      Real.log (inst.regret T) / Real.log (T : ℝ) ≤
        1 - inst.Lambda / ((inst.K : ℝ) * inst.η) + ε

theorem checkedUpperRegretExponent : upperRegretExponent :=
  fun inst hΛ hη => inst.upper_regret_exponent hΛ hη

def warmStartAndTubeSurvival : Prop :=
  (∀ (inst : Instance) {j : Fin inst.K},
    (∀ i : Fin inst.K, i < j → inst.lambdaPair i j ≠ ⊤) →
    ∀ {C_cone : ℝ}, 0 < C_cone →
      ∃ (N_warm : ℕ) (p0 : ℝ), 0 < p0 ∧
        ENNReal.ofReal p0 ≤ inst.jumpMeasure 0 (inst.warmEvent j C_cone N_warm)) ∧
  (∀ (inst : Instance), inst.LambdaENN ≠ ⊤ →
    ∀ {j : Fin inst.K}, inst.lambdaSum j = inst.LambdaENN →
    ∀ {ε : ℝ}, 0 < ε → ε < 1 / 10 →
      ∃ C_cone : ℝ, inst.B < C_cone ∧
        ∃ T1 : ℕ, 3 ≤ T1 ∧ ∀ T ≥ T1, ∀ θ₀' ∈ inst.coneSlice j C_cone,
          let U := inst.U_tilt ε T
          let N := inst.N_tilt j ε T
          ENNReal.ofReal (1 / 2) ≤
            inst.tiltedMeasure j θ₀' (inst.tubeEvent j θ₀' C_cone ε U N) ∧
          ENNReal.ofReal ((1 / 2) * Real.exp (-(inst.Lambda / inst.η) * (1 + ε) * U)) ≤
            inst.jumpMeasure θ₀' (inst.tubeEvent j θ₀' C_cone ε U N))

theorem checkedWarmStartAndTubeSurvival : warmStartAndTubeSurvival :=
  ⟨fun inst _ hfin _ hC => inst.warm_start_lemma hfin hC,
   fun inst hΛ _ hj_eq _ hε0 hε10 => by
     obtain ⟨C_cone, hC, T1, hT1, h⟩ := inst.tube_survival_and_untilt hΛ hj_eq hε0 hε10
     exact ⟨C_cone, hC, T1, hT1, fun T hT θ₀' hθ₀ => ⟨(h T hT θ₀' hθ₀).1, (h T hT θ₀' hθ₀).2.1⟩⟩⟩

def lowerRegretExponent : Prop :=
  ∀ (inst : Instance), inst.LambdaENN ≠ ⊤ →
    ∀ ε > 0, ∀ᶠ T : ℕ in atTop,
      1 - inst.Lambda / ((inst.K : ℝ) * inst.η) - ε ≤
        Real.log (inst.regret T) / Real.log (T : ℝ)

theorem checkedLowerRegretExponent : lowerRegretExponent :=
  fun inst hΛ => inst.lower_regret_exponent hΛ

def mainRegretExponent : Prop :=
  ∀ (inst : Instance), inst.LambdaENN ≠ ⊤ →
    inst.Lambda / (inst.K : ℝ) < inst.η →
    Tendsto (fun T : ℕ => Real.log (inst.regret T) / Real.log (T : ℝ)) atTop
      (nhds (1 - inst.Lambda / ((inst.K : ℝ) * inst.η)))

theorem checkedMainRegretExponent : mainRegretExponent :=
  fun inst hΛ hη => inst.main_regret_exponent hΛ hη

end

end Certificate

end FrontierRL.TwoDrawPG578

end Stage4b

-- Public target comparisons and axiom reports.
example : FrontierRL.TwoDrawPG578.Certificate.ultrametricAndCoupling := FrontierRL.TwoDrawPG578.Certificate.checkedUltrametricAndCoupling
#print axioms FrontierRL.TwoDrawPG578.Certificate.checkedUltrametricAndCoupling
example : FrontierRL.TwoDrawPG578.Certificate.regretToRuinReduction := FrontierRL.TwoDrawPG578.Certificate.checkedRegretToRuinReduction
#print axioms FrontierRL.TwoDrawPG578.Certificate.checkedRegretToRuinReduction
example : FrontierRL.TwoDrawPG578.Certificate.infiniteHorizonRuinBound := FrontierRL.TwoDrawPG578.Certificate.checkedInfiniteHorizonRuinBound
#print axioms FrontierRL.TwoDrawPG578.Certificate.checkedInfiniteHorizonRuinBound
example : FrontierRL.TwoDrawPG578.Certificate.upperRegretExponent := FrontierRL.TwoDrawPG578.Certificate.checkedUpperRegretExponent
#print axioms FrontierRL.TwoDrawPG578.Certificate.checkedUpperRegretExponent
example : FrontierRL.TwoDrawPG578.Certificate.warmStartAndTubeSurvival := FrontierRL.TwoDrawPG578.Certificate.checkedWarmStartAndTubeSurvival
#print axioms FrontierRL.TwoDrawPG578.Certificate.checkedWarmStartAndTubeSurvival
example : FrontierRL.TwoDrawPG578.Certificate.lowerRegretExponent := FrontierRL.TwoDrawPG578.Certificate.checkedLowerRegretExponent
#print axioms FrontierRL.TwoDrawPG578.Certificate.checkedLowerRegretExponent
example : FrontierRL.TwoDrawPG578.Certificate.mainRegretExponent := FrontierRL.TwoDrawPG578.Certificate.checkedMainRegretExponent
#print axioms FrontierRL.TwoDrawPG578.Certificate.checkedMainRegretExponent

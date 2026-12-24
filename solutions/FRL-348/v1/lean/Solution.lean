import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.LiminfLimsup
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.Thresholding348

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Real Topology

noncomputable section

-- Section 1: Signs, Admissible Instances, Prefixes, and Predictable Drifts

abbrev SignVec (K : ℕ) := Fin K → Bool

def signVal (b : Bool) : ℝ :=
  if b then 1 else -1

def signVecToMean {K : ℕ} (s : SignVec K) : Fin K → ℝ :=
  fun i => signVal (s i)

def trueSign {K : ℕ} (μ : Fin K → ℝ) : SignVec K :=
  fun i => decide (0 < μ i)

def Admissible {K : ℕ} (μ : Fin K → ℝ) : Prop :=
  ∀ i : Fin K, μ i ≠ 0

def minSq {K : ℕ} (hK : 0 < K) (μ : Fin K → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (fun i => (μ i) ^ 2)

def staticOracleExponent {K : ℕ} (μ : Fin K → ℝ) : ℝ :=
  1 / (2 * ∑ i : Fin K, ((μ i) ^ 2)⁻¹)

lemma signVal_sq (b : Bool) : (signVal b) ^ 2 = 1 := by
  cases b <;> norm_num [signVal]

lemma signVal_abs (b : Bool) : |signVal b| = 1 := by
  cases b <;> norm_num [signVal]

lemma signVal_ne_zero (b : Bool) : signVal b ≠ 0 := by
  cases b <;> norm_num [signVal]

lemma signVal_mul_self (b : Bool) : signVal b * signVal b = 1 := by
  cases b <;> norm_num [signVal]

lemma signVal_trueSign_mul {K : ℕ} (μ : Fin K → ℝ) (i : Fin K) :
    signVal (trueSign μ i) * μ i = |μ i| := by
  unfold trueSign signVal
  by_cases h : 0 < μ i
  · simp [h, abs_of_pos h]
  · have hle : μ i ≤ 0 := le_of_not_gt h
    simp [h, abs_of_nonpos hle]

lemma signVal_ne_trueSign_mul {K : ℕ} {μ : Fin K → ℝ} {i : Fin K} {b : Bool}
    (hμ : μ i ≠ 0) (hne : b ≠ trueSign μ i) :
    signVal b * μ i = -|μ i| := by
  unfold trueSign at hne
  by_cases hpos : 0 < μ i
  · have hb : b = false := by
      cases b
      · rfl
      · simp [hpos] at hne
    simp [hb, signVal, abs_of_pos hpos]
  · have hneg : μ i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hμ
    have hb : b = true := by
      cases b
      · simp [hpos] at hne
      · rfl
    simp [hb, signVal, abs_of_neg hneg]

lemma signVecToMean_admissible {K : ℕ} (s : SignVec K) : Admissible (signVecToMean s) :=
  fun i => signVal_ne_zero (s i)

lemma trueSign_signVecToMean {K : ℕ} (s : SignVec K) : trueSign (signVecToMean s) = s := by
  funext i
  unfold trueSign signVecToMean signVal
  cases s i <;> norm_num

lemma minSq_le {K : ℕ} (hK : 0 < K) (μ : Fin K → ℝ) (i : Fin K) :
    minSq hK μ ≤ (μ i) ^ 2 :=
  Finset.inf'_le (fun j => (μ j) ^ 2) (Finset.mem_univ i)

lemma minSq_pos {K : ℕ} (hK : 0 < K) {μ : Fin K → ℝ} (hμ : Admissible μ) :
    0 < minSq hK μ := by
  rw [minSq, Finset.lt_inf'_iff]
  intro i _
  exact sq_pos_of_ne_zero (hμ i)

lemma minSq_nonneg {K : ℕ} (hK : 0 < K) (μ : Fin K → ℝ) :
    0 ≤ minSq hK μ := by
  rw [minSq, Finset.le_inf'_iff]
  intro i _
  exact sq_nonneg (μ i)

lemma minSq_signVecToMean {K : ℕ} (hK : 0 < K) (s : SignVec K) :
    minSq hK (signVecToMean s) = 1 := by
  apply le_antisymm
  · calc minSq hK (signVecToMean s)
        ≤ (signVecToMean s ⟨0, hK⟩) ^ 2 := minSq_le hK _ _
      _ = 1 := signVal_sq _
  · rw [minSq, Finset.le_inf'_iff]
    intro i _
    rw [signVecToMean, signVal_sq]

-- Coordinate prefixes of observation tuples

def prefixProj {T : ℕ} (m : ℕ) (hm : m ≤ T) (x : Fin T → ℝ) : Fin m → ℝ :=
  fun s => x ⟨s.1, lt_of_lt_of_le s.2 hm⟩

def prefixOf {T : ℕ} (t : Fin T) (x : Fin T → ℝ) : Fin t.1 → ℝ :=
  prefixProj t.1 (Nat.le_of_lt t.2) x

lemma measurable_prefixProj {T : ℕ} (m : ℕ) (hm : m ≤ T) :
    Measurable (prefixProj (T := T) m hm) :=
  measurable_pi_lambda _ (fun s => measurable_pi_apply (⟨s.1, lt_of_lt_of_le s.2 hm⟩ : Fin T))

lemma measurable_prefixOf {T : ℕ} (t : Fin T) :
    Measurable (prefixOf (T := T) t) :=
  measurable_prefixProj t.1 (Nat.le_of_lt t.2)

lemma prefixProj_prefixProj {T m n : ℕ} (hm : m ≤ n) (hn : n ≤ T) (x : Fin T → ℝ) :
    prefixProj m hm (prefixProj n hn x) = prefixProj m (le_trans hm hn) x :=
  rfl

lemma prefixOf_prefixProj {T m : ℕ} (hm : m ≤ T) (t : Fin m) (x : Fin T → ℝ) :
    prefixOf t (prefixProj m hm x) = prefixOf ⟨t.1, lt_of_lt_of_le t.2 hm⟩ x :=
  rfl

structure PredictableDrift.{u} (Ω₀ : Type u) [MeasurableSpace Ω₀] (T : ℕ) where
  val : ∀ t : Fin T, Ω₀ × (Fin t.1 → ℝ) → ℝ
  meas : ∀ t : Fin T, Measurable (val t)

def PredictableDrift.eval {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (d : PredictableDrift Ω₀ T) (t : Fin T) (ω : Ω₀ × (Fin T → ℝ)) : ℝ :=
  d.val t (ω.1, prefixOf t ω.2)

lemma PredictableDrift.measurable_eval {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (d : PredictableDrift Ω₀ T) (t : Fin T) :
    Measurable (d.eval t) :=
  (d.meas t).comp (measurable_fst.prodMk ((measurable_prefixOf t).comp measurable_snd))

def PredictableDrift.restrict {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (d : PredictableDrift Ω₀ T) (m : ℕ) (hm : m ≤ T) : PredictableDrift Ω₀ m where
  val t := d.val ⟨t.1, lt_of_lt_of_le t.2 hm⟩
  meas t := d.meas ⟨t.1, lt_of_lt_of_le t.2 hm⟩

def PredictableDrift.init {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (d : PredictableDrift Ω₀ (T + 1)) : PredictableDrift Ω₀ T :=
  d.restrict T (Nat.le_succ T)

def zeroDrift (Ω₀ : Type*) [MeasurableSpace Ω₀] (T : ℕ) : PredictableDrift Ω₀ T where
  val _ _ := 0
  meas _ := measurable_const

-- Section 2: Sequential Gaussian Measures (Definition 2.1) and Peeling Identity

def baseMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν₀ : Measure Ω₀) (T : ℕ) :
    Measure (Ω₀ × (Fin T → ℝ)) :=
  ν₀.prod (Measure.pi (fun _ : Fin T => (volume : Measure ℝ)))

instance baseMeasure_sigmaFinite {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ν₀ : Measure Ω₀) [SigmaFinite ν₀] (T : ℕ) :
    SigmaFinite (baseMeasure ν₀ T) := by
  unfold baseMeasure
  infer_instance

def seqDensity {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (d : PredictableDrift Ω₀ T) (ω : Ω₀ × (Fin T → ℝ)) : ℝ≥0∞ :=
  ∏ t : Fin T, gaussianPDF (d.eval t ω) 1 (ω.2 t)

def seqGaussianLaw {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ν₀ : Measure Ω₀) (d : PredictableDrift Ω₀ T) : Measure (Ω₀ × (Fin T → ℝ)) :=
  (baseMeasure ν₀ T).withDensity (seqDensity d)

def logLikelihoodRatio {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (d₁ d₂ : PredictableDrift Ω₀ T) (ω : Ω₀ × (Fin T → ℝ)) : ℝ :=
  ∑ t : Fin T, ((d₁.eval t ω - d₂.eval t ω) * ω.2 t -
    (1 / 2 : ℝ) * ((d₁.eval t ω) ^ 2 - (d₂.eval t ω) ^ 2))

lemma measurable_gaussianPDF_comp {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => gaussianPDF (f a) 1 (g a)) := by
  unfold gaussianPDF gaussianPDFReal
  exact (((((hg.sub hf).pow_const 2).neg.div_const _).exp).const_mul _).ennreal_ofReal

lemma measurable_seqDensity {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (d : PredictableDrift Ω₀ T) :
    Measurable (seqDensity d) := by
  classical
  unfold seqDensity
  have hterm : ∀ t : Fin T, Measurable (fun ω : Ω₀ × (Fin T → ℝ) => gaussianPDF (d.eval t ω) 1 (ω.2 t)) :=
    fun t => measurable_gaussianPDF_comp (d.measurable_eval t) ((measurable_pi_apply t).comp measurable_snd)
  suffices ∀ s : Finset (Fin T),
      Measurable (fun ω : Ω₀ × (Fin T → ℝ) => ∏ t ∈ s, gaussianPDF (d.eval t ω) 1 (ω.2 t)) from
    this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp [measurable_const]
  | @insert a s ha ih =>
    have hmul : Measurable (fun ω : Ω₀ × (Fin T → ℝ) =>
        gaussianPDF (d.eval a ω) 1 (ω.2 a) * ∏ t ∈ s, gaussianPDF (d.eval t ω) 1 (ω.2 t)) :=
      (hterm a).mul ih
    have heq : (fun ω : Ω₀ × (Fin T → ℝ) => ∏ t ∈ insert a s, gaussianPDF (d.eval t ω) 1 (ω.2 t)) =
        fun ω => gaussianPDF (d.eval a ω) 1 (ω.2 a) * ∏ t ∈ s, gaussianPDF (d.eval t ω) 1 (ω.2 t) :=
      funext (fun ω => Finset.prod_insert ha)
    exact heq ▸ hmul

lemma seqDensity_pos {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (d : PredictableDrift Ω₀ T) (ω : Ω₀ × (Fin T → ℝ)) :
    0 < seqDensity d ω := by
  classical
  unfold seqDensity
  suffices ∀ s : Finset (Fin T), 0 < ∏ t ∈ s, gaussianPDF (d.eval t ω) 1 (ω.2 t) from
    this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact ENNReal.mul_pos (gaussianPDF_pos (d.eval a ω) one_ne_zero (ω.2 a)).ne' ih.ne'

lemma seqDensity_lt_top {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (d : PredictableDrift Ω₀ T) (ω : Ω₀ × (Fin T → ℝ)) :
    seqDensity d ω < ⊤ := by
  unfold seqDensity
  exact ENNReal.prod_lt_top (fun t _ => gaussianPDF_lt_top)

lemma measurable_logLikelihoodRatio {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (d₁ d₂ : PredictableDrift Ω₀ T) :
    Measurable (logLikelihoodRatio d₁ d₂) := by
  unfold logLikelihoodRatio
  refine Finset.measurable_sum Finset.univ (fun t _ => ?_)
  have h1 := d₁.measurable_eval t
  have h2 := d₂.measurable_eval t
  have hx : Measurable (fun ω : Ω₀ × (Fin T → ℝ) => ω.2 t) :=
    (measurable_pi_apply t).comp measurable_snd
  fun_prop

lemma gaussianPDFReal_ratio_one (θ₁ θ₂ x : ℝ) :
    gaussianPDFReal θ₁ 1 x =
      gaussianPDFReal θ₂ 1 x * Real.exp ((θ₁ - θ₂) * x - (1 / 2 : ℝ) * (θ₁ ^ 2 - θ₂ ^ 2)) := by
  unfold gaussianPDFReal
  conv_rhs => rw [mul_assoc, ← Real.exp_add]
  congr 2
  push_cast
  ring

lemma gaussianPDF_ratio_one (θ₁ θ₂ x : ℝ) :
    gaussianPDF θ₁ 1 x =
      gaussianPDF θ₂ 1 x * ENNReal.ofReal (Real.exp ((θ₁ - θ₂) * x - (1 / 2 : ℝ) * (θ₁ ^ 2 - θ₂ ^ 2))) := by
  unfold gaussianPDF
  rw [gaussianPDFReal_ratio_one θ₁ θ₂ x,
    ENNReal.ofReal_mul (gaussianPDFReal_nonneg θ₂ 1 x)]

lemma seqDensity_ratio {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (d₁ d₂ : PredictableDrift Ω₀ T) (ω : Ω₀ × (Fin T → ℝ)) :
    seqDensity d₁ ω =
      seqDensity d₂ ω * ENNReal.ofReal (Real.exp (logLikelihoodRatio d₁ d₂ ω)) := by
  unfold seqDensity logLikelihoodRatio
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun t _ => le_of_lt (Real.exp_pos _)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun t _ => ?_)
  exact gaussianPDF_ratio_one (d₁.eval t ω) (d₂.eval t ω) (ω.2 t)

-- Exact Radon-Nikodym density ratio between any two sequential Gaussian laws (Lemma 3.1(1) ratio)
theorem seqGaussianLaw_eq_withDensity {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ν₀ : Measure Ω₀) (d₁ d₂ : PredictableDrift Ω₀ T) :
    seqGaussianLaw ν₀ d₁ =
      (seqGaussianLaw ν₀ d₂).withDensity
        (fun ω => ENNReal.ofReal (Real.exp (logLikelihoodRatio d₁ d₂ ω))) := by
  unfold seqGaussianLaw
  rw [← withDensity_mul (baseMeasure ν₀ T) (measurable_seqDensity d₂)
    ((measurable_logLikelihoodRatio d₁ d₂).exp.ennreal_ofReal)]
  congr 1
  funext ω
  exact seqDensity_ratio d₁ d₂ ω

-- Measurable equivalence splitting off the last coordinate Fin.last T
def splitLastEquiv (Ω₀ : Type*) [MeasurableSpace Ω₀] (T : ℕ) :
    (Ω₀ × (Fin (T + 1) → ℝ)) ≃ᵐ (Ω₀ × (Fin T → ℝ)) × ℝ where
  toFun ω := ((ω.1, prefixProj T (Nat.le_succ T) ω.2), ω.2 (Fin.last T))
  invFun p := (p.1.1, Fin.snoc p.1.2 p.2)
  left_inv ω := by
    ext
    · rfl
    · rename_i i
      refine Fin.lastCases ?_ ?_ i
      · exact Fin.snoc_last (α := fun _ => ℝ) (ω.2 (Fin.last T)) (prefixProj T (Nat.le_succ T) ω.2)
      · intro j
        exact Fin.snoc_castSucc (α := fun _ => ℝ) (ω.2 (Fin.last T)) (prefixProj T (Nat.le_succ T) ω.2) j
  right_inv p := by
    rcases p with ⟨⟨u, x⟩, y⟩
    ext
    · rfl
    · rename_i j
      exact Fin.snoc_castSucc (α := fun _ => ℝ) y x j
    · exact Fin.snoc_last (α := fun _ => ℝ) y x
  measurable_toFun :=
    (measurable_fst.prodMk ((measurable_prefixProj T (Nat.le_succ T)).comp measurable_snd)).prodMk
      ((measurable_pi_apply (Fin.last T)).comp measurable_snd)
  measurable_invFun := by
    refine (measurable_fst.comp measurable_fst).prodMk ?_
    refine measurable_pi_lambda _ (fun i => ?_)
    refine Fin.lastCases ?_ ?_ i
    · have h : (fun p : (Ω₀ × (Fin T → ℝ)) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1.2 p.2 (Fin.last T)) =
          fun p => p.2 := by
        funext p
        exact Fin.snoc_last (α := fun _ => ℝ) p.2 p.1.2
      rw [h]
      exact measurable_snd
    · intro j
      have h : (fun p : (Ω₀ × (Fin T → ℝ)) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1.2 p.2 (Fin.castSucc j)) =
          fun p => p.1.2 j := by
        funext p
        exact Fin.snoc_castSucc (α := fun _ => ℝ) p.2 p.1.2 j
      rw [h]
      exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)

lemma splitLastEquiv_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ω : Ω₀ × (Fin (T + 1) → ℝ)) :
    splitLastEquiv Ω₀ T ω = ((ω.1, prefixProj T (Nat.le_succ T) ω.2), ω.2 (Fin.last T)) :=
  rfl

lemma splitLastEquiv_symm_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ω' : Ω₀ × (Fin T → ℝ)) (y : ℝ) :
    (splitLastEquiv Ω₀ T).symm (ω', y) = (ω'.1, Fin.snoc ω'.2 y) :=
  rfl

lemma splitLastEquiv_symm_fst {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ω' : Ω₀ × (Fin T → ℝ)) (y : ℝ) :
    ((splitLastEquiv Ω₀ T).symm (ω', y)).1 = ω'.1 :=
  rfl

lemma splitLastEquiv_symm_snd_castSucc {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ω' : Ω₀ × (Fin T → ℝ)) (y : ℝ) (t : Fin T) :
    ((splitLastEquiv Ω₀ T).symm (ω', y)).2 (Fin.castSucc t) = ω'.2 t :=
  Fin.snoc_castSucc (α := fun _ => ℝ) y ω'.2 t

lemma splitLastEquiv_symm_snd_last {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ω' : Ω₀ × (Fin T → ℝ)) (y : ℝ) :
    ((splitLastEquiv Ω₀ T).symm (ω', y)).2 (Fin.last T) = y :=
  Fin.snoc_last (α := fun _ => ℝ) y ω'.2

lemma prefixProj_splitLastEquiv_symm {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ω' : Ω₀ × (Fin T → ℝ)) (y : ℝ) :
    prefixProj T (Nat.le_succ T) ((splitLastEquiv Ω₀ T).symm (ω', y)).2 = ω'.2 := by
  funext t
  exact splitLastEquiv_symm_snd_castSucc ω' y t

lemma prefixOf_castSucc_splitLastEquiv_symm {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ω' : Ω₀ × (Fin T → ℝ)) (y : ℝ) (t : Fin T) :
    prefixOf (Fin.castSucc t) ((splitLastEquiv Ω₀ T).symm (ω', y)).2 = prefixOf t ω'.2 := by
  funext s
  have hs : s.1 < T := lt_trans s.2 t.2
  exact splitLastEquiv_symm_snd_castSucc ω' y ⟨s.1, hs⟩

lemma prefixOf_last_splitLastEquiv_symm {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ω' : Ω₀ × (Fin T → ℝ)) (y : ℝ) :
    prefixOf (Fin.last T) ((splitLastEquiv Ω₀ T).symm (ω', y)).2 = ω'.2 :=
  prefixProj_splitLastEquiv_symm ω' y

lemma seqDensity_succ_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (d : PredictableDrift Ω₀ (T + 1)) (ω' : Ω₀ × (Fin T → ℝ)) (y : ℝ) :
    seqDensity d ((splitLastEquiv Ω₀ T).symm (ω', y)) =
      seqDensity d.init ω' * gaussianPDF (d.val (Fin.last T) ω') 1 y := by
  unfold seqDensity
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl (fun t _ => ?_)
    have hev : d.eval (Fin.castSucc t) ((splitLastEquiv Ω₀ T).symm (ω', y)) = d.init.eval t ω' := by
      unfold PredictableDrift.eval PredictableDrift.init PredictableDrift.restrict
      rw [splitLastEquiv_symm_fst, prefixOf_castSucc_splitLastEquiv_symm]
      rfl
    rw [hev, splitLastEquiv_symm_snd_castSucc]
  · have hev : d.eval (Fin.last T) ((splitLastEquiv Ω₀ T).symm (ω', y)) = d.val (Fin.last T) ω' := by
      unfold PredictableDrift.eval
      rw [splitLastEquiv_symm_fst, prefixOf_last_splitLastEquiv_symm]
      simp only [Prod.mk.eta]
    rw [hev, splitLastEquiv_symm_snd_last]

lemma measurePreserving_prodAssoc_symm {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ)).symm
      (μ.prod (ν.prod ρ)) ((μ.prod ν).prod ρ) := by
  refine ⟨MeasurableEquiv.prodAssoc.symm.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.symm.measurable hs,
    Measure.prod_apply (MeasurableEquiv.prodAssoc.symm.measurable hs),
    Measure.prod_apply hs, lintegral_prod]
  · refine lintegral_congr (fun a => ?_)
    have hsa : MeasurableSet (Prod.mk a ⁻¹' (MeasurableEquiv.prodAssoc.symm ⁻¹' s)) :=
      (measurable_const.prodMk measurable_id) (MeasurableEquiv.prodAssoc.symm.measurable hs)
    rw [Measure.prod_apply hsa]
    refine lintegral_congr (fun b => ?_)
    rfl
  · exact (measurable_measure_prodMk_left hs).aemeasurable

lemma measurePreserving_splitLastEquiv {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ν₀ : Measure Ω₀) [SigmaFinite ν₀] (T : ℕ) :
    MeasurePreserving (splitLastEquiv Ω₀ T)
      (baseMeasure ν₀ (T + 1)) ((baseMeasure ν₀ T).prod volume) := by
  unfold baseMeasure
  let e : (Ω₀ × (Fin (T + 1) → ℝ)) ≃ᵐ (Ω₀ × (Fin T → ℝ)) × ℝ :=
    ((MeasurableEquiv.refl Ω₀).prodCongr
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) => ℝ) (Fin.last T)).trans
        MeasurableEquiv.prodComm)).trans
      MeasurableEquiv.prodAssoc.symm
  have he_mp : MeasurePreserving e
      (ν₀.prod (Measure.pi (fun _ : Fin (T + 1) => (volume : Measure ℝ))))
      ((ν₀.prod (Measure.pi (fun _ : Fin T => (volume : Measure ℝ)))).prod volume) := by
    have h1 : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) => ℝ) (Fin.last T))
        (Measure.pi (fun _ : Fin (T + 1) => (volume : Measure ℝ)))
        ((volume : Measure ℝ).prod (Measure.pi (fun _ : Fin T => (volume : Measure ℝ)))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) => (volume : Measure ℝ)) (Fin.last T)
    have h2 : MeasurePreserving
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) => ℝ) (Fin.last T)).trans
          MeasurableEquiv.prodComm)
        (Measure.pi (fun _ : Fin (T + 1) => (volume : Measure ℝ)))
        ((Measure.pi (fun _ : Fin T => (volume : Measure ℝ))).prod (volume : Measure ℝ)) :=
      Measure.measurePreserving_swap.comp h1
    have h3 := (MeasurePreserving.id ν₀).prod h2
    have h4 := measurePreserving_prodAssoc_symm ν₀
      (Measure.pi (fun _ : Fin T => (volume : Measure ℝ))) (volume : Measure ℝ)
    exact h4.comp h3
  have heq : (splitLastEquiv Ω₀ T : Ω₀ × (Fin (T + 1) → ℝ) → (Ω₀ × (Fin T → ℝ)) × ℝ) = e := by
    funext ω
    change ((ω.1, prefixProj T (Nat.le_succ T) ω.2), ω.2 (Fin.last T)) =
      ((ω.1, fun j : Fin T => ω.2 ((Fin.last T).succAbove j)), ω.2 (Fin.last T))
    ext
    · rfl
    · rename_i j
      simp only [prefixProj, Fin.succAbove_last]
      rfl
    · rfl
  rw [heq]
  exact he_mp

-- Peeling identity for Lebesgue integrals under seqGaussianLaw
lemma seqGaussianLaw_succ_lintegral {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ν₀ : Measure Ω₀) [SigmaFinite ν₀] (d : PredictableDrift Ω₀ (T + 1))
    {f : Ω₀ × (Fin (T + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(seqGaussianLaw ν₀ d) =
      ∫⁻ ω', (∫⁻ y, f ((splitLastEquiv Ω₀ T).symm (ω', y))
        ∂(gaussianReal (d.val (Fin.last T) ω') 1)) ∂(seqGaussianLaw ν₀ d.init) := by
  unfold seqGaussianLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_seqDensity d) hf]
  have hmp := (measurePreserving_splitLastEquiv ν₀ T).symm
  rw [← hmp.lintegral_comp (f := fun ω => (seqDensity d * f) ω) ((measurable_seqDensity d).mul hf)]
  rw [lintegral_prod (fun p => (seqDensity d * f) ((splitLastEquiv Ω₀ T).symm p))
    (((measurable_seqDensity d).mul hf).comp (splitLastEquiv Ω₀ T).symm.measurable).aemeasurable]
  have hinner : ∀ ω' : Ω₀ × (Fin T → ℝ),
      ∫⁻ y, (seqDensity d * f) ((splitLastEquiv Ω₀ T).symm (ω', y)) ∂volume =
      seqDensity d.init ω' *
        ∫⁻ y, f ((splitLastEquiv Ω₀ T).symm (ω', y))
          ∂(gaussianReal (d.val (Fin.last T) ω') 1) := by
    intro ω'
    have hfm : Measurable (fun y => f ((splitLastEquiv Ω₀ T).symm (ω', y))) :=
      hf.comp ((splitLastEquiv Ω₀ T).symm.measurable.comp (measurable_const.prodMk measurable_id))
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ 1) hfm]
    simp only [Pi.mul_apply]
    rw [← lintegral_const_mul _ ((measurable_gaussianPDF _ 1).mul hfm)]
    refine lintegral_congr (fun y => ?_)
    rw [seqDensity_succ_apply, mul_assoc]
  simp_rw [hinner]
  have houter_meas : Measurable (fun ω' : Ω₀ × (Fin T → ℝ) =>
      ∫⁻ y, f ((splitLastEquiv Ω₀ T).symm (ω', y))
        ∂(gaussianReal (d.val (Fin.last T) ω') 1)) := by
    have hrew : (fun ω' : Ω₀ × (Fin T → ℝ) =>
        ∫⁻ y, f ((splitLastEquiv Ω₀ T).symm (ω', y))
          ∂(gaussianReal (d.val (Fin.last T) ω') 1)) =
        fun ω' => ∫⁻ y, gaussianPDF (d.val (Fin.last T) ω') 1 y *
          f ((splitLastEquiv Ω₀ T).symm (ω', y)) ∂volume := by
      funext ω'
      have hfm : Measurable (fun y => f ((splitLastEquiv Ω₀ T).symm (ω', y))) :=
        hf.comp ((splitLastEquiv Ω₀ T).symm.measurable.comp (measurable_const.prodMk measurable_id))
      rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ 1) hfm]
      rfl
    rw [hrew]
    refine Measurable.lintegral_prod_right ?_
    have h1 : Measurable (fun p : (Ω₀ × (Fin T → ℝ)) × ℝ =>
        gaussianPDF (d.val (Fin.last T) p.1) 1 p.2) :=
      measurable_gaussianPDF_comp ((d.meas (Fin.last T)).comp measurable_fst) measurable_snd
    have h2 : Measurable (fun p : (Ω₀ × (Fin T → ℝ)) × ℝ =>
        f ((splitLastEquiv Ω₀ T).symm p)) :=
      hf.comp (splitLastEquiv Ω₀ T).symm.measurable
    exact h1.mul h2
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_seqDensity d.init) houter_meas]
  rfl

-- Lemma 3.1(1): seqGaussianLaw is a probability measure
instance isProbabilityMeasure_seqGaussianLaw {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀] (d : PredictableDrift Ω₀ T) :
    IsProbabilityMeasure (seqGaussianLaw ν₀ d) := by
  induction T with
  | zero =>
    refine ⟨?_⟩
    unfold seqGaussianLaw baseMeasure seqDensity
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.pi_univ]
    simp
  | succ T ih =>
    haveI := ih d.init
    refine ⟨?_⟩
    rw [← lintegral_one, seqGaussianLaw_succ_lintegral ν₀ d measurable_const]
    simp

-- Marginal consistency of seqGaussianLaw along coordinate prefix projection
lemma seqGaussianLaw_map_init {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀] (d : PredictableDrift Ω₀ (T + 1)) :
    (seqGaussianLaw ν₀ d).map (fun ω => (ω.1, prefixProj T (Nat.le_succ T) ω.2)) =
      seqGaussianLaw ν₀ d.init := by
  have hmeas : Measurable (fun ω : Ω₀ × (Fin (T + 1) → ℝ) =>
      (ω.1, prefixProj T (Nat.le_succ T) ω.2)) :=
    measurable_fst.prodMk ((measurable_prefixProj T (Nat.le_succ T)).comp measurable_snd)
  ext s hs
  rw [Measure.map_apply hmeas hs, ← lintegral_indicator_one (hmeas hs)]
  rw [seqGaussianLaw_succ_lintegral ν₀ d (measurable_one.indicator (hmeas hs))]
  have hinner : ∀ ω' : Ω₀ × (Fin T → ℝ),
      ∫⁻ y, (Set.indicator ((fun ω : Ω₀ × (Fin (T + 1) → ℝ) =>
        (ω.1, prefixProj T (Nat.le_succ T) ω.2)) ⁻¹' s) (fun _ => (1 : ℝ≥0∞)))
          ((splitLastEquiv Ω₀ T).symm (ω', y))
        ∂(gaussianReal (d.val (Fin.last T) ω') 1) = s.indicator (fun _ => (1 : ℝ≥0∞)) ω' := by
    intro ω'
    have hpt : ∀ y,
        (Set.indicator ((fun ω : Ω₀ × (Fin (T + 1) → ℝ) =>
          (ω.1, prefixProj T (Nat.le_succ T) ω.2)) ⁻¹' s) (fun _ => (1 : ℝ≥0∞)))
            ((splitLastEquiv Ω₀ T).symm (ω', y)) = s.indicator (fun _ => (1 : ℝ≥0∞)) ω' := by
      intro y
      have harg : (((splitLastEquiv Ω₀ T).symm (ω', y)).1,
          prefixProj T (Nat.le_succ T) ((splitLastEquiv Ω₀ T).symm (ω', y)).2) = ω' := by
        rw [splitLastEquiv_symm_fst, prefixProj_splitLastEquiv_symm]
      by_cases hmem : ω' ∈ s <;> simp [Set.indicator, Set.mem_preimage, harg, hmem]
    simp_rw [hpt]
    rw [lintegral_const, measure_univ, mul_one]
  change ∫⁻ ω', (∫⁻ y, (Set.indicator ((fun ω : Ω₀ × (Fin (T + 1) → ℝ) =>
        (ω.1, prefixProj T (Nat.le_succ T) ω.2)) ⁻¹' s) (fun _ => (1 : ℝ≥0∞)))
          ((splitLastEquiv Ω₀ T).symm (ω', y))
        ∂(gaussianReal (d.val (Fin.last T) ω') 1)) ∂(seqGaussianLaw ν₀ d.init) = _
  simp_rw [hinner]
  exact lintegral_indicator_one hs

theorem seqGaussianLaw_map_prefixProj {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀] (d : PredictableDrift Ω₀ T)
    (m : ℕ) (hm : m ≤ T) :
    (seqGaussianLaw ν₀ d).map (fun ω => (ω.1, prefixProj m hm ω.2)) =
      seqGaussianLaw ν₀ (d.restrict m hm) := by
  induction T with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    have hid : (fun ω : Ω₀ × (Fin 0 → ℝ) => (ω.1, prefixProj 0 le_rfl ω.2)) = id := by
      funext ω; ext
      · rfl
      · rename_i i; exact Fin.elim0 i
    rw [hid, Measure.map_id]
    rfl
  | succ T ih =>
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · have hid : (fun ω : Ω₀ × (Fin (T + 1) → ℝ) => (ω.1, prefixProj (T + 1) le_rfl ω.2)) = id := by
        funext ω; rfl
      rw [hid, Measure.map_id]
      rfl
    · have hle : m ≤ T := Nat.lt_succ_iff.mp hlt
      have hcomp : (fun ω : Ω₀ × (Fin (T + 1) → ℝ) => (ω.1, prefixProj m hm ω.2)) =
          (fun ω' : Ω₀ × (Fin T → ℝ) => (ω'.1, prefixProj m hle ω'.2)) ∘
          (fun ω : Ω₀ × (Fin (T + 1) → ℝ) => (ω.1, prefixProj T (Nat.le_succ T) ω.2)) := rfl
      have hf1 : Measurable (fun ω' : Ω₀ × (Fin T → ℝ) => (ω'.1, prefixProj m hle ω'.2)) :=
        measurable_fst.prodMk ((measurable_prefixProj m hle).comp measurable_snd)
      have hf2 : Measurable (fun ω : Ω₀ × (Fin (T + 1) → ℝ) =>
          (ω.1, prefixProj T (Nat.le_succ T) ω.2)) :=
        measurable_fst.prodMk ((measurable_prefixProj T (Nat.le_succ T)).comp measurable_snd)
      rw [hcomp, ← Measure.map_map hf1 hf2, seqGaussianLaw_map_init ν₀ d, ih d.init hle]
      rfl

-- Peeling identity for Bochner integrals under seqGaussianLaw
lemma seqGaussianLaw_succ_integrable_of_bound {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀] (d : PredictableDrift Ω₀ (T + 1))
    {f : Ω₀ × (Fin (T + 1) → ℝ) → ℝ} (hf : Measurable f)
    (hfin : ∫⁻ ω', (∫⁻ y, ‖f ((splitLastEquiv Ω₀ T).symm (ω', y))‖ₑ
        ∂(gaussianReal (d.val (Fin.last T) ω') 1)) ∂(seqGaussianLaw ν₀ d.init) < ⊤) :
    Integrable f (seqGaussianLaw ν₀ d) := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, seqGaussianLaw_succ_lintegral ν₀ d hf.enorm]
  exact hfin

lemma seqGaussianLaw_succ_integral {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀] (d : PredictableDrift Ω₀ (T + 1))
    {f : Ω₀ × (Fin (T + 1) → ℝ) → ℝ}
    (hint : Integrable f (seqGaussianLaw ν₀ d)) :
    ∫ ω, f ω ∂(seqGaussianLaw ν₀ d) =
      ∫ ω', (∫ y, f ((splitLastEquiv Ω₀ T).symm (ω', y))
        ∂(gaussianReal (d.val (Fin.last T) ω') 1)) ∂(seqGaussianLaw ν₀ d.init) := by
  unfold seqGaussianLaw at hint ⊢
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_seqDensity d)
      (ae_of_all _ (seqDensity_lt_top d))]
  have hint_base : Integrable (fun ω => (seqDensity d ω).toReal * f ω) (baseMeasure ν₀ (T + 1)) := by
    have h := (integrable_withDensity_iff (measurable_seqDensity d)
      (ae_of_all _ (seqDensity_lt_top d))).mp hint
    simpa [mul_comm] using h
  have hmp := (measurePreserving_splitLastEquiv ν₀ T).symm
  have hcomp_int : Integrable (fun p : (Ω₀ × (Fin T → ℝ)) × ℝ =>
      (seqDensity d ((splitLastEquiv Ω₀ T).symm p)).toReal * f ((splitLastEquiv Ω₀ T).symm p))
      ((baseMeasure ν₀ T).prod volume) :=
    hmp.integrable_comp_emb (splitLastEquiv Ω₀ T).symm.measurableEmbedding |>.mpr hint_base
  rw [← hmp.integral_comp (splitLastEquiv Ω₀ T).symm.measurableEmbedding
      (fun ω => (seqDensity d ω).toReal • f ω)]
  simp only [smul_eq_mul]
  rw [integral_prod _ hcomp_int]
  have hinner : ∀ ω' : Ω₀ × (Fin T → ℝ),
      ∫ y, (seqDensity d ((splitLastEquiv Ω₀ T).symm (ω', y))).toReal *
        f ((splitLastEquiv Ω₀ T).symm (ω', y)) ∂volume =
      (seqDensity d.init ω').toReal •
        ∫ y, f ((splitLastEquiv Ω₀ T).symm (ω', y))
          ∂(gaussianReal (d.val (Fin.last T) ω') 1) := by
    intro ω'
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ (fun y => ?_))
    dsimp only
    rw [seqDensity_succ_apply, ENNReal.toReal_mul, toReal_gaussianPDF, mul_assoc]
  simp_rw [hinner]
  rw [← integral_withDensity_eq_integral_toReal_smul (measurable_seqDensity d.init)
      (ae_of_all _ (seqDensity_lt_top d.init))]

-- Section 3: 1D Gaussian Moments and Lemma 3.1 (Parts 2, 3, 4)

lemma gaussianReal_sub_mean_integrable (θ : ℝ) :
    Integrable (fun x : ℝ => x - θ) (gaussianReal θ 1) :=
  ((memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const θ)

lemma gaussianReal_sub_mean_sq_integrable (θ : ℝ) :
    Integrable (fun x : ℝ => (x - θ) ^ 2) (gaussianReal θ 1) := by
  have h2 : MemLp (fun x : ℝ => x - θ) 2 (gaussianReal θ 1) :=
    (memLp_id_gaussianReal 2).sub (memLp_const θ)
  exact h2.integrable_sq

lemma gaussianReal_integral_sub_mean (θ : ℝ) :
    ∫ x : ℝ, (x - θ) ∂(gaussianReal θ 1) = 0 := by
  have hid : Integrable (fun x : ℝ => x) (gaussianReal θ 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_sub hid (integrable_const θ), integral_id_gaussianReal, integral_const]
  simp

lemma gaussianReal_integral_sub_mean_sq (θ : ℝ) :
    ∫ x : ℝ, (x - θ) ^ 2 ∂(gaussianReal θ 1) = 1 := by
  have hvar := variance_fun_id_gaussianReal (μ := θ) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
  simpa [integral_id_gaussianReal] using hvar

lemma gaussianReal_lintegral_enorm_sub_mean_sq (θ : ℝ) :
    ∫⁻ x : ℝ, ‖(x - θ) ^ 2‖ₑ ∂(gaussianReal θ 1) = 1 := by
  have hnonneg : ∀ x : ℝ, 0 ≤ (x - θ) ^ 2 := fun x => sq_nonneg _
  have h := ofReal_integral_eq_lintegral_ofReal (gaussianReal_sub_mean_sq_integrable θ)
    (ae_of_all _ hnonneg)
  rw [gaussianReal_integral_sub_mean_sq θ, ENNReal.ofReal_one] at h
  calc ∫⁻ x : ℝ, ‖(x - θ) ^ 2‖ₑ ∂(gaussianReal θ 1)
      = ∫⁻ x : ℝ, ENNReal.ofReal ((x - θ) ^ 2) ∂(gaussianReal θ 1) :=
        lintegral_congr (fun x => Real.enorm_eq_ofReal (hnonneg x))
    _ = 1 := h.symm

lemma gaussianReal_integral_abs_sub_mean_eq (θ : ℝ) :
    ∫ x : ℝ, |x - θ| ∂(gaussianReal θ 1) = Real.sqrt (2 / Real.pi) := by
  have hmap : ∫ x : ℝ, |x - θ| ∂(gaussianReal θ 1) = ∫ y : ℝ, |y| ∂(gaussianReal 0 1) := by
    have hm := gaussianReal_map_sub_const (μ := θ) (v := 1) θ
    rw [sub_self] at hm
    rw [← hm, integral_map (by fun_prop) (by fun_prop)]
  rw [hmap, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one,
    mul_assoc, integral_const_mul]
  have hIoi : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) * |x| = 1 := by
    have hcongr : Set.EqOn (fun x : ℝ => Real.exp (-x ^ 2 / 2) * |x|)
        (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) (Set.Ioi 0) := by
      intro x hx
      dsimp only
      rw [abs_of_pos (Set.mem_Ioi.mp hx), mul_comm]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
        have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        convert (hp.neg.div_const 2) using 1
        ring
      have h2 := (Real.hasDerivAt_exp _).comp x h1
      convert h2.neg using 1
      ring
    have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ x * Real.exp (-x ^ 2 / 2) := by
      intro x hx
      exact mul_nonneg (le_of_lt hx) (le_of_lt (Real.exp_pos _))
    have htend : Tendsto (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) atTop (nhds 0) := by
      have hsq : Tendsto (fun t : ℝ => -t ^ 2 / 2) atTop atBot := by
        have h1 : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
        exact (tendsto_neg_atTop_atBot.comp h1).congr (fun t => by simp [neg_div])
      simpa using (Real.tendsto_exp_atBot.comp hsq).neg
    have hftc := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
    simpa using hftc
  have heven : ∫ x : ℝ, Real.exp (-x ^ 2 / 2) * |x| =
      2 * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) * |x| := by
    have h_int : Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 2) * |x|) volume := by
      have h1 : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
        ((memLp_id_gaussianReal 1).integrable le_rfl).abs
      rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
        integrable_withDensity_iff (measurable_gaussianPDF 0 1)
          (ae_of_all _ (fun _ => gaussianPDF_lt_top))] at h1
      have h2 : Integrable (fun x : ℝ =>
          Real.sqrt (2 * Real.pi) * (|x| * (gaussianPDF 0 1 x).toReal)) volume :=
        h1.const_mul _
      have heq : (fun x : ℝ => Real.exp (-x ^ 2 / 2) * |x|) =
          fun x => Real.sqrt (2 * Real.pi) * (|x| * (gaussianPDF 0 1 x).toReal) := by
        funext x
        rw [toReal_gaussianPDF, gaussianPDFReal]
        have hpos : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        simp only [sub_zero, NNReal.coe_one, mul_one]
        field_simp [hpos]
      rwa [heq]
    have hsplit : ∫ x : ℝ, Real.exp (-x ^ 2 / 2) * |x| =
        (∫ x in Set.Iic (0 : ℝ), Real.exp (-x ^ 2 / 2) * |x|) +
        (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) * |x|) := by
      have hu : (Set.Iic (0 : ℝ)) ∪ (Set.Ioi (0 : ℝ)) = Set.univ := Set.Iic_union_Ioi
      have hd : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi (0 : ℝ)) := Set.Iic_disjoint_Ioi le_rfl
      rw [← setIntegral_univ, ← hu, setIntegral_union hd measurableSet_Ioi
        h_int.integrableOn h_int.integrableOn]
    have hneg_eq : ∫ x in Set.Iic (0 : ℝ), Real.exp (-x ^ 2 / 2) * |x| =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) * |x| := by
      have hIio : ∫ x in Set.Iic (0 : ℝ), Real.exp (-x ^ 2 / 2) * |x| =
          ∫ x in Set.Iio (0 : ℝ), Real.exp (-x ^ 2 / 2) * |x| :=
        integral_Iic_eq_integral_Iio
      rw [hIio]
      have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
        ext x; simp
      rw [← hpre]
      calc ∫ x in Neg.neg ⁻¹' Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) * |x|
          = ∫ x in Neg.neg ⁻¹' Set.Ioi (0 : ℝ), Real.exp (-(-x) ^ 2 / 2) * |-x| :=
            setIntegral_congr_fun (measurable_neg measurableSet_Ioi) (fun x _ => by simp)
        _ = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) * |x| :=
            (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
              (MeasurableEquiv.neg ℝ).measurableEmbedding
              (fun x => Real.exp (-x ^ 2 / 2) * |x|) (Set.Ioi 0)
    rw [hsplit, hneg_eq, two_mul]
  rw [heven, hIoi, mul_one]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsqpi : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpi_pos)
  field_simp [hsq2, hsqpi]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma sqrt_two_div_pi_lt_one : Real.sqrt (2 / Real.pi) < 1 := by
  have h1 : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).abs
  have h2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    simpa using gaussianReal_sub_mean_sq_integrable 0
  have hint : Integrable (fun x : ℝ => (|x| - 1) ^ 2) (gaussianReal 0 1) := by
    have heq : (fun x : ℝ => (|x| - 1) ^ 2) = fun x => x ^ 2 - 2 * |x| + 1 := by
      funext x; rw [sub_sq, sq_abs]; ring
    rw [heq]
    exact (h2.sub (h1.const_mul 2)).add (integrable_const 1)
  have hval : ∫ x : ℝ, (|x| - 1) ^ 2 ∂(gaussianReal 0 1) = 2 - 2 * Real.sqrt (2 / Real.pi) := by
    have heq : (fun x : ℝ => (|x| - 1) ^ 2) = fun x => x ^ 2 - 2 * |x| + 1 := by
      funext x; rw [sub_sq, sq_abs]; ring
    have hsub_int : Integrable (fun x : ℝ => x ^ 2 - 2 * |x|) (gaussianReal 0 1) :=
      h2.sub (h1.const_mul 2)
    rw [heq, integral_add hsub_int (integrable_const 1),
      integral_sub h2 (h1.const_mul 2), integral_const_mul, integral_const]
    have hsq := gaussianReal_integral_sub_mean_sq 0
    have habs := gaussianReal_integral_abs_sub_mean_eq 0
    simp only [sub_zero, measureReal_univ_eq_one, one_smul] at hsq habs ⊢
    rw [hsq, habs]
    ring
  have hpos_meas : 0 < (gaussianReal 0 1 (Set.Ioo (0 : ℝ) (1 / 2))).toReal := by
    have hvol : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) (1 / 2)) ≠ 0 := by
      rw [Real.volume_Ioo]
      norm_num
    have hne : gaussianReal 0 1 (Set.Ioo (0 : ℝ) (1 / 2)) ≠ 0 :=
      fun h0 => hvol (gaussianReal_absolutelyContinuous' 0 one_ne_zero h0)
    exact ENNReal.toReal_pos hne (measure_ne_top _ _)
  have hbound : (1 / 4 : ℝ) * (gaussianReal 0 1 (Set.Ioo (0 : ℝ) (1 / 2))).toReal ≤
      ∫ x : ℝ, (|x| - 1) ^ 2 ∂(gaussianReal 0 1) := by
    calc (1 / 4 : ℝ) * (gaussianReal 0 1 (Set.Ioo (0 : ℝ) (1 / 2))).toReal
        = ∫ x, (Set.Ioo (0 : ℝ) (1 / 2)).indicator (fun _ => (1 / 4 : ℝ)) x ∂(gaussianReal 0 1) := by
          rw [integral_indicator_const _ measurableSet_Ioo, smul_eq_mul, mul_comm]
          rfl
      _ ≤ ∫ x : ℝ, (|x| - 1) ^ 2 ∂(gaussianReal 0 1) := by
          refine integral_mono ((integrable_const (1 / 4 : ℝ)).indicator measurableSet_Ioo) hint ?_
          intro x
          by_cases hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2)
          · dsimp only
            rw [Set.indicator_of_mem hx, abs_of_pos hx.1]
            have hlt : x < 1 / 2 := hx.2
            nlinarith
          · dsimp only
            rw [Set.indicator_of_notMem hx]
            exact sq_nonneg _
  linarith

lemma gaussianReal_lintegral_enorm_sub_mean (θ : ℝ) :
    ∫⁻ x : ℝ, ‖x - θ‖ₑ ∂(gaussianReal θ 1) = ENNReal.ofReal (Real.sqrt (2 / Real.pi)) := by
  have hnonneg : ∀ x : ℝ, 0 ≤ |x - θ| := fun x => abs_nonneg _
  have h := ofReal_integral_eq_lintegral_ofReal (gaussianReal_sub_mean_integrable θ).abs
    (ae_of_all _ hnonneg)
  rw [gaussianReal_integral_abs_sub_mean_eq θ] at h
  calc ∫⁻ x : ℝ, ‖x - θ‖ₑ ∂(gaussianReal θ 1)
      = ∫⁻ x : ℝ, ENNReal.ofReal |x - θ| ∂(gaussianReal θ 1) :=
        lintegral_congr (fun x => Real.enorm_eq_ofReal_abs _)
    _ = ENNReal.ofReal (Real.sqrt (2 / Real.pi)) := h.symm

-- Noise random variables ξ_t = X_t - d_t
def noise {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (d : PredictableDrift Ω₀ T) (t : Fin T) (ω : Ω₀ × (Fin T → ℝ)) : ℝ :=
  ω.2 t - d.eval t ω

lemma measurable_noise {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (d : PredictableDrift Ω₀ T) (t : Fin T) :
    Measurable (noise d t) :=
  ((measurable_pi_apply t).comp measurable_snd).sub (d.measurable_eval t)

-- Helper: reduce an expectation depending only on coordinates ≤ t to seqGaussianLaw on t + 1
lemma seqGaussianLaw_integral_prefix {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀] (d : PredictableDrift Ω₀ T)
    (m : ℕ) (hm : m ≤ T) {g : Ω₀ × (Fin m → ℝ) → ℝ} (hg : Measurable g) :
    ∫ ω, g (ω.1, prefixProj m hm ω.2) ∂(seqGaussianLaw ν₀ d) =
      ∫ ω', g ω' ∂(seqGaussianLaw ν₀ (d.restrict m hm)) := by
  have hproj : Measurable (fun ω : Ω₀ × (Fin T → ℝ) => (ω.1, prefixProj m hm ω.2)) :=
    measurable_fst.prodMk ((measurable_prefixProj m hm).comp measurable_snd)
  rw [← seqGaussianLaw_map_prefixProj ν₀ d m hm,
    integral_map hproj.aemeasurable hg.aestronglyMeasurable]

lemma seqGaussianLaw_integrable_prefix_iff {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀] (d : PredictableDrift Ω₀ T)
    (m : ℕ) (hm : m ≤ T) {g : Ω₀ × (Fin m → ℝ) → ℝ} (hg : Measurable g) :
    Integrable (fun ω => g (ω.1, prefixProj m hm ω.2)) (seqGaussianLaw ν₀ d) ↔
      Integrable g (seqGaussianLaw ν₀ (d.restrict m hm)) := by
  have hproj : Measurable (fun ω : Ω₀ × (Fin T → ℝ) => (ω.1, prefixProj m hm ω.2)) :=
    measurable_fst.prodMk ((measurable_prefixProj m hm).comp measurable_snd)
  rw [← seqGaussianLaw_map_prefixProj ν₀ d m hm,
    integrable_map_measure hg.aestronglyMeasurable hproj.aemeasurable]
  rfl

-- Lemma 3.1(3): Predictable orthogonality and conditional variance identity
theorem predictable_noise_orthogonality {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀] (d : PredictableDrift Ω₀ T)
    (t : Fin T) {h : Ω₀ × (Fin t.1 → ℝ) → ℝ} (hh_meas : Measurable h)
    (hh_int : Integrable (fun ω => h (ω.1, prefixOf t ω.2)) (seqGaussianLaw ν₀ d)) :
    Integrable (fun ω => h (ω.1, prefixOf t ω.2) * noise d t ω) (seqGaussianLaw ν₀ d) ∧
    ∫ ω, h (ω.1, prefixOf t ω.2) * noise d t ω ∂(seqGaussianLaw ν₀ d) = 0 := by
  let m : ℕ := t.1 + 1
  have hm : m ≤ T := Nat.succ_le_of_lt t.2
  let d' : PredictableDrift Ω₀ m := d.restrict m hm
  let g : Ω₀ × (Fin m → ℝ) → ℝ := fun ω' =>
    h (ω'.1, prefixProj t.1 (Nat.le_succ t.1) ω'.2) * noise d' (Fin.last t.1) ω'
  have hg_meas : Measurable g :=
    (hh_meas.comp (measurable_fst.prodMk ((measurable_prefixProj t.1 (Nat.le_succ t.1)).comp
      measurable_snd))).mul (measurable_noise d' (Fin.last t.1))
  have hg_comp : (fun ω : Ω₀ × (Fin T → ℝ) => h (ω.1, prefixOf t ω.2) * noise d t ω) =
      fun ω => g (ω.1, prefixProj m hm ω.2) := by
    funext ω
    rfl
  have hh_int_init : Integrable h (seqGaussianLaw ν₀ d'.init) :=
    (seqGaussianLaw_integrable_prefix_iff ν₀ d t.1 (Nat.le_of_lt t.2) hh_meas).mp hh_int
  have hfin : ∫⁻ ω', (∫⁻ y, ‖g ((splitLastEquiv Ω₀ t.1).symm (ω', y))‖ₑ
      ∂(gaussianReal (d'.val (Fin.last t.1) ω') 1)) ∂(seqGaussianLaw ν₀ d'.init) < ⊤ := by
    have hinner : ∀ ω' : Ω₀ × (Fin t.1 → ℝ),
        ∫⁻ y, ‖g ((splitLastEquiv Ω₀ t.1).symm (ω', y))‖ₑ
          ∂(gaussianReal (d'.val (Fin.last t.1) ω') 1) =
        ‖h ω'‖ₑ * ENNReal.ofReal (Real.sqrt (2 / Real.pi)) := by
      intro ω'
      have hpt : ∀ y : ℝ,
          ‖g ((splitLastEquiv Ω₀ t.1).symm (ω', y))‖ₑ =
            ‖h ω'‖ₑ * ‖y - d'.val (Fin.last t.1) ω'‖ₑ := by
        intro y
        have harg : g ((splitLastEquiv Ω₀ t.1).symm (ω', y)) =
            h ω' * (y - d'.val (Fin.last t.1) ω') := by
          unfold g noise PredictableDrift.eval
          rw [splitLastEquiv_symm_fst, prefixProj_splitLastEquiv_symm,
            splitLastEquiv_symm_snd_last, prefixOf_last_splitLastEquiv_symm]
          simp only [Prod.mk.eta]
        rw [harg, enorm_mul]
      simp_rw [hpt]
      rw [lintegral_const_mul _ (measurable_id'.sub measurable_const).enorm,
        gaussianReal_lintegral_enorm_sub_mean]
    simp_rw [hinner]
    rw [lintegral_mul_const _ hh_meas.enorm]
    exact ENNReal.mul_lt_top hh_int_init.2 ENNReal.ofReal_lt_top
  have hg_int : Integrable g (seqGaussianLaw ν₀ d') :=
    seqGaussianLaw_succ_integrable_of_bound ν₀ d' hg_meas hfin
  rw [hg_comp]
  refine ⟨(seqGaussianLaw_integrable_prefix_iff ν₀ d m hm hg_meas).mpr hg_int, ?_⟩
  rw [seqGaussianLaw_integral_prefix ν₀ d m hm hg_meas,
    seqGaussianLaw_succ_integral ν₀ d' hg_int]
  have hzero : ∀ ω' : Ω₀ × (Fin t.1 → ℝ),
      ∫ y, g ((splitLastEquiv Ω₀ t.1).symm (ω', y))
        ∂(gaussianReal (d'.val (Fin.last t.1) ω') 1) = 0 := by
    intro ω'
    have hpt : ∀ y : ℝ, g ((splitLastEquiv Ω₀ t.1).symm (ω', y)) =
        h ω' * (y - d'.val (Fin.last t.1) ω') := by
      intro y
      unfold g noise PredictableDrift.eval
      rw [splitLastEquiv_symm_fst, prefixProj_splitLastEquiv_symm,
        splitLastEquiv_symm_snd_last, prefixOf_last_splitLastEquiv_symm]
      simp only [Prod.mk.eta]
    simp_rw [hpt]
    rw [integral_const_mul, gaussianReal_integral_sub_mean, mul_zero]
  simp [hzero]

theorem predictable_noise_sq {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀] (d : PredictableDrift Ω₀ T)
    (t : Fin T) {h : Ω₀ × (Fin t.1 → ℝ) → ℝ} (hh_meas : Measurable h)
    (hh_int : Integrable (fun ω => h (ω.1, prefixOf t ω.2)) (seqGaussianLaw ν₀ d)) :
    Integrable (fun ω => h (ω.1, prefixOf t ω.2) * (noise d t ω) ^ 2) (seqGaussianLaw ν₀ d) ∧
    ∫ ω, h (ω.1, prefixOf t ω.2) * (noise d t ω) ^ 2 ∂(seqGaussianLaw ν₀ d) =
      ∫ ω, h (ω.1, prefixOf t ω.2) ∂(seqGaussianLaw ν₀ d) := by
  let m : ℕ := t.1 + 1
  have hm : m ≤ T := Nat.succ_le_of_lt t.2
  let d' : PredictableDrift Ω₀ m := d.restrict m hm
  let g : Ω₀ × (Fin m → ℝ) → ℝ := fun ω' =>
    h (ω'.1, prefixProj t.1 (Nat.le_succ t.1) ω'.2) * (noise d' (Fin.last t.1) ω') ^ 2
  have hg_meas : Measurable g :=
    (hh_meas.comp (measurable_fst.prodMk ((measurable_prefixProj t.1 (Nat.le_succ t.1)).comp
      measurable_snd))).mul ((measurable_noise d' (Fin.last t.1)).pow_const 2)
  have hg_comp : (fun ω : Ω₀ × (Fin T → ℝ) => h (ω.1, prefixOf t ω.2) * (noise d t ω) ^ 2) =
      fun ω => g (ω.1, prefixProj m hm ω.2) := rfl
  have hh_int_init : Integrable h (seqGaussianLaw ν₀ d'.init) :=
    (seqGaussianLaw_integrable_prefix_iff ν₀ d t.1 (Nat.le_of_lt t.2) hh_meas).mp hh_int
  have hfin : ∫⁻ ω', (∫⁻ y, ‖g ((splitLastEquiv Ω₀ t.1).symm (ω', y))‖ₑ
      ∂(gaussianReal (d'.val (Fin.last t.1) ω') 1)) ∂(seqGaussianLaw ν₀ d'.init) < ⊤ := by
    have hinner : ∀ ω' : Ω₀ × (Fin t.1 → ℝ),
        ∫⁻ y, ‖g ((splitLastEquiv Ω₀ t.1).symm (ω', y))‖ₑ
          ∂(gaussianReal (d'.val (Fin.last t.1) ω') 1) = ‖h ω'‖ₑ := by
      intro ω'
      have hpt : ∀ y : ℝ,
          ‖g ((splitLastEquiv Ω₀ t.1).symm (ω', y))‖ₑ =
            ‖h ω'‖ₑ * ‖(y - d'.val (Fin.last t.1) ω') ^ 2‖ₑ := by
        intro y
        have harg : g ((splitLastEquiv Ω₀ t.1).symm (ω', y)) =
            h ω' * (y - d'.val (Fin.last t.1) ω') ^ 2 := by
          unfold g noise PredictableDrift.eval
          rw [splitLastEquiv_symm_fst, prefixProj_splitLastEquiv_symm,
            splitLastEquiv_symm_snd_last, prefixOf_last_splitLastEquiv_symm]
          simp only [Prod.mk.eta]
        rw [harg, enorm_mul]
      simp_rw [hpt]
      rw [lintegral_const_mul _ ((measurable_id'.sub measurable_const).pow_const 2).enorm,
        gaussianReal_lintegral_enorm_sub_mean_sq, mul_one]
    simp_rw [hinner]
    exact hh_int_init.2
  have hg_int : Integrable g (seqGaussianLaw ν₀ d') :=
    seqGaussianLaw_succ_integrable_of_bound ν₀ d' hg_meas hfin
  rw [hg_comp]
  refine ⟨(seqGaussianLaw_integrable_prefix_iff ν₀ d m hm hg_meas).mpr hg_int, ?_⟩
  rw [seqGaussianLaw_integral_prefix ν₀ d m hm hg_meas,
    seqGaussianLaw_succ_integral ν₀ d' hg_int]
  have hinner : ∀ ω' : Ω₀ × (Fin t.1 → ℝ),
      ∫ y, g ((splitLastEquiv Ω₀ t.1).symm (ω', y))
        ∂(gaussianReal (d'.val (Fin.last t.1) ω') 1) = h ω' := by
    intro ω'
    have hpt : ∀ y : ℝ, g ((splitLastEquiv Ω₀ t.1).symm (ω', y)) =
        h ω' * (y - d'.val (Fin.last t.1) ω') ^ 2 := by
      intro y
      unfold g noise PredictableDrift.eval
      rw [splitLastEquiv_symm_fst, prefixProj_splitLastEquiv_symm,
        splitLastEquiv_symm_snd_last, prefixOf_last_splitLastEquiv_symm]
      simp only [Prod.mk.eta]
    simp_rw [hpt]
    rw [integral_const_mul, gaussianReal_integral_sub_mean_sq, mul_one]
  simp_rw [hinner]
  exact (seqGaussianLaw_integral_prefix ν₀ d t.1 (Nat.le_of_lt t.2) hh_meas).symm

-- Lemma 3.1(2): Moments of ξ_t
theorem noise_moments {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀] (d : PredictableDrift Ω₀ T) (t : Fin T) :
    Integrable (noise d t) (seqGaussianLaw ν₀ d) ∧
    Integrable (fun ω => (noise d t ω) ^ 2) (seqGaussianLaw ν₀ d) ∧
    ∫ ω, |noise d t ω| ∂(seqGaussianLaw ν₀ d) = Real.sqrt (2 / Real.pi) ∧
    ∫ ω, (noise d t ω) ^ 2 ∂(seqGaussianLaw ν₀ d) = 1 := by
  have h1 := predictable_noise_orthogonality ν₀ d t (h := fun _ => 1) measurable_const
    (integrable_const 1)
  have h2 := predictable_noise_sq ν₀ d t (h := fun _ => 1) measurable_const (integrable_const 1)
  simp only [one_mul] at h1 h2
  have habs : ∫ ω, |noise d t ω| ∂(seqGaussianLaw ν₀ d) = Real.sqrt (2 / Real.pi) := by
    let m : ℕ := t.1 + 1
    have hm : m ≤ T := Nat.succ_le_of_lt t.2
    let d' : PredictableDrift Ω₀ m := d.restrict m hm
    let g : Ω₀ × (Fin m → ℝ) → ℝ := fun ω' => |noise d' (Fin.last t.1) ω'|
    have hg_meas : Measurable g := (measurable_noise d' (Fin.last t.1)).abs
    have hg_int : Integrable g (seqGaussianLaw ν₀ d') :=
      (seqGaussianLaw_integrable_prefix_iff ν₀ d m hm hg_meas).mp h1.1.abs
    change ∫ ω, g (ω.1, prefixProj m hm ω.2) ∂(seqGaussianLaw ν₀ d) = _
    rw [seqGaussianLaw_integral_prefix ν₀ d m hm hg_meas,
      seqGaussianLaw_succ_integral ν₀ d' hg_int]
    have hinner : ∀ ω' : Ω₀ × (Fin t.1 → ℝ),
        ∫ y, g ((splitLastEquiv Ω₀ t.1).symm (ω', y))
          ∂(gaussianReal (d'.val (Fin.last t.1) ω') 1) = Real.sqrt (2 / Real.pi) := by
      intro ω'
      have hpt : ∀ y : ℝ, g ((splitLastEquiv Ω₀ t.1).symm (ω', y)) =
          |y - d'.val (Fin.last t.1) ω'| := by
        intro y
        unfold g noise PredictableDrift.eval
        rw [splitLastEquiv_symm_fst, splitLastEquiv_symm_snd_last,
          prefixOf_last_splitLastEquiv_symm]
        simp only [Prod.mk.eta]
      simp_rw [hpt]
      exact gaussianReal_integral_abs_sub_mean_eq _
    simp [hinner]
  refine ⟨h1.1, h2.1, habs, ?_⟩
  rw [h2.2]
  simp

-- Elementary Cauchy-Schwarz on a probability space: ∫ |f| ≤ √(∫ f^2)
lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : Integrable f P) (hf2 : Integrable (fun ω => (f ω) ^ 2) P) :
    ∫ ω, |f ω| ∂P ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := by
  set m : ℝ := ∫ ω, |f ω| ∂P
  have hm_nonneg : 0 ≤ m := integral_nonneg (fun ω => abs_nonneg (f ω))
  have hsq_nonneg : 0 ≤ ∫ ω, (|f ω| - m) ^ 2 ∂P :=
    integral_nonneg (fun ω => sq_nonneg _)
  have hexpand : (fun ω => (|f ω| - m) ^ 2) = fun ω => (f ω) ^ 2 - 2 * m * |f ω| + m ^ 2 := by
    funext ω
    rw [sub_sq, sq_abs]
    ring
  rw [hexpand] at hsq_nonneg
  have h1 : Integrable (fun ω => (f ω) ^ 2 - 2 * m * |f ω|) P :=
    hf2.sub (hf.abs.const_mul (2 * m))
  rw [integral_add h1 (integrable_const (m ^ 2)),
    integral_sub hf2 (hf.abs.const_mul (2 * m)),
    integral_const_mul, integral_const] at hsq_nonneg
  simp only [measureReal_univ_eq_one, one_smul] at hsq_nonneg
  have hm2_le : m ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂P := by
    nlinarith
  calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm_nonneg).symm
    _ ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := Real.sqrt_le_sqrt hm2_le

-- Lemma 3.1(4): Martingale-difference isometry for bounded predictable weights
theorem martingale_diff_isometry {Ω₀ : Type*} [MeasurableSpace Ω₀] {T : ℕ}
    (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀] (d : PredictableDrift Ω₀ T)
    (c : PredictableDrift Ω₀ T) (C : ℝ) (hc : ∀ t ω, |c.val t ω| ≤ C) :
    let M : Ω₀ × (Fin T → ℝ) → ℝ := fun ω => ∑ t : Fin T, c.eval t ω * noise d t ω
    Integrable M (seqGaussianLaw ν₀ d) ∧
    Integrable (fun ω => (M ω) ^ 2) (seqGaussianLaw ν₀ d) ∧
    ∫ ω, M ω ∂(seqGaussianLaw ν₀ d) = 0 ∧
    ∫ ω, (M ω) ^ 2 ∂(seqGaussianLaw ν₀ d) =
      ∫ ω, (∑ t : Fin T, (c.eval t ω) ^ 2) ∂(seqGaussianLaw ν₀ d) ∧
    ∫ ω, |M ω| ∂(seqGaussianLaw ν₀ d) ≤
      Real.sqrt (∫ ω, (∑ t : Fin T, (c.eval t ω) ^ 2) ∂(seqGaussianLaw ν₀ d)) := by
  let P := seqGaussianLaw ν₀ d
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  have hc' : ∀ t ω, |c.val t ω| ≤ C' := fun t ω => le_trans (hc t ω) (le_max_left C 0)
  have hc_eval : ∀ (t : Fin T) (ω : Ω₀ × (Fin T → ℝ)), |c.eval t ω| ≤ C' :=
    fun t ω => hc' t (ω.1, prefixOf t ω.2)
  have hc_int : ∀ t : Fin T, Integrable (fun ω => c.eval t ω) P := fun t =>
    Integrable.of_bound (c.measurable_eval t).aestronglyMeasurable C'
      (ae_of_all _ (fun ω => by simpa [Real.norm_eq_abs] using hc_eval t ω))
  have hc2_int : ∀ t : Fin T, Integrable (fun ω => (c.eval t ω) ^ 2) P := fun t =>
    Integrable.of_bound ((c.measurable_eval t).pow_const 2).aestronglyMeasurable (C' ^ 2)
      (ae_of_all _ (fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc_eval t ω) 2))
  -- Partial sums M_k as functions of (u, x_0, ..., x_{k-1})
  let Mk_pre : ∀ (k : ℕ) (hk : k ≤ T), Ω₀ × (Fin k → ℝ) → ℝ := fun k hk ω' =>
    ∑ t : Fin k,
      c.val ⟨t.1, lt_of_lt_of_le t.2 hk⟩ (ω'.1, prefixOf t ω'.2) *
        (ω'.2 t - d.val ⟨t.1, lt_of_lt_of_le t.2 hk⟩ (ω'.1, prefixOf t ω'.2))
  have hMk_pre_meas : ∀ (k : ℕ) (hk : k ≤ T), Measurable (Mk_pre k hk) := by
    intro k hk
    refine Finset.measurable_sum Finset.univ (fun t _ => ?_)
    have h1 : Measurable (fun ω' : Ω₀ × (Fin k → ℝ) =>
        c.val ⟨t.1, lt_of_lt_of_le t.2 hk⟩ (ω'.1, prefixOf t ω'.2)) :=
      (c.meas ⟨t.1, lt_of_lt_of_le t.2 hk⟩).comp
        (measurable_fst.prodMk ((measurable_prefixOf t).comp measurable_snd))
    have h2 : Measurable (fun ω' : Ω₀ × (Fin k → ℝ) => ω'.2 t) :=
      (measurable_pi_apply t).comp measurable_snd
    have h3 : Measurable (fun ω' : Ω₀ × (Fin k → ℝ) =>
        d.val ⟨t.1, lt_of_lt_of_le t.2 hk⟩ (ω'.1, prefixOf t ω'.2)) :=
      (d.meas ⟨t.1, lt_of_lt_of_le t.2 hk⟩).comp
        (measurable_fst.prodMk ((measurable_prefixOf t).comp measurable_snd))
    exact h1.mul (h2.sub h3)
  let Mk : ∀ (k : ℕ) (hk : k ≤ T), Ω₀ × (Fin T → ℝ) → ℝ := fun k hk ω =>
    Mk_pre k hk (ω.1, prefixProj k hk ω.2)
  have hMk_eq : ∀ (k : ℕ) (hk : k ≤ T) (ω : Ω₀ × (Fin T → ℝ)),
      Mk k hk ω = ∑ t : Fin k, c.eval ⟨t.1, lt_of_lt_of_le t.2 hk⟩ ω *
        noise d ⟨t.1, lt_of_lt_of_le t.2 hk⟩ ω := fun _ _ _ => rfl
  have hind : ∀ (k : ℕ) (hk : k ≤ T),
      Integrable (Mk k hk) P ∧
      Integrable (fun ω => (Mk k hk ω) ^ 2) P ∧
      ∫ ω, Mk k hk ω ∂P = 0 ∧
      ∫ ω, (Mk k hk ω) ^ 2 ∂P =
        ∫ ω, (∑ t : Fin k, (c.eval ⟨t.1, lt_of_lt_of_le t.2 hk⟩ ω) ^ 2) ∂P := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : Mk 0 hk = fun _ => 0 := by funext ω; simp [Mk, Mk_pre]
      simp [h0]
    | succ k ih =>
      intro hk
      have hkle : k ≤ T := Nat.le_of_succ_le hk
      obtain ⟨ih_int, ih_int2, ih_mean, ih_sq⟩ := ih hkle
      let tk : Fin T := ⟨k, hk⟩
      have hstep : ∀ ω, Mk (k + 1) hk ω = Mk k hkle ω + c.eval tk ω * noise d tk ω := by
        intro ω
        rw [hMk_eq, hMk_eq, Fin.sum_univ_castSucc]
        rfl
      have hterm := predictable_noise_orthogonality ν₀ d tk (c.meas tk) (hc_int tk)
      have hterm_sq := predictable_noise_sq ν₀ d tk ((c.meas tk).pow_const 2) (hc2_int tk)
      -- Cross term: h_cross = 2 * c_k * M_k is measurable wrt prefixOf tk and integrable
      let hcross : Ω₀ × (Fin k → ℝ) → ℝ := fun ω' => 2 * c.val tk ω' * Mk_pre k hkle ω'
      have hcross_meas : Measurable hcross :=
        ((measurable_const.mul (c.meas tk)).mul (hMk_pre_meas k hkle))
      have hcross_int : Integrable (fun ω => hcross (ω.1, prefixOf tk ω.2)) P := by
        have hdom : Integrable (fun ω => (2 * C') * |Mk k hkle ω|) P :=
          ih_int.abs.const_mul (2 * C')
        refine Integrable.mono' hdom
          (hcross_meas.comp (measurable_fst.prodMk ((measurable_prefixOf tk).comp measurable_snd))).aestronglyMeasurable
          (ae_of_all _ (fun ω => ?_))
        rw [Real.norm_eq_abs]
        change |2 * c.eval tk ω * Mk k hkle ω| ≤ (2 * C') * |Mk k hkle ω|
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h1 : 2 * |c.eval tk ω| ≤ 2 * C' := by linarith [hc_eval tk ω]
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      have hcross_orth := predictable_noise_orthogonality ν₀ d tk hcross_meas hcross_int
      have hint_succ : Integrable (Mk (k + 1) hk) P := by
        have : Mk (k + 1) hk = fun ω => Mk k hkle ω + c.eval tk ω * noise d tk ω := funext hstep
        rw [this]
        exact ih_int.add hterm.1
      have hsq_expand : (fun ω => (Mk (k + 1) hk ω) ^ 2) =
          fun ω => (Mk k hkle ω) ^ 2 +
            hcross (ω.1, prefixOf tk ω.2) * noise d tk ω +
            (c.eval tk ω) ^ 2 * (noise d tk ω) ^ 2 := by
        funext ω
        rw [hstep ω]
        change (Mk k hkle ω + c.eval tk ω * noise d tk ω) ^ 2 =
          (Mk k hkle ω) ^ 2 + (2 * c.eval tk ω * Mk k hkle ω) * noise d tk ω +
            (c.eval tk ω) ^ 2 * (noise d tk ω) ^ 2
        ring
      have hint2_succ : Integrable (fun ω => (Mk (k + 1) hk ω) ^ 2) P := by
        rw [hsq_expand]
        exact (ih_int2.add hcross_orth.1).add hterm_sq.1
      have hmean_succ : ∫ ω, Mk (k + 1) hk ω ∂P = 0 := by
        have : Mk (k + 1) hk = fun ω => Mk k hkle ω + c.eval tk ω * noise d tk ω := funext hstep
        rw [this]
        dsimp only [PredictableDrift.eval]
        rw [integral_add ih_int hterm.1, ih_mean, hterm.2, add_zero]
      have hsq_succ : ∫ ω, (Mk (k + 1) hk ω) ^ 2 ∂P =
          ∫ ω, (∑ t : Fin (k + 1), (c.eval ⟨t.1, lt_of_lt_of_le t.2 hk⟩ ω) ^ 2) ∂P := by
        rw [hsq_expand]
        dsimp only [PredictableDrift.eval]
        have hadd12 : Integrable (fun ω => Mk k hkle ω ^ 2 +
            hcross (ω.1, prefixOf tk ω.2) * noise d tk ω) P := ih_int2.add hcross_orth.1
        rw [integral_add hadd12 hterm_sq.1, integral_add ih_int2 hcross_orth.1,
          hcross_orth.2, add_zero, ih_sq, hterm_sq.2]
        have hsum_int : Integrable (fun ω =>
            ∑ t : Fin k, (c.eval ⟨t.1, lt_of_lt_of_le t.2 hkle⟩ ω) ^ 2) P :=
          integrable_finset_sum _ (fun t _ => hc2_int ⟨t.1, lt_of_lt_of_le t.2 hkle⟩)
        change (∫ ω, (∑ t : Fin k, (c.eval ⟨t.1, lt_of_lt_of_le t.2 hkle⟩ ω) ^ 2) ∂P) +
            (∫ ω, (c.eval tk ω) ^ 2 ∂P) =
          ∫ ω, (∑ t : Fin (k + 1), (c.eval ⟨t.1, lt_of_lt_of_le t.2 hk⟩ ω) ^ 2) ∂P
        rw [← integral_add hsum_int (hc2_int tk)]
        refine integral_congr_ae (ae_of_all _ (fun ω => ?_))
        dsimp only
        rw [Fin.sum_univ_castSucc]
        rfl
      exact ⟨hint_succ, hint2_succ, hmean_succ, hsq_succ⟩
  obtain ⟨hM_int, hM_int2, hM_mean, hM_sq⟩ := hind T le_rfl
  have hMT_eq : (fun ω => ∑ t : Fin T, c.eval t ω * noise d t ω) = Mk T le_rfl := by
    funext ω; rw [hMk_eq]
  have hc2_sum_eq : (fun ω => ∑ t : Fin T, (c.eval ⟨t.1, lt_of_lt_of_le t.2 le_rfl⟩ ω) ^ 2) =
      fun ω => ∑ t : Fin T, (c.eval t ω) ^ 2 := rfl
  rw [hc2_sum_eq] at hM_sq
  have hcs : ∫ ω, |Mk T le_rfl ω| ∂P ≤ Real.sqrt (∫ ω, (∑ t : Fin T, (c.eval t ω) ^ 2) ∂P) := by
    rw [← hM_sq]
    exact integral_abs_le_sqrt_integral_sq hM_int hM_int2
  dsimp only
  rw [hMT_eq]
  exact ⟨hM_int, hM_int2, hM_mean, hM_sq, hcs⟩

-- Section 4: Adaptive Randomized Policies, Error Probability, Consistency, and Error Exponent

structure Policy.{u} (K T : ℕ) where
  Ω₀ : Type u
  [instMeas : MeasurableSpace Ω₀]
  ν₀ : Measure Ω₀
  [isProb : IsProbabilityMeasure ν₀]
  arm : ∀ t : Fin T, Ω₀ × (Fin t.1 → ℝ) → Fin K
  arm_measurable : ∀ t : Fin T, Measurable (arm t)
  recommend : Ω₀ × (Fin T → ℝ) → SignVec K
  recommend_measurable : Measurable recommend

attribute [instance] Policy.instMeas Policy.isProb

abbrev PolicyFamily.{u} (K : ℕ) := ∀ (T : ℕ), K ≤ T → Policy.{u} K T

def Policy.armAt {K T : ℕ} (A : Policy K T) (t : Fin T) (ω : A.Ω₀ × (Fin T → ℝ)) : Fin K :=
  A.arm t (ω.1, prefixOf t ω.2)

lemma Policy.measurable_armAt {K T : ℕ} (A : Policy K T) (t : Fin T) :
    Measurable (A.armAt t) :=
  (A.arm_measurable t).comp (measurable_fst.prodMk ((measurable_prefixOf t).comp measurable_snd))

def Policy.pullCount {K T : ℕ} (A : Policy K T) (i : Fin K) (ω : A.Ω₀ × (Fin T → ℝ)) : ℕ :=
  (Finset.univ.filter (fun t : Fin T => A.armAt t ω = i)).card

def Policy.rewardSum {K T : ℕ} (A : Policy K T) (i : Fin K) (ω : A.Ω₀ × (Fin T → ℝ)) : ℝ :=
  ∑ t : Fin T, if A.armAt t ω = i then ω.2 t else 0

def Policy.drift {K T : ℕ} (A : Policy K T) (μ : Fin K → ℝ) : PredictableDrift A.Ω₀ T where
  val t ω' := μ (A.arm t ω')
  meas t := (measurable_of_countable μ).comp (A.arm_measurable t)

def Policy.law {K T : ℕ} (A : Policy K T) (μ : Fin K → ℝ) : Measure (A.Ω₀ × (Fin T → ℝ)) :=
  seqGaussianLaw A.ν₀ (A.drift μ)

instance Policy.isProbabilityMeasure_law {K T : ℕ} (A : Policy K T) (μ : Fin K → ℝ) :
    IsProbabilityMeasure (A.law μ) :=
  isProbabilityMeasure_seqGaussianLaw A.ν₀ (A.drift μ)

def Policy.errorEvent {K T : ℕ} (A : Policy K T) (μ : Fin K → ℝ) : Set (A.Ω₀ × (Fin T → ℝ)) :=
  {ω | A.recommend ω ≠ trueSign μ}

lemma Policy.measurableSet_errorEvent {K T : ℕ} (A : Policy K T) (μ : Fin K → ℝ) :
    MeasurableSet (A.errorEvent μ) :=
  A.recommend_measurable (MeasurableSet.compl (measurableSet_singleton (trueSign μ)))

def Policy.errorProb {K T : ℕ} (A : Policy K T) (μ : Fin K → ℝ) : ℝ :=
  (A.law μ (A.errorEvent μ)).toReal

lemma Policy.errorProb_nonneg {K T : ℕ} (A : Policy K T) (μ : Fin K → ℝ) :
    0 ≤ A.errorProb μ :=
  ENNReal.toReal_nonneg

lemma Policy.errorProb_le_one {K T : ℕ} (A : Policy K T) (μ : Fin K → ℝ) :
    A.errorProb μ ≤ 1 := by
  unfold Policy.errorProb
  calc (A.law μ (A.errorEvent μ)).toReal
      ≤ (A.law μ Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    _ = 1 := by simp

def Consistent {K : ℕ} (A : PolicyFamily K) : Prop :=
  ∀ μ : Fin K → ℝ, Admissible μ →
    Tendsto (fun T : ℕ => if hT : K ≤ T then (A T hT).errorProb μ else 0) atTop (nhds 0)

def negLog (p : ℝ) : ℝ≥0∞ :=
  if p ≤ 0 then ⊤ else ENNReal.ofReal (Real.log (1 / p))

def exponent {K : ℕ} (A : PolicyFamily K) (μ : Fin K → ℝ) : ℝ≥0∞ :=
  Filter.liminf
    (fun T : ℕ => if hT : K ≤ T then negLog ((A T hT).errorProb μ) / (T : ℝ≥0∞) else 0)
    atTop

def supConsistentExponent.{u} (K : ℕ) (μ : Fin K → ℝ) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ A : PolicyFamily.{u} K, Consistent A ∧ r = exponent A μ}

-- Section 5: Finite K-Stream Coupling (Lemma 2.2)

def streamProdMeasure {K T : ℕ} (μ : Fin K → ℝ) : Measure (Fin K → Fin T → ℝ) :=
  Measure.pi (fun i : Fin K => Measure.pi (fun _ : Fin T => gaussianReal (μ i) 1))

instance isProbabilityMeasure_streamProdMeasure {K T : ℕ} (μ : Fin K → ℝ) :
    IsProbabilityMeasure (streamProdMeasure (T := T) μ) := by
  unfold streamProdMeasure
  infer_instance

def streamMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀] {K T : ℕ}
    (ν₀ : Measure Ω₀) (μ : Fin K → ℝ) : Measure (Ω₀ × (Fin K → Fin T → ℝ)) :=
  ν₀.prod (streamProdMeasure (T := T) μ)

instance isProbabilityMeasure_streamMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀] {K T : ℕ}
    (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀] (μ : Fin K → ℝ) :
    IsProbabilityMeasure (streamMeasure (T := T) ν₀ μ) := by
  unfold streamMeasure
  infer_instance

def runStreamsPrefix {K T : ℕ} (A : Policy K T) (u : A.Ω₀) (X : Fin K → Fin T → ℝ) :
    ∀ (k : ℕ), k ≤ T → (Fin k → ℝ)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
      let prev := runStreamsPrefix A u X k (Nat.le_of_succ_le hk)
      let tk : Fin T := ⟨k, hk⟩
      let arm_k := A.arm tk (u, prev)
      let cnt_k : ℕ := (Finset.univ.filter (fun s : Fin k =>
        A.arm ⟨s.1, lt_trans s.2 hk⟩ (u, prefixOf s prev) = arm_k)).card
      have hcnt : cnt_k < T := by
        have hle : cnt_k ≤ k := by
          simpa using Finset.card_filter_le (Finset.univ : Finset (Fin k))
            (fun s : Fin k => A.arm ⟨s.1, lt_trans s.2 hk⟩ (u, prefixOf s prev) = arm_k)
        exact lt_of_le_of_lt hle hk
      Fin.snoc (α := fun _ => ℝ) prev (X arm_k ⟨cnt_k, hcnt⟩)

def runStreams {K T : ℕ} (A : Policy K T)
    (p : A.Ω₀ × (Fin K → Fin T → ℝ)) : A.Ω₀ × (Fin T → ℝ) :=
  (p.1, runStreamsPrefix A p.1 p.2 T le_rfl)

def Policy.streamErrorProb {K T : ℕ} (A : Policy K T) (μ : Fin K → ℝ) : ℝ :=
  (streamMeasure A.ν₀ μ {p | A.recommend (runStreams A p) ≠ trueSign μ}).toReal

lemma runStreamsPrefix_castSucc {K T : ℕ} (A : Policy K T) (u : A.Ω₀) (X : Fin K → Fin T → ℝ)
    (k : ℕ) (hk : k + 1 ≤ T) (s : Fin k) :
    runStreamsPrefix A u X (k + 1) hk (Fin.castSucc s) =
      runStreamsPrefix A u X k (Nat.le_of_succ_le hk) s :=
  Fin.snoc_castSucc (α := fun _ => ℝ) _ _ s

lemma runStreamsPrefix_last {K T : ℕ} (A : Policy K T) (u : A.Ω₀) (X : Fin K → Fin T → ℝ)
    (k : ℕ) (hk : k + 1 ≤ T) :
    let prev := runStreamsPrefix A u X k (Nat.le_of_succ_le hk)
    let tk : Fin T := ⟨k, hk⟩
    let arm_k := A.arm tk (u, prev)
    let cnt_k : ℕ := (Finset.univ.filter (fun s : Fin k =>
      A.arm ⟨s.1, lt_trans s.2 hk⟩ (u, prefixOf s prev) = arm_k)).card
    runStreamsPrefix A u X (k + 1) hk (Fin.last k) =
      X arm_k ⟨cnt_k, lt_of_le_of_lt (by
        simpa using Finset.card_le_univ (Finset.univ.filter (fun s : Fin k =>
          A.arm ⟨s.1, lt_trans s.2 hk⟩ (u, prefixOf s prev) = arm_k))) hk⟩ :=
  Fin.snoc_last (α := fun _ => ℝ) _ _

lemma prefixProj_runStreamsPrefix {K T : ℕ} (A : Policy K T) (u : A.Ω₀) (X : Fin K → Fin T → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ T) (m : ℕ) (hm : m ≤ k),
      prefixProj m hm (runStreamsPrefix A u X k hk) =
        runStreamsPrefix A u X m (le_trans hm hk) := by
  intro k
  induction k with
  | zero =>
    intro hk m hm
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    funext i; exact Fin.elim0 i
  | succ k ih =>
    intro hk m hm
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · funext i; rfl
    · have hmle : m ≤ k := Nat.lt_succ_iff.mp hlt
      funext s
      have h1 : prefixProj m hm (runStreamsPrefix A u X (k + 1) hk) s =
          runStreamsPrefix A u X k (Nat.le_of_succ_le hk) ⟨s.1, lt_of_lt_of_le s.2 hmle⟩ :=
        runStreamsPrefix_castSucc A u X k hk ⟨s.1, lt_of_lt_of_le s.2 hmle⟩
      rw [h1]
      exact congrFun (ih (Nat.le_of_succ_le hk) m hmle) s

lemma prefixOf_runStreams {K T : ℕ} (A : Policy K T) (u : A.Ω₀) (X : Fin K → Fin T → ℝ)
    (t : Fin T) :
    prefixOf t (runStreams A (u, X)).2 = runStreamsPrefix A u X t.1 (Nat.le_of_lt t.2) :=
  prefixProj_runStreamsPrefix A u X T le_rfl t.1 (Nat.le_of_lt t.2)

lemma runStreams_apply_t {K T : ℕ} (A : Policy K T) (u : A.Ω₀) (X : Fin K → Fin T → ℝ)
    (t : Fin T) :
    let ω := runStreams A (u, X)
    let arm_t := A.armAt t ω
    let cnt_t : ℕ := (Finset.univ.filter (fun s : Fin T => s.1 < t.1 ∧ A.armAt s ω = arm_t)).card
    have hcnt : cnt_t < T := by
      have hsub : Finset.univ.filter (fun s : Fin T => s.1 < t.1 ∧ A.armAt s ω = arm_t) ⊆
          Finset.univ.erase t := by
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact Finset.mem_erase.mpr ⟨Fin.ne_of_lt hs.1, Finset.mem_univ s⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin] at hle
      have hT : 0 < T := Nat.pos_of_ne_zero (by intro h0; exact Fin.elim0 (h0 ▸ t))
      exact Nat.lt_of_le_of_lt hle (Nat.sub_lt hT Nat.one_pos)
    ω.2 t = X arm_t ⟨cnt_t, hcnt⟩ := by
  intro ω arm_t cnt_t hcnt
  have h1 : ω.2 t = runStreamsPrefix A u X (t.1 + 1) (Nat.succ_le_of_lt t.2) (Fin.last t.1) := by
    have hp := congrFun (prefixProj_runStreamsPrefix A u X T le_rfl (t.1 + 1) (Nat.succ_le_of_lt t.2))
      (Fin.last t.1)
    exact hp
  rw [h1, runStreamsPrefix_last]
  have harm_eq : A.arm ⟨t.1, Nat.succ_le_of_lt t.2⟩
      (u, runStreamsPrefix A u X t.1 (Nat.le_of_lt t.2)) = arm_t := by
    unfold arm_t Policy.armAt ω
    rw [prefixOf_runStreams]
    rfl
  have hcard_eq : (Finset.univ.filter (fun s : Fin t.1 =>
      A.arm ⟨s.1, lt_trans s.2 (Nat.succ_le_of_lt t.2)⟩
        (u, prefixOf s (runStreamsPrefix A u X t.1 (Nat.le_of_lt t.2))) =
      A.arm ⟨t.1, Nat.succ_le_of_lt t.2⟩
        (u, runStreamsPrefix A u X t.1 (Nat.le_of_lt t.2)))).card = cnt_t := by
    refine Finset.card_bij (fun (s : Fin t.1) _ => (⟨s.1, lt_trans s.2 t.2⟩ : Fin T)) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      refine ⟨s.2, ?_⟩
      unfold Policy.armAt ω
      rw [prefixOf_runStreams]
      have hpref : prefixOf s (runStreamsPrefix A u X t.1 (Nat.le_of_lt t.2)) =
          runStreamsPrefix A u X s.1 (Nat.le_of_lt (lt_trans s.2 t.2)) :=
        prefixProj_runStreamsPrefix A u X t.1 (Nat.le_of_lt t.2) s.1 (Nat.le_of_lt s.2)
      rw [← hpref]
      simpa [harm_eq] using hs
    · intro s₁ _ s₂ _ h
      exact Fin.ext (congrArg (Fin.val (n := T)) h)
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨⟨s.1, hs.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hpref : prefixOf (⟨s.1, hs.1⟩ : Fin t.1) (runStreamsPrefix A u X t.1 (Nat.le_of_lt t.2)) =
          runStreamsPrefix A u X s.1 (Nat.le_of_lt s.2) :=
        prefixProj_runStreamsPrefix A u X t.1 (Nat.le_of_lt t.2) s.1 (Nat.le_of_lt hs.1)
      rw [hpref, harm_eq]
      have h2 := hs.2
      unfold Policy.armAt ω at h2
      rwa [prefixOf_runStreams] at h2
  congr 1
  · exact Fin.ext hcard_eq

lemma measurable_runStreamsPrefix {K T : ℕ} (A : Policy K T) :
    ∀ (k : ℕ) (hk : k ≤ T),
      Measurable (fun p : A.Ω₀ × (Fin K → Fin T → ℝ) => runStreamsPrefix A p.1 p.2 k hk) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine measurable_pi_lambda _ (fun i => Fin.elim0 i)
  | succ k ih =>
    intro hk
    have hprev := ih (Nat.le_of_succ_le hk)
    let tk : Fin T := ⟨k, hk⟩
    let arm_fn : A.Ω₀ × (Fin K → Fin T → ℝ) → Fin K :=
      fun p => A.arm tk (p.1, runStreamsPrefix A p.1 p.2 k (Nat.le_of_succ_le hk))
    have harm_meas : Measurable arm_fn :=
      (A.arm_measurable tk).comp (measurable_fst.prodMk hprev)
    let cnt_fn : A.Ω₀ × (Fin K → Fin T → ℝ) → Fin T := fun p =>
      ⟨(Finset.univ.filter (fun s : Fin k =>
        A.arm ⟨s.1, lt_trans s.2 hk⟩
          (p.1, prefixOf s (runStreamsPrefix A p.1 p.2 k (Nat.le_of_succ_le hk))) =
        arm_fn p)).card,
        lt_of_le_of_lt (by
          simpa using Finset.card_le_univ (Finset.univ.filter (fun s : Fin k =>
            A.arm ⟨s.1, lt_trans s.2 hk⟩
              (p.1, prefixOf s (runStreamsPrefix A p.1 p.2 k (Nat.le_of_succ_le hk))) =
            arm_fn p))) hk⟩
    have hcnt_val_meas : Measurable (fun p : A.Ω₀ × (Fin K → Fin T → ℝ) => (cnt_fn p).1) := by
      have hsum : (fun p : A.Ω₀ × (Fin K → Fin T → ℝ) => (cnt_fn p).1) =
          fun p => ∑ s : Fin k, if A.arm ⟨s.1, lt_trans s.2 hk⟩
            (p.1, prefixOf s (runStreamsPrefix A p.1 p.2 k (Nat.le_of_succ_le hk))) =
            arm_fn p then (1 : ℕ) else 0 := by
        funext p
        simp [cnt_fn, Finset.sum_boole]
      rw [hsum]
      refine Finset.measurable_sum Finset.univ (fun s _ => ?_)
      have hs_arm : Measurable (fun p : A.Ω₀ × (Fin K → Fin T → ℝ) =>
          A.arm ⟨s.1, lt_trans s.2 hk⟩
            (p.1, prefixOf s (runStreamsPrefix A p.1 p.2 k (Nat.le_of_succ_le hk)))) :=
        (A.arm_measurable ⟨s.1, lt_trans s.2 hk⟩).comp
          (measurable_fst.prodMk ((measurable_prefixOf s).comp hprev))
      have heq_set : MeasurableSet {p : A.Ω₀ × (Fin K → Fin T → ℝ) |
          A.arm ⟨s.1, lt_trans s.2 hk⟩
            (p.1, prefixOf s (runStreamsPrefix A p.1 p.2 k (Nat.le_of_succ_le hk))) =
          arm_fn p} := by
        have hU : {p : A.Ω₀ × (Fin K → Fin T → ℝ) |
            A.arm ⟨s.1, lt_trans s.2 hk⟩
              (p.1, prefixOf s (runStreamsPrefix A p.1 p.2 k (Nat.le_of_succ_le hk))) =
            arm_fn p} = ⋃ i : Fin K, ({p | A.arm ⟨s.1, lt_trans s.2 hk⟩
              (p.1, prefixOf s (runStreamsPrefix A p.1 p.2 k (Nat.le_of_succ_le hk))) = i} ∩
              {p | arm_fn p = i}) := by
          ext p
          simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
          exact ⟨fun h => ⟨arm_fn p, h, rfl⟩, fun ⟨_, h1, h2⟩ => h1.trans h2.symm⟩
        rw [hU]
        exact MeasurableSet.iUnion (fun i =>
          (hs_arm (measurableSet_singleton i)).inter (harm_meas (measurableSet_singleton i)))
      exact measurable_const.ite heq_set measurable_const
    have hcnt_meas : Measurable cnt_fn := by
      intro s _
      have hpre : cnt_fn ⁻¹' s = (fun p => (cnt_fn p).1) ⁻¹' (Fin.val '' s) := by
        ext p
        simp only [Set.mem_preimage, Set.mem_image, Fin.val_inj, exists_eq_right]
      rw [hpre]
      exact hcnt_val_meas (Set.to_countable _).measurableSet
    have hlast_meas : Measurable (fun p : A.Ω₀ × (Fin K → Fin T → ℝ) =>
        p.2 (arm_fn p) (cnt_fn p)) := by
      have hsum : (fun p : A.Ω₀ × (Fin K → Fin T → ℝ) => p.2 (arm_fn p) (cnt_fn p)) =
          fun p => ∑ i : Fin K, ∑ m : Fin T,
            if arm_fn p = i ∧ cnt_fn p = m then p.2 i m else 0 := by
        funext p
        rw [Finset.sum_eq_single (arm_fn p)]
        · rw [Finset.sum_eq_single (cnt_fn p)]
          · simp
          · intro m _ hm; simp [hm.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro i _ hi
          refine Finset.sum_eq_zero (fun m _ => ?_)
          simp [hi.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum]
      refine Finset.measurable_sum Finset.univ (fun i _ => ?_)
      refine Finset.measurable_sum Finset.univ (fun m _ => ?_)
      have hcond : MeasurableSet {p : A.Ω₀ × (Fin K → Fin T → ℝ) | arm_fn p = i ∧ cnt_fn p = m} :=
        (harm_meas (measurableSet_singleton i)).inter (hcnt_meas (measurableSet_singleton m))
      have hcoord : Measurable (fun p : A.Ω₀ × (Fin K → Fin T → ℝ) => p.2 i m) :=
        (measurable_pi_apply m).comp ((measurable_pi_apply i).comp measurable_snd)
      exact hcoord.ite hcond measurable_const
    refine measurable_pi_lambda _ (fun j => ?_)
    refine Fin.lastCases ?_ ?_ j
    · have h : (fun p : A.Ω₀ × (Fin K → Fin T → ℝ) =>
          runStreamsPrefix A p.1 p.2 (k + 1) hk (Fin.last k)) =
          fun p => p.2 (arm_fn p) (cnt_fn p) := by
        funext p; exact runStreamsPrefix_last A p.1 p.2 k hk
      rw [h]
      exact hlast_meas
    · intro s
      have h : (fun p : A.Ω₀ × (Fin K → Fin T → ℝ) =>
          runStreamsPrefix A p.1 p.2 (k + 1) hk (Fin.castSucc s)) =
          fun p => runStreamsPrefix A p.1 p.2 k (Nat.le_of_succ_le hk) s := by
        funext p; exact runStreamsPrefix_castSucc A p.1 p.2 k hk s
      rw [h]
      exact (measurable_pi_apply s).comp hprev

lemma measurable_runStreams {K T : ℕ} (A : Policy K T) :
    Measurable (runStreams A) :=
  measurable_fst.prodMk (measurable_runStreamsPrefix A T le_rfl)

-- Deterministic arm-sequence indexing and coordinate extraction
def pullIndexBefore {K T : ℕ} (armSeq : Fin T → Fin K) (t : Fin T) : Fin T :=
  ⟨(Finset.univ.filter (fun s : Fin T => s.1 < t.1 ∧ armSeq s = armSeq t)).card, by
    have hsub : Finset.univ.filter (fun s : Fin T => s.1 < t.1 ∧ armSeq s = armSeq t) ⊆
        Finset.univ.erase t := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact Finset.mem_erase.mpr ⟨Fin.ne_of_lt hs.1, Finset.mem_univ s⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin] at hle
    have hT : 0 < T := Nat.pos_of_ne_zero (by intro h0; exact Fin.elim0 (h0 ▸ t))
    exact Nat.lt_of_le_of_lt hle (Nat.sub_lt hT Nat.one_pos)⟩

def idxMap {K T : ℕ} (armSeq : Fin T → Fin K) (t : Fin T) : Fin K × Fin T :=
  (armSeq t, pullIndexBefore armSeq t)

lemma idxMap_injective {K T : ℕ} (armSeq : Fin T → Fin K) :
    Function.Injective (idxMap armSeq) := by
  intro t₁ t₂ h
  have harm : armSeq t₁ = armSeq t₂ := congrArg Prod.fst h
  have hidx : (pullIndexBefore armSeq t₁).1 = (pullIndexBefore armSeq t₂).1 :=
    congrArg (fun p => p.2.1) h
  dsimp only [pullIndexBefore] at hidx
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hssub : Finset.univ.filter (fun s : Fin T => s.1 < t₁.1 ∧ armSeq s = armSeq t₁) ⊂
        Finset.univ.filter (fun s : Fin T => s.1 < t₂.1 ∧ armSeq s = armSeq t₂) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨t₁, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, harm⟩
        · simp
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact ⟨lt_trans hs.1 hlt, hs.2.trans harm⟩
    have hlt_card := Finset.card_lt_card hssub
    omega
  · have hssub : Finset.univ.filter (fun s : Fin T => s.1 < t₂.1 ∧ armSeq s = armSeq t₂) ⊂
        Finset.univ.filter (fun s : Fin T => s.1 < t₁.1 ∧ armSeq s = armSeq t₁) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨t₂, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, harm.symm⟩
        · simp
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact ⟨lt_trans hs.1 hgt, hs.2.trans harm.symm⟩
    have hlt_card := Finset.card_lt_card hssub
    omega

def extractSeq {K T : ℕ} (armSeq : Fin T → Fin K) (X : Fin K → Fin T → ℝ) : Fin T → ℝ :=
  fun t => X (armSeq t) (pullIndexBefore armSeq t)

lemma measurable_extractSeq {K T : ℕ} (armSeq : Fin T → Fin K) :
    Measurable (extractSeq armSeq) :=
  measurable_pi_lambda _ (fun t =>
    (measurable_pi_apply (pullIndexBefore armSeq t)).comp (measurable_pi_apply (armSeq t)))

def armCell {K T : ℕ} (A : Policy K T) (armSeq : Fin T → Fin K) : Set (A.Ω₀ × (Fin T → ℝ)) :=
  {ω | ∀ t : Fin T, A.armAt t ω = armSeq t}

lemma measurableSet_armCell {K T : ℕ} (A : Policy K T) (armSeq : Fin T → Fin K) :
    MeasurableSet (armCell A armSeq) := by
  have heq : armCell A armSeq = ⋂ t : Fin T, {ω | A.armAt t ω = armSeq t} := by
    ext ω; simp [armCell]
  rw [heq]
  exact MeasurableSet.iInter (fun t => (A.measurable_armAt t) (measurableSet_singleton (armSeq t)))

-- Forward and backward coupling on each arm-sequence cell A_i
lemma runStreams_mem_armCell_iff {K T : ℕ} (A : Policy K T) (armSeq : Fin T → Fin K)
    (u : A.Ω₀) (X : Fin K → Fin T → ℝ) :
    (runStreams A (u, X) ∈ armCell A armSeq ↔ (u, extractSeq armSeq X) ∈ armCell A armSeq) ∧
    (runStreams A (u, X) ∈ armCell A armSeq → runStreams A (u, X) = (u, extractSeq armSeq X)) := by
  have hfwd : runStreams A (u, X) ∈ armCell A armSeq →
      runStreams A (u, X) = (u, extractSeq armSeq X) := by
    intro hmem
    ext
    · rfl
    · rename_i t
      have ht := runStreams_apply_t A u X t
      dsimp only at ht
      rw [ht]
      have harm : A.armAt t (runStreams A (u, X)) = armSeq t := hmem t
      have hcnt : (Finset.univ.filter (fun s : Fin T =>
          s.1 < t.1 ∧ A.armAt s (runStreams A (u, X)) = armSeq t)).card =
          (pullIndexBefore armSeq t).1 := by
        dsimp only [pullIndexBefore]
        apply congrArg Finset.card
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem s]
      change X (A.armAt t (runStreams A (u, X))) _ = X (armSeq t) (pullIndexBefore armSeq t)
      rw [harm]
      congr 1
      exact Fin.ext hcnt
  have hbwd : (u, extractSeq armSeq X) ∈ armCell A armSeq →
      runStreams A (u, X) = (u, extractSeq armSeq X) := by
    intro hmem
    have hstep : ∀ (n : ℕ) (hn : n ≤ T),
        ∀ t : Fin T, t.1 < n → (runStreams A (u, X)).2 t = extractSeq armSeq X t := by
      intro n
      induction n with
      | zero => intro _ t ht; omega
      | succ n ih =>
        intro hn t ht
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | heq
        · exact ih (Nat.le_of_succ_le hn) t hlt
        · have hpref : prefixOf t (runStreams A (u, X)).2 = prefixOf t (extractSeq armSeq X) := by
            funext s
            exact ih (Nat.le_of_succ_le hn) ⟨s.1, lt_trans s.2 t.2⟩ (lt_of_lt_of_le s.2 (le_of_eq heq))
          have harm_t : A.armAt t (runStreams A (u, X)) = armSeq t := by
            unfold Policy.armAt
            change A.arm t (u, prefixOf t (runStreams A (u, X)).2) = armSeq t
            rw [hpref]
            exact hmem t
          have harm_prev : ∀ s : Fin T, s.1 < t.1 → A.armAt s (runStreams A (u, X)) = armSeq s := by
            intro s hs
            have hspref : prefixOf s (runStreams A (u, X)).2 = prefixOf s (extractSeq armSeq X) := by
              funext r
              exact ih (Nat.le_of_succ_le hn) ⟨r.1, lt_trans r.2 s.2⟩
                (lt_of_lt_of_le (lt_trans r.2 hs) (le_of_eq heq))
            unfold Policy.armAt
            change A.arm s (u, prefixOf s (runStreams A (u, X)).2) = armSeq s
            rw [hspref]
            exact hmem s
          have happly := runStreams_apply_t A u X t
          dsimp only at happly
          rw [happly]
          have hcnt : (Finset.univ.filter (fun s : Fin T =>
              s.1 < t.1 ∧ A.armAt s (runStreams A (u, X)) = armSeq t)).card =
              (pullIndexBefore armSeq t).1 := by
            dsimp only [pullIndexBefore]
            apply congrArg Finset.card
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro ⟨hs1, hs2⟩
              exact ⟨hs1, by rw [← harm_prev s hs1, hs2]⟩
            · intro ⟨hs1, hs2⟩
              exact ⟨hs1, by rw [harm_prev s hs1, hs2]⟩
          change X (A.armAt t (runStreams A (u, X))) _ = X (armSeq t) (pullIndexBefore armSeq t)
          rw [harm_t]
          congr 1
          exact Fin.ext hcnt
    ext
    · rfl
    · rename_i t
      exact hstep T le_rfl t t.2
  refine ⟨⟨fun h => by rw [← hfwd h]; exact h, fun h => by rw [hbwd h]; exact h⟩, hfwd⟩

-- Pushforward of streamProdMeasure under extractSeq armSeq
lemma streamProdMeasure_map_extractSeq {K T : ℕ} (μ : Fin K → ℝ) (armSeq : Fin T → Fin K) :
    (streamProdMeasure (T := T) μ).map (extractSeq armSeq) =
      Measure.pi (fun t : Fin T => gaussianReal (μ (armSeq t)) 1) := by
  classical
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply (measurable_extractSeq armSeq) (MeasurableSet.univ_pi hs)]
  let box : Fin K → Fin T → Set ℝ := fun i m =>
    if h : ∃ t : Fin T, idxMap armSeq t = (i, m) then s (Classical.choose h) else Set.univ
  have hbox_meas : ∀ i m, MeasurableSet (box i m) := by
    intro i m
    unfold box
    split_ifs
    · exact hs _
    · exact MeasurableSet.univ
  have hpre : extractSeq armSeq ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : Fin K => Set.univ.pi (fun m : Fin T => box i m)) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro hX i m
      unfold box
      split_ifs with h
      · have hspec := Classical.choose_spec h
        have hi : armSeq (Classical.choose h) = i := congrArg Prod.fst hspec
        have hm : pullIndexBefore armSeq (Classical.choose h) = m := congrArg Prod.snd hspec
        simpa [extractSeq, hi, hm] using hX (Classical.choose h)
      · trivial
    · intro hX t
      have ht := hX (armSeq t) (pullIndexBefore armSeq t)
      have hex : ∃ t' : Fin T, idxMap armSeq t' = (armSeq t, pullIndexBefore armSeq t) := ⟨t, rfl⟩
      have hch : Classical.choose hex = t := idxMap_injective armSeq (Classical.choose_spec hex)
      simpa [box, hex, hch, extractSeq] using ht
  rw [hpre]
  unfold streamProdMeasure
  rw [Measure.pi_pi]
  have hinner : ∀ i : Fin K,
      (Measure.pi (fun _ : Fin T => gaussianReal (μ i) 1)) (Set.univ.pi (fun m : Fin T => box i m)) =
      ∏ m : Fin T, gaussianReal (μ i) 1 (box i m) := fun i => Measure.pi_pi _ _
  simp_rw [hinner]
  rw [← Fintype.prod_prod_type']
  have hsub : Finset.univ.image (idxMap armSeq) ⊆ (Finset.univ : Finset (Fin K × Fin T)) :=
    Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_image (fun a _ b _ hab => idxMap_injective armSeq hab)]
    refine Finset.prod_congr rfl (fun t _ => ?_)
    have hex : ∃ t' : Fin T, idxMap armSeq t' = (armSeq t, pullIndexBefore armSeq t) := ⟨t, rfl⟩
    have hch : Classical.choose hex = t := idxMap_injective armSeq (Classical.choose_spec hex)
    change gaussianReal (μ (armSeq t)) 1 (box (armSeq t) (pullIndexBefore armSeq t)) = _
    simp [box, hex, hch]
  · intro p _ hp
    have hnot : ¬ ∃ t : Fin T, idxMap armSeq t = p := by
      rintro ⟨t, rfl⟩
      exact hp (Finset.mem_image_of_mem _ (Finset.mem_univ t))
    simp [box, hnot]

-- Constant (deterministic) drift corresponds to product of Gaussian measures
def constDrift (Ω₀ : Type*) [MeasurableSpace Ω₀] {T : ℕ} (c : Fin T → ℝ) :
    PredictableDrift Ω₀ T where
  val t _ := c t
  meas _ := measurable_const

lemma seqGaussianLaw_constDrift_eq_prod {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀] :
    ∀ (T : ℕ) (c : Fin T → ℝ),
      seqGaussianLaw ν₀ (constDrift Ω₀ c) =
        ν₀.prod (Measure.pi (fun t : Fin T => gaussianReal (c t) 1)) := by
  intro T
  induction T with
  | zero =>
    intro c
    ext s hs
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
    unfold seqGaussianLaw
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_seqDensity _) (measurable_one.indicator hs)]
    unfold baseMeasure seqDensity
    have hpi_eq : Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) =
        Measure.pi (fun t : Fin 0 => gaussianReal (c t) 1) := by
      refine Measure.pi_eq (fun t _ => ?_)
      have h1 : Set.univ.pi t = Set.univ := by ext x; simp
      rw [h1, Measure.pi_univ]
      simp
    rw [hpi_eq]
    refine lintegral_congr (fun ω => ?_)
    simp
  | succ T ih =>
    intro c
    have hmp : MeasurePreserving (splitLastEquiv Ω₀ T)
        (ν₀.prod (Measure.pi (fun t : Fin (T + 1) => gaussianReal (c t) 1)))
        ((ν₀.prod (Measure.pi (fun t : Fin T => gaussianReal (c (Fin.castSucc t)) 1))).prod
          (gaussianReal (c (Fin.last T)) 1)) := by
      let e : (Ω₀ × (Fin (T + 1) → ℝ)) ≃ᵐ (Ω₀ × (Fin T → ℝ)) × ℝ :=
        ((MeasurableEquiv.refl Ω₀).prodCongr
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) => ℝ) (Fin.last T)).trans
            MeasurableEquiv.prodComm)).trans
          MeasurableEquiv.prodAssoc.symm
      have h1 := measurePreserving_piFinSuccAbove
        (fun t : Fin (T + 1) => gaussianReal (c t) 1) (Fin.last T)
      have h2 := Measure.measurePreserving_swap.comp h1
      have h3 := (MeasurePreserving.id ν₀).prod h2
      have h4 := measurePreserving_prodAssoc_symm ν₀
        (Measure.pi (fun j : Fin T => gaussianReal (c ((Fin.last T).succAbove j)) 1))
        (gaussianReal (c (Fin.last T)) 1)
      have hmp_e := h4.comp h3
      have hsucc_eq : (fun j : Fin T => gaussianReal (c ((Fin.last T).succAbove j)) 1) =
          (fun j : Fin T => gaussianReal (c (Fin.castSucc j)) 1) := by
        funext j; simp [Fin.succAbove_last]
      rw [hsucc_eq] at hmp_e
      have heq : (splitLastEquiv Ω₀ T : Ω₀ × (Fin (T + 1) → ℝ) → (Ω₀ × (Fin T → ℝ)) × ℝ) = e := by
        funext ω
        change ((ω.1, prefixProj T (Nat.le_succ T) ω.2), ω.2 (Fin.last T)) =
          ((ω.1, fun j : Fin T => ω.2 ((Fin.last T).succAbove j)), ω.2 (Fin.last T))
        ext
        · rfl
        · rename_i j; simp only [prefixProj, Fin.succAbove_last]; rfl
        · rfl
      rw [heq]
      exact hmp_e
    ext s hs
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
      seqGaussianLaw_succ_lintegral ν₀ (constDrift Ω₀ c) (measurable_one.indicator hs)]
    have hinit : (constDrift Ω₀ c).init = constDrift Ω₀ (fun t => c (Fin.castSucc t)) := rfl
    rw [hinit, ih (fun t => c (Fin.castSucc t)),
      ← hmp.symm.lintegral_comp (measurable_one.indicator hs),
      lintegral_prod (fun p => s.indicator 1 ((splitLastEquiv Ω₀ T).symm p))
        ((measurable_one.indicator hs).comp (splitLastEquiv Ω₀ T).symm.measurable).aemeasurable]
    rfl

-- Lemma 2.2: Exact equivalence between K independent Gaussian reward streams and sequential law
theorem runStreams_map_eq_policyLaw {K T : ℕ} (A : Policy K T) (μ : Fin K → ℝ) :
    (streamMeasure A.ν₀ μ).map (runStreams A) = A.law μ := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_runStreams A) hs]
  have hpart : ∀ E : Set (A.Ω₀ × (Fin T → ℝ)),
      E = ⋃ armSeq : Fin T → Fin K, (E ∩ armCell A armSeq) := by
    intro E
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, armCell, Set.mem_setOf_eq]
    exact ⟨fun hE => ⟨fun t => A.armAt t ω, hE, fun _ => rfl⟩, fun ⟨_, hE, _⟩ => hE⟩
  have hdisj : Pairwise (fun i₁ i₂ : Fin T → Fin K =>
      Disjoint (s ∩ armCell A i₁) (s ∩ armCell A i₂)) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    apply hne
    funext t
    rw [← h1.2 t, h2.2 t]
  have hpre_disj : Pairwise (fun i₁ i₂ : Fin T → Fin K =>
      Disjoint (runStreams A ⁻¹' (s ∩ armCell A i₁)) (runStreams A ⁻¹' (s ∩ armCell A i₂))) :=
    fun _ _ hne => (hdisj hne).preimage (runStreams A)
  conv_lhs => rw [hpart s, Set.preimage_iUnion]
  rw [measure_iUnion hpre_disj (fun i => (measurable_runStreams A) (hs.inter (measurableSet_armCell A i)))]
  conv_rhs => rw [hpart s]
  rw [measure_iUnion hdisj (fun i => hs.inter (measurableSet_armCell A i))]
  refine tsum_congr (fun armSeq => ?_)
  have hpre_eq : runStreams A ⁻¹' (s ∩ armCell A armSeq) =
      (Prod.map id (extractSeq armSeq)) ⁻¹' (s ∩ armCell A armSeq) := by
    ext ⟨u, X⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, Prod.map_apply, id_eq]
    have hiff := runStreams_mem_armCell_iff A armSeq u X
    constructor
    · intro ⟨hs_mem, hcell⟩
      have heq := hiff.2 hcell
      rw [heq] at hs_mem hcell
      exact ⟨hs_mem, hcell⟩
    · intro ⟨hs_mem, hcell⟩
      have hcell' : runStreams A (u, X) ∈ armCell A armSeq := hiff.1.mpr hcell
      have heq := hiff.2 hcell'
      rw [heq]
      exact ⟨hs_mem, hcell⟩
  rw [hpre_eq]
  have hmp_prod : MeasurePreserving (Prod.map id (extractSeq armSeq))
      (streamMeasure A.ν₀ μ)
      (A.ν₀.prod (Measure.pi (fun t : Fin T => gaussianReal (μ (armSeq t)) 1))) := by
    refine (MeasurePreserving.id A.ν₀).prod ⟨measurable_extractSeq armSeq, ?_⟩
    exact streamProdMeasure_map_extractSeq μ armSeq
  have hsm_meas : MeasurableSet (s ∩ armCell A armSeq) := hs.inter (measurableSet_armCell A armSeq)
  rw [← Measure.map_apply (measurable_id.prodMap (measurable_extractSeq armSeq)) hsm_meas,
    hmp_prod.map_eq, ← seqGaussianLaw_constDrift_eq_prod A.ν₀ T (fun t => μ (armSeq t))]
  unfold Policy.law seqGaussianLaw
  rw [withDensity_apply _ hsm_meas, withDensity_apply _ hsm_meas]
  refine setLIntegral_congr_fun hsm_meas (fun ω hω => ?_)
  unfold seqDensity
  refine Finset.prod_congr rfl (fun t _ => ?_)
  have harm : (A.drift μ).eval t ω = μ (armSeq t) := by
    change μ (A.armAt t ω) = μ (armSeq t)
    rw [hω.2 t]
  rw [harm]
  rfl

theorem streamErrorProb_eq_errorProb {K T : ℕ} (A : Policy K T) (μ : Fin K → ℝ) :
    A.streamErrorProb μ = A.errorProb μ := by
  unfold Policy.streamErrorProb Policy.errorProb
  have hpre : {p | A.recommend (runStreams A p) ≠ trueSign μ} =
      runStreams A ⁻¹' A.errorEvent μ := rfl
  rw [hpre, ← Measure.map_apply (measurable_runStreams A) (A.measurableSet_errorEvent μ),
    runStreams_map_eq_policyLaw]

-- Section 6: Elementary Exponential Jensen Inequality (Lemma 3.2)

theorem exp_jensen_indicator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E)
    {R : Ω → ℝ} (hR_int : Integrable R P)
    (hexp_int : Integrable (E.indicator (fun ω => Real.exp (R ω))) P)
    (hq : 0 < (P E).toReal) :
    (P E).toReal * Real.exp ((∫ ω, E.indicator R ω ∂P) / (P E).toReal) ≤
      ∫ ω, E.indicator (fun ω => Real.exp (R ω)) ω ∂P := by
  set q : ℝ := (P E).toReal
  set r₀ : ℝ := (∫ ω, E.indicator R ω ∂P) / q
  have hrhs_int : Integrable (fun ω => Real.exp r₀ * E.indicator (fun ω => 1 + (R ω - r₀)) ω) P := by
    have h1 : Integrable (fun ω => 1 + (R ω - r₀)) P :=
      (integrable_const 1).add (hR_int.sub (integrable_const r₀))
    exact (h1.indicator hE).const_mul (Real.exp r₀)
  have hpt : ∀ ω, Real.exp r₀ * E.indicator (fun ω => 1 + (R ω - r₀)) ω ≤
      E.indicator (fun ω => Real.exp (R ω)) ω := by
    intro ω
    by_cases hω : ω ∈ E
    · simp only [Set.indicator_of_mem hω]
      have hconv : 1 + (R ω - r₀) ≤ Real.exp (R ω - r₀) := by
        linarith [Real.add_one_le_exp (R ω - r₀)]
      calc Real.exp r₀ * (1 + (R ω - r₀))
          ≤ Real.exp r₀ * Real.exp (R ω - r₀) :=
            mul_le_mul_of_nonneg_left hconv (le_of_lt (Real.exp_pos r₀))
        _ = Real.exp (r₀ + (R ω - r₀)) := (Real.exp_add _ _).symm
        _ = Real.exp (R ω) := by ring_nf
    · simp [Set.indicator_of_notMem hω]
  have hmono := integral_mono hrhs_int hexp_int hpt
  rw [integral_const_mul] at hmono
  have hind_eq : ∫ ω, E.indicator (fun ω => 1 + (R ω - r₀)) ω ∂P = q := by
    have hsplit : E.indicator (fun ω => 1 + (R ω - r₀)) =
        fun ω => E.indicator (fun _ => (1 - r₀ : ℝ)) ω + E.indicator R ω := by
      funext ω
      by_cases hω : ω ∈ E
      · simp [Set.indicator_of_mem hω]; ring
      · simp [Set.indicator_of_notMem hω]
    rw [hsplit, integral_add ((integrable_const _).indicator hE) (hR_int.indicator hE),
      integral_indicator_const _ hE, smul_eq_mul]
    have hq_ne : q ≠ 0 := ne_of_gt hq
    have hmul : q * r₀ = ∫ ω, E.indicator R ω ∂P := mul_div_cancel₀ _ hq_ne
    have hmr : P.real E = q := rfl
    rw [hmr]
    nlinarith
  rw [hind_eq, mul_comm] at hmono
  exact hmono

-- Section 7: Gaussian Chernoff Bounds and Partial-Sum Law (Lemma 3.3)

theorem gaussian_chernoff_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (hZ : P.map Z = gaussianReal 0 v) {u : ℝ} (hu : 0 ≤ u) :
    (P {ω | u ≤ Z ω}).toReal ≤ Real.exp (-u ^ 2 / (2 * (v : ℝ))) := by
  let t : ℝ := u / (v : ℝ)
  have ht : 0 ≤ t := div_nonneg hu (le_of_lt hv)
  have hZ_meas : AEMeasurable Z P := aemeasurable_of_map_neZero (by rw [hZ]; infer_instance)
  have hint : Integrable (fun ω => Real.exp (t * Z ω)) P := by
    have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := v) t
    rw [← hZ] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable hZ_meas).mp h1
  have hmarkov := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := P) (X := Z) u ht hint
  rw [mgf_gaussianReal hZ t, zero_mul, zero_add, ← Real.exp_add] at hmarkov
  have hreal : P.real {ω | u ≤ Z ω} = (P {ω | u ≤ Z ω}).toReal := rfl
  rw [hreal] at hmarkov
  refine hmarkov.trans (le_of_eq (congrArg Real.exp ?_))
  have hv_ne : (v : ℝ) ≠ 0 := ne_of_gt hv
  dsimp only [t]
  field_simp [hv_ne]
  ring

theorem gaussian_chernoff_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (hZ : P.map Z = gaussianReal 0 v) {u : ℝ} (hu : 0 ≤ u) :
    (P {ω | Z ω ≤ -u}).toReal ≤ Real.exp (-u ^ 2 / (2 * (v : ℝ))) := by
  have hZ_meas : AEMeasurable Z P := aemeasurable_of_map_neZero (by rw [hZ]; infer_instance)
  have hneg : P.map (fun ω => -Z ω) = gaussianReal 0 v := by
    change P.map (Neg.neg ∘ Z) = gaussianReal 0 v
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hZ_meas, hZ,
      gaussianReal_map_neg, neg_zero]
  have hset : {ω | Z ω ≤ -u} = {ω | u ≤ -Z ω} := by
    ext ω; simp only [Set.mem_setOf_eq, le_neg]
  rw [hset]
  exact gaussian_chernoff_ge hv hneg hu

theorem gaussian_linear_shift_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (m : ℕ) {a D : ℝ}
    (ha : 0 < a) (hD : 0 < D) (hW : P.map W = gaussianReal ((m : ℝ) * a) (m : ℝ≥0)) :
    (P {ω | W ω < D}).toReal ≤ Real.exp (-(1 / 2 : ℝ) * (m : ℝ) * a ^ 2 + D * a) := by
  by_cases hle : (m : ℝ) * a ≤ D
  · have hexp_ge : 1 ≤ Real.exp (-(1 / 2 : ℝ) * (m : ℝ) * a ^ 2 + D * a) := by
      rw [Real.one_le_exp_iff]
      have h1 : (m : ℝ) * a ^ 2 ≤ D * a := by nlinarith
      nlinarith
    have hp_le : (P {ω | W ω < D}).toReal ≤ 1 := by
      calc (P {ω | W ω < D}).toReal
          ≤ (P Set.univ).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
        _ = 1 := by simp
    exact le_trans hp_le hexp_ge
  · push_neg at hle
    have hm_pos : 0 < (m : ℝ) := by
      by_contra h0
      push_neg at h0
      have hm0 : (m : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg m)
      rw [hm0, zero_mul] at hle
      linarith
    have hW_meas : AEMeasurable W P := aemeasurable_of_map_neZero (by rw [hW]; infer_instance)
    let Z : Ω → ℝ := fun ω => W ω - (m : ℝ) * a
    have hZ : P.map Z = gaussianReal 0 (m : ℝ≥0) := by
      change P.map ((fun x => x - (m : ℝ) * a) ∘ W) = gaussianReal 0 (m : ℝ≥0)
      rw [← AEMeasurable.map_map_of_aemeasurable (measurable_id'.sub measurable_const).aemeasurable hW_meas,
        hW, gaussianReal_map_sub_const, sub_self]
    let u : ℝ := (m : ℝ) * a - D
    have hu : 0 ≤ u := le_of_lt (sub_pos.mpr hle)
    have hsub : {ω | W ω < D} ⊆ {ω | Z ω ≤ -u} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, Z, u] at hω ⊢
      linarith
    have hmeas_le : (P {ω | W ω < D}).toReal ≤ (P {ω | Z ω ≤ -u}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hch := gaussian_chernoff_le (v := (m : ℝ≥0)) (by exact_mod_cast hm_pos) hZ hu
    refine hmeas_le.trans (hch.trans (Real.exp_le_exp.mpr ?_))
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hD2 : 0 ≤ D ^ 2 / (2 * (m : ℝ)) := by positivity
    have hid : -u ^ 2 / (2 * ((m : ℝ≥0) : ℝ)) =
        -(1 / 2 : ℝ) * (m : ℝ) * a ^ 2 + D * a - D ^ 2 / (2 * (m : ℝ)) := by
      dsimp only [u]
      push_cast
      field_simp [hm_ne]
      ring
    linarith

-- Law of partial sums of i.i.d. unit-variance Gaussians
lemma gaussianReal_pi_sum_law (θ : ℝ) :
    ∀ n : ℕ,
      (Measure.pi (fun _ : Fin n => gaussianReal θ 1)).map (fun x : Fin n → ℝ => ∑ l : Fin n, x l) =
        gaussianReal ((n : ℝ) * θ) (n : ℝ≥0) := by
  intro n
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_mul, gaussianReal_zero_var]
    rw [Measure.map_const]
    simp
  | succ n ih =>
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => gaussianReal θ 1) (Fin.last n)
    have hsplit : (fun x : Fin (n + 1) → ℝ => ∑ l : Fin (n + 1), x l) =
        (fun p : ℝ × (Fin n → ℝ) => p.1 + ∑ l : Fin n, p.2 l) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)) := by
      funext x
      rw [Function.comp_apply, Fin.sum_univ_castSucc, add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun l _ => ?_)
      simp [MeasurableEquiv.piFinSuccAbove, Fin.snocEquiv, Fin.init]
    have hmeas1 : Measurable (fun p : ℝ × (Fin n → ℝ) => p.1 + ∑ l : Fin n, p.2 l) :=
      measurable_fst.add (Finset.measurable_sum Finset.univ
        (fun l _ => (measurable_pi_apply l).comp measurable_snd))
    rw [hsplit, ← Measure.map_map hmeas1 (MeasurableEquiv.piFinSuccAbove _ _).measurable, hmp.map_eq]
    have hpair : (fun p : ℝ × (Fin n → ℝ) => p.1 + ∑ l : Fin n, p.2 l) =
        (fun q : ℝ × ℝ => q.1 + q.2) ∘
        Prod.map id (fun x : Fin n → ℝ => ∑ l : Fin n, x l) := rfl
    have hsum_meas : Measurable (fun x : Fin n → ℝ => ∑ l : Fin n, x l) :=
      Finset.measurable_sum Finset.univ (fun l _ => measurable_pi_apply l)
    rw [hpair, ← Measure.map_map (measurable_fst.add measurable_snd) (measurable_id.prodMap hsum_meas)]
    have hmp_prod : MeasurePreserving (Prod.map id (fun x : Fin n → ℝ => ∑ l : Fin n, x l))
        ((gaussianReal θ 1).prod (Measure.pi (fun _ : Fin n => gaussianReal θ 1)))
        ((gaussianReal θ 1).prod (gaussianReal ((n : ℝ) * θ) (n : ℝ≥0))) :=
      (MeasurePreserving.id _).prod ⟨hsum_meas, ih⟩
    rw [hmp_prod.map_eq]
    change (gaussianReal θ 1) ∗ (gaussianReal ((n : ℝ) * θ) (n : ℝ≥0)) = _
    rw [gaussianReal_conv_gaussianReal]
    congr 1
    · push_cast; ring
    · push_cast; ring

lemma stream_prefix_sum_law {T : ℕ} (θ : ℝ) (m : ℕ) (hm : m ≤ T) :
    (Measure.pi (fun _ : Fin T => gaussianReal θ 1)).map
      (fun x : Fin T → ℝ => ∑ l : Fin m, x ⟨l.1, lt_of_lt_of_le l.2 hm⟩) =
      gaussianReal ((m : ℝ) * θ) (m : ℝ≥0) := by
  have hcomp : (fun x : Fin T → ℝ => ∑ l : Fin m, x ⟨l.1, lt_of_lt_of_le l.2 hm⟩) =
      (fun y : Fin m → ℝ => ∑ l : Fin m, y l) ∘ prefixProj m hm := rfl
  have hsum_meas : Measurable (fun y : Fin m → ℝ => ∑ l : Fin m, y l) :=
    Finset.measurable_sum Finset.univ (fun l _ => measurable_pi_apply l)
  rw [hcomp, ← Measure.map_map hsum_meas (measurable_prefixProj m hm)]
  have hproj : (Measure.pi (fun _ : Fin T => gaussianReal θ 1)).map (prefixProj m hm) =
      Measure.pi (fun _ : Fin m => gaussianReal θ 1) := by
    classical
    symm
    refine Measure.pi_eq (fun s hs => ?_)
    rw [Measure.map_apply (measurable_prefixProj m hm) (MeasurableSet.univ_pi hs)]
    let t : Fin T → Set ℝ := fun i => if h : i.1 < m then s ⟨i.1, h⟩ else Set.univ
    have hpre : prefixProj m hm ⁻¹' Set.univ.pi s = Set.univ.pi t := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi, prefixProj]
      constructor
      · intro hx i
        unfold t
        split_ifs with hi
        · exact hx ⟨i.1, hi⟩
        · trivial
      · intro hx j
        have hj := hx ⟨j.1, lt_of_lt_of_le j.2 hm⟩
        simpa [t, j.2] using hj
    rw [hpre, Measure.pi_pi]
    let emb : Fin m → Fin T := fun j => ⟨j.1, lt_of_lt_of_le j.2 hm⟩
    have hemb_inj : Function.Injective emb := fun a b h => Fin.ext (congrArg (Fin.val (n := T)) h)
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.prod_image (fun a _ b _ hab => hemb_inj hab)]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      simp [emb, t, j.2]
    · intro i _ hi
      have hnot : ¬ i.1 < m := fun hlt =>
        hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [t, hnot]
  rw [hproj]
  exact gaussianReal_pi_sum_law θ m

lemma stream_signed_prefix_sum_law {T : ℕ} (θ : ℝ) (b : Bool) (m : ℕ) (hm : m ≤ T) :
    (Measure.pi (fun _ : Fin T => gaussianReal θ 1)).map
      (fun x : Fin T → ℝ => signVal b * ∑ l : Fin m, x ⟨l.1, lt_of_lt_of_le l.2 hm⟩) =
      gaussianReal ((m : ℝ) * (signVal b * θ)) (m : ℝ≥0) := by
  have hcomp : (fun x : Fin T → ℝ => signVal b * ∑ l : Fin m, x ⟨l.1, lt_of_lt_of_le l.2 hm⟩) =
      (fun y : ℝ => signVal b * y) ∘
      (fun x : Fin T → ℝ => ∑ l : Fin m, x ⟨l.1, lt_of_lt_of_le l.2 hm⟩) := rfl
  have hsum_meas : Measurable (fun x : Fin T → ℝ => ∑ l : Fin m, x ⟨l.1, lt_of_lt_of_le l.2 hm⟩) :=
    Finset.measurable_sum Finset.univ (fun l _ => measurable_pi_apply (⟨l.1, lt_of_lt_of_le l.2 hm⟩ : Fin T))
  rw [hcomp, ← Measure.map_map (measurable_const.mul measurable_id') hsum_meas,
    stream_prefix_sum_law θ m hm, gaussianReal_map_const_mul]
  congr 1
  · ring
  · ext
    simp [signVal_sq]

-- Section 8: Helper Lemmas for negLog and Asymptotic Exponent (liminf in ℝ≥0∞)

lemma negLog_antitone {p q : ℝ} (hpq : p ≤ q) :
    ENNReal.ofReal (-Real.log q) ≤ negLog p := by
  unfold negLog
  split_ifs with hp
  · exact le_top
  · push_neg at hp
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_div, Real.log_inv]
    exact neg_le_neg (Real.log_le_log hp hpq)

lemma negLog_le_of_pos_le {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    negLog p ≤ ENNReal.ofReal (-Real.log q) := by
  have hp : 0 < p := lt_of_lt_of_le hq hqp
  unfold negLog
  rw [if_neg (not_le.mpr hp), one_div, Real.log_inv]
  exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hq hqp))

lemma exponent_le_of_frequently {K : ℕ} (A : PolicyFamily K) (μ : Fin K → ℝ)
    (g : ℕ → ℝ) (L : ℝ)
    (hfreq : ∃ᶠ T : ℕ in atTop, ∃ hT : K ≤ T,
      negLog ((A T hT).errorProb μ) / (T : ℝ≥0∞) ≤ ENNReal.ofReal (g T))
    (hg : Tendsto g atTop (nhds L)) :
    exponent A μ ≤ ENNReal.ofReal L := by
  refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hgt_ev : ∀ᶠ T : ℕ in atTop, g T < L + (ε : ℝ) :=
    hg.eventually (gt_mem_nhds (by linarith))
  have hfreq' : ∃ᶠ T : ℕ in atTop,
      (if hT : K ≤ T then negLog ((A T hT).errorProb μ) / (T : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (L + (ε : ℝ)) := by
    refine (hfreq.and_eventually hgt_ev).mono (fun T ⟨⟨hT, hle⟩, hlt⟩ => ?_)
    rw [dif_pos hT]
    exact hle.trans (ENNReal.ofReal_le_ofReal (le_of_lt hlt))
  have hlim : exponent A μ ≤ ENNReal.ofReal (L + (ε : ℝ)) :=
    Filter.liminf_le_of_frequently_le hfreq'
  refine hlim.trans ?_
  calc ENNReal.ofReal (L + (ε : ℝ))
      ≤ ENNReal.ofReal L + ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_add_le
    _ = ENNReal.ofReal L + (ε : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]

lemma exponent_le_of_eventually {K : ℕ} (A : PolicyFamily K) (μ : Fin K → ℝ)
    (g : ℕ → ℝ) (L : ℝ)
    (hev : ∀ᶠ T : ℕ in atTop, ∀ hT : K ≤ T,
      negLog ((A T hT).errorProb μ) / (T : ℝ≥0∞) ≤ ENNReal.ofReal (g T))
    (hg : Tendsto g atTop (nhds L)) :
    exponent A μ ≤ ENNReal.ofReal L := by
  refine exponent_le_of_frequently A μ g L ?_ hg
  have hge : ∀ᶠ T : ℕ in atTop, K ≤ T := eventually_ge_atTop K
  exact (hev.and hge).frequently.mono (fun T ⟨h1, h2⟩ => ⟨h2, h1 h2⟩)

lemma exponent_ge_of_eventually {K : ℕ} (A : PolicyFamily K) (μ : Fin K → ℝ)
    (g : ℕ → ℝ) (L : ℝ)
    (hev : ∀ᶠ T : ℕ in atTop, ∀ hT : K ≤ T,
      ENNReal.ofReal (g T) ≤ negLog ((A T hT).errorProb μ) / (T : ℝ≥0∞))
    (hg : Tendsto g atTop (nhds L)) :
    ENNReal.ofReal L ≤ exponent A μ := by
  have hge : ∀ᶠ T : ℕ in atTop, K ≤ T := eventually_ge_atTop K
  have hle : ∀ᶠ T : ℕ in atTop,
      ENNReal.ofReal (g T) ≤
        (if hT : K ≤ T then negLog ((A T hT).errorProb μ) / (T : ℝ≥0∞) else 0) := by
    filter_upwards [hev, hge] with T h1 h2
    rw [dif_pos h2]
    exact h1 h2
  have htend : Tendsto (fun T => ENNReal.ofReal (g T)) atTop (nhds (ENNReal.ofReal L)) :=
    (ENNReal.continuous_ofReal.tendsto L).comp hg
  rw [← htend.liminf_eq]
  exact Filter.liminf_le_liminf hle

-- Section 9: Elementary Asymptotic Limits

lemma tendsto_inv_sqrt_nat : Tendsto (fun T : ℕ => (1 : ℝ) / Real.sqrt (T : ℝ)) atTop (nhds 0) := by
  have hsq : Tendsto (fun T : ℕ => Real.sqrt (T : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨⌈max b 0 ^ 2⌉₊, fun T hT => ?_⟩
    have h1 : max b 0 ^ 2 ≤ (T : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hT)
    calc b ≤ max b 0 := le_max_left b 0
      _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
      _ ≤ Real.sqrt (T : ℝ) := Real.sqrt_le_sqrt h1
  simpa [one_div] using tendsto_inv_atTop_zero.comp hsq

lemma tendsto_nat_mul_exp_neg_sqrt {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℕ => (T : ℝ) * Real.exp (-c * Real.sqrt (T : ℝ))) atTop (nhds 0) := by
  have hhi : Tendsto (fun T : ℕ => (256 / c ^ 4) * ((T : ℝ)⁻¹)) atTop (nhds 0) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (256 / c ^ 4)
    rwa [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (Eventually.of_forall (fun T => mul_nonneg (Nat.cast_nonneg T) (le_of_lt (Real.exp_pos _)))) ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hsq_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
  have hexp : (c * Real.sqrt (T : ℝ) / 4) ^ 4 ≤ Real.exp (c * Real.sqrt (T : ℝ)) := by
    have h1 : c * Real.sqrt (T : ℝ) / 4 ≤ Real.exp (c * Real.sqrt (T : ℝ) / 4) := by
      linarith [Real.add_one_le_exp (c * Real.sqrt (T : ℝ) / 4)]
    calc (c * Real.sqrt (T : ℝ) / 4) ^ 4
        ≤ (Real.exp (c * Real.sqrt (T : ℝ) / 4)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = Real.exp (4 * (c * Real.sqrt (T : ℝ) / 4)) := by rw [← Real.exp_nat_mul]; norm_num
      _ = Real.exp (c * Real.sqrt (T : ℝ)) := by ring_nf
  have hinv : Real.exp (-c * Real.sqrt (T : ℝ)) ≤ ((c * Real.sqrt (T : ℝ) / 4) ^ 4)⁻¹ := by
    rw [neg_mul, Real.exp_neg]
    exact inv_anti₀ (by positivity) hexp
  have hsq4 : (Real.sqrt (T : ℝ)) ^ 4 = (T : ℝ) ^ 2 := by
    calc (Real.sqrt (T : ℝ)) ^ 4 = ((Real.sqrt (T : ℝ)) ^ 2) ^ 2 := by ring
      _ = (T : ℝ) ^ 2 := by rw [Real.sq_sqrt (le_of_lt hTpos)]
  calc (T : ℝ) * Real.exp (-c * Real.sqrt (T : ℝ))
      ≤ (T : ℝ) * ((c * Real.sqrt (T : ℝ) / 4) ^ 4)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (le_of_lt hTpos)
    _ = (256 / c ^ 4) * (T : ℝ)⁻¹ := by
        rw [div_pow, mul_pow, hsq4]
        field_simp [ne_of_gt hc, ne_of_gt hTpos]
        norm_num

lemma tendsto_log_add_one_div_nat :
    Tendsto (fun T : ℕ => Real.log ((T : ℝ) + 1) / (T : ℝ)) atTop (nhds 0) := by
  have hhi : Tendsto (fun T : ℕ => (2 * Real.sqrt 2) * ((1 : ℝ) / Real.sqrt (T : ℝ))) atTop (nhds 0) := by
    simpa using tendsto_inv_sqrt_nat.const_mul (2 * Real.sqrt 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with T _
    exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])) (Nat.cast_nonneg T)
  · filter_upwards [eventually_ge_atTop 1] with T hT
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hlog : Real.log ((T : ℝ) + 1) ≤ 2 * Real.sqrt ((T : ℝ) + 1) := by
      have hpos : 0 < Real.sqrt ((T : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
      calc Real.log ((T : ℝ) + 1)
          = Real.log ((Real.sqrt ((T : ℝ) + 1)) ^ 2) := by rw [Real.sq_sqrt (by linarith)]
        _ = 2 * Real.log (Real.sqrt ((T : ℝ) + 1)) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * (Real.sqrt ((T : ℝ) + 1) - 1) := by linarith [Real.log_le_sub_one_of_pos hpos]
        _ ≤ 2 * Real.sqrt ((T : ℝ) + 1) := by linarith
    have hle2T : Real.sqrt ((T : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (T : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsq_ne : Real.sqrt (T : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hTpos)
    have hdiv_sq : Real.sqrt (T : ℝ) / (T : ℝ) = 1 / Real.sqrt (T : ℝ) := by
      rw [div_eq_div_iff (ne_of_gt hTpos) hsq_ne, one_mul, Real.mul_self_sqrt (le_of_lt hTpos)]
    calc Real.log ((T : ℝ) + 1) / (T : ℝ)
        ≤ (2 * (Real.sqrt 2 * Real.sqrt (T : ℝ))) / (T : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hTpos)
      _ = (2 * Real.sqrt 2) * (Real.sqrt (T : ℝ) / (T : ℝ)) := by ring
      _ = (2 * Real.sqrt 2) * ((1 : ℝ) / Real.sqrt (T : ℝ)) := by rw [hdiv_sq]

lemma tendsto_rpow_three_quarters_div_nat :
    Tendsto (fun T : ℕ => ((T : ℝ) ^ ((3 : ℝ) / 4)) / (T : ℝ)) atTop (nhds 0) := by
  have h2 : Tendsto (fun T : ℕ => (T : ℝ) ^ (-((1 : ℝ) / 4))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)).comp tendsto_natCast_atTop_atTop
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  calc (T : ℝ) ^ (-((1 : ℝ) / 4))
      = (T : ℝ) ^ ((3 : ℝ) / 4 - 1) := by norm_num
    _ = (T : ℝ) ^ ((3 : ℝ) / 4) / (T : ℝ) ^ (1 : ℝ) := Real.rpow_sub hTpos _ _
    _ = (T : ℝ) ^ ((3 : ℝ) / 4) / (T : ℝ) := by rw [Real.rpow_one]

-- Section 10: Proposition 4.1 (Single-Coordinate Sign-Flip Upper Bound)

lemma consistent_exponent_le_coord_eps {K : ℕ} (hK : 2 ≤ K)
    (A : PolicyFamily K) (hA : Consistent A)
    {μ : Fin K → ℝ} (hμ : Admissible μ) (j : Fin K) {ε : ℝ} (hε : 0 < ε) :
    exponent A μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (|μ j| + ε) ^ 2) := by
  let lam : Fin K → ℝ := Function.update μ j (-ε * signVal (trueSign μ j))
  have hlam_adm : Admissible lam := fun i => by
    by_cases hij : i = j
    · subst hij; simp only [lam, Function.update_self]
      exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hε)) (signVal_ne_zero _)
    · simp only [lam, Function.update_of_ne hij]; exact hμ i
  have hlam_sign_ne : trueSign lam ≠ trueSign μ := by
    intro heq
    have hj := congrFun heq j
    have h1 : signVal (trueSign μ j) * lam j = -ε := by
      simp only [lam, Function.update_self]
      calc signVal (trueSign μ j) * (-ε * signVal (trueSign μ j))
          = -ε * (signVal (trueSign μ j) * signVal (trueSign μ j)) := by ring
        _ = -ε := by rw [signVal_mul_self, mul_one]
    have h2 : signVal (trueSign lam j) * lam j = |lam j| := signVal_trueSign_mul lam j
    rw [hj, h1] at h2
    linarith [abs_nonneg (lam j)]
  have hdiff_abs : |lam j - μ j| = |μ j| + ε := by
    have hμ_eq : μ j = signVal (trueSign μ j) * |μ j| := by
      calc μ j = (signVal (trueSign μ j) * signVal (trueSign μ j)) * μ j := by rw [signVal_mul_self, one_mul]
        _ = signVal (trueSign μ j) * (signVal (trueSign μ j) * μ j) := by ring
        _ = signVal (trueSign μ j) * |μ j| := by rw [signVal_trueSign_mul]
    have hdiff : lam j - μ j = -signVal (trueSign μ j) * (|μ j| + ε) := by
      simp only [lam, Function.update_self]
      conv_lhs => rw [hμ_eq]
      ring
    rw [hdiff, abs_mul, abs_neg, signVal_abs, one_mul, abs_of_nonneg (by positivity)]
  let qSeq : ℕ → ℝ := fun T => 1 - (if hT : K ≤ T then (A T hT).errorProb lam else 0)
  have hq_tend : Tendsto qSeq atTop (nhds 1) := by simpa [qSeq] using tendsto_const_nhds.sub (hA lam hlam_adm)
  let g : ℕ → ℝ := fun T =>
    ((1 / 2 : ℝ) * (|μ j| + ε) ^ 2 + (|μ j| + ε) / Real.sqrt (T : ℝ)) / qSeq T +
      (-Real.log (qSeq T)) / (T : ℝ)
  have hg_tend : Tendsto g atTop (nhds ((1 / 2 : ℝ) * (|μ j| + ε) ^ 2)) := by
    have h2 : Tendsto (fun T : ℕ => (|μ j| + ε) / Real.sqrt (T : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_sqrt_nat.const_mul (|μ j| + ε)
    have hterm1 : Tendsto (fun T : ℕ => ((1 / 2 : ℝ) * (|μ j| + ε) ^ 2 +
        (|μ j| + ε) / Real.sqrt (T : ℝ)) / qSeq T) atTop (nhds ((1 / 2 : ℝ) * (|μ j| + ε) ^ 2)) := by
      simpa using (tendsto_const_nhds.add h2).div hq_tend one_ne_zero
    have hlog : Tendsto (fun T : ℕ => -Real.log (qSeq T)) atTop (nhds 0) := by
      simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp hq_tend).neg
    have hterm2 : Tendsto (fun T : ℕ => (-Real.log (qSeq T)) / (T : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hlog.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa [g] using hterm1.add hterm2
  refine exponent_le_of_eventually A μ g ((1 / 2 : ℝ) * (|μ j| + ε) ^ 2) ?_ hg_tend
  filter_upwards [hq_tend.eventually (lt_mem_nhds one_pos), eventually_ge_atTop K] with T hq_pos _ hT
  let Pol := A T hT
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hTpos
  let E : Set (Pol.Ω₀ × (Fin T → ℝ)) := {ω | Pol.recommend ω = trueSign lam}
  have hE_meas : MeasurableSet E := Pol.recommend_measurable (measurableSet_singleton (trueSign lam))
  have hq_eq : ((Pol.law lam) E).toReal = qSeq T := by
    have h1 : (Pol.law lam) E = 1 - (Pol.law lam) (Pol.errorEvent lam) := by
      have hcompl : E = (Pol.errorEvent lam)ᶜ := by ext ω; simp [E, Policy.errorEvent]
      rw [hcompl, measure_compl (Pol.measurableSet_errorEvent lam) (measure_ne_top _ _), measure_univ]
    rw [h1, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    simp [qSeq, hT, Pol, Policy.errorProb]
  have hE_sub_err : E ⊆ Pol.errorEvent μ := fun ω hω => by
    change Pol.recommend ω ≠ trueSign μ; rw [hω]; exact hlam_sign_ne
  let L : Pol.Ω₀ × (Fin T → ℝ) → ℝ := logLikelihoodRatio (Pol.drift lam) (Pol.drift μ)
  have hL_meas : Measurable L := measurable_logLikelihoodRatio _ _
  have hlaw_eq : Pol.law μ = (Pol.law lam).withDensity (fun ω => ENNReal.ofReal (Real.exp (-L ω))) := by
    unfold Policy.law
    rw [seqGaussianLaw_eq_withDensity Pol.ν₀ (Pol.drift μ) (Pol.drift lam)]
    congr 1; funext ω; congr 2; unfold L logLikelihoodRatio
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hexp_lint : ∫⁻ ω, E.indicator (fun ω => ENNReal.ofReal (Real.exp (-L ω))) ω ∂(Pol.law lam) =
      (Pol.law μ) E := by
    rw [hlaw_eq, withDensity_apply _ hE_meas, ← lintegral_indicator hE_meas]
  have hexp_int : Integrable (E.indicator (fun ω => Real.exp (-L ω))) (Pol.law lam) := by
    refine ⟨(hL_meas.neg.exp.indicator hE_meas).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ ω, ‖E.indicator (fun ω => Real.exp (-L ω)) ω‖ₑ ∂(Pol.law lam) = (Pol.law μ) E := by
      rw [← hexp_lint]
      exact lintegral_congr (fun ω => by by_cases hω : ω ∈ E <;> simp [hω, Real.enorm_eq_ofReal (le_of_lt (Real.exp_pos _))])
    rw [heq]; exact measure_lt_top _ _
  have hexp_val : ∫ ω, E.indicator (fun ω => Real.exp (-L ω)) ω ∂(Pol.law lam) = ((Pol.law μ) E).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun ω => by by_cases hω : ω ∈ E <;> simp [hω, le_of_lt (Real.exp_pos _)]))
      hexp_int.aestronglyMeasurable]
    congr 1; rw [← hexp_lint]
    exact lintegral_congr (fun ω => by by_cases hω : ω ∈ E <;> simp [hω])
  let cj : PredictableDrift Pol.Ω₀ T := {
    val := fun t ω' => if Pol.arm t ω' = j then (1 : ℝ) else 0
    meas := fun t => measurable_const.ite ((Pol.arm_measurable t) (measurableSet_singleton j)) measurable_const
  }
  have hiso := martingale_diff_isometry Pol.ν₀ (Pol.drift lam) cj 1
    (fun t ω' => by dsimp only [cj]; split_ifs <;> norm_num)
  dsimp only at hiso
  obtain ⟨hM_int, _, _, _, hM_cs⟩ := hiso
  let M : Pol.Ω₀ × (Fin T → ℝ) → ℝ := fun ω => ∑ t : Fin T, cj.eval t ω * noise (Pol.drift lam) t ω
  have hL_decomp : ∀ ω, L ω = (lam j - μ j) * M ω +
      (1 / 2 : ℝ) * (lam j - μ j) ^ 2 * (∑ t : Fin T, (cj.eval t ω) ^ 2) := by
    intro ω; unfold L logLikelihoodRatio M
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    change (lam (Pol.armAt t ω) - μ (Pol.armAt t ω)) * ω.2 t -
        (1 / 2 : ℝ) * (lam (Pol.armAt t ω) ^ 2 - μ (Pol.armAt t ω) ^ 2) =
      (lam j - μ j) * ((if Pol.armAt t ω = j then (1 : ℝ) else 0) * (ω.2 t - lam (Pol.armAt t ω))) +
        (1 / 2 : ℝ) * (lam j - μ j) ^ 2 * (if Pol.armAt t ω = j then (1 : ℝ) else 0) ^ 2
    by_cases hij : Pol.armAt t ω = j
    · simp only [hij, ↓reduceIte, one_mul, one_pow, mul_one]; ring
    · simp only [hij, ↓reduceIte, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, add_zero, lam, Function.update_of_ne hij]; ring
  have hcj_sum_le : ∀ ω, ∑ t : Fin T, (cj.eval t ω) ^ 2 ≤ (T : ℝ) := fun ω =>
    (Finset.sum_le_sum (fun t _ => by change (if Pol.armAt t ω = j then (1 : ℝ) else 0) ^ 2 ≤ 1; split_ifs <;> norm_num)).trans_eq (by simp)
  have hcj_sum_int : Integrable (fun ω => ∑ t : Fin T, (cj.eval t ω) ^ 2) (Pol.law lam) :=
    integrable_finset_sum _ (fun t _ => Integrable.of_bound ((cj.measurable_eval t).pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ (fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        change (if Pol.armAt t ω = j then (1 : ℝ) else 0) ^ 2 ≤ 1; split_ifs <;> norm_num)))
  have hL_int : Integrable L (Pol.law lam) := by
    rw [show L = fun ω => (lam j - μ j) * M ω +
        (1 / 2 : ℝ) * (lam j - μ j) ^ 2 * (∑ t : Fin T, (cj.eval t ω) ^ 2) from funext hL_decomp]
    exact (hM_int.const_mul _).add (hcj_sum_int.const_mul _)
  have hM_abs_le : ∫ ω, |M ω| ∂(Pol.law lam) ≤ Real.sqrt (T : ℝ) := by
    refine hM_cs.trans (Real.sqrt_le_sqrt ?_)
    calc ∫ ω, ∑ t : Fin T, (cj.eval t ω) ^ 2 ∂(Pol.law lam)
        ≤ ∫ _ω, (T : ℝ) ∂(Pol.law lam) := integral_mono hcj_sum_int (integrable_const _) hcj_sum_le
      _ = (T : ℝ) := by simp
  have hL_ind_le : ∫ ω, E.indicator L ω ∂(Pol.law lam) ≤
      (|μ j| + ε) * Real.sqrt (T : ℝ) + (1 / 2 : ℝ) * (|μ j| + ε) ^ 2 * (T : ℝ) := by
    have hpt : ∀ ω, E.indicator L ω ≤ (|μ j| + ε) * |M ω| + (1 / 2 : ℝ) * (|μ j| + ε) ^ 2 * (T : ℝ) := by
      intro ω
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω, hL_decomp ω]
        have h1 : (lam j - μ j) * M ω ≤ (|μ j| + ε) * |M ω| := by
          calc (lam j - μ j) * M ω ≤ |(lam j - μ j) * M ω| := le_abs_self _
            _ = (|μ j| + ε) * |M ω| := by rw [abs_mul, hdiff_abs]
        have h2 : (lam j - μ j) ^ 2 = (|μ j| + ε) ^ 2 := by rw [← sq_abs (lam j - μ j), hdiff_abs]
        have h3 : (1 / 2 : ℝ) * (lam j - μ j) ^ 2 * (∑ t : Fin T, (cj.eval t ω) ^ 2) ≤
            (1 / 2 : ℝ) * (|μ j| + ε) ^ 2 * (T : ℝ) := by
          rw [h2]; exact mul_le_mul_of_nonneg_left (hcj_sum_le ω) (by positivity)
        linarith
      · rw [Set.indicator_of_notMem hω]; positivity
    have hM_abs_int : Integrable (fun ω => (|μ j| + ε) * |M ω|) (Pol.law lam) := hM_int.abs.const_mul _
    have hrhs_int : Integrable (fun ω => (|μ j| + ε) * |M ω| + (1 / 2 : ℝ) * (|μ j| + ε) ^ 2 * (T : ℝ)) (Pol.law lam) :=
      hM_abs_int.add (integrable_const _)
    have hmono := integral_mono (hL_int.indicator hE_meas) hrhs_int hpt
    rw [integral_add hM_abs_int (integrable_const _), integral_const_mul, integral_const] at hmono
    simp only [measureReal_univ_eq_one, one_smul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hM_abs_le (by positivity : (0 : ℝ) ≤ |μ j| + ε)
    linarith
  have hnegL_int : Integrable (fun ω => -L ω) (Pol.law lam) := hL_int.neg
  have hjensen := exp_jensen_indicator (P := Pol.law lam) (R := fun ω => -L ω) hE_meas
    hnegL_int hexp_int (by rwa [hq_eq])
  rw [hexp_val, hq_eq] at hjensen
  have hneg_ind : ∫ ω, E.indicator (fun ω => -L ω) ω ∂(Pol.law lam) =
      -(∫ ω, E.indicator L ω ∂(Pol.law lam)) := by
    rw [show E.indicator (fun ω => -L ω) = fun ω => -E.indicator L ω from
      funext (fun ω => by by_cases hω : ω ∈ E <;> simp [hω]), integral_neg]
  rw [hneg_ind] at hjensen
  let lb : ℝ := qSeq T * Real.exp (-((1 / 2 : ℝ) * (|μ j| + ε) ^ 2 * (T : ℝ) +
      (|μ j| + ε) * Real.sqrt (T : ℝ)) / qSeq T)
  have hlb_le : lb ≤ Pol.errorProb μ := by
    have h1 : lb ≤ qSeq T * Real.exp (-(∫ ω, E.indicator L ω ∂(Pol.law lam)) / qSeq T) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (by linarith) (le_of_lt hq_pos))) (le_of_lt hq_pos)
    exact le_trans h1 (le_trans hjensen (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hE_sub_err)))
  have hneglog_le : negLog (Pol.errorProb μ) ≤ ENNReal.ofReal (-Real.log lb) :=
    negLog_le_of_pos_le (mul_pos hq_pos (Real.exp_pos _)) hlb_le
  have hlog_lb : -Real.log lb =
      ((1 / 2 : ℝ) * (|μ j| + ε) ^ 2 * (T : ℝ) + (|μ j| + ε) * Real.sqrt (T : ℝ)) / qSeq T +
        (-Real.log (qSeq T)) := by
    dsimp only [lb]; rw [Real.log_mul (ne_of_gt hq_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp]; ring
  calc negLog (Pol.errorProb μ) / (T : ℝ≥0∞)
      ≤ ENNReal.ofReal (-Real.log lb) / (T : ℝ≥0∞) := ENNReal.div_le_div_right hneglog_le _
    _ = ENNReal.ofReal ((-Real.log lb) / (T : ℝ)) := by rw [ENNReal.ofReal_div_of_pos hTpos, ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal (g T) := by
        congr 1; rw [hlog_lb]; dsimp only [g]
        have hsq_ne : Real.sqrt (T : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hTpos)
        have hdiv_sq : Real.sqrt (T : ℝ) / (T : ℝ) = 1 / Real.sqrt (T : ℝ) := by
          rw [div_eq_div_iff hTne hsq_ne, one_mul, Real.mul_self_sqrt (le_of_lt hTpos)]
        calc (((1 / 2 : ℝ) * (|μ j| + ε) ^ 2 * (T : ℝ) + (|μ j| + ε) * Real.sqrt (T : ℝ)) / qSeq T +
              -Real.log (qSeq T)) / (T : ℝ)
            = ((1 / 2 : ℝ) * (|μ j| + ε) ^ 2 * ((T : ℝ) / (T : ℝ)) +
                (|μ j| + ε) * (Real.sqrt (T : ℝ) / (T : ℝ))) / qSeq T +
              (-Real.log (qSeq T)) / (T : ℝ) := by ring
          _ = ((1 / 2 : ℝ) * (|μ j| + ε) ^ 2 + (|μ j| + ε) / Real.sqrt (T : ℝ)) / qSeq T +
              (-Real.log (qSeq T)) / (T : ℝ) := by rw [div_self hTne, hdiv_sq]; ring

theorem consistent_exponent_le {K : ℕ} (hK : 2 ≤ K)
    (A : PolicyFamily K) (hA : Consistent A)
    {μ : Fin K → ℝ} (hμ : Admissible μ) :
    exponent A μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * minSq (by omega) μ) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun i : Fin K => (μ i) ^ 2)
  change exponent A μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Finset.univ.inf' _ _)
  rw [hj]
  refine ENNReal.le_of_forall_pos_le_add (fun δ hδ _ => ?_)
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  let ε : ℝ := min 1 ((δ : ℝ) / (2 * |μ j| + 1))
  have hε_pos : 0 < ε := lt_min one_pos (div_pos hδ_pos (by positivity))
  have hbound : (1 / 2 : ℝ) * (|μ j| + ε) ^ 2 ≤ (1 / 2 : ℝ) * (μ j) ^ 2 + (δ : ℝ) := by
    have hmul : ε * (2 * |μ j| + 1) ≤ (δ : ℝ) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |μ j| + 1)).mp (min_le_right _ _)
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hsq : |μ j| ^ 2 = (μ j) ^ 2 := sq_abs (μ j)
    nlinarith [sq_nonneg ε]
  calc exponent A μ
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (|μ j| + ε) ^ 2) :=
        consistent_exponent_le_coord_eps hK A hA hμ j hε_pos
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (μ j) ^ 2 + (δ : ℝ)) := ENNReal.ofReal_le_ofReal hbound
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (μ j) ^ 2) + ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_add_le
    _ = ENNReal.ofReal ((1 / 2 : ℝ) * (μ j) ^ 2) + (δ : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]

-- Section 11: Proposition 4.2 (Sequential Certification Family A^{(s)})

def certBT (K T : ℕ) : ℕ :=
  T - K * Nat.sqrt T

def certDelta (T : ℕ) : ℝ :=
  (T : ℝ) ^ ((3 : ℝ) / 4)

lemma certBT_spec {K T : ℕ} (hK : 2 ≤ K) (hT : (K + 1) ^ 2 ≤ T) :
    K + 1 ≤ Nat.sqrt T ∧ K * Nat.sqrt T + K < T ∧ certBT K T + K * Nat.sqrt T = T := by
  have hsqrt : K + 1 ≤ Nat.sqrt T := Nat.le_sqrt.mpr (by simpa [sq] using hT)
  have hmul : K * Nat.sqrt T + Nat.sqrt T ≤ T := by
    calc K * Nat.sqrt T + Nat.sqrt T = (K + 1) * Nat.sqrt T := by ring
      _ ≤ Nat.sqrt T * Nat.sqrt T := Nat.mul_le_mul_right _ hsqrt
      _ ≤ T := Nat.sqrt_le T
  refine ⟨hsqrt, by omega, ?_⟩
  unfold certBT; omega

def certArmAt {K : ℕ} (hK : 2 ≤ K) (T t : ℕ) (r : Fin K) : Fin K :=
  if t < certBT K T then r
  else ⟨min (r.1 + (t - certBT K T) / Nat.sqrt T) (K - 1), by omega⟩

def certStep {K : ℕ} (hK : 2 ≤ K) (s : SignVec K) (T t : ℕ)
    (st : Fin K × (Fin K → ℝ)) (x : ℝ) : Fin K × (Fin K → ℝ) :=
  let i := certArmAt hK T t st.1
  let newSum : Fin K → ℝ := Function.update st.2 i (st.2 i + x)
  let newR : Fin K :=
    if h : t < certBT K T ∧ st.1.1 + 1 < K ∧ certDelta T ≤ signVal (s st.1) * newSum st.1 then
      ⟨st.1.1 + 1, h.2.1⟩
    else st.1
  (newR, newSum)

def certRun {K : ℕ} (hK : 2 ≤ K) (s : SignVec K) (T : ℕ) :
    ∀ (k : ℕ), (Fin k → ℝ) → Fin K × (Fin K → ℝ)
  | 0, _ => (⟨0, by omega⟩, fun _ => 0)
  | k + 1, x => certStep hK s T k (certRun hK s T k (Fin.init x)) (x (Fin.last k))

lemma measurable_certStep {K : ℕ} (hK : 2 ≤ K) (s : SignVec K) (T t : ℕ) :
    Measurable (fun p : (Fin K × (Fin K → ℝ)) × ℝ => certStep hK s T t p.1 p.2) := by
  have hr_meas : Measurable (fun p : (Fin K × (Fin K → ℝ)) × ℝ => p.1.1) :=
    measurable_fst.comp measurable_fst
  have harm_meas : Measurable (fun p : (Fin K × (Fin K → ℝ)) × ℝ => certArmAt hK T t p.1.1) :=
    (measurable_of_countable (certArmAt hK T t)).comp hr_meas
  let updFn : (Fin K × (Fin K → ℝ)) × ℝ → Fin K → ℝ := fun p =>
    Function.update p.1.2 (certArmAt hK T t p.1.1) (p.1.2 (certArmAt hK T t p.1.1) + p.2)
  have hnewSum_meas : Measurable updFn := by
    refine measurable_pi_lambda _ (fun j => ?_)
    have hcoord : (fun p => updFn p j) =
        fun p => if certArmAt hK T t p.1.1 = j then p.1.2 j + p.2 else p.1.2 j := by
      funext p; dsimp only [updFn]
      by_cases h : certArmAt hK T t p.1.1 = j
      · rw [h, Function.update_self, if_pos rfl]
      · simp [Function.update_of_ne (Ne.symm h), h]
    rw [hcoord]
    have hj_meas : Measurable (fun p : (Fin K × (Fin K → ℝ)) × ℝ => p.1.2 j) :=
      (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
    exact (hj_meas.add measurable_snd).ite (harm_meas (measurableSet_singleton j)) hj_meas
  have hval_r_meas : Measurable (fun p : (Fin K × (Fin K → ℝ)) × ℝ =>
      signVal (s p.1.1) * updFn p p.1.1) := by
    have hsum : (fun p => signVal (s p.1.1) * updFn p p.1.1) =
        fun p => ∑ i : Fin K, if p.1.1 = i then signVal (s i) * updFn p i else 0 := by
      funext p; rw [Finset.sum_eq_single p.1.1]
      · simp
      · intro i _ hi; simp [hi.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum]
    refine Finset.measurable_sum Finset.univ (fun i _ =>
      (measurable_const.mul ((measurable_pi_apply i).comp hnewSum_meas)).ite
        (hr_meas (measurableSet_singleton i)) measurable_const)
  have hnewR_meas : Measurable (fun p : (Fin K × (Fin K → ℝ)) × ℝ =>
      (certStep hK s T t p.1 p.2).1) := by
    have hcond : MeasurableSet {p : (Fin K × (Fin K → ℝ)) × ℝ |
        t < certBT K T ∧ p.1.1.1 + 1 < K ∧ certDelta T ≤ signVal (s p.1.1) * updFn p p.1.1} :=
      (MeasurableSet.const _).inter
        ((hr_meas (t := {r : Fin K | r.1 + 1 < K}) (Set.to_countable _).measurableSet).inter
          (measurableSet_le measurable_const hval_r_meas))
    have hfun : (fun p : (Fin K × (Fin K → ℝ)) × ℝ => (certStep hK s T t p.1 p.2).1) =
        fun p => if t < certBT K T ∧ p.1.1.1 + 1 < K ∧ certDelta T ≤ signVal (s p.1.1) * updFn p p.1.1
          then ⟨min (p.1.1.1 + 1) (K - 1), by omega⟩ else p.1.1 := by
      funext p; unfold certStep; dsimp only [updFn]
      split_ifs with h1
      · ext; dsimp only; omega
      · rfl
    rw [hfun]
    have hinc : Measurable (fun p : (Fin K × (Fin K → ℝ)) × ℝ =>
        (⟨min (p.1.1.1 + 1) (K - 1), by omega⟩ : Fin K)) :=
      (measurable_of_countable (fun r : Fin K => (⟨min (r.1 + 1) (K - 1), by omega⟩ : Fin K))).comp hr_meas
    exact hinc.ite hcond hr_meas
  exact hnewR_meas.prodMk hnewSum_meas

lemma measurable_certRun {K : ℕ} (hK : 2 ≤ K) (s : SignVec K) (T : ℕ) :
    ∀ k : ℕ, Measurable (certRun hK s T k)
  | 0 => measurable_const
  | k + 1 =>
      (measurable_certStep hK s T k).comp
        (((measurable_certRun hK s T k).comp
          (measurable_pi_lambda _ (fun j => measurable_pi_apply (Fin.castSucc j)))).prodMk
          (measurable_pi_apply (Fin.last k)))

def seqCertPolicyMain.{u} {K : ℕ} (hK : 2 ≤ K) (s : SignVec K) (T : ℕ) : Policy.{u} K T where
  Ω₀ := PUnit.{u + 1}
  instMeas := inferInstance
  ν₀ := Measure.dirac PUnit.unit
  isProb := inferInstance
  arm t ω' := certArmAt hK T t.1 (certRun hK s T t.1 ω'.2).1
  arm_measurable t :=
    (measurable_of_countable (certArmAt hK T t.1)).comp
      (measurable_fst.comp ((measurable_certRun hK s T t.1).comp measurable_snd))
  recommend ω :=
    let st := certRun hK s T T ω.2
    fun i : Fin K => if i.1 < st.1.1 then s i else decide (0 ≤ st.2 i)
  recommend_measurable := by
    refine measurable_pi_lambda _ (fun i => ?_)
    have hst : Measurable (fun ω : PUnit.{u + 1} × (Fin T → ℝ) => certRun hK s T T ω.2) :=
      (measurable_certRun hK s T T).comp measurable_snd
    have hcond : MeasurableSet {ω : PUnit.{u + 1} × (Fin T → ℝ) | i.1 < (certRun hK s T T ω.2).1.1} :=
      (measurable_fst.comp hst) (t := {r : Fin K | i.1 < r.1}) (Set.to_countable _).measurableSet
    have hdec : Measurable (fun ω : PUnit.{u + 1} × (Fin T → ℝ) =>
        decide (0 ≤ (certRun hK s T T ω.2).2 i)) := by
      have hset : MeasurableSet {ω : PUnit.{u + 1} × (Fin T → ℝ) | 0 ≤ (certRun hK s T T ω.2).2 i} :=
        measurableSet_le measurable_const ((measurable_pi_apply i).comp (measurable_snd.comp hst))
      rw [show (fun ω : PUnit.{u + 1} × (Fin T → ℝ) => decide (0 ≤ (certRun hK s T T ω.2).2 i)) =
          fun ω => if 0 ≤ (certRun hK s T T ω.2).2 i then true else false from
        funext (fun ω => by by_cases h : 0 ≤ (certRun hK s T T ω.2).2 i <;> simp [h])]
      exact measurable_const.ite hset measurable_const
    exact measurable_const.ite hcond hdec

def smallArm {K T : ℕ} (hK : 2 ≤ K) (t : Fin T) : Fin K :=
  if h : t.1 < K then ⟨t.1, h⟩ else ⟨0, by omega⟩

def seqCertPolicySmall.{u} {K : ℕ} (hK : 2 ≤ K) (T : ℕ) : Policy.{u} K T where
  Ω₀ := PUnit.{u + 1}
  instMeas := inferInstance
  ν₀ := Measure.dirac PUnit.unit
  isProb := inferInstance
  arm t _ := smallArm hK t
  arm_measurable _ := measurable_const
  recommend ω := fun i : Fin K =>
    decide (0 ≤ ∑ t : Fin T, if smallArm hK t = i then ω.2 t else 0)
  recommend_measurable := by
    refine measurable_pi_lambda _ (fun i => ?_)
    have hsum : Measurable (fun ω : PUnit.{u + 1} × (Fin T → ℝ) =>
        ∑ t : Fin T, if smallArm hK t = i then ω.2 t else 0) :=
      Finset.measurable_sum Finset.univ (fun t _ => by
        by_cases hc : smallArm hK t = i
        · simp only [hc, ↓reduceIte]; exact (measurable_pi_apply t).comp measurable_snd
        · simp only [hc, ↓reduceIte]; exact measurable_const)
    have hset : MeasurableSet {ω : PUnit.{u + 1} × (Fin T → ℝ) |
        0 ≤ ∑ t : Fin T, if smallArm hK t = i then ω.2 t else 0} :=
      measurableSet_le measurable_const hsum
    rw [show (fun ω : PUnit.{u + 1} × (Fin T → ℝ) =>
        decide (0 ≤ ∑ t : Fin T, if smallArm hK t = i then ω.2 t else 0)) =
        fun ω => if 0 ≤ ∑ t : Fin T, if smallArm hK t = i then ω.2 t else 0 then true else false from
      funext (fun ω => by split_ifs with h <;> simp [h])]
    exact measurable_const.ite hset measurable_const

def seqCertFamily.{u} {K : ℕ} (hK : 2 ≤ K) (s : SignVec K) : PolicyFamily.{u} K :=
  fun T _ =>
    if (K + 1) ^ 2 ≤ T then seqCertPolicyMain.{u} hK s T else seqCertPolicySmall.{u} hK T

-- Partial stream sums, prefix pull counts, and shared helpers
def streamSum {K T : ℕ} (X : Fin K → Fin T → ℝ) (i : Fin K) (m : ℕ) (hm : m ≤ T) : ℝ :=
  ∑ l : Fin m, X i ⟨l.1, lt_of_lt_of_le l.2 hm⟩

lemma streamSum_zero {K T : ℕ} (X : Fin K → Fin T → ℝ) (i : Fin K) :
    streamSum X i 0 (Nat.zero_le T) = 0 := by simp [streamSum]

lemma streamSum_succ {K T : ℕ} (X : Fin K → Fin T → ℝ) (i : Fin K) (m : ℕ) (hm : m + 1 ≤ T) :
    streamSum X i (m + 1) hm = streamSum X i m (Nat.le_of_succ_le hm) + X i ⟨m, hm⟩ := by
  unfold streamSum; rw [Fin.sum_univ_castSucc]; rfl

def pullCountUpTo {K T : ℕ} (A : Policy K T) (k : ℕ) (hk : k ≤ T) (i : Fin K)
    (ω : A.Ω₀ × (Fin T → ℝ)) : ℕ :=
  (Finset.univ.filter (fun t : Fin k => A.armAt ⟨t.1, lt_of_lt_of_le t.2 hk⟩ ω = i)).card

lemma pullCountUpTo_le {K T : ℕ} (A : Policy K T) (k : ℕ) (hk : k ≤ T) (i : Fin K)
    (ω : A.Ω₀ × (Fin T → ℝ)) : pullCountUpTo A k hk i ω ≤ k := by
  simpa [pullCountUpTo] using Finset.card_le_univ
    (Finset.univ.filter (fun t : Fin k => A.armAt ⟨t.1, lt_of_lt_of_le t.2 hk⟩ ω = i))

lemma pullCountUpTo_le_T {K T : ℕ} (A : Policy K T) (k : ℕ) (hk : k ≤ T) (i : Fin K)
    (ω : A.Ω₀ × (Fin T → ℝ)) : pullCountUpTo A k hk i ω ≤ T :=
  le_trans (pullCountUpTo_le A k hk i ω) hk

lemma streamProdMeasure_signed_sum_law {K T : ℕ} (μ : Fin K → ℝ) (i : Fin K) (b : Bool)
    (m : ℕ) (hm : m ≤ T) :
    (streamProdMeasure (T := T) μ).map (fun X => signVal b * streamSum X i m hm) =
      gaussianReal ((m : ℝ) * (signVal b * μ i)) (m : ℝ≥0) := by
  have hcoord : MeasurePreserving (fun X : Fin K → Fin T → ℝ => X i)
      (streamProdMeasure (T := T) μ) (Measure.pi (fun _ : Fin T => gaussianReal (μ i) 1)) :=
    MeasureTheory.measurePreserving_eval
      (fun k : Fin K => Measure.pi (fun _ : Fin T => gaussianReal (μ k) 1)) i
  have hmeas_inner : Measurable (fun x : Fin T → ℝ =>
      signVal b * ∑ l : Fin m, x ⟨l.1, lt_of_lt_of_le l.2 hm⟩) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ
      (fun l _ => measurable_pi_apply (⟨l.1, lt_of_lt_of_le l.2 hm⟩ : Fin T)))
  change (streamProdMeasure (T := T) μ).map
      ((fun x : Fin T → ℝ => signVal b * ∑ l : Fin m, x ⟨l.1, lt_of_lt_of_le l.2 hm⟩) ∘
        (fun X : Fin K → Fin T → ℝ => X i)) = _
  rw [← Measure.map_map hmeas_inner (measurable_pi_apply i), hcoord.map_eq,
    stream_signed_prefix_sum_law (μ i) b m hm]

lemma decide_nonneg_ne_implies_mul_le_zero {y : ℝ} {b : Bool} (hne : decide (0 ≤ y) ≠ b) :
    signVal b * y ≤ 0 := by
  cases b
  · simp only [signVal, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
    by_contra hgt; push_neg at hgt
    have hlt : ¬ (0 ≤ y) := by linarith
    simp [hlt] at hne
  · simp only [signVal, ↓reduceIte, one_mul]
    by_contra hgt; push_neg at hgt
    have hge : 0 ≤ y := le_of_lt hgt
    simp [hge] at hne

-- Inductive invariants for seqCertPolicyMain under K-stream execution (universe-polymorphic)
lemma seqCertMain_invariants.{u} {K T : ℕ} (hK : 2 ≤ K) (s : SignVec K) (hT : (K + 1) ^ 2 ≤ T)
    (X : Fin K → Fin T → ℝ) :
    let Pol := seqCertPolicyMain.{u} hK s T
    let ω := runStreams Pol (PUnit.unit, X)
    let st : ∀ (k : ℕ), k ≤ T → Fin K × (Fin K → ℝ) := fun k hk =>
      certRun hK s T k (prefixProj k hk ω.2)
    ∀ (k : ℕ) (hk : k ≤ T),
      (∀ i : Fin K, (st k hk).2 i = streamSum X i (pullCountUpTo Pol k hk i ω) (pullCountUpTo_le_T Pol k hk i ω)) ∧
      (∑ i : Fin K, pullCountUpTo Pol k hk i ω = k) ∧
      (k ≤ certBT K T →
        (∀ i : Fin K, i.1 < (st k hk).1.1 →
          1 ≤ pullCountUpTo Pol k hk i ω ∧
          certDelta T ≤ signVal (s i) * streamSum X i (pullCountUpTo Pol k hk i ω) (pullCountUpTo_le_T Pol k hk i ω) ∧
          signVal (s i) * streamSum X i (pullCountUpTo Pol k hk i ω - 1)
            (le_trans (Nat.sub_le _ _) (pullCountUpTo_le_T Pol k hk i ω)) < certDelta T) ∧
        ((st k hk).1.1 + 1 < K →
          signVal (s (st k hk).1) * streamSum X (st k hk).1
            (pullCountUpTo Pol k hk (st k hk).1 ω) (pullCountUpTo_le_T Pol k hk _ ω) < certDelta T) ∧
        (∀ i : Fin K, (st k hk).1.1 < i.1 → pullCountUpTo Pol k hk i ω = 0)) ∧
      (∀ hB : certBT K T ≤ k, (st k hk).1 = (st (certBT K T) (le_trans hB hk)).1) := by
  intro Pol ω st
  have hDelta_pos : 0 < certDelta T := by
    have : 0 < T := lt_of_lt_of_le (by positivity : 0 < (K + 1) ^ 2) hT
    exact Real.rpow_pos_of_pos (by exact_mod_cast this) _
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; have hc0 : pullCountUpTo Pol 0 hk i ω = 0 := by simp [pullCountUpTo]
      simp [st, certRun, hc0, streamSum_zero]
    · simp [pullCountUpTo]
    · intro _
      refine ⟨fun i hi => by simp [st, certRun] at hi, fun _ => ?_, fun i _ => by simp [pullCountUpTo]⟩
      have hc0 : pullCountUpTo Pol 0 hk (st 0 hk).1 ω = 0 := by simp [pullCountUpTo]
      simp only [hc0, streamSum_zero, mul_zero]; exact hDelta_pos
    · intro hB; have := certBT_spec hK hT; omega
  | succ k ih =>
    intro hk
    have hkle : k ≤ T := Nat.le_of_succ_le hk
    obtain ⟨ih_sum, ih_tot, ih_p1, ih_p2⟩ := ih hkle
    let tk : Fin T := ⟨k, hk⟩
    let arm_k : Fin K := Pol.armAt tk ω
    have harm_k_def : arm_k = certArmAt hK T k (st k hkle).1 := rfl
    have hst_succ : st (k + 1) hk = certStep hK s T k (st k hkle) (ω.2 tk) := rfl
    have hcnt_succ : ∀ i : Fin K,
        pullCountUpTo Pol (k + 1) hk i ω = pullCountUpTo Pol k hkle i ω + (if arm_k = i then 1 else 0) := by
      intro i; unfold pullCountUpTo
      have hsum : ∀ (n : ℕ) (hn : n ≤ T),
          (Finset.univ.filter (fun t : Fin n => Pol.armAt ⟨t.1, lt_of_lt_of_le t.2 hn⟩ ω = i)).card =
          ∑ t : Fin n, if Pol.armAt ⟨t.1, lt_of_lt_of_le t.2 hn⟩ ω = i then 1 else 0 := fun n hn => by
        simp [Finset.sum_boole]
      rw [hsum (k + 1) hk, hsum k hkle, Fin.sum_univ_castSucc]; rfl
    have hobs_k : ω.2 tk = X arm_k ⟨pullCountUpTo Pol k hkle arm_k ω,
        lt_of_le_of_lt (pullCountUpTo_le Pol k hkle arm_k ω) hk⟩ := by
      have h := runStreams_apply_t Pol PUnit.unit X tk; dsimp only at h; rw [h]
      congr 1; apply Fin.ext; dsimp only [pullCountUpTo]
      refine Finset.card_bij (fun (s : Fin T) hs => (⟨s.1, (Finset.mem_filter.mp hs).2.1⟩ : Fin k)) ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hs.2
      · intro s₁ _ s₂ _ heq; exact Fin.ext (congrArg (Fin.val (n := k)) heq)
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact ⟨⟨s.1, lt_of_lt_of_le s.2 hkle⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2, hs⟩, rfl⟩
    have hsum_succ : ∀ i : Fin K,
        (st (k + 1) hk).2 i = streamSum X i (pullCountUpTo Pol (k + 1) hk i ω) (pullCountUpTo_le_T Pol (k + 1) hk i ω) := by
      intro i; rw [hst_succ]; unfold certStep; dsimp only; rw [← harm_k_def]
      by_cases hi : i = arm_k
      · subst hi; simp only [Function.update_self, hcnt_succ arm_k, ↓reduceIte]
        rw [ih_sum arm_k, hobs_k, streamSum_succ]
      · simp only [Function.update_of_ne hi, hcnt_succ i, Ne.symm hi, ↓reduceIte, add_zero]
        exact ih_sum i
    have htot_succ : ∑ i : Fin K, pullCountUpTo Pol (k + 1) hk i ω = k + 1 := by
      simp_rw [hcnt_succ]; rw [Finset.sum_add_distrib, ih_tot]
      have h1 : ∑ i : Fin K, (if arm_k = i then (1 : ℕ) else 0) = 1 := by
        simp [Finset.sum_ite_eq]
      rw [h1]
    have hp1_succ : k + 1 ≤ certBT K T →
        (∀ i : Fin K, i.1 < (st (k + 1) hk).1.1 →
          1 ≤ pullCountUpTo Pol (k + 1) hk i ω ∧
          certDelta T ≤ signVal (s i) * streamSum X i (pullCountUpTo Pol (k + 1) hk i ω) (pullCountUpTo_le_T Pol (k + 1) hk i ω) ∧
          signVal (s i) * streamSum X i (pullCountUpTo Pol (k + 1) hk i ω - 1)
            (le_trans (Nat.sub_le _ _) (pullCountUpTo_le_T Pol (k + 1) hk i ω)) < certDelta T) ∧
        ((st (k + 1) hk).1.1 + 1 < K →
          signVal (s (st (k + 1) hk).1) * streamSum X (st (k + 1) hk).1
            (pullCountUpTo Pol (k + 1) hk (st (k + 1) hk).1 ω) (pullCountUpTo_le_T Pol (k + 1) hk _ ω) < certDelta T) ∧
        (∀ i : Fin K, (st (k + 1) hk).1.1 < i.1 → pullCountUpTo Pol (k + 1) hk i ω = 0) := by
      intro hkB
      have hk_lt_B : k < certBT K T := Nat.lt_of_succ_le hkB
      obtain ⟨ih_lt, ih_eq, ih_gt⟩ := ih_p1 (Nat.le_of_lt hk_lt_B)
      have harm_is_r : arm_k = (st k hkle).1 := by rw [harm_k_def]; unfold certArmAt; simp [hk_lt_B]
      have hnew_sum_r := hsum_succ (st k hkle).1
      have hstep_r : (st (k + 1) hk).1 =
          if h : k < certBT K T ∧ (st k hkle).1.1 + 1 < K ∧
            certDelta T ≤ signVal (s (st k hkle).1) * (st (k + 1) hk).2 (st k hkle).1 then
            ⟨(st k hkle).1.1 + 1, h.2.1⟩
          else (st k hkle).1 := rfl
      by_cases hcert : (st k hkle).1.1 + 1 < K ∧
          certDelta T ≤ signVal (s (st k hkle).1) * (st (k + 1) hk).2 (st k hkle).1
      · have hr_adv : (st (k + 1) hk).1 = ⟨(st k hkle).1.1 + 1, hcert.1⟩ := by
          rw [hstep_r, dif_pos ⟨hk_lt_B, hcert.1, hcert.2⟩]
        refine ⟨?_, ?_, ?_⟩
        · intro i hi; rw [hr_adv] at hi; dsimp only at hi
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
          · have hc : pullCountUpTo Pol (k + 1) hk i ω = pullCountUpTo Pol k hkle i ω := by
              simp [hcnt_succ i, harm_is_r, Fin.ne_of_gt hlt]
            simpa [hc] using ih_lt i hlt
          · have hi_eq : i = (st k hkle).1 := Fin.ext heq; subst hi_eq
            have hc : pullCountUpTo Pol (k + 1) hk (st k hkle).1 ω = pullCountUpTo Pol k hkle (st k hkle).1 ω + 1 := by
              simp [hcnt_succ, harm_is_r]
            refine ⟨by omega, by rw [← hnew_sum_r]; exact hcert.2, ?_⟩
            have hsub1 : pullCountUpTo Pol (k + 1) hk (st k hkle).1 ω - 1 = pullCountUpTo Pol k hkle (st k hkle).1 ω := by omega
            simpa [hsub1] using ih_eq hcert.1
        · intro _
          have hgt : (st k hkle).1.1 < (st (k + 1) hk).1.1 := by rw [hr_adv]; dsimp only; omega
          have hc0 : pullCountUpTo Pol (k + 1) hk (st (k + 1) hk).1 ω = 0 := by
            rw [hcnt_succ, if_neg (by rw [harm_is_r]; exact Fin.ne_of_lt hgt), add_zero, ih_gt _ hgt]
          simpa [hc0, streamSum_zero] using hDelta_pos
        · intro i hi; rw [hr_adv] at hi; dsimp only at hi
          have hgt : (st k hkle).1.1 < i.1 := by omega
          rw [hcnt_succ, if_neg (by rw [harm_is_r]; exact Fin.ne_of_lt hgt), add_zero, ih_gt i hgt]
      · have hr_stay : (st (k + 1) hk).1 = (st k hkle).1 := by
          rw [hstep_r, dif_neg (fun h => hcert ⟨h.2.1, h.2.2⟩)]
        refine ⟨?_, ?_, ?_⟩
        · intro i hi; rw [hr_stay] at hi
          have hc : pullCountUpTo Pol (k + 1) hk i ω = pullCountUpTo Pol k hkle i ω := by
            simp [hcnt_succ i, harm_is_r, Fin.ne_of_gt hi]
          simpa [hc] using ih_lt i hi
        · intro hltK; rw [hr_stay] at hltK ⊢
          have hlt_D : ¬ (certDelta T ≤ signVal (s (st k hkle).1) * (st (k + 1) hk).2 (st k hkle).1) :=
            fun hge => hcert ⟨hltK, hge⟩
          push_neg at hlt_D; rwa [← hnew_sum_r]
        · intro i hi; rw [hr_stay] at hi
          rw [hcnt_succ, if_neg (by rw [harm_is_r]; exact Fin.ne_of_lt hi), add_zero, ih_gt i hi]
    have hp2_succ : ∀ hB : certBT K T ≤ k + 1,
        (st (k + 1) hk).1 = (st (certBT K T) (le_trans hB hk)).1 := by
      have hst_congr : ∀ {a b : ℕ} (ha : a ≤ T) (hb : b ≤ T), a = b → (st a ha).1 = (st b hb).1 := by
        rintro a _ ha hb rfl; rfl
      intro hB
      rcases Nat.eq_or_lt_of_le hB with heq | hlt
      · exact hst_congr hk (le_trans hB hk) heq.symm
      · have hBk : certBT K T ≤ k := Nat.lt_succ_iff.mp hlt
        have hstay : (st (k + 1) hk).1 = (st k hkle).1 := by
          rw [hst_succ]; unfold certStep; dsimp only; rw [dif_neg (fun h => not_lt.mpr hBk h.1)]
        rw [hstay, ih_p2 hBk]
    exact ⟨hsum_succ, htot_succ, hp1_succ, hp2_succ⟩

lemma seqCertMain_phase2_counts.{u} {K T : ℕ} (hK : 2 ≤ K) (s : SignVec K) (hT : (K + 1) ^ 2 ≤ T)
    (X : Fin K → Fin T → ℝ) :
    let Pol := seqCertPolicyMain.{u} hK s T
    let ω := runStreams Pol (PUnit.unit, X)
    let rEnd : Fin K := (certRun hK s T T ω.2).1
    (rEnd = (certRun hK s T (certBT K T) (prefixProj (certBT K T) (Nat.sub_le T _) ω.2)).1) ∧
    (∀ i : Fin K, i.1 < rEnd.1 →
      pullCountUpTo Pol T le_rfl i ω = pullCountUpTo Pol (certBT K T) (Nat.sub_le T _) i ω) ∧
    (∀ i : Fin K, rEnd.1 ≤ i.1 → Nat.sqrt T ≤ pullCountUpTo Pol T le_rfl i ω) := by
  intro Pol ω rEnd
  have hspec := certBT_spec hK hT
  have hBT_le : certBT K T ≤ T := Nat.sub_le T _
  have hinv := seqCertMain_invariants.{u} hK s hT X
  have hr_eq : rEnd = (certRun hK s T (certBT K T) (prefixProj (certBT K T) hBT_le ω.2)).1 :=
    (hinv T le_rfl).2.2.2 hBT_le
  have harm_phase2 : ∀ (t : Fin T), certBT K T ≤ t.1 →
      Pol.armAt t ω = ⟨min (rEnd.1 + (t.1 - certBT K T) / Nat.sqrt T) (K - 1), by omega⟩ := by
    intro t htB
    have hr_t : (certRun hK s T t.1 (prefixOf t ω.2)).1 = rEnd := by
      rw [hr_eq]; exact (hinv t.1 (Nat.le_of_lt t.2)).2.2.2 htB
    change certArmAt hK T t.1 (certRun hK s T t.1 (prefixOf t ω.2)).1 = _
    rw [hr_t]; unfold certArmAt; rw [if_neg (not_lt.mpr htB)]
  refine ⟨hr_eq, ?_, ?_⟩
  · intro i hi; unfold pullCountUpTo
    refine Finset.card_bij (fun (t : Fin T) ht =>
        (⟨t.1, by
          by_contra hge; push_neg at hge
          have hm := (Finset.mem_filter.mp ht).2
          rw [harm_phase2 t hge] at hm
          have hval : min (rEnd.1 + (t.1 - certBT K T) / Nat.sqrt T) (K - 1) = i.1 :=
            congrArg (Fin.val (n := K)) hm
          have hle_min : rEnd.1 ≤ min (rEnd.1 + (t.1 - certBT K T) / Nat.sqrt T) (K - 1) :=
            le_min (Nat.le_add_right _ _) (by omega)
          omega⟩ : Fin (certBT K T))) ?_ ?_ ?_
    · intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
    · intro t₁ _ t₂ _ heq; exact Fin.ext (congrArg (Fin.val (n := certBT K T)) heq)
    · intro t ht; exact ⟨⟨t.1, lt_of_lt_of_le t.2 hBT_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩, rfl⟩
  · intro i hi
    let rT : ℕ := Nat.sqrt T
    have hrT_pos : 0 < rT := by omega
    have hcard : (Finset.univ : Finset (Fin rT)).card ≤ pullCountUpTo Pol T le_rfl i ω := by
      refine Finset.card_le_card_of_injOn
        (fun m : Fin rT => (⟨certBT K T + (i.1 - rEnd.1) * rT + m.1, by
          have h2 : (i.1 - rEnd.1) * rT + rT ≤ K * rT := by
            calc (i.1 - rEnd.1) * rT + rT = ((i.1 - rEnd.1) + 1) * rT := by ring
              _ ≤ K * rT := Nat.mul_le_mul_right rT (by omega)
          have h3 : m.1 < rT := m.2
          have hBT_sum : certBT K T + K * rT = T := hspec.2.2
          omega⟩ : Fin T)) ?_ ?_
      · intro m _
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [harm_phase2 _ (by dsimp only; omega)]
        apply Fin.ext; dsimp only
        have hsub : certBT K T + (i.1 - rEnd.1) * rT + m.1 - certBT K T = (i.1 - rEnd.1) * rT + m.1 := by omega
        rw [hsub, Nat.mul_comm, Nat.mul_add_div hrT_pos, Nat.div_eq_of_lt m.2, add_zero]
        omega
      · intro m₁ _ m₂ _ heq
        have hv := congrArg (Fin.val (n := T)) heq; dsimp only at hv; exact Fin.ext (by omega)
    simpa [rT] using hcard

lemma seqCertMain_streamErrorProb_eq.{u} {K T : ℕ} (hK : 2 ≤ K) (s : SignVec K) (μ : Fin K → ℝ) :
    (seqCertPolicyMain.{u} hK s T).errorProb μ =
      (streamProdMeasure (T := T) μ
        {X | (seqCertPolicyMain.{u} hK s T).recommend
          (runStreams (seqCertPolicyMain.{u} hK s T) (PUnit.unit, X)) ≠ trueSign μ}).toReal := by
  rw [← streamErrorProb_eq_errorProb]
  unfold Policy.streamErrorProb streamMeasure
  congr 1
  have hset : {p : (seqCertPolicyMain.{u} hK s T).Ω₀ × (Fin K → Fin T → ℝ) |
      (seqCertPolicyMain.{u} hK s T).recommend (runStreams (seqCertPolicyMain.{u} hK s T) p) ≠ trueSign μ} =
      Set.univ ×ˢ {X | (seqCertPolicyMain.{u} hK s T).recommend
        (runStreams (seqCertPolicyMain.{u} hK s T) (PUnit.unit, X)) ≠ trueSign μ} := by
    ext ⟨⟨⟩, X⟩; simp
  rw [hset, Measure.prod_prod]
  change (Measure.dirac PUnit.unit) Set.univ * _ = _
  simp

-- Error probability bound for seqCertPolicyMain (Part 1: Consistency)
lemma seqCertMain_errorProb_consistency_bound.{u} {K T : ℕ} (hK : 2 ≤ K) (s : SignVec K)
    (hT : (K + 1) ^ 2 ≤ T) {μ : Fin K → ℝ} (hμ : Admissible μ) :
    (seqCertPolicyMain.{u} hK s T).errorProb μ ≤
      (K : ℝ) * (T : ℝ) * Real.exp (-Real.sqrt (T : ℝ) / 2) +
      (K : ℝ) * ((T : ℝ) + 1) * Real.exp (-(Nat.sqrt T : ℝ) * minSq (by omega) μ / 2) := by
  let Pol := seqCertPolicyMain.{u} hK s T
  have hTpos : (0 : ℝ) < (T : ℝ) := by
    have : 0 < T := lt_of_lt_of_le (by positivity : 0 < (K + 1) ^ 2) hT
    exact_mod_cast this
  rw [seqCertMain_streamErrorProb_eq.{u} hK s μ]
  let errX : Set (Fin K → Fin T → ℝ) := {X | Pol.recommend (runStreams Pol (PUnit.unit, X)) ≠ trueSign μ}
  let rT : ℕ := Nat.sqrt T
  have hspec := certBT_spec hK hT
  have hrT_pos : 0 < rT := by omega
  let E_false : Fin K → Fin T → Set (Fin K → Fin T → ℝ) := fun i n =>
    if s i ≠ trueSign μ i then
      {X | certDelta T ≤ signVal (s i) * streamSum X i (n.1 + 1) (Nat.succ_le_of_lt n.2)}
    else ∅
  let E_uncert : Fin K → Fin (T + 1) → Set (Fin K → Fin T → ℝ) := fun i n =>
    if rT ≤ n.1 then
      {X | signVal (trueSign μ i) * streamSum X i n.1 (Nat.le_of_lt_succ n.2) ≤ 0}
    else ∅
  have herr_sub : errX ⊆
      (⋃ i : Fin K, ⋃ n : Fin T, E_false i n) ∪ (⋃ i : Fin K, ⋃ n : Fin (T + 1), E_uncert i n) := by
    intro X hX
    have hinv := seqCertMain_invariants.{u} hK s hT X
    have hp2 := seqCertMain_phase2_counts.{u} hK s hT X
    have hne_i : ∃ i : Fin K, Pol.recommend (runStreams Pol (PUnit.unit, X)) i ≠ trueSign μ i := by
      by_contra hall; push_neg at hall; exact hX (funext hall)
    obtain ⟨i, hi⟩ := hne_i
    let ω := runStreams Pol (PUnit.unit, X)
    let rEnd : Fin K := (certRun hK s T T ω.2).1
    by_cases hcert : i.1 < rEnd.1
    · left
      have hsi_ne : s i ≠ trueSign μ i := by
        have hrec_i : Pol.recommend ω i = s i := by change (if i.1 < rEnd.1 then s i else _) = s i; rw [if_pos hcert]
        rwa [← hrec_i]
      have hBT_le : certBT K T ≤ T := Nat.sub_le T _
      obtain ⟨hcnt_ge1, hsum_ge, _⟩ := (hinv (certBT K T) hBT_le).2.2.1 le_rfl |>.1 i (by rw [← hp2.1]; exact hcert)
      let cnt_i := pullCountUpTo Pol (certBT K T) hBT_le i ω
      have hcnt_pos : 1 ≤ cnt_i := hcnt_ge1
      have hcnt_leT : cnt_i ≤ T := pullCountUpTo_le_T Pol (certBT K T) hBT_le i ω
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨cnt_i - 1, by omega⟩, ?_⟩⟩
      simp only [E_false, if_pos hsi_ne, Set.mem_setOf_eq]
      have hadd1 : cnt_i - 1 + 1 = cnt_i := by omega
      simpa [hadd1] using hsum_ge
    · right
      have hrec_i : Pol.recommend ω i = decide (0 ≤ (certRun hK s T T ω.2).2 i) := by
        change (if i.1 < rEnd.1 then s i else decide (0 ≤ (certRun hK s T T ω.2).2 i)) = _; rw [if_neg hcert]
      let cnt_i := pullCountUpTo Pol T le_rfl i ω
      have hcnt_leT : cnt_i ≤ T := pullCountUpTo_le_T Pol T le_rfl i ω
      have hge_rT : rT ≤ cnt_i := hp2.2.2 i (not_lt.mp hcert)
      have hsum_eq : (certRun hK s T T ω.2).2 i = streamSum X i cnt_i hcnt_leT := (hinv T le_rfl).1 i
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨cnt_i, Nat.lt_succ_of_le hcnt_leT⟩, ?_⟩⟩
      simp only [E_uncert, if_pos hge_rT, Set.mem_setOf_eq]
      rw [← hsum_eq]
      exact decide_nonneg_ne_implies_mul_le_zero (by rwa [← hrec_i])
  have hfalse_bd : ∀ (i : Fin K) (n : Fin T),
      (streamProdMeasure (T := T) μ (E_false i n)).toReal ≤ Real.exp (-Real.sqrt (T : ℝ) / 2) := by
    intro i n; unfold E_false; split_ifs with hne
    · let m : ℕ := n.1 + 1
      have hm_le : m ≤ T := Nat.succ_le_of_lt n.2
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos n.1
      let W : (Fin K → Fin T → ℝ) → ℝ := fun X => signVal (s i) * streamSum X i m hm_le
      have hW_law : (streamProdMeasure (T := T) μ).map W = gaussianReal ((m : ℝ) * (-|μ i|)) (m : ℝ≥0) := by
        rw [streamProdMeasure_signed_sum_law μ i (s i) m hm_le, signVal_ne_trueSign_mul (hμ i) hne]
      let Z : (Fin K → Fin T → ℝ) → ℝ := fun X => W X + (m : ℝ) * |μ i|
      have hZ_law : (streamProdMeasure (T := T) μ).map Z = gaussianReal 0 (m : ℝ≥0) := by
        have hW_meas := aemeasurable_of_map_neZero (by rw [hW_law]; infer_instance)
        change (streamProdMeasure (T := T) μ).map ((fun y => y + (m : ℝ) * |μ i|) ∘ W) = _
        rw [← AEMeasurable.map_map_of_aemeasurable (measurable_id'.add measurable_const).aemeasurable hW_meas,
          hW_law, gaussianReal_map_add_const]; congr 1; ring
      let u : ℝ := certDelta T + (m : ℝ) * |μ i|
      have hset_eq : {X | certDelta T ≤ W X} = {X | u ≤ Z X} := by
        ext X; simp only [Set.mem_setOf_eq, u, Z]; constructor <;> intro h <;> linarith
      rw [hset_eq]
      refine (gaussian_chernoff_ge (v := (m : ℝ≥0)) (by exact_mod_cast hm_pos) hZ_law
        (by have : 0 < certDelta T := Real.rpow_pos_of_pos hTpos _; positivity)).trans (Real.exp_le_exp.mpr ?_)
      have hΔ2 : (certDelta T) ^ 2 = (T : ℝ) * Real.sqrt (T : ℝ) := by
        unfold certDelta
        calc ((T : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = (T : ℝ) ^ (((3 : ℝ) / 4) * (2 : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hTpos)]; norm_num
          _ = (T : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2) := by norm_num
          _ = (T : ℝ) ^ (1 : ℝ) * (T : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_add hTpos _ _
          _ = (T : ℝ) * Real.sqrt (T : ℝ) := by rw [Real.rpow_one, ← Real.sqrt_eq_rpow]
      have hu2 : (T : ℝ) * Real.sqrt (T : ℝ) ≤ u ^ 2 := by
        rw [← hΔ2]
        have h1 : certDelta T ≤ u := by dsimp only [u]; linarith [mul_nonneg (le_of_lt hm_pos) (abs_nonneg (μ i))]
        have h2 : 0 ≤ certDelta T := le_of_lt (Real.rpow_pos_of_pos hTpos _)
        nlinarith
      have hfrac : Real.sqrt (T : ℝ) / 2 ≤ u ^ 2 / (2 * ((m : ℝ≥0) : ℝ)) := by
        push_cast; rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
        have hm_le_T : (m : ℝ) ≤ (T : ℝ) := by exact_mod_cast hm_le
        nlinarith [Real.sqrt_nonneg (T : ℝ)]
      rw [neg_div, neg_div]; linarith
    · simp [le_of_lt (Real.exp_pos _)]
  have huncert_bd : ∀ (i : Fin K) (n : Fin (T + 1)),
      (streamProdMeasure (T := T) μ (E_uncert i n)).toReal ≤
        Real.exp (-(rT : ℝ) * minSq (by omega) μ / 2) := by
    intro i n; unfold E_uncert; split_ifs with hge
    · let m : ℕ := n.1
      have hm_le : m ≤ T := Nat.le_of_lt_succ n.2
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le hrT_pos hge)
      let W : (Fin K → Fin T → ℝ) → ℝ := fun X => signVal (trueSign μ i) * streamSum X i m hm_le
      have hW_law : (streamProdMeasure (T := T) μ).map W = gaussianReal ((m : ℝ) * |μ i|) (m : ℝ≥0) := by
        rw [streamProdMeasure_signed_sum_law μ i (trueSign μ i) m hm_le, signVal_trueSign_mul μ i]
      let Z : (Fin K → Fin T → ℝ) → ℝ := fun X => W X - (m : ℝ) * |μ i|
      have hZ_law : (streamProdMeasure (T := T) μ).map Z = gaussianReal 0 (m : ℝ≥0) := by
        have hW_meas := aemeasurable_of_map_neZero (by rw [hW_law]; infer_instance)
        change (streamProdMeasure (T := T) μ).map ((fun y => y - (m : ℝ) * |μ i|) ∘ W) = _
        rw [← AEMeasurable.map_map_of_aemeasurable (measurable_id'.sub measurable_const).aemeasurable hW_meas,
          hW_law, gaussianReal_map_sub_const, sub_self]
      let u : ℝ := (m : ℝ) * |μ i|
      have hset_eq : {X | W X ≤ 0} = {X | Z X ≤ -u} := by
        ext X; simp only [Set.mem_setOf_eq, u, Z]; constructor <;> intro h <;> linarith
      rw [hset_eq]
      refine (gaussian_chernoff_le (v := (m : ℝ≥0)) (by exact_mod_cast hm_pos) hZ_law
        (mul_nonneg (le_of_lt hm_pos) (abs_nonneg _))).trans (Real.exp_le_exp.mpr ?_)
      have hid : -u ^ 2 / (2 * ((m : ℝ≥0) : ℝ)) = -(m : ℝ) * (μ i) ^ 2 / 2 := by
        dsimp only [u]; push_cast; rw [mul_pow, sq_abs]; field_simp [ne_of_gt hm_pos]
      rw [hid]
      have hprod := mul_le_mul (by exact_mod_cast hge : (rT : ℝ) ≤ (m : ℝ))
        (minSq_le (by omega) μ i) (minSq_nonneg (by omega) μ) (le_of_lt hm_pos)
      linarith
    · simp [le_of_lt (Real.exp_pos _)]
  have hunion : streamProdMeasure (T := T) μ errX ≤
      (∑ i : Fin K, ∑ n : Fin T, streamProdMeasure (T := T) μ (E_false i n)) +
      (∑ i : Fin K, ∑ n : Fin (T + 1), streamProdMeasure (T := T) μ (E_uncert i n)) := by
    refine (measure_mono herr_sub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum (fun i _ => measure_iUnion_fintype_le _ _))
    · exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum (fun i _ => measure_iUnion_fintype_le _ _))
  have hfin1 : (∑ i : Fin K, ∑ n : Fin T, streamProdMeasure (T := T) μ (E_false i n)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _))
  have hfin2 : (∑ i : Fin K, ∑ n : Fin (T + 1), streamProdMeasure (T := T) μ (E_uncert i n)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _))
  calc (streamProdMeasure (T := T) μ errX).toReal
      ≤ ((∑ i : Fin K, ∑ n : Fin T, streamProdMeasure (T := T) μ (E_false i n)) +
         (∑ i : Fin K, ∑ n : Fin (T + 1), streamProdMeasure (T := T) μ (E_uncert i n))).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hunion
    _ = (∑ i : Fin K, ∑ n : Fin T, (streamProdMeasure (T := T) μ (E_false i n)).toReal) +
        (∑ i : Fin K, ∑ n : Fin (T + 1), (streamProdMeasure (T := T) μ (E_uncert i n)).toReal) := by
        rw [ENNReal.toReal_add hfin1 hfin2,
          ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _)),
          ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _))]
        congr 1 <;> refine Finset.sum_congr rfl (fun _ _ => ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _))
    _ ≤ (∑ _i : Fin K, ∑ _n : Fin T, Real.exp (-Real.sqrt (T : ℝ) / 2)) +
        (∑ _i : Fin K, ∑ _n : Fin (T + 1), Real.exp (-(rT : ℝ) * minSq (by omega) μ / 2)) :=
        add_le_add (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun n _ => hfalse_bd i n)))
          (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun n _ => huncert_bd i n)))
    _ = (K : ℝ) * (T : ℝ) * Real.exp (-Real.sqrt (T : ℝ) / 2) +
        (K : ℝ) * ((T : ℝ) + 1) * Real.exp (-(Nat.sqrt T : ℝ) * minSq (by omega) μ / 2) := by
        simp [rT, mul_assoc]

-- Proposition 4.2 Part 1: Consistency of seqCertFamily on all admissible μ
theorem seqCertFamily_consistent.{u} {K : ℕ} (hK : 2 ≤ K) (s : SignVec K) :
    Consistent (seqCertFamily.{u} hK s) := by
  intro μ hμ
  have hmin_pos : 0 < minSq (by omega) μ := minSq_pos (by omega) hμ
  let hi : ℕ → ℝ := fun T =>
    (K : ℝ) * (T : ℝ) * Real.exp (-Real.sqrt (T : ℝ) / 2) +
    (K : ℝ) * (2 * (T : ℝ)) * Real.exp (-(minSq (by omega) μ / 4) * Real.sqrt (T : ℝ))
  have hhi_tend : Tendsto hi atTop (nhds 0) := by
    have h1 := (tendsto_nat_mul_exp_neg_sqrt (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (K : ℝ)
    have h2 := (tendsto_nat_mul_exp_neg_sqrt (div_pos hmin_pos (by norm_num : (0 : ℝ) < 4))).const_mul (2 * (K : ℝ))
    rw [mul_zero] at h1 h2
    have heq : hi = fun T : ℕ => (K : ℝ) * ((T : ℝ) * Real.exp (-(1 / 2 : ℝ) * Real.sqrt (T : ℝ))) +
        (2 * (K : ℝ)) * ((T : ℝ) * Real.exp (-(minSq (by omega) μ / 4) * Real.sqrt (T : ℝ))) := by
      funext T; dsimp only [hi]
      rw [show -Real.sqrt (T : ℝ) / 2 = -(1 / 2 : ℝ) * Real.sqrt (T : ℝ) by ring]; ring
    rw [heq]; simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_tend
    (Eventually.of_forall (fun T => by split_ifs; exact Policy.errorProb_nonneg _ _; exact le_rfl)) ?_
  filter_upwards [eventually_ge_atTop ((K + 1) ^ 2)] with T hT
  have hKT : K ≤ T := by nlinarith
  rw [dif_pos hKT]; unfold seqCertFamily; rw [if_pos hT]
  refine (seqCertMain_errorProb_consistency_bound.{u} hK s hT hμ).trans ?_
  dsimp only [hi]
  have hTge4 : 4 ≤ T := by nlinarith
  have hT1 : (T : ℝ) + 1 ≤ 2 * (T : ℝ) := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
    linarith
  have hsqrt_half : Real.sqrt (T : ℝ) / 2 ≤ (Nat.sqrt T : ℝ) := by
    have hlt : T < (Nat.sqrt T + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt T
    have hreal : Real.sqrt (T : ℝ) ≤ (Nat.sqrt T : ℝ) + 1 := by
      calc Real.sqrt (T : ℝ) ≤ Real.sqrt (((Nat.sqrt T + 1 : ℕ) : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by exact_mod_cast le_of_lt hlt)
        _ = (Nat.sqrt T : ℝ) + 1 := by rw [Real.sqrt_sq (by positivity)]; push_cast; rfl
    have hge2 : (2 : ℝ) ≤ (Nat.sqrt T : ℝ) := by exact_mod_cast (Nat.le_sqrt.mpr (by omega) : 2 ≤ Nat.sqrt T)
    linarith
  have hexp_le : Real.exp (-(Nat.sqrt T : ℝ) * minSq (by omega) μ / 2) ≤
      Real.exp (-(minSq (by omega) μ / 4) * Real.sqrt (T : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hterm2 := mul_le_mul (mul_le_mul_of_nonneg_left hT1 (Nat.cast_nonneg K)) hexp_le
    (le_of_lt (Real.exp_pos _)) (by positivity)
  linarith

-- Helper for prefix count-minus-one sum identity in Proposition 4.2 Part 2
lemma prefix_sub_one_sum {K : ℕ} (rEnd : Fin K) (f : Fin K → ℕ)
    (hge1 : ∀ k : Fin (rEnd.1 + 1), k.1 < rEnd.1 → 1 ≤ f ⟨k.1, lt_of_lt_of_le k.2 (Nat.succ_le_of_lt rEnd.2)⟩)
    (hzero : ∀ i : Fin K, rEnd.1 < i.1 → f i = 0) :
    (∑ k : Fin (rEnd.1 + 1), if k.1 < rEnd.1 then f ⟨k.1, lt_of_lt_of_le k.2 (Nat.succ_le_of_lt rEnd.2)⟩ - 1 else f rEnd) +
      rEnd.1 = ∑ i : Fin K, f i := by
  have hsplit : ∑ k : Fin (rEnd.1 + 1),
      ((if k.1 < rEnd.1 then f ⟨k.1, lt_of_lt_of_le k.2 (Nat.succ_le_of_lt rEnd.2)⟩ - 1 else f rEnd) +
        if k.1 < rEnd.1 then 1 else 0) =
      ∑ k : Fin (rEnd.1 + 1), f ⟨k.1, lt_of_lt_of_le k.2 (Nat.succ_le_of_lt rEnd.2)⟩ := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs with hk
    · have := hge1 k hk; omega
    · have hkeq : (⟨k.1, lt_of_lt_of_le k.2 (Nat.succ_le_of_lt rEnd.2)⟩ : Fin K) = rEnd := by
        apply Fin.ext; dsimp only; omega
      rw [hkeq, add_zero]
  rw [Finset.sum_add_distrib] at hsplit
  have hones : ∑ k : Fin (rEnd.1 + 1), (if k.1 < rEnd.1 then (1 : ℕ) else 0) = rEnd.1 := by
    rw [Fin.sum_univ_castSucc]; simp
  rw [hones] at hsplit
  rw [hsplit]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun i : Fin K => i.1 < rEnd.1 + 1)))]
  · refine Finset.sum_bij (fun (k : Fin (rEnd.1 + 1)) _ =>
        (⟨k.1, lt_of_lt_of_le k.2 (Nat.succ_le_of_lt rEnd.2)⟩ : Fin K)) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩
    · intro k₁ _ k₂ _ heq; exact Fin.ext (congrArg (Fin.val (n := K)) heq)
    · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  · intro i _ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact hzero i (by omega)

-- Error probability bound for seqCertPolicyMain on its target orthant trueSign μ = s (Part 2)
lemma seqCertMain_errorProb_orthant_bound.{u} {K T : ℕ} (hK : 2 ≤ K) (s : SignVec K)
    (hT : (K + 1) ^ 2 ≤ T) {μ : Fin K → ℝ} (hμ : Admissible μ) (hs : trueSign μ = s) :
    (seqCertPolicyMain.{u} hK s T).errorProb μ ≤
      (K : ℝ) * ((T : ℝ) + 1) ^ K *
        Real.exp (-(1 / 2 : ℝ) * minSq (by omega) μ * ((T : ℝ) - (K : ℝ) * Real.sqrt (T : ℝ) - (K : ℝ)) +
          (∑ i : Fin K, |μ i|) * certDelta T) := by
  let Pol := seqCertPolicyMain.{u} hK s T
  have hTpos : (0 : ℝ) < (T : ℝ) := by
    have : 0 < T := lt_of_lt_of_le (by positivity : 0 < (K + 1) ^ 2) hT
    exact_mod_cast this
  have hDelta_pos : 0 < certDelta T := Real.rpow_pos_of_pos hTpos _
  rw [seqCertMain_streamErrorProb_eq.{u} hK s μ, hs]
  let errX : Set (Fin K → Fin T → ℝ) := {X | Pol.recommend (runStreams Pol (PUnit.unit, X)) ≠ s}
  let Mq : ∀ (q : Fin K), Finset (Fin (q.1 + 1) → Fin (T + 1)) := fun q =>
    Finset.univ.filter (fun m =>
      (T : ℝ) - (K : ℝ) * Real.sqrt (T : ℝ) - (K : ℝ) ≤ ∑ k : Fin (q.1 + 1), ((m k).1 : ℝ))
  let cell : ∀ (q : Fin K), (Fin (q.1 + 1) → Fin (T + 1)) → Set (Fin K → Fin T → ℝ) := fun q m =>
    ⋂ k : Fin (q.1 + 1),
      {X | signVal (s ⟨k.1, lt_of_lt_of_le k.2 (Nat.succ_le_of_lt q.2)⟩) *
        streamSum X ⟨k.1, lt_of_lt_of_le k.2 (Nat.succ_le_of_lt q.2)⟩ (m k).1 (Nat.le_of_lt_succ (m k).2) <
        certDelta T}
  have herr_sub : errX ⊆ ⋃ q : Fin K, ⋃ m ∈ Mq q, cell q m := by
    intro X hX
    have hinv := seqCertMain_invariants.{u} hK s hT X
    have hp2 := seqCertMain_phase2_counts.{u} hK s hT X
    have hBT_le : certBT K T ≤ T := Nat.sub_le T _
    let ω := runStreams Pol (PUnit.unit, X)
    let rEnd : Fin K := (certRun hK s T T ω.2).1
    have hB_inv := hinv (certBT K T) hBT_le
    have hB_p1 := hB_inv.2.2.1 le_rfl
    have hsqrt_le : (Nat.sqrt T : ℝ) ≤ Real.sqrt (T : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt T))]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by simpa [sq] using Nat.sqrt_le T : Nat.sqrt T ^ 2 ≤ T))
    by_cases hr_last : rEnd.1 + 1 < K
    · let cntB : Fin K → ℕ := fun i => pullCountUpTo Pol (certBT K T) hBT_le i ω
      let m : Fin (rEnd.1 + 1) → Fin (T + 1) := fun k =>
        if k.1 < rEnd.1 then ⟨cntB ⟨k.1, lt_of_lt_of_le k.2 (Nat.succ_le_of_lt rEnd.2)⟩ - 1,
          Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _) (pullCountUpTo_le_T Pol (certBT K T) hBT_le _ ω))⟩
        else ⟨cntB rEnd, Nat.lt_succ_of_le (pullCountUpTo_le_T Pol (certBT K T) hBT_le rEnd ω)⟩
      refine Set.mem_iUnion.mpr ⟨rEnd, Set.mem_iUnion₂.mpr ⟨m, ?_, ?_⟩⟩
      · simp only [Mq, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsum_m : (∑ k : Fin (rEnd.1 + 1), (m k).1) + rEnd.1 = certBT K T := by
          have h1 := prefix_sub_one_sum rEnd cntB
            (fun k hk => (hB_p1.1 _ (by rw [← hp2.1]; exact hk)).1)
            (fun i hi => hB_p1.2.2 i (by rw [← hp2.1]; exact hi))
          rw [hB_inv.2.1] at h1
          convert h1 using 2
          refine Finset.sum_congr rfl (fun k _ => by dsimp only [m]; split_ifs <;> rfl)
        have hsum_real : (∑ k : Fin (rEnd.1 + 1), ((m k).1 : ℝ)) + (rEnd.1 : ℝ) = (certBT K T : ℝ) := by
          exact_mod_cast hsum_m
        have hBT_real : (certBT K T : ℝ) + (K : ℝ) * (Nat.sqrt T : ℝ) = (T : ℝ) := by
          exact_mod_cast (certBT_spec hK hT).2.2
        have hr_le_K : (rEnd.1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (le_of_lt rEnd.2)
        nlinarith [hsqrt_le]
      · simp only [cell, Set.mem_iInter, Set.mem_setOf_eq]
        intro k; dsimp only [m]; split_ifs with hk
        · exact (hB_p1.1 _ (by rw [← hp2.1]; exact hk)).2.2
        · have hkeq : (⟨k.1, lt_of_lt_of_le k.2 (Nat.succ_le_of_lt rEnd.2)⟩ : Fin K) = rEnd := by
            apply Fin.ext; dsimp only; omega
          simpa [hkeq, ← hp2.1] using hB_p1.2.1 (by rw [← hp2.1]; exact hr_last)
    · have hr_val : rEnd.1 = K - 1 := by omega
      have hlast_err : Pol.recommend ω ⟨K - 1, by omega⟩ ≠ s ⟨K - 1, by omega⟩ := by
        intro heq; apply hX; funext i
        by_cases hi : i.1 < rEnd.1
        · change (if i.1 < rEnd.1 then s i else _) = s i; rw [if_pos hi]
        · have hi_eq : i = ⟨K - 1, by omega⟩ := by apply Fin.ext; dsimp only; omega
          rwa [hi_eq]
      have hT_inv := hinv T le_rfl
      let cntT : Fin K → ℕ := fun i => pullCountUpTo Pol T le_rfl i ω
      let m : Fin (rEnd.1 + 1) → Fin (T + 1) := fun k =>
        if k.1 < rEnd.1 then ⟨cntT ⟨k.1, lt_of_lt_of_le k.2 (Nat.succ_le_of_lt rEnd.2)⟩ - 1,
          Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _) (pullCountUpTo_le_T Pol T le_rfl _ ω))⟩
        else ⟨cntT rEnd, Nat.lt_succ_of_le (pullCountUpTo_le_T Pol T le_rfl rEnd ω)⟩
      refine Set.mem_iUnion.mpr ⟨rEnd, Set.mem_iUnion₂.mpr ⟨m, ?_, ?_⟩⟩
      · simp only [Mq, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsum_m : (∑ k : Fin (rEnd.1 + 1), (m k).1) + rEnd.1 = T := by
          have h1 := prefix_sub_one_sum rEnd cntT
            (fun k hk => by
              change 1 ≤ pullCountUpTo Pol T le_rfl _ ω
              rw [hp2.2.1 _ hk]
              exact (hB_p1.1 _ (by rw [← hp2.1]; exact hk)).1)
            (fun i hi => by omega)
          rw [hT_inv.2.1] at h1
          convert h1 using 2
          refine Finset.sum_congr rfl (fun k _ => by dsimp only [m]; split_ifs <;> rfl)
        have hsum_real : (∑ k : Fin (rEnd.1 + 1), ((m k).1 : ℝ)) + (rEnd.1 : ℝ) = (T : ℝ) := by
          exact_mod_cast hsum_m
        have hr_le_K : (rEnd.1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (le_of_lt rEnd.2)
        have hKsq : 0 ≤ (K : ℝ) * Real.sqrt (T : ℝ) := by positivity
        linarith
      · simp only [cell, Set.mem_iInter, Set.mem_setOf_eq]
        intro k; dsimp only [m]; split_ifs with hk
        · let ki : Fin K := ⟨k.1, lt_of_lt_of_le k.2 (Nat.succ_le_of_lt rEnd.2)⟩
          have hfreeze : cntT ki =
              pullCountUpTo Pol (certBT K T) hBT_le ki ω := hp2.2.1 ki hk
          change signVal (s ki) * streamSum X ki (cntT ki - 1) _ < certDelta T
          simpa only [hfreeze] using (hB_p1.1 ki (by rw [← hp2.1]; exact hk)).2.2
        · have hkeq : (⟨k.1, lt_of_lt_of_le k.2 (Nat.succ_le_of_lt rEnd.2)⟩ : Fin K) = rEnd := by
            apply Fin.ext; dsimp only; omega
          have hr_eq_last : rEnd = ⟨K - 1, by omega⟩ := Fin.ext hr_val
          have hrec_r : Pol.recommend ω rEnd = decide (0 ≤ (certRun hK s T T ω.2).2 rEnd) := by
            change (if rEnd.1 < rEnd.1 then _ else _) = _; rw [if_neg (lt_irrefl _)]
          have hsum_r : (certRun hK s T T ω.2).2 rEnd =
              streamSum X rEnd (cntT rEnd) (pullCountUpTo_le_T Pol T le_rfl rEnd ω) := hT_inv.1 rEnd
          have hle0 : signVal (s rEnd) * streamSum X rEnd (cntT rEnd) (pullCountUpTo_le_T Pol T le_rfl rEnd ω) ≤ 0 := by
            rw [← hsum_r]
            exact decide_nonneg_ne_implies_mul_le_zero (by rw [← hrec_r, hr_eq_last]; exact hlast_err)
          simpa [hkeq] using lt_of_le_of_lt hle0 hDelta_pos
  have hcell_bd : ∀ (q : Fin K) (m : Fin (q.1 + 1) → Fin (T + 1)), m ∈ Mq q →
      (streamProdMeasure (T := T) μ (cell q m)).toReal ≤
        Real.exp (-(1 / 2 : ℝ) * minSq (by omega) μ * ((T : ℝ) - (K : ℝ) * Real.sqrt (T : ℝ) - (K : ℝ)) +
          (∑ i : Fin K, |μ i|) * certDelta T) := by
    intro q m hm
    have hm_sum : (T : ℝ) - (K : ℝ) * Real.sqrt (T : ℝ) - (K : ℝ) ≤
        ∑ k : Fin (q.1 + 1), ((m k).1 : ℝ) := (Finset.mem_filter.mp hm).2
    let box : Fin K → Set (Fin T → ℝ) := fun i =>
      if hi : i.1 < q.1 + 1 then
        {x : Fin T → ℝ | signVal (s i) *
          (∑ l : Fin (m ⟨i.1, hi⟩).1, x ⟨l.1, lt_of_lt_of_le l.2 (Nat.le_of_lt_succ (m ⟨i.1, hi⟩).2)⟩) <
          certDelta T}
      else Set.univ
    have hcell_eq_box : cell q m = Set.univ.pi box := by
      ext X; simp only [cell, Set.mem_iInter, Set.mem_setOf_eq, Set.mem_univ_pi]
      exact ⟨fun hX i => by unfold box; split_ifs with hi; exact hX ⟨i.1, hi⟩; trivial,
        fun hX k => by simpa [box, k.2] using hX ⟨k.1, lt_of_lt_of_le k.2 (Nat.succ_le_of_lt q.2)⟩⟩
    rw [hcell_eq_box]; unfold streamProdMeasure; rw [Measure.pi_pi, ENNReal.toReal_prod]
    have hfactor : ∀ i : Fin K,
        ((Measure.pi (fun _ : Fin T => gaussianReal (μ i) 1)) (box i)).toReal ≤
          if hi : i.1 < q.1 + 1 then
            Real.exp (-(1 / 2 : ℝ) * ((m ⟨i.1, hi⟩).1 : ℝ) * (μ i) ^ 2 + certDelta T * |μ i|)
          else 1 := by
      intro i; unfold box; split_ifs with hi
      · have hlaw := stream_signed_prefix_sum_law (T := T) (μ i) (s i) (m ⟨i.1, hi⟩).1
          (Nat.le_of_lt_succ (m ⟨i.1, hi⟩).2)
        rw [show signVal (s i) * μ i = |μ i| by rw [← hs]; exact signVal_trueSign_mul μ i] at hlaw
        simpa [sq_abs] using gaussian_linear_shift_lt (m ⟨i.1, hi⟩).1 (abs_pos.mpr (hμ i)) hDelta_pos hlaw
      · simp
    calc ∏ i : Fin K, ((Measure.pi (fun _ : Fin T => gaussianReal (μ i) 1)) (box i)).toReal
        ≤ ∏ i : Fin K, Real.exp (if hi : i.1 < q.1 + 1 then
            -(1 / 2 : ℝ) * ((m ⟨i.1, hi⟩).1 : ℝ) * (μ i) ^ 2 + certDelta T * |μ i| else 0) :=
          Finset.prod_le_prod (fun _ _ => ENNReal.toReal_nonneg) (fun i _ => by
            refine (hfactor i).trans (le_of_eq ?_); split_ifs <;> simp)
      _ = Real.exp (∑ i : Fin K, if hi : i.1 < q.1 + 1 then
            -(1 / 2 : ℝ) * ((m ⟨i.1, hi⟩).1 : ℝ) * (μ i) ^ 2 + certDelta T * |μ i| else 0) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (-(1 / 2 : ℝ) * minSq (by omega) μ * ((T : ℝ) - (K : ℝ) * Real.sqrt (T : ℝ) - (K : ℝ)) +
            (∑ i : Fin K, |μ i|) * certDelta T) := by
          apply Real.exp_le_exp.mpr
          have hle1 : (∑ i : Fin K, if hi : i.1 < q.1 + 1 then
              -(1 / 2 : ℝ) * ((m ⟨i.1, hi⟩).1 : ℝ) * (μ i) ^ 2 + certDelta T * |μ i| else 0) ≤
              ∑ i : Fin K, ((if hi : i.1 < q.1 + 1 then
                -(1 / 2 : ℝ) * minSq (by omega) μ * ((m ⟨i.1, hi⟩).1 : ℝ) else 0) + |μ i| * certDelta T) :=
            Finset.sum_le_sum (fun i _ => by
              split_ifs with hi
              · have := minSq_le (by omega) μ i; have : (0 : ℝ) ≤ ((m ⟨i.1, hi⟩).1 : ℝ) := Nat.cast_nonneg _; nlinarith
              · linarith [mul_nonneg (abs_nonneg (μ i)) (le_of_lt hDelta_pos)])
          rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hle1
          have hsum_eq : (∑ i : Fin K, if hi : i.1 < q.1 + 1 then
              -(1 / 2 : ℝ) * minSq (by omega) μ * ((m ⟨i.1, hi⟩).1 : ℝ) else 0) =
              -(1 / 2 : ℝ) * minSq (by omega) μ * (∑ k : Fin (q.1 + 1), ((m k).1 : ℝ)) := by
            rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun i : Fin K => i.1 < q.1 + 1)))]
            · symm
              refine Finset.sum_bij (fun (k : Fin (q.1 + 1)) _ =>
                  (⟨k.1, lt_of_lt_of_le k.2 (Nat.succ_le_of_lt q.2)⟩ : Fin K)) ?_ ?_ ?_ ?_
              · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩
              · intro k₁ _ k₂ _ heq; exact Fin.ext (congrArg (Fin.val (n := K)) heq)
              · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
              · intro k _; simp [k.2]
            · intro i _ hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
          rw [hsum_eq] at hle1
          nlinarith [minSq_nonneg (by omega) μ]
  have hunion : streamProdMeasure (T := T) μ errX ≤
      ∑ q : Fin K, ∑ m ∈ Mq q, streamProdMeasure (T := T) μ (cell q m) :=
    (measure_mono herr_sub).trans ((measure_iUnion_fintype_le _ _).trans
      (Finset.sum_le_sum (fun _ _ => measure_biUnion_finset_le _ _)))
  have hfin : (∑ q : Fin K, ∑ m ∈ Mq q, streamProdMeasure (T := T) μ (cell q m)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _))
  set B_exp : ℝ := Real.exp (-(1 / 2 : ℝ) * minSq (by omega) μ *
      ((T : ℝ) - (K : ℝ) * Real.sqrt (T : ℝ) - (K : ℝ)) + (∑ i : Fin K, |μ i|) * certDelta T)
  calc (streamProdMeasure (T := T) μ errX).toReal
      ≤ (∑ q : Fin K, ∑ m ∈ Mq q, streamProdMeasure (T := T) μ (cell q m)).toReal :=
        ENNReal.toReal_mono hfin hunion
    _ = ∑ q : Fin K, ∑ m ∈ Mq q, (streamProdMeasure (T := T) μ (cell q m)).toReal := by
        rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _))]
        exact Finset.sum_congr rfl (fun _ _ => ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _))
    _ ≤ ∑ q : Fin K, ((Mq q).card : ℝ) * B_exp := by
        refine Finset.sum_le_sum (fun q _ => (Finset.sum_le_sum (fun m hm => hcell_bd q m hm)).trans_eq (by simp))
    _ ≤ ∑ _q : Fin K, ((T : ℝ) + 1) ^ K * B_exp := by
        refine Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _)))
        have hcard : (Mq q).card ≤ (T + 1) ^ K :=
          ((Finset.card_le_univ _).trans_eq (by simp)).trans
            (Nat.pow_le_pow_right (Nat.succ_pos T) (Nat.succ_le_of_lt q.2))
        simpa using (by exact_mod_cast hcard : ((Mq q).card : ℝ) ≤ (((T + 1) ^ K : ℕ) : ℝ))
    _ = (K : ℝ) * ((T : ℝ) + 1) ^ K * B_exp := by simp [mul_assoc]

-- Proposition 4.2 Part 2: Optimal exponent attainment on the target orthant trueSign μ = s
theorem seqCertFamily_exponent_ge.{u} {K : ℕ} (hK : 2 ≤ K) (s : SignVec K)
    {μ : Fin K → ℝ} (hμ : Admissible μ) (hs : trueSign μ = s) :
    ENNReal.ofReal ((1 / 2 : ℝ) * minSq (by omega) μ) ≤
      exponent (seqCertFamily.{u} hK s) μ := by
  let M : ℝ := ∑ i : Fin K, |μ i|
  let g : ℕ → ℝ := fun T =>
    (1 / 2 : ℝ) * minSq (by omega) μ * (1 - (K : ℝ) / Real.sqrt (T : ℝ) - (K : ℝ) / (T : ℝ)) -
      M * (certDelta T / (T : ℝ)) -
      (Real.log (K : ℝ) / (T : ℝ) + (K : ℝ) * (Real.log ((T : ℝ) + 1) / (T : ℝ)))
  have hg_tend : Tendsto g atTop (nhds ((1 / 2 : ℝ) * minSq (by omega) μ)) := by
    have h1 : Tendsto (fun T : ℕ => (K : ℝ) / Real.sqrt (T : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_sqrt_nat.const_mul (K : ℝ)
    have h2 : Tendsto (fun T : ℕ => (K : ℝ) / (T : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (K : ℝ)
    have h3 : Tendsto (fun T : ℕ => M * (certDelta T / (T : ℝ))) atTop (nhds 0) := by
      simpa [certDelta] using tendsto_rpow_three_quarters_div_nat.const_mul M
    have h4 : Tendsto (fun T : ℕ => Real.log (K : ℝ) / (T : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log (K : ℝ))
    have h5 : Tendsto (fun T : ℕ => (K : ℝ) * (Real.log ((T : ℝ) + 1) / (T : ℝ))) atTop (nhds 0) := by
      simpa using tendsto_log_add_one_div_nat.const_mul (K : ℝ)
    have hmain : Tendsto (fun T : ℕ => (1 / 2 : ℝ) * minSq (by omega) μ *
        (1 - (K : ℝ) / Real.sqrt (T : ℝ) - (K : ℝ) / (T : ℝ)))
        atTop (nhds ((1 / 2 : ℝ) * minSq (by omega) μ)) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).sub h2).const_mul
        ((1 / 2 : ℝ) * minSq (by omega) μ)
    simpa [g] using (hmain.sub h3).sub (h4.add h5)
  refine exponent_ge_of_eventually (seqCertFamily.{u} hK s) μ g ((1 / 2 : ℝ) * minSq (by omega) μ) ?_ hg_tend
  filter_upwards [eventually_ge_atTop ((K + 1) ^ 2)] with T hT hKT
  have hTpos : (0 : ℝ) < (T : ℝ) := by
    have : 0 < T := lt_of_lt_of_le (by positivity : 0 < (K + 1) ^ 2) hT
    exact_mod_cast this
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hTpos
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hbd : (seqCertFamily.{u} hK s T hKT).errorProb μ ≤
      (K : ℝ) * ((T : ℝ) + 1) ^ K *
        Real.exp (-(1 / 2 : ℝ) * minSq (by omega) μ * ((T : ℝ) - (K : ℝ) * Real.sqrt (T : ℝ) - (K : ℝ)) +
          M * certDelta T) := by
    unfold seqCertFamily; rw [if_pos hT]
    exact seqCertMain_errorProb_orthant_bound.{u} hK s hT hμ hs
  let ub : ℝ := (K : ℝ) * ((T : ℝ) + 1) ^ K *
    Real.exp (-(1 / 2 : ℝ) * minSq (by omega) μ * ((T : ℝ) - (K : ℝ) * Real.sqrt (T : ℝ) - (K : ℝ)) +
      M * certDelta T)
  have hub_log : -Real.log ub / (T : ℝ) = g T := by
    dsimp only [ub, g]
    rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
      Real.log_mul (ne_of_gt hKpos) (by positivity), Real.log_pow, Real.log_exp]
    have hsq_ne : Real.sqrt (T : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hTpos)
    have hdiv_sq : Real.sqrt (T : ℝ) / (T : ℝ) = 1 / Real.sqrt (T : ℝ) := by
      rw [div_eq_div_iff hTne hsq_ne, one_mul, Real.mul_self_sqrt (le_of_lt hTpos)]
    calc -(Real.log (K : ℝ) + (K : ℝ) * Real.log ((T : ℝ) + 1) +
          (-(1 / 2 : ℝ) * minSq (by omega) μ * ((T : ℝ) - (K : ℝ) * Real.sqrt (T : ℝ) - (K : ℝ)) +
            M * certDelta T)) / (T : ℝ)
        = (1 / 2 : ℝ) * minSq (by omega) μ * ((T : ℝ) / (T : ℝ) - (K : ℝ) * (Real.sqrt (T : ℝ) / (T : ℝ)) -
            (K : ℝ) / (T : ℝ)) - M * (certDelta T / (T : ℝ)) -
          (Real.log (K : ℝ) / (T : ℝ) + (K : ℝ) * (Real.log ((T : ℝ) + 1) / (T : ℝ))) := by ring
      _ = (1 / 2 : ℝ) * minSq (by omega) μ * (1 - (K : ℝ) / Real.sqrt (T : ℝ) - (K : ℝ) / (T : ℝ)) -
          M * (certDelta T / (T : ℝ)) -
          (Real.log (K : ℝ) / (T : ℝ) + (K : ℝ) * (Real.log ((T : ℝ) + 1) / (T : ℝ))) := by
          rw [div_self hTne, hdiv_sq]; ring
  calc ENNReal.ofReal (g T)
      = ENNReal.ofReal ((-Real.log ub) / (T : ℝ)) := by rw [hub_log]
    _ = ENNReal.ofReal (-Real.log ub) / (T : ℝ≥0∞) := by rw [ENNReal.ofReal_div_of_pos hTpos, ENNReal.ofReal_natCast]
    _ ≤ negLog ((seqCertFamily.{u} hK s T hKT).errorProb μ) / (T : ℝ≥0∞) :=
        ENNReal.div_le_div_right (negLog_antitone hbd) _

-- Section 12: Theorem 1 (Exact Pointwise Supremum Over Consistent Families)

theorem exact_pointwise_supremum.{u} {K : ℕ} (hK : 2 ≤ K)
    {μ : Fin K → ℝ} (hμ : Admissible μ) :
    supConsistentExponent.{u} K μ = ENNReal.ofReal ((1 / 2 : ℝ) * minSq (by omega) μ) ∧
    Consistent (seqCertFamily.{u} hK (trueSign μ)) ∧
    exponent (seqCertFamily.{u} hK (trueSign μ)) μ =
      ENNReal.ofReal ((1 / 2 : ℝ) * minSq (by omega) μ) := by
  have hcons := seqCertFamily_consistent.{u} hK (trueSign μ)
  have heq_att : exponent (seqCertFamily.{u} hK (trueSign μ)) μ =
      ENNReal.ofReal ((1 / 2 : ℝ) * minSq (by omega) μ) :=
    le_antisymm (consistent_exponent_le hK _ hcons hμ) (seqCertFamily_exponent_ge.{u} hK (trueSign μ) hμ rfl)
  have hsup : supConsistentExponent.{u} K μ = ENNReal.ofReal ((1 / 2 : ℝ) * minSq (by omega) μ) :=
    le_antisymm (sSup_le (by rintro r ⟨A, hA, rfl⟩; exact consistent_exponent_le hK A hA hμ))
      (heq_att ▸ le_sSup ⟨seqCertFamily.{u} hK (trueSign μ), hcons, rfl⟩)
  exact ⟨hsup, hcons, heq_att⟩

-- Section 13: Hypercube Combinatorial Bound, Argmin, and Two-Phase Adaptive Drift

def hypercubeAvgError {K T : ℕ} (A : Policy K T) : ℝ :=
  ((2 : ℝ) ^ K)⁻¹ * ∑ s : SignVec K, A.errorProb (signVecToMean s)

def argminArm {K : ℕ} (hK : 0 < K) (f : Fin K → ℕ) : Fin K :=
  Classical.choose (Finset.exists_min_image Finset.univ f
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩))

lemma argminArm_le {K : ℕ} (hK : 0 < K) (f : Fin K → ℕ) (i : Fin K) :
    f (argminArm hK f) ≤ f i :=
  (Classical.choose_spec (Finset.exists_min_image Finset.univ f
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩))).2 i (Finset.mem_univ i)

lemma mul_argminArm_le_sum {K : ℕ} (hK : 0 < K) (f : Fin K → ℕ) :
    K * f (argminArm hK f) ≤ ∑ i : Fin K, f i := by
  calc K * f (argminArm hK f)
      = ∑ _i : Fin K, f (argminArm hK f) := by simp
    _ ≤ ∑ i : Fin K, f i := Finset.sum_le_sum (fun i _ => argminArm_le hK f i)

lemma hypercube_comb_lower_bound {K : ℕ} (y : Fin K → ℝ) (shat : SignVec K) (j : Fin K) :
    Real.exp ((∑ i ∈ Finset.univ.erase j, y i) - |y j|) ≤
      ∑ s : SignVec K, if shat ≠ s then Real.exp (∑ i : Fin K, signVal (s i) * y i) else 0 := by
  let sPos : SignVec K := fun _ => true
  let sNeg : SignVec K := Function.update sPos j false
  have hne : sPos ≠ sNeg := by
    intro h
    have hj := congrFun h j
    simp [sPos, sNeg] at hj
  have hex : ∃ sStar : SignVec K, shat ≠ sStar ∧ (∀ i : Fin K, i ≠ j → sStar i = true) := by
    by_cases h1 : shat ≠ sPos
    · exact ⟨sPos, h1, fun _ _ => rfl⟩
    · push_neg at h1
      refine ⟨sNeg, ?_, fun i hi => by simp [sNeg, sPos, Function.update_of_ne hi]⟩
      rw [h1]
      exact hne
  obtain ⟨sStar, hstar_ne, hstar_other⟩ := hex
  have hsingle : (if shat ≠ sStar then Real.exp (∑ i : Fin K, signVal (sStar i) * y i) else 0) ≤
      ∑ s : SignVec K, if shat ≠ s then Real.exp (∑ i : Fin K, signVal (s i) * y i) else 0 := by
    refine Finset.single_le_sum (f := fun s : SignVec K =>
      if shat ≠ s then Real.exp (∑ i : Fin K, signVal (s i) * y i) else 0) ?_ (Finset.mem_univ sStar)
    intro s _
    dsimp only
    split_ifs
    · exact le_of_lt (Real.exp_pos _)
    · exact le_rfl
  rw [if_pos hstar_ne] at hsingle
  refine le_trans (Real.exp_le_exp.mpr ?_) hsingle
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hother : ∑ i ∈ Finset.univ.erase j, signVal (sStar i) * y i =
      ∑ i ∈ Finset.univ.erase j, y i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hstar_other i (Finset.ne_of_mem_erase hi)]
    simp [signVal]
  rw [hother]
  have hj_lb : -|y j| ≤ signVal (sStar j) * y j := by
    cases sStar j
    · simp only [signVal, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
      linarith [le_abs_self (y j)]
    · simp only [signVal, ↓reduceIte, one_mul]
      exact neg_abs_le (y j)
  linarith

def phase1T (K T : ℕ) : ℕ :=
  (K * T) / (K + 1)

def phase2T (K T : ℕ) : ℕ :=
  T - phase1T K T

def alphaVal (K : ℕ) : ℝ :=
  ((K : ℝ) - 1) / ((K : ℝ) + 1)

lemma phase1T_le (K T : ℕ) : phase1T K T ≤ T := by
  unfold phase1T
  have hmul : (K * T) / (K + 1) * (K + 1) ≤ K * T := Nat.div_mul_le_self (K * T) (K + 1)
  have hle : K * T ≤ T * (K + 1) := by nlinarith
  exact Nat.le_of_mul_le_mul_right (le_trans hmul hle) (Nat.succ_pos K)

lemma alphaVal_pos {K : ℕ} (hK : 2 ≤ K) : 0 < alphaVal K := by
  unfold alphaVal
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  exact div_pos (by linarith) (by positivity)

lemma alphaVal_lt_one (K : ℕ) : alphaVal K < 1 := by
  unfold alphaVal
  rw [div_lt_one (by positivity : (0 : ℝ) < (K : ℝ) + 1)]
  linarith

lemma phase1T_real_bounds (K T : ℕ) :
    (phase1T K T : ℝ) ≤ (K : ℝ) / ((K : ℝ) + 1) * (T : ℝ) ∧
    (K : ℝ) / ((K : ℝ) + 1) * (T : ℝ) - 1 < (phase1T K T : ℝ) := by
  have hK1pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  constructor
  · have hnat : phase1T K T * (K + 1) ≤ K * T := Nat.div_mul_le_self (K * T) (K + 1)
    have hreal : (phase1T K T : ℝ) * ((K : ℝ) + 1) ≤ (K : ℝ) * (T : ℝ) := by exact_mod_cast hnat
    rw [div_mul_eq_mul_div, le_div_iff₀ hK1pos]
    exact hreal
  · have hdiv_mod := Nat.div_add_mod (K * T) (K + 1)
    have hmod_lt : (K * T) % (K + 1) < K + 1 := Nat.mod_lt _ (Nat.succ_pos K)
    have hnat : K * T < (phase1T K T + 1) * (K + 1) := by
      have : (K + 1) * phase1T K T + (K * T) % (K + 1) = K * T := hdiv_mod
      nlinarith
    have hreal : (K : ℝ) * (T : ℝ) < ((phase1T K T : ℝ) + 1) * ((K : ℝ) + 1) := by exact_mod_cast hnat
    rw [sub_lt_iff_lt_add, div_mul_eq_mul_div, div_lt_iff₀ hK1pos]
    exact hreal

lemma card_phase1_rounds (K T : ℕ) :
    (Finset.univ.filter (fun t : Fin T => t.1 < phase1T K T)).card = phase1T K T := by
  have hbij : (Finset.univ.filter (fun t : Fin T => t.1 < phase1T K T)).card =
      (Finset.univ : Finset (Fin (phase1T K T))).card := by
    refine Finset.card_bij (fun (t : Fin T) ht => (⟨t.1, (Finset.mem_filter.mp ht).2⟩ : Fin (phase1T K T))) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val (n := phase1T K T)) h)
    · intro s _; exact ⟨⟨s.1, lt_of_lt_of_le s.2 (phase1T_le K T)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, rfl⟩
  simpa using hbij

lemma card_phase2_rounds (K T : ℕ) :
    (Finset.univ.filter (fun t : Fin T => phase1T K T ≤ t.1)).card = phase2T K T := by
  have hpart := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (Fin T))) (p := fun t : Fin T => t.1 < phase1T K T)
  have hge_eq : Finset.univ.filter (fun t : Fin T => ¬ t.1 < phase1T K T) =
      Finset.univ.filter (fun t : Fin T => phase1T K T ≤ t.1) := by ext t; simp [not_lt]
  rw [card_phase1_rounds, hge_eq, Finset.card_univ, Fintype.card_fin] at hpart
  unfold phase2T
  omega

-- Phase-1 pull counts, F_{t_1}-measurable argmin J_pre, and two-phase drift dQ
def phase1CountPre {K T : ℕ} (A : Policy K T) (ω' : A.Ω₀ × (Fin (phase1T K T) → ℝ)) (i : Fin K) : ℕ :=
  (Finset.univ.filter (fun s : Fin (phase1T K T) =>
    A.arm ⟨s.1, lt_of_lt_of_le s.2 (phase1T_le K T)⟩ (ω'.1, prefixOf s ω'.2) = i)).card

lemma measurable_phase1CountPre {K T : ℕ} (A : Policy K T) :
    Measurable (phase1CountPre A) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  have hsum : (fun ω' : A.Ω₀ × (Fin (phase1T K T) → ℝ) => phase1CountPre A ω' i) =
      fun ω' => ∑ s : Fin (phase1T K T),
        if A.arm ⟨s.1, lt_of_lt_of_le s.2 (phase1T_le K T)⟩ (ω'.1, prefixOf s ω'.2) = i then (1 : ℕ) else 0 := by
    funext ω'; simp [phase1CountPre, Finset.sum_boole]
  rw [hsum]
  refine Finset.measurable_sum Finset.univ (fun s _ => ?_)
  have hs_arm : Measurable (fun ω' : A.Ω₀ × (Fin (phase1T K T) → ℝ) =>
      A.arm ⟨s.1, lt_of_lt_of_le s.2 (phase1T_le K T)⟩ (ω'.1, prefixOf s ω'.2)) :=
    (A.arm_measurable ⟨s.1, lt_of_lt_of_le s.2 (phase1T_le K T)⟩).comp
      (measurable_fst.prodMk ((measurable_prefixOf s).comp measurable_snd))
  exact measurable_const.ite (hs_arm (measurableSet_singleton i)) measurable_const

def leastPulledPre {K T : ℕ} (hK : 0 < K) (A : Policy K T)
    (ω' : A.Ω₀ × (Fin (phase1T K T) → ℝ)) : Fin K :=
  argminArm hK (phase1CountPre A ω')

lemma measurable_leastPulledPre {K T : ℕ} (hK : 0 < K) (A : Policy K T) :
    Measurable (leastPulledPre hK A) :=
  (measurable_of_countable (argminArm hK)).comp (measurable_phase1CountPre A)

def leastPulled {K T : ℕ} (hK : 0 < K) (A : Policy K T) (ω : A.Ω₀ × (Fin T → ℝ)) : Fin K :=
  leastPulledPre hK A (ω.1, prefixProj (phase1T K T) (phase1T_le K T) ω.2)

lemma measurable_leastPulled {K T : ℕ} (hK : 0 < K) (A : Policy K T) :
    Measurable (leastPulled hK A) :=
  (measurable_leastPulledPre hK A).comp
    (measurable_fst.prodMk ((measurable_prefixProj (phase1T K T) (phase1T_le K T)).comp measurable_snd))

lemma measurableSet_arm_eq_leastPulled {K T : ℕ} (hK : 0 < K) (A : Policy K T)
    (t : Fin T) (ht : phase1T K T ≤ t.1) :
    MeasurableSet {ω' : A.Ω₀ × (Fin t.1 → ℝ) |
      A.arm t ω' = leastPulledPre hK A (ω'.1, prefixProj (phase1T K T) ht ω'.2)} := by
  have hJ_t : Measurable (fun ω' : A.Ω₀ × (Fin t.1 → ℝ) =>
      leastPulledPre hK A (ω'.1, prefixProj (phase1T K T) ht ω'.2)) :=
    (measurable_leastPulledPre hK A).comp
      (measurable_fst.prodMk ((measurable_prefixProj (phase1T K T) ht).comp measurable_snd))
  have hU : {ω' : A.Ω₀ × (Fin t.1 → ℝ) |
      A.arm t ω' = leastPulledPre hK A (ω'.1, prefixProj (phase1T K T) ht ω'.2)} =
      ⋃ i : Fin K, ({ω' | A.arm t ω' = i} ∩
        {ω' | leastPulledPre hK A (ω'.1, prefixProj (phase1T K T) ht ω'.2) = i}) := by
    ext ω'; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h1, h2⟩ => h1.trans h2.symm⟩
  rw [hU]
  exact MeasurableSet.iUnion (fun i =>
    ((A.arm_measurable t) (measurableSet_singleton i)).inter (hJ_t (measurableSet_singleton i)))

def twoPhaseDrift {K T : ℕ} (hK : 0 < K) (A : Policy K T) : PredictableDrift A.Ω₀ T where
  val t ω' :=
    if ht : phase1T K T ≤ t.1 then
      if A.arm t ω' = leastPulledPre hK A (ω'.1, prefixProj (phase1T K T) ht ω'.2) then
        -alphaVal K
      else alphaVal K
    else alphaVal K
  meas t := by
    split_ifs with ht
    · exact measurable_const.ite (measurableSet_arm_eq_leastPulled hK A t ht) measurable_const
    · exact measurable_const

lemma twoPhaseDrift_eval {K T : ℕ} (hK : 0 < K) (A : Policy K T)
    (t : Fin T) (ω : A.Ω₀ × (Fin T → ℝ)) :
    (twoPhaseDrift hK A).eval t ω =
      if phase1T K T ≤ t.1 then
        if A.armAt t ω = leastPulled hK A ω then -alphaVal K else alphaVal K
      else alphaVal K := by
  change (if ht : phase1T K T ≤ t.1 then
      if A.armAt t ω = leastPulled hK A ω then -alphaVal K else alphaVal K
    else alphaVal K) = _
  split_ifs <;> rfl

lemma twoPhaseDrift_sq {K T : ℕ} (hK : 0 < K) (A : Policy K T)
    (t : Fin T) (ω : A.Ω₀ × (Fin T → ℝ)) :
    ((twoPhaseDrift hK A).eval t ω) ^ 2 = (alphaVal K) ^ 2 := by
  rw [twoPhaseDrift_eval]
  split_ifs <;> ring

def twoPhaseR {K T : ℕ} (hK : 0 < K) (A : Policy K T) (ω : A.Ω₀ × (Fin T → ℝ)) : ℝ :=
  (∑ i ∈ Finset.univ.erase (leastPulled hK A ω), A.rewardSum i ω) -
    |A.rewardSum (leastPulled hK A ω) ω| -
    (∑ t : Fin T, (twoPhaseDrift hK A).eval t ω * ω.2 t) +
    ((alphaVal K) ^ 2 / 2) * (T : ℝ)

lemma measurable_rewardSum {K T : ℕ} (A : Policy K T) (i : Fin K) :
    Measurable (A.rewardSum i) :=
  Finset.measurable_sum Finset.univ (fun t _ =>
    ((measurable_pi_apply t).comp measurable_snd).ite
      ((A.measurable_armAt t) (measurableSet_singleton i)) measurable_const)

lemma measurable_eval_idx {α : Type*} [MeasurableSpace α] {K : ℕ}
    {f : Fin K → α → ℝ} {g : α → Fin K}
    (hf : ∀ i, Measurable (f i)) (hg : Measurable g) :
    Measurable (fun x => f (g x) x) := by
  have hsum : (fun x => f (g x) x) = fun x => ∑ i : Fin K, if g x = i then f i x else 0 := by
    funext x; simp [Finset.sum_ite_eq]
  rw [hsum]
  exact Finset.measurable_sum Finset.univ (fun i _ => (hf i).ite (hg (measurableSet_singleton i)) measurable_const)

lemma measurable_twoPhaseR {K T : ℕ} (hK : 0 < K) (A : Policy K T) :
    Measurable (twoPhaseR hK A) := by
  have hY_J : Measurable (fun ω => A.rewardSum (leastPulled hK A ω) ω) :=
    measurable_eval_idx (measurable_rewardSum A) (measurable_leastPulled hK A)
  have hsum_notJ : Measurable (fun ω => ∑ i ∈ Finset.univ.erase (leastPulled hK A ω), A.rewardSum i ω) := by
    have heq : (fun ω => ∑ i ∈ Finset.univ.erase (leastPulled hK A ω), A.rewardSum i ω) =
        fun ω => (∑ i : Fin K, A.rewardSum i ω) - A.rewardSum (leastPulled hK A ω) ω := by
      funext ω; linarith [Finset.add_sum_erase Finset.univ (fun i => A.rewardSum i ω) (Finset.mem_univ (leastPulled hK A ω))]
    rw [heq]; exact (Finset.measurable_sum Finset.univ (fun i _ => measurable_rewardSum A i)).sub hY_J
  have hdX : Measurable (fun ω : A.Ω₀ × (Fin T → ℝ) => ∑ t : Fin T, (twoPhaseDrift hK A).eval t ω * ω.2 t) :=
    Finset.measurable_sum Finset.univ (fun t _ => ((twoPhaseDrift hK A).measurable_eval t).mul ((measurable_pi_apply t).comp measurable_snd))
  exact ((hsum_notJ.sub hY_J.abs).sub hdX).add measurable_const

-- Steps 1-3 of Theorem 2 Part 1: Change of measure to Q and integrability of exp(R)
lemma hypercube_change_of_measure {K T : ℕ} (hK : 0 < K) (A : Policy K T) :
    let Q := seqGaussianLaw A.ν₀ (twoPhaseDrift hK A)
    Integrable (fun ω => Real.exp (twoPhaseR hK A ω)) Q ∧
    ((2 : ℝ) ^ K)⁻¹ * Real.exp (-(T : ℝ) / 2) * (∫ ω, Real.exp (twoPhaseR hK A ω) ∂Q) ≤
      hypercubeAvgError A := by
  let P0 := seqGaussianLaw A.ν₀ (zeroDrift A.Ω₀ T)
  let Q := seqGaussianLaw A.ν₀ (twoPhaseDrift hK A)
  have hlaw_s : ∀ s : SignVec K,
      A.law (signVecToMean s) = P0.withDensity (fun ω =>
        ENNReal.ofReal (Real.exp (-(T : ℝ) / 2) * Real.exp (∑ i : Fin K, signVal (s i) * A.rewardSum i ω))) := by
    intro s; unfold Policy.law
    rw [seqGaussianLaw_eq_withDensity A.ν₀ (A.drift (signVecToMean s)) (zeroDrift A.Ω₀ T)]
    congr 1; funext ω; congr 1; rw [← Real.exp_add]; congr 1
    unfold logLikelihoodRatio zeroDrift PredictableDrift.eval Policy.drift
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have hsum1 : ∑ t : Fin T, (signVecToMean s (A.armAt t ω) * ω.2 t - (1 / 2 : ℝ) * (signVecToMean s (A.armAt t ω)) ^ 2) =
        (∑ t : Fin T, signVal (s (A.armAt t ω)) * ω.2 t) - (T : ℝ) / 2 := by
      have hsq : ∀ t : Fin T, (signVecToMean s (A.armAt t ω)) ^ 2 = 1 := fun t => signVal_sq (s (A.armAt t ω))
      simp_rw [hsq, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [signVecToMean]; ring
    change ∑ t : Fin T, (signVecToMean s (A.armAt t ω) * ω.2 t - (1 / 2 : ℝ) * (signVecToMean s (A.armAt t ω)) ^ 2) = _
    rw [hsum1]
    have hsum2 : ∑ t : Fin T, signVal (s (A.armAt t ω)) * ω.2 t = ∑ i : Fin K, signVal (s i) * A.rewardSum i ω := by
      unfold Policy.rewardSum; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun t _ => by simp [mul_ite, Finset.sum_ite_eq])
    rw [hsum2]; ring
  have hP0_Q : P0 = Q.withDensity (fun ω =>
      ENNReal.ofReal (Real.exp (-(∑ t : Fin T, (twoPhaseDrift hK A).eval t ω * ω.2 t) + ((alphaVal K) ^ 2 / 2) * (T : ℝ)))) := by
    unfold P0 Q; rw [seqGaussianLaw_eq_withDensity A.ν₀ (zeroDrift A.Ω₀ T) (twoPhaseDrift hK A)]
    congr 1; funext ω; congr 2; unfold logLikelihoodRatio
    have hzero : ∀ t : Fin T, (zeroDrift A.Ω₀ T).eval t ω = 0 := fun _ => rfl
    simp_rw [hzero, zero_sub, zero_pow (by norm_num : 2 ≠ 0), twoPhaseDrift_sq]
    rw [Finset.sum_sub_distrib]
    have hneg : ∑ t : Fin T, -(twoPhaseDrift hK A).eval t ω * ω.2 t = -(∑ t : Fin T, (twoPhaseDrift hK A).eval t ω * ω.2 t) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hneg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hlint_Q_le : ENNReal.ofReal (Real.exp (-(T : ℝ) / 2)) *
      (∫⁻ ω, ENNReal.ofReal (Real.exp (twoPhaseR hK A ω)) ∂Q) ≤
      ∑ s : SignVec K, (A.law (signVecToMean s)) (A.errorEvent (signVecToMean s)) := by
    have hterm_s : ∀ s : SignVec K,
        (A.law (signVecToMean s)) (A.errorEvent (signVecToMean s)) =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-(T : ℝ) / 2) *
          (if A.recommend ω ≠ s then Real.exp (∑ i : Fin K, signVal (s i) * A.rewardSum i ω) else 0)) ∂P0 := by
      intro s
      have hev : A.errorEvent (signVecToMean s) = {ω | A.recommend ω ≠ s} := by unfold Policy.errorEvent; rw [trueSign_signVecToMean]
      rw [hlaw_s s, withDensity_apply _ (A.measurableSet_errorEvent (signVecToMean s)),
        ← lintegral_indicator (A.measurableSet_errorEvent (signVecToMean s))]
      refine lintegral_congr (fun ω => by rw [hev]; by_cases hω : A.recommend ω ≠ s <;> simp [hω])
    simp_rw [hterm_s]
    have hmeas_s : ∀ s : SignVec K, Measurable (fun ω : A.Ω₀ × (Fin T → ℝ) =>
        ENNReal.ofReal (Real.exp (-(T : ℝ) / 2) *
          (if A.recommend ω ≠ s then Real.exp (∑ i : Fin K, signVal (s i) * A.rewardSum i ω) else 0))) := fun s =>
      (measurable_const.mul ((Finset.measurable_sum Finset.univ
        (fun i _ => measurable_const.mul (measurable_rewardSum A i))).exp.ite
        (A.recommend_measurable (MeasurableSet.compl (measurableSet_singleton s))) measurable_const)).ennreal_ofReal
    rw [← lintegral_finset_sum _ (fun s _ => hmeas_s s)]
    have hcomb_pt : ∀ ω : A.Ω₀ × (Fin T → ℝ),
        ENNReal.ofReal (Real.exp (-(T : ℝ) / 2) *
          Real.exp ((∑ i ∈ Finset.univ.erase (leastPulled hK A ω), A.rewardSum i ω) - |A.rewardSum (leastPulled hK A ω) ω|)) ≤
        ∑ s : SignVec K, ENNReal.ofReal (Real.exp (-(T : ℝ) / 2) *
          (if A.recommend ω ≠ s then Real.exp (∑ i : Fin K, signVal (s i) * A.rewardSum i ω) else 0)) := fun ω => by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (by split_ifs <;> positivity)), ← Finset.mul_sum]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (hypercube_comb_lower_bound (fun i => A.rewardSum i ω) (A.recommend ω) (leastPulled hK A ω)) (le_of_lt (Real.exp_pos _)))
    refine le_trans ?_ (lintegral_mono hcomb_pt)
    rw [hP0_Q]
    have hdX_meas : Measurable (fun ω : A.Ω₀ × (Fin T → ℝ) => ∑ t : Fin T, (twoPhaseDrift hK A).eval t ω * ω.2 t) :=
      Finset.measurable_sum Finset.univ (fun t _ => ((twoPhaseDrift hK A).measurable_eval t).mul ((measurable_pi_apply t).comp measurable_snd))
    have hd_meas : Measurable (fun ω : A.Ω₀ × (Fin T → ℝ) =>
        ENNReal.ofReal (Real.exp (-(∑ t : Fin T, (twoPhaseDrift hK A).eval t ω * ω.2 t) + ((alphaVal K) ^ 2 / 2) * (T : ℝ)))) :=
      (hdX_meas.neg.add measurable_const).exp.ennreal_ofReal
    have hg_meas : Measurable (fun ω : A.Ω₀ × (Fin T → ℝ) =>
        ENNReal.ofReal (Real.exp (-(T : ℝ) / 2) *
          Real.exp ((∑ i ∈ Finset.univ.erase (leastPulled hK A ω), A.rewardSum i ω) - |A.rewardSum (leastPulled hK A ω) ω|))) := by
      have hterm : ∀ ω, (∑ i ∈ Finset.univ.erase (leastPulled hK A ω), A.rewardSum i ω) - |A.rewardSum (leastPulled hK A ω) ω| =
          twoPhaseR hK A ω + (∑ t : Fin T, (twoPhaseDrift hK A).eval t ω * ω.2 t) - ((alphaVal K) ^ 2 / 2) * (T : ℝ) := fun ω => by unfold twoPhaseR; ring
      simp_rw [hterm]
      exact (measurable_const.mul (((measurable_twoPhaseR hK A).add hdX_meas).sub measurable_const).exp).ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul Q hd_meas hg_meas, ← lintegral_const_mul _ (measurable_twoPhaseR hK A).exp.ennreal_ofReal]
    refine le_of_eq (lintegral_congr (fun ω => ?_))
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
    congr 1; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; unfold twoPhaseR; ring
  have hsum_err_lt_top : (∑ s : SignVec K, (A.law (signVecToMean s)) (A.errorEvent (signVecToMean s))) < ⊤ :=
    ENNReal.sum_lt_top.mpr (fun _ _ => measure_lt_top _ _)
  have hexpR_int : Integrable (fun ω => Real.exp (twoPhaseR hK A ω)) Q := by
    refine ⟨(measurable_twoPhaseR hK A).exp.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr (fun ω => Real.enorm_eq_ofReal (le_of_lt (Real.exp_pos _)))]
    have hpos : ENNReal.ofReal (Real.exp (-(T : ℝ) / 2)) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hlt := lt_of_le_of_lt hlint_Q_le hsum_err_lt_top
    by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop, ENNReal.mul_top hpos] at hlt; exact lt_irrefl ⊤ hlt
  refine ⟨hexpR_int, ?_⟩
  have htoReal := ENNReal.toReal_mono hsum_err_lt_top.ne hlint_Q_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _)),
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => le_of_lt (Real.exp_pos _))) hexpR_int.aestronglyMeasurable] at htoReal
  unfold hypercubeAvgError Policy.errorProb
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left htoReal (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ K)⁻¹)

-- Integrability of twoPhaseR under Q
lemma integrable_twoPhaseR {K T : ℕ} (hK : 2 ≤ K) (A : Policy K T) :
    Integrable (twoPhaseR (by omega) A) (seqGaussianLaw A.ν₀ (twoPhaseDrift (by omega) A)) := by
  let hKpos : 0 < K := by omega
  let dQ := twoPhaseDrift hKpos A
  let Q := seqGaussianLaw A.ν₀ dQ
  let α := alphaVal K
  have hα_pos : 0 < α := alphaVal_pos hK
  have hdom : Integrable (fun ω => (1 + α) * (∑ t : Fin T, (α + |noise dQ t ω|)) + (α ^ 2 / 2) * (T : ℝ)) Q :=
    ((integrable_finset_sum _ (fun t _ => (integrable_const α).add (noise_moments A.ν₀ dQ t).1.abs)).const_mul (1 + α)).add (integrable_const _)
  refine Integrable.mono' hdom (measurable_twoPhaseR hKpos A).aestronglyMeasurable (ae_of_all _ (fun ω => ?_))
  rw [Real.norm_eq_abs]
  have hd_abs : ∀ t : Fin T, |dQ.eval t ω| = α := fun t => by rw [twoPhaseDrift_eval]; split_ifs <;> simp [α, abs_of_pos hα_pos]
  have hsumY_le : ∑ i : Fin K, |A.rewardSum i ω| ≤ ∑ t : Fin T, |ω.2 t| :=
    (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)).trans_eq (by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun t _ => by
        rw [show (∑ i : Fin K, |if A.armAt t ω = i then ω.2 t else 0|) =
            ∑ i : Fin K, if A.armAt t ω = i then |ω.2 t| else 0 from
          Finset.sum_congr rfl (fun i _ => by split_ifs <;> simp)]
        simp [Finset.sum_ite_eq]))
  set a1 : ℝ := ∑ i ∈ Finset.univ.erase (leastPulled hKpos A ω), A.rewardSum i ω
  set a2 : ℝ := |A.rewardSum (leastPulled hKpos A ω) ω|
  set a3 : ℝ := ∑ t : Fin T, dQ.eval t ω * ω.2 t
  have ha12 : |a1 - a2| ≤ ∑ t : Fin T, |ω.2 t| := by
    have h1 := Finset.abs_sum_le_sum_abs (fun i => A.rewardSum i ω) (Finset.univ.erase (leastPulled hKpos A ω))
    have h2 := Finset.add_sum_erase Finset.univ (fun i => |A.rewardSum i ω|) (Finset.mem_univ (leastPulled hKpos A ω))
    have h3 : |a1 - a2| ≤ |a1| + a2 := by simpa [a2] using abs_sub a1 a2
    linarith [hsumY_le]
  have ha3 : |a3| ≤ α * ∑ t : Fin T, |ω.2 t| :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun t _ => by rw [abs_mul, hd_abs t]))
  have hsumX_le : ∑ t : Fin T, |ω.2 t| ≤ ∑ t : Fin T, (α + |noise dQ t ω|) :=
    Finset.sum_le_sum (fun t _ => by
      have hobs : ω.2 t = dQ.eval t ω + noise dQ t ω := by unfold noise; ring
      rw [hobs, ← hd_abs t]; exact abs_add_le _ _)
  change |a1 - a2 - a3 + (α ^ 2 / 2) * (T : ℝ)| ≤ _
  have h4 := abs_add_le (a1 - a2 - a3) ((α ^ 2 / 2) * (T : ℝ))
  have h5 := abs_sub (a1 - a2) a3
  rw [abs_of_nonneg (by positivity : 0 ≤ (α ^ 2 / 2) * (T : ℝ))] at h4
  nlinarith [hsumX_le]

-- Section 14: Theorem 2 Part 1 (Finite-Budget Bayes Lower Bound on the Hypercube)

theorem hypercube_avg_error_lower_bound {K T : ℕ} (hK : 2 ≤ K) (hT : K ≤ T)
    (A : Policy K T) :
    ((2 : ℝ) ^ K)⁻¹ *
        Real.exp (-(2 * (K : ℝ) / ((K : ℝ) + 1) ^ 2) * (T : ℝ) - 3 * Real.sqrt (T : ℝ) - 2) ≤
      hypercubeAvgError A := by
  let hKpos_nat : 0 < K := by omega
  let t₁ : ℕ := phase1T K T
  let t₂ : ℕ := phase2T K T
  let α : ℝ := alphaVal K
  let dQ := twoPhaseDrift hKpos_nat A
  let Q := seqGaussianLaw A.ν₀ dQ
  let J := leastPulled hKpos_nat A
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos_nat
  have hK1pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hα_pos : 0 < α := alphaVal_pos hK
  have hα_lt1 : α < 1 := alphaVal_lt_one K
  have ht1_le_T : t₁ ≤ T := phase1T_le K T
  obtain ⟨ht1_real_le, ht1_real_gt⟩ := phase1T_real_bounds K T
  obtain ⟨hexpR_int, havg_ge_expR⟩ := hypercube_change_of_measure hKpos_nat A
  have hR_int : Integrable (twoPhaseR hKpos_nat A) Q := integrable_twoPhaseR hK A
  -- Predictable martingale-difference weights
  let cXi1 : PredictableDrift A.Ω₀ T := {
    val := fun t _ => if t.1 < t₁ then (1 : ℝ) else 0
    meas := fun _ => measurable_const
  }
  let cZ1 : Fin K → PredictableDrift A.Ω₀ T := fun i => {
    val := fun t ω' => if t.1 < t₁ ∧ A.arm t ω' = i then (1 : ℝ) else 0
    meas := fun t => by
      by_cases ht : t.1 < t₁
      · simp only [ht, true_and]
        exact measurable_const.ite ((A.arm_measurable t) (measurableSet_singleton i)) measurable_const
      · simp [ht]
  }
  let cW2 : PredictableDrift A.Ω₀ T := {
    val := fun t ω' =>
      if ht : t₁ ≤ t.1 then
        if A.arm t ω' ≠ leastPulledPre hKpos_nat A (ω'.1, prefixProj t₁ ht ω'.2) then (1 : ℝ) else 0
      else 0
    meas := fun t => by
      split_ifs with ht
      · exact measurable_const.ite (measurableSet_arm_eq_leastPulled hKpos_nat A t ht).compl measurable_const
      · exact measurable_const
  }
  let cV2 : PredictableDrift A.Ω₀ T := {
    val := fun t ω' =>
      if ht : t₁ ≤ t.1 then
        if A.arm t ω' = leastPulledPre hKpos_nat A (ω'.1, prefixProj t₁ ht ω'.2) then (1 : ℝ) else 0
      else 0
    meas := fun t => by
      split_ifs with ht
      · exact measurable_const.ite (measurableSet_arm_eq_leastPulled hKpos_nat A t ht) measurable_const
      · exact measurable_const
  }
  let Xi1 : A.Ω₀ × (Fin T → ℝ) → ℝ := fun ω => ∑ t : Fin T, cXi1.eval t ω * noise dQ t ω
  let Z1 : Fin K → A.Ω₀ × (Fin T → ℝ) → ℝ := fun i ω => ∑ t : Fin T, (cZ1 i).eval t ω * noise dQ t ω
  let W2 : A.Ω₀ × (Fin T → ℝ) → ℝ := fun ω => ∑ t : Fin T, cW2.eval t ω * noise dQ t ω
  let V2 : A.Ω₀ × (Fin T → ℝ) → ℝ := fun ω => ∑ t : Fin T, cV2.eval t ω * noise dQ t ω
  let Dnoise : A.Ω₀ × (Fin T → ℝ) → ℝ := fun ω => ∑ t : Fin T, dQ.eval t ω * noise dQ t ω
  have hXi1_iso := martingale_diff_isometry A.ν₀ dQ cXi1 1 (fun t _ => by dsimp only [cXi1]; split_ifs <;> norm_num)
  have hW2_iso := martingale_diff_isometry A.ν₀ dQ cW2 1 (fun t _ => by dsimp only [cW2]; split_ifs <;> norm_num)
  have hV2_iso := martingale_diff_isometry A.ν₀ dQ cV2 1 (fun t _ => by dsimp only [cV2]; split_ifs <;> norm_num)
  have hD_iso := martingale_diff_isometry A.ν₀ dQ dQ α (fun t _ => by
    dsimp only [dQ, twoPhaseDrift]; split_ifs <;> simp [α, abs_of_pos hα_pos])
  have hZ1_iso : ∀ i : Fin K,
      Integrable (Z1 i) Q ∧ Integrable (fun ω => (Z1 i ω) ^ 2) Q ∧
      ∫ ω, (Z1 i ω) ^ 2 ∂Q = ∫ ω, (∑ t : Fin T, ((cZ1 i).eval t ω) ^ 2) ∂Q := by
    intro i
    have h := martingale_diff_isometry A.ν₀ dQ (cZ1 i) 1 (fun t _ => by dsimp only [cZ1]; split_ifs <;> norm_num)
    exact ⟨h.1, h.2.1, h.2.2.2.1⟩
  -- Step 4: Pointwise lower bound on twoPhaseR
  have hR_pt : ∀ ω : A.Ω₀ × (Fin T → ℝ),
      (α ^ 2 / 2) * (T : ℝ) - 2 + Xi1 ω + W2 ω - Dnoise ω - 2 * |Z1 (J ω) ω| - |V2 ω| ≤
        twoPhaseR hKpos_nat A ω := by
    intro ω
    let m1 : ℕ := phase1CountPre A (ω.1, prefixProj t₁ ht1_le_T ω.2) (J ω)
    let m2 : ℕ := (Finset.univ.filter (fun t : Fin T => t₁ ≤ t.1 ∧ A.armAt t ω = J ω)).card
    have hm1_eq : (m1 : ℝ) = ∑ t : Fin T, if t.1 < t₁ ∧ A.armAt t ω = J ω then (1 : ℝ) else 0 := by
      have hcard : m1 = (Finset.univ.filter (fun t : Fin T => t.1 < t₁ ∧ A.armAt t ω = J ω)).card := by
        dsimp only [m1, phase1CountPre]
        refine Finset.card_bij (fun (s : Fin t₁) _ => (⟨s.1, lt_of_lt_of_le s.2 ht1_le_T⟩ : Fin T)) ?_ ?_ ?_
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          exact ⟨s.2, hs⟩
        · intro s₁ _ s₂ _ heq; exact Fin.ext (congrArg (Fin.val (n := T)) heq)
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact ⟨⟨t.1, ht.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2⟩, rfl⟩
      rw [hcard]; simp [Finset.sum_boole]
    have hm2_eq : (m2 : ℝ) = ∑ t : Fin T, if t₁ ≤ t.1 ∧ A.armAt t ω = J ω then (1 : ℝ) else 0 := by
      dsimp only [m2]; simp [Finset.sum_boole]
    have hS1_eq : (t₁ : ℝ) - (m1 : ℝ) =
        ∑ t : Fin T, if t.1 < t₁ ∧ A.armAt t ω ≠ J ω then (1 : ℝ) else 0 := by
      have ht1_sum : (t₁ : ℝ) = ∑ t : Fin T, if t.1 < t₁ then (1 : ℝ) else 0 := by
        have h1 : ∑ t : Fin T, (if t.1 < t₁ then (1 : ℝ) else 0) =
            ((Finset.univ.filter (fun t : Fin T => t.1 < t₁)).card : ℝ) := by simp [Finset.sum_boole]
        rw [h1, card_phase1_rounds]
      rw [ht1_sum, hm1_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      by_cases ht : t.1 < t₁ <;> by_cases ha : A.armAt t ω = J ω <;> simp [ht, ha]
    have hS2_eq : (t₂ : ℝ) - (m2 : ℝ) =
        ∑ t : Fin T, if t₁ ≤ t.1 ∧ A.armAt t ω ≠ J ω then (1 : ℝ) else 0 := by
      have ht2_sum : (t₂ : ℝ) = ∑ t : Fin T, if t₁ ≤ t.1 then (1 : ℝ) else 0 := by
        have h1 : ∑ t : Fin T, (if t₁ ≤ t.1 then (1 : ℝ) else 0) =
            ((Finset.univ.filter (fun t : Fin T => t₁ ≤ t.1)).card : ℝ) := by simp [Finset.sum_boole]
        rw [h1, card_phase2_rounds]
      rw [ht2_sum, hm2_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      by_cases ht : t₁ ≤ t.1 <;> by_cases ha : A.armAt t ω = J ω <;> simp [ht, ha]
    have hid1 : ∑ i ∈ Finset.univ.erase (J ω), A.rewardSum i ω =
        α * (((t₁ : ℝ) - (m1 : ℝ)) + ((t₂ : ℝ) - (m2 : ℝ))) + Xi1 ω - Z1 (J ω) ω + W2 ω := by
      have hrew : ∑ i ∈ Finset.univ.erase (J ω), A.rewardSum i ω =
          ∑ t : Fin T, if A.armAt t ω ≠ J ω then ω.2 t else 0 := by
        unfold Policy.rewardSum; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        by_cases ha : A.armAt t ω = J ω
        · rw [if_neg (not_not.mpr ha)]
          refine Finset.sum_eq_zero (fun i hi => by rw [ha, if_neg (Finset.ne_of_mem_erase hi).symm])
        · rw [if_pos ha, Finset.sum_eq_single (A.armAt t ω)]
          · simp
          · intro i _ hi; simp [hi.symm]
          · intro h; exact (h (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩)).elim
      rw [hrew, hS1_eq, hS2_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
      dsimp only [Xi1, Z1, W2, cXi1, cZ1, cW2, PredictableDrift.eval]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have hobs : ω.2 t = dQ.eval t ω + noise dQ t ω := by unfold noise; ring
      rw [hobs, twoPhaseDrift_eval]
      change (if A.armAt t ω ≠ J ω then
          (if t₁ ≤ t.1 then if A.armAt t ω = J ω then -α else α else α) + noise dQ t ω else 0) =
        α * ((if t.1 < t₁ ∧ A.armAt t ω ≠ J ω then (1 : ℝ) else 0) +
             (if t₁ ≤ t.1 ∧ A.armAt t ω ≠ J ω then (1 : ℝ) else 0)) +
        (if t.1 < t₁ then (1 : ℝ) else 0) * noise dQ t ω -
        (if t.1 < t₁ ∧ A.armAt t ω = J ω then (1 : ℝ) else 0) * noise dQ t ω +
        (if ht : t₁ ≤ t.1 then if A.armAt t ω ≠ J ω then (1 : ℝ) else 0 else 0) * noise dQ t ω
      by_cases ht : t₁ ≤ t.1
      · have hnotlt : ¬ t.1 < t₁ := not_lt.mpr ht
        by_cases ha : A.armAt t ω = J ω <;> simp [ht, hnotlt, ha]
      · have hlt : t.1 < t₁ := lt_of_not_ge ht
        by_cases ha : A.armAt t ω = J ω <;> simp [ht, hlt, ha]
    have hid2 : A.rewardSum (J ω) ω = α * ((m1 : ℝ) - (m2 : ℝ)) + Z1 (J ω) ω + V2 ω := by
      unfold Policy.rewardSum
      rw [hm1_eq, hm2_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
      dsimp only [Z1, V2, cZ1, cV2, PredictableDrift.eval]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have hobs : ω.2 t = dQ.eval t ω + noise dQ t ω := by unfold noise; ring
      rw [hobs, twoPhaseDrift_eval]
      change (if A.armAt t ω = J ω then
          (if t₁ ≤ t.1 then if A.armAt t ω = J ω then -α else α else α) + noise dQ t ω else 0) =
        α * ((if t.1 < t₁ ∧ A.armAt t ω = J ω then (1 : ℝ) else 0) -
             (if t₁ ≤ t.1 ∧ A.armAt t ω = J ω then (1 : ℝ) else 0)) +
        (if t.1 < t₁ ∧ A.armAt t ω = J ω then (1 : ℝ) else 0) * noise dQ t ω +
        (if ht : t₁ ≤ t.1 then if A.armAt t ω = J ω then (1 : ℝ) else 0 else 0) * noise dQ t ω
      by_cases ht : t₁ ≤ t.1
      · have hnotlt : ¬ t.1 < t₁ := not_lt.mpr ht
        by_cases ha : A.armAt t ω = J ω <;> simp [ht, hnotlt, ha]
      · have hlt : t.1 < t₁ := lt_of_not_ge ht
        by_cases ha : A.armAt t ω = J ω <;> simp [ht, hlt, ha]
    have habs_YJ : |A.rewardSum (J ω) ω| ≤ α * |(m1 : ℝ) - (m2 : ℝ)| + |Z1 (J ω) ω| + |V2 ω| := by
      rw [hid2]
      calc |α * ((m1 : ℝ) - (m2 : ℝ)) + Z1 (J ω) ω + V2 ω|
          ≤ |α * ((m1 : ℝ) - (m2 : ℝ)) + Z1 (J ω) ω| + |V2 ω| := abs_add_le _ _
        _ ≤ |α * ((m1 : ℝ) - (m2 : ℝ))| + |Z1 (J ω) ω| + |V2 ω| := by
            linarith [abs_add_le (α * ((m1 : ℝ) - (m2 : ℝ))) (Z1 (J ω) ω)]
        _ = α * |(m1 : ℝ) - (m2 : ℝ)| + |Z1 (J ω) ω| + |V2 ω| := by
            rw [abs_mul, abs_of_pos hα_pos]
    have hid3 : ∑ t : Fin T, dQ.eval t ω * ω.2 t = α ^ 2 * (T : ℝ) + Dnoise ω := by
      dsimp only [Dnoise]
      have hterm : ∀ t : Fin T, dQ.eval t ω * ω.2 t = α ^ 2 + dQ.eval t ω * noise dQ t ω := by
        intro t
        have hobs : ω.2 t = dQ.eval t ω + noise dQ t ω := by unfold noise; ring
        rw [hobs, mul_add, ← sq, twoPhaseDrift_sq]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    have hcount_bd : α * (T : ℝ) - 2 ≤
        ((t₁ : ℝ) - (m1 : ℝ)) + ((t₂ : ℝ) - (m2 : ℝ)) - |(m1 : ℝ) - (m2 : ℝ)| := by
      have ht1_add_t2 : (t₁ : ℝ) + (t₂ : ℝ) = (T : ℝ) := by
        have : t₁ + t₂ = T := Nat.add_sub_of_le ht1_le_T
        exact_mod_cast this
      have hm1_le : (K : ℝ) * (m1 : ℝ) ≤ (t₁ : ℝ) := by
        have hsum_n1 : ∑ i : Fin K, phase1CountPre A (ω.1, prefixProj t₁ ht1_le_T ω.2) i = t₁ := by
          have hcard : ∑ i : Fin K, (Finset.univ.filter (fun s : Fin t₁ =>
              A.arm ⟨s.1, lt_of_lt_of_le s.2 ht1_le_T⟩
                (ω.1, prefixOf s (prefixProj t₁ ht1_le_T ω.2)) = i)).card =
              (Finset.univ : Finset (Fin t₁)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext s; simp
            · intro i _ j _ hij
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro s hs1 hs2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
              exact hij (hs1.symm.trans hs2)
          simpa [phase1CountPre] using hcard
        have hnat : K * m1 ≤ t₁ := by
          rw [← hsum_n1]
          exact mul_argminArm_le_sum hKpos_nat (phase1CountPre A (ω.1, prefixProj t₁ ht1_le_T ω.2))
        exact_mod_cast hnat
      have hm2_le : (m2 : ℝ) ≤ (t₂ : ℝ) := by
        have hsub : Finset.univ.filter (fun t : Fin T => t₁ ≤ t.1 ∧ A.armAt t ω = J ω) ⊆
            Finset.univ.filter (fun t : Fin T => t₁ ≤ t.1) := by
          intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩
        have hnat : m2 ≤ t₂ := (Finset.card_le_card hsub).trans_eq (card_phase2_rounds K T)
        exact_mod_cast hnat
      by_cases hcmp : (m2 : ℝ) ≤ (m1 : ℝ)
      · rw [abs_of_nonneg (sub_nonneg.mpr hcmp)]
        have hm1_div : (m1 : ℝ) ≤ (T : ℝ) / ((K : ℝ) + 1) := by
          have h1 : (K : ℝ) * (m1 : ℝ) ≤ (K : ℝ) * ((T : ℝ) / ((K : ℝ) + 1)) := by
            calc (K : ℝ) * (m1 : ℝ) ≤ (t₁ : ℝ) := hm1_le
              _ ≤ (K : ℝ) / ((K : ℝ) + 1) * (T : ℝ) := ht1_real_le
              _ = (K : ℝ) * ((T : ℝ) / ((K : ℝ) + 1)) := by ring
          exact le_of_mul_le_mul_left h1 hKpos
        have hαT : (T : ℝ) - 2 * ((T : ℝ) / ((K : ℝ) + 1)) = α * (T : ℝ) := by
          dsimp only [α, alphaVal]; field_simp [ne_of_gt hK1pos]; ring
        linarith
      · push_neg at hcmp
        rw [abs_of_neg (sub_neg.mpr hcmp)]
        have hαT : 2 * ((K : ℝ) / ((K : ℝ) + 1) * (T : ℝ) - 1) - (T : ℝ) = α * (T : ℝ) - 2 := by
          dsimp only [α, alphaVal]; field_simp [ne_of_gt hK1pos]; ring
        linarith
    have hZ_abs : -Z1 (J ω) ω ≥ -|Z1 (J ω) ω| := neg_le_neg (le_abs_self _)
    have hα_mul : α * (α * (T : ℝ) - 2) ≥ α ^ 2 * (T : ℝ) - 2 := by nlinarith
    have hcount_mul : α * (α * (T : ℝ) - 2) ≤
        α * (((t₁ : ℝ) - (m1 : ℝ)) + ((t₂ : ℝ) - (m2 : ℝ)) - |(m1 : ℝ) - (m2 : ℝ)|) :=
      mul_le_mul_of_nonneg_left hcount_bd (le_of_lt hα_pos)
    unfold twoPhaseR
    change (α ^ 2 / 2) * (T : ℝ) - 2 + Xi1 ω + W2 ω - Dnoise ω - 2 * |Z1 (J ω) ω| - |V2 ω| ≤
      (∑ i ∈ Finset.univ.erase (J ω), A.rewardSum i ω) - |A.rewardSum (J ω) ω| -
        (∑ t : Fin T, dQ.eval t ω * ω.2 t) + (α ^ 2 / 2) * (T : ℝ)
    rw [hid1, hid3]
    linarith
  -- Step 5: Cauchy-Schwarz bounds on |Z1 (J ω) ω| and |V2 ω|, then Jensen
  have hZ1J_meas : Measurable (fun ω : A.Ω₀ × (Fin T → ℝ) => Z1 (J ω) ω) :=
    measurable_eval_idx
      (fun i => Finset.measurable_sum Finset.univ (fun t _ => ((cZ1 i).measurable_eval t).mul (measurable_noise dQ t)))
      (measurable_leastPulled hKpos_nat A)
  have hZ1J_int : Integrable (fun ω => Z1 (J ω) ω) Q :=
    Integrable.mono' (integrable_finset_sum Finset.univ (fun i _ => (hZ1_iso i).1.abs))
      hZ1J_meas.aestronglyMeasurable (ae_of_all _ (fun ω => by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (f := fun i : Fin K => |Z1 i ω|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (J ω))))
  have hZ1J_sq_int : Integrable (fun ω => (Z1 (J ω) ω) ^ 2) Q :=
    Integrable.mono' (integrable_finset_sum Finset.univ (fun i _ => (hZ1_iso i).2.1))
      (hZ1J_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ (fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact Finset.single_le_sum (f := fun i : Fin K => (Z1 i ω) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (J ω))))
  have hZ1J_abs_le : ∫ ω, |Z1 (J ω) ω| ∂Q ≤ Real.sqrt (T : ℝ) := by
    refine (integral_abs_le_sqrt_integral_sq hZ1J_int hZ1J_sq_int).trans (Real.sqrt_le_sqrt ?_)
    have hsq_le := integral_mono hZ1J_sq_int (integrable_finset_sum _ (fun i _ => (hZ1_iso i).2.1))
      (fun ω => Finset.single_le_sum (f := fun i : Fin K => (Z1 i ω) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (J ω)))
    refine hsq_le.trans ?_
    rw [integral_finset_sum _ (fun i _ => (hZ1_iso i).2.1), Finset.sum_congr rfl (fun i _ => (hZ1_iso i).2.2)]
    have hcZ1_int : ∀ i : Fin K, Integrable (fun ω => ∑ t : Fin T, ((cZ1 i).eval t ω) ^ 2) Q := fun i =>
      integrable_finset_sum _ (fun t _ =>
        Integrable.of_bound (((cZ1 i).measurable_eval t).pow_const 2).aestronglyMeasurable 1
          (ae_of_all _ (fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [cZ1, PredictableDrift.eval]; split_ifs <;> norm_num)))
    rw [← integral_finset_sum _ (fun i _ => hcZ1_int i)]
    refine (integral_mono (integrable_finset_sum _ (fun i _ => hcZ1_int i)) (integrable_const (T : ℝ)) (fun ω => ?_)).trans_eq (by simp)
    dsimp only; rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun _ : Fin T => (1 : ℝ)) (fun t _ => ?_)).trans_eq (by simp)
    rw [Finset.sum_eq_single (A.armAt t ω)]
    · change (if t.1 < t₁ ∧ A.armAt t ω = A.armAt t ω then (1 : ℝ) else 0) ^ 2 ≤ 1; split_ifs <;> norm_num
    · intro i _ hi; change (if t.1 < t₁ ∧ A.armAt t ω = i then (1 : ℝ) else 0) ^ 2 = 0; simp [hi.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hV2_abs_le : ∫ ω, |V2 ω| ∂Q ≤ Real.sqrt (T : ℝ) := by
    refine hV2_iso.2.2.2.2.trans (Real.sqrt_le_sqrt ?_)
    have hcV2_int : Integrable (fun ω => ∑ t : Fin T, (cV2.eval t ω) ^ 2) Q :=
      integrable_finset_sum _ (fun t _ =>
        Integrable.of_bound ((cV2.measurable_eval t).pow_const 2).aestronglyMeasurable 1
          (ae_of_all _ (fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [cV2, PredictableDrift.eval]; split_ifs <;> norm_num)))
    refine (integral_mono hcV2_int (integrable_const (T : ℝ)) (fun ω =>
      (Finset.sum_le_sum (g := fun _ : Fin T => (1 : ℝ)) (fun t _ => by
        dsimp only [cV2, PredictableDrift.eval]; split_ifs <;> norm_num)).trans_eq (by simp))).trans_eq (by simp)
  have hER_ge : (α ^ 2 / 2) * (T : ℝ) - 3 * Real.sqrt (T : ℝ) - 2 ≤ ∫ ω, twoPhaseR hKpos_nat A ω ∂Q := by
    have hL1 : Integrable (fun ω => (α ^ 2 / 2) * (T : ℝ) - 2 + Xi1 ω) Q :=
      (integrable_const _).add hXi1_iso.1
    have hL2 : Integrable (fun ω => (α ^ 2 / 2) * (T : ℝ) - 2 + Xi1 ω + W2 ω) Q :=
      hL1.add hW2_iso.1
    have hL3 : Integrable (fun ω => (α ^ 2 / 2) * (T : ℝ) - 2 + Xi1 ω + W2 ω - Dnoise ω) Q :=
      hL2.sub hD_iso.1
    have hL4 : Integrable (fun ω => (α ^ 2 / 2) * (T : ℝ) - 2 + Xi1 ω + W2 ω - Dnoise ω -
        2 * |Z1 (J ω) ω|) Q :=
      hL3.sub (hZ1J_int.abs.const_mul 2)
    have hL5 : Integrable (fun ω => (α ^ 2 / 2) * (T : ℝ) - 2 + Xi1 ω + W2 ω - Dnoise ω -
        2 * |Z1 (J ω) ω| - |V2 ω|) Q :=
      hL4.sub hV2_iso.1.abs
    have hmono := integral_mono hL5 hR_int hR_pt
    rw [integral_sub hL4 hV2_iso.1.abs, integral_sub hL3 (hZ1J_int.abs.const_mul 2),
      integral_sub hL2 hD_iso.1, integral_add hL1 hW2_iso.1,
      integral_add (integrable_const _) hXi1_iso.1, integral_const_mul, integral_const] at hmono
    have hXi0 : ∫ ω, Xi1 ω ∂Q = 0 := hXi1_iso.2.2.1
    have hW0 : ∫ ω, W2 ω ∂Q = 0 := hW2_iso.2.2.1
    have hD0 : ∫ ω, Dnoise ω ∂Q = 0 := hD_iso.2.2.1
    simp only [measureReal_univ_eq_one, one_smul] at hmono
    linarith
  have hjensen := exp_jensen_indicator (P := Q) (E := Set.univ) MeasurableSet.univ hR_int
    (by simpa using hexpR_int) (by simp)
  simp only [measure_univ, ENNReal.toReal_one, one_mul, div_one, Set.indicator_univ] at hjensen
  have halg : -(T : ℝ) / 2 + ((α ^ 2 / 2) * (T : ℝ) - 3 * Real.sqrt (T : ℝ) - 2) =
      -(2 * (K : ℝ) / ((K : ℝ) + 1) ^ 2) * (T : ℝ) - 3 * Real.sqrt (T : ℝ) - 2 := by
    dsimp only [α, alphaVal]
    field_simp [ne_of_gt hK1pos]
    ring
  have _ : K ≤ T := hT
  calc ((2 : ℝ) ^ K)⁻¹ *
        Real.exp (-(2 * (K : ℝ) / ((K : ℝ) + 1) ^ 2) * (T : ℝ) - 3 * Real.sqrt (T : ℝ) - 2)
      = ((2 : ℝ) ^ K)⁻¹ * Real.exp (-(T : ℝ) / 2) *
          Real.exp ((α ^ 2 / 2) * (T : ℝ) - 3 * Real.sqrt (T : ℝ) - 2) := by
        rw [mul_assoc, ← Real.exp_add, halg]
    _ ≤ ((2 : ℝ) ^ K)⁻¹ * Real.exp (-(T : ℝ) / 2) * Real.exp (∫ ω, twoPhaseR hKpos_nat A ω ∂Q) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hER_ge) (by positivity)
    _ ≤ ((2 : ℝ) ^ K)⁻¹ * Real.exp (-(T : ℝ) / 2) * (∫ ω, Real.exp (twoPhaseR hKpos_nat A ω) ∂Q) :=
        mul_le_mul_of_nonneg_left hjensen (by positivity)
    _ ≤ hypercubeAvgError A := havg_ge_expR

-- Section 15: Theorem 2 Part 2 (Asymptotic Hypercube Minimax Ceiling)

theorem hypercube_minimax_ceiling {K : ℕ} (hK : 2 ≤ K) (A : PolicyFamily K) :
    ∃ s : SignVec K,
      exponent A (signVecToMean s) ≤ ENNReal.ofReal (2 * (K : ℝ) / ((K : ℝ) + 1) ^ 2) := by
  let lb : ℕ → ℝ := fun T =>
    ((2 : ℝ) ^ K)⁻¹ *
      Real.exp (-(2 * (K : ℝ) / ((K : ℝ) + 1) ^ 2) * (T : ℝ) - 3 * Real.sqrt (T : ℝ) - 2)
  have hlb_pos : ∀ T : ℕ, 0 < lb T := fun T => mul_pos (by positivity) (Real.exp_pos _)
  have hex_at : ∀ (T : ℕ) (hT : K ≤ T),
      ∃ s : SignVec K, lb T ≤ (A T hT).errorProb (signVecToMean s) := by
    intro T hT
    have havg := hypercube_avg_error_lower_bound hK hT (A T hT)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    have hsum_ge : ∑ _s : SignVec K, lb T ≤
        ∑ s : SignVec K, (A T hT).errorProb (signVecToMean s) := by
      have hcard : (Finset.univ : Finset (SignVec K)).card = 2 ^ K := by simp [SignVec]
      rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      unfold hypercubeAvgError at havg
      calc (2 : ℝ) ^ K * lb T
          ≤ (2 : ℝ) ^ K * (((2 : ℝ) ^ K)⁻¹ * ∑ s : SignVec K, (A T hT).errorProb (signVecToMean s)) :=
            mul_le_mul_of_nonneg_left havg (le_of_lt h2pos)
        _ = ∑ s : SignVec K, (A T hT).errorProb (signVecToMean s) := by
            rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt h2pos), one_mul]
    have hne : (Finset.univ : Finset (SignVec K)).Nonempty := ⟨fun _ => true, Finset.mem_univ _⟩
    obtain ⟨s, _, hs⟩ := Finset.exists_le_of_sum_le hne hsum_ge
    exact ⟨s, hs⟩
  have hpigeon : ∃ s : SignVec K, ∃ᶠ T : ℕ in atTop,
      ∃ hT : K ≤ T, lb T ≤ (A T hT).errorProb (signVecToMean s) := by
    by_contra hall
    push_neg at hall
    have hev_each : ∀ s : SignVec K, ∀ᶠ T : ℕ in atTop,
        ¬ ∃ hT : K ≤ T, lb T ≤ (A T hT).errorProb (signVecToMean s) :=
      fun s => Filter.not_frequently.mp (hall s)
    have hev_all : ∀ᶠ T : ℕ in atTop, ∀ s ∈ (Finset.univ : Finset (SignVec K)),
        ¬ ∃ hT : K ≤ T, lb T ≤ (A T hT).errorProb (signVecToMean s) :=
      (Finset.eventually_all _).mpr (fun s _ => hev_each s)
    have hboth := hev_all.and (eventually_ge_atTop K)
    obtain ⟨T, hnot, hKT⟩ := hboth.exists
    obtain ⟨s, hs⟩ := hex_at T hKT
    exact hnot s (Finset.mem_univ s) ⟨hKT, hs⟩
  obtain ⟨sStar, hfreq⟩ := hpigeon
  refine ⟨sStar, ?_⟩
  let g : ℕ → ℝ := fun T =>
    2 * (K : ℝ) / ((K : ℝ) + 1) ^ 2 + 3 * (1 / Real.sqrt (T : ℝ)) +
      ((K : ℝ) * Real.log 2 + 2) * ((T : ℝ)⁻¹)
  have hg_tend : Tendsto g atTop (nhds (2 * (K : ℝ) / ((K : ℝ) + 1) ^ 2)) := by
    have h1 : Tendsto (fun T : ℕ => 3 * ((1 : ℝ) / Real.sqrt (T : ℝ))) atTop (nhds 0) := by
      simpa using tendsto_inv_sqrt_nat.const_mul 3
    have h2 : Tendsto (fun T : ℕ => ((K : ℝ) * Real.log 2 + 2) * ((T : ℝ)⁻¹)) atTop (nhds 0) := by
      have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((K : ℝ) * Real.log 2 + 2)
      rwa [mul_zero] at h
    simpa [g] using (tendsto_const_nhds.add h1).add h2
  refine exponent_le_of_frequently A (signVecToMean sStar) g (2 * (K : ℝ) / ((K : ℝ) + 1) ^ 2) ?_ hg_tend
  refine hfreq.mono (fun T ⟨hT, hle⟩ => ⟨hT, ?_⟩)
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hTpos
  have hsq_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
  have hsq_ne : Real.sqrt (T : ℝ) ≠ 0 := ne_of_gt hsq_pos
  have hdiv_sq : Real.sqrt (T : ℝ) / (T : ℝ) = 1 / Real.sqrt (T : ℝ) := by
    rw [div_eq_div_iff hTne hsq_ne, one_mul, Real.mul_self_sqrt (le_of_lt hTpos)]
  have hneglog : negLog ((A T hT).errorProb (signVecToMean sStar)) ≤ ENNReal.ofReal (-Real.log (lb T)) :=
    negLog_le_of_pos_le (hlb_pos T) hle
  have hlog_eq : (-Real.log (lb T)) / (T : ℝ) = g T := by
    dsimp only [lb, g]
    rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_inv, Real.log_pow,
      Real.log_exp]
    calc -(-((K : ℝ) * Real.log 2) +
          (-(2 * (K : ℝ) / ((K : ℝ) + 1) ^ 2) * (T : ℝ) - 3 * Real.sqrt (T : ℝ) - 2)) / (T : ℝ)
        = (2 * (K : ℝ) / ((K : ℝ) + 1) ^ 2) * ((T : ℝ) / (T : ℝ)) +
          3 * (Real.sqrt (T : ℝ) / (T : ℝ)) + ((K : ℝ) * Real.log 2 + 2) * ((T : ℝ)⁻¹) := by
            rw [div_eq_mul_inv]; ring
      _ = 2 * (K : ℝ) / ((K : ℝ) + 1) ^ 2 + 3 * (1 / Real.sqrt (T : ℝ)) +
          ((K : ℝ) * Real.log 2 + 2) * ((T : ℝ)⁻¹) := by
            rw [div_self hTne, mul_one, hdiv_sq]
  calc negLog ((A T hT).errorProb (signVecToMean sStar)) / (T : ℝ≥0∞)
      ≤ ENNReal.ofReal (-Real.log (lb T)) / (T : ℝ≥0∞) := ENNReal.div_le_div_right hneglog _
    _ = ENNReal.ofReal ((-Real.log (lb T)) / (T : ℝ)) := by
        rw [ENNReal.ofReal_div_of_pos hTpos, ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal (g T) := by rw [hlog_eq]

-- Section 16: Corollary 6.1 (Disproof of FRL-348) and Static Oracle Separation

lemma minimax_ceiling_lt_half {K : ℕ} (hK : 2 ≤ K) :
    2 * (K : ℝ) / ((K : ℝ) + 1) ^ 2 < 1 / 2 := by
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK1pos : (0 : ℝ) < ((K : ℝ) + 1) ^ 2 := by positivity
  have hgap : (1 / 2 : ℝ) - 2 * (K : ℝ) / ((K : ℝ) + 1) ^ 2 =
      ((K : ℝ) - 1) ^ 2 / (2 * ((K : ℝ) + 1) ^ 2) := by
    field_simp [ne_of_gt hK1pos]
    ring
  have hpos : 0 < ((K : ℝ) - 1) ^ 2 / (2 * ((K : ℝ) + 1) ^ 2) :=
    div_pos (sq_pos_of_pos (by linarith)) (by positivity)
  linarith

theorem frl_348_disproof.{u} {K : ℕ} (hK : 2 ≤ K) :
    ¬ ∃ A : PolicyFamily.{u} K, Consistent A ∧
      ∀ μ : Fin K → ℝ, Admissible μ → exponent A μ = supConsistentExponent.{u} K μ := by
  rintro ⟨A, _, hatt⟩
  obtain ⟨sStar, hceil⟩ := hypercube_minimax_ceiling hK A
  have hadm : Admissible (signVecToMean sStar) := signVecToMean_admissible sStar
  have hsup := (exact_pointwise_supremum.{u} hK hadm).1
  rw [minSq_signVecToMean (by omega) sStar, mul_one] at hsup
  have heq : exponent A (signVecToMean sStar) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [hatt (signVecToMean sStar) hadm, hsup]
  rw [heq] at hceil
  have hlt : ENNReal.ofReal (2 * (K : ℝ) / ((K : ℝ) + 1) ^ 2) < ENNReal.ofReal (1 / 2 : ℝ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr (minimax_ceiling_lt_half hK)
  exact not_lt_of_ge hceil hlt

theorem staticOracle_lt_pointwise_sup {K : ℕ} (hK : 2 ≤ K)
    {μ : Fin K → ℝ} (hμ : Admissible μ) :
    staticOracleExponent μ < (1 / 2 : ℝ) * minSq (by omega) μ := by
  unfold staticOracleExponent
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' hne (fun i : Fin K => (μ i) ^ 2)
  have hmin : minSq (by omega) μ = (μ j) ^ 2 := hj
  have hother_ex : ∃ i : Fin K, i ≠ j := by
    by_cases hj0 : j.1 = 0
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have := congrArg (Fin.val (n := K)) h
      dsimp only at this; omega
    · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
      have := congrArg (Fin.val (n := K)) h
      dsimp only at this; omega
  obtain ⟨i₀, hi₀⟩ := hother_ex
  have hterm_pos : ∀ i : Fin K, 0 < ((μ i) ^ 2)⁻¹ := fun i => inv_pos.mpr (sq_pos_of_ne_zero (hμ i))
  have hsum_gt : ((μ j) ^ 2)⁻¹ < ∑ i : Fin K, ((μ i) ^ 2)⁻¹ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hpos_rest : 0 < ∑ i ∈ Finset.univ.erase j, ((μ i) ^ 2)⁻¹ :=
      Finset.sum_pos' (fun i _ => le_of_lt (hterm_pos i))
        ⟨i₀, Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ i₀⟩, hterm_pos i₀⟩
    linarith
  have hsum_pos : 0 < ∑ i : Fin K, ((μ i) ^ 2)⁻¹ := lt_trans (hterm_pos j) hsum_gt
  rw [hmin, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ∑ i : Fin K, ((μ i) ^ 2)⁻¹)]
  have hmul := mul_lt_mul_of_pos_left hsum_gt (sq_pos_of_ne_zero (hμ j))
  rw [mul_inv_cancel₀ (ne_of_gt (sq_pos_of_ne_zero (hμ j)))] at hmul
  linarith

theorem staticOracle_hypercube_chain {K : ℕ} (hK : 2 ≤ K) (s : SignVec K) :
    staticOracleExponent (signVecToMean s) = 1 / (2 * (K : ℝ)) ∧
    1 / (2 * (K : ℝ)) < 2 * (K : ℝ) / ((K : ℝ) + 1) ^ 2 ∧
    2 * (K : ℝ) / ((K : ℝ) + 1) ^ 2 < 1 / 2 := by
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hK1pos : (0 : ℝ) < ((K : ℝ) + 1) ^ 2 := by positivity
  refine ⟨?_, ?_, minimax_ceiling_lt_half hK⟩
  · unfold staticOracleExponent signVecToMean
    simp_rw [signVal_sq, inv_one]
    simp
  · rw [div_lt_div_iff₀ (by positivity) hK1pos]
    nlinarith

end

namespace Certificate

noncomputable section

-- Target 1: Model equivalence (Lemma 2.2) and foundational lemmas (Lemmas 3.1, 3.2, 3.3)
def modelAndPreliminaryLemmas.{u} : Prop :=
  (∀ {K T : ℕ} (A : Policy.{u} K T) (μ : Fin K → ℝ),
    (streamMeasure A.ν₀ μ).map (runStreams A) = A.law μ ∧
    A.streamErrorProb μ = A.errorProb μ) ∧
  (∀ {Ω₀ : Type u} [MeasurableSpace Ω₀] {T : ℕ}
      (ν₀ : Measure Ω₀) (d₁ d₂ : PredictableDrift Ω₀ T),
    seqGaussianLaw ν₀ d₁ =
      (seqGaussianLaw ν₀ d₂).withDensity
        (fun ω => ENNReal.ofReal (Real.exp (logLikelihoodRatio d₁ d₂ ω)))) ∧
  (∀ {Ω₀ : Type u} [MeasurableSpace Ω₀] {T : ℕ}
      (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀] (d : PredictableDrift Ω₀ T) (t : Fin T),
    Integrable (noise d t) (seqGaussianLaw ν₀ d) ∧
    Integrable (fun ω => (noise d t ω) ^ 2) (seqGaussianLaw ν₀ d) ∧
    ∫ ω, |noise d t ω| ∂(seqGaussianLaw ν₀ d) = Real.sqrt (2 / Real.pi) ∧
    ∫ ω, (noise d t ω) ^ 2 ∂(seqGaussianLaw ν₀ d) = 1) ∧
  (∀ {Ω₀ : Type u} [MeasurableSpace Ω₀] {T : ℕ}
      (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀] (d c : PredictableDrift Ω₀ T)
      (C : ℝ), (∀ t ω, |c.val t ω| ≤ C) →
    let M : Ω₀ × (Fin T → ℝ) → ℝ := fun ω => ∑ t : Fin T, c.eval t ω * noise d t ω
    Integrable M (seqGaussianLaw ν₀ d) ∧
    Integrable (fun ω => (M ω) ^ 2) (seqGaussianLaw ν₀ d) ∧
    ∫ ω, M ω ∂(seqGaussianLaw ν₀ d) = 0 ∧
    ∫ ω, (M ω) ^ 2 ∂(seqGaussianLaw ν₀ d) =
      ∫ ω, (∑ t : Fin T, (c.eval t ω) ^ 2) ∂(seqGaussianLaw ν₀ d) ∧
    ∫ ω, |M ω| ∂(seqGaussianLaw ν₀ d) ≤
      Real.sqrt (∫ ω, (∑ t : Fin T, (c.eval t ω) ^ 2) ∂(seqGaussianLaw ν₀ d))) ∧
  (∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {E : Set Ω}, MeasurableSet E →
    ∀ {R : Ω → ℝ}, Integrable R P →
      Integrable (E.indicator (fun ω => Real.exp (R ω))) P →
      0 < (P E).toReal →
      (P E).toReal * Real.exp ((∫ ω, E.indicator R ω ∂P) / (P E).toReal) ≤
        ∫ ω, E.indicator (fun ω => Real.exp (R ω)) ω ∂P) ∧
  (∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {Z : Ω → ℝ} {v : ℝ≥0}, 0 < (v : ℝ) → P.map Z = gaussianReal 0 v →
    ∀ {u : ℝ}, 0 ≤ u →
      (P {ω | u ≤ Z ω}).toReal ≤ Real.exp (-u ^ 2 / (2 * (v : ℝ))) ∧
      (P {ω | Z ω ≤ -u}).toReal ≤ Real.exp (-u ^ 2 / (2 * (v : ℝ)))) ∧
  (∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {W : Ω → ℝ} (m : ℕ) {a D : ℝ}, 0 < a → 0 < D →
    P.map W = gaussianReal ((m : ℝ) * a) (m : ℝ≥0) →
    (P {ω | W ω < D}).toReal ≤ Real.exp (-(1 / 2 : ℝ) * (m : ℝ) * a ^ 2 + D * a))

theorem checkedModelAndPreliminaryLemmas.{u} : modelAndPreliminaryLemmas.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K T A μ
    exact ⟨runStreams_map_eq_policyLaw A μ, streamErrorProb_eq_errorProb A μ⟩
  · intro Ω₀ _ T ν₀ d₁ d₂
    exact seqGaussianLaw_eq_withDensity ν₀ d₁ d₂
  · intro Ω₀ _ T ν₀ _ d t
    exact noise_moments ν₀ d t
  · intro Ω₀ _ T ν₀ _ d c C hc
    exact martingale_diff_isometry ν₀ d c C hc
  · intro Ω _ P _ E hE R hR hexp hq
    exact exp_jensen_indicator hE hR hexp hq
  · intro Ω _ P _ Z v hv hZ u hu
    exact ⟨gaussian_chernoff_ge hv hZ hu, gaussian_chernoff_le hv hZ hu⟩
  · intro Ω _ P _ W m a D ha hD hW
    exact gaussian_linear_shift_lt m ha hD hW

-- Target 2: Proposition 4.1 (Universal pointwise upper bound over consistent families)
def consistentUpperBound.{u} : Prop :=
  ∀ {K : ℕ} (hK : 2 ≤ K) (A : PolicyFamily.{u} K), Consistent A →
    ∀ {μ : Fin K → ℝ}, Admissible μ →
      exponent A μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * minSq (by omega) μ)

theorem checkedConsistentUpperBound.{u} : consistentUpperBound.{u} :=
  fun hK A hA _ hμ => consistent_exponent_le hK A hA hμ

-- Target 3: Proposition 4.2 (Sequential-certification family A^{(s)})
def sequentialCertificationFamily.{u} : Prop :=
  ∀ {K : ℕ} (hK : 2 ≤ K) (s : SignVec K),
    Consistent (seqCertFamily.{u} hK s) ∧
    ∀ {μ : Fin K → ℝ}, Admissible μ → trueSign μ = s →
      ENNReal.ofReal ((1 / 2 : ℝ) * minSq (by omega) μ) ≤
        exponent (seqCertFamily.{u} hK s) μ

theorem checkedSequentialCertificationFamily.{u} : sequentialCertificationFamily.{u} :=
  fun hK s => ⟨seqCertFamily_consistent.{u} hK s,
    fun hμ hs => seqCertFamily_exponent_ge.{u} hK s hμ hs⟩

-- Target 4: Theorem 1 (Exact pointwise supremum over consistent families)
def exactPointwiseSupremum.{u} : Prop :=
  ∀ {K : ℕ} (hK : 2 ≤ K) {μ : Fin K → ℝ}, Admissible μ →
    supConsistentExponent.{u} K μ = ENNReal.ofReal ((1 / 2 : ℝ) * minSq (by omega) μ) ∧
    Consistent (seqCertFamily.{u} hK (trueSign μ)) ∧
    exponent (seqCertFamily.{u} hK (trueSign μ)) μ =
      ENNReal.ofReal ((1 / 2 : ℝ) * minSq (by omega) μ)

theorem checkedExactPointwiseSupremum.{u} : exactPointwiseSupremum.{u} :=
  fun hK _ hμ => exact_pointwise_supremum.{u} hK hμ

-- Target 5: Theorem 2 Part 1 (Finite-budget Bayes lower bound on the hypercube)
def hypercubeBayesLowerBound.{u} : Prop :=
  ∀ {K T : ℕ}, 2 ≤ K → K ≤ T → ∀ (A : Policy.{u} K T),
    ((2 : ℝ) ^ K)⁻¹ *
        Real.exp (-(2 * (K : ℝ) / ((K : ℝ) + 1) ^ 2) * (T : ℝ) - 3 * Real.sqrt (T : ℝ) - 2) ≤
      hypercubeAvgError A

theorem checkedHypercubeBayesLowerBound.{u} : hypercubeBayesLowerBound.{u} :=
  fun hK hT A => hypercube_avg_error_lower_bound hK hT A

-- Target 6: Theorem 2 Part 2 (Asymptotic hypercube minimax ceiling)
def hypercubeMinimaxCeiling.{u} : Prop :=
  ∀ {K : ℕ}, 2 ≤ K → ∀ (A : PolicyFamily.{u} K),
    ∃ s : SignVec K,
      exponent A (signVecToMean s) ≤ ENNReal.ofReal (2 * (K : ℝ) / ((K : ℝ) + 1) ^ 2)

theorem checkedHypercubeMinimaxCeiling.{u} : hypercubeMinimaxCeiling.{u} :=
  fun hK A => hypercube_minimax_ceiling hK A

-- Target 7: Corollary 6.1 (Main disproof of FRL-348) and Section 7.1 static oracle separation
def mainDisproof.{u} : Prop :=
  (∀ {K : ℕ}, 2 ≤ K →
    ¬ ∃ A : PolicyFamily.{u} K, Consistent A ∧
      ∀ μ : Fin K → ℝ, Admissible μ → exponent A μ = supConsistentExponent.{u} K μ) ∧
  (∀ {K : ℕ} (hK : 2 ≤ K) {μ : Fin K → ℝ}, Admissible μ →
    staticOracleExponent μ < (1 / 2 : ℝ) * minSq (by omega) μ) ∧
  (∀ {K : ℕ}, 2 ≤ K → ∀ (s : SignVec K),
    staticOracleExponent (signVecToMean s) = 1 / (2 * (K : ℝ)) ∧
    1 / (2 * (K : ℝ)) < 2 * (K : ℝ) / ((K : ℝ) + 1) ^ 2 ∧
    2 * (K : ℝ) / ((K : ℝ) + 1) ^ 2 < 1 / 2)

theorem checkedMainDisproof.{u} : mainDisproof.{u} :=
  ⟨fun hK => frl_348_disproof.{u} hK,
   fun hK _ hμ => staticOracle_lt_pointwise_sup hK hμ,
   fun hK s => staticOracle_hypercube_chain hK s⟩

end

end Certificate

end FrontierRL.Thresholding348

-- Public target comparisons and axiom reports.
example : FrontierRL.Thresholding348.Certificate.modelAndPreliminaryLemmas := FrontierRL.Thresholding348.Certificate.checkedModelAndPreliminaryLemmas
#print axioms FrontierRL.Thresholding348.Certificate.checkedModelAndPreliminaryLemmas
example : FrontierRL.Thresholding348.Certificate.consistentUpperBound := FrontierRL.Thresholding348.Certificate.checkedConsistentUpperBound
#print axioms FrontierRL.Thresholding348.Certificate.checkedConsistentUpperBound
example : FrontierRL.Thresholding348.Certificate.sequentialCertificationFamily := FrontierRL.Thresholding348.Certificate.checkedSequentialCertificationFamily
#print axioms FrontierRL.Thresholding348.Certificate.checkedSequentialCertificationFamily
example : FrontierRL.Thresholding348.Certificate.exactPointwiseSupremum := FrontierRL.Thresholding348.Certificate.checkedExactPointwiseSupremum
#print axioms FrontierRL.Thresholding348.Certificate.checkedExactPointwiseSupremum
example : FrontierRL.Thresholding348.Certificate.hypercubeBayesLowerBound := FrontierRL.Thresholding348.Certificate.checkedHypercubeBayesLowerBound
#print axioms FrontierRL.Thresholding348.Certificate.checkedHypercubeBayesLowerBound
example : FrontierRL.Thresholding348.Certificate.hypercubeMinimaxCeiling := FrontierRL.Thresholding348.Certificate.checkedHypercubeMinimaxCeiling
#print axioms FrontierRL.Thresholding348.Certificate.checkedHypercubeMinimaxCeiling
example : FrontierRL.Thresholding348.Certificate.mainDisproof := FrontierRL.Thresholding348.Certificate.checkedMainDisproof
#print axioms FrontierRL.Thresholding348.Certificate.checkedMainDisproof

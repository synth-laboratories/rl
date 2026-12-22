import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rel
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

namespace FrontierRL.Belief302

open scoped BigOperators
open Filter Topology

variable {I W Y : Type*} [Fintype I] [Fintype W] [Fintype Y]
variable [DecidableEq W]

abbrev Channel (I Y : Type*) := I → Y → ℝ

-- All rows are nonnegative and have unit total mass.
def IsChannel (K : Channel I Y) : Prop :=
  (∀ i y, 0 ≤ K i y) ∧ (∀ i, ∑ y, K i y = 1)

def IsPrior (p : I → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def wordProb (K : Channel I Y) (word : Y → W) (i : I) (z : W) : ℝ :=
  ∑ y, if word y = z then K i y else 0

def marginal (K : Channel I Y) (p : I → ℝ) (y : Y) : ℝ :=
  ∑ i, p i * K i y

def wordMass (K : Channel I Y) (word : Y → W) (p : I → ℝ) (z : W) : ℝ :=
  ∑ i, p i * wordProb K word i z

def rowMean (K : Channel I Y) (f : Y → ℝ) (i : I) : ℝ :=
  ∑ y, K i y * f y

def centered (K : Channel I Y) (word : Y → W) (p : I → ℝ) (f : Y → ℝ) : Prop :=
  ∀ z, ∑ y, (if word y = z then marginal K p y * f y else 0) = 0

def energy (K : Channel I Y) (p : I → ℝ) (f : Y → ℝ) : ℝ :=
  ∑ y, marginal K p y * (f y)^2

def backwardEnergy (K : Channel I Y) (p : I → ℝ) (f : Y → ℝ) : ℝ :=
  ∑ i, p i * (rowMean K f i)^2

def defect (K : Channel I Y) (p : I → ℝ) (f : Y → ℝ) : ℝ :=
  energy K p f - backwardEnergy K p f

def rowResidual (K : Channel I Y) (p : I → ℝ) (f : Y → ℝ)
    (i : I) (y : Y) : ℝ :=
  p i * K i y * (f y - rowMean K f i)^2

noncomputable def amplitude (K : Channel I Y) (p : I → ℝ) (f : Y → ℝ)
    (i : I) : ℝ :=
  Real.sqrt (p i) * rowMean K f i

noncomputable def centeredRowSum (K : Channel I Y) (word : Y → W) (p : I → ℝ)
    (f : Y → ℝ) (z : W) : ℝ :=
  ∑ i, Real.sqrt (p i) * wordProb K word i z * amplitude K p f i

def normalized (K : Channel I Y) (word : Y → W) (p : I → ℝ) (f : Y → ℝ) : Prop :=
  centered K word p f ∧ energy K p f = 1

-- Inserting zero implements the empty eligible-test convention.
noncomputable def ratio (K : Channel I Y) (word : Y → W) (p : I → ℝ) : ℝ :=
  sSup (insert 0 {r | ∃ f : Y → ℝ,
    centered K word p f ∧ 0 < energy K p f ∧
    r = backwardEnergy K p f / energy K p f})

-- The nonpunctured relative-simplex envelope from the original question.
noncomputable def kappa (K : Channel I Y) (word : Y → W) (τ : ℕ)
    (p : I → ℝ) : EReal :=
  if ratio K word p = 0 then ⊤ else
    ((-Real.log (ratio K word p) / (τ : ℝ) : ℝ) : EReal)

def lowerEnvelopeZero (K : Channel I Y) (word : Y → W) (τ : ℕ) (ρ : I → ℝ) : Prop :=
  Filter.liminf (kappa K word τ) (𝓝[{p | IsPrior p}] ρ) = 0

def upperRatioOne (K : Channel I Y) (word : Y → W) (ρ : I → ℝ) : Prop :=
  Filter.limsup (ratio K word) (𝓝[{p | IsPrior p}] ρ) = 1

-- Sequence formulation used exclusively in the finite-support core.
def singularSequence (K : Channel I Y) (word : Y → W) (ρ : I → ℝ) : Prop :=
  ∃ p : ℕ → I → ℝ, ∃ f : ℕ → Y → ℝ,
    (∀ n, IsPrior (p n)) ∧ Tendsto p atTop (𝓝 ρ) ∧
    (∀ n, normalized K word (p n) (f n)) ∧
    Tendsto (fun n => defect K (p n) (f n)) atTop (𝓝 0)

-- Common positive-probability joint word/endpoint outcome.
def overlap (K : Channel I Y) (i j : I) : Prop :=
  ∃ y, 0 < K i y ∧ 0 < K j y

def rowCovered (K : Channel I Y) (word : Y → W) (i : I) : Prop :=
  ∀ z, 0 < wordProb K word i z →
    ∃ j, ¬ overlap K i j ∧ 0 < wordProb K word j z

def enlargedSupport (K : Channel I Y) (word : Y → W) (ρ : I → ℝ) : Prop :=
  ∃ i, (∀ j, 0 < ρ j → ¬ overlap K i j) ∧ rowCovered K word i

-- A nonzero vector on occupied components in the kernel of the word matrix.
def fixedKernel (K : Channel I Y) (word : Y → W) (ρ : I → ℝ) : Prop :=
  ∃ g : I → ℝ,
    (∃ i, 0 < ρ i ∧ g i ≠ 0) ∧
    (∀ i j, 0 < ρ i → 0 < ρ j → overlap K i j → g i = g j) ∧
    (∀ z, ∑ i, ρ i * wordProb K word i z * g i = 0)

-- A row-wise error certificate, uniform over all positive entries of K.
def errorBound (K : Channel I Y) (p : I → ℝ) (f : Y → ℝ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ i y, 0 < K i y →
    |Real.sqrt (p i) * (f y - rowMean K f i)| ≤ ε

-- Finite support-only necessity, without hierarchy extraction.
def directNecessity (K : Channel I Y) (word : Y → W) (ρ : I → ℝ) : Prop :=
  IsChannel K → IsPrior ρ →
    singularSequence K word ρ → fixedKernel K word ρ ∨ enlargedSupport K word ρ

def directSufficiency (K : Channel I Y) (word : Y → W) (ρ : I → ℝ) : Prop :=
  IsChannel K → IsPrior ρ →
    fixedKernel K word ρ ∨ enlargedSupport K word ρ → singularSequence K word ρ

def fullCharacterization (K : Channel I Y) (word : Y → W) (τ : ℕ) (ρ : I → ℝ) : Prop :=
  IsChannel K → IsPrior ρ → 0 < τ →
    (lowerEnvelopeZero K word τ ρ ↔ fixedKernel K word ρ ∨ enlargedSupport K word ρ)

section ComponentMatrix

variable {C : Type*} [Fintype C] [DecidableEq C]

def supportAdj (K : Channel I Y) (ρ : I → ℝ) (i j : I) : Prop :=
  0 < ρ i ∧ 0 < ρ j ∧ overlap K i j

-- Labels represent components of the positive-prior induced overlap graph.
def componentLabels (K : Channel I Y) (ρ : I → ℝ) (label : I → C) : Prop :=
  (∀ c, ∃ i, 0 < ρ i ∧ label i = c) ∧
  (∀ i j, 0 < ρ i → 0 < ρ j →
    (label i = label j ↔ Relation.EqvGen (supportAdj K ρ) i j))

def componentMatrix (K : Channel I Y) (word : Y → W) (ρ : I → ℝ)
    (label : I → C) : Matrix W C ℝ :=
  fun z c => ∑ i, if label i = c then ρ i * wordProb K word i z else 0

def componentKernel (K : Channel I Y) (word : Y → W) (ρ : I → ℝ)
    (label : I → C) : Prop :=
  ∃ v : C → ℝ, (∃ c, v c ≠ 0) ∧
    ∀ z, ∑ c, componentMatrix K word ρ label z c * v c = 0

end ComponentMatrix

section HMM

variable [DecidableEq I]

-- Probability of the prescribed emissions and hidden transitions along a path.
def pathWeight (A : I → I → ℝ) (H : Channel I W) {τ : ℕ}
    (w : Fin τ → W) (path : Fin (τ+1) → I) : ℝ :=
  ∏ t, H (path t.castSucc) (w t) * A (path t.castSucc) (path t.succ)

-- The finite word/terminal-state channel, using pre-transition emissions.
def blockChannel (A : I → I → ℝ) (H : Channel I W) (τ : ℕ) :
    Channel I ((Fin τ → W) × I) :=
  fun i y => ∑ path : Fin (τ+1) → I,
    if path 0 = i ∧ path (Fin.last τ) = y.2 then pathWeight A H y.1 path else 0

-- Equivalent recursive definition. Prove its row-sum law by induction on τ.
def recursiveBlock (A : I → I → ℝ) (H : Channel I W) :
    (τ : ℕ) → Channel I ((Fin τ → W) × I)
  | 0 => fun i y => if i = y.2 then 1 else 0
  | n+1 => fun i y => H i (y.1 0) *
      ∑ j, A i j * recursiveBlock A H n j (fun t => y.1 t.succ, y.2)

end HMM

end FrontierRL.Belief302

namespace FrontierRL.Belief302.Algebra

open scoped BigOperators
open Filter Topology

variable {I W Y : Type*} [Fintype I] [Fintype W] [Fintype Y]
variable [DecidableEq W]

theorem checkedDefectIdentity {K : Channel I Y} (hK : IsChannel K)
    (p : I → ℝ) (f : Y → ℝ) :
    defect K p f = ∑ i, ∑ y, rowResidual K p f i y := by
  have henergy : energy K p f = ∑ i, p i * ∑ y, K i y * (f y)^2 := by
    unfold energy marginal
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have hrow (i : I) :
      (∑ y, K i y * (f y - rowMean K f i)^2) =
        (∑ y, K i y * (f y)^2) - (rowMean K f i)^2 := by
    have hterm (y : Y) :
        K i y * (f y - rowMean K f i)^2 =
          K i y * (f y)^2 - (2 * rowMean K f i) * (K i y * f y) +
            (rowMean K f i)^2 * K i y := by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hK.2 i]
    unfold rowMean
    ring
  unfold defect
  rw [henergy]
  unfold backwardEnergy
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold rowResidual
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hrow i]
  ring

theorem checkedNonnegativeDefect {K : Channel I Y} (hK : IsChannel K)
    {p : I → ℝ} (hp : IsPrior p) (f : Y → ℝ) : 0 ≤ defect K p f := by
  rw [checkedDefectIdentity hK]
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (hp.1 i) (hK.1 i y)) (sq_nonneg _)

theorem checkedBackwardNonnegative {K : Channel I Y}
    {p : I → ℝ} (hp : IsPrior p) (f : Y → ℝ) : 0 ≤ backwardEnergy K p f := by
  unfold backwardEnergy
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) (sq_nonneg _)

theorem checkedAmplitudeEnergy {K : Channel I Y}
    {p : I → ℝ} (hp : IsPrior p) (f : Y → ℝ) :
    (∑ i, (amplitude K p f i)^2) = backwardEnergy K p f := by
  unfold backwardEnergy amplitude
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow, Real.sq_sqrt (hp.1 i)]

omit [Fintype W] in
theorem checkedNormalize {K : Channel I Y} {word : Y → W}
    {p : I → ℝ} {f : Y → ℝ} (hc : centered K word p f)
    (he : 0 < energy K p f) :
    normalized K word p (fun y => f y / Real.sqrt (energy K p f)) ∧
    backwardEnergy K p (fun y => f y / Real.sqrt (energy K p f)) =
      backwardEnergy K p f / energy K p f := by
  let d := Real.sqrt (energy K p f)
  have hd2 : d^2 = energy K p f := Real.sq_sqrt he.le
  change normalized K word p (fun y => f y / d) ∧
    backwardEnergy K p (fun y => f y / d) = backwardEnergy K p f / energy K p f
  have hrow (i : I) : rowMean K (fun y => f y / d) i = rowMean K f i / d := by
    unfold rowMean
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro y _
    ring
  constructor
  · constructor
    · intro z
      have hterm (y : Y) :
          (if word y = z then marginal K p y * (f y / d) else 0) =
            (if word y = z then marginal K p y * f y else 0) / d := by
        split <;> simp_all [mul_div_assoc]
      simp_rw [hterm, ← Finset.sum_div, hc z, zero_div]
    · unfold energy
      simp_rw [div_pow, ← mul_div_assoc, ← Finset.sum_div, hd2]
      change energy K p f / energy K p f = 1
      exact div_self he.ne'
  · unfold backwardEnergy
    simp_rw [hrow, div_pow, ← mul_div_assoc, ← Finset.sum_div, hd2]

theorem checkedPositiveEntryMinimum (K : Channel I Y) :
    ∃ c : ℝ, 0 < c ∧ ∀ i y, 0 < K i y → c ≤ K i y := by
  classical
  let s := ((Finset.univ : Finset (I × Y)).image fun ij => K ij.1 ij.2).filter
    fun x => 0 < x
  by_cases hs : s.Nonempty
  · refine ⟨s.min' hs, ?_, ?_⟩
    · have hm : s.min' hs ∈ s := Finset.min'_mem _ _
      exact (Finset.mem_filter.mp hm).2
    · intro i y hy
      apply Finset.min'_le
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(i,y), Finset.mem_univ _, rfl⟩, hy⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    intro i y hy
    exfalso
    apply hs
    exact ⟨K i y, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(i,y), Finset.mem_univ _, rfl⟩, hy⟩⟩

theorem checkedErrorBound {K : Channel I Y} (hK : IsChannel K)
    {p : I → ℝ} (hp : IsPrior p) (f : Y → ℝ) {c : ℝ} (hc : 0 < c)
    (hmin : ∀ i y, 0 < K i y → c ≤ K i y) :
    errorBound K p f (Real.sqrt (defect K p f / c)) := by
  classical
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  intro i y hy
  have hnon (j : I) (z : Y) : 0 ≤ rowResidual K p f j z :=
    mul_nonneg (mul_nonneg (hp.1 j) (hK.1 j z)) (sq_nonneg _)
  have hres : rowResidual K p f i y ≤ defect K p f := by
    rw [checkedDefectIdentity hK]
    exact le_trans (Finset.single_le_sum (fun j _ => hnon i j) (Finset.mem_univ y))
      (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun z _ => hnon j z)
        (Finset.mem_univ i))
  have hsq : (Real.sqrt (p i) * (f y - rowMean K f i))^2 =
      p i * (f y - rowMean K f i)^2 := by
    rw [mul_pow, Real.sq_sqrt (hp.1 i)]
  have hprod : (p i * (f y - rowMean K f i)^2) * c ≤ defect K p f := by
    calc
      _ ≤ (p i * (f y - rowMean K f i)^2) * K i y :=
        mul_le_mul_of_nonneg_left (hmin i y hy) (mul_nonneg (hp.1 i) (sq_nonneg _))
      _ = rowResidual K p f i y := by unfold rowResidual; ring
      _ ≤ _ := hres
  have hs : (Real.sqrt (p i) * (f y - rowMean K f i))^2 ≤ defect K p f / c := by
    rw [hsq, le_div_iff₀ hc]
    exact hprod
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hs

theorem checkedOverlapEstimate {K : Channel I Y} {p : I → ℝ}
    (hp : IsPrior p) {f : Y → ℝ} {ε : ℝ} (he : errorBound K p f ε)
    {i j : I} (ho : overlap K i j) :
    |Real.sqrt (p j) * amplitude K p f i -
      Real.sqrt (p i) * amplitude K p f j| ≤
        ε * (Real.sqrt (p i) + Real.sqrt (p j)) := by
  obtain ⟨y, hi, hj⟩ := ho
  have hsi : 0 ≤ Real.sqrt (p i) := by
    calc
      0 = Real.sqrt 0 := Real.sqrt_zero.symm
      _ ≤ _ := Real.sqrt_le_sqrt (hp.1 i)
  have hsj : 0 ≤ Real.sqrt (p j) := by
    calc
      0 = Real.sqrt 0 := Real.sqrt_zero.symm
      _ ≤ _ := Real.sqrt_le_sqrt (hp.1 j)
  have hmul :
      Real.sqrt (p j) * amplitude K p f i -
      Real.sqrt (p i) * amplitude K p f j =
      Real.sqrt (p i) * (Real.sqrt (p j) * (f y - rowMean K f j)) -
      Real.sqrt (p j) * (Real.sqrt (p i) * (f y - rowMean K f i)) := by
    unfold amplitude
    ring
  rw [hmul]
  calc
    _ ≤ |Real.sqrt (p i) * (Real.sqrt (p j) * (f y - rowMean K f j))| +
        |Real.sqrt (p j) * (Real.sqrt (p i) * (f y - rowMean K f i))| := abs_sub _ _
    _ = Real.sqrt (p i) * |Real.sqrt (p j) * (f y - rowMean K f j)| +
        Real.sqrt (p j) * |Real.sqrt (p i) * (f y - rowMean K f i)| := by
      simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ Real.sqrt (p i) * ε + Real.sqrt (p j) * ε :=
      add_le_add (mul_le_mul_of_nonneg_left (he.2 j y hj) hsi)
        (mul_le_mul_of_nonneg_left (he.2 i y hi) hsj)
    _ = _ := by ring

omit [Fintype I] [Fintype W] in
theorem checkedWordProbNonnegative {K : Channel I Y} (hK : IsChannel K)
    (word : Y → W) (i : I) (z : W) : 0 ≤ wordProb K word i z := by
  unfold wordProb
  exact Finset.sum_nonneg fun y _ => by split <;> simp_all [hK.1 i y]

omit [Fintype W] in
theorem checkedCenteredRows {K : Channel I Y} (hK : IsChannel K)
    {word : Y → W} {p : I → ℝ} (hp : IsPrior p) {f : Y → ℝ}
    {ε : ℝ} (he : errorBound K p f ε) (hc : centered K word p f) (z : W) :
    |centeredRowSum K word p f z| ≤
      ε * (∑ j, Real.sqrt (p j) * wordProb K word j z) := by
  classical
  let Q : I → Y → ℝ := fun j y => if word y = z then K j y else 0
  let S : I → Y → ℝ := fun j y =>
    Real.sqrt (p j) * Q j y * (Real.sqrt (p j) * (rowMean K f j - f y))
  have hQ (j : I) (y : Y) : 0 ≤ Q j y := by unfold Q; split <;> simp_all [hK.1 j y]
  have hcenter : (∑ j, ∑ y, p j * Q j y * f y) = 0 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ y, (if word y = z then marginal K p y * f y else 0) := by
        apply Finset.sum_congr rfl
        intro y _
        unfold Q marginal
        split <;> simp_all [Finset.sum_mul]
      _ = 0 := hc z
  have hrow (j : I) :
      (∑ y, S j y) =
      Real.sqrt (p j) * wordProb K word j z * amplitude K p f j -
        ∑ y, p j * Q j y * f y := by
    have hterm (y : Y) : S j y =
        p j * rowMean K f j * Q j y - p j * Q j y * f y := by
      unfold S
      have hs : (Real.sqrt (p j))^2 = p j := Real.sq_sqrt (hp.1 j)
      calc
        _ = (Real.sqrt (p j))^2 * (Q j y * (rowMean K f j - f y)) := by ring
        _ = _ := by rw [hs]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hmul : p j * rowMean K f j * (∑ y, Q j y) =
        Real.sqrt (p j) * wordProb K word j z * amplitude K p f j := by
      unfold amplitude wordProb Q
      calc
        _ = (Real.sqrt (p j))^2 * rowMean K f j * (∑ y, if word y = z then K j y else 0) := by
          rw [Real.sq_sqrt (hp.1 j)]
        _ = _ := by ring
    rw [hmul]
  have hsum : centeredRowSum K word p f z = ∑ j, ∑ y, S j y := by
    simp_rw [hrow, Finset.sum_sub_distrib, hcenter, sub_zero, centeredRowSum]
  have hterm (j : I) (y : Y) : |S j y| ≤ ε * (Real.sqrt (p j) * Q j y) := by
    by_cases hy : 0 < Q j y
    · have hKy : 0 < K j y := by unfold Q at hy; split at hy <;> simp_all
      have herr : |Real.sqrt (p j) * (rowMean K f j - f y)| ≤ ε := by
        have hneg : Real.sqrt (p j) * (rowMean K f j - f y) =
          -(Real.sqrt (p j) * (f y - rowMean K f j)) := by ring
        rw [hneg, abs_neg]
        exact he.2 j y hKy
      unfold S
      rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hQ j y))]
      calc
        _ ≤ (Real.sqrt (p j) * Q j y) * ε :=
          mul_le_mul_of_nonneg_left herr (mul_nonneg (Real.sqrt_nonneg _) (hQ j y))
        _ = _ := by ring
    · have hzero : Q j y = 0 := le_antisymm (le_of_not_gt hy) (hQ j y)
      simp [S, hzero]
  rw [hsum]
  calc
    _ ≤ ∑ j, |∑ y, S j y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ∑ y, |S j y| := Finset.sum_le_sum fun j _ =>
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ∑ y, ε * (Real.sqrt (p j) * Q j y) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun y _ => hterm j y
    _ = _ := by simp_rw [← Finset.mul_sum, Q, wordProb]

end FrontierRL.Belief302.Algebra
namespace FrontierRL.Belief302.Algebra

open scoped BigOperators

variable {I W Y : Type*} [Fintype I] [Fintype W] [Fintype Y]
variable [DecidableEq W]

-- A word emitted exclusively by rows overlapping i controls i's normalized
-- amplitude. The estimate holds even when the marginal of the word is small.
omit [Fintype W] in
theorem checkedUncoveredAmplitude {K : Channel I Y} (hK : IsChannel K)
    {word : Y → W} {p : I → ℝ} (hp : IsPrior p) {f : Y → ℝ}
    {ε : ℝ} (he : errorBound K p f ε) (hc : centered K word p f)
    {i : I} {z : W} (hz : 0 < wordProb K word i z)
    (hall : ∀ j, 0 < wordProb K word j z → overlap K i j) :
    |amplitude K p f i| ≤
      ε * (2 + (∑ j, wordProb K word j z) / wordProb K word i z) := by
  classical
  let h : I → ℝ := fun j => Real.sqrt (p j)
  let P : I → ℝ := fun j => wordProb K word j z
  let a : I → ℝ := amplitude K p f
  let q : ℝ := ∑ j, p j * P j
  let r : ℝ := ∑ j, h j * P j * a j
  let u : ℝ := ∑ j, h j * P j
  let w : ℝ := ∑ j, P j
  change |a i| ≤ ε * (2 + w / P i)
  have hP (j : I) : 0 ≤ P j := checkedWordProbNonnegative hK word j z
  have hh (j : I) : 0 ≤ h j := Real.sqrt_nonneg _
  have hh2 (j : I) : (h j)^2 = p j := Real.sq_sqrt (hp.1 j)
  have hw : 0 ≤ w := Finset.sum_nonneg fun j _ => hP j
  have hε : 0 ≤ ε := he.1
  have hPi : 0 < P i := hz
  by_cases hpi : p i = 0
  · have ha : a i = 0 := by simp [a, amplitude, hpi]
    rw [ha, abs_zero]
    exact mul_nonneg hε (by positivity)
  have hpipos : 0 < p i := lt_of_le_of_ne (hp.1 i) (Ne.symm hpi)
  have hpq : p i * P i ≤ q :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hp.1 j) (hP j)) (Finset.mem_univ i)
  have hq : 0 < q := lt_of_lt_of_le (mul_pos hpipos hPi) hpq
  have hr : |r| ≤ ε * u := checkedCenteredRows hK hp he hc z
  have hcross (j : I) :
      |h j * P j * (h j * a i - h i * a j)| ≤
        ε * (h j * P j * (h i + h j)) := by
    by_cases hj : 0 < P j
    · have hest : |h j * a i - h i * a j| ≤ ε * (h i + h j) :=
        checkedOverlapEstimate hp he (hall j hj)
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hh j) (hP j))]
      calc
        _ ≤ (h j * P j) * (ε * (h i + h j)) :=
          mul_le_mul_of_nonneg_left hest (mul_nonneg (hh j) (hP j))
        _ = _ := by ring
    · have hzero : P j = 0 := le_antisymm (le_of_not_gt hj) (hP j)
      simp [hzero]
  have hid : q * a i - h i * r =
      ∑ j, h j * P j * (h j * a i - h i * a j) := by
    unfold q r
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hh2 j]
    ring
  have hgrid : (∑ j, h j * P j * (h i + h j)) = q + h i * u := by
    unfold q u
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hh2 j]
    ring
  have hsum : |q * a i - h i * r| ≤ ε * (q + h i * u) := by
    rw [hid, ← hgrid, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => hcross j)
  have hmain : q * |a i| ≤ ε * (q + 2 * h i * u) := by
    calc
      _ = |q * a i| := by rw [abs_mul, abs_of_nonneg hq.le]
      _ ≤ |q * a i - h i * r| + |h i * r| := by
        have hb := abs_add_le (q * a i - h i * r) (h i * r)
        rw [sub_add_cancel] at hb
        exact hb
      _ ≤ ε * (q + h i * u) + h i * (ε * u) := by
        rw [abs_mul, abs_of_nonneg (hh i)]
        exact add_le_add hsum (mul_le_mul_of_nonneg_left hr (hh i))
      _ = _ := by ring
  have htwo : 2 * h i * u ≤ p i * w + q := by
    unfold u w q
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have htwoij : 2 * h i * h j ≤ p i + p j := by
      nlinarith only [hh2 i, hh2 j, sq_nonneg (h i - h j)]
    calc
      _ = (2 * h i * h j) * P j := by ring
      _ ≤ (p i + p j) * P j := mul_le_mul_of_nonneg_right htwoij (hP j)
      _ = _ := by ring
  have hpiq : p i ≤ q / P i := (le_div_iff₀ hPi).2 hpq
  have hlast : q * |a i| ≤ q * (ε * (2 + w / P i)) := by
    calc
      _ ≤ ε * (q + (p i * w + q)) :=
        hmain.trans (mul_le_mul_of_nonneg_left (add_le_add_left htwo q) hε)
      _ ≤ ε * (q + ((q / P i) * w + q)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_right hpiq hw) q) q) hε
      _ = _ := by ring
  exact le_of_mul_le_mul_left hlast hq

end FrontierRL.Belief302.Algebra

namespace FrontierRL.Belief302.Necessity

open Filter Topology
open scoped BigOperators

variable {I W Y : Type*} [Fintype I] [Fintype Y] [DecidableEq W]

-- Only normalized row amplitudes enter the compactness argument.
theorem amplitudeLimitNecessity (K : Channel I Y) (word : Y → W) (ρ : I → ℝ)
    (hρ : IsPrior ρ) (p a : ℕ → I → ℝ) (ε : ℕ → ℝ)
    (hp : Tendsto p atTop (𝓝 ρ))
    (hε : Tendsto ε atTop (𝓝 0))
    (hbounded : ∀ n i, |a n i| ≤ 1)
    (hnorm : Tendsto (fun n => ∑ i, (a n i)^2) atTop (𝓝 1))
    (hcross : ∀ n i j, overlap K i j →
      |Real.sqrt (p n j) * a n i - Real.sqrt (p n i) * a n j| ≤
        ε n * (Real.sqrt (p n i) + Real.sqrt (p n j)))
    (hrows : ∀ n z, |∑ i, Real.sqrt (p n i) * wordProb K word i z * a n i| ≤
      ε n * ∑ i, Real.sqrt (p n i) * wordProb K word i z)
    (huncovered : ∀ n i z, 0 < wordProb K word i z →
      (∀ j, 0 < wordProb K word j z → overlap K i j) →
      |a n i| ≤ ε n * (2 + (∑ j, wordProb K word j z) / wordProb K word i z)) :
    fixedKernel K word ρ ∨ enlargedSupport K word ρ := by
  classical
  let cube : Set (I → ℝ) := {v | ∀ i, v i ∈ Set.Icc (-1 : ℝ) 1}
  have hcompact : IsCompact cube :=
    isCompact_pi_infinite (s := fun _ : I => Set.Icc (-1 : ℝ) 1) fun _ => isCompact_Icc
  have hmem : ∀ n, a n ∈ cube := fun n i => abs_le.mp (hbounded n i)
  obtain ⟨v, _, φ, hφ, hv⟩ := hcompact.tendsto_subseq hmem
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hA (i : I) : Tendsto (fun n => a (φ n) i) atTop (𝓝 (v i)) := tendsto_pi_nhds.mp hv i
  have hP (i : I) : Tendsto (fun n => p (φ n) i) atTop (𝓝 (ρ i)) :=
    tendsto_pi_nhds.mp (hp.comp hφtop) i
  have hS (i : I) : Tendsto (fun n => Real.sqrt (p (φ n) i)) atTop (𝓝 (Real.sqrt (ρ i))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp (hP i)
  have hE : Tendsto (fun n => ε (φ n)) atTop (𝓝 0) := hε.comp hφtop
  have hnormLim : Tendsto (fun n => ∑ i, (a (φ n) i)^2) atTop (𝓝 (∑ i, (v i)^2)) :=
    tendsto_finset_sum _ (fun i _ => (hA i).pow 2)
  have hnormOne : ∑ i, (v i)^2 = 1 := tendsto_nhds_unique hnormLim (hnorm.comp hφtop)
  have hnonzero : ∃ i, v i ≠ 0 := by
    by_contra! h
    simp [h] at hnormOne
  have hcrossLim (i j : I) (hover : overlap K i j) :
      Real.sqrt (ρ j) * v i = Real.sqrt (ρ i) * v j := by
    have hl := (((hS j).mul (hA i)).sub ((hS i).mul (hA j))).abs
    have hr : Tendsto (fun n => ε (φ n) *
        (Real.sqrt (p (φ n) i) + Real.sqrt (p (φ n) j))) atTop (𝓝 0) := by
      simpa only [zero_mul] using hE.mul ((hS i).add (hS j))
    have hle := le_of_tendsto_of_tendsto hl hr
      (Eventually.of_forall fun n => hcross (φ n) i j hover)
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  have hrowLim (z : W) : ∑ i, Real.sqrt (ρ i) * wordProb K word i z * v i = 0 := by
    have hl : Tendsto (fun n => ∑ i, Real.sqrt (p (φ n) i) * wordProb K word i z * a (φ n) i)
        atTop (𝓝 (∑ i, Real.sqrt (ρ i) * wordProb K word i z * v i)) :=
      tendsto_finset_sum _ (fun i _ => ((hS i).mul_const (wordProb K word i z)).mul (hA i))
    have hs : Tendsto (fun n => ∑ i, Real.sqrt (p (φ n) i) * wordProb K word i z)
        atTop (𝓝 (∑ i, Real.sqrt (ρ i) * wordProb K word i z)) :=
      tendsto_finset_sum _ (fun i _ => (hS i).mul_const (wordProb K word i z))
    have hr : Tendsto (fun n => ε (φ n) * ∑ i, Real.sqrt (p (φ n) i) * wordProb K word i z)
        atTop (𝓝 0) := by simpa only [zero_mul] using hE.mul hs
    have hle := le_of_tendsto_of_tendsto hl.abs hr (Eventually.of_forall fun n => hrows (φ n) z)
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  by_cases hvanish : ∃ i, ρ i = 0 ∧ v i ≠ 0
  · right
    obtain ⟨i, hiρ, hiv⟩ := hvanish
    refine ⟨i, ?_, ?_⟩
    · intro j hj hover
      have heq := hcrossLim i j hover
      rw [hiρ, Real.sqrt_zero, zero_mul] at heq
      exact hiv ((mul_eq_zero.mp heq).resolve_left (Real.sqrt_pos.2 hj).ne')
    · intro z hz
      by_contra hmissing
      have hover : ∀ j, 0 < wordProb K word j z → overlap K i j := by
        intro j hj
        by_contra hn
        exact hmissing ⟨j, hn, hj⟩
      have hr : Tendsto (fun n => ε (φ n) *
          (2 + (∑ j, wordProb K word j z) / wordProb K word i z)) atTop (𝓝 0) := by
        simpa only [zero_mul] using hE.mul_const
          (2 + (∑ j, wordProb K word j z) / wordProb K word i z)
      have hle := le_of_tendsto_of_tendsto (hA i).abs hr
        (Eventually.of_forall fun n => huncovered (φ n) i z hz hover)
      exact hiv (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  · left
    let g : I → ℝ := fun i => if 0 < ρ i then v i / Real.sqrt (ρ i) else 0
    refine ⟨g, ?_, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hnonzero
      have hp : 0 < ρ i := by
        by_contra! hn
        exact hvanish ⟨i, le_antisymm hn (hρ.1 i), hi⟩
      refine ⟨i, hp, ?_⟩
      dsimp [g]
      rw [if_pos hp]
      exact div_ne_zero hi (Real.sqrt_pos.2 hp).ne'
    · intro i j hi hj hover
      dsimp [g]
      rw [if_pos hi, if_pos hj]
      apply (div_eq_div_iff (Real.sqrt_pos.2 hi).ne' (Real.sqrt_pos.2 hj).ne').2
      have heq := hcrossLim i j hover
      simpa only [mul_comm] using heq
    · intro z
      calc
        ∑ i, ρ i * wordProb K word i z * g i =
          ∑ i, Real.sqrt (ρ i) * wordProb K word i z * v i := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases hi : 0 < ρ i
            · dsimp [g]
              rw [if_pos hi]
              have hsq := Real.sq_sqrt (hρ.1 i)
              calc
                ρ i * wordProb K word i z * (v i / Real.sqrt (ρ i)) =
                    (Real.sqrt (ρ i))^2 * wordProb K word i z * (v i / Real.sqrt (ρ i)) := by rw [hsq]
                _ = Real.sqrt (ρ i) * wordProb K word i z * v i := by
                    field_simp [(Real.sqrt_pos.2 hi).ne']
            · have hzero : ρ i = 0 := le_antisymm (le_of_not_gt hi) (hρ.1 i)
              simp [hzero]
        _ = 0 := hrowLim z

end FrontierRL.Belief302.Necessity

namespace FrontierRL.Belief302.Necessity

open Filter Topology
open scoped BigOperators

variable {I W Y : Type*} [Fintype I] [Fintype Y] [DecidableEq W]

theorem checkedDirectNecessityWithUncovered (K : Channel I Y) (word : Y → W) (ρ : I → ℝ)
    (hUncovered : ∀ {p : I → ℝ} {f : Y → ℝ} {ε : ℝ}, IsChannel K →
      IsPrior p → errorBound K p f ε → centered K word p f →
      ∀ {i : I} {z : W}, 0 < wordProb K word i z →
      (∀ j, 0 < wordProb K word j z → overlap K i j) →
      |amplitude K p f i| ≤ ε * (2 + (∑ j, wordProb K word j z) / wordProb K word i z)) :
    directNecessity K word ρ := by
  classical
  intro hK hρ hsingular
  obtain ⟨p, f, hp, hlim, hnormal, hdef⟩ := hsingular
  obtain ⟨c, hc, hmin⟩ := Algebra.checkedPositiveEntryMinimum K
  let a : ℕ → I → ℝ := fun n => amplitude K (p n) (f n)
  let ε : ℕ → ℝ := fun n => Real.sqrt (defect K (p n) (f n) / c)
  have hnonnegative (n : ℕ) : 0 ≤ defect K (p n) (f n) :=
    Algebra.checkedNonnegativeDefect hK (hp n) (f n)
  have herr (n : ℕ) : errorBound K (p n) (f n) (ε n) :=
    Algebra.checkedErrorBound hK (hp n) (f n) hc hmin
  have henergy (n : ℕ) : (∑ i, (a n i)^2) = 1 - defect K (p n) (f n) := by
    unfold a
    rw [Algebra.checkedAmplitudeEnergy (hp n), defect, (hnormal n).2]
    ring
  have hbounded (n : ℕ) (i : I) : |a n i| ≤ 1 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    have hi : (a n i)^2 ≤ ∑ j, (a n j)^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (a n j)) (Finset.mem_univ i)
    rw [henergy n] at hi
    linarith [hnonnegative n]
  have hε : Tendsto ε atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n => defect K (p n) (f n) / c) atTop (𝓝 0) := by
      simpa only [zero_div] using hdef.div_const c
    simpa only [ε, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
  have hnorm : Tendsto (fun n => ∑ i, (a n i)^2) atTop (𝓝 1) := by
    simp_rw [henergy]
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdef
  apply amplitudeLimitNecessity K word ρ hρ p a ε hlim hε hbounded hnorm
  · intro n i j ho
    exact Algebra.checkedOverlapEstimate (hp n) (herr n) ho
  · intro n z
    exact Algebra.checkedCenteredRows hK (hp n) (herr n) (hnormal n).1 z
  · intro n i z hz hall
    exact hUncovered hK (hp n) (herr n) (hnormal n).1 hz hall

theorem checkedDirectNecessity (K : Channel I Y) (word : Y → W) (ρ : I → ℝ) :
    directNecessity K word ρ :=
  checkedDirectNecessityWithUncovered K word ρ (by
    intro p f ε hK hp he hc i z hz hall
    exact Algebra.checkedUncoveredAmplitude hK hp he hc hz hall)

end FrontierRL.Belief302.Necessity

namespace FrontierRL.Belief302.Fixed

open scoped BigOperators
open Filter Topology

variable {I W Y : Type*} [Fintype I] [Fintype Y]
variable [DecidableEq W]

-- An occupied-component kernel lifts to a positive-energy centered test whose
-- row averages retain its entire energy.
theorem checkedFixedWitness {K : Channel I Y} {word : Y → W} {ρ : I → ℝ}
    (hK : IsChannel K) (hp : IsPrior ρ) (hk : fixedKernel K word ρ) :
    ∃ f : Y → ℝ, centered K word ρ f ∧ 0 < energy K ρ f ∧
      energy K ρ f = backwardEnergy K ρ f := by
  classical
  obtain ⟨g, ⟨i₀, hp₀, hg₀⟩, hconst, hw⟩ := hk
  let f : Y → ℝ := fun y =>
    if h : ∃ i, 0 < ρ i ∧ 0 < K i y then g (Classical.choose h) else 0
  have hf (i : I) (y : Y) (hi : 0 < ρ i) (hy : 0 < K i y) :
      f y = g i := by
    have h : ∃ j, 0 < ρ j ∧ 0 < K j y := ⟨i, hi, hy⟩
    have hj := Classical.choose_spec h
    exact (dif_pos h).trans (hconst _ _ hj.1 hi ⟨y, hj.2, hy⟩)
  have hterm (i : I) (y : Y) (e : ℕ) :
      ρ i * K i y * f y ^ e = ρ i * K i y * g i ^ e := by
    by_cases hi : 0 < ρ i
    · by_cases hy : 0 < K i y
      · rw [hf i y hi hy]
      · have hz : K i y = 0 := le_antisymm (le_of_not_gt hy) (hK.1 i y)
        simp [hz]
    · have hz : ρ i = 0 := le_antisymm (le_of_not_gt hi) (hp.1 i)
      simp [hz]
  have hmean (i : I) (hi : 0 < ρ i) : rowMean K f i = g i := by
    unfold rowMean
    calc
      (∑ y, K i y * f y) = ∑ y, K i y * g i := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : 0 < K i y
        · rw [hf i y hi hy]
        · have hz : K i y = 0 := le_antisymm (le_of_not_gt hy) (hK.1 i y)
          simp [hz]
      _ = g i := by rw [← Finset.sum_mul, hK.2 i, one_mul]
  have hc : centered K word ρ f := by
    intro z
    unfold marginal
    calc
      (∑ y, if word y = z then (∑ i, ρ i * K i y) * f y else 0) =
          ∑ y, ∑ i, if word y = z then ρ i * K i y * f y else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        split_ifs <;> simp [Finset.sum_mul]
      _ = ∑ i, ∑ y, if word y = z then ρ i * K i y * f y else 0 :=
        Finset.sum_comm
      _ = ∑ i, ∑ y, if word y = z then ρ i * K i y * g i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro y _
        split_ifs
        · simpa using hterm i y 1
        · rfl
      _ = ∑ i, ρ i * wordProb K word i z * g i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [wordProb, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y _
        split_ifs <;> simp
      _ = 0 := hw z
  have he : energy K ρ f = ∑ i, ρ i * g i ^ 2 := by
    unfold energy marginal
    calc
      (∑ y, (∑ i, ρ i * K i y) * f y ^ 2) =
          ∑ y, ∑ i, ρ i * K i y * f y ^ 2 := by simp_rw [Finset.sum_mul]
      _ = ∑ i, ∑ y, ρ i * K i y * f y ^ 2 := Finset.sum_comm
      _ = ∑ i, ∑ y, ρ i * K i y * g i ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro y _
        exact hterm i y 2
      _ = ∑ i, ρ i * g i ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_mul, ← Finset.mul_sum, hK.2 i, mul_one]
  have hb : backwardEnergy K ρ f = ∑ i, ρ i * g i ^ 2 := by
    unfold backwardEnergy
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < ρ i
    · rw [hmean i hi]
    · have hz : ρ i = 0 := le_antisymm (le_of_not_gt hi) (hp.1 i)
      simp [hz]
  have hpos : 0 < ∑ i, ρ i * g i ^ 2 := by
    refine Finset.sum_pos' (fun i _ => mul_nonneg (hp.1 i) (sq_nonneg _)) ?_
    exact ⟨i₀, Finset.mem_univ _, mul_pos hp₀ (sq_pos_of_ne_zero hg₀)⟩
  exact ⟨f, hc, he ▸ hpos, he.trans hb.symm⟩

-- Normalize the fixed witness and use the constant sequence of priors.
theorem checkedFixedSufficiency {K : Channel I Y} {word : Y → W}
    {ρ : I → ℝ} (hK : IsChannel K) (hp : IsPrior ρ)
    (hk : fixedKernel K word ρ) : singularSequence K word ρ := by
  obtain ⟨f, hc, he, hback⟩ := checkedFixedWitness hK hp hk
  obtain ⟨hn, hb⟩ := Algebra.checkedNormalize hc he
  let F : Y → ℝ := fun y => f y / Real.sqrt (energy K ρ f)
  have hdef : defect K ρ F = 0 := by
    change energy K ρ F - backwardEnergy K ρ F = 0
    have hnorm : normalized K word ρ F := hn
    change backwardEnergy K ρ F = backwardEnergy K ρ f / energy K ρ f at hb
    rw [hnorm.2, hb, ← hback, div_self (ne_of_gt he), sub_self]
  refine ⟨fun _ => ρ, fun _ => F, fun _ => hp, tendsto_const_nhds, fun _ => ?_, ?_⟩
  · exact hn
  · simpa only [hdef] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

section Components

variable {C : Type*} [Fintype C] [DecidableEq C]

omit [Fintype I] [Fintype Y] in
private theorem pathConstant {K : Channel I Y} {ρ : I → ℝ} {g : I → ℝ}
    (hconst : ∀ i j, 0 < ρ i → 0 < ρ j → overlap K i j → g i = g j)
    {i j : I} (h : Relation.EqvGen (supportAdj K ρ) i j) : g i = g j := by
  induction h with
  | rel i j h => exact hconst i j h.1 h.2.1 h.2.2
  | refl i => rfl
  | symm i j _ ih => exact ih.symm
  | trans i j k _ _ ih₁ ih₂ => exact ih₁.trans ih₂

-- A weighted word sum over components is exactly its weighted word sum over rows.
theorem checkedComponentSum (K : Channel I Y) (word : Y → W) (ρ : I → ℝ)
    (label : I → C) (v : C → ℝ) (z : W) :
    (∑ c, componentMatrix K word ρ label z c * v c) =
      ∑ i, ρ i * wordProb K word i z * v (label i) := by
  unfold componentMatrix
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have heq : (∑ c, (if label i = c then ρ i * wordProb K word i z else 0) * v c) =
      ∑ c : C, if label i = c then ρ i * wordProb K word i z * v c else 0 := by
    apply Finset.sum_congr rfl
    intro c _
    split_ifs <;> simp
  rw [heq, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

-- The row-vector kernel is equivalent to a nonzero kernel of the finite
-- word/component matrix.
theorem checkedComponentKernel {K : Channel I Y} {word : Y → W}
    {ρ : I → ℝ} {label : I → C} (hp : IsPrior ρ)
    (hl : componentLabels K ρ label) :
    fixedKernel K word ρ ↔ componentKernel K word ρ label := by
  classical
  constructor
  · rintro ⟨g, ⟨i₀, hi₀, hg₀⟩, hc, hw⟩
    let rep : C → I := fun c => Classical.choose (hl.1 c)
    have hrep (c : C) : 0 < ρ (rep c) ∧ label (rep c) = c :=
      Classical.choose_spec (hl.1 c)
    let v : C → ℝ := fun c => g (rep c)
    have hv (i : I) (hi : 0 < ρ i) : v (label i) = g i :=
      pathConstant hc ((hl.2 _ _ (hrep (label i)).1 hi).mp (hrep (label i)).2)
    refine ⟨v, ⟨label i₀, (hv i₀ hi₀).trans_ne hg₀⟩, fun z => ?_⟩
    rw [checkedComponentSum]
    calc
      (∑ i, ρ i * wordProb K word i z * v (label i)) =
          ∑ i, ρ i * wordProb K word i z * g i := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : 0 < ρ i
        · rw [hv i hi]
        · have hz : ρ i = 0 := le_antisymm (le_of_not_gt hi) (hp.1 i)
          simp [hz]
      _ = 0 := hw z
  · rintro ⟨v, ⟨c, hc⟩, hw⟩
    obtain ⟨i, hi, hiLabel⟩ := hl.1 c
    let g : I → ℝ := fun j => v (label j)
    have hg : g i ≠ 0 := by simpa [g, hiLabel] using hc
    refine ⟨g, ⟨i, hi, hg⟩, ?_, ?_⟩
    · intro a b ha hb hab
      have hEq := (hl.2 a b ha hb).mpr (Relation.EqvGen.rel a b ⟨ha, hb, hab⟩)
      simp only [g, hEq]
    · intro z
      exact (checkedComponentSum K word ρ label v z).symm.trans (hw z)

end Components

-- Components are the quotient of the occupied subtype by occupied graph connectivity.
def occupiedSetoid (K : Channel I Y) (ρ : I → ℝ) : Setoid {i : I // 0 < ρ i} where
  r i j := Relation.EqvGen (supportAdj K ρ) i.1 j.1
  iseqv := ⟨fun i => Relation.EqvGen.refl i.1,
    fun h => Relation.EqvGen.symm _ _ h,
    fun h₁ h₂ => Relation.EqvGen.trans _ _ _ h₁ h₂⟩

abbrev OccupiedComponent (K : Channel I Y) (ρ : I → ℝ) :=
  Quotient (occupiedSetoid K ρ)

noncomputable def occupiedFintype (K : Channel I Y) (ρ : I → ℝ) :
    Fintype (OccupiedComponent K ρ) := Fintype.ofFinite _

omit [Fintype Y] in
private theorem existsOccupied {ρ : I → ℝ} (hp : IsPrior ρ) : ∃ i, 0 < ρ i := by
  by_contra! h
  have hz (i : I) : ρ i = 0 := le_antisymm (h i) (hp.1 i)
  have hs : (∑ i, ρ i) = 0 := by simp [hz]
  linarith [hp.2]

-- Label occupied rows by their quotient class, extending to unoccupied rows
-- by an arbitrary occupied class. A probability prior always has one.
noncomputable def canonicalLabel (K : Channel I Y) (ρ : I → ℝ) (hp : IsPrior ρ) :
    I → OccupiedComponent K ρ := fun i => by
  classical
  exact if hi : 0 < ρ i then Quotient.mk _ ⟨i, hi⟩ else
    Quotient.mk _ ⟨Classical.choose (existsOccupied hp), Classical.choose_spec (existsOccupied hp)⟩

omit [Fintype Y] in
private theorem canonicalLabel_positive (K : Channel I Y) (ρ : I → ℝ) (hp : IsPrior ρ)
    (i : I) (hi : 0 < ρ i) :
    canonicalLabel K ρ hp i = Quotient.mk (occupiedSetoid K ρ) ⟨i, hi⟩ := by
  classical
  exact dif_pos hi

omit [Fintype Y] in
-- These canonical quotient labels satisfy both requirements of the shared
-- componentLabels predicate, for any prior.
theorem checkedCanonicalLabels {K : Channel I Y} {ρ : I → ℝ} (hp : IsPrior ρ) :
    componentLabels K ρ (canonicalLabel K ρ hp) := by
  constructor
  · intro c
    induction c using Quotient.inductionOn with
    | h i => exact ⟨i.1, i.2, canonicalLabel_positive K ρ hp i.1 i.2⟩
  · intro i j hi hj
    rw [canonicalLabel_positive K ρ hp i hi, canonicalLabel_positive K ρ hp j hj]
    constructor
    · intro h
      exact Quotient.exact h
    · intro h
      apply Quotient.sound
      exact h

omit [Fintype Y] in
-- In particular finite labels exist without a connected-component labeling
-- supplied by the caller.
theorem checkedComponentLabelsExist {K : Channel I Y} {ρ : I → ℝ} (hp : IsPrior ρ) :
    ∃ label : I → OccupiedComponent K ρ, componentLabels K ρ label :=
  ⟨canonicalLabel K ρ hp, checkedCanonicalLabels hp⟩

-- The finite kernel criterion can be applied to canonical labels directly.
theorem checkedCanonicalComponentKernel {K : Channel I Y} {word : Y → W}
    {ρ : I → ℝ} (hp : IsPrior ρ) :
    letI : Fintype (OccupiedComponent K ρ) := occupiedFintype K ρ
    letI : DecidableEq (OccupiedComponent K ρ) := Classical.decEq _
    fixedKernel K word ρ ↔ componentKernel K word ρ (canonicalLabel K ρ hp) := by
  letI : Fintype (OccupiedComponent K ρ) := occupiedFintype K ρ
  letI : DecidableEq (OccupiedComponent K ρ) := Classical.decEq _
  exact checkedComponentKernel hp (checkedCanonicalLabels hp)

end FrontierRL.Belief302.Fixed

namespace FrontierRL.Belief302.Enlarge

open scoped BigOperators
open Filter Topology

variable {I W Y : Type*} [Fintype I] [Fintype W] [Fintype Y] [DecidableEq W]

private theorem sumByWord (word : Y → W) (x : Y → ℝ) (v : W → ℝ) :
    (∑ y, x y * v (word y)) =
      ∑ z, (∑ y, if word y = z then x y else 0) * v z := by
  classical
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

omit [Fintype I] [Fintype W] in
private theorem wordProb_nonneg {K : Channel I Y} (hK : IsChannel K)
    (word : Y → W) (i : I) (z : W) : 0 ≤ wordProb K word i z := by
  unfold wordProb
  apply Finset.sum_nonneg
  intro y hy
  split <;> simp_all [hK.1]

omit [Fintype I] in
private theorem wordProb_total {K : Channel I Y} (hK : IsChannel K)
    (word : Y → W) (i : I) : (∑ z, wordProb K word i z) = 1 := by
  classical
  unfold wordProb
  rw [Finset.sum_comm]
  simpa using hK.2 i

omit [Fintype W] in
private theorem wordMass_eq {K : Channel I Y} (word : Y → W)
    (p : I → ℝ) (z : W) :
    wordMass K word p z = ∑ y, if word y = z then marginal K p y else 0 := by
  unfold wordMass wordProb marginal
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  split <;> simp_all

omit [Fintype W] in
private theorem wordMass_nonneg {K : Channel I Y} (hK : IsChannel K)
    {p : I → ℝ} (hp : IsPrior p) (word : Y → W) (z : W) :
    0 ≤ wordMass K word p z := by
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp.1 i) (wordProb_nonneg hK word i z))

omit [Fintype W] in
private theorem wordMass_lower {K : Channel I Y} (hK : IsChannel K)
    {p : I → ℝ} (hp : IsPrior p) (word : Y → W) (i : I) (z : W) :
    p i * wordProb K word i z ≤ wordMass K word p z := by
  classical
  exact Finset.single_le_sum (fun j _ => mul_nonneg (hp.1 j)
      (wordProb_nonneg hK word j z)) (Finset.mem_univ i)

omit [Fintype I] in
private theorem overlap_self {K : Channel I Y} (hK : IsChannel K) (i : I) :
    overlap K i i := by
  by_contra hn
  have hz : ∀ y, K i y = 0 := by
    intro y
    have hh : ¬ 0 < K i y := fun hy => hn ⟨y, hy, hy⟩
    exact le_antisymm (le_of_not_gt hh) (hK.1 i y)
  have hsum := hK.2 i
  simp [hz] at hsum

private noncomputable def blockers (K : Channel I Y) (i j : I) : ℝ := by
  classical
  exact if ¬ overlap K i j then 1 else 0

private noncomputable def spike (i j : I) : ℝ := by
  classical
  exact if i = j then 1 else 0

private noncomputable def mixDenom (K : Channel I Y) (i : I) (t : ℝ) : ℝ :=
  1 + t * (∑ j, blockers K i j) + t ^ 2

private noncomputable def mixPrior (K : Channel I Y) (ρ : I → ℝ)
    (i : I) (t : ℝ) (j : I) : ℝ :=
  (ρ j + t * blockers K i j + t ^ 2 * spike i j) / mixDenom K i t

omit [Fintype I] [Fintype Y] in
private theorem blockers_nonneg (K : Channel I Y) (i j : I) :
    0 ≤ blockers K i j := by
  classical
  unfold blockers
  split <;> norm_num

omit [Fintype I] in
private theorem spike_nonneg (i j : I) : 0 ≤ spike i j := by
  classical
  unfold spike
  split <;> norm_num

omit [Fintype Y] in
private theorem mixDenom_pos (K : Channel I Y) (i : I) {t : ℝ} (ht : 0 < t) :
    0 < mixDenom K i t := by
  unfold mixDenom
  have hb := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => blockers_nonneg K i j)
  positivity

omit [Fintype Y] in
private theorem mixPrior_isPrior {K : Channel I Y} {ρ : I → ℝ} (hρ : IsPrior ρ)
    (i : I) {t : ℝ} (ht : 0 < t) : IsPrior (mixPrior K ρ i t) := by
  classical
  constructor
  · intro j
    apply div_nonneg _ (mixDenom_pos K i ht).le
    exact add_nonneg (add_nonneg (hρ.1 j) (mul_nonneg ht.le (blockers_nonneg K i j)))
      (mul_nonneg (sq_nonneg t) (spike_nonneg i j))
  · unfold mixPrior
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hρ.2]
    have hs : (∑ j, spike i j) = 1 := by simp [spike]
    rw [hs, mul_one]
    exact mul_inv_cancel₀ (mixDenom_pos K i ht).ne'

private theorem mixPrior_at {K : Channel I Y} (hK : IsChannel K) {ρ : I → ℝ}
    (hρ : IsPrior ρ) (i : I) (hdisj : ∀ j, 0 < ρ j → ¬ overlap K i j)
    (t : ℝ) : mixPrior K ρ i t i = t^2 / mixDenom K i t := by
  classical
  have hz : ρ i = 0 := le_antisymm
    (le_of_not_gt (fun h => hdisj i h (overlap_self hK i))) (hρ.1 i)
  simp [mixPrior, blockers, spike, overlap_self hK i, hz]

omit [Fintype Y] in
private theorem mixPrior_support {K : Channel I Y} {ρ : I → ℝ} (hρ : IsPrior ρ)
    (i : I) (hdisj : ∀ j, 0 < ρ j → ¬ overlap K i j)
    (t : ℝ) (j : I) (hj : j ≠ i) (ho : overlap K i j) :
    mixPrior K ρ i t j = 0 := by
  classical
  have hz : ρ j = 0 := le_antisymm
    (le_of_not_gt (fun h => hdisj j h ho)) (hρ.1 j)
  simp [mixPrior, blockers, spike, ho, Ne.symm hj, hz]

omit [Fintype Y] in
private theorem mixPrior_blocker_lower {K : Channel I Y} {ρ : I → ℝ}
    (hρ : IsPrior ρ) (i : I) {t : ℝ} (ht : 0 < t) {j : I}
    (hj : ¬ overlap K i j) : t / mixDenom K i t ≤ mixPrior K ρ i t j := by
  classical
  unfold mixPrior
  apply div_le_div_of_nonneg_right _ (mixDenom_pos K i ht).le
  simp only [blockers, if_pos hj, mul_one]
  have h := mul_nonneg (sq_nonneg t) (spike_nonneg i j)
  linarith [hρ.1 j]

private noncomputable def mark (K : Channel I Y) (i : I) (y : Y) : ℝ :=
  if 0 < K i y then 1 else 0

omit [Fintype I] [Fintype Y] in
private theorem mark_sq (K : Channel I Y) (i : I) (y : Y) :
    (mark K i y)^2 = mark K i y := by unfold mark; split <;> norm_num

omit [Fintype I] in
private theorem mark_row {K : Channel I Y} (hK : IsChannel K) (i : I) (y : Y) :
    K i y * mark K i y = K i y := by
  unfold mark
  split <;> rename_i hy
  · ring
  · have hz := le_antisymm (le_of_not_gt hy) (hK.1 i y)
    simp [hz]

private theorem weighted_mark {K : Channel I Y} (hK : IsChannel K)
    {p : I → ℝ} (i : I)
    (hdisj : ∀ j, j ≠ i → overlap K i j → p j = 0) (y : Y) :
    marginal K p y * mark K i y = p i * K i y := by
  classical
  by_cases hi : 0 < K i y
  · simp only [mark, if_pos hi, mul_one, marginal]
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    intro j hj hji
    by_cases hjpos : 0 < K j y
    · rw [hdisj j hji ⟨y, hi, hjpos⟩, zero_mul]
    · rw [le_antisymm (le_of_not_gt hjpos) (hK.1 j y), mul_zero]
  · simp [mark, le_antisymm (le_of_not_gt hi) (hK.1 i y)]

private noncomputable def posterior (K : Channel I Y) (word : Y → W)
    (p : I → ℝ) (i : I) (z : W) : ℝ :=
  p i * wordProb K word i z / wordMass K word p z

private noncomputable def errorMean (K : Channel I Y) (word : Y → W)
    (p : I → ℝ) (i : I) : ℝ :=
  ∑ z, wordProb K word i z * posterior K word p i z

private noncomputable def test (K : Channel I Y) (word : Y → W)
    (p : I → ℝ) (i : I) (y : Y) : ℝ :=
  mark K i y - posterior K word p i (word y)

omit [Fintype W] in
private theorem posterior_nonneg {K : Channel I Y} (hK : IsChannel K)
    {p : I → ℝ} (hp : IsPrior p) (word : Y → W) (i : I) (z : W) :
    0 ≤ posterior K word p i z := by
  unfold posterior
  exact div_nonneg (mul_nonneg (hp.1 i) (wordProb_nonneg hK word i z))
    (wordMass_nonneg hK hp word z)

omit [Fintype W] in
private theorem mass_posterior {K : Channel I Y} (hK : IsChannel K)
    {p : I → ℝ} (hp : IsPrior p) (word : Y → W) (i : I) (z : W) :
    wordMass K word p z * posterior K word p i z = p i * wordProb K word i z := by
  unfold posterior
  by_cases hz : wordMass K word p z = 0
  · have hb := wordMass_lower hK hp word i z
    rw [hz] at hb
    have hm := le_antisymm hb (mul_nonneg (hp.1 i) (wordProb_nonneg hK word i z))
    simp [hz, hm]
  · field_simp

omit [Fintype W] in
private theorem test_centered {K : Channel I Y} (hK : IsChannel K)
    {p : I → ℝ} (hp : IsPrior p) (word : Y → W) (i : I)
    (hdisj : ∀ j, j ≠ i → overlap K i j → p j = 0) :
    centered K word p (test K word p i) := by
  intro z
  have heq : (∑ y, (if word y = z then marginal K p y * test K word p i y else 0)) =
      (∑ y, if word y = z then p i * K i y else 0) -
        (∑ y, if word y = z then marginal K p y * posterior K word p i z else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases hh : word y = z
    · simp [test, mul_sub, hh, weighted_mark hK i hdisj y]
    · simp [hh]
  rw [heq]
  have h1 : (∑ y, if word y = z then p i * K i y else 0) =
      p i * wordProb K word i z := by
    simp only [wordProb, Finset.mul_sum, mul_ite, mul_zero]
  have h2 : (∑ y, if word y = z then marginal K p y * posterior K word p i z else 0) =
      wordMass K word p z * posterior K word p i z := by
    rw [wordMass_eq]
    simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [h1, h2, mass_posterior hK hp word i z, sub_self]

private theorem test_energy {K : Channel I Y} (hK : IsChannel K)
    {p : I → ℝ} (hp : IsPrior p) (word : Y → W) (i : I)
    (hdisj : ∀ j, j ≠ i → overlap K i j → p j = 0) :
    energy K p (test K word p i) = p i * (1 - errorMean K word p i) := by
  have hsum1 : (∑ y, marginal K p y * (mark K i y)^2) = p i := by
    simp_rw [mark_sq, weighted_mark hK i hdisj, ← Finset.mul_sum, hK.2 i, mul_one]
  have heq : (∑ y, K i y * posterior K word p i (word y)) =
      errorMean K word p i := by
    rw [sumByWord word (K i) (posterior K word p i)]
    rfl
  have hsum2 : (∑ y, marginal K p y * mark K i y * posterior K word p i (word y)) =
      p i * errorMean K word p i := by
    simp_rw [weighted_mark hK i hdisj, mul_assoc, ← Finset.mul_sum, heq]
  have hsum3 : (∑ y, marginal K p y * (posterior K word p i (word y))^2) =
      p i * errorMean K word p i := by
    rw [sumByWord word (marginal K p) (fun z => (posterior K word p i z)^2)]
    simp_rw [← wordMass_eq]
    unfold errorMean
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    calc
      wordMass K word p z * (posterior K word p i z)^2 =
          (wordMass K word p z * posterior K word p i z) *
            posterior K word p i z := by ring
      _ = _ := by rw [mass_posterior hK hp word i z]; ring
  have hsplit : energy K p (test K word p i) =
      (∑ y, marginal K p y * (mark K i y)^2) -
        2 * (∑ y, marginal K p y * mark K i y * posterior K word p i (word y)) +
        (∑ y, marginal K p y * (posterior K word p i (word y))^2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    unfold energy
    apply Finset.sum_congr rfl
    intro y hy
    unfold test
    ring
  rw [hsplit, hsum1, hsum2, hsum3]
  ring

private theorem test_rowMean {K : Channel I Y} (hK : IsChannel K)
    (p : I → ℝ) (word : Y → W) (i : I) :
    rowMean K (test K word p i) i = 1 - errorMean K word p i := by
  unfold rowMean test errorMean
  simp_rw [mul_sub, Finset.sum_sub_distrib, mark_row hK i, hK.2 i]
  rw [sumByWord word (K i) (posterior K word p i)]
  rfl

private theorem test_backward_lower {K : Channel I Y} (hK : IsChannel K)
    {p : I → ℝ} (hp : IsPrior p) (word : Y → W) (i : I) :
    p i * (1 - errorMean K word p i)^2 ≤ backwardEnergy K p (test K word p i) := by
  classical
  rw [← test_rowMean hK p word i]
  exact Finset.single_le_sum (fun j _ => mul_nonneg (hp.1 j) (sq_nonneg _)) (Finset.mem_univ i)

omit [Fintype W] in
private theorem wordMass_pair_lower {K : Channel I Y} (hK : IsChannel K)
    {p : I → ℝ} (hp : IsPrior p) (word : Y → W) {i j : I}
    (hij : i ≠ j) (z : W) :
    p i * wordProb K word i z + p j * wordProb K word j z ≤ wordMass K word p z := by
  classical
  calc
    _ = ∑ k ∈ ({i,j} : Finset I), p k * wordProb K word k z := by simp [hij]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => mul_nonneg (hp.1 k) (wordProb_nonneg hK word k z))

omit [Fintype W] in
private theorem mixPosterior_lt_one {K : Channel I Y} (hK : IsChannel K)
    {ρ : I → ℝ} (hρ : IsPrior ρ) (word : Y → W)
    (i : I) (hcovered : rowCovered K word i) {t : ℝ} (ht : 0 < t) (z : W) :
    posterior K word (mixPrior K ρ i t) i z < 1 := by
  let p := mixPrior K ρ i t
  let q := wordMass K word p z
  have hp : IsPrior p := mixPrior_isPrior hρ i ht
  by_cases hz : 0 < wordProb K word i z
  · obtain ⟨j, hj, hjz⟩ := hcovered z hz
    have hji : i ≠ j := fun h => hj (h ▸ overlap_self hK i)
    have hb : 0 < p j := (div_pos ht (mixDenom_pos K i ht)).trans_le
      (mixPrior_blocker_lower hρ i ht hj)
    have hpair := wordMass_pair_lower hK hp word hji z
    have hstrict : p i * wordProb K word i z < q :=
      lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos hb hjz)) hpair
    have hq : 0 < q := (mul_nonneg (hp.1 i) (wordProb_nonneg hK word i z)).trans_lt hstrict
    exact (div_lt_one hq).2 hstrict
  · have hz0 := le_antisymm (le_of_not_gt hz) (wordProb_nonneg hK word i z)
    simp [posterior, hz0]

omit [Fintype W] in
private theorem mixPosterior_bound {K : Channel I Y} (hK : IsChannel K)
    {ρ : I → ℝ} (hρ : IsPrior ρ) (word : Y → W)
    (i : I) (hdisj : ∀ j, 0 < ρ j → ¬ overlap K i j)
    (hcovered : rowCovered K word i) (z : W) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℝ, 0 < t →
      posterior K word (mixPrior K ρ i t) i z ≤ t*c := by
  by_cases hz : 0 < wordProb K word i z
  · obtain ⟨j, hj, hjz⟩ := hcovered z hz
    refine ⟨wordProb K word i z / wordProb K word j z, by positivity, ?_⟩
    intro t ht
    let p := mixPrior K ρ i t
    let C := mixDenom K i t
    have hC : 0 < C := mixDenom_pos K i ht
    have hp : IsPrior p := mixPrior_isPrior hρ i ht
    have hmass : (t/C)*wordProb K word j z ≤ wordMass K word p z := by
      calc
        _ ≤ p j * wordProb K word j z :=
          mul_le_mul_of_nonneg_right (mixPrior_blocker_lower hρ i ht hj) hjz.le
        _ ≤ _ := wordMass_lower hK hp word j z
    calc
      posterior K word p i z ≤ (p i * wordProb K word i z) / ((t/C)*wordProb K word j z) := by
        unfold posterior
        exact div_le_div_of_nonneg_left (mul_nonneg (hp.1 i) hz.le)
          (mul_pos (div_pos ht hC) hjz) hmass
      _ = t * (wordProb K word i z / wordProb K word j z) := by
        have hat : p i = t^2/C := mixPrior_at hK hρ i hdisj t
        rw [hat]
        field_simp
  · refine ⟨0, le_rfl, ?_⟩
    intro t ht
    simp [posterior, le_antisymm (le_of_not_gt hz) (wordProb_nonneg hK word i z)]

private theorem mixError_nonneg {K : Channel I Y} (hK : IsChannel K)
    {ρ : I → ℝ} (hρ : IsPrior ρ) (word : Y → W)
    (i : I) {t : ℝ} (ht : 0 < t) :
    0 ≤ errorMean K word (mixPrior K ρ i t) i := by
  have hp := mixPrior_isPrior (K := K) hρ i ht
  exact Finset.sum_nonneg (fun z _ =>
    mul_nonneg (wordProb_nonneg hK word i z) (posterior_nonneg hK hp word i z))

private theorem mixError_lt_one {K : Channel I Y} (hK : IsChannel K)
    {ρ : I → ℝ} (hρ : IsPrior ρ) (word : Y → W)
    (i : I) (hcovered : rowCovered K word i) {t : ℝ} (ht : 0 < t) :
    errorMean K word (mixPrior K ρ i t) i < 1 := by
  classical
  have hex : ∃ z, 0 < wordProb K word i z := by
    by_contra h
    push_neg at h
    have hz : ∀ z, wordProb K word i z = 0 := fun z =>
      le_antisymm (h z) (wordProb_nonneg hK word i z)
    have ht' := wordProb_total hK word i
    simp [hz] at ht'
  obtain ⟨z, hz⟩ := hex
  calc
    errorMean K word (mixPrior K ρ i t) i <
        ∑ z, wordProb K word i z := by
      unfold errorMean
      apply Finset.sum_lt_sum
      · intro z hz
        calc
          _ ≤ wordProb K word i z * 1 :=
            mul_le_mul_of_nonneg_left (mixPosterior_lt_one hK hρ word i hcovered ht z).le
              (wordProb_nonneg hK word i z)
          _ = _ := mul_one _
      · refine ⟨z, Finset.mem_univ z, ?_⟩
        calc
          _ < wordProb K word i z * 1 :=
            mul_lt_mul_of_pos_left (mixPosterior_lt_one hK hρ word i hcovered ht z) hz
          _ = _ := mul_one _
    _ = 1 := wordProb_total hK word i

private noncomputable def scale (n : ℕ) : ℝ := ((n:ℝ) + 1)⁻¹

private theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

private theorem scale_tendsto : Tendsto scale atTop (𝓝 0) := by
  unfold scale
  have hc : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).comp
        (tendsto_add_atTop_nat 1)
  exact tendsto_inv_atTop_zero.comp hc

omit [Fintype Y] in
private theorem mixPrior_tendsto (K : Channel I Y) (ρ : I → ℝ) (i : I) :
    Tendsto (fun n => mixPrior K ρ i (scale n)) atTop (𝓝 ρ) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have hdenom : Tendsto (fun n => mixDenom K i (scale n)) atTop (𝓝 1) := by
    unfold mixDenom
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
      (scale_tendsto.mul_const (∑ j, blockers K i j))).add (scale_tendsto.pow 2)
  have hnum : Tendsto (fun n => ρ j + scale n * blockers K i j +
      scale n ^ 2 * spike i j) atTop (𝓝 (ρ j)) := by
    simpa using ((tendsto_const_nhds (x := ρ j)).add
      (scale_tendsto.mul_const (blockers K i j))).add
      ((scale_tendsto.pow 2).mul_const (spike i j))
  unfold mixPrior
  simpa using hnum.div hdenom one_ne_zero

private theorem mixError_tendsto {K : Channel I Y} (hK : IsChannel K)
    {ρ : I → ℝ} (hρ : IsPrior ρ) (word : Y → W)
    (i : I) (hdisj : ∀ j, 0 < ρ j → ¬ overlap K i j)
    (hcovered : rowCovered K word i) :
    Tendsto (fun n => errorMean K word (mixPrior K ρ i (scale n)) i) atTop (𝓝 0) := by
  classical
  choose c hc hbound using mixPosterior_bound hK hρ word i hdisj hcovered
  let C := ∑ z, wordProb K word i z * c z
  have hup : ∀ n, errorMean K word (mixPrior K ρ i (scale n)) i ≤ scale n * C := by
    intro n
    unfold errorMean C
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    calc
      _ ≤ wordProb K word i z * (scale n * c z) :=
        mul_le_mul_of_nonneg_left (hbound z _ (scale_pos n)) (wordProb_nonneg hK word i z)
      _ = _ := by ring
  have hlim : Tendsto (fun n => scale n * C) atTop (𝓝 0) := by
    simpa using scale_tendsto.mul_const C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => mixError_nonneg hK hρ word i (scale_pos n)) hup

theorem checkedEnlargementSufficiency {K : Channel I Y} {word : Y → W} {ρ : I → ℝ}
    (hK : IsChannel K) (hρ : IsPrior ρ) (hEnlarge : enlargedSupport K word ρ) :
    singularSequence K word ρ := by
  classical
  obtain ⟨i, hdisj, hcovered⟩ := hEnlarge
  let p : ℕ → I → ℝ := fun n => mixPrior K ρ i (scale n)
  let raw : ℕ → Y → ℝ := fun n => test K word (p n) i
  let e : ℕ → ℝ := fun n => errorMean K word (p n) i
  let f : ℕ → Y → ℝ := fun n y => raw n y / Real.sqrt (energy K (p n) (raw n))
  have hp (n : ℕ) : IsPrior (p n) := mixPrior_isPrior hρ i (scale_pos n)
  have hpi (n : ℕ) : 0 < p n i := by
    change 0 < mixPrior K ρ i (scale n) i
    rw [mixPrior_at hK hρ i hdisj]
    exact div_pos (sq_pos_of_pos (scale_pos n)) (mixDenom_pos K i (scale_pos n))
  have hps (n : ℕ) : ∀ j, j ≠ i → overlap K i j → p n j = 0 :=
    fun j hj ho => mixPrior_support hρ i hdisj (scale n) j hj ho
  have hcent (n : ℕ) : centered K word (p n) (raw n) :=
    test_centered hK (hp n) word i (hps n)
  have heq (n : ℕ) : energy K (p n) (raw n) = p n i * (1 - e n) :=
    test_energy hK (hp n) word i (hps n)
  have helt (n : ℕ) : e n < 1 := mixError_lt_one hK hρ word i hcovered (scale_pos n)
  have hepos (n : ℕ) : 0 < energy K (p n) (raw n) := by
    rw [heq]
    exact mul_pos (hpi n) (sub_pos.mpr (helt n))
  have hnorm (n : ℕ) := FrontierRL.Belief302.Algebra.checkedNormalize (hcent n) (hepos n)
  have hbquot (n : ℕ) : 1 - e n ≤ backwardEnergy K (p n) (raw n) /
      energy K (p n) (raw n) := by
    apply (le_div_iff₀ (hepos n)).2
    rw [heq n]
    calc
      _ = p n i * (1 - e n)^2 := by ring
      _ ≤ _ := test_backward_lower hK (hp n) word i
  have hdef (n : ℕ) : defect K (p n) (f n) ≤ e n := by
    change energy K (p n) (f n) - backwardEnergy K (p n) (f n) ≤ e n
    have hnormalized : normalized K word (p n) (f n) := (hnorm n).1
    have hquot : backwardEnergy K (p n) (f n) =
        backwardEnergy K (p n) (raw n) / energy K (p n) (raw n) := (hnorm n).2
    rw [hnormalized.2, hquot]
    linarith [hbquot n]
  refine ⟨p, f, hp, mixPrior_tendsto K ρ i, fun n => (hnorm n).1, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (mixError_tendsto hK hρ word i hdisj hcovered) ?_ hdef
  exact fun n => FrontierRL.Belief302.Algebra.checkedNonnegativeDefect hK (hp n) (f n)

end FrontierRL.Belief302.Enlarge
namespace FrontierRL.Belief302.Envelope

open Filter Topology

variable {I W Y : Type*} [Fintype I] [Fintype Y] [DecidableEq W]

abbrev ratioValues (K : Channel I Y) (word : Y → W) (p : I → ℝ) : Set ℝ :=
  insert 0 {r | ∃ f : Y → ℝ, centered K word p f ∧ 0 < energy K p f ∧
    r = backwardEnergy K p f / energy K p f}

abbrev normalizedValues (K : Channel I Y) (word : Y → W) (p : I → ℝ) : Set ℝ :=
  insert 0 {r | ∃ f : Y → ℝ, normalized K word p f ∧ r = backwardEnergy K p f}

theorem ratioValues_bounds (K : Channel I Y) (word : Y → W) (p : I → ℝ)
    (hnd : ∀ f : Y → ℝ, 0 ≤ defect K p f)
    (hback : ∀ f : Y → ℝ, 0 ≤ backwardEnergy K p f) :
    ratioValues K word p ⊆ Set.Icc (0 : ℝ) 1 := by
  intro r hr
  rw [Set.mem_insert_iff] at hr
  rcases hr with rfl | ⟨f, _, he, rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨div_nonneg (hback f) he.le, ?_⟩
    apply (div_le_one he).mpr
    exact sub_nonneg.mp (hnd f)

theorem ratioBounds_using (K : Channel I Y) (word : Y → W) (p : I → ℝ)
    (hnd : ∀ f : Y → ℝ, 0 ≤ defect K p f)
    (hback : ∀ f : Y → ℝ, 0 ≤ backwardEnergy K p f) :
    0 ≤ ratio K word p ∧ ratio K word p ≤ 1 := by
  have hV := ratioValues_bounds K word p hnd hback
  have hzero : 0 ∈ ratioValues K word p := Set.mem_insert 0 _
  change 0 ≤ sSup (ratioValues K word p) ∧ sSup (ratioValues K word p) ≤ 1
  exact ⟨le_csSup ⟨1, fun _ hr => (hV hr).2⟩ hzero,
    csSup_le ⟨0, hzero⟩ fun _ hr => (hV hr).2⟩

theorem ratioNormalized_using (K : Channel I Y) (word : Y → W) (p : I → ℝ)
    (hnorm : ∀ f : Y → ℝ, centered K word p f → 0 < energy K p f →
      normalized K word p (fun y => f y / Real.sqrt (energy K p f)) ∧
      backwardEnergy K p (fun y => f y / Real.sqrt (energy K p f)) =
        backwardEnergy K p f / energy K p f) :
    ratio K word p = sSup (normalizedValues K word p) := by
  change sSup (ratioValues K word p) = sSup (normalizedValues K word p)
  congr 1
  ext r
  simp only [ratioValues, normalizedValues, Set.mem_insert_iff, Set.mem_setOf_eq]
  constructor
  · rintro (rfl | ⟨f, hc, he, hval⟩)
    · exact Or.inl rfl
    · obtain ⟨hfn, hback⟩ := hnorm f hc he
      exact Or.inr ⟨_, hfn, hval.trans hback.symm⟩
  · rintro (rfl | ⟨f, hfn, hval⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨f, hfn.1, by rw [hfn.2]; exact zero_lt_one, by rw [hval, hfn.2, div_one]⟩

theorem normalized_le_ratio (K : Channel I Y) (word : Y → W) (p : I → ℝ)
    (hnd : ∀ f : Y → ℝ, 0 ≤ defect K p f)
    (hback : ∀ f : Y → ℝ, 0 ≤ backwardEnergy K p f)
    {f : Y → ℝ} (hf : normalized K word p f) :
    backwardEnergy K p f ≤ ratio K word p := by
  have hv := ratioValues_bounds K word p hnd hback
  have hbdd : BddAbove (ratioValues K word p) := ⟨1, fun _ hr => (hv hr).2⟩
  change backwardEnergy K p f ≤ sSup (ratioValues K word p)
  apply le_csSup hbdd
  right
  exact ⟨f, hf.1, by rw [hf.2]; exact zero_lt_one, by rw [hf.2, div_one]⟩

theorem exists_normalized_gt (K : Channel I Y) (word : Y → W) (p : I → ℝ)
    (hnorm : ∀ f : Y → ℝ, centered K word p f → 0 < energy K p f →
      normalized K word p (fun y => f y / Real.sqrt (energy K p f)) ∧
      backwardEnergy K p (fun y => f y / Real.sqrt (energy K p f)) =
        backwardEnergy K p f / energy K p f)
    (c : ℝ) (hc : 0 ≤ c) (hgt : c < ratio K word p) :
    ∃ f : Y → ℝ, normalized K word p f ∧ c < backwardEnergy K p f := by
  rw [ratioNormalized_using K word p hnorm] at hgt
  have hz : 0 ∈ normalizedValues K word p := Set.mem_insert 0 _
  obtain ⟨r, hr, hcr⟩ := exists_lt_of_lt_csSup ⟨0, hz⟩ hgt
  rw [Set.mem_insert_iff] at hr
  rcases hr with rfl | ⟨f, hfn, hval⟩
  · exact (not_lt_of_ge hc hcr).elim
  · exact ⟨f, hfn, hval ▸ hcr⟩

end FrontierRL.Belief302.Envelope

namespace FrontierRL.Belief302.Envelope

open Filter Topology

variable {I W Y : Type*} [Fintype I] [Fintype Y] [DecidableEq W]

private theorem limsup_one_iff {A : Type*} {F : Filter A} [NeBot F] {v : A → ℝ}
    (hv : ∀ᶠ p in F, 0 ≤ v p ∧ v p ≤ 1) :
    limsup v F = 1 ↔ ∀ c : ℝ, c < 1 → ∃ᶠ p in F, c < v p := by
  have hlow : F.IsBoundedUnder (· ≥ ·) v := isBoundedUnder_of_eventually_ge (hv.mono fun _ h => h.1)
  have hupp : F.IsBoundedUnder (· ≤ ·) v := isBoundedUnder_of_eventually_le (hv.mono fun _ h => h.2)
  have hle : limsup v F ≤ 1 := limsup_le_of_le hlow.isCoboundedUnder_le (hv.mono fun _ h => h.2)
  constructor
  · intro h c hc
    exact frequently_lt_of_lt_limsup hlow.isCoboundedUnder_le (h ▸ hc)
  · intro h
    exact le_antisymm hle ((le_limsup_iff hlow.isCoboundedUnder_le hupp).mpr h)

theorem upperRatioOne_iff_frequently (K : Channel I Y) (word : Y → W) (ρ : I → ℝ)
    (hρ : IsPrior ρ) (hbounds : ∀ p : I → ℝ, IsPrior p →
      0 ≤ ratio K word p ∧ ratio K word p ≤ 1) :
    upperRatioOne K word ρ ↔
      ∀ c : ℝ, c < 1 → ∃ᶠ p in 𝓝[{p | IsPrior p}] ρ, c < ratio K word p := by
  let F := 𝓝[{p | IsPrior p}] ρ
  haveI : NeBot F := nhdsWithin_neBot.mpr fun _ hs => ⟨ρ, mem_of_mem_nhds hs, hρ⟩
  have hpri : ∀ᶠ p in F, IsPrior p := self_mem_nhdsWithin
  exact limsup_one_iff (hpri.mono fun p hp => hbounds p hp)

private noncomputable def tolerance (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private theorem tolerance_pos (n : ℕ) : 0 < tolerance n := by
  unfold tolerance
  positivity

private theorem tolerance_le_one (n : ℕ) : tolerance n ≤ 1 := by
  unfold tolerance
  apply (div_le_one (by positivity)).mpr
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

private theorem tolerance_lim : Tendsto tolerance atTop (𝓝 0) := by
  convert (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)) using 1
  ext n
  simp [tolerance]

private theorem exists_approximating_prior (K : Channel I Y) (word : Y → W) (ρ : I → ℝ)
    (hfreq : ∀ c : ℝ, c < 1 → ∃ᶠ p in 𝓝[{p | IsPrior p}] ρ, c < ratio K word p)
    (n : ℕ) : ∃ p : I → ℝ, IsPrior p ∧ (∀ i, dist (p i) (ρ i) < tolerance n) ∧
      1-tolerance n < ratio K word p := by
  let F := 𝓝[{p | IsPrior p}] ρ
  have hpri : ∀ᶠ p in F, IsPrior p := self_mem_nhdsWithin
  have hnear : ∀ᶠ p in F, ∀ i, dist (p i) (ρ i) < tolerance n := by
    apply eventually_all.mpr
    intro i
    have hi : Tendsto (fun p : I → ℝ => p i) (𝓝 ρ) (𝓝 (ρ i)) := (continuous_apply i).continuousAt
    have hb : ∀ᶠ x in 𝓝 (ρ i), dist x (ρ i) < tolerance n := Metric.ball_mem_nhds _ (tolerance_pos n)
    exact (hi.eventually hb).filter_mono nhdsWithin_le_nhds
  have hlt : 1-tolerance n < (1 : ℝ) := sub_lt_self _ (tolerance_pos n)
  obtain ⟨p, hgt, hp, hd⟩ := ((hfreq _ hlt).and_eventually (hpri.and hnear)).exists
  exact ⟨p, hp, hd, hgt⟩

theorem envelopeSequence_using (K : Channel I Y) (word : Y → W) (ρ : I → ℝ)
    (hρ : IsPrior ρ)
    (hnd : ∀ p : I → ℝ, IsPrior p → ∀ f : Y → ℝ, 0 ≤ defect K p f)
    (hback : ∀ p : I → ℝ, IsPrior p → ∀ f : Y → ℝ, 0 ≤ backwardEnergy K p f)
    (hnorm : ∀ (p : I → ℝ) (f : Y → ℝ), centered K word p f → 0 < energy K p f →
      normalized K word p (fun y => f y / Real.sqrt (energy K p f)) ∧
      backwardEnergy K p (fun y => f y / Real.sqrt (energy K p f)) =
        backwardEnergy K p f / energy K p f) :
    upperRatioOne K word ρ ↔ singularSequence K word ρ := by
  have hbounds : ∀ p : I → ℝ, IsPrior p → 0 ≤ ratio K word p ∧ ratio K word p ≤ 1 :=
    fun p hp => ratioBounds_using K word p (hnd p hp) (hback p hp)
  rw [upperRatioOne_iff_frequently K word ρ hρ hbounds]
  constructor
  · intro hfreq
    choose p hp hnear hpgt using exists_approximating_prior K word ρ hfreq
    have hε : ∀ n, 0 ≤ 1-tolerance n := fun n => sub_nonneg.mpr (tolerance_le_one n)
    have hex : ∀ n, ∃ f : Y → ℝ, normalized K word (p n) f ∧
      1-tolerance n < backwardEnergy K (p n) f := fun n =>
        exists_normalized_gt K word (p n) (hnorm (p n)) _ (hε n) (hpgt n)
    choose f hf hfgt using hex
    have hpLim : Tendsto p atTop (𝓝 ρ) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply Metric.tendsto_nhds.mpr
      intro ε hεp
      filter_upwards [tolerance_lim.eventually (gt_mem_nhds hεp)] with n hn
      exact (hnear n i).trans hn
    refine ⟨p, f, hp, hpLim, hf, ?_⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tolerance_lim
    · exact fun n => hnd (p n) (hp n) (f n)
    · intro n
      change defect K (p n) (f n) ≤ tolerance n
      unfold defect
      rw [(hf n).2]
      linarith [hfgt n]
  · rintro ⟨p, f, hp, hpLim, hf, hd⟩ c hc
    have hstep : ∀ n, 1-defect K (p n) (f n) ≤ ratio K word (p n) := by
      intro n
      have hle := normalized_le_ratio K word (p n) (hnd (p n) (hp n)) (hback (p n) (hp n)) (hf n)
      unfold defect
      rw [(hf n).2]
      linarith
    have hpRel : Tendsto p atTop (𝓝[{p | IsPrior p}] ρ) :=
      tendsto_nhdsWithin_iff.mpr ⟨hpLim, Eventually.of_forall hp⟩
    have hbackLim : Tendsto (fun n => 1-defect K (p n) (f n)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hd
    have hevent : ∀ᶠ n in atTop, c < ratio K word (p n) :=
      (hbackLim.eventually (lt_mem_nhds hc)).mono fun n hn => hn.trans_le (hstep n)
    exact hpRel.frequently hevent.frequently

end FrontierRL.Belief302.Envelope

namespace FrontierRL.Belief302.Envelope

open Filter Topology

variable {I W Y : Type*} [Fintype I] [Fintype Y] [DecidableEq W]

theorem kappa_nonnegative (K : Channel I Y) (word : Y → W) (τ : ℕ) (p : I → ℝ)
    (hb : 0 ≤ ratio K word p ∧ ratio K word p ≤ 1) : 0 ≤ kappa K word τ p := by
  by_cases hzero : ratio K word p = 0
  · simp [kappa, hzero]
  · rw [kappa, if_neg hzero, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hb.1 hb.2)) (Nat.cast_nonneg τ)

theorem kappa_lt_iff (K : Channel I Y) (word : Y → W) (τ : ℕ) (p : I → ℝ)
    (hτ : 0 < τ) (hR : 0 ≤ ratio K word p) (η : ℝ) :
    kappa K word τ p < (η : EReal) ↔ Real.exp (-(τ : ℝ)*η) < ratio K word p := by
  have hτr : 0 < (τ : ℝ) := Nat.cast_pos.mpr hτ
  by_cases hzero : ratio K word p = 0
  · rw [kappa, if_pos hzero, hzero]
    simp
    positivity
  · have hx : 0 < ratio K word p := lt_of_le_of_ne hR (Ne.symm hzero)
    rw [kappa, if_neg hzero, EReal.coe_lt_coe_iff, div_lt_iff₀ hτr,
      ← Real.lt_log_iff_exp_lt hx]
    constructor <;> intro h <;> nlinarith

private theorem liminf_zero_iff {A : Type*} {F : Filter A} {v : A → EReal}
    (hv : ∀ᶠ x in F, 0 ≤ v x) :
    liminf v F = 0 ↔ ∀ η : ℝ, 0 < η → ∃ᶠ p in F, v p < (η : EReal) := by
  have hge : 0 ≤ liminf v F := le_liminf_of_le (by isBoundedDefault) hv
  constructor
  · intro h η hη
    apply frequently_lt_of_liminf_lt (by isBoundedDefault)
    rw [h, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    exact hη
  · intro h
    refine le_antisymm ?_ hge
    by_contra! hlt
    obtain ⟨η, hη0, hηL⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    have hη : 0 < η := by
      rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hη0
      exact hη0
    have hle : liminf v F ≤ (η : EReal) :=
      liminf_le_of_frequently_le' ((h η hη).mono fun _ hp => hp.le)
    exact (not_lt_of_ge hle) hηL

theorem lowerEnvelopeZero_iff_frequently (K : Channel I Y) (word : Y → W) (τ : ℕ) (ρ : I → ℝ)
    (hbounds : ∀ p : I → ℝ, IsPrior p → 0 ≤ ratio K word p ∧ ratio K word p ≤ 1) :
    lowerEnvelopeZero K word τ ρ ↔
      ∀ η : ℝ, 0 < η → ∃ᶠ p in 𝓝[{p | IsPrior p}] ρ, kappa K word τ p < (η : EReal) := by
  have hpri : ∀ᶠ p in 𝓝[{p | IsPrior p}] ρ, IsPrior p := self_mem_nhdsWithin
  exact liminf_zero_iff (hpri.mono fun p hp => kappa_nonnegative K word τ p (hbounds p hp))

theorem rateEnvelope_using (K : Channel I Y) (word : Y → W) (τ : ℕ) (ρ : I → ℝ)
    (hρ : IsPrior ρ) (hτ : 0 < τ)
    (hbounds : ∀ p : I → ℝ, IsPrior p → 0 ≤ ratio K word p ∧ ratio K word p ≤ 1) :
    lowerEnvelopeZero K word τ ρ ↔ upperRatioOne K word ρ := by
  rw [lowerEnvelopeZero_iff_frequently K word τ ρ hbounds,
    upperRatioOne_iff_frequently K word ρ hρ hbounds]
  have hpri : ∀ᶠ p in 𝓝[{p | IsPrior p}] ρ, IsPrior p := self_mem_nhdsWithin
  have hτr : 0 < (τ : ℝ) := Nat.cast_pos.mpr hτ
  constructor
  · intro hfreq c hc
    let d : ℝ := (max c 0 + 1)/2
    have hm : max c 0 < (1 : ℝ) := max_lt hc zero_lt_one
    have hz : (0 : ℝ) ≤ max c 0 := le_max_right c 0
    have hcd : c < d := by
      dsimp [d]
      linarith [le_max_left c 0]
    have hd0 : 0 < d := by dsimp [d]; linarith
    have hd1 : d < 1 := by dsimp [d]; linarith
    let η : ℝ := -Real.log d / (τ : ℝ)
    have hη : 0 < η := div_pos (neg_pos.mpr (Real.log_neg hd0 hd1)) hτr
    have heq : -(τ : ℝ)*η = Real.log d := by
      dsimp [η]
      field_simp
    have hexp : Real.exp (-(τ : ℝ)*η) = d := by rw [heq, Real.exp_log hd0]
    apply ((hfreq η hη).and_eventually hpri).mono
    intro p hp
    have hr := (kappa_lt_iff K word τ p hτ (hbounds p hp.2).1 η).mp hp.1
    rw [hexp] at hr
    exact hcd.trans hr
  · intro hfreq η hη
    have hlt : Real.exp (-(τ : ℝ)*η) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    exact ((hfreq _ hlt).and_eventually hpri).mono fun p hp =>
      (kappa_lt_iff K word τ p hτ (hbounds p hp.2).1 η).mpr hp.1

end FrontierRL.Belief302.Envelope
namespace FrontierRL.Belief302.Envelope

open Filter Topology
open FrontierRL.Belief302.Algebra

variable {I W Y : Type*} [Fintype I] [Fintype Y] [DecidableEq W]

theorem checkedRatioBounds {K : Channel I Y} {word : Y → W} {p : I → ℝ}
    (hK : IsChannel K) (hp : IsPrior p) :
    0 ≤ ratio K word p ∧ ratio K word p ≤ 1 :=
  ratioBounds_using K word p (checkedNonnegativeDefect hK hp) (checkedBackwardNonnegative hp)

theorem checkedRatioNormalized {K : Channel I Y} {word : Y → W} (p : I → ℝ) :
    ratio K word p = sSup (insert 0 {r | ∃ f : Y → ℝ,
      normalized K word p f ∧ r = backwardEnergy K p f}) :=
  ratioNormalized_using K word p (fun _ hc he => checkedNormalize hc he)

theorem checkedEnvelopeSequence {K : Channel I Y} {word : Y → W} {ρ : I → ℝ}
    (hK : IsChannel K) (hρ : IsPrior ρ) :
    upperRatioOne K word ρ ↔ singularSequence K word ρ :=
  envelopeSequence_using K word ρ hρ
    (fun _ hp => checkedNonnegativeDefect hK hp)
    (fun _ hp => checkedBackwardNonnegative hp)
    (fun _ _ hc he => checkedNormalize hc he)

theorem checkedRateEnvelope {K : Channel I Y} {word : Y → W} {τ : ℕ} {ρ : I → ℝ}
    (hK : IsChannel K) (hρ : IsPrior ρ) (hτ : 0 < τ) :
    lowerEnvelopeZero K word τ ρ ↔ upperRatioOne K word ρ :=
  rateEnvelope_using K word τ ρ hρ hτ (fun _ hp => checkedRatioBounds hK hp)

end FrontierRL.Belief302.Envelope
namespace FrontierRL.Belief302.HMM

open scoped BigOperators

variable {I W : Type*} [Fintype I] [Fintype W] [DecidableEq I]

private theorem sumCons {B : Type*} [Fintype B] (n : ℕ)
    (f : (Fin (n+1) → B) → ℝ) :
    ∑ w, f w = ∑ b : B, ∑ v : Fin n → B, f (Fin.cons b v) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => B)
  calc
    _ = ∑ p : B × (Fin n → B), f (e p) := by
      symm
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

omit [Fintype I] [Fintype W] [DecidableEq I] in
-- The first emission and transition factor out of the path probability.
theorem checkedPathWeightCons (A : I → I → ℝ) (H : Channel I W) (n : ℕ)
    (w : Fin (n+1) → W) (s : I) (p : Fin (n+1) → I) :
    pathWeight A H w (Fin.cons s p) =
      (H s (w 0) * A s (p 0)) * pathWeight A H (fun t => w t.succ) p := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ]

-- Recursive block probabilities are nonnegative and have total mass one.
theorem checkedRecursiveChannel (A : I → I → ℝ) (H : Channel I W)
    (hA : IsChannel A) (hH : IsChannel H) (τ : ℕ) : IsChannel (recursiveBlock A H τ) := by
  induction τ with
  | zero =>
    constructor
    · intro i y
      simp only [recursiveBlock]
      split_ifs <;> norm_num
    · intro i
      simp only [recursiveBlock]
      rw [Fintype.sum_prod_type, Fintype.sum_unique]
      simp [Finset.sum_ite_eq]
  | succ n ih =>
    constructor
    · intro i y
      simp only [recursiveBlock]
      exact mul_nonneg (hH.1 _ _) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (hA.1 _ _) (ih.1 _ _))
    · intro i
      calc
        ∑ y, recursiveBlock A H (n+1) i y =
          ∑ o : W, ∑ v : Fin n → W, ∑ k : I, H i o *
            ∑ j : I, A i j * recursiveBlock A H n j (v, k) := by
          rw [Fintype.sum_prod_type, sumCons]
          simp only [recursiveBlock, Fin.cons_zero, Fin.cons_succ]
        _ = ∑ o : W, H i o * ∑ j : I, A i j *
              ∑ v : Fin n → W, ∑ k : I, recursiveBlock A H n j (v,k) := by
          apply Finset.sum_congr rfl
          intro o _
          calc
            _ = H i o * ∑ v : Fin n → W, ∑ k : I, ∑ j : I,
                A i j * recursiveBlock A H n j (v,k) := by
              simp_rw [Finset.mul_sum]
            _ = _ := by
              congr 1
              calc
                _ = ∑ v : Fin n → W, ∑ j : I, ∑ k : I,
                    A i j * recursiveBlock A H n j (v,k) := by
                  apply Finset.sum_congr rfl
                  intro v _
                  exact Finset.sum_comm
                _ = ∑ j : I, ∑ v : Fin n → W, ∑ k : I,
                    A i j * recursiveBlock A H n j (v,k) := Finset.sum_comm
                _ = _ := by simp_rw [Finset.mul_sum]
        _ = ∑ o : W, H i o * ∑ j : I, A i j := by
          have hs (j : I) : (∑ v : Fin n → W, ∑ k : I, recursiveBlock A H n j (v,k)) = 1 := by
            rw [← Fintype.sum_prod_type]
            exact ih.2 j
          simp only [hs, mul_one]
        _ = 1 := by simp only [hA.2 i, mul_one, hH.2 i]

omit [Fintype W] in
-- An explicit path sum obeys the recursive block law.
private theorem blockSucc (A : I → I → ℝ) (H : Channel I W) (n : ℕ)
    (i k : I) (w : Fin (n+1) → W) :
    blockChannel A H (n+1) i (w,k) = H i (w 0) *
      ∑ j : I, A i j * blockChannel A H n j (fun t => w t.succ,k) := by
  classical
  unfold blockChannel
  rw [sumCons]
  simp_rw [checkedPathWeightCons, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ]
  simp_rw [Finset.mul_sum, ← mul_assoc, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p (Fin.last n) = k
  · simp only [hp, and_true]
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq]
    simp
  · simp [hp]

omit [Fintype W] in
-- Recursive and explicit path block laws agree, including empty words.
theorem checkedBlockPathIdentity (A : I → I → ℝ) (H : Channel I W) (τ : ℕ) :
    recursiveBlock A H τ = blockChannel A H τ := by
  classical
  induction τ with
  | zero =>
    funext i y
    rcases y with ⟨w,k⟩
    simp only [recursiveBlock, blockChannel, pathWeight, Fintype.prod_empty]
    rw [sumCons]
    simp only [Fin.cons_zero, Fintype.sum_unique]
    have hlast : Fin.last 0 = (0 : Fin 1) := by decide
    simp only [hlast, Fin.cons_zero]
    by_cases hik : i = k
    · subst k
      simp [Finset.sum_ite_eq']
    · rw [if_neg hik]
      symm
      apply Finset.sum_eq_zero
      intro s _
      split_ifs with hs
      · exact False.elim (hik (hs.1.symm.trans hs.2))
      · rfl
  | succ n ih =>
    funext i y
    rcases y with ⟨w,k⟩
    rw [blockSucc]
    simp only [recursiveBlock, ih]

-- The explicit block path law is a stochastic channel.
theorem checkedExplicitChannel (A : I → I → ℝ) (H : Channel I W)
    (hA : IsChannel A) (hH : IsChannel H) (τ : ℕ) : IsChannel (blockChannel A H τ) := by
  rw [← checkedBlockPathIdentity]
  exact checkedRecursiveChannel A H hA hH τ

-- The finite-channel result specializes to the explicit HMM path sum.
theorem checkedHMMSpecialization [DecidableEq W] (A : I → I → ℝ) (H : Channel I W)
    (hA : IsChannel A) (hH : IsChannel H) (τ : ℕ) (ρ : I → ℝ)
    (hρ : IsPrior ρ) (hτ : 0 < τ)
    (hchar : fullCharacterization (recursiveBlock A H τ) Prod.fst τ ρ) :
    lowerEnvelopeZero (blockChannel A H τ) Prod.fst τ ρ ↔
      fixedKernel (blockChannel A H τ) Prod.fst ρ ∨
      enlargedSupport (blockChannel A H τ) Prod.fst ρ := by
  classical
  have h := hchar (checkedRecursiveChannel A H hA hH τ) hρ hτ
  rw [checkedBlockPathIdentity] at h
  exact h

end FrontierRL.Belief302.HMM
namespace FrontierRL.Belief302.Certificate

def rateToSequence : Prop :=
  ∀ (I W Y : Type) [Fintype I] [Fintype Y] [DecidableEq W]
    (K : Channel I Y) (word : Y → W) (τ : ℕ) (ρ : I → ℝ),
    IsChannel K → IsPrior ρ → 0 < τ →
    (lowerEnvelopeZero K word τ ρ ↔ singularSequence K word ρ)

theorem checkedRateToSequence : rateToSequence :=
  fun _ _ _ _ _ _ _ _ _ _ hK hp ht =>
    (Envelope.checkedRateEnvelope hK hp ht).trans (Envelope.checkedEnvelopeSequence hK hp)

def necessity : Prop :=
  ∀ (I W Y : Type) [Fintype I] [Fintype Y] [DecidableEq W]
    (K : Channel I Y) (word : Y → W) (ρ : I → ℝ), directNecessity K word ρ

theorem checkedNecessity : necessity :=
  fun _ _ _ _ _ _ K word ρ => Necessity.checkedDirectNecessity K word ρ

def sufficiency : Prop :=
  ∀ (I W Y : Type) [Fintype I] [Fintype W] [Fintype Y] [DecidableEq W]
    (K : Channel I Y) (word : Y → W) (ρ : I → ℝ), directSufficiency K word ρ

theorem checkedSufficiency : sufficiency := by
  intro I W Y _ _ _ _ K word ρ hK hρ h
  exact h.elim (Fixed.checkedFixedSufficiency hK hρ)
    (Enlarge.checkedEnlargementSufficiency hK hρ)

def finiteChannel : Prop :=
  ∀ (I W Y : Type) [Fintype I] [Fintype W] [Fintype Y] [DecidableEq W]
    (K : Channel I Y) (word : Y → W) (τ : ℕ) (ρ : I → ℝ),
    fullCharacterization K word τ ρ

theorem checkedFiniteChannel : finiteChannel := by
  intro I W Y _ _ _ _ K word τ ρ hK hρ hτ
  exact (checkedRateToSequence I W Y K word τ ρ hK hρ hτ).trans
    ⟨checkedNecessity I W Y K word ρ hK hρ, checkedSufficiency I W Y K word ρ hK hρ⟩

def matrixTest : Prop :=
  ∀ (I W Y C : Type) [Fintype I] [Fintype C] [Fintype Y] [DecidableEq W] [DecidableEq C]
    (K : Channel I Y) (word : Y → W) (ρ : I → ℝ) (label : I → C),
    IsPrior ρ → componentLabels K ρ label →
    (fixedKernel K word ρ ↔ componentKernel K word ρ label)

theorem checkedMatrixTest : matrixTest :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ hp hl => Fixed.checkedComponentKernel hp hl

def exactChannel : Prop :=
  ∀ (I W : Type) [Fintype I] [Fintype W] [DecidableEq I]
    (A : I → I → ℝ) (H : Channel I W) (τ : ℕ), IsChannel A → IsChannel H →
    recursiveBlock A H τ = blockChannel A H τ ∧ IsChannel (blockChannel A H τ)

theorem checkedExactChannel : exactChannel := by
  intro I W _ _ _ A H τ ha hh
  have eq := HMM.checkedBlockPathIdentity A H τ
  exact ⟨eq, eq ▸ HMM.checkedRecursiveChannel A H ha hh τ⟩

def singularSet : Prop :=
  ∀ (I W : Type) [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
    (A : I → I → ℝ) (H : Channel I W) (τ : ℕ) (ρ : I → ℝ),
    IsChannel A → IsChannel H → 0 < τ → IsPrior ρ →
    (lowerEnvelopeZero (blockChannel A H τ) Prod.fst τ ρ ↔
      fixedKernel (blockChannel A H τ) Prod.fst ρ ∨
      enlargedSupport (blockChannel A H τ) Prod.fst ρ)

theorem checkedSingularSet : singularSet := by
  intro I W _ _ _ _ A H τ ρ ha hh ht hp
  exact HMM.checkedHMMSpecialization A H ha hh τ ρ hp ht
    (checkedFiniteChannel I (Fin τ → W) _ (recursiveBlock A H τ) Prod.fst τ ρ)

def canonicalMatrix : Prop :=
  ∀ (I W : Type) [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
    (A : I → I → ℝ) (H : Channel I W) (τ : ℕ) (ρ : I → ℝ),
    IsChannel A → IsChannel H → 0 < τ → ∀ hp : IsPrior ρ,
    let K := blockChannel A H τ
    letI : Fintype (Fixed.OccupiedComponent K ρ) := Fixed.occupiedFintype K ρ
    letI : DecidableEq (Fixed.OccupiedComponent K ρ) := Classical.decEq _
    lowerEnvelopeZero K Prod.fst τ ρ ↔
      componentKernel K Prod.fst ρ (Fixed.canonicalLabel K ρ hp) ∨ enlargedSupport K Prod.fst ρ

theorem checkedCanonicalMatrix : canonicalMatrix := by
  intro I W _ _ _ _ A H τ ρ ha hh ht hp
  exact (checkedSingularSet I W A H τ ρ ha hh ht hp).trans
    (or_congr (Fixed.checkedCanonicalComponentKernel hp) Iff.rfl)

end FrontierRL.Belief302.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.Belief302.Certificate.rateToSequence := FrontierRL.Belief302.Certificate.checkedRateToSequence
#print axioms FrontierRL.Belief302.Certificate.checkedRateToSequence
example : FrontierRL.Belief302.Certificate.necessity := FrontierRL.Belief302.Certificate.checkedNecessity
#print axioms FrontierRL.Belief302.Certificate.checkedNecessity
example : FrontierRL.Belief302.Certificate.sufficiency := FrontierRL.Belief302.Certificate.checkedSufficiency
#print axioms FrontierRL.Belief302.Certificate.checkedSufficiency
example : FrontierRL.Belief302.Certificate.finiteChannel := FrontierRL.Belief302.Certificate.checkedFiniteChannel
#print axioms FrontierRL.Belief302.Certificate.checkedFiniteChannel
example : FrontierRL.Belief302.Certificate.matrixTest := FrontierRL.Belief302.Certificate.checkedMatrixTest
#print axioms FrontierRL.Belief302.Certificate.checkedMatrixTest
example : FrontierRL.Belief302.Certificate.exactChannel := FrontierRL.Belief302.Certificate.checkedExactChannel
#print axioms FrontierRL.Belief302.Certificate.checkedExactChannel
example : FrontierRL.Belief302.Certificate.singularSet := FrontierRL.Belief302.Certificate.checkedSingularSet
#print axioms FrontierRL.Belief302.Certificate.checkedSingularSet
example : FrontierRL.Belief302.Certificate.canonicalMatrix := FrontierRL.Belief302.Certificate.checkedCanonicalMatrix
#print axioms FrontierRL.Belief302.Certificate.checkedCanonicalMatrix

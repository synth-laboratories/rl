import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Order.LiminfLimsup
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ProductMeasure

set_option autoImplicit false

namespace FrontierRL.BayesBAI450

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

noncomputable section

-- Section 1: Basic 3-Arm Primitives and Tie-Breaking Selectors

abbrev Counts := Fin 3 → ℕ+

def addNat (n : ℕ+) (k : ℕ) : ℕ+ := ⟨(n : ℕ) + k, Nat.add_pos_left n.pos k⟩

@[simp]
lemma addNat_coe (n : ℕ+) (k : ℕ) : ((addNat n k : ℕ+) : ℕ) = (n : ℕ) + k := rfl

@[simp]
lemma addNat_zero (n : ℕ+) : addNat n 0 = n := by
  apply PNat.eq; simp

lemma addNat_add_one (n : ℕ+) (k : ℕ) : addNat (n + 1) k = addNat n (k + 1) := by
  apply PNat.eq; dsimp [addNat]; omega

def incCount (N : Counts) (a : Fin 3) : Counts :=
  Function.update N a (N a + 1)

@[simp]
lemma incCount_same (N : Counts) (a : Fin 3) : incCount N a a = N a + 1 := by
  unfold incCount; exact Function.update_self a (N a + 1) N

lemma incCount_ne (N : Counts) {a i : Fin 3} (h : i ≠ a) : incCount N a i = N i := by
  unfold incCount; exact Function.update_of_ne h (N a + 1) N

lemma incCount_le (N : Counts) (a i : Fin 3) : N i ≤ incCount N a i := by
  by_cases h : i = a
  · subst h
    simp only [incCount_same]
    change (N i : ℕ) ≤ (N i : ℕ) + 1
    omega
  · simp [incCount_ne N h]

lemma incCount_comp_perm (N : Counts) (σ : Equiv.Perm (Fin 3)) (a : Fin 3) :
    incCount (N ∘ σ) a = (incCount N (σ a)) ∘ σ := by
  ext i
  by_cases h : i = a
  · subst h; simp [incCount]
  · have hσ : σ i ≠ σ a := fun heq => h (σ.injective heq)
    simp [incCount, h, hσ]

def postVar (n : ℕ+) : ℝ≥0 := ⟨1 / (n : ℝ), by positivity⟩

def vStep (n : ℕ+) : ℝ≥0 := ⟨1 / ((n : ℝ) * ((n : ℝ) + 1)), by positivity⟩

@[simp]
lemma postVar_coe (n : ℕ+) : (postVar n : ℝ) = 1 / (n : ℝ) := rfl

@[simp]
lemma vStep_coe (n : ℕ+) : (vStep n : ℝ) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := rfl

lemma postVar_pos (n : ℕ+) : (0 : ℝ) < (postVar n : ℝ) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  simp only [postVar_coe]
  positivity

lemma postVar_ne_zero (n : ℕ+) : postVar n ≠ 0 := by
  intro h
  have := postVar_pos n
  rw [h] at this
  simp at this

lemma vStep_pos (n : ℕ+) : (0 : ℝ) < (vStep n : ℝ) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  simp only [vStep_coe]
  positivity

lemma vStep_ne_zero (n : ℕ+) : vStep n ≠ 0 := by
  intro h
  have := vStep_pos n
  rw [h] at this
  simp at this

lemma vStep_eq_sub (n : ℕ+) :
    (vStep n : ℝ) = 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [vStep_coe]
  field_simp
  ring

lemma vStep_add_postVar (n : ℕ+) : vStep n + postVar (n + 1) = postVar n := by
  apply NNReal.eq
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [NNReal.coe_add, vStep_coe, postVar_coe, PNat.add_coe, PNat.val_ofNat, Nat.cast_add,
    Nat.cast_one]
  field_simp
  ring

lemma vStep_antitone {n₁ n₂ : ℕ+} (h : n₁ ≤ n₂) : vStep n₂ ≤ vStep n₁ := by
  change (vStep n₂ : ℝ) ≤ (vStep n₁ : ℝ)
  have h1 : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr n₁.pos
  have h12 : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr h
  simp only [vStep_coe]
  gcongr

lemma vStep_strictAnti {n₁ n₂ : ℕ+} (h : n₁ < n₂) : vStep n₂ < vStep n₁ := by
  change (vStep n₂ : ℝ) < (vStep n₁ : ℝ)
  have h1 : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr n₁.pos
  have h12 : (n₁ : ℝ) < (n₂ : ℝ) := Nat.cast_lt.mpr h
  simp only [vStep_coe]
  have hmul : (n₁ : ℝ) * ((n₁ : ℝ) + 1) < (n₂ : ℝ) * ((n₂ : ℝ) + 1) := by nlinarith
  exact one_div_lt_one_div_of_lt (by positivity) hmul

def max3 (x : Fin 3 → ℝ) : ℝ := max (x 0) (max (x 1) (x 2))

def min3 (x : Fin 3 → ℝ) : ℝ := min (x 0) (min (x 1) (x 2))

def argmax3 (x : Fin 3 → ℝ) : Fin 3 :=
  if x 1 ≤ x 0 ∧ x 2 ≤ x 0 then 0
  else if x 2 ≤ x 1 then 1
  else 2

def argmin3 (x : Fin 3 → ℝ) : Fin 3 :=
  if x 0 ≤ x 1 ∧ x 0 ≤ x 2 then 0
  else if x 1 ≤ x 2 then 1
  else 2

def supDist (x y : Fin 3 → ℝ) : ℝ := max3 (fun i => |x i - y i|)

def nextMean (m : Fin 3 → ℝ) (a : Fin 3) (δ : ℝ) : Fin 3 → ℝ :=
  Function.update m a (m a + δ)

lemma le_max3 (x : Fin 3 → ℝ) (i : Fin 3) : x i ≤ max3 x := by
  fin_cases i
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

lemma max3_le {x : Fin 3 → ℝ} {c : ℝ} (h : ∀ i, x i ≤ c) : max3 x ≤ c :=
  max_le (h 0) (max_le (h 1) (h 2))

lemma min3_le (x : Fin 3 → ℝ) (i : Fin 3) : min3 x ≤ x i := by
  fin_cases i
  · exact min_le_left _ _
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)

lemma le_min3 {x : Fin 3 → ℝ} {c : ℝ} (h : ∀ i, c ≤ x i) : c ≤ min3 x :=
  le_min (h 0) (le_min (h 1) (h 2))

lemma max3_add_const (x : Fin 3 → ℝ) (c : ℝ) :
    max3 (fun i => x i + c) = max3 x + c := by
  simp only [max3, max_add_add_right]

lemma min3_const_sub (c : ℝ) (x : Fin 3 → ℝ) :
    min3 (fun i => c - x i) = c - max3 x := by
  apply le_antisymm
  · rw [le_sub_iff_add_le]
    have h : max3 x ≤ c - min3 (fun i => c - x i) := max3_le fun i => by
      have hi := min3_le (fun j => c - x j) i
      linarith
    linarith
  · exact le_min3 fun i => by
      have hi := le_max3 x i
      linarith

lemma max3_mono {x y : Fin 3 → ℝ} (h : ∀ i, x i ≤ y i) : max3 x ≤ max3 y :=
  max3_le fun i => le_trans (h i) (le_max3 y i)

lemma max3_comp_perm (x : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    max3 (x ∘ σ) = max3 x := by
  apply le_antisymm
  · exact max3_le fun i => le_max3 x (σ i)
  · exact max3_le fun i => by
      have := le_max3 (x ∘ σ) (σ.symm i)
      simpa using this

lemma supDist_nonneg (x y : Fin 3 → ℝ) : 0 ≤ supDist x y :=
  le_trans (abs_nonneg _) (le_max3 (fun i => |x i - y i|) 0)

lemma abs_sub_le_supDist (x y : Fin 3 → ℝ) (i : Fin 3) : |x i - y i| ≤ supDist x y :=
  le_max3 (fun j => |x j - y j|) i

lemma abs_max3_sub_max3_le (x y : Fin 3 → ℝ) : |max3 x - max3 y| ≤ supDist x y := by
  rw [abs_le]
  constructor
  · have : max3 y ≤ max3 x + supDist x y := max3_le fun i => by
      have h1 := le_max3 x i
      have h2 := (abs_le.mp (abs_sub_le_supDist x y i)).1
      linarith
    linarith
  · have : max3 x ≤ max3 y + supDist x y := max3_le fun i => by
      have h1 := le_max3 y i
      have h2 := (abs_le.mp (abs_sub_le_supDist x y i)).2
      linarith
    linarith

lemma supDist_nextMean_left (m : Fin 3 → ℝ) (a : Fin 3) (δ : ℝ) :
    supDist (nextMean m a δ) m = |δ| := by
  apply le_antisymm
  · exact max3_le fun i => by
      by_cases h : i = a
      · subst h; simp [nextMean]
      · simp [nextMean, Function.update_of_ne h]
  · have := abs_sub_le_supDist (nextMean m a δ) m a
    simpa [nextMean] using this

lemma supDist_nextMean_nextMean (m m' : Fin 3 → ℝ) (a : Fin 3) (δ : ℝ) :
    supDist (nextMean m a δ) (nextMean m' a δ) = supDist m m' := by
  unfold supDist
  congr 1
  ext i
  by_cases h : i = a
  · subst h; simp [nextMean]
  · simp [nextMean, Function.update_of_ne h]

lemma nextMean_add_const (m : Fin 3 → ℝ) (a : Fin 3) (δ c : ℝ) :
    nextMean (fun i => m i + c) a δ = fun i => nextMean m a δ i + c := by
  ext i
  by_cases h : i = a
  · subst h; simp [nextMean]; ring
  · simp [nextMean, Function.update_of_ne h]

lemma nextMean_comp_perm (m : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (a : Fin 3) (δ : ℝ) :
    nextMean (m ∘ σ) a δ = (nextMean m (σ a) δ) ∘ σ := by
  ext i
  by_cases h : i = a
  · subst h; simp [nextMean]
  · have hσ : σ i ≠ σ a := fun heq => h (σ.injective heq)
    simp [nextMean, h, hσ]

lemma argmax3_spec (x : Fin 3 → ℝ) :
    (∀ i, x i ≤ x (argmax3 x)) ∧ (∀ i, x (argmax3 x) ≤ x i → argmax3 x ≤ i) := by
  unfold argmax3
  split_ifs with h1 h2
  · refine ⟨fun i => ?_, fun i _ => Fin.zero_le i⟩
    fin_cases i
    · exact le_rfl
    · exact h1.1
    · exact h1.2
  · refine ⟨fun i => ?_, fun i hi => ?_⟩
    · fin_cases i
      · by_contra hgt
        push_neg at hgt
        exact h1 ⟨le_of_lt hgt, le_trans h2 (le_of_lt hgt)⟩
      · exact le_rfl
      · exact h2
    · fin_cases i
      · exfalso; exact h1 ⟨hi, le_trans h2 hi⟩
      · exact le_rfl
      · decide
  · push_neg at h2
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · fin_cases i
      · by_contra hgt
        push_neg at hgt
        exact h1 ⟨le_of_lt (lt_trans h2 hgt), le_of_lt hgt⟩
      · exact le_of_lt h2
      · exact le_rfl
    · fin_cases i
      · exfalso; exact h1 ⟨le_trans (le_of_lt h2) hi, hi⟩
      · exfalso; exact not_le_of_gt h2 hi
      · exact le_rfl

lemma apply_argmax3 (x : Fin 3 → ℝ) : x (argmax3 x) = max3 x :=
  le_antisymm (le_max3 x _) (max3_le (argmax3_spec x).1)

lemma argmin3_spec (x : Fin 3 → ℝ) :
    (∀ i, x (argmin3 x) ≤ x i) ∧ (∀ i, x i ≤ x (argmin3 x) → argmin3 x ≤ i) := by
  unfold argmin3
  split_ifs with h1 h2
  · refine ⟨fun i => ?_, fun i _ => Fin.zero_le i⟩
    fin_cases i
    · exact le_rfl
    · exact h1.1
    · exact h1.2
  · refine ⟨fun i => ?_, fun i hi => ?_⟩
    · fin_cases i
      · by_contra hlt
        push_neg at hlt
        exact h1 ⟨le_of_lt hlt, le_trans (le_of_lt hlt) h2⟩
      · exact le_rfl
      · exact h2
    · fin_cases i
      · exfalso; exact h1 ⟨hi, le_trans hi h2⟩
      · exact le_rfl
      · decide
  · push_neg at h2
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · fin_cases i
      · by_contra hlt
        push_neg at hlt
        exact h1 ⟨le_of_lt (lt_trans hlt h2), le_of_lt hlt⟩
      · exact le_of_lt h2
      · exact le_rfl
    · fin_cases i
      · exfalso; exact h1 ⟨le_trans hi (le_of_lt h2), hi⟩
      · exfalso; exact not_le_of_gt h2 hi
      · exact le_rfl

lemma argmin3_const_sub (c : ℝ) (x : Fin 3 → ℝ) :
    argmin3 (fun i => c - x i) = argmax3 x := by
  unfold argmin3 argmax3
  simp only [sub_le_sub_iff_left]

lemma argmax3_eq_of_strict {x : Fin 3 → ℝ} {i : Fin 3} (h : ∀ j, j ≠ i → x j < x i) :
    argmax3 x = i := by
  by_contra hne
  have h1 := (argmax3_spec x).1 i
  have h2 := h (argmax3 x) hne
  linarith

lemma measurable_argmax3 {α : Type*} [MeasurableSpace α] {f : α → Fin 3 → ℝ}
    (hf : ∀ i : Fin 3, Measurable (fun ω => f ω i)) :
    Measurable (fun ω => argmax3 (f ω)) := by
  unfold argmax3
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const measurable_const)
  · exact (measurableSet_le (hf 1) (hf 0)).inter (measurableSet_le (hf 2) (hf 0))
  · exact measurableSet_le (hf 2) (hf 1)

-- Section 2: Gaussian Integral Toolbox

lemma integrable_id_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => x) (gaussianReal m v) :=
  memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)

lemma integrable_abs_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => |x|) (gaussianReal m v) :=
  (integrable_id_gaussianReal m v).norm

lemma integrable_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal m v) := by
  have h2 : MemLp (fun x : ℝ => x) 2 (gaussianReal m v) := memLp_id_gaussianReal 2
  simpa [sq] using h2.integrable_sq

lemma integrable_of_linear_bound {m : ℝ} {v : ℝ≥0} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (gaussianReal m v))
    (A B : ℝ) (hbound : ∀ x, |f x| ≤ A + B * |x|) :
    Integrable f (gaussianReal m v) := by
  have hdom : Integrable (fun x : ℝ => A + B * |x|) (gaussianReal m v) :=
    (integrable_const A).add ((integrable_abs_gaussianReal m v).const_mul B)
  refine hdom.mono' hf (Filter.Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs] using hbound x

lemma integrable_prod_of_linear_bound {m₁ m₂ : ℝ} {v₁ v₂ : ℝ≥0} {f : ℝ × ℝ → ℝ}
    (hf : AEStronglyMeasurable f ((gaussianReal m₁ v₁).prod (gaussianReal m₂ v₂)))
    (A B C : ℝ) (hbound : ∀ p : ℝ × ℝ, |f p| ≤ A + B * |p.1| + C * |p.2|) :
    Integrable f ((gaussianReal m₁ v₁).prod (gaussianReal m₂ v₂)) := by
  have h1 : Integrable (fun p : ℝ × ℝ => |p.1|) ((gaussianReal m₁ v₁).prod (gaussianReal m₂ v₂)) :=
    (integrable_abs_gaussianReal m₁ v₁).comp_fst (gaussianReal m₂ v₂)
  have h2 : Integrable (fun p : ℝ × ℝ => |p.2|) ((gaussianReal m₁ v₁).prod (gaussianReal m₂ v₂)) :=
    (integrable_abs_gaussianReal m₂ v₂).comp_snd (gaussianReal m₁ v₁)
  have hdom : Integrable (fun p : ℝ × ℝ => A + B * |p.1| + C * |p.2|)
      ((gaussianReal m₁ v₁).prod (gaussianReal m₂ v₂)) :=
    ((integrable_const A).add (h1.const_mul B)).add (h2.const_mul C)
  refine hdom.mono' hf (Filter.Eventually.of_forall fun p => ?_)
  simpa [Real.norm_eq_abs] using hbound p

lemma integral_gaussianReal_scale (σ : ℝ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)) :
    ∫ ξ, f (σ * ξ) ∂(gaussianReal 0 1) =
      ∫ x, f x ∂(gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
  have hmap : (gaussianReal 0 1).map (σ * ·) = gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
    rw [gaussianReal_map_const_mul]
    simp
  rw [← hmap, integral_map (by fun_prop) (by rwa [hmap])]

lemma integral_gaussianReal_sqrt (v : ℝ≥0) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (gaussianReal 0 v)) :
    ∫ ξ, f (Real.sqrt (v : ℝ) * ξ) ∂(gaussianReal 0 1) =
      ∫ x, f x ∂(gaussianReal 0 v) := by
  have hv : (⟨(Real.sqrt (v : ℝ)) ^ 2, sq_nonneg _⟩ : ℝ≥0) = v := by
    apply NNReal.eq
    exact Real.sq_sqrt (NNReal.coe_nonneg v)
  have hf' : AEStronglyMeasurable f (gaussianReal 0 ⟨(Real.sqrt (v : ℝ)) ^ 2, sq_nonneg _⟩) := by
    rwa [hv]
  simpa [hv] using integral_gaussianReal_scale (Real.sqrt (v : ℝ)) hf'

lemma integral_gaussianReal_neg (v : ℝ≥0) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (gaussianReal 0 v)) :
    ∫ x, f (-x) ∂(gaussianReal 0 v) = ∫ x, f x ∂(gaussianReal 0 v) := by
  have hmap : (gaussianReal 0 v).map (fun x : ℝ => -x) = gaussianReal 0 v := by
    simpa using gaussianReal_map_neg (μ := 0) (v := v)
  conv_rhs => rw [← hmap]
  rw [integral_map (by fun_prop) (by rwa [hmap])]

lemma integral_gaussianReal_shift (m : ℝ) (v : ℝ≥0) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (gaussianReal m v)) :
    ∫ x, f x ∂(gaussianReal m v) = ∫ z, f (m + z) ∂(gaussianReal 0 v) := by
  have hmap : (gaussianReal 0 v).map (m + ·) = gaussianReal m v := by
    simpa using gaussianReal_map_const_add (μ := 0) (v := v) m
  conv_lhs => rw [← hmap]
  rw [integral_map (by fun_prop) (by rwa [hmap])]

lemma integral_gaussianReal_add (v₁ v₂ : ℝ≥0) {f : ℝ → ℝ}
    (hf : Measurable f) (A B : ℝ) (hbound : ∀ x, |f x| ≤ A + B * |x|) :
    ∫ z, f z ∂(gaussianReal 0 (v₁ + v₂)) =
      ∫ x, (∫ y, f (x + y) ∂(gaussianReal 0 v₂)) ∂(gaussianReal 0 v₁) := by
  have hconv : ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).map (fun p : ℝ × ℝ => p.1 + p.2) =
      gaussianReal 0 (v₁ + v₂) := by
    change (gaussianReal 0 v₁) ∗ (gaussianReal 0 v₂) = gaussianReal 0 (v₁ + v₂)
    simpa using gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := v₁) (v₂ := v₂)
  rw [← hconv, integral_map (by fun_prop) (hf.aestronglyMeasurable)]
  refine integral_prod (fun p : ℝ × ℝ => f (p.1 + p.2)) ?_
  refine integrable_prod_of_linear_bound (hf.comp measurable_add).aestronglyMeasurable
    A |B| |B| (fun p => ?_)
  have h1 := hbound (p.1 + p.2)
  have h2 : |p.1 + p.2| ≤ |p.1| + |p.2| := abs_add_le p.1 p.2
  have h3 : B * |p.1 + p.2| ≤ |B| * (|p.1| + |p.2|) := by
    calc B * |p.1 + p.2| ≤ |B| * |p.1 + p.2| := by
          exact mul_le_mul_of_nonneg_right (le_abs_self B) (abs_nonneg _)
      _ ≤ |B| * (|p.1| + |p.2|) := mul_le_mul_of_nonneg_left h2 (abs_nonneg B)
  linarith

lemma integral_abs_gaussianReal_zero_one_le_one :
    ∫ x, |x| ∂(gaussianReal 0 1) ≤ 1 := by
  have hsq : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv
    simpa using hv
  have hpoint : ∀ x : ℝ, |x| ≤ (1 + x ^ 2) / 2 := fun x => by
    have : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _
    have hsqabs : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith
  have hint1 : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
    integrable_abs_gaussianReal 0 1
  have hint2 : Integrable (fun x : ℝ => (1 + x ^ 2) / 2) (gaussianReal 0 1) :=
    ((integrable_const (1 : ℝ)).add (integrable_sq_gaussianReal 0 1)).div_const 2
  calc ∫ x, |x| ∂(gaussianReal 0 1)
      ≤ ∫ x, (1 + x ^ 2) / 2 ∂(gaussianReal 0 1) := integral_mono hint1 hint2 hpoint
    _ = (∫ x, (1 + x ^ 2) ∂(gaussianReal 0 1)) / 2 := integral_div 2 _
    _ = ((∫ _ : ℝ, (1 : ℝ) ∂(gaussianReal 0 1)) + ∫ x, x ^ 2 ∂(gaussianReal 0 1)) / 2 := by
        rw [integral_add (integrable_const 1) (integrable_sq_gaussianReal 0 1)]
    _ = 1 := by simp [hsq]

lemma integral_abs_gaussianReal_le_sqrt (v : ℝ≥0) :
    ∫ x, |x| ∂(gaussianReal 0 v) ≤ Real.sqrt (v : ℝ) := by
  rw [← integral_gaussianReal_sqrt v (continuous_abs.aestronglyMeasurable)]
  have hsqrt : 0 ≤ Real.sqrt (v : ℝ) := Real.sqrt_nonneg _
  have hrew : (fun ξ : ℝ => |Real.sqrt (v : ℝ) * ξ|) = fun ξ => Real.sqrt (v : ℝ) * |ξ| := by
    ext ξ; rw [abs_mul, abs_of_nonneg hsqrt]
  rw [hrew, integral_const_mul]
  calc Real.sqrt (v : ℝ) * ∫ ξ, |ξ| ∂(gaussianReal 0 1)
      ≤ Real.sqrt (v : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left integral_abs_gaussianReal_zero_one_le_one hsqrt
    _ = Real.sqrt (v : ℝ) := mul_one _

-- Section 3: Exact Posterior Product Model and Backward-Induction Equations

def postMeasure (m : Fin 3 → ℝ) (N : Counts) : Measure (Fin 3 → ℝ) :=
  Measure.pi (fun i : Fin 3 => gaussianReal (m i) (postVar (N i)))

instance instIsProbabilityMeasurePostMeasure (m : Fin 3 → ℝ) (N : Counts) :
    IsProbabilityMeasure (postMeasure m N) := by
  unfold postMeasure; infer_instance

lemma posteriorPredictive_law (m : ℝ) (n : ℕ+) :
    ((gaussianReal m (postVar n)).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ => ((n : ℝ) * m + (p.1 + p.2)) / ((n : ℝ) + 1)) =
      gaussianReal m (vStep n) := by
  set P : Measure (ℝ × ℝ) := (gaussianReal m (postVar n)).prod (gaussianReal 0 1)
  have hsum : P.map (fun p : ℝ × ℝ => p.1 + p.2) = gaussianReal m (postVar n + 1) := by
    change (gaussianReal m (postVar n)) ∗ (gaussianReal 0 1) = gaussianReal m (postVar n + 1)
    simpa [add_zero] using gaussianReal_conv_gaussianReal (m₁ := m) (m₂ := 0) (v₁ := postVar n) (v₂ := 1)
  have hcomp : (fun p : ℝ × ℝ => ((n : ℝ) * m + (p.1 + p.2)) / ((n : ℝ) + 1)) =
      (fun y : ℝ => ((n : ℝ) + 1)⁻¹ * y + ((n : ℝ) * m) / ((n : ℝ) + 1)) ∘
      (fun p : ℝ × ℝ => p.1 + p.2) := by
    ext p; dsimp; ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hsum]
  have haff : (fun y : ℝ => ((n : ℝ) + 1)⁻¹ * y + ((n : ℝ) * m) / ((n : ℝ) + 1)) =
      (fun z : ℝ => z + ((n : ℝ) * m) / ((n : ℝ) + 1)) ∘ (fun y : ℝ => ((n : ℝ) + 1)⁻¹ * y) := by
    ext y; rfl
  rw [haff, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_add_const]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  congr 1
  · field_simp; ring
  · apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_add, postVar_coe, NNReal.coe_one,
      vStep_coe]
    field_simp
    ring

def postMax (m : Fin 3 → ℝ) (N : Counts) : ℝ :=
  ∫ θ, max3 θ ∂(postMeasure m N)

def bellmanV : ℕ → (Fin 3 → ℝ) → Counts → ℝ
  | 0, m, N => ∫ θ, (max3 θ - θ (argmax3 m)) ∂(postMeasure m N)
  | r + 1, m, N =>
      min3 (fun a =>
        ∫ ξ, bellmanV r (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) (incCount N a)
          ∂(gaussianReal 0 1))

def bellmanQ (r : ℕ) (a : Fin 3) (m : Fin 3 → ℝ) (N : Counts) : ℝ :=
  ∫ ξ, bellmanV r (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) (incCount N a)
    ∂(gaussianReal 0 1)

def bellmanW : ℕ → (Fin 3 → ℝ) → Counts → ℝ
  | 0, m, _ => max3 m
  | r + 1, m, N =>
      max3 (fun a =>
        ∫ ξ, bellmanW r (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) (incCount N a)
          ∂(gaussianReal 0 1))

def bellmanWarm (r : ℕ) (a : Fin 3) (m : Fin 3 → ℝ) (N : Counts) : ℝ :=
  ∫ ξ, bellmanW r (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) (incCount N a)
    ∂(gaussianReal 0 1)

def optimalAction (r : ℕ) (m : Fin 3 → ℝ) (N : Counts) : Fin 3 :=
  argmin3 (fun a => bellmanQ r a m N)

lemma bellmanV_succ (r : ℕ) (m : Fin 3 → ℝ) (N : Counts) :
    bellmanV (r + 1) m N = min3 (fun a => bellmanQ r a m N) := rfl

lemma bellmanW_succ (r : ℕ) (m : Fin 3 → ℝ) (N : Counts) :
    bellmanW (r + 1) m N = max3 (fun a => bellmanWarm r a m N) := rfl

-- Section 4: Lemma 3.1 (Gaussian Posterior Tower Identity)

lemma integrable_eval_postMeasure (m : Fin 3 → ℝ) (N : Counts) (i : Fin 3) :
    Integrable (fun θ : Fin 3 → ℝ => θ i) (postMeasure m N) := by
  have hmp : MeasurePreserving (Function.eval i) (postMeasure m N)
      (gaussianReal (m i) (postVar (N i))) :=
    measurePreserving_eval (fun j : Fin 3 => gaussianReal (m j) (postVar (N j))) i
  exact hmp.integrable_comp_of_integrable (integrable_id_gaussianReal (m i) (postVar (N i)))

lemma integral_eval_postMeasure (m : Fin 3 → ℝ) (N : Counts) (i : Fin 3) :
    ∫ θ, θ i ∂(postMeasure m N) = m i := by
  have hmp : MeasurePreserving (Function.eval i) (postMeasure m N)
      (gaussianReal (m i) (postVar (N i))) :=
    measurePreserving_eval (fun j : Fin 3 => gaussianReal (m j) (postVar (N j))) i
  calc ∫ θ, θ i ∂(postMeasure m N)
      = ∫ x, x ∂((postMeasure m N).map (Function.eval i)) :=
        (integral_map hmp.measurable.aemeasurable measurable_id.aestronglyMeasurable).symm
    _ = ∫ x, x ∂(gaussianReal (m i) (postVar (N i))) := by rw [hmp.map_eq]
    _ = m i := integral_id_gaussianReal

lemma integrable_postMeasure_of_linear_bound {m : Fin 3 → ℝ} {N : Counts}
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : Measurable φ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ u, |φ u| ≤ C * (1 + max3 (fun i => |u i|))) :
    Integrable φ (postMeasure m N) := by
  have hdom : Integrable (fun u : Fin 3 → ℝ => C * (1 + |u 0| + |u 1| + |u 2|))
      (postMeasure m N) := by
    have h0 := (integrable_eval_postMeasure m N 0).norm
    have h1 := (integrable_eval_postMeasure m N 1).norm
    have h2 := (integrable_eval_postMeasure m N 2).norm
    exact (((integrable_const (1 : ℝ)).add h0).add h1).add h2 |>.const_mul C
  refine hdom.mono' hφ.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  have hmax : max3 (fun i => |u i|) ≤ |u 0| + |u 1| + |u 2| := max3_le fun i => by
    fin_cases i <;> dsimp <;> linarith [abs_nonneg (u 0), abs_nonneg (u 1), abs_nonneg (u 2)]
  have := hbound u
  rw [Real.norm_eq_abs]
  nlinarith

lemma max3_linear_bound (u : Fin 3 → ℝ) :
    |max3 u| ≤ 1 * (1 + max3 (fun i => |u i|)) := by
  rw [one_mul, abs_le]
  constructor
  · have h0 := le_max3 u 0
    have ha0 := le_max3 (fun i => |u i|) 0
    linarith [neg_abs_le (u 0)]
  · have : max3 u ≤ max3 (fun i => |u i|) := max3_mono fun i => le_abs_self (u i)
    linarith

lemma integrable_max3_postMeasure (m : Fin 3 → ℝ) (N : Counts) :
    Integrable max3 (postMeasure m N) :=
  integrable_postMeasure_of_linear_bound (by unfold max3; fun_prop) 1 zero_le_one max3_linear_bound

lemma postMax_le_max3_add_three (m : Fin 3 → ℝ) (N : Counts) :
    postMax m N ≤ max3 m + 3 := by
  unfold postMax
  have hmax_int : Integrable max3 (postMeasure m N) := integrable_max3_postMeasure m N
  have hdiff_int : ∀ i : Fin 3,
      Integrable (fun θ : Fin 3 → ℝ => |θ i - m i|) (postMeasure m N) := fun i =>
    ((integrable_eval_postMeasure m N i).sub (integrable_const (m i))).norm
  have hdom_int : Integrable (fun θ : Fin 3 → ℝ =>
      max3 m + (|θ 0 - m 0| + |θ 1 - m 1| + |θ 2 - m 2|)) (postMeasure m N) :=
    (integrable_const _).add (((hdiff_int 0).add (hdiff_int 1)).add (hdiff_int 2))
  have hpt : ∀ θ : Fin 3 → ℝ,
      max3 θ ≤ max3 m + (|θ 0 - m 0| + |θ 1 - m 1| + |θ 2 - m 2|) := fun θ =>
    max3_le fun i => by
      have hm := le_max3 m i
      have ha : θ i - m i ≤ |θ i - m i| := le_abs_self _
      fin_cases i <;> dsimp at hm ha ⊢ <;>
        linarith [abs_nonneg (θ 0 - m 0), abs_nonneg (θ 1 - m 1), abs_nonneg (θ 2 - m 2)]
  have h1 : ∫ θ, max3 θ ∂(postMeasure m N) ≤
      max3 m + ((∫ θ, |θ 0 - m 0| ∂(postMeasure m N)) +
        (∫ θ, |θ 1 - m 1| ∂(postMeasure m N)) +
        (∫ θ, |θ 2 - m 2| ∂(postMeasure m N))) := by
    calc ∫ θ, max3 θ ∂(postMeasure m N)
        ≤ ∫ θ, (max3 m + (|θ 0 - m 0| + |θ 1 - m 1| + |θ 2 - m 2|)) ∂(postMeasure m N) :=
          integral_mono hmax_int hdom_int hpt
      _ = (∫ _ : Fin 3 → ℝ, max3 m ∂(postMeasure m N)) +
          ∫ θ, (|θ 0 - m 0| + |θ 1 - m 1| + |θ 2 - m 2|) ∂(postMeasure m N) :=
          integral_add (integrable_const (max3 m))
            (((hdiff_int 0).add (hdiff_int 1)).add (hdiff_int 2))
      _ = max3 m + ((∫ θ, (|θ 0 - m 0| + |θ 1 - m 1|) ∂(postMeasure m N)) +
          ∫ θ, |θ 2 - m 2| ∂(postMeasure m N)) := by
          rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
          congr 1
          exact integral_add ((hdiff_int 0).add (hdiff_int 1)) (hdiff_int 2)
      _ = max3 m + ((∫ θ, |θ 0 - m 0| ∂(postMeasure m N)) +
          (∫ θ, |θ 1 - m 1| ∂(postMeasure m N)) +
          (∫ θ, |θ 2 - m 2| ∂(postMeasure m N))) := by
          rw [integral_add (hdiff_int 0) (hdiff_int 1)]
  have hcoord : ∀ i : Fin 3, ∫ θ, |θ i - m i| ∂(postMeasure m N) ≤ 1 := fun i => by
    have hmp : MeasurePreserving (Function.eval i) (postMeasure m N)
        (gaussianReal (m i) (postVar (N i))) :=
      measurePreserving_eval (fun j : Fin 3 => gaussianReal (m j) (postVar (N j))) i
    have hmeas_abs : AEStronglyMeasurable (fun x : ℝ => |x - m i|)
        (gaussianReal (m i) (postVar (N i))) :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    have heq : ∫ θ, |θ i - m i| ∂(postMeasure m N) =
        ∫ x, |x - m i| ∂(gaussianReal (m i) (postVar (N i))) := by
      calc ∫ θ, |θ i - m i| ∂(postMeasure m N)
          = ∫ x, |x - m i| ∂((postMeasure m N).map (Function.eval i)) :=
            (integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])).symm
        _ = ∫ x, |x - m i| ∂(gaussianReal (m i) (postVar (N i))) := by rw [hmp.map_eq]
    rw [heq, integral_gaussianReal_shift (m i) (postVar (N i)) hmeas_abs]
    have hsimp : (fun z : ℝ => |m i + z - m i|) = fun z => |z| := by ext z; ring_nf
    rw [hsimp]
    calc ∫ z, |z| ∂(gaussianReal 0 (postVar (N i)))
        ≤ Real.sqrt (postVar (N i) : ℝ) := integral_abs_gaussianReal_le_sqrt _
      _ ≤ 1 := by
        rw [Real.sqrt_le_one]
        simp only [postVar_coe]
        have hn : (1 : ℝ) ≤ (N i : ℝ) := by exact_mod_cast (N i).one_le
        exact div_le_one_of_le₀ hn (by positivity)
  linarith [hcoord 0, hcoord 1, hcoord 2]

lemma max3_le_postMax (m : Fin 3 → ℝ) (N : Counts) : max3 m ≤ postMax m N := by
  unfold postMax
  exact max3_le fun i => by
    rw [← integral_eval_postMeasure m N i]
    exact integral_mono (integrable_eval_postMeasure m N i)
      (integrable_max3_postMeasure m N) (fun θ => le_max3 θ i)

-- Lemma 3.1: Gaussian Posterior Tower Identity
theorem gaussian_posterior_tower {φ : (Fin 3 → ℝ) → ℝ} (hφ : Measurable φ)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ u, |φ u| ≤ C * (1 + max3 (fun i => |u i|)))
    (m : Fin 3 → ℝ) (N : Counts) (a : Fin 3) :
    ∫ ξ, (∫ θ, φ θ ∂(postMeasure (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) (incCount N a)))
        ∂(gaussianReal 0 1) =
      ∫ θ, φ θ ∂(postMeasure m N) := by
  let rest : Measure (Fin 2 → ℝ) :=
    Measure.pi (fun j : Fin 2 => gaussianReal (m (a.succAbove j)) (postVar (N (a.succAbove j))))
  haveI : IsProbabilityMeasure rest := by dsimp [rest]; infer_instance
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) a
  have hsplit : ∀ (m' : Fin 3 → ℝ) (N' : Counts),
      (∀ j : Fin 2, m' (a.succAbove j) = m (a.succAbove j)) →
      (∀ j : Fin 2, N' (a.succAbove j) = N (a.succAbove j)) →
      ∫ θ, φ θ ∂(postMeasure m' N') =
        ∫ x, (∫ y, φ (e.symm (x, y)) ∂rest) ∂(gaussianReal (m' a) (postVar (N' a))) := by
    intro m' N' hm' hN'
    have hmp := measurePreserving_piFinSuccAbove
      (fun i : Fin 3 => gaussianReal (m' i) (postVar (N' i))) a
    have hrest_eq : Measure.pi (fun j : Fin 2 =>
        gaussianReal (m' (a.succAbove j)) (postVar (N' (a.succAbove j)))) = rest := by
      dsimp [rest]; congr 1; ext j; rw [hm' j, hN' j]
    rw [hrest_eq] at hmp
    have hφ_int : Integrable φ (postMeasure m' N') :=
      integrable_postMeasure_of_linear_bound hφ C hC hbound
    have hcomp_int : Integrable (fun p : ℝ × (Fin 2 → ℝ) => φ (e.symm p))
        ((gaussianReal (m' a) (postVar (N' a))).prod rest) := by
      have hsymm : MeasurePreserving e.symm
          ((gaussianReal (m' a) (postVar (N' a))).prod rest) (postMeasure m' N') :=
        hmp.symm e
      exact hsymm.integrable_comp_of_integrable hφ_int
    have h1 : ∫ θ, φ θ ∂(postMeasure m' N') =
        ∫ p, φ (e.symm p) ∂((gaussianReal (m' a) (postVar (N' a))).prod rest) := by
      have hsymm : MeasurePreserving e.symm
          ((gaussianReal (m' a) (postVar (N' a))).prod rest) (postMeasure m' N') :=
        hmp.symm e
      exact (hsymm.integral_comp' φ).symm
    rw [h1, integral_prod _ hcomp_int]
  let g : ℝ → ℝ := fun x => ∫ y, φ (e.symm (x, y)) ∂rest
  have hg_meas : Measurable g :=
    (StronglyMeasurable.integral_prod_right (ν := rest)
      (f := fun x y => φ (e.symm (x, y)))
      (hφ.comp e.symm.measurable).stronglyMeasurable).measurable
  have hrest_int_j : ∀ j : Fin 2, Integrable (fun y : Fin 2 → ℝ => |y j|) rest := fun j => by
    have hmp := measurePreserving_eval
      (fun k : Fin 2 => gaussianReal (m (a.succAbove k)) (postVar (N (a.succAbove k)))) j
    exact hmp.integrable_comp_of_integrable (integrable_abs_gaussianReal _ _)
  have hg_bound : ∀ x : ℝ,
      |g x| ≤ C * (1 + (∫ y, |y 0| ∂rest) + (∫ y, |y 1| ∂rest)) + C * |x| := fun x => by
    have hpt : ∀ y : Fin 2 → ℝ, |φ (e.symm (x, y))| ≤ C * (1 + |x| + |y 0| + |y 1|) := fun y => by
      have hb := hbound (e.symm (x, y))
      have hmax : max3 (fun i => |e.symm (x, y) i|) ≤ |x| + |y 0| + |y 1| := by
        refine max3_le fun i => ?_
        by_cases hi : i = a
        · rw [hi]
          have heval : e.symm (x, y) a = x := by simp [e]
          rw [heval]
          linarith [abs_nonneg (y 0), abs_nonneg (y 1)]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          have heval : e.symm (x, y) (a.succAbove j) = y j := by simp [e]
          rw [heval]
          fin_cases j <;> dsimp <;> linarith [abs_nonneg x, abs_nonneg (y 0), abs_nonneg (y 1)]
      nlinarith
    have hint_dom : Integrable (fun y : Fin 2 → ℝ => C * (1 + |x| + |y 0| + |y 1|)) rest :=
      (((integrable_const (1 + |x|)).add (hrest_int_j 0)).add (hrest_int_j 1)).const_mul C
    calc |g x|
        ≤ ∫ y, |φ (e.symm (x, y))| ∂rest := by
          simpa [g, Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y : Fin 2 → ℝ => φ (e.symm (x, y)))
      _ ≤ ∫ y, C * (1 + |x| + |y 0| + |y 1|) ∂rest := by
          refine integral_mono ?_ hint_dom hpt
          exact (hint_dom.mono' ((hφ.comp (e.symm.measurable.comp
            (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hpt y)).norm
      _ = C * ∫ y, (1 + |x| + |y 0| + |y 1|) ∂rest := integral_const_mul C _
      _ = C * ((∫ y, (1 + |x| + |y 0|) ∂rest) + ∫ y, |y 1| ∂rest) := by
          congr 1
          exact integral_add ((integrable_const (1 + |x|)).add (hrest_int_j 0)) (hrest_int_j 1)
      _ = C * (((∫ _ : Fin 2 → ℝ, (1 + |x|) ∂rest) + ∫ y, |y 0| ∂rest) + ∫ y, |y 1| ∂rest) := by
          congr 2
          exact integral_add (integrable_const (1 + |x|)) (hrest_int_j 0)
      _ = C * (1 + (∫ y, |y 0| ∂rest) + (∫ y, |y 1| ∂rest)) + C * |x| := by
          rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
          ring
  have hRHS : ∫ θ, φ θ ∂(postMeasure m N) = ∫ x, g x ∂(gaussianReal (m a) (postVar (N a))) :=
    hsplit m N (fun _ => rfl) (fun _ => rfl)
  have hLHS_pt : ∀ δ : ℝ,
      ∫ θ, φ θ ∂(postMeasure (nextMean m a δ) (incCount N a)) =
        ∫ z, g (m a + (δ + z)) ∂(gaussianReal 0 (postVar (N a + 1))) := fun δ => by
    have h1 := hsplit (nextMean m a δ) (incCount N a)
      (fun j => by simp [nextMean])
      (fun j => by simp [incCount])
    rw [h1]
    simp only [nextMean, Function.update_self, incCount_same]
    rw [integral_gaussianReal_shift (m a + δ) (postVar (N a + 1)) hg_meas.aestronglyMeasurable]
    congr 1; ext z; congr 1; ring
  rw [hRHS, integral_gaussianReal_shift (m a) (postVar (N a)) hg_meas.aestronglyMeasurable]
  have hinner_meas : Measurable (fun δ : ℝ =>
      ∫ z, g (m a + (δ + z)) ∂(gaussianReal 0 (postVar (N a + 1)))) :=
    (StronglyMeasurable.integral_prod_right (ν := gaussianReal 0 (postVar (N a + 1)))
      (f := fun δ z => g (m a + (δ + z)))
      (hg_meas.comp (measurable_const.add (measurable_fst.add measurable_snd))).stronglyMeasurable).measurable
  simp_rw [hLHS_pt]
  rw [integral_gaussianReal_sqrt (vStep (N a)) hinner_meas.aestronglyMeasurable]
  have hshift_bound : ∀ u : ℝ,
      |g (m a + u)| ≤
        (C * (1 + (∫ y, |y 0| ∂rest) + (∫ y, |y 1| ∂rest)) + C * |m a|) + C * |u| := fun u => by
    have h1 := hg_bound (m a + u)
    have h2 : |m a + u| ≤ |m a| + |u| := abs_add_le _ _
    nlinarith
  have hconv := integral_gaussianReal_add (vStep (N a)) (postVar (N a + 1))
    (f := fun u : ℝ => g (m a + u))
    (hg_meas.comp (measurable_const.add measurable_id)) _ C hshift_bound
  rw [vStep_add_postVar] at hconv
  exact hconv.symm

-- Section 5: Lemma 3.2 (Well-Posedness, Regularity, Equivalence of V/Q and W, Permutation Symmetry)

lemma continuous_of_supDist_lip {f : (Fin 3 → ℝ) → ℝ}
    (hlip : ∀ m m', |f m - f m'| ≤ supDist m m') : Continuous f := by
  rw [Metric.continuous_iff]
  intro m ε hε
  refine ⟨ε, hε, fun m' hm' => ?_⟩
  rw [Real.dist_eq]
  have hi : ∀ i : Fin 3, |m' i - m i| < ε := fun i => by
    have h := dist_le_pi_dist m' m i
    rw [Real.dist_eq] at h; linarith
  exact lt_of_le_of_lt (hlip m' m) (max_lt (hi 0) (max_lt (hi 1) (hi 2)))

lemma integrable_nextMean_of_supDist_lip {f : (Fin 3 → ℝ) → ℝ}
    (hlip : ∀ m m', |f m - f m'| ≤ supDist m m') (m : Fin 3 → ℝ) (a : Fin 3) (c : ℝ) (v : ℝ≥0) :
    Integrable (fun ξ : ℝ => f (nextMean m a (c * ξ))) (gaussianReal 0 v) := by
  have hcont : Continuous (fun ξ : ℝ => f (nextMean m a (c * ξ))) :=
    (continuous_of_supDist_lip hlip).comp (continuous_pi fun i => by
      by_cases h : i = a
      · subst h; simp only [nextMean, Function.update_self]; fun_prop
      · simp only [nextMean, Function.update_of_ne h]; fun_prop)
  refine integrable_of_linear_bound hcont.aestronglyMeasurable (|f m|) (|c|) (fun ξ => ?_)
  have h := hlip (nextMean m a (c * ξ)) m
  rw [supDist_nextMean_left, abs_mul] at h
  linarith [abs_sub_abs_le_abs_sub (f (nextMean m a (c * ξ))) (f m)]

lemma supDist_lip_gaussian_step {f : (Fin 3 → ℝ) → ℝ}
    (hlip : ∀ m m', |f m - f m'| ≤ supDist m m') (a : Fin 3) (c : ℝ) (m m' : Fin 3 → ℝ) :
    |(∫ ξ, f (nextMean m a (c * ξ)) ∂(gaussianReal 0 1)) -
      (∫ ξ, f (nextMean m' a (c * ξ)) ∂(gaussianReal 0 1))| ≤ supDist m m' := by
  have hint := fun x => integrable_nextMean_of_supDist_lip hlip x a c 1
  rw [← integral_sub (hint m) (hint m')]
  calc |∫ ξ, (f (nextMean m a (c * ξ)) - f (nextMean m' a (c * ξ))) ∂(gaussianReal 0 1)|
      ≤ ∫ ξ, |f (nextMean m a (c * ξ)) - f (nextMean m' a (c * ξ))| ∂(gaussianReal 0 1) := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun ξ : ℝ => f (nextMean m a (c * ξ)) - f (nextMean m' a (c * ξ)))
    _ ≤ ∫ _ : ℝ, supDist m m' ∂(gaussianReal 0 1) := by
        refine integral_mono ((hint m).sub (hint m')).norm (integrable_const _) (fun ξ => ?_)
        have h := hlip (nextMean m a (c * ξ)) (nextMean m' a (c * ξ))
        rwa [supDist_nextMean_nextMean] at h
    _ = supDist m m' := by simp

lemma bellmanW_lipschitz :
    ∀ (r : ℕ) (m m' : Fin 3 → ℝ) (N : Counts),
      |bellmanW r m N - bellmanW r m' N| ≤ supDist m m'
  | 0, m, m', _ => abs_max3_sub_max3_le m m'
  | r + 1, m, m', N =>
      le_trans (abs_max3_sub_max3_le _ _) (max3_le fun a =>
        supDist_lip_gaussian_step (fun x y => bellmanW_lipschitz r x y (incCount N a))
          a (Real.sqrt (vStep (N a))) m m')

lemma continuous_bellmanW (r : ℕ) (N : Counts) :
    Continuous (fun m : Fin 3 → ℝ => bellmanW r m N) :=
  continuous_of_supDist_lip (fun m m' => bellmanW_lipschitz r m m' N)

lemma integrable_bellmanW_line (r : ℕ) (m : Fin 3 → ℝ) (a : Fin 3) (N : Counts) (v : ℝ≥0) :
    Integrable (fun δ : ℝ => bellmanW r (nextMean m a δ) N) (gaussianReal 0 v) := by
  simpa [one_mul] using integrable_nextMean_of_supDist_lip
    (fun x y => bellmanW_lipschitz r x y N) m a 1 v

lemma bellmanWarm_eq_integral (r : ℕ) (a : Fin 3) (m : Fin 3 → ℝ) (N : Counts) :
    bellmanWarm r a m N =
      ∫ δ, bellmanW r (nextMean m a δ) (incCount N a) ∂(gaussianReal 0 (vStep (N a))) := by
  unfold bellmanWarm
  exact integral_gaussianReal_sqrt (vStep (N a))
    (integrable_bellmanW_line r m a (incCount N a) (vStep (N a))).aestronglyMeasurable

lemma bellmanWarm_lipschitz (r : ℕ) (a : Fin 3) (m m' : Fin 3 → ℝ) (N : Counts) :
    |bellmanWarm r a m N - bellmanWarm r a m' N| ≤ supDist m m' :=
  supDist_lip_gaussian_step (fun x y => bellmanW_lipschitz r x y (incCount N a))
    a (Real.sqrt (vStep (N a))) m m'

lemma continuous_bellmanWarm (r : ℕ) (a : Fin 3) (N : Counts) :
    Continuous (fun m : Fin 3 → ℝ => bellmanWarm r a m N) :=
  continuous_of_supDist_lip (fun m m' => bellmanWarm_lipschitz r a m m' N)

lemma bellmanW_add_const :
    ∀ (r : ℕ) (m : Fin 3 → ℝ) (N : Counts) (c : ℝ),
      bellmanW r (fun i => m i + c) N = bellmanW r m N + c
  | 0, m, _, c => max3_add_const m c
  | r + 1, m, N, c => by
      have harm : ∀ a : Fin 3,
          bellmanWarm r a (fun i => m i + c) N = bellmanWarm r a m N + c := fun a => by
        rw [bellmanWarm_eq_integral, bellmanWarm_eq_integral]
        have hrew : (fun δ : ℝ => bellmanW r (nextMean (fun i => m i + c) a δ) (incCount N a)) =
            fun δ => bellmanW r (nextMean m a δ) (incCount N a) + c := by
          ext δ; rw [nextMean_add_const, bellmanW_add_const r]
        rw [hrew, integral_add (integrable_bellmanW_line r m a (incCount N a) (vStep (N a)))
          (integrable_const c)]
        simp
      rw [bellmanW_succ, bellmanW_succ]
      simp_rw [harm]
      exact max3_add_const _ c

lemma bellmanWarm_add_const (r : ℕ) (a : Fin 3) (m : Fin 3 → ℝ) (N : Counts) (c : ℝ) :
    bellmanWarm r a (fun i => m i + c) N = bellmanWarm r a m N + c := by
  rw [bellmanWarm_eq_integral, bellmanWarm_eq_integral]
  have hrew : (fun δ : ℝ => bellmanW r (nextMean (fun i => m i + c) a δ) (incCount N a)) =
      fun δ => bellmanW r (nextMean m a δ) (incCount N a) + c := by
    ext δ; rw [nextMean_add_const, bellmanW_add_const]
  rw [hrew, integral_add (integrable_bellmanW_line r m a (incCount N a) (vStep (N a)))
    (integrable_const c)]
  simp

lemma bellmanW_convex :
    ∀ (r : ℕ) (N : Counts), ConvexOn ℝ Set.univ (fun m : Fin 3 → ℝ => bellmanW r m N)
  | 0, _ => by
      refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
      simp only [bellmanW, smul_eq_mul]
      refine max3_le fun i => ?_
      have hx := le_max3 x i
      have hy := le_max3 y i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
  | r + 1, N => by
      have ih := fun a => bellmanW_convex r (incCount N a)
      refine ⟨convex_univ, fun x _ y _ p q hp hq hpq => ?_⟩
      simp only [bellmanW_succ, smul_eq_mul]
      refine max3_le fun a => ?_
      rw [bellmanWarm_eq_integral]
      have hpt : ∀ δ : ℝ,
          bellmanW r (nextMean (p • x + q • y) a δ) (incCount N a) ≤
            p * bellmanW r (nextMean x a δ) (incCount N a) +
            q * bellmanW r (nextMean y a δ) (incCount N a) := fun δ => by
        have hcomb : nextMean (p • x + q • y) a δ =
            p • nextMean x a δ + q • nextMean y a δ := by
          ext i
          by_cases h : i = a
          · subst h
            simp only [nextMean, Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            calc p * x i + q * y i + δ = p * x i + q * y i + (p + q) * δ := by rw [hpq, one_mul]
              _ = p * (x i + δ) + q * (y i + δ) := by ring
          · simp only [nextMean, Function.update_of_ne h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hcomb]
        simpa [smul_eq_mul] using (ih a).2 (Set.mem_univ _) (Set.mem_univ _) hp hq hpq
      have hintL := integrable_bellmanW_line r (p • x + q • y) a (incCount N a) (vStep (N a))
      have hintX := integrable_bellmanW_line r x a (incCount N a) (vStep (N a))
      have hintY := integrable_bellmanW_line r y a (incCount N a) (vStep (N a))
      calc ∫ δ, bellmanW r (nextMean (p • x + q • y) a δ) (incCount N a)
            ∂(gaussianReal 0 (vStep (N a)))
          ≤ ∫ δ, (p * bellmanW r (nextMean x a δ) (incCount N a) +
              q * bellmanW r (nextMean y a δ) (incCount N a))
            ∂(gaussianReal 0 (vStep (N a))) :=
            integral_mono hintL ((hintX.const_mul p).add (hintY.const_mul q)) hpt
        _ = p * bellmanWarm r a x N + q * bellmanWarm r a y N := by
            rw [integral_add (hintX.const_mul p) (hintY.const_mul q),
              integral_const_mul, integral_const_mul, ← bellmanWarm_eq_integral,
              ← bellmanWarm_eq_integral]
        _ ≤ p * max3 (fun b => bellmanWarm r b x N) + q * max3 (fun b => bellmanWarm r b y N) := by
            have hx := le_max3 (fun b => bellmanWarm r b x N) a
            have hy := le_max3 (fun b => bellmanWarm r b y N) a
            nlinarith

lemma max3_le_bellmanW :
    ∀ (r : ℕ) (m : Fin 3 → ℝ) (N : Counts), max3 m ≤ bellmanW r m N
  | 0, _, _ => le_rfl
  | r + 1, m, N => by
      rw [bellmanW_succ]
      refine le_trans ?_ (le_max3 (fun a => bellmanWarm r a m N) 0)
      rw [bellmanWarm_eq_integral]
      have hintW := integrable_bellmanW_line r m 0 (incCount N 0) (vStep (N 0))
      refine max3_le fun i => ?_
      have hlin : Integrable (fun δ : ℝ => nextMean m 0 δ i) (gaussianReal 0 (vStep (N 0))) := by
        by_cases hi : i = 0
        · subst hi; simp only [nextMean, Function.update_self]
          exact (integrable_const _).add (integrable_id_gaussianReal 0 _)
        · simp only [nextMean, Function.update_of_ne hi]
          exact integrable_const _
      have hint_eq : ∫ δ, nextMean m 0 δ i ∂(gaussianReal 0 (vStep (N 0))) = m i := by
        by_cases hi : i = 0
        · subst hi
          simp only [nextMean, Function.update_self]
          rw [integral_add (integrable_const _) (integrable_id_gaussianReal 0 _)]
          simp
        · simp [nextMean, Function.update_of_ne hi]
      rw [← hint_eq]
      refine integral_mono hlin hintW (fun δ => ?_)
      exact le_trans (le_max3 (nextMean m 0 δ) i) (max3_le_bellmanW r _ _)

lemma integrable_postMax_line (m : Fin 3 → ℝ) (a : Fin 3) (N : Counts) :
    Integrable (fun ξ : ℝ =>
      postMax (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) (incCount N a))
      (gaussianReal 0 1) := by
  have hmax_meas : Measurable max3 := by unfold max3; fun_prop
  have hmeas : Measurable (fun ξ : ℝ =>
      postMax (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) (incCount N a)) := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) a
    let rest : Measure (Fin 2 → ℝ) :=
      Measure.pi (fun j : Fin 2 =>
        gaussianReal (m (a.succAbove j)) (postVar (N (a.succAbove j))))
    haveI : IsProbabilityMeasure rest := by dsimp [rest]; infer_instance
    have hrew : ∀ ξ : ℝ,
        postMax (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) (incCount N a) =
          ∫ z, (∫ y, max3 (e.symm (m a + Real.sqrt (vStep (N a)) * ξ + z, y)) ∂rest)
            ∂(gaussianReal 0 (postVar (N a + 1))) := fun ξ => by
      unfold postMax postMeasure
      have hmp := measurePreserving_piFinSuccAbove
        (fun i : Fin 3 => gaussianReal (nextMean m a (Real.sqrt (vStep (N a)) * ξ) i)
          (postVar (incCount N a i))) a
      have hrest_eq : Measure.pi (fun j : Fin 2 =>
          gaussianReal (nextMean m a (Real.sqrt (vStep (N a)) * ξ) (a.succAbove j))
            (postVar (incCount N a (a.succAbove j)))) = rest := by
        dsimp [rest]; congr 1; ext j; simp [nextMean, incCount]
      rw [hrest_eq] at hmp
      have hsymm := hmp.symm e
      have hint1 : Integrable max3
          (Measure.pi fun i => gaussianReal (nextMean m a (Real.sqrt (vStep (N a)) * ξ) i)
            (postVar (incCount N a i))) :=
        integrable_max3_postMeasure (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) (incCount N a)
      rw [← hsymm.integral_comp' max3,
        integral_prod (fun p => max3 (e.symm p)) (hsymm.integrable_comp_of_integrable hint1)]
      simp only [nextMean, Function.update_self, incCount_same]
      have hinner_meas : Measurable (fun x : ℝ => ∫ y, max3 (e.symm (x, y)) ∂rest) :=
        (StronglyMeasurable.integral_prod_right (ν := rest)
          (f := fun x y => max3 (e.symm (x, y)))
          (hmax_meas.comp e.symm.measurable).stronglyMeasurable).measurable
      rw [integral_gaussianReal_shift _ _ hinner_meas.aestronglyMeasurable]
    simp_rw [hrew]
    have h1 : StronglyMeasurable (fun p : (ℝ × ℝ) × (Fin 2 → ℝ) =>
        max3 (e.symm (m a + Real.sqrt (vStep (N a)) * p.1.1 + p.1.2, p.2))) := by
      have harg : Measurable (fun p : (ℝ × ℝ) × (Fin 2 → ℝ) =>
          (m a + Real.sqrt (vStep (N a)) * p.1.1 + p.1.2, p.2)) :=
        ((measurable_const.add (measurable_const.mul (measurable_fst.comp measurable_fst))).add
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd
      exact (hmax_meas.comp (e.symm.measurable.comp harg)).stronglyMeasurable
    have h2 : StronglyMeasurable (fun q : ℝ × ℝ =>
        ∫ y, max3 (e.symm (m a + Real.sqrt (vStep (N a)) * q.1 + q.2, y)) ∂rest) :=
      StronglyMeasurable.integral_prod_right (ν := rest)
        (f := fun (q : ℝ × ℝ) (y : Fin 2 → ℝ) =>
          max3 (e.symm (m a + Real.sqrt (vStep (N a)) * q.1 + q.2, y))) h1
    exact (StronglyMeasurable.integral_prod_right (ν := gaussianReal 0 (postVar (N a + 1)))
      (f := fun (ξ z : ℝ) =>
        ∫ y, max3 (e.symm (m a + Real.sqrt (vStep (N a)) * ξ + z, y)) ∂rest) h2).measurable
  refine integrable_of_linear_bound hmeas.aestronglyMeasurable
    (|max3 m| + 3) (Real.sqrt (vStep (N a))) (fun ξ => ?_)
  have hlo := max3_le_postMax (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) (incCount N a)
  have hhi := postMax_le_max3_add_three (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) (incCount N a)
  have hdiff := abs_max3_sub_max3_le (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) m
  rw [supDist_nextMean_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hdiff
  rw [abs_le] at hdiff ⊢
  constructor <;> linarith [neg_abs_le (max3 m), le_abs_self (max3 m)]

lemma integrable_bellmanW_std (r : ℕ) (m : Fin 3 → ℝ) (a : Fin 3) (N : Counts) :
    Integrable (fun ξ : ℝ =>
      bellmanW r (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) (incCount N a))
      (gaussianReal 0 1) :=
  integrable_nextMean_of_supDist_lip (fun x y => bellmanW_lipschitz r x y (incCount N a))
    m a (Real.sqrt (vStep (N a))) 1

lemma postMax_tower (m : Fin 3 → ℝ) (N : Counts) (a : Fin 3) :
    ∫ ξ, postMax (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) (incCount N a)
        ∂(gaussianReal 0 1) = postMax m N :=
  gaussian_posterior_tower (by unfold max3; fun_prop) 1 zero_le_one max3_linear_bound m N a

lemma bellmanW_le_postMax :
    ∀ (r : ℕ) (m : Fin 3 → ℝ) (N : Counts), bellmanW r m N ≤ postMax m N
  | 0, m, N => max3_le_postMax m N
  | r + 1, m, N => by
      rw [bellmanW_succ]
      refine max3_le fun a => ?_
      unfold bellmanWarm
      calc ∫ ξ, bellmanW r (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) (incCount N a)
            ∂(gaussianReal 0 1)
          ≤ ∫ ξ, postMax (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) (incCount N a)
            ∂(gaussianReal 0 1) :=
            integral_mono (integrable_bellmanW_std r m a N) (integrable_postMax_line m a N)
              (fun ξ => bellmanW_le_postMax r _ _)
        _ = postMax m N := postMax_tower m N a

lemma bellmanW_le_max3_add_three (r : ℕ) (m : Fin 3 → ℝ) (N : Counts) :
    bellmanW r m N ≤ max3 m + 3 :=
  le_trans (bellmanW_le_postMax r m N) (postMax_le_max3_add_three m N)

lemma bellmanV_eq_postMax_sub_bellmanW :
    ∀ (r : ℕ) (m : Fin 3 → ℝ) (N : Counts),
      bellmanV r m N = postMax m N - bellmanW r m N
  | 0, m, N => by
      simp only [bellmanV, bellmanW, postMax]
      rw [integral_sub (integrable_max3_postMeasure m N)
        (integrable_eval_postMeasure m N (argmax3 m)),
        integral_eval_postMeasure, apply_argmax3 m]
  | r + 1, m, N => by
      have hq : ∀ a : Fin 3, bellmanQ r a m N = postMax m N - bellmanWarm r a m N := fun a => by
        unfold bellmanQ bellmanWarm
        simp_rw [bellmanV_eq_postMax_sub_bellmanW r]
        rw [integral_sub (integrable_postMax_line m a N) (integrable_bellmanW_std r m a N),
          postMax_tower m N a]
      rw [bellmanV_succ, bellmanW_succ]
      simp_rw [hq]
      exact min3_const_sub (postMax m N) _

lemma bellmanQ_eq_postMax_sub_bellmanWarm (r : ℕ) (a : Fin 3) (m : Fin 3 → ℝ) (N : Counts) :
    bellmanQ r a m N = postMax m N - bellmanWarm r a m N := by
  unfold bellmanQ bellmanWarm
  simp_rw [bellmanV_eq_postMax_sub_bellmanW r]
  rw [integral_sub (integrable_postMax_line m a N) (integrable_bellmanW_std r m a N),
    postMax_tower m N a]

lemma optimalAction_eq_argmax3 (r : ℕ) (m : Fin 3 → ℝ) (N : Counts) :
    optimalAction r m N = argmax3 (fun a => bellmanWarm r a m N) := by
  unfold optimalAction
  simp_rw [bellmanQ_eq_postMax_sub_bellmanWarm]
  exact argmin3_const_sub (postMax m N) _

lemma measurable_optimalAction (r : ℕ) (N : Counts) :
    Measurable (fun m : Fin 3 → ℝ => optimalAction r m N) := by
  simp_rw [optimalAction_eq_argmax3]
  exact measurable_argmax3 (fun a => (continuous_bellmanWarm r a N).measurable)

lemma bellmanW_comp_perm (σ : Equiv.Perm (Fin 3)) :
    ∀ (r : ℕ) (m : Fin 3 → ℝ) (N : Counts),
      bellmanW r (m ∘ σ) (N ∘ σ) = bellmanW r m N
  | 0, m, _ => max3_comp_perm m σ
  | r + 1, m, N => by
      have harm : ∀ a : Fin 3,
          bellmanWarm r a (m ∘ σ) (N ∘ σ) = bellmanWarm r (σ a) m N := fun a => by
        unfold bellmanWarm
        simp only [Function.comp_apply]
        congr 1; ext ξ
        rw [nextMean_comp_perm, incCount_comp_perm, bellmanW_comp_perm σ r]
      rw [bellmanW_succ, bellmanW_succ]
      simp_rw [harm]
      exact max3_comp_perm (fun b => bellmanWarm r b m N) σ

lemma bellmanWarm_comp_perm (σ : Equiv.Perm (Fin 3)) (r : ℕ) (a : Fin 3)
    (m : Fin 3 → ℝ) (N : Counts) :
    bellmanWarm r a (m ∘ σ) (N ∘ σ) = bellmanWarm r (σ a) m N := by
  unfold bellmanWarm
  simp only [Function.comp_apply]
  congr 1; ext ξ
  rw [nextMean_comp_perm, incCount_comp_perm, bellmanW_comp_perm σ r]

-- Section 6: Realized Trajectory on Independent Gaussian Streams and Simple Regret

abbrev StreamSpace := (Fin 3 × ℕ) → ℝ

def streamLaw (μ : Fin 3 → ℝ) : Measure StreamSpace :=
  Measure.infinitePi (fun p : Fin 3 × ℕ => gaussianReal (μ p.1) 1)

instance instIsProbabilityMeasureStreamLaw (μ : Fin 3 → ℝ) :
    IsProbabilityMeasure (streamLaw μ) := by
  unfold streamLaw; infer_instance

def sampleMean (ω : StreamSpace) (i : Fin 3) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, ω (i, k)) / (n : ℝ)

def initState (ω : StreamSpace) : (Fin 3 → ℝ) × Counts :=
  (fun i => ω (i, 0), fun _ => 1)

def bayesStep (r : ℕ) (ω : StreamSpace) (s : (Fin 3 → ℝ) × Counts) : (Fin 3 → ℝ) × Counts :=
  let a := optimalAction r s.1 s.2
  let N' := incCount s.2 a
  (fun i => sampleMean ω i (N' i : ℕ), N')

def runBayes (T : ℕ) (ω : StreamSpace) : ℕ → (Fin 3 → ℝ) × Counts
  | 0 => initState ω
  | k + 1 => bayesStep (T - 4 - k) ω (runBayes T ω k)

def finalState (T : ℕ) (ω : StreamSpace) : (Fin 3 → ℝ) × Counts :=
  runBayes T ω (T - 3)

def finalMeans (T : ℕ) (ω : StreamSpace) : Fin 3 → ℝ :=
  (finalState T ω).1

def finalCounts (T : ℕ) (ω : StreamSpace) : Counts :=
  (finalState T ω).2

def recommendedArm (T : ℕ) (ω : StreamSpace) : Fin 3 :=
  argmax3 (finalMeans T ω)

def simpleLoss (μ : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  max3 μ - μ j

def simpleRegret (μ : Fin 3 → ℝ) (T : ℕ) : ℝ :=
  ∫ ω, simpleLoss μ (recommendedArm T ω) ∂(streamLaw μ)

def expRate (μ : Fin 3 → ℝ) (T : ℕ) : EReal :=
  if simpleRegret μ T ≤ 0 then ⊤ else ((-(Real.log (simpleRegret μ T)) / (T : ℝ) : ℝ) : EReal)

lemma simpleLoss_nonneg (μ : Fin 3 → ℝ) (j : Fin 3) : 0 ≤ simpleLoss μ j :=
  sub_nonneg.mpr (le_max3 μ j)

lemma runBayes_sum_counts (T : ℕ) (ω : StreamSpace) :
    ∀ k : ℕ, ∑ i : Fin 3, ((runBayes T ω k).2 i : ℕ) = 3 + k
  | 0 => by simp [runBayes, initState]
  | k + 1 => by
      simp only [runBayes, bayesStep]
      set s := runBayes T ω k
      set a := optimalAction (T - 4 - k) s.1 s.2
      have hsum : ∑ i : Fin 3, ((incCount s.2 a i : ℕ+) : ℕ) =
          (∑ i : Fin 3, ((s.2 i : ℕ+) : ℕ)) + 1 := by
        have hstep : ∀ b : Fin 3, ∑ i : Fin 3, ((incCount s.2 b i : ℕ+) : ℕ) =
            (∑ i : Fin 3, ((s.2 i : ℕ+) : ℕ)) + 1 := fun b => by
          fin_cases b <;> simp [Fin.sum_univ_three, incCount, Function.update] <;> omega
        exact hstep a
      rw [hsum, runBayes_sum_counts T ω k]
      omega

lemma runBayes_mean_eq_sampleMean (T : ℕ) (ω : StreamSpace) :
    ∀ k (i : Fin 3), (runBayes T ω k).1 i = sampleMean ω i ((runBayes T ω k).2 i : ℕ)
  | 0, i => by simp [runBayes, initState, sampleMean]
  | k + 1, i => by rfl

lemma runBayes_counts_step_le (T : ℕ) (ω : StreamSpace) (k : ℕ) (i : Fin 3) :
    (runBayes T ω k).2 i ≤ (runBayes T ω (k + 1)).2 i := by
  simp only [runBayes, bayesStep]
  exact incCount_le _ _ i

lemma runBayes_counts_mono (T : ℕ) (ω : StreamSpace) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i : Fin 3) :
    (runBayes T ω k₁).2 i ≤ (runBayes T ω k₂).2 i := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (runBayes_counts_step_le T ω _ i)

lemma finalCounts_sum {T : ℕ} (hT : 3 ≤ T) (ω : StreamSpace) :
    ∑ i : Fin 3, (finalCounts T ω i : ℕ) = T := by
  unfold finalCounts finalState
  rw [runBayes_sum_counts]
  omega

lemma measurable_sampleMean (i : Fin 3) (n : ℕ) :
    Measurable (fun ω : StreamSpace => sampleMean ω i n) := by
  unfold sampleMean
  exact (Finset.measurable_sum _ fun k _ => measurable_pi_apply (i, k)).div_const _

def countsToNat (N : Counts) : Fin 3 → ℕ := fun i => (N i : ℕ)

def natToCounts (v : Fin 3 → ℕ) : Counts :=
  fun i => if h : 0 < v i then ⟨v i, h⟩ else 1

lemma natToCounts_countsToNat (N : Counts) : natToCounts (countsToNat N) = N := by
  ext i
  apply PNat.eq
  simp [natToCounts, countsToNat, (N i).pos]

lemma measurable_runBayes (T : ℕ) :
    ∀ k : ℕ,
      Measurable (fun ω : StreamSpace => (runBayes T ω k).1) ∧
      Measurable (fun ω : StreamSpace => countsToNat (runBayes T ω k).2)
  | 0 => by
      refine ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply (i, 0)), ?_⟩
      show Measurable (fun _ : StreamSpace => countsToNat (fun _ => 1))
      exact measurable_const
  | k + 1 => by
      obtain ⟨hm, hN⟩ := measurable_runBayes T k
      have hact : Measurable (fun ω : StreamSpace =>
          optimalAction (T - 4 - k) (runBayes T ω k).1 (runBayes T ω k).2) := by
        have hrew : (fun ω : StreamSpace =>
            optimalAction (T - 4 - k) (runBayes T ω k).1 (runBayes T ω k).2) =
            (fun p : (Fin 3 → ℝ) × (Fin 3 → ℕ) =>
              optimalAction (T - 4 - k) p.1 (natToCounts p.2)) ∘
            (fun ω => ((runBayes T ω k).1, countsToNat (runBayes T ω k).2)) := by
          ext ω; simp [natToCounts_countsToNat]
        rw [hrew]
        refine Measurable.comp ?_ (hm.prodMk hN)
        intro s hs
        have hdecomp : (fun p : (Fin 3 → ℝ) × (Fin 3 → ℕ) =>
            optimalAction (T - 4 - k) p.1 (natToCounts p.2)) ⁻¹' s =
            ⋃ v : Fin 3 → ℕ,
              ((fun m => optimalAction (T - 4 - k) m (natToCounts v)) ⁻¹' s) ×ˢ
              ({v} : Set (Fin 3 → ℕ)) := by
          ext ⟨m, v⟩; simp
        rw [hdecomp]
        refine MeasurableSet.iUnion fun v => ?_
        exact (measurable_optimalAction (T - 4 - k) (natToCounts v) hs).prod
          (MeasurableSet.singleton v)
      have hN' : Measurable (fun ω : StreamSpace => countsToNat (runBayes T ω (k + 1)).2) := by
        have hcomp : (fun ω : StreamSpace => countsToNat (runBayes T ω (k + 1)).2) =
            (fun p : (Fin 3 → ℕ) × Fin 3 => countsToNat (incCount (natToCounts p.1) p.2)) ∘
            (fun ω => (countsToNat (runBayes T ω k).2,
              optimalAction (T - 4 - k) (runBayes T ω k).1 (runBayes T ω k).2)) := by
          ext ω i
          simp [runBayes, bayesStep, natToCounts_countsToNat]
        rw [hcomp]
        exact (measurable_of_countable _).comp (hN.prodMk hact)
      have hm' : Measurable (fun ω : StreamSpace => (runBayes T ω (k + 1)).1) := by
        refine measurable_pi_lambda _ fun i => ?_
        have hcomp : (fun ω : StreamSpace => (runBayes T ω (k + 1)).1 i) =
            fun ω => sampleMean ω i (countsToNat (runBayes T ω (k + 1)).2 i) := rfl
        rw [hcomp]
        have hcoord : Measurable (fun ω : StreamSpace => countsToNat (runBayes T ω (k + 1)).2 i) :=
          (measurable_pi_apply i).comp hN'
        intro s hs
        have hdecomp : (fun ω : StreamSpace =>
            sampleMean ω i (countsToNat (runBayes T ω (k + 1)).2 i)) ⁻¹' s =
            ⋃ n : ℕ, ((fun ω => countsToNat (runBayes T ω (k + 1)).2 i) ⁻¹' {n}) ∩
              ((fun ω => sampleMean ω i n) ⁻¹' s) := by
          ext ω; simp
        rw [hdecomp]
        refine MeasurableSet.iUnion fun n => ?_
        exact (hcoord (MeasurableSet.singleton n)).inter (measurable_sampleMean i n hs)
      exact ⟨hm', hN'⟩

lemma measurable_recommendedArm (T : ℕ) :
    Measurable (recommendedArm T) := by
  unfold recommendedArm finalMeans finalState
  have hm := (measurable_runBayes T (T - 3)).1
  exact measurable_argmax3 (fun i => (measurable_pi_apply i).comp hm)

lemma integrable_simpleLoss_recommendedArm (μ : Fin 3 → ℝ) (T : ℕ) :
    Integrable (fun ω => simpleLoss μ (recommendedArm T ω)) (streamLaw μ) := by
  have hmeas : Measurable (fun ω => simpleLoss μ (recommendedArm T ω)) :=
    (measurable_of_countable (simpleLoss μ)).comp (measurable_recommendedArm T)
  have hbound : ∀ ω, ‖simpleLoss μ (recommendedArm T ω)‖ ≤
      |max3 μ| + (|μ 0| + |μ 1| + |μ 2|) := fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (simpleLoss_nonneg μ _)]
    unfold simpleLoss
    have h1 := le_abs_self (max3 μ)
    have h2 : ∀ j : Fin 3, -μ j ≤ |μ 0| + |μ 1| + |μ 2| := fun j => by
      fin_cases j <;> dsimp <;> linarith [neg_abs_le (μ 0), neg_abs_le (μ 1), neg_abs_le (μ 2),
        abs_nonneg (μ 0), abs_nonneg (μ 1), abs_nonneg (μ 2)]
    linarith [h2 (recommendedArm T ω)]
  exact Integrable.of_bound hmeas.aestronglyMeasurable _ (Filter.Eventually.of_forall hbound)

lemma simpleRegret_nonneg (μ : Fin 3 → ℝ) (T : ℕ) : 0 ≤ simpleRegret μ T :=
  integral_nonneg fun ω => simpleLoss_nonneg μ (recommendedArm T ω)

-- Section 7: Reduced 2D Coordinates and Lemma 4.1

def embed2 (θ : ℝ × ℝ) : Fin 3 → ℝ := ![0, θ.1, θ.2]

def F2 (θ : ℝ × ℝ) : ℝ := max 0 (max θ.1 θ.2)

def uDir : Fin 3 → ℝ × ℝ
  | 0 => (1, 1)
  | 1 => (1, 0)
  | 2 => (0, 1)

def shift2 (θ : ℝ × ℝ) (t : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (θ.1 + t * u.1, θ.2 + t * u.2)

def Wtilde (r : ℕ) (θ : ℝ × ℝ) (N : Counts) : ℝ :=
  bellmanW r (embed2 θ) N

def WtildeArm (r : ℕ) (a : Fin 3) (θ : ℝ × ℝ) (N : Counts) : ℝ :=
  bellmanWarm r a (embed2 θ) N

@[simp]
lemma embed2_zero (θ : ℝ × ℝ) : embed2 θ 0 = 0 := rfl

@[simp]
lemma embed2_one (θ : ℝ × ℝ) : embed2 θ 1 = θ.1 := rfl

@[simp]
lemma embed2_two (θ : ℝ × ℝ) : embed2 θ 2 = θ.2 := rfl

lemma max3_embed2 (θ : ℝ × ℝ) : max3 (embed2 θ) = F2 θ := rfl

lemma supDist_embed2 (θ θ' : ℝ × ℝ) :
    supDist (embed2 θ) (embed2 θ') = max |θ.1 - θ'.1| |θ.2 - θ'.2| := by
  unfold supDist max3
  simp only [embed2_zero, embed2_one, embed2_two, sub_self, abs_zero]
  exact max_eq_right (le_trans (abs_nonneg _) (le_max_left _ _))

lemma embed2_swap (θ : ℝ × ℝ) :
    embed2 (θ.2, θ.1) = embed2 θ ∘ Equiv.swap (1 : Fin 3) 2 := by
  ext i
  fin_cases i <;> simp [embed2, Equiv.swap_apply_def]

lemma Wtilde_swap (r : ℕ) (θ : ℝ × ℝ) (N : Counts) :
    Wtilde r (θ.2, θ.1) (N ∘ Equiv.swap (1 : Fin 3) 2) = Wtilde r θ N := by
  unfold Wtilde
  rw [embed2_swap, bellmanW_comp_perm]

lemma WtildeArm_swap_one (r : ℕ) (θ : ℝ × ℝ) (N : Counts) :
    WtildeArm r 1 (θ.2, θ.1) (N ∘ Equiv.swap (1 : Fin 3) 2) = WtildeArm r 2 θ N := by
  unfold WtildeArm
  rw [embed2_swap, bellmanWarm_comp_perm]
  simp

lemma bellmanW_eq_add_Wtilde (r : ℕ) (m : Fin 3 → ℝ) (N : Counts) :
    bellmanW r m N = m 0 + Wtilde r (m 1 - m 0, m 2 - m 0) N := by
  have hm : m = fun i => embed2 (m 1 - m 0, m 2 - m 0) i + m 0 := by
    ext i
    fin_cases i <;> simp [embed2]
  conv_lhs => rw [hm, bellmanW_add_const]
  unfold Wtilde
  ring

lemma bellmanWarm_eq_add_WtildeArm (r : ℕ) (a : Fin 3) (m : Fin 3 → ℝ) (N : Counts) :
    bellmanWarm r a m N = m 0 + WtildeArm r a (m 1 - m 0, m 2 - m 0) N := by
  have hm : m = fun i => embed2 (m 1 - m 0, m 2 - m 0) i + m 0 := by
    ext i
    fin_cases i <;> simp [embed2]
  conv_lhs => rw [hm, bellmanWarm_add_const]
  unfold WtildeArm
  ring

lemma Wtilde_zero (θ : ℝ × ℝ) (N : Counts) : Wtilde 0 θ N = F2 θ := rfl

lemma Wtilde_succ (r : ℕ) (θ : ℝ × ℝ) (N : Counts) :
    Wtilde (r + 1) θ N = max3 (fun a => WtildeArm r a θ N) := rfl

lemma Wtilde_lipschitz (r : ℕ) (θ θ' : ℝ × ℝ) (N : Counts) :
    |Wtilde r θ N - Wtilde r θ' N| ≤ max |θ.1 - θ'.1| |θ.2 - θ'.2| := by
  simpa [Wtilde, supDist_embed2] using bellmanW_lipschitz r (embed2 θ) (embed2 θ') N

lemma continuous_Wtilde (r : ℕ) (N : Counts) :
    Continuous (fun θ : ℝ × ℝ => Wtilde r θ N) := by
  unfold Wtilde
  refine (continuous_bellmanW r N).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_const
  · exact continuous_fst
  · exact continuous_snd

lemma integrable_Wtilde_line (r : ℕ) (θ : ℝ × ℝ) (a : Fin 3) (N : Counts) (v : ℝ≥0) :
    Integrable (fun x : ℝ => Wtilde r (shift2 θ x (uDir a)) N) (gaussianReal 0 v) := by
  have hcont : Continuous (fun x : ℝ => Wtilde r (shift2 θ x (uDir a)) N) :=
    (continuous_Wtilde r N).comp
      ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
        (continuous_const.add (continuous_id.mul continuous_const)))
  refine integrable_of_linear_bound hcont.aestronglyMeasurable (|Wtilde r θ N|) 1 (fun x => ?_)
  have hlip := Wtilde_lipschitz r (shift2 θ x (uDir a)) θ N
  have hstep : max |(shift2 θ x (uDir a)).1 - θ.1| |(shift2 θ x (uDir a)).2 - θ.2| ≤ |x| := by
    fin_cases a <;> simp [shift2, uDir]
  linarith [abs_sub_abs_le_abs_sub (Wtilde r (shift2 θ x (uDir a)) N) (Wtilde r θ N)]

lemma Wtilde_convex (r : ℕ) (N : Counts) :
    ConvexOn ℝ Set.univ (fun θ : ℝ × ℝ => Wtilde r θ N) := by
  refine ⟨convex_univ, fun θ _ θ' _ p q hp hq hpq => ?_⟩
  have hcomb : embed2 (p • θ + q • θ') = p • embed2 θ + q • embed2 θ' := by
    ext i
    fin_cases i <;> simp [embed2]
  dsimp only [Wtilde]
  rw [hcomb]
  exact (bellmanW_convex r N).2 (Set.mem_univ _) (Set.mem_univ _) hp hq hpq

lemma Wtilde_line_convex (r : ℕ) (θ₀ : ℝ × ℝ) (u : ℝ × ℝ) (N : Counts) :
    ConvexOn ℝ Set.univ (fun t : ℝ => Wtilde r (shift2 θ₀ t u) N) := by
  refine ⟨convex_univ, fun s _ t _ p q hp hq hpq => ?_⟩
  have hcomb : shift2 θ₀ (p * s + q * t) u = p • shift2 θ₀ s u + q • shift2 θ₀ t u := by
    ext <;> dsimp [shift2]
    · calc θ₀.1 + (p * s + q * t) * u.1 = (p + q) * θ₀.1 + (p * s + q * t) * u.1 := by
              rw [hpq, one_mul]
        _ = p * (θ₀.1 + s * u.1) + q * (θ₀.1 + t * u.1) := by ring
    · calc θ₀.2 + (p * s + q * t) * u.2 = (p + q) * θ₀.2 + (p * s + q * t) * u.2 := by
              rw [hpq, one_mul]
        _ = p * (θ₀.2 + s * u.2) + q * (θ₀.2 + t * u.2) := by ring
  simpa [smul_eq_mul, hcomb] using
    (Wtilde_convex r N).2 (Set.mem_univ (shift2 θ₀ s u)) (Set.mem_univ (shift2 θ₀ t u)) hp hq hpq

lemma Wtilde_line_lipschitz (r : ℕ) (θ₀ : ℝ × ℝ) (a : Fin 3) (N : Counts) (s t : ℝ) :
    |Wtilde r (shift2 θ₀ s (uDir a)) N - Wtilde r (shift2 θ₀ t (uDir a)) N| ≤ |s - t| := by
  have h := Wtilde_lipschitz r (shift2 θ₀ s (uDir a)) (shift2 θ₀ t (uDir a)) N
  have hstep : max |(shift2 θ₀ s (uDir a)).1 - (shift2 θ₀ t (uDir a)).1|
      |(shift2 θ₀ s (uDir a)).2 - (shift2 θ₀ t (uDir a)).2| = |s - t| := by
    fin_cases a <;> simp [shift2, uDir]
  linarith

lemma WtildeArm_eq (r : ℕ) (a : Fin 3) (θ : ℝ × ℝ) (N : Counts) :
    WtildeArm r a θ N =
      ∫ x, Wtilde r (shift2 θ x (uDir a)) (incCount N a) ∂(gaussianReal 0 (vStep (N a))) := by
  unfold WtildeArm
  rw [bellmanWarm_eq_integral]
  fin_cases a <;> dsimp
  · have hrew : (fun δ : ℝ => bellmanW r (nextMean (embed2 θ) 0 δ) (incCount N 0)) =
        fun δ => Wtilde r (shift2 θ (-δ) (uDir 0)) (incCount N 0) + δ := by
      ext δ
      have hm : nextMean (embed2 θ) 0 δ =
          fun i => embed2 (shift2 θ (-δ) (uDir 0)) i + δ := by
        ext i
        fin_cases i <;> simp [nextMean, embed2, shift2, uDir]
      rw [hm, bellmanW_add_const]
      rfl
    rw [hrew]
    have hcont_neg : Continuous (fun δ : ℝ => Wtilde r (shift2 θ (-δ) (uDir 0)) (incCount N 0)) :=
      (continuous_Wtilde r _).comp
        ((continuous_const.add (continuous_neg.mul continuous_const)).prodMk
          (continuous_const.add (continuous_neg.mul continuous_const)))
    have hint_neg : Integrable (fun δ : ℝ => Wtilde r (shift2 θ (-δ) (uDir 0)) (incCount N 0))
        (gaussianReal 0 (vStep (N 0))) := by
      refine integrable_of_linear_bound hcont_neg.aestronglyMeasurable
        (|Wtilde r θ (incCount N 0)|) 1 (fun δ => ?_)
      have hlip := Wtilde_line_lipschitz r θ 0 (incCount N 0) (-δ) 0
      simp only [shift2, uDir, add_zero, sub_zero, abs_neg, mul_one] at hlip
      have hsub := abs_sub_abs_le_abs_sub
        (Wtilde r (θ.1 + -δ, θ.2 + -δ) (incCount N 0)) (Wtilde r θ (incCount N 0))
      dsimp [shift2, uDir]
      simp only [mul_one]
      linarith
    rw [integral_add hint_neg (integrable_id_gaussianReal 0 (vStep (N 0))),
      integral_id_gaussianReal, add_zero]
    exact integral_gaussianReal_neg (vStep (N 0))
      (integrable_Wtilde_line r θ 0 (incCount N 0) (vStep (N 0))).aestronglyMeasurable
  · congr 1; ext δ
    have hm : nextMean (embed2 θ) 1 δ = embed2 (shift2 θ δ (uDir 1)) := by
      ext i; fin_cases i <;> simp [nextMean, embed2, shift2, uDir]
    rw [hm]; rfl
  · congr 1; ext δ
    have hm : nextMean (embed2 θ) 2 δ = embed2 (shift2 θ δ (uDir 2)) := by
      ext i; fin_cases i <;> simp [nextMean, embed2, shift2, uDir]
    rw [hm]; rfl

lemma F2_le_Wtilde (r : ℕ) (θ : ℝ × ℝ) (N : Counts) : F2 θ ≤ Wtilde r θ N :=
  max3_le_bellmanW r (embed2 θ) N

lemma Wtilde_le_F2_add_three (r : ℕ) (θ : ℝ × ℝ) (N : Counts) :
    Wtilde r θ N ≤ F2 θ + 3 :=
  bellmanW_le_max3_add_three r (embed2 θ) N

lemma Wtilde_not_affine_Y (r : ℕ) (θ₀ : ℝ × ℝ) (N : Counts) :
    ¬ ∃ c₁ c₀ : ℝ, ∀ t : ℝ, Wtilde r (shift2 θ₀ t (uDir 1)) N = c₁ * t + c₀ := by
  rintro ⟨c₁, c₀, haff⟩
  have hlo : ∀ t : ℝ, max 0 (max (θ₀.1 + t) θ₀.2) ≤ c₁ * t + c₀ := fun t => by
    rw [← haff t]
    simpa [F2, shift2, uDir] using F2_le_Wtilde r (shift2 θ₀ t (uDir 1)) N
  have hhi : ∀ t : ℝ, c₁ * t + c₀ ≤ max 0 (max (θ₀.1 + t) θ₀.2) + 3 := fun t => by
    rw [← haff t]
    simpa [F2, shift2, uDir] using Wtilde_le_F2_add_three r (shift2 θ₀ t (uDir 1)) N
  rcases lt_trichotomy c₁ 0 with hneg | rfl | hpos
  · set t := (c₀ - θ₀.1 + 1) / (1 - c₁)
    have hden : 0 < 1 - c₁ := by linarith
    have hmul : (1 - c₁) * t = c₀ - θ₀.1 + 1 := mul_div_cancel₀ _ (ne_of_gt hden)
    have h1 := le_trans (le_trans (le_max_left _ _) (le_max_right 0 _)) (hlo t)
    linarith
  · set t := c₀ - θ₀.1 + 1
    have h1 := le_trans (le_trans (le_max_left _ _) (le_max_right 0 _)) (hlo t)
    linarith
  · set t₁ := -θ₀.1
    set t₂ := -θ₀.1 - 4 / c₁
    have h1 : c₁ * t₁ + c₀ ≤ max 0 θ₀.2 + 3 := by
      have h := hhi t₁
      have hmax : max 0 (max (θ₀.1 + t₁) θ₀.2) = max 0 θ₀.2 := by
        simp [t₁]
      linarith
    have h2 : max 0 θ₀.2 ≤ c₁ * t₂ + c₀ := by
      have h := hlo t₂
      have h0 : (0 : ℝ) ≤ max 0 (max (θ₀.1 + t₂) θ₀.2) := le_max_left _ _
      have h2' : θ₀.2 ≤ max 0 (max (θ₀.1 + t₂) θ₀.2) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      exact le_trans (max_le h0 h2') h
    have hdiff : c₁ * t₂ = c₁ * t₁ - 4 := by
      dsimp [t₁, t₂]
      have hc : c₁ ≠ 0 := ne_of_gt hpos
      field_simp
    linarith

lemma Wtilde_not_affine_Z (r : ℕ) (θ₀ : ℝ × ℝ) (N : Counts) :
    ¬ ∃ c₁ c₀ : ℝ, ∀ t : ℝ, Wtilde r (shift2 θ₀ t (uDir 2)) N = c₁ * t + c₀ := by
  rintro ⟨c₁, c₀, haff⟩
  apply Wtilde_not_affine_Y r (θ₀.2, θ₀.1) (N ∘ Equiv.swap (1 : Fin 3) 2)
  refine ⟨c₁, c₀, fun t => ?_⟩
  have hsw := Wtilde_swap r (shift2 θ₀ t (uDir 2)) N
  simpa [shift2, uDir] using hsw.trans (haff t)

-- Section 8: Lemma 4.2 (Strict Gaussian Spreading for Convex Functions)

lemma affine_of_convex_midpoint_eq {h : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    {x₀ : ℝ} (hmid : ∀ y : ℝ, h (x₀ + y) + h (x₀ - y) = 2 * h x₀) :
    ∃ c₁ c₀ : ℝ, ∀ t : ℝ, h t = c₁ * t + c₀ := by
  let f : ℝ → ℝ := fun u => h (x₀ + u) - h x₀
  have hf_zero : f 0 = 0 := by simp [f]
  have hf_odd : ∀ u : ℝ, f (-u) = -f u := fun u => by
    have h1 := hmid u
    dsimp [f]
    rw [← sub_eq_add_neg]
    linarith
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun u _ v _ p q hp hq hpq => ?_⟩
    have harg : x₀ + (p * u + q * v) = p * (x₀ + u) + q * (x₀ + v) := by
      calc x₀ + (p * u + q * v) = (p + q) * x₀ + (p * u + q * v) := by rw [hpq, one_mul]
        _ = p * (x₀ + u) + q * (x₀ + v) := by ring
    have hc := hconv.2 (Set.mem_univ (x₀ + u)) (Set.mem_univ (x₀ + v)) hp hq hpq
    simp only [smul_eq_mul, f] at hc ⊢
    rw [harg]
    have hpx : p * h x₀ + q * h x₀ = h x₀ := by rw [← add_mul, hpq, one_mul]
    linarith
  set c : ℝ := f 1
  have hf_pos : ∀ u : ℝ, 0 < u → f u = c * u := fun u hu => by
    by_cases hu1 : u ≤ 1
    · have hle : f u ≤ c * u := by
        have h1 := hf_conv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
          (by linarith : 0 ≤ 1 - u) (le_of_lt hu) (by ring : (1 - u) + u = 1)
        simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hf_zero] at h1
        linarith
      have hge : c * u ≤ f u := by
        have h1 := hf_conv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
          (by linarith : 0 ≤ 1 - u) (le_of_lt hu) (by ring : (1 - u) + u = 1)
        simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, hf_zero, hf_odd] at h1
        linarith
      linarith
    · push_neg at hu1
      set lam : ℝ := u⁻¹
      have hlam_pos : 0 < lam := inv_pos.mpr hu
      have hlam_le : lam ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt hu1)
      have hge : c * u ≤ f u := by
        have h1 := hf_conv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ u)
          (by linarith : 0 ≤ 1 - lam) (le_of_lt hlam_pos) (by ring : (1 - lam) + lam = 1)
        simp only [smul_eq_mul, mul_zero, zero_add, hf_zero, lam, inv_mul_cancel₀ (ne_of_gt hu)] at h1
        have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hu)
        have hsimp : u⁻¹ * f u * u = f u := by field_simp [ne_of_gt hu]
        linarith
      have hle : f u ≤ c * u := by
        have h1 := hf_conv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-u))
          (by linarith : 0 ≤ 1 - lam) (le_of_lt hlam_pos) (by ring : (1 - lam) + lam = 1)
        simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, hf_zero, hf_odd, lam,
          inv_mul_cancel₀ (ne_of_gt hu)] at h1
        have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hu)
        have hsimp : -(u⁻¹ * f u) * u = -f u := by field_simp [ne_of_gt hu]
        linarith
      linarith
  have hf_all : ∀ u : ℝ, f u = c * u := fun u => by
    rcases lt_trichotomy u 0 with hneg | rfl | hpos
    · have h1 := hf_pos (-u) (neg_pos.mpr hneg)
      have h2 := hf_odd (-u)
      rw [neg_neg] at h2
      linarith
    · simp [hf_zero]
    · exact hf_pos u hpos
  refine ⟨c, h x₀ - c * x₀, fun t => ?_⟩
  have h1 := hf_all (t - x₀)
  dsimp [f] at h1
  have harg : x₀ + (t - x₀) = t := by ring
  rw [harg] at h1
  linarith

lemma continuous_of_lipschitz1 {h : ℝ → ℝ} (hlip : ∀ x y, |h x - h y| ≤ |x - y|) :
    Continuous h := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  exact lt_of_le_of_lt (hlip y x) hy

lemma convex_gaussian_spread_identity {h : ℝ → ℝ}
    (hlip : ∀ x y, |h x - h y| ≤ |x - y|)
    {v₁ v₂ : ℝ≥0} (hv : v₁ ≤ v₂) :
    ∫ z, h z ∂(gaussianReal 0 v₂) - ∫ x, h x ∂(gaussianReal 0 v₁) =
      ∫ x, (∫ y, ((h (x + y) + h (x - y)) / 2 - h x) ∂(gaussianReal 0 (v₂ - v₁)))
        ∂(gaussianReal 0 v₁) := by
  set dv : ℝ≥0 := v₂ - v₁
  have hvadd : v₁ + dv = v₂ := add_tsub_cancel_of_le hv
  have hcont : Continuous h := continuous_of_lipschitz1 hlip
  have hbound : ∀ z : ℝ, |h z| ≤ |h 0| + 1 * |z| := fun z => by
    have h1 := hlip z 0
    simp only [sub_zero] at h1
    linarith [abs_sub_abs_le_abs_sub (h z) (h 0)]
  have hint_v₁ : Integrable h (gaussianReal 0 v₁) :=
    integrable_of_linear_bound hcont.aestronglyMeasurable (|h 0|) 1 hbound
  have hconv_eq : ∫ z, h z ∂(gaussianReal 0 v₂) =
      ∫ x, (∫ y, h (x + y) ∂(gaussianReal 0 dv)) ∂(gaussianReal 0 v₁) := by
    rw [← hvadd]
    exact integral_gaussianReal_add v₁ dv hcont.measurable (|h 0|) 1 hbound
  have hinner_eq : ∀ x : ℝ,
      (∫ y, h (x + y) ∂(gaussianReal 0 dv)) - h x =
        ∫ y, ((h (x + y) + h (x - y)) / 2 - h x) ∂(gaussianReal 0 dv) := fun x => by
    have hint_plus : Integrable (fun y : ℝ => h (x + y)) (gaussianReal 0 dv) := by
      refine integrable_of_linear_bound
        (hcont.comp (continuous_const.add continuous_id)).aestronglyMeasurable (|h x|) 1 (fun y => ?_)
      have h1 := hlip (x + y) x
      simp only [add_sub_cancel_left] at h1
      linarith [abs_sub_abs_le_abs_sub (h (x + y)) (h x)]
    have hint_minus : Integrable (fun y : ℝ => h (x - y)) (gaussianReal 0 dv) := by
      refine integrable_of_linear_bound
        (hcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable (|h x|) 1 (fun y => ?_)
      have h1 := hlip (x - y) x
      simp only [sub_sub_cancel_left, abs_neg] at h1
      linarith [abs_sub_abs_le_abs_sub (h (x - y)) (h x)]
    have hneg_eq : ∫ y, h (x - y) ∂(gaussianReal 0 dv) = ∫ y, h (x + y) ∂(gaussianReal 0 dv) := by
      have hrew : (fun y : ℝ => h (x - y)) = fun y => h (x + -y) := by ext y; ring_nf
      rw [hrew]
      exact integral_gaussianReal_neg dv
        (hcont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    have hsub := integral_sub ((hint_plus.add hint_minus).div_const 2) (integrable_const (h x))
    simp only [Pi.add_apply] at hsub
    have hdiv : ∫ y, (h (x + y) + h (x - y)) / 2 ∂(gaussianReal 0 dv) =
        (∫ y, (h (x + y) + h (x - y)) ∂(gaussianReal 0 dv)) / 2 := integral_div 2 _
    have hadd := integral_add hint_plus hint_minus
    have hconst : ∫ _ : ℝ, h x ∂(gaussianReal 0 dv) = h x := by
      rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    change ∫ y, h (x + y) ∂(gaussianReal 0 dv) - h x =
      ∫ y, ((h (x + y) + h (x - y)) / 2 - h x) ∂(gaussianReal 0 dv)
    rw [hsub, hdiv, hadd, hneg_eq, hconst]
    ring
  have houter_int : Integrable (fun x : ℝ => ∫ y, h (x + y) ∂(gaussianReal 0 dv))
      (gaussianReal 0 v₁) := by
    have hmeas : Measurable (fun x : ℝ => ∫ y, h (x + y) ∂(gaussianReal 0 dv)) :=
      (StronglyMeasurable.integral_prod_right (ν := gaussianReal 0 dv)
        (f := fun x y => h (x + y))
        (hcont.comp continuous_add).measurable.stronglyMeasurable).measurable
    refine integrable_of_linear_bound hmeas.aestronglyMeasurable
      (|h 0| + ∫ y, |y| ∂(gaussianReal 0 dv)) 1 (fun x => ?_)
    have hint_plus : Integrable (fun y : ℝ => h (x + y)) (gaussianReal 0 dv) := by
      refine integrable_of_linear_bound
        (hcont.comp (continuous_const.add continuous_id)).aestronglyMeasurable (|h x|) 1 (fun y => ?_)
      have h1 := hlip (x + y) x
      simp only [add_sub_cancel_left] at h1
      linarith [abs_sub_abs_le_abs_sub (h (x + y)) (h x)]
    calc |∫ y, h (x + y) ∂(gaussianReal 0 dv)|
        ≤ ∫ y, |h (x + y)| ∂(gaussianReal 0 dv) := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y : ℝ => h (x + y))
      _ ≤ ∫ y, (|h 0| + |x| + |y|) ∂(gaussianReal 0 dv) := by
          refine integral_mono hint_plus.norm
            ((integrable_const (|h 0| + |x|)).add (integrable_abs_gaussianReal 0 dv)) (fun y => ?_)
          have h1 := hbound (x + y)
          have h2 : |x + y| ≤ |x| + |y| := abs_add_le x y
          linarith
      _ = (∫ _ : ℝ, (|h 0| + |x|) ∂(gaussianReal 0 dv)) + ∫ y, |y| ∂(gaussianReal 0 dv) :=
          integral_add (integrable_const (|h 0| + |x|)) (integrable_abs_gaussianReal 0 dv)
      _ = |h 0| + (∫ y, |y| ∂(gaussianReal 0 dv)) + 1 * |x| := by
          rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
          ring
  rw [hconv_eq, ← integral_sub houter_int hint_v₁]
  congr 1; ext x
  exact hinner_eq x

lemma convex_gaussian_spread_le {h : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ h)
    (hlip : ∀ x y, |h x - h y| ≤ |x - y|)
    {v₁ v₂ : ℝ≥0} (hv : v₁ ≤ v₂) :
    ∫ x, h x ∂(gaussianReal 0 v₁) ≤ ∫ x, h x ∂(gaussianReal 0 v₂) := by
  have hdiff := convex_gaussian_spread_identity hlip hv
  have hnonneg : 0 ≤ ∫ x, (∫ y, ((h (x + y) + h (x - y)) / 2 - h x)
      ∂(gaussianReal 0 (v₂ - v₁))) ∂(gaussianReal 0 v₁) := by
    refine integral_nonneg fun x => integral_nonneg fun y => ?_
    change (0 : ℝ) ≤ (h (x + y) + h (x - y)) / 2 - h x
    have hc := hconv.2 (Set.mem_univ (x + y)) (Set.mem_univ (x - y))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at hc
    have hmid : (1 / 2 : ℝ) * (x + y) + (1 / 2 : ℝ) * (x - y) = x := by ring
    rw [hmid] at hc
    linarith
  linarith

lemma convex_gaussian_spread_lt {h : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ h)
    (hlip : ∀ x y, |h x - h y| ≤ |x - y|)
    (hna : ¬ ∃ c₁ c₀ : ℝ, ∀ t : ℝ, h t = c₁ * t + c₀)
    {v₁ v₂ : ℝ≥0} (hv : v₁ < v₂) :
    ∫ x, h x ∂(gaussianReal 0 v₁) < ∫ x, h x ∂(gaussianReal 0 v₂) := by
  set dv : ℝ≥0 := v₂ - v₁
  have hdv_ne : dv ≠ 0 := ne_of_gt (tsub_pos_of_lt hv)
  have hcont : Continuous h := continuous_of_lipschitz1 hlip
  let g : ℝ → ℝ → ℝ := fun x y => (h (x + y) + h (x - y)) / 2 - h x
  have hg_nonneg : ∀ x y, 0 ≤ g x y := fun x y => by
    have hc := hconv.2 (Set.mem_univ (x + y)) (Set.mem_univ (x - y))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul, g] at hc ⊢
    have hmid : (1 / 2 : ℝ) * (x + y) + (1 / 2 : ℝ) * (x - y) = x := by ring
    rw [hmid] at hc
    linarith
  have hg_le_abs : ∀ x y, g x y ≤ |y| := fun x y => by
    have h1 := hlip (x + y) x
    have h2 := hlip (x - y) x
    simp only [add_sub_cancel_left, sub_sub_cancel_left, abs_neg] at h1 h2
    have h1' := (abs_le.mp h1).2
    have h2' := (abs_le.mp h2).2
    dsimp [g]
    linarith
  have hg_int_y : ∀ x, Integrable (g x) (gaussianReal 0 dv) := fun x => by
    have hcg : Continuous (g x) :=
      (((hcont.comp (continuous_const.add continuous_id)).add
        (hcont.comp (continuous_const.sub continuous_id))).div_const 2).sub continuous_const
    refine integrable_of_linear_bound hcg.aestronglyMeasurable 0 1 (fun y => ?_)
    rw [abs_of_nonneg (hg_nonneg x y), zero_add, one_mul]
    exact hg_le_abs x y
  let F : ℝ → ℝ := fun x => ∫ y, g x y ∂(gaussianReal 0 dv)
  have hF_pos : ∀ x : ℝ, 0 < F x := fun x => by
    have hex : ∃ y₀ : ℝ, 0 < g x y₀ := by
      by_contra hall
      push_neg at hall
      exact hna (affine_of_convex_midpoint_eq hconv (x₀ := x) fun y => by
        have hle := hall y
        have hge := hg_nonneg x y
        dsimp [g] at hle hge
        linarith)
    obtain ⟨y₀, hy₀⟩ := hex
    have hcg : Continuous (g x) :=
      (((hcont.comp (continuous_const.add continuous_id)).add
        (hcont.comp (continuous_const.sub continuous_id))).div_const 2).sub continuous_const
    have hopen : IsOpen (Function.support (g x)) := isOpen_ne_fun hcg continuous_const
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen y₀ (ne_of_gt hy₀)
    have hsub : Set.Ioo (y₀ - δ) (y₀ + δ) ⊆ Function.support (g x) := fun y hy => by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hvol_pos : (0 : ℝ≥0∞) < volume (Set.Ioo (y₀ - δ) (y₀ + δ)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hgauss_pos : (0 : ℝ≥0∞) < gaussianReal 0 dv (Function.support (g x)) := by
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      by_contra hzero
      push_neg at hzero
      have h0 : gaussianReal 0 dv (Set.Ioo (y₀ - δ) (y₀ + δ)) = 0 := nonpos_iff_eq_zero.mp hzero
      have hv0 := (gaussianReal_absolutelyContinuous' 0 hdv_ne) h0
      exact (ne_of_gt hvol_pos) hv0
    exact (MeasureTheory.integral_pos_iff_support_of_nonneg (hg_nonneg x) (hg_int_y x)).mpr
      hgauss_pos
  have hF_int : Integrable F (gaussianReal 0 v₁) := by
    have hmeas : Measurable F := by
      refine (StronglyMeasurable.integral_prod_right (ν := gaussianReal 0 dv) (f := g) ?_).measurable
      have hc : Continuous (Function.uncurry g) :=
        (((hcont.comp continuous_add).add (hcont.comp continuous_sub)).div_const 2).sub
          (hcont.comp continuous_fst)
      exact hc.measurable.stronglyMeasurable
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (∫ y, |y| ∂(gaussianReal 0 dv)) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt (hF_pos x))]
    exact integral_mono (hg_int_y x) (integrable_abs_gaussianReal 0 dv) (hg_le_abs x)
  have hsupp : Function.support F = Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact ne_of_gt (hF_pos x)
  have hF_nonneg : (0 : ℝ → ℝ) ≤ F := fun x => le_of_lt (hF_pos x)
  have hint_pos : 0 < ∫ x, F x ∂(gaussianReal 0 v₁) := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hF_nonneg hF_int, hsupp, measure_univ]
    exact zero_lt_one
  have hdiff := convex_gaussian_spread_identity hlip (le_of_lt hv)
  linarith

-- Section 9: Lemma 4.3 (Coordinatewise Monotonicity in Pull Counts)

lemma Wtilde_mono_counts :
    ∀ (r : ℕ) (θ : ℝ × ℝ) {N N' : Counts},
      (∀ i, N i ≤ N' i) → Wtilde r θ N' ≤ Wtilde r θ N
  | 0, _, _, _, _ => le_rfl
  | r + 1, θ, N, N', hNN' => by
      rw [Wtilde_succ, Wtilde_succ]
      refine max3_mono fun a => ?_
      rw [WtildeArm_eq, WtildeArm_eq]
      have hinc : ∀ i, incCount N a i ≤ incCount N' a i := fun i => by
        by_cases h : i = a
        · subst h
          simp only [incCount_same]
          change (N i : ℕ) + 1 ≤ (N' i : ℕ) + 1
          have := hNN' i
          change (N i : ℕ) ≤ (N' i : ℕ) at this
          omega
        · simp only [incCount_ne _ h]; exact hNN' i
      calc ∫ x, Wtilde r (shift2 θ x (uDir a)) (incCount N' a) ∂(gaussianReal 0 (vStep (N' a)))
          ≤ ∫ x, Wtilde r (shift2 θ x (uDir a)) (incCount N' a) ∂(gaussianReal 0 (vStep (N a))) :=
            convex_gaussian_spread_le (Wtilde_line_convex r θ (uDir a) (incCount N' a))
              (Wtilde_line_lipschitz r θ a (incCount N' a)) (vStep_antitone (hNN' a))
        _ ≤ ∫ x, Wtilde r (shift2 θ x (uDir a)) (incCount N a) ∂(gaussianReal 0 (vStep (N a))) :=
            integral_mono (integrable_Wtilde_line r θ a (incCount N' a) (vStep (N a)))
              (integrable_Wtilde_line r θ a (incCount N a) (vStep (N a)))
              (fun x => Wtilde_mono_counts r (shift2 θ x (uDir a)) hinc)

-- Section 10: Lemma 4.4 (Variance-Shift Lemma) and Corollary 4.5

def vDiff (n : ℕ+) (k : ℕ) : ℝ≥0 :=
  ⟨(vStep n : ℝ) - (vStep (addNat n k) : ℝ), by
    have hle : n ≤ addNat n k := by change (n : ℕ) ≤ (n : ℕ) + k; omega
    have h := vStep_antitone hle
    change (vStep (addNat n k) : ℝ) ≤ (vStep n : ℝ) at h
    linarith⟩

@[simp]
lemma vDiff_coe (n : ℕ+) (k : ℕ) :
    (vDiff n k : ℝ) = (vStep n : ℝ) - (vStep (addNat n k) : ℝ) := rfl

@[simp]
lemma vDiff_zero (n : ℕ+) : vDiff n 0 = 0 := by
  apply NNReal.eq
  simp [vDiff]

lemma vDiff_mono (n : ℕ+) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : vDiff n k₁ ≤ vDiff n k₂ := by
  change (vDiff n k₁ : ℝ) ≤ (vDiff n k₂ : ℝ)
  have hle : addNat n k₁ ≤ addNat n k₂ := by change (n : ℕ) + k₁ ≤ (n : ℕ) + k₂; omega
  have h := vStep_antitone hle
  change (vStep (addNat n k₂) : ℝ) ≤ (vStep (addNat n k₁) : ℝ) at h
  simp only [vDiff_coe]
  linarith

lemma vStep_add_vDiff (n : ℕ+) (k : ℕ) : vStep (addNat n k) + vDiff n k = vStep n := by
  apply NNReal.eq
  simp only [NNReal.coe_add, vDiff_coe]
  ring

lemma vStep_add_vDiff_succ (n : ℕ+) (k : ℕ) :
    vStep n + vDiff (n + 1) k = vDiff n (k + 1) + vStep (n + 1) := by
  apply NNReal.eq
  simp only [NNReal.coe_add, vDiff_coe, addNat_add_one]
  ring

lemma incCount_comm (N : Counts) (a b : Fin 3) :
    incCount (incCount N a) b = incCount (incCount N b) a := by
  ext i
  by_cases hab : a = b
  · subst hab; rfl
  · by_cases hia : i = a
    · subst hia
      simp [incCount_ne _ hab, incCount_same]
    · by_cases hib : i = b
      · subst hib
        simp [incCount_same, incCount_ne _ (Ne.symm hab)]
      · simp [incCount_ne _ hia, incCount_ne _ hib]

lemma variance_shift_Y :
    ∀ (k : ℕ) (θ : ℝ × ℝ) (N : Counts),
      Wtilde k θ N ≤
        ∫ R, Wtilde k (shift2 θ R (uDir 1)) (incCount N 1) ∂(gaussianReal 0 (vDiff (N 1) k))
  | 0, θ, N => by
      simp [vDiff_zero, shift2, uDir, Wtilde_zero]
  | k + 1, θ, N => by
      have harm : ∀ a : Fin 3,
          WtildeArm k a θ N ≤
            ∫ R, WtildeArm k a (shift2 θ R (uDir 1)) (incCount N 1)
              ∂(gaussianReal 0 (vDiff (N 1) (k + 1))) := fun a => by
        by_cases ha1 : a = 1
        · subst ha1
          rw [WtildeArm_eq]
          have hstep1 : ∀ x : ℝ,
              Wtilde k (shift2 θ x (uDir 1)) (incCount N 1) ≤
                ∫ R', Wtilde k (shift2 θ (x + R') (uDir 1)) (incCount (incCount N 1) 1)
                  ∂(gaussianReal 0 (vDiff (N 1 + 1) k)) := fun x => by
            have ih := variance_shift_Y k (shift2 θ x (uDir 1)) (incCount N 1)
            simp only [incCount_same] at ih
            have hsh : ∀ R', shift2 (shift2 θ x (uDir 1)) R' (uDir 1) =
                shift2 θ (x + R') (uDir 1) := fun R' => by
              ext <;> simp [shift2, uDir, add_assoc]
            simpa [hsh] using ih
          have hf_cont : Continuous (fun z : ℝ =>
              Wtilde k (shift2 θ z (uDir 1)) (incCount (incCount N 1) 1)) :=
            (continuous_Wtilde k _).comp
              ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
                (continuous_const.add (continuous_id.mul continuous_const)))
          have hf_bound : ∀ z : ℝ,
              |Wtilde k (shift2 θ z (uDir 1)) (incCount (incCount N 1) 1)| ≤
                |Wtilde k θ (incCount (incCount N 1) 1)| + 1 * |z| := fun z => by
            have hlip := Wtilde_line_lipschitz k θ 1 (incCount (incCount N 1) 1) z 0
            simp only [shift2, uDir, add_zero, sub_zero, mul_one, mul_zero] at hlip
            have hsub := abs_sub_abs_le_abs_sub
              (Wtilde k (θ.1 + z, θ.2) (incCount (incCount N 1) 1))
              (Wtilde k θ (incCount (incCount N 1) 1))
            dsimp [shift2, uDir]
            simp only [mul_one, mul_zero, add_zero]
            linarith
          have hprod_int : Integrable (fun p : ℝ × ℝ =>
              Wtilde k (shift2 θ (p.1 + p.2) (uDir 1)) (incCount (incCount N 1) 1))
              ((gaussianReal 0 (vStep (N 1))).prod (gaussianReal 0 (vDiff (N 1 + 1) k))) := by
            refine integrable_prod_of_linear_bound
              (hf_cont.comp continuous_add).aestronglyMeasurable
              (|Wtilde k θ (incCount (incCount N 1) 1)|) 1 1 (fun p => ?_)
            have h1 := hf_bound (p.1 + p.2)
            have h2 : |p.1 + p.2| ≤ |p.1| + |p.2| := abs_add_le p.1 p.2
            linarith
          have hinner_int : Integrable (fun x : ℝ =>
              ∫ R', Wtilde k (shift2 θ (x + R') (uDir 1)) (incCount (incCount N 1) 1)
                ∂(gaussianReal 0 (vDiff (N 1 + 1) k))) (gaussianReal 0 (vStep (N 1))) :=
            hprod_int.integral_prod_left
          calc ∫ x, Wtilde k (shift2 θ x (uDir 1)) (incCount N 1) ∂(gaussianReal 0 (vStep (N 1)))
              ≤ ∫ x, (∫ R', Wtilde k (shift2 θ (x + R') (uDir 1)) (incCount (incCount N 1) 1)
                  ∂(gaussianReal 0 (vDiff (N 1 + 1) k))) ∂(gaussianReal 0 (vStep (N 1))) :=
                integral_mono (integrable_Wtilde_line k θ 1 (incCount N 1) (vStep (N 1)))
                  hinner_int hstep1
            _ = ∫ z, Wtilde k (shift2 θ z (uDir 1)) (incCount (incCount N 1) 1)
                  ∂(gaussianReal 0 (vStep (N 1) + vDiff (N 1 + 1) k)) :=
                (integral_gaussianReal_add (vStep (N 1)) (vDiff (N 1 + 1) k)
                  hf_cont.measurable _ 1 hf_bound).symm
            _ = ∫ z, Wtilde k (shift2 θ z (uDir 1)) (incCount (incCount N 1) 1)
                  ∂(gaussianReal 0 (vDiff (N 1) (k + 1) + vStep (N 1 + 1))) := by
                rw [vStep_add_vDiff_succ]
            _ = ∫ R, (∫ y, Wtilde k (shift2 θ (R + y) (uDir 1)) (incCount (incCount N 1) 1)
                  ∂(gaussianReal 0 (vStep (N 1 + 1)))) ∂(gaussianReal 0 (vDiff (N 1) (k + 1))) :=
                integral_gaussianReal_add (vDiff (N 1) (k + 1)) (vStep (N 1 + 1))
                  hf_cont.measurable _ 1 hf_bound
            _ = ∫ R, WtildeArm k 1 (shift2 θ R (uDir 1)) (incCount N 1)
                  ∂(gaussianReal 0 (vDiff (N 1) (k + 1))) := by
                congr 1; ext R
                rw [WtildeArm_eq, incCount_same]
                congr 1; ext y
                have hsh : shift2 (shift2 θ R (uDir 1)) y (uDir 1) =
                    shift2 θ (R + y) (uDir 1) := by
                  ext <;> simp [shift2, uDir, add_assoc]
                rw [hsh]
        · have hNa : incCount N 1 a = N a := incCount_ne N ha1
          have hN1 : incCount N a 1 = N 1 := incCount_ne N (Ne.symm ha1)
          rw [WtildeArm_eq]
          have hstep1 : ∀ x : ℝ,
              Wtilde k (shift2 θ x (uDir a)) (incCount N a) ≤
                ∫ R, Wtilde k (shift2 (shift2 θ x (uDir a)) R (uDir 1))
                    (incCount (incCount N a) 1)
                  ∂(gaussianReal 0 (vDiff (N 1) (k + 1))) := fun x => by
            have ih := variance_shift_Y k (shift2 θ x (uDir a)) (incCount N a)
            rw [hN1] at ih
            exact le_trans ih (convex_gaussian_spread_le
              (Wtilde_line_convex k (shift2 θ x (uDir a)) (uDir 1) (incCount (incCount N a) 1))
              (Wtilde_line_lipschitz k (shift2 θ x (uDir a)) 1 (incCount (incCount N a) 1))
              (vDiff_mono (N 1) (Nat.le_succ k)))
          have hpair_cont : Continuous (fun p : ℝ × ℝ =>
              Wtilde k (shift2 (shift2 θ p.1 (uDir a)) p.2 (uDir 1))
                (incCount (incCount N a) 1)) := by
            refine (continuous_Wtilde k _).comp ?_
            exact ((continuous_const.add (continuous_fst.mul continuous_const)).add
              (continuous_snd.mul continuous_const)).prodMk
              ((continuous_const.add (continuous_fst.mul continuous_const)).add
                (continuous_snd.mul continuous_const))
          have hpair_int : Integrable (fun p : ℝ × ℝ =>
              Wtilde k (shift2 (shift2 θ p.1 (uDir a)) p.2 (uDir 1))
                (incCount (incCount N a) 1))
              ((gaussianReal 0 (vStep (N a))).prod (gaussianReal 0 (vDiff (N 1) (k + 1)))) := by
            refine integrable_prod_of_linear_bound hpair_cont.aestronglyMeasurable
              (|Wtilde k θ (incCount (incCount N a) 1)|) 1 1 (fun p => ?_)
            have h1 := Wtilde_line_lipschitz k (shift2 θ p.1 (uDir a)) 1
              (incCount (incCount N a) 1) p.2 0
            have h2 := Wtilde_line_lipschitz k θ a (incCount (incCount N a) 1) p.1 0
            simp only [shift2, uDir, zero_mul, add_zero, sub_zero] at h1 h2
            have h3 := abs_sub_abs_le_abs_sub
              (Wtilde k (shift2 (shift2 θ p.1 (uDir a)) p.2 (uDir 1)) (incCount (incCount N a) 1))
              (Wtilde k (shift2 θ p.1 (uDir a)) (incCount (incCount N a) 1))
            have h4 := abs_sub_abs_le_abs_sub
              (Wtilde k (shift2 θ p.1 (uDir a)) (incCount (incCount N a) 1))
              (Wtilde k θ (incCount (incCount N a) 1))
            dsimp [shift2, uDir] at h3 h4 ⊢
            linarith
          calc ∫ x, Wtilde k (shift2 θ x (uDir a)) (incCount N a) ∂(gaussianReal 0 (vStep (N a)))
              ≤ ∫ x, (∫ R, Wtilde k (shift2 (shift2 θ x (uDir a)) R (uDir 1))
                    (incCount (incCount N a) 1)
                  ∂(gaussianReal 0 (vDiff (N 1) (k + 1)))) ∂(gaussianReal 0 (vStep (N a))) :=
                integral_mono (integrable_Wtilde_line k θ a (incCount N a) (vStep (N a)))
                  hpair_int.integral_prod_left hstep1
            _ = ∫ p, Wtilde k (shift2 (shift2 θ p.1 (uDir a)) p.2 (uDir 1))
                  (incCount (incCount N a) 1)
                ∂((gaussianReal 0 (vStep (N a))).prod (gaussianReal 0 (vDiff (N 1) (k + 1)))) :=
                (integral_prod _ hpair_int).symm
            _ = ∫ R, (∫ x, Wtilde k (shift2 (shift2 θ x (uDir a)) R (uDir 1))
                    (incCount (incCount N a) 1)
                  ∂(gaussianReal 0 (vStep (N a)))) ∂(gaussianReal 0 (vDiff (N 1) (k + 1))) :=
                integral_prod_symm _ hpair_int
            _ = ∫ R, WtildeArm k a (shift2 θ R (uDir 1)) (incCount N 1)
                  ∂(gaussianReal 0 (vDiff (N 1) (k + 1))) := by
                congr 1; ext R
                rw [WtildeArm_eq, hNa, incCount_comm N 1 a]
                congr 1; ext x
                have hsh : shift2 (shift2 θ x (uDir a)) R (uDir 1) =
                    shift2 (shift2 θ R (uDir 1)) x (uDir a) := by
                  ext <;> dsimp [shift2] <;> ring
                rw [hsh]
      have hW_int : Integrable (fun R : ℝ => Wtilde (k + 1) (shift2 θ R (uDir 1)) (incCount N 1))
          (gaussianReal 0 (vDiff (N 1) (k + 1))) :=
        integrable_Wtilde_line (k + 1) θ 1 (incCount N 1) (vDiff (N 1) (k + 1))
      have harm_int : ∀ a : Fin 3,
          Integrable (fun R : ℝ => WtildeArm k a (shift2 θ R (uDir 1)) (incCount N 1))
            (gaussianReal 0 (vDiff (N 1) (k + 1))) := fun a => by
        have hcont : Continuous (fun R : ℝ =>
            WtildeArm k a (shift2 θ R (uDir 1)) (incCount N 1)) := by
          unfold WtildeArm
          refine (continuous_bellmanWarm k a (incCount N 1)).comp (continuous_pi fun i => ?_)
          fin_cases i <;> dsimp [embed2, shift2, uDir] <;> fun_prop
        refine integrable_of_linear_bound hcont.aestronglyMeasurable
          (|WtildeArm k a θ (incCount N 1)|) 1 (fun R => ?_)
        have hlip := bellmanWarm_lipschitz k a (embed2 (shift2 θ R (uDir 1))) (embed2 θ)
          (incCount N 1)
        rw [supDist_embed2] at hlip
        simp only [shift2, uDir, mul_one, mul_zero, add_zero, add_sub_cancel_left, sub_self,
          abs_zero, max_eq_left (abs_nonneg R)] at hlip
        have hsub := abs_sub_abs_le_abs_sub
          (bellmanWarm k a (embed2 (θ.1 + R, θ.2)) (incCount N 1))
          (bellmanWarm k a (embed2 θ) (incCount N 1))
        dsimp [WtildeArm, shift2, uDir]
        simp only [mul_one, mul_zero, add_zero]
        linarith
      rw [Wtilde_succ]
      refine max3_le fun a => le_trans (harm a) ?_
      refine integral_mono (harm_int a) hW_int (fun R => ?_)
      rw [Wtilde_succ]
      exact le_max3 (fun b => WtildeArm k b (shift2 θ R (uDir 1)) (incCount N 1)) a

lemma variance_shift_Z (k : ℕ) (θ : ℝ × ℝ) (N : Counts) :
    Wtilde k θ N ≤
      ∫ R, Wtilde k (shift2 θ R (uDir 2)) (incCount N 2) ∂(gaussianReal 0 (vDiff (N 2) k)) := by
  have h := variance_shift_Y k (θ.2, θ.1) (N ∘ Equiv.swap (1 : Fin 3) 2)
  rw [Wtilde_swap] at h
  have hN1 : (N ∘ Equiv.swap (1 : Fin 3) 2) 1 = N 2 := by simp
  rw [hN1] at h
  refine le_trans h (le_of_eq ?_)
  congr 1; ext R
  have hinc : incCount (N ∘ Equiv.swap (1 : Fin 3) 2) 1 =
      (incCount N 2) ∘ Equiv.swap (1 : Fin 3) 2 := by
    simpa using incCount_comp_perm N (Equiv.swap (1 : Fin 3) 2) 1
  rw [hinc]
  have harg : shift2 (θ.2, θ.1) R (uDir 1) =
      ((shift2 θ R (uDir 2)).2, (shift2 θ R (uDir 2)).1) := by
    ext <;> simp [shift2, uDir]
  rw [harg, Wtilde_swap]

-- Corollary 4.5: Endpoint Variance Lower Bound

lemma endpoint_variance_lower_Y (r : ℕ) (θ₀ : ℝ × ℝ) (N : Counts) :
    ∫ x, Wtilde r (shift2 θ₀ x (uDir 1)) N ∂(gaussianReal 0 (vStep (addNat (N 1) r))) ≤
      WtildeArm r 1 θ₀ N := by
  have hf_cont : Continuous (fun z : ℝ => Wtilde r (shift2 θ₀ z (uDir 1)) (incCount N 1)) :=
    (continuous_Wtilde r _).comp
      ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
        (continuous_const.add (continuous_id.mul continuous_const)))
  have hf_bound : ∀ z : ℝ,
      |Wtilde r (shift2 θ₀ z (uDir 1)) (incCount N 1)| ≤
        |Wtilde r θ₀ (incCount N 1)| + 1 * |z| := fun z => by
    have hlip := Wtilde_line_lipschitz r θ₀ 1 (incCount N 1) z 0
    simp only [shift2, uDir, add_zero, sub_zero, mul_one, mul_zero] at hlip
    have hsub := abs_sub_abs_le_abs_sub
      (Wtilde r (θ₀.1 + z, θ₀.2) (incCount N 1)) (Wtilde r θ₀ (incCount N 1))
    dsimp [shift2, uDir]
    simp only [mul_one, mul_zero, add_zero]
    linarith
  have hprod_int : Integrable (fun p : ℝ × ℝ =>
      Wtilde r (shift2 θ₀ (p.1 + p.2) (uDir 1)) (incCount N 1))
      ((gaussianReal 0 (vStep (addNat (N 1) r))).prod (gaussianReal 0 (vDiff (N 1) r))) := by
    refine integrable_prod_of_linear_bound (hf_cont.comp continuous_add).aestronglyMeasurable
      (|Wtilde r θ₀ (incCount N 1)|) 1 1 (fun p => ?_)
    have h1 := hf_bound (p.1 + p.2)
    have h2 : |p.1 + p.2| ≤ |p.1| + |p.2| := abs_add_le p.1 p.2
    linarith
  have hstep : ∀ x : ℝ,
      Wtilde r (shift2 θ₀ x (uDir 1)) N ≤
        ∫ R, Wtilde r (shift2 θ₀ (x + R) (uDir 1)) (incCount N 1)
          ∂(gaussianReal 0 (vDiff (N 1) r)) := fun x => by
    have h := variance_shift_Y r (shift2 θ₀ x (uDir 1)) N
    have hsh : ∀ R, shift2 (shift2 θ₀ x (uDir 1)) R (uDir 1) = shift2 θ₀ (x + R) (uDir 1) :=
      fun R => by ext <;> simp [shift2, uDir, add_assoc]
    simpa [hsh] using h
  calc ∫ x, Wtilde r (shift2 θ₀ x (uDir 1)) N ∂(gaussianReal 0 (vStep (addNat (N 1) r)))
      ≤ ∫ x, (∫ R, Wtilde r (shift2 θ₀ (x + R) (uDir 1)) (incCount N 1)
            ∂(gaussianReal 0 (vDiff (N 1) r))) ∂(gaussianReal 0 (vStep (addNat (N 1) r))) :=
        integral_mono (integrable_Wtilde_line r θ₀ 1 N (vStep (addNat (N 1) r)))
          hprod_int.integral_prod_left hstep
    _ = ∫ z, Wtilde r (shift2 θ₀ z (uDir 1)) (incCount N 1)
          ∂(gaussianReal 0 (vStep (addNat (N 1) r) + vDiff (N 1) r)) :=
        (integral_gaussianReal_add (vStep (addNat (N 1) r)) (vDiff (N 1) r)
          hf_cont.measurable _ 1 hf_bound).symm
    _ = WtildeArm r 1 θ₀ N := by
        rw [vStep_add_vDiff, WtildeArm_eq]

lemma endpoint_variance_lower_Z (r : ℕ) (θ₀ : ℝ × ℝ) (N : Counts) :
    ∫ x, Wtilde r (shift2 θ₀ x (uDir 2)) N ∂(gaussianReal 0 (vStep (addNat (N 2) r))) ≤
      WtildeArm r 2 θ₀ N := by
  have h := endpoint_variance_lower_Y r (θ₀.2, θ₀.1) (N ∘ Equiv.swap (1 : Fin 3) 2)
  rw [WtildeArm_swap_one] at h
  have hN1 : (N ∘ Equiv.swap (1 : Fin 3) 2) 1 = N 2 := by simp
  rw [hN1] at h
  refine le_trans (le_of_eq ?_) h
  congr 1; ext x
  have harg : shift2 (θ₀.2, θ₀.1) x (uDir 1) =
      ((shift2 θ₀ x (uDir 2)).2, (shift2 θ₀ x (uDir 2)).1) := by
    ext <;> simp [shift2, uDir]
  rw [harg, Wtilde_swap]

-- Section 11: Theorem 4.6 (Universal Count-Cap Theorem)

lemma universal_count_cap_zero (r : ℕ) (m : Fin 3 → ℝ) (N : Counts)
    (hcap :
      Real.sqrt (((N 1 : ℝ) + r) * ((N 1 : ℝ) + r + 1)) +
      Real.sqrt (((N 2 : ℝ) + r) * ((N 2 : ℝ) + r + 1)) <
      Real.sqrt ((N 0 : ℝ) * ((N 0 : ℝ) + 1))) :
    bellmanWarm r 0 m N < max (bellmanWarm r 1 m N) (bellmanWarm r 2 m N) := by
  rw [bellmanWarm_eq_add_WtildeArm r 0, bellmanWarm_eq_add_WtildeArm r 1,
    bellmanWarm_eq_add_WtildeArm r 2, ← add_max]
  apply add_lt_add_left
  set θ₀ : ℝ × ℝ := (m 1 - m 0, m 2 - m 0)
  set A : ℝ := Real.sqrt ((N 0 : ℝ) * ((N 0 : ℝ) + 1))
  set B : ℝ := Real.sqrt (((N 1 : ℝ) + r) * ((N 1 : ℝ) + r + 1))
  set C : ℝ := Real.sqrt (((N 2 : ℝ) + r) * ((N 2 : ℝ) + r + 1))
  have hN0 : (0 : ℝ) < (N 0 : ℝ) := Nat.cast_pos.mpr (N 0).pos
  have hN1 : (0 : ℝ) < (N 1 : ℝ) := Nat.cast_pos.mpr (N 1).pos
  have hN2 : (0 : ℝ) < (N 2 : ℝ) := Nat.cast_pos.mpr (N 2).pos
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity)
  have hBC_pos : 0 < B + C := by linarith
  have hvX_eq : (vStep (N 0) : ℝ) = (A⁻¹) ^ 2 := by
    simp only [vStep_coe, A]
    rw [inv_pow, Real.sq_sqrt (by positivity), one_div]
  have hvY_eq : (vStep (addNat (N 1) r) : ℝ) = (B⁻¹) ^ 2 := by
    simp only [vStep_coe, addNat_coe, Nat.cast_add, B]
    rw [inv_pow, Real.sq_sqrt (by positivity), one_div]
  have hvZ_eq : (vStep (addNat (N 2) r) : ℝ) = (C⁻¹) ^ 2 := by
    simp only [vStep_coe, addNat_coe, Nat.cast_add, C]
    rw [inv_pow, Real.sq_sqrt (by positivity), one_div]
  set p : ℝ := B / (B + C)
  have hp_pos : 0 < p := div_pos hB_pos hBC_pos
  have h1p_pos : 0 < 1 - p := by
    have : 1 - p = C / (B + C) := by dsimp [p]; field_simp [ne_of_gt hBC_pos]; ring
    rw [this]; exact div_pos hC_pos hBC_pos
  set σ₁ : ℝ := (B + C) / (A * B)
  set σ₂ : ℝ := (B + C) / (A * C)
  have hσ₁_pos : 0 < σ₁ := div_pos hBC_pos (mul_pos hA_pos hB_pos)
  have hσ₂_pos : 0 < σ₂ := div_pos hBC_pos (mul_pos hA_pos hC_pos)
  have hσ₁_lt : σ₁ < B⁻¹ := by
    dsimp [σ₁]
    rw [div_lt_iff₀ (mul_pos hA_pos hB_pos)]
    have : B⁻¹ * (A * B) = A := by field_simp [ne_of_gt hB_pos]
    linarith
  have hσ₂_lt : σ₂ < C⁻¹ := by
    dsimp [σ₂]
    rw [div_lt_iff₀ (mul_pos hA_pos hC_pos)]
    have : C⁻¹ * (A * C) = A := by field_simp [ne_of_gt hC_pos]
    linarith
  set v₁ : ℝ≥0 := ⟨σ₁ ^ 2, sq_nonneg σ₁⟩
  set v₂ : ℝ≥0 := ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  have hv₁_lt : v₁ < vStep (addNat (N 1) r) := by
    change σ₁ ^ 2 < (vStep (addNat (N 1) r) : ℝ)
    rw [hvY_eq]
    exact pow_lt_pow_left₀ hσ₁_lt (le_of_lt hσ₁_pos) (by norm_num)
  have hv₂_lt : v₂ < vStep (addNat (N 2) r) := by
    change σ₂ ^ 2 < (vStep (addNat (N 2) r) : ℝ)
    rw [hvZ_eq]
    exact pow_lt_pow_left₀ hσ₂_lt (le_of_lt hσ₂_pos) (by norm_num)
  -- Step 1: Coordinatewise count monotonicity N + e_0 ≥ N
  have hstep1 : WtildeArm r 0 θ₀ N ≤
      ∫ ξ, Wtilde r (shift2 θ₀ (A⁻¹ * ξ) (uDir 0)) N ∂(gaussianReal 0 1) := by
    rw [WtildeArm_eq]
    calc ∫ x, Wtilde r (shift2 θ₀ x (uDir 0)) (incCount N 0) ∂(gaussianReal 0 (vStep (N 0)))
        ≤ ∫ x, Wtilde r (shift2 θ₀ x (uDir 0)) N ∂(gaussianReal 0 (vStep (N 0))) :=
          integral_mono (integrable_Wtilde_line r θ₀ 0 (incCount N 0) (vStep (N 0)))
            (integrable_Wtilde_line r θ₀ 0 N (vStep (N 0)))
            (fun x => Wtilde_mono_counts r (shift2 θ₀ x (uDir 0)) (incCount_le N 0))
      _ = ∫ ξ, Wtilde r (shift2 θ₀ (A⁻¹ * ξ) (uDir 0)) N ∂(gaussianReal 0 1) := by
          have hvX_nn : vStep (N 0) = ⟨(A⁻¹) ^ 2, sq_nonneg _⟩ := NNReal.eq hvX_eq
          rw [hvX_nn]
          exact (integral_gaussianReal_scale A⁻¹
            (integrable_Wtilde_line r θ₀ 0 N ⟨(A⁻¹) ^ 2, sq_nonneg _⟩).aestronglyMeasurable).symm
  -- Step 2: 2D convexity decomposition along u_0 = (1, 1)
  have hcomb_pt : ∀ ξ : ℝ,
      Wtilde r (shift2 θ₀ (A⁻¹ * ξ) (uDir 0)) N ≤
        p * Wtilde r (shift2 θ₀ (σ₁ * ξ) (uDir 1)) N +
        (1 - p) * Wtilde r (shift2 θ₀ (σ₂ * ξ) (uDir 2)) N := fun ξ => by
    have hvec : shift2 θ₀ (A⁻¹ * ξ) (uDir 0) =
        p • shift2 θ₀ (σ₁ * ξ) (uDir 1) + (1 - p) • shift2 θ₀ (σ₂ * ξ) (uDir 2) := by
      have hpσ₁ : p * σ₁ = A⁻¹ := by
        dsimp [p, σ₁]
        field_simp [ne_of_gt hA_pos, ne_of_gt hB_pos, ne_of_gt hBC_pos]
      have h1pσ₂ : (1 - p) * σ₂ = A⁻¹ := by
        dsimp [p, σ₂]
        field_simp [ne_of_gt hA_pos, ne_of_gt hC_pos, ne_of_gt hBC_pos]
        ring
      ext <;> dsimp [shift2, uDir]
      · calc θ₀.1 + A⁻¹ * ξ * 1 = (p + (1 - p)) * θ₀.1 + (p * σ₁) * ξ := by rw [hpσ₁]; ring
          _ = p * (θ₀.1 + σ₁ * ξ * 1) + (1 - p) * (θ₀.1 + σ₂ * ξ * 0) := by ring
      · calc θ₀.2 + A⁻¹ * ξ * 1 = (p + (1 - p)) * θ₀.2 + ((1 - p) * σ₂) * ξ := by
              rw [h1pσ₂]; ring
          _ = p * (θ₀.2 + σ₁ * ξ * 0) + (1 - p) * (θ₀.2 + σ₂ * ξ * 1) := by ring
    rw [hvec]
    simpa [smul_eq_mul] using (Wtilde_convex r N).2
      (Set.mem_univ (shift2 θ₀ (σ₁ * ξ) (uDir 1)))
      (Set.mem_univ (shift2 θ₀ (σ₂ * ξ) (uDir 2)))
      (le_of_lt hp_pos) (le_of_lt h1p_pos) (by ring)
  have hint_scale : ∀ (c : ℝ) (a : Fin 3),
      Integrable (fun ξ : ℝ => Wtilde r (shift2 θ₀ (c * ξ) (uDir a)) N) (gaussianReal 0 1) := by
    intro c a
    have hcont : Continuous (fun ξ : ℝ => Wtilde r (shift2 θ₀ (c * ξ) (uDir a)) N) :=
      (continuous_Wtilde r N).comp
        ((continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)).prodMk
          (continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)))
    refine integrable_of_linear_bound hcont.aestronglyMeasurable
      (|Wtilde r θ₀ N|) (|c|) (fun ξ => ?_)
    have hlip := Wtilde_line_lipschitz r θ₀ a N (c * ξ) 0
    simp only [shift2, uDir, zero_mul, add_zero, sub_zero, abs_mul] at hlip
    have hsub := abs_sub_abs_le_abs_sub
      (Wtilde r (shift2 θ₀ (c * ξ) (uDir a)) N) (Wtilde r θ₀ N)
    dsimp [shift2, uDir] at hsub ⊢
    linarith
  have hstep2 :
      ∫ ξ, Wtilde r (shift2 θ₀ (A⁻¹ * ξ) (uDir 0)) N ∂(gaussianReal 0 1) ≤
        p * (∫ x, Wtilde r (shift2 θ₀ x (uDir 1)) N ∂(gaussianReal 0 v₁)) +
        (1 - p) * (∫ x, Wtilde r (shift2 θ₀ x (uDir 2)) N ∂(gaussianReal 0 v₂)) := by
    calc ∫ ξ, Wtilde r (shift2 θ₀ (A⁻¹ * ξ) (uDir 0)) N ∂(gaussianReal 0 1)
        ≤ ∫ ξ, (p * Wtilde r (shift2 θ₀ (σ₁ * ξ) (uDir 1)) N +
            (1 - p) * Wtilde r (shift2 θ₀ (σ₂ * ξ) (uDir 2)) N) ∂(gaussianReal 0 1) :=
          integral_mono (hint_scale A⁻¹ 0)
            (((hint_scale σ₁ 1).const_mul p).add ((hint_scale σ₂ 2).const_mul (1 - p))) hcomb_pt
      _ = p * (∫ ξ, Wtilde r (shift2 θ₀ (σ₁ * ξ) (uDir 1)) N ∂(gaussianReal 0 1)) +
          (1 - p) * (∫ ξ, Wtilde r (shift2 θ₀ (σ₂ * ξ) (uDir 2)) N ∂(gaussianReal 0 1)) := by
          rw [integral_add ((hint_scale σ₁ 1).const_mul p) ((hint_scale σ₂ 2).const_mul (1 - p)),
            integral_const_mul, integral_const_mul]
      _ = p * (∫ x, Wtilde r (shift2 θ₀ x (uDir 1)) N ∂(gaussianReal 0 v₁)) +
          (1 - p) * (∫ x, Wtilde r (shift2 θ₀ x (uDir 2)) N ∂(gaussianReal 0 v₂)) := by
          rw [integral_gaussianReal_scale σ₁ (integrable_Wtilde_line r θ₀ 1 N v₁).aestronglyMeasurable,
            integral_gaussianReal_scale σ₂ (integrable_Wtilde_line r θ₀ 2 N v₂).aestronglyMeasurable]
  -- Step 3: Strict Gaussian spreading (Lemma 4.2 + Lemma 4.1(3))
  have hstep3Y :
      ∫ x, Wtilde r (shift2 θ₀ x (uDir 1)) N ∂(gaussianReal 0 v₁) <
        ∫ x, Wtilde r (shift2 θ₀ x (uDir 1)) N ∂(gaussianReal 0 (vStep (addNat (N 1) r))) :=
    convex_gaussian_spread_lt (Wtilde_line_convex r θ₀ (uDir 1) N)
      (Wtilde_line_lipschitz r θ₀ 1 N) (Wtilde_not_affine_Y r θ₀ N) hv₁_lt
  have hstep3Z :
      ∫ x, Wtilde r (shift2 θ₀ x (uDir 2)) N ∂(gaussianReal 0 v₂) <
        ∫ x, Wtilde r (shift2 θ₀ x (uDir 2)) N ∂(gaussianReal 0 (vStep (addNat (N 2) r))) :=
    convex_gaussian_spread_lt (Wtilde_line_convex r θ₀ (uDir 2) N)
      (Wtilde_line_lipschitz r θ₀ 2 N) (Wtilde_not_affine_Z r θ₀ N) hv₂_lt
  -- Step 4: Endpoint variance lower bound (Corollary 4.5)
  have hstep4Y := endpoint_variance_lower_Y r θ₀ N
  have hstep4Z := endpoint_variance_lower_Z r θ₀ N
  have hltY : ∫ x, Wtilde r (shift2 θ₀ x (uDir 1)) N ∂(gaussianReal 0 v₁) < WtildeArm r 1 θ₀ N :=
    lt_of_lt_of_le hstep3Y hstep4Y
  have hltZ : ∫ x, Wtilde r (shift2 θ₀ x (uDir 2)) N ∂(gaussianReal 0 v₂) < WtildeArm r 2 θ₀ N :=
    lt_of_lt_of_le hstep3Z hstep4Z
  have hcomb_lt :
      p * (∫ x, Wtilde r (shift2 θ₀ x (uDir 1)) N ∂(gaussianReal 0 v₁)) +
      (1 - p) * (∫ x, Wtilde r (shift2 θ₀ x (uDir 2)) N ∂(gaussianReal 0 v₂)) <
        p * WtildeArm r 1 θ₀ N + (1 - p) * WtildeArm r 2 θ₀ N := by
    have h1 := mul_lt_mul_of_pos_left hltY hp_pos
    have h2 := mul_lt_mul_of_pos_left hltZ h1p_pos
    linarith
  have hmax : p * WtildeArm r 1 θ₀ N + (1 - p) * WtildeArm r 2 θ₀ N ≤
      max (WtildeArm r 1 θ₀ N) (WtildeArm r 2 θ₀ N) := by
    have h1 := le_max_left (WtildeArm r 1 θ₀ N) (WtildeArm r 2 θ₀ N)
    have h2 := le_max_right (WtildeArm r 1 θ₀ N) (WtildeArm r 2 θ₀ N)
    nlinarith
  linarith

def permOfTriple (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    Equiv.Perm (Fin 3) :=
  Equiv.ofBijective ![X, Y, Z] (by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j hij => ?_, rfl⟩
    fin_cases i <;> fin_cases j <;> simp_all)

@[simp]
lemma permOfTriple_zero (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    permOfTriple X Y Z hXY hXZ hYZ 0 = X := rfl

@[simp]
lemma permOfTriple_one (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    permOfTriple X Y Z hXY hXZ hYZ 1 = Y := rfl

@[simp]
lemma permOfTriple_two (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    permOfTriple X Y Z hXY hXZ hYZ 2 = Z := rfl

theorem universal_count_cap (r : ℕ) (m : Fin 3 → ℝ) (N : Counts)
    (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (hcap :
      Real.sqrt (((N Y : ℝ) + r) * ((N Y : ℝ) + r + 1)) +
      Real.sqrt (((N Z : ℝ) + r) * ((N Z : ℝ) + r + 1)) <
      Real.sqrt ((N X : ℝ) * ((N X : ℝ) + 1))) :
    bellmanWarm r X m N < max (bellmanWarm r Y m N) (bellmanWarm r Z m N) := by
  let σ := permOfTriple X Y Z hXY hXZ hYZ
  have h := universal_count_cap_zero r (m ∘ σ) (N ∘ σ) (by simpa [σ] using hcap)
  simpa [σ, bellmanWarm_comp_perm] using h

theorem universal_count_cap_Q (r : ℕ) (m : Fin 3 → ℝ) (N : Counts)
    (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (hcap :
      Real.sqrt (((N Y : ℝ) + r) * ((N Y : ℝ) + r + 1)) +
      Real.sqrt (((N Z : ℝ) + r) * ((N Z : ℝ) + r + 1)) <
      Real.sqrt ((N X : ℝ) * ((N X : ℝ) + 1))) :
    min (bellmanQ r Y m N) (bellmanQ r Z m N) < bellmanQ r X m N := by
  have h := universal_count_cap r m N X Y Z hXY hXZ hYZ hcap
  rw [bellmanQ_eq_postMax_sub_bellmanWarm, bellmanQ_eq_postMax_sub_bellmanWarm,
    bellmanQ_eq_postMax_sub_bellmanWarm]
  rcases le_total (bellmanWarm r Y m N) (bellmanWarm r Z m N) with hYZ' | hZY'
  · rw [max_eq_right hYZ'] at h
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  · rw [max_eq_left hZY'] at h
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

-- Section 12: Corollary 4.7 (Deterministic Count Bounds for Every Exact Bayes Optimal Policy)

structure BayesOptimalTraj (T : ℕ) where
  means : ℕ → Fin 3 → ℝ
  counts : ℕ → Counts
  act : ℕ → Fin 3
  init_counts : counts 0 = fun _ => 1
  step_counts : ∀ k < T - 3, counts (k + 1) = incCount (counts k) (act k)
  step_optimal : ∀ k < T - 3, ∀ a : Fin 3,
    bellmanQ (T - 4 - k) (act k) (means k) (counts k) ≤
      bellmanQ (T - 4 - k) a (means k) (counts k)

lemma BayesOptimalTraj.counts_sum {T : ℕ} (traj : BayesOptimalTraj T) :
    ∀ k ≤ T - 3, ∑ i : Fin 3, (traj.counts k i : ℕ) = 3 + k
  | 0, _ => by simp [traj.init_counts]
  | k + 1, hk => by
      rw [traj.step_counts k (by omega)]
      have hsum : ∀ b : Fin 3, ∑ i : Fin 3, ((incCount (traj.counts k) b i : ℕ+) : ℕ) =
          (∑ i : Fin 3, (traj.counts k i : ℕ)) + 1 := fun b => by
        fin_cases b <;> simp [Fin.sum_univ_three, incCount, Function.update] <;> omega
      rw [hsum (traj.act k), traj.counts_sum k (by omega)]
      omega

lemma BayesOptimalTraj.exists_last_pull {T : ℕ} (traj : BayesOptimalTraj T)
    (X : Fin 3) {K : ℕ} (hK : K ≤ T - 3) (hgt : 1 < (traj.counts K X : ℕ)) :
    ∃ k < K, traj.act k = X ∧ (traj.counts k X : ℕ) + 1 = (traj.counts K X : ℕ) := by
  induction K with
  | zero =>
      rw [traj.init_counts] at hgt
      simp at hgt
  | succ K ih =>
      by_cases hact : traj.act K = X
      · refine ⟨K, Nat.lt_succ_self K, hact, ?_⟩
        rw [traj.step_counts K (by omega), hact, incCount_same]
        simp
      · have heq : traj.counts (K + 1) X = traj.counts K X := by
          rw [traj.step_counts K (by omega), incCount_ne _ (Ne.symm hact)]
        rw [heq] at hgt
        obtain ⟨k, hkK, hactk, hcnt⟩ := ih (by omega) hgt
        exact ⟨k, Nat.lt_succ_of_lt hkK, hactk, by rwa [heq]⟩

lemma exists_complement_arms (X : Fin 3) :
    ∃ Y Z : Fin 3, X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧
      ∀ f : Fin 3 → ℕ, ∑ i : Fin 3, f i = f X + f Y + f Z := by
  fin_cases X
  · exact ⟨1, 2, by decide, by decide, by decide, fun f => by simp [Fin.sum_univ_three]⟩
  · exact ⟨0, 2, by decide, by decide, by decide, fun f => by
      simp [Fin.sum_univ_three]; omega⟩
  · exact ⟨0, 1, by decide, by decide, by decide, fun f => by
      simp [Fin.sum_univ_three]; omega⟩

theorem BayesOptimalTraj.count_cap {T : ℕ} (hT : 3 ≤ T) (traj : BayesOptimalTraj T) (X : Fin 3) :
    3 * (traj.counts (T - 3) X : ℕ) < 2 * T := by
  by_cases h1 : (traj.counts (T - 3) X : ℕ) = 1
  · omega
  · have hgt : 1 < (traj.counts (T - 3) X : ℕ) := by
      have hpos := (traj.counts (T - 3) X).pos
      omega
    obtain ⟨k, hk, hact, hcnt⟩ := traj.exists_last_pull X le_rfl hgt
    obtain ⟨Y, Z, hXY, hXZ, hYZ, hsum3⟩ := exists_complement_arms X
    set r : ℕ := T - 4 - k
    have hopt := traj.step_optimal k hk
    have hnotcap :
        ¬ (Real.sqrt (((traj.counts k Y : ℝ) + r) * ((traj.counts k Y : ℝ) + r + 1)) +
          Real.sqrt (((traj.counts k Z : ℝ) + r) * ((traj.counts k Z : ℝ) + r + 1)) <
          Real.sqrt ((traj.counts k X : ℝ) * ((traj.counts k X : ℝ) + 1))) := by
      intro hcap
      have hstrict := universal_count_cap_Q r (traj.means k) (traj.counts k) X Y Z hXY hXZ hYZ hcap
      have hmin : bellmanQ r (traj.act k) (traj.means k) (traj.counts k) ≤
          min (bellmanQ r Y (traj.means k) (traj.counts k))
            (bellmanQ r Z (traj.means k) (traj.counts k)) :=
        le_min (hopt Y) (hopt Z)
      rw [hact] at hmin
      linarith
    push_neg at hnotcap
    have hNx_pos : (0 : ℝ) < (traj.counts k X : ℝ) := Nat.cast_pos.mpr (traj.counts k X).pos
    have hNy_pos : (0 : ℝ) < (traj.counts k Y : ℝ) := Nat.cast_pos.mpr (traj.counts k Y).pos
    have hNz_pos : (0 : ℝ) < (traj.counts k Z : ℝ) := Nat.cast_pos.mpr (traj.counts k Z).pos
    have hloX : (traj.counts k X : ℝ) <
        Real.sqrt ((traj.counts k X : ℝ) * ((traj.counts k X : ℝ) + 1)) := by
      conv_lhs => rw [← Real.sqrt_sq (le_of_lt hNx_pos)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    have hhiY : Real.sqrt (((traj.counts k Y : ℝ) + r) * ((traj.counts k Y : ℝ) + r + 1)) <
        (traj.counts k Y : ℝ) + r + 1 / 2 := by
      have hpos : 0 ≤ (traj.counts k Y : ℝ) + r + 1 / 2 := by positivity
      rw [← Real.sqrt_sq hpos]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have hhiZ : Real.sqrt (((traj.counts k Z : ℝ) + r) * ((traj.counts k Z : ℝ) + r + 1)) <
        (traj.counts k Z : ℝ) + r + 1 / 2 := by
      have hpos : 0 ≤ (traj.counts k Z : ℝ) + r + 1 / 2 := by positivity
      rw [← Real.sqrt_sq hpos]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have hineqR : (traj.counts k X : ℝ) <
        (traj.counts k Y : ℝ) + (traj.counts k Z : ℝ) + 2 * (r : ℝ) + 1 := by
      linarith
    have hineqN : (traj.counts k X : ℕ) <
        (traj.counts k Y : ℕ) + (traj.counts k Z : ℕ) + 2 * r + 1 := by
      exact_mod_cast hineqR
    have hsum_k : (traj.counts k X : ℕ) + (traj.counts k Y : ℕ) + (traj.counts k Z : ℕ) = 3 + k := by
      rw [← hsum3 (fun i => (traj.counts k i : ℕ))]
      exact traj.counts_sum k (by omega)
    have hNy_ge : 1 ≤ (traj.counts k Y : ℕ) := (traj.counts k Y).one_le
    have hNz_ge : 1 ≤ (traj.counts k Z : ℕ) := (traj.counts k Z).one_le
    omega

theorem BayesOptimalTraj.second_count_lower {T : ℕ} (hT : 3 ≤ T) (traj : BayesOptimalTraj T)
    {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (hZX : traj.counts (T - 3) Z ≤ traj.counts (T - 3) X)
    (hZY : traj.counts (T - 3) Z ≤ traj.counts (T - 3) Y) :
    T < 6 * (traj.counts (T - 3) X : ℕ) ∧ T < 6 * (traj.counts (T - 3) Y : ℕ) := by
  have hcapX := traj.count_cap hT X
  have hcapY := traj.count_cap hT Y
  have hsum : (traj.counts (T - 3) X : ℕ) + (traj.counts (T - 3) Y : ℕ) +
      (traj.counts (T - 3) Z : ℕ) = T := by
    have htot := traj.counts_sum (T - 3) le_rfl
    have h3 : ∑ i : Fin 3, (traj.counts (T - 3) i : ℕ) =
        (traj.counts (T - 3) X : ℕ) + (traj.counts (T - 3) Y : ℕ) +
        (traj.counts (T - 3) Z : ℕ) := by
      fin_cases X <;> fin_cases Y <;> fin_cases Z <;>
        simp_all [Fin.sum_univ_three] <;> omega
    omega
  have hZX' : (traj.counts (T - 3) Z : ℕ) ≤ (traj.counts (T - 3) X : ℕ) := hZX
  have hZY' : (traj.counts (T - 3) Z : ℕ) ≤ (traj.counts (T - 3) Y : ℕ) := hZY
  omega

def runBayesTraj (T : ℕ) (ω : StreamSpace) : BayesOptimalTraj T where
  means k := (runBayes T ω k).1
  counts k := (runBayes T ω k).2
  act k := optimalAction (T - 4 - k) (runBayes T ω k).1 (runBayes T ω k).2
  init_counts := rfl
  step_counts _ _ := rfl
  step_optimal k _ a := (argmin3_spec (fun b =>
    bellmanQ (T - 4 - k) b (runBayes T ω k).1 (runBayes T ω k).2)).1 a

theorem finalCounts_count_cap {T : ℕ} (hT : 3 ≤ T) (ω : StreamSpace) (X : Fin 3) :
    3 * (finalCounts T ω X : ℕ) < 2 * T :=
  (runBayesTraj T ω).count_cap hT X

theorem finalCounts_lt_two_thirds {T : ℕ} (hT : 3 ≤ T) (ω : StreamSpace) (X : Fin 3) :
    (finalCounts T ω X : ℝ) < (2 / 3 : ℝ) * (T : ℝ) := by
  have h : (3 * (finalCounts T ω X : ℕ) : ℝ) < (2 * T : ℝ) := by
    exact_mod_cast finalCounts_count_cap hT ω X
  push_cast at h
  linarith

theorem finalCounts_second_gt_one_sixth {T : ℕ} (hT : 3 ≤ T) (ω : StreamSpace)
    {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (hZX : finalCounts T ω Z ≤ finalCounts T ω X)
    (hZY : finalCounts T ω Z ≤ finalCounts T ω Y) :
    (T : ℝ) / 6 < (finalCounts T ω X : ℝ) ∧ (T : ℝ) / 6 < (finalCounts T ω Y : ℝ) := by
  obtain ⟨hX, hY⟩ := (runBayesTraj T ω).second_count_lower hT hXY hXZ hYZ hZX hZY
  have hXR : (T : ℝ) < 6 * (finalCounts T ω X : ℝ) := by exact_mod_cast hX
  have hYR : (T : ℝ) < 6 * (finalCounts T ω Y : ℝ) := by exact_mod_cast hY
  exact ⟨by linarith, by linarith⟩

-- Section 13: Standard Normal Density, Tail, and Expected Overshoot ψ

def stdPhi (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)

def stdTail (x : ℝ) : ℝ :=
  ∫ u in Set.Ioi x, stdPhi u

def stdPsi (x : ℝ) : ℝ :=
  stdPhi x - x * stdTail x

lemma stdPhi_eq_gaussianPDFReal (x : ℝ) :
    stdPhi x = gaussianPDFReal 0 1 x := by
  simp [stdPhi, gaussianPDFReal]

lemma stdPhi_pos (x : ℝ) : 0 < stdPhi x := by
  rw [stdPhi_eq_gaussianPDFReal]
  exact gaussianPDFReal_pos 0 1 x one_ne_zero

lemma stdPhi_nonneg (x : ℝ) : 0 ≤ stdPhi x := le_of_lt (stdPhi_pos x)

lemma continuous_stdPhi : Continuous stdPhi := by
  unfold stdPhi; fun_prop

lemma integrable_stdPhi : Integrable stdPhi volume := by
  have h : stdPhi = gaussianPDFReal 0 1 := funext stdPhi_eq_gaussianPDFReal
  rw [h]
  exact integrable_gaussianPDFReal 0 1

lemma integral_stdPhi : ∫ x, stdPhi x = 1 := by
  have h : stdPhi = gaussianPDFReal 0 1 := funext stdPhi_eq_gaussianPDFReal
  rw [h]
  exact integral_gaussianPDFReal_eq_one 0 one_ne_zero

lemma stdPhi_neg (x : ℝ) : stdPhi (-x) = stdPhi x := by
  simp [stdPhi]

lemma hasDerivAt_stdPhi (x : ℝ) : HasDerivAt stdPhi (-x * stdPhi x) x := by
  unfold stdPhi
  have h1 : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-x) x := by
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hneg := hsq.neg.div_const 2
    convert hneg using 1
    ring
  have h2 := (h1.exp).const_mul ((Real.sqrt (2 * Real.pi))⁻¹)
  convert h2 using 1
  ring

lemma hasDerivAt_neg_stdPhi (x : ℝ) : HasDerivAt (fun u => -stdPhi u) (x * stdPhi x) x := by
  simpa using (hasDerivAt_stdPhi x).neg

lemma tendsto_stdPhi_atTop : Tendsto stdPhi atTop (𝓝 0) := by
  unfold stdPhi
  have hquad : Tendsto (fun x : ℝ => -x ^ 2 / 2) atTop atBot := by
    rw [tendsto_atBot]
    intro b
    filter_upwards [eventually_ge_atTop (max 0 (2 * |b| + 1))] with x hx
    have hx0 : 0 ≤ x := le_trans (le_max_left _ _) hx
    have hxb : 2 * |b| + 1 ≤ x := le_trans (le_max_right _ _) hx
    have hx1 : 1 ≤ x := by linarith [abs_nonneg b]
    have hsq : x ≤ x ^ 2 := by nlinarith
    have hb : -b ≤ |b| := neg_le_abs b
    linarith
  have hexp : Tendsto (fun x : ℝ => Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hquad
  simpa using hexp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹)

lemma integrable_mul_stdPhi : Integrable (fun u : ℝ => u * stdPhi u) volume := by
  have hdom : Integrable (fun u : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * u ^ 2))
      volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine hdom.mono' (continuous_id.mul continuous_stdPhi).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdPhi_nonneg u)]
  unfold stdPhi
  have h1 : |u| ≤ Real.exp (u ^ 2 / 4) := by
    have hsq : 0 ≤ (|u| - 2) ^ 2 := sq_nonneg _
    have habs : |u| ^ 2 = u ^ 2 := sq_abs u
    have hlin : |u| ≤ u ^ 2 / 4 + 1 := by nlinarith
    exact le_trans hlin (Real.add_one_le_exp (u ^ 2 / 4))
  have h2 : |u| * Real.exp (-u ^ 2 / 2) ≤ Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
    calc |u| * Real.exp (-u ^ 2 / 2)
        ≤ Real.exp (u ^ 2 / 4) * Real.exp (-u ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (u ^ 2 / 4 + -u ^ 2 / 2) := (Real.exp_add _ _).symm
      _ = Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by congr 1; ring
  have hpos : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  calc |u| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (|u| * Real.exp (-u ^ 2 / 2)) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * u ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hpos

lemma integral_Ioi_mul_stdPhi (x : ℝ) :
    ∫ u in Set.Ioi x, u * stdPhi u = stdPhi x := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    (f := fun u => -stdPhi u) (f' := fun u => u * stdPhi u) (a := x) (m := 0)
    (continuous_stdPhi.neg.continuousWithinAt)
    (fun u _ => hasDerivAt_neg_stdPhi u)
    (integrable_mul_stdPhi.integrableOn)
    (by simpa using tendsto_stdPhi_atTop.neg)
  linarith

lemma stdTail_eq_sub_intervalIntegral (x : ℝ) :
    stdTail x = stdTail 0 - ∫ u in (0 : ℝ)..x, stdPhi u := by
  unfold stdTail
  rcases le_total 0 x with h0x | hx0
  · rw [intervalIntegral.integral_of_le h0x]
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 x ∪ Set.Ioi x := by
      ext u
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hu
        by_cases hux : u ≤ x
        · exact Or.inl ⟨hu, hux⟩
        · exact Or.inr (lt_of_not_ge hux)
      · rintro (⟨h1, _⟩ | h2)
        · exact h1
        · exact lt_of_le_of_lt h0x h2
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) x) (Set.Ioi x) := by
      rw [Set.disjoint_left]
      intro u hu1 hu2
      exact not_lt_of_ge hu1.2 hu2
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
      integrable_stdPhi.integrableOn integrable_stdPhi.integrableOn]
    ring
  · rw [intervalIntegral.integral_of_ge hx0]
    have hsplit : Set.Ioi x = Set.Ioc x 0 ∪ Set.Ioi 0 := by
      ext u
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hu
        by_cases hu0 : u ≤ 0
        · exact Or.inl ⟨hu, hu0⟩
        · exact Or.inr (lt_of_not_ge hu0)
      · rintro (⟨h1, _⟩ | h2)
        · exact h1
        · exact lt_of_le_of_lt hx0 h2
    have hdisj : Disjoint (Set.Ioc x (0 : ℝ)) (Set.Ioi 0) := by
      rw [Set.disjoint_left]
      intro u hu1 hu2
      exact not_lt_of_ge hu1.2 hu2
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
      integrable_stdPhi.integrableOn integrable_stdPhi.integrableOn]
    ring

lemma hasDerivAt_stdTail (x : ℝ) : HasDerivAt stdTail (-stdPhi x) x := by
  have heq : stdTail = fun t => stdTail 0 - ∫ u in (0 : ℝ)..t, stdPhi u :=
    funext stdTail_eq_sub_intervalIntegral
  rw [heq]
  have hint : IntervalIntegrable stdPhi volume 0 x := integrable_stdPhi.intervalIntegrable
  have hderiv := intervalIntegral.integral_hasDerivAt_right hint
    (continuous_stdPhi.stronglyMeasurable.stronglyMeasurableAtFilter)
    continuous_stdPhi.continuousAt
  simpa using (hasDerivAt_const x (stdTail 0)).sub hderiv

lemma hasDerivAt_stdPsi (x : ℝ) : HasDerivAt stdPsi (-stdTail x) x := by
  unfold stdPsi
  have h1 := hasDerivAt_stdPhi x
  have h2 := (hasDerivAt_id x).mul (hasDerivAt_stdTail x)
  have h3 := h1.sub h2
  convert h3 using 1
  simp only [id_eq, one_mul]
  ring

lemma stdTail_nonneg (x : ℝ) : 0 ≤ stdTail x :=
  setIntegral_nonneg measurableSet_Ioi fun u _ => stdPhi_nonneg u

lemma stdTail_zero : stdTail 0 = 1 / 2 := by
  unfold stdTail
  have hsplit : (Set.Iic (0 : ℝ)) ∪ (Set.Ioi (0 : ℝ)) = Set.univ := Set.Iic_union_Ioi
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi (0 : ℝ)) := Set.Iic_disjoint_Ioi le_rfl
  have hsum : (∫ u in Set.Iic (0 : ℝ), stdPhi u) + ∫ u in Set.Ioi (0 : ℝ), stdPhi u = 1 := by
    rw [← setIntegral_union hdisj measurableSet_Ioi
      integrable_stdPhi.integrableOn integrable_stdPhi.integrableOn, hsplit,
      setIntegral_univ, integral_stdPhi]
  have hsymm : ∫ u in Set.Iic (0 : ℝ), stdPhi u = ∫ u in Set.Ioi (0 : ℝ), stdPhi u := by
    have h1 : ∫ u in Set.Iic (0 : ℝ), stdPhi u = ∫ u in Set.Iio (0 : ℝ), stdPhi u :=
      setIntegral_congr_set Iio_ae_eq_Iic.symm
    rw [h1]
    have hneg : ∫ u in Set.Iio (0 : ℝ), stdPhi u = ∫ u in Set.Ioi (0 : ℝ), stdPhi u := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
      have hself := integral_neg_eq_self (fun u : ℝ => Set.indicator (Set.Ioi (0 : ℝ)) stdPhi u)
        volume
      rw [← hself]
      congr 1; ext u
      by_cases hu : u < 0
      · have hmem1 : u ∈ Set.Iio (0 : ℝ) := hu
        have hmem2 : -u ∈ Set.Ioi (0 : ℝ) := neg_pos.mpr hu
        rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, stdPhi_neg]
      · have hnot1 : u ∉ Set.Iio (0 : ℝ) := hu
        have hnot2 : -u ∉ Set.Ioi (0 : ℝ) := by change ¬ (0 : ℝ) < -u; linarith
        rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
    exact hneg
  linarith

lemma integral_posPart_sub_gaussianReal (x : ℝ) :
    ∫ ξ, max (ξ - x) 0 ∂(gaussianReal 0 1) = stdPsi x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hrew : (fun ξ : ℝ => gaussianPDFReal 0 1 ξ • max (ξ - x) 0) =
      Set.indicator (Set.Ioi x) (fun ξ => ξ * stdPhi ξ - x * stdPhi ξ) := by
    ext ξ
    rw [smul_eq_mul, ← stdPhi_eq_gaussianPDFReal]
    by_cases h : x < ξ
    · have hmem : ξ ∈ Set.Ioi x := h
      rw [Set.indicator_of_mem hmem, max_eq_left (sub_nonneg.mpr (le_of_lt h))]
      ring
    · have hnot : ξ ∉ Set.Ioi x := h
      rw [Set.indicator_of_notMem hnot, max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), mul_zero]
  rw [hrew, integral_indicator measurableSet_Ioi,
    integral_sub integrable_mul_stdPhi.integrableOn
      (integrable_stdPhi.const_mul x).integrableOn,
    integral_Ioi_mul_stdPhi, integral_const_mul]
  rfl

lemma stdPsi_nonneg (x : ℝ) : 0 ≤ stdPsi x := by
  rw [← integral_posPart_sub_gaussianReal]
  exact integral_nonneg fun _ => le_max_right _ _

lemma stdPsi_antitone : Antitone stdPsi := by
  refine antitone_of_deriv_nonpos (fun x => (hasDerivAt_stdPsi x).differentiableAt) (fun x => ?_)
  rw [(hasDerivAt_stdPsi x).deriv]
  linarith [stdTail_nonneg x]

lemma stdPsi_le_stdPhi {x : ℝ} (hx : 0 ≤ x) : stdPsi x ≤ stdPhi x := by
  unfold stdPsi
  have h := mul_nonneg hx (stdTail_nonneg x)
  linarith

lemma stdTail_le_half_exp {u : ℝ} (hu : 0 ≤ u) :
    stdTail u ≤ (1 / 2 : ℝ) * Real.exp (-u ^ 2 / 2) := by
  unfold stdTail
  have hshift : ∫ t in Set.Ioi u, stdPhi t = ∫ y in Set.Ioi (0 : ℝ), stdPhi (u + y) := by
    have hpre : (fun y : ℝ => y + u) ⁻¹' Set.Ioi u = Set.Ioi (0 : ℝ) := by
      ext y; simp
    have h1 := integral_add_right_eq_self (μ := volume)
      (fun t => Set.indicator (Set.Ioi u) stdPhi t) u
    have h2 : (fun y : ℝ => Set.indicator (Set.Ioi u) stdPhi (y + u)) =
        Set.indicator (Set.Ioi (0 : ℝ)) (fun y => stdPhi (u + y)) := by
      ext y
      by_cases hy : 0 < y
      · have hmem1 : y ∈ Set.Ioi (0 : ℝ) := hy
        have hmem2 : y + u ∈ Set.Ioi u := by change u < y + u; linarith
        rw [Set.indicator_of_mem hmem2, Set.indicator_of_mem hmem1, add_comm]
      · have hnot1 : y ∉ Set.Ioi (0 : ℝ) := hy
        have hnot2 : y + u ∉ Set.Ioi u := by change ¬ u < y + u; linarith
        rw [Set.indicator_of_notMem hnot2, Set.indicator_of_notMem hnot1]
    rw [← integral_indicator measurableSet_Ioi, ← h1, h2, integral_indicator measurableSet_Ioi]
  rw [hshift]
  have hint_lhs : IntegrableOn (fun y : ℝ => stdPhi (u + y)) (Set.Ioi 0) volume := by
    have h1 := (integrable_stdPhi.comp_add_left u).integrableOn (s := Set.Ioi 0)
    exact h1
  have hint_rhs : IntegrableOn (fun y : ℝ => Real.exp (-u ^ 2 / 2) * stdPhi y)
      (Set.Ioi 0) volume :=
    (integrable_stdPhi.const_mul _).integrableOn
  calc ∫ y in Set.Ioi (0 : ℝ), stdPhi (u + y)
      ≤ ∫ y in Set.Ioi (0 : ℝ), (Real.exp (-u ^ 2 / 2) * stdPhi y) := by
        refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun y hy => ?_
        have hy0 : 0 ≤ y := le_of_lt hy
        unfold stdPhi
        have hexp_le : Real.exp (-(u + y) ^ 2 / 2) ≤
            Real.exp (-u ^ 2 / 2) * Real.exp (-y ^ 2 / 2) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith
        have hpos : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
        nlinarith
    _ = Real.exp (-u ^ 2 / 2) * stdTail 0 := integral_const_mul _ _
    _ = (1 / 2 : ℝ) * Real.exp (-u ^ 2 / 2) := by rw [stdTail_zero]; ring

lemma gaussianReal_abs_gt_le {u : ℝ} (hu : 0 ≤ u) :
    gaussianReal 0 1 {x : ℝ | u < |x|} ≤ ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) := by
  have hset : {x : ℝ | u < |x|} = Set.Ioi u ∪ Set.Iio (-u) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  rw [hset]
  have hIoi : gaussianReal 0 1 (Set.Ioi u) = ENNReal.ofReal (stdTail u) := by
    rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
    congr 1; unfold stdTail; congr 1; ext x; exact (stdPhi_eq_gaussianPDFReal x).symm
  have hIio : gaussianReal 0 1 (Set.Iio (-u)) = gaussianReal 0 1 (Set.Ioi u) := by
    have hmap : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    conv_lhs => rw [← hmap]
    rw [Measure.map_apply measurable_neg measurableSet_Iio]
    congr 1; ext x; simp
  calc gaussianReal 0 1 (Set.Ioi u ∪ Set.Iio (-u))
      ≤ gaussianReal 0 1 (Set.Ioi u) + gaussianReal 0 1 (Set.Iio (-u)) :=
        measure_union_le _ _
    _ = ENNReal.ofReal (stdTail u) + ENNReal.ofReal (stdTail u) := by rw [hIio, hIoi]
    _ = ENNReal.ofReal (stdTail u + stdTail u) :=
        (ENNReal.ofReal_add (stdTail_nonneg u) (stdTail_nonneg u)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) := by
        apply ENNReal.ofReal_le_ofReal
        linarith [stdTail_le_half_exp hu]

-- Section 14: Auxiliary Two-Arm Bellman Recursion and Lemma 5.1

def bellmanWTwo : ℕ → (Fin 3 → ℝ) → Counts → ℝ
  | 0, m, _ => max (m 0) (m 2)
  | r + 1, m, N =>
      max3 (fun a =>
        ∫ ξ, bellmanWTwo r (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) (incCount N a)
          ∂(gaussianReal 0 1))

def bellmanWTwoArm (r : ℕ) (a : Fin 3) (m : Fin 3 → ℝ) (N : Counts) : ℝ :=
  ∫ ξ, bellmanWTwo r (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) (incCount N a)
    ∂(gaussianReal 0 1)

def domErr (m : Fin 3 → ℝ) (N : Counts) : ℝ :=
  ∫ θ, max (θ 1 - θ 0) 0 ∂(postMeasure m N)

lemma bellmanWTwo_succ (r : ℕ) (m : Fin 3 → ℝ) (N : Counts) :
    bellmanWTwo (r + 1) m N = max3 (fun a => bellmanWTwoArm r a m N) := rfl

lemma bellmanWTwo_lipschitz :
    ∀ (r : ℕ) (m m' : Fin 3 → ℝ) (N : Counts),
      |bellmanWTwo r m N - bellmanWTwo r m' N| ≤ supDist m m'
  | 0, m, m', _ => by
      simp only [bellmanWTwo]; rw [abs_le]
      have h0 := abs_le.mp (abs_sub_le_supDist m m' 0)
      have h2 := abs_le.mp (abs_sub_le_supDist m m' 2)
      constructor
      · linarith [max_le (by linarith [le_max_left (m 0) (m 2)] : m' 0 ≤ max (m 0) (m 2) + supDist m m')
          (by linarith [le_max_right (m 0) (m 2)] : m' 2 ≤ max (m 0) (m 2) + supDist m m')]
      · linarith [max_le (by linarith [le_max_left (m' 0) (m' 2)] : m 0 ≤ max (m' 0) (m' 2) + supDist m m')
          (by linarith [le_max_right (m' 0) (m' 2)] : m 2 ≤ max (m' 0) (m' 2) + supDist m m')]
  | r + 1, m, m', N =>
      le_trans (abs_max3_sub_max3_le _ _) (max3_le fun a =>
        supDist_lip_gaussian_step (fun x y => bellmanWTwo_lipschitz r x y (incCount N a))
          a (Real.sqrt (vStep (N a))) m m')

lemma continuous_bellmanWTwo (r : ℕ) (N : Counts) :
    Continuous (fun m : Fin 3 → ℝ => bellmanWTwo r m N) :=
  continuous_of_supDist_lip (fun m m' => bellmanWTwo_lipschitz r m m' N)

lemma integrable_bellmanWTwo_std (r : ℕ) (m : Fin 3 → ℝ) (a : Fin 3) (N : Counts) :
    Integrable (fun ξ : ℝ =>
      bellmanWTwo r (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) (incCount N a))
      (gaussianReal 0 1) :=
  integrable_nextMean_of_supDist_lip (fun x y => bellmanWTwo_lipschitz r x y (incCount N a))
    m a (Real.sqrt (vStep (N a))) 1

lemma domErr_eq_sigma_psi (m : Fin 3 → ℝ) (N : Counts) :
    domErr m N =
      Real.sqrt ((postVar (N 0) : ℝ) + (postVar (N 1) : ℝ)) *
        stdPsi ((m 0 - m 1) / Real.sqrt ((postVar (N 0) : ℝ) + (postVar (N 1) : ℝ))) := by
  set v : ℝ≥0 := postVar (N 0) + postVar (N 1)
  have hv_pos : (0 : ℝ) < (v : ℝ) := add_pos (postVar_pos (N 0)) (postVar_pos (N 1))
  set σ : ℝ := Real.sqrt (v : ℝ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
  have hdiff_law : (postMeasure m N).map (fun θ : Fin 3 → ℝ => θ 1 - θ 0) =
      gaussianReal (m 1 - m 0) v := by
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
    have hmp0 := measurePreserving_piFinSuccAbove
      (fun i : Fin 3 => gaussianReal (m i) (postVar (N i))) 0
    have hmp1 := measurePreserving_piFinSuccAbove
      (fun j : Fin 2 => gaussianReal (m (Fin.succAbove 0 j)) (postVar (N (Fin.succAbove 0 j)))) 0
    let g0 := gaussianReal (m 0) (postVar (N 0))
    let g1 := gaussianReal (m 1) (postVar (N 1))
    let g2 := Measure.pi (fun k : Fin 1 => gaussianReal (m 2) (postVar (N 2)))
    haveI : IsProbabilityMeasure g2 := by dsimp [g2]; infer_instance
    have hpair : (postMeasure m N).map (fun θ : Fin 3 → ℝ => (θ 1, -θ 0)) =
        g1.prod (gaussianReal (-m 0) (postVar (N 0))) := by
      have h01 : (postMeasure m N).map (fun θ : Fin 3 → ℝ => (θ 0, θ 1)) = g0.prod g1 := by
        have hcomp : (fun θ : Fin 3 → ℝ => (θ 0, θ 1)) =
            (fun p : ℝ × (Fin 2 → ℝ) => (p.1, p.2 0)) ∘ e0 := by
          ext θ <;> rfl
        rw [hcomp, ← Measure.map_map (by fun_prop) e0.measurable]
        unfold postMeasure
        rw [hmp0.map_eq]
        have hproj : (Measure.pi (fun j : Fin 2 =>
            gaussianReal (m (Fin.succAbove 0 j)) (postVar (N (Fin.succAbove 0 j))))).map
            (fun w : Fin 2 → ℝ => w 0) = g1 := by
          have h := (measurePreserving_eval
            (fun j : Fin 2 => gaussianReal (m (Fin.succAbove 0 j))
              (postVar (N (Fin.succAbove 0 j)))) 0).map_eq
          simpa [g1] using h
        have hprod : (g0.prod (Measure.pi (fun j : Fin 2 =>
            gaussianReal (m (Fin.succAbove 0 j)) (postVar (N (Fin.succAbove 0 j)))))).map
            (Prod.map id (fun w : Fin 2 → ℝ => w 0)) = g0.prod g1 := by
          rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply 0), Measure.map_id, hproj]
        exact hprod
      have hcomp2 : (fun θ : Fin 3 → ℝ => (θ 1, -θ 0)) =
          (Prod.map id (fun x : ℝ => -x)) ∘ Prod.swap ∘ (fun θ : Fin 3 → ℝ => (θ 0, θ 1)) := by
        ext θ <;> simp
      rw [hcomp2, ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_map (by fun_prop) (by fun_prop), h01, Measure.prod_swap,
        ← Measure.map_prod_map g1 g0 measurable_id measurable_neg, Measure.map_id,
        gaussianReal_map_neg]
    have hcomp3 : (fun θ : Fin 3 → ℝ => θ 1 - θ 0) =
        (fun p : ℝ × ℝ => p.1 + p.2) ∘ (fun θ : Fin 3 → ℝ => (θ 1, -θ 0)) := by
      ext θ; simp [sub_eq_add_neg]
    rw [hcomp3, ← Measure.map_map (by fun_prop) (by fun_prop), hpair]
    change g1 ∗ (gaussianReal (-m 0) (postVar (N 0))) = gaussianReal (m 1 - m 0) v
    rw [gaussianReal_conv_gaussianReal, ← sub_eq_add_neg, add_comm (postVar (N 1))]
  unfold domErr
  have hmax_meas : AEStronglyMeasurable (fun u : ℝ => max u 0) (gaussianReal (m 1 - m 0) v) :=
    (continuous_id.max continuous_const).aestronglyMeasurable
  have h1 : ∫ θ, max (θ 1 - θ 0) 0 ∂(postMeasure m N) =
      ∫ u, max u 0 ∂(gaussianReal (m 1 - m 0) v) := by
    rw [← hdiff_law]
    exact (integral_map (by fun_prop) (f := fun u : ℝ => max u 0) (by rwa [hdiff_law])).symm
  rw [h1, integral_gaussianReal_shift (m 1 - m 0) v (f := fun u : ℝ => max u 0) hmax_meas,
    ← integral_gaussianReal_sqrt v (f := fun z : ℝ => max (m 1 - m 0 + z) 0)
      (((continuous_const.add continuous_id).max continuous_const).aestronglyMeasurable)]
  have hrew : (fun ξ : ℝ => max (m 1 - m 0 + σ * ξ) 0) =
      fun ξ => σ * max (ξ - (m 0 - m 1) / σ) 0 := by
    ext ξ
    have harg : m 1 - m 0 + σ * ξ = σ * (ξ - (m 0 - m 1) / σ) := by
      field_simp [ne_of_gt hσ_pos]; ring
    rw [harg, mul_max_of_nonneg _ _ (le_of_lt hσ_pos), mul_zero]
  change ∫ ξ, max (m 1 - m 0 + σ * ξ) 0 ∂(gaussianReal 0 1) = σ * stdPsi ((m 0 - m 1) / σ)
  rw [hrew, integral_const_mul, integral_posPart_sub_gaussianReal]

lemma domErr_tower (m : Fin 3 → ℝ) (N : Counts) (a : Fin 3) :
    ∫ ξ, domErr (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) (incCount N a)
        ∂(gaussianReal 0 1) = domErr m N := by
  have hmeas : Measurable (fun θ : Fin 3 → ℝ => max (θ 1 - θ 0) 0) := by fun_prop
  have hbound : ∀ u : Fin 3 → ℝ, |max (u 1 - u 0) 0| ≤ 2 * (1 + max3 (fun i => |u i|)) := fun u => by
    rw [abs_of_nonneg (le_max_right _ _)]
    have h0 := le_max3 (fun i => |u i|) 0
    have h1 := le_max3 (fun i => |u i|) 1
    have ha0 := (abs_le.mp (le_rfl : |u 0| ≤ |u 0|)).1
    have ha1 := (abs_le.mp (le_rfl : |u 1| ≤ |u 1|)).2
    have hmax_nonneg : 0 ≤ max3 (fun i => |u i|) := le_trans (abs_nonneg _) h0
    exact max_le (by linarith) (by linarith)
  exact gaussian_posterior_tower hmeas 2 (by norm_num) hbound m N a

lemma integrable_domErr_std (m : Fin 3 → ℝ) (a : Fin 3) (N : Counts) :
    Integrable (fun ξ : ℝ =>
      domErr (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) (incCount N a))
      (gaussianReal 0 1) := by
  set σ : ℝ := Real.sqrt ((postVar (incCount N a 0) : ℝ) + (postVar (incCount N a 1) : ℝ))
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (add_pos (postVar_pos _) (postVar_pos _))
  have hrew : (fun ξ : ℝ => domErr (nextMean m a (Real.sqrt (vStep (N a)) * ξ)) (incCount N a)) =
      fun ξ => σ * stdPsi ((nextMean m a (Real.sqrt (vStep (N a)) * ξ) 0 -
        nextMean m a (Real.sqrt (vStep (N a)) * ξ) 1) / σ) := by
    ext ξ; exact domErr_eq_sigma_psi _ _
  rw [hrew]
  have hpsi_cont : Continuous stdPsi :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_stdPsi x).continuousAt
  have hcont : Continuous (fun ξ : ℝ =>
      σ * stdPsi ((nextMean m a (Real.sqrt (vStep (N a)) * ξ) 0 -
        nextMean m a (Real.sqrt (vStep (N a)) * ξ) 1) / σ)) := by
    have h0 : Continuous (fun ξ : ℝ => nextMean m a (Real.sqrt (vStep (N a)) * ξ) 0) := by
      by_cases ha : (0 : Fin 3) = a
      · subst ha; simp only [nextMean, Function.update_self]; fun_prop
      · simp only [nextMean, Function.update_of_ne ha]; fun_prop
    have h1 : Continuous (fun ξ : ℝ => nextMean m a (Real.sqrt (vStep (N a)) * ξ) 1) := by
      by_cases ha : (1 : Fin 3) = a
      · subst ha; simp only [nextMean, Function.update_self]; fun_prop
      · simp only [nextMean, Function.update_of_ne ha]; fun_prop
    exact continuous_const.mul (hpsi_cont.comp ((h0.sub h1).div_const σ))
  refine integrable_of_linear_bound hcont.aestronglyMeasurable
    (σ * stdPhi 0 + |m 0 - m 1|) (Real.sqrt (vStep (N a))) (fun ξ => ?_)
  set u := (nextMean m a (Real.sqrt (vStep (N a)) * ξ) 0 -
      nextMean m a (Real.sqrt (vStep (N a)) * ξ) 1) / σ
  have hpsi_le : stdPsi u ≤ stdPhi 0 + |u| := by
    rw [← integral_posPart_sub_gaussianReal]
    have hpt : ∀ t : ℝ, max (t - u) 0 ≤ max t 0 + |u| := fun t =>
      max_le (by linarith [le_max_left t 0, neg_abs_le u])
        (by linarith [le_max_right t 0, abs_nonneg u])
    have hint1 : Integrable (fun t : ℝ => max (t - u) 0) (gaussianReal 0 1) := by
      refine integrable_of_linear_bound
        ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable
        (|u|) 1 (fun t => ?_)
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [le_abs_self t, neg_abs_le u]) (by linarith [abs_nonneg u, abs_nonneg t])
    have hint2 : Integrable (fun t : ℝ => max t 0) (gaussianReal 0 1) := by
      refine integrable_of_linear_bound
        (continuous_id.max continuous_const).aestronglyMeasurable 0 1 (fun t => ?_)
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [le_abs_self t]) (by linarith [abs_nonneg t])
    calc ∫ t, max (t - u) 0 ∂(gaussianReal 0 1)
        ≤ ∫ t, (max t 0 + |u|) ∂(gaussianReal 0 1) :=
          integral_mono hint1 (hint2.add (integrable_const _)) hpt
      _ = (∫ t, max t 0 ∂(gaussianReal 0 1)) + |u| := by
          rw [integral_add hint2 (integrable_const _), integral_const,
            measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      _ = stdPsi 0 + |u| := by
          have h0 := integral_posPart_sub_gaussianReal 0
          simp only [sub_zero] at h0
          rw [h0]
      _ = stdPhi 0 + |u| := by simp [stdPsi]
  rw [abs_of_nonneg (mul_nonneg (le_of_lt hσ_pos) (stdPsi_nonneg u))]
  have hmul : σ * stdPsi u ≤ σ * stdPhi 0 + |nextMean m a (Real.sqrt (vStep (N a)) * ξ) 0 -
      nextMean m a (Real.sqrt (vStep (N a)) * ξ) 1| := by
    have h1 := mul_le_mul_of_nonneg_left hpsi_le (le_of_lt hσ_pos)
    have hσu : σ * |u| = |nextMean m a (Real.sqrt (vStep (N a)) * ξ) 0 -
        nextMean m a (Real.sqrt (vStep (N a)) * ξ) 1| := by
      dsimp [u]
      rw [abs_div, abs_of_pos hσ_pos, mul_div_cancel₀ _ (ne_of_gt hσ_pos)]
    linarith
  have hdiff_gen : ∀ (x : ℝ), |nextMean m a x 0 - nextMean m a x 1| ≤ |m 0 - m 1| + |x| := fun x => by
    fin_cases a
    · simp only [nextMean]; dsimp
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
      have : m 0 + x - m 1 = (m 0 - m 1) + x := by ring
      rw [this]
      exact abs_add_le _ _
    · simp only [nextMean]; dsimp
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      have : m 0 - (m 1 + x) = (m 0 - m 1) + -x := by ring
      rw [this]
      simpa [abs_neg] using abs_add_le (m 0 - m 1) (-x)
    · simp only [nextMean]; dsimp
      simp only [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
      linarith [abs_nonneg x]
  have hdiff : |nextMean m a (Real.sqrt (vStep (N a)) * ξ) 0 -
      nextMean m a (Real.sqrt (vStep (N a)) * ξ) 1| ≤
      |m 0 - m 1| + Real.sqrt (vStep (N a)) * |ξ| := by
    have h := hdiff_gen (Real.sqrt (vStep (N a)) * ξ)
    rwa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  linarith

lemma two_arm_sandwich_arm_step {r : ℕ}
    (ih : ∀ m N, 0 ≤ bellmanW r m N - bellmanWTwo r m N ∧
      bellmanW r m N - bellmanWTwo r m N ≤ domErr m N)
    (a : Fin 3) (m : Fin 3 → ℝ) (N : Counts) :
    0 ≤ bellmanWarm r a m N - bellmanWTwoArm r a m N ∧
    bellmanWarm r a m N - bellmanWTwoArm r a m N ≤ domErr m N := by
  unfold bellmanWarm bellmanWTwoArm
  have hintW := integrable_bellmanW_std r m a N
  have hint2 := integrable_bellmanWTwo_std r m a N
  have hintE := integrable_domErr_std m a N
  constructor
  · rw [sub_nonneg]
    exact integral_mono hint2 hintW fun ξ => sub_nonneg.mp (ih _ _).1
  · rw [← integral_sub hintW hint2, ← domErr_tower m N a]
    exact integral_mono (hintW.sub hint2) hintE fun ξ => (ih _ _).2

-- Lemma 5.1(2): One-Sided Two-Arm Approximation Sandwich
theorem two_arm_sandwich :
    ∀ (r : ℕ) (m : Fin 3 → ℝ) (N : Counts),
      0 ≤ bellmanW r m N - bellmanWTwo r m N ∧
      bellmanW r m N - bellmanWTwo r m N ≤ domErr m N
  | 0, m, N => by
      simp only [bellmanW, bellmanWTwo]
      have hlo : max (m 0) (m 2) ≤ max3 m :=
        max_le (le_max3 m 0) (le_max3 m 2)
      have hhi1 : max3 m - max (m 0) (m 2) ≤ max (m 1 - m 0) 0 := by
        have h : max3 m ≤ max (m 0) (m 2) + max (m 1 - m 0) 0 := max3_le fun i => by
          fin_cases i <;> dsimp
          · linarith [le_max_left (m 0) (m 2), le_max_right (m 1 - m 0) 0]
          · linarith [le_max_left (m 0) (m 2), le_max_left (m 1 - m 0) 0]
          · linarith [le_max_right (m 0) (m 2), le_max_right (m 1 - m 0) 0]
        linarith
      have hhi2 : max (m 1 - m 0) 0 ≤ domErr m N := by
        unfold domErr
        have hint_max : Integrable (fun θ : Fin 3 → ℝ => max (θ 1 - θ 0) 0) (postMeasure m N) := by
          refine integrable_postMeasure_of_linear_bound (by fun_prop) 2 (by norm_num) (fun u => ?_)
          rw [abs_of_nonneg (le_max_right _ _)]
          have h0 := le_max3 (fun i => |u i|) 0
          have h1 := le_max3 (fun i => |u i|) 1
          have ha0 := (abs_le.mp (le_rfl : |u 0| ≤ |u 0|)).1
          have ha1 := (abs_le.mp (le_rfl : |u 1| ≤ |u 1|)).2
          exact max_le (by linarith) (by linarith [abs_nonneg (u 0)])
        refine max_le ?_ (integral_nonneg fun _ => le_max_right _ _)
        have hmean : ∫ θ, (θ 1 - θ 0) ∂(postMeasure m N) = m 1 - m 0 := by
          rw [integral_sub (integrable_eval_postMeasure m N 1) (integrable_eval_postMeasure m N 0),
            integral_eval_postMeasure, integral_eval_postMeasure]
        rw [← hmean]
        exact integral_mono
          ((integrable_eval_postMeasure m N 1).sub (integrable_eval_postMeasure m N 0))
          hint_max (fun θ => le_max_left _ _)
      exact ⟨by linarith, le_trans hhi1 hhi2⟩
  | r + 1, m, N => by
      have harm := fun a => two_arm_sandwich_arm_step (two_arm_sandwich r) a m N
      rw [bellmanW_succ, bellmanWTwo_succ]
      constructor
      · rw [sub_nonneg]
        exact max3_mono fun a => sub_nonneg.mp (harm a).1
      · have hle : max3 (fun a => bellmanWarm r a m N) ≤
            max3 (fun a => bellmanWTwoArm r a m N) + domErr m N :=
          max3_le fun a => by
            have h1 := (harm a).2
            have h2 := le_max3 (fun b => bellmanWTwoArm r b m N) a
            linarith
        linarith

theorem two_arm_sandwich_arm (r : ℕ) (a : Fin 3) (m : Fin 3 → ℝ) (N : Counts) :
    0 ≤ bellmanWarm r a m N - bellmanWTwoArm r a m N ∧
    bellmanWarm r a m N - bellmanWTwoArm r a m N ≤ domErr m N :=
  two_arm_sandwich_arm_step (two_arm_sandwich r) a m N

-- Lemma 5.1(3): Exponential Tail Bound on Dominance Error
theorem domErr_le_exp {m : Fin 3 → ℝ} {N : Counts} {d : ℝ}
    (hd : 0 < d) (hm : d ≤ m 0 - m 1) :
    domErr m N ≤
      (Real.sqrt Real.pi)⁻¹ *
        Real.exp (-d ^ 2 / (2 * ((postVar (N 0) : ℝ) + (postVar (N 1) : ℝ)))) := by
  set s2 : ℝ := (postVar (N 0) : ℝ) + (postVar (N 1) : ℝ)
  have hs2_pos : 0 < s2 := add_pos (postVar_pos (N 0)) (postVar_pos (N 1))
  set σ : ℝ := Real.sqrt s2
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hs2_pos
  have hσ_le : σ ≤ Real.sqrt 2 := by
    apply Real.sqrt_le_sqrt
    have h0 : (postVar (N 0) : ℝ) ≤ 1 := by
      simp only [postVar_coe]
      have hn : (1 : ℝ) ≤ (N 0 : ℝ) := by exact_mod_cast (N 0).one_le
      exact div_le_one_of_le₀ hn (by positivity)
    have h1 : (postVar (N 1) : ℝ) ≤ 1 := by
      simp only [postVar_coe]
      have hn : (1 : ℝ) ≤ (N 1 : ℝ) := by exact_mod_cast (N 1).one_le
      exact div_le_one_of_le₀ hn (by positivity)
    linarith
  rw [domErr_eq_sigma_psi]
  have hdiv : d / σ ≤ (m 0 - m 1) / σ := div_le_div_of_nonneg_right hm (le_of_lt hσ_pos)
  have hpsi1 : stdPsi ((m 0 - m 1) / σ) ≤ stdPsi (d / σ) := stdPsi_antitone hdiv
  have hpsi2 : stdPsi (d / σ) ≤ stdPhi (d / σ) := stdPsi_le_stdPhi (le_of_lt (div_pos hd hσ_pos))
  have hexp_eq : -(d / σ) ^ 2 / 2 = -d ^ 2 / (2 * s2) := by
    have hsq : σ ^ 2 = s2 := Real.sq_sqrt (le_of_lt hs2_pos)
    rw [div_pow, hsq]
    field_simp [ne_of_gt hs2_pos]
  have hconst : σ * (Real.sqrt (2 * Real.pi))⁻¹ ≤ (Real.sqrt Real.pi)⁻¹ := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv_rev]
    have hmul : σ * (Real.sqrt 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (Real.sqrt_pos.mpr (by norm_num))]
      exact hσ_le
    have hpi : 0 ≤ (Real.sqrt Real.pi)⁻¹ := by positivity
    calc σ * ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt 2)⁻¹)
        = (σ * (Real.sqrt 2)⁻¹) * (Real.sqrt Real.pi)⁻¹ := by ring
      _ ≤ 1 * (Real.sqrt Real.pi)⁻¹ := mul_le_mul_of_nonneg_right hmul hpi
      _ = (Real.sqrt Real.pi)⁻¹ := one_mul _
  calc σ * stdPsi ((m 0 - m 1) / σ)
      ≤ σ * stdPhi (d / σ) :=
        mul_le_mul_of_nonneg_left (le_trans hpsi1 hpsi2) (le_of_lt hσ_pos)
    _ = (σ * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-d ^ 2 / (2 * s2)) := by
        unfold stdPhi; rw [hexp_eq]; ring
    _ ≤ (Real.sqrt Real.pi)⁻¹ * Real.exp (-d ^ 2 / (2 * s2)) :=
        mul_le_mul_of_nonneg_right hconst (le_of_lt (Real.exp_pos _))

-- Section 15: Lemma 5.2 (Exact Closed Form of Two-Arm Bellman Value)

def twoArmH (δ : ℝ) (v : ℝ≥0) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, |δ + x| ∂(gaussianReal 0 v)

lemma twoArmH_zero (δ : ℝ) : twoArmH δ 0 = |δ| / 2 := by
  simp [twoArmH, div_eq_mul_inv, mul_comm]

lemma twoArmH_abs (δ : ℝ) (v : ℝ≥0) : twoArmH δ v = twoArmH |δ| v := by
  unfold twoArmH
  rcases le_total 0 δ with hpos | hneg
  · rw [abs_of_nonneg hpos]
  · rw [abs_of_nonpos hneg]
    congr 1
    have hrew : (fun x : ℝ => |δ + x|) = fun x => |-δ + -x| := by
      ext x
      rw [← abs_neg]
      congr 1; ring
    rw [hrew]
    exact integral_gaussianReal_neg v
      (continuous_abs.comp (continuous_const.add continuous_id)).aestronglyMeasurable

lemma twoArmH_eq_formula (δ : ℝ) {v : ℝ≥0} (hv : (0 : ℝ) < (v : ℝ)) :
    twoArmH δ v = |δ| / 2 + Real.sqrt (v : ℝ) * stdPsi (|δ| / Real.sqrt (v : ℝ)) := by
  rw [twoArmH_abs]
  set d : ℝ := |δ|
  have hd : 0 ≤ d := abs_nonneg δ
  set σ : ℝ := Real.sqrt (v : ℝ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv
  unfold twoArmH
  rw [← integral_gaussianReal_sqrt v (f := fun x : ℝ => |d + x|)
    (continuous_abs.comp (continuous_const.add continuous_id)).aestronglyMeasurable]
  have hpt : ∀ ξ : ℝ, |d + σ * ξ| = (d + σ * ξ) + 2 * σ * max (-ξ - d / σ) 0 := fun ξ => by
    have harg : -d - σ * ξ = σ * (-ξ - d / σ) := by field_simp [ne_of_gt hσ_pos]; ring
    by_cases h : 0 ≤ d + σ * ξ
    · have hle : -ξ - d / σ ≤ 0 := by
        have : σ * (-ξ - d / σ) ≤ 0 := by linarith
        exact nonpos_of_mul_nonpos_right this hσ_pos
      rw [abs_of_nonneg h, max_eq_right hle]; ring
    · push_neg at h
      have hge : 0 ≤ -ξ - d / σ := by
        have : 0 ≤ σ * (-ξ - d / σ) := by linarith
        exact nonneg_of_mul_nonneg_right this hσ_pos
      rw [abs_of_neg h, max_eq_left hge]
      linarith
  have hint1 : Integrable (fun ξ : ℝ => d + σ * ξ) (gaussianReal 0 1) :=
    (integrable_const d).add ((integrable_id_gaussianReal 0 1).const_mul σ)
  have hint2 : Integrable (fun ξ : ℝ => max (-ξ - d / σ) 0) (gaussianReal 0 1) := by
    refine integrable_of_linear_bound
      ((continuous_neg.sub continuous_const).max continuous_const).aestronglyMeasurable
      (d / σ) 1 (fun ξ => ?_)
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [neg_le_abs ξ, div_nonneg hd (le_of_lt hσ_pos)])
      (by linarith [abs_nonneg ξ, div_nonneg hd (le_of_lt hσ_pos)])
  have hneg : ∫ ξ, max (-ξ - d / σ) 0 ∂(gaussianReal 0 1) = stdPsi (d / σ) := by
    rw [← integral_posPart_sub_gaussianReal (d / σ)]
    exact integral_gaussianReal_neg 1
      ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable
  change (1 / 2 : ℝ) * ∫ ξ, |d + σ * ξ| ∂(gaussianReal 0 1) = d / 2 + σ * stdPsi (d / σ)
  simp_rw [hpt]
  rw [integral_add hint1 (hint2.const_mul (2 * σ)),
    integral_add (integrable_const d) ((integrable_id_gaussianReal 0 1).const_mul σ),
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    integral_const_mul, integral_id_gaussianReal, mul_zero, add_zero,
    integral_const_mul, hneg]
  ring

lemma hasDerivAt_twoArmH_formula (δ : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t : ℝ => |δ| / 2 + Real.sqrt t * stdPsi (|δ| / Real.sqrt t))
      ((2 * Real.sqrt u)⁻¹ * stdPhi (|δ| / Real.sqrt u)) u := by
  have hsqrt : HasDerivAt Real.sqrt (2 * Real.sqrt u)⁻¹ u := by
    simpa [one_div] using Real.hasDerivAt_sqrt (ne_of_gt hu)
  have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsq_ne : Real.sqrt u ≠ 0 := ne_of_gt hsq_pos
  have hdiv : HasDerivAt (fun t : ℝ => |δ| / Real.sqrt t)
      (-(|δ| * (2 * Real.sqrt u)⁻¹) / (Real.sqrt u) ^ 2) u := by
    have h := (hasDerivAt_const u |δ|).div hsqrt hsq_ne
    convert h using 1
    ring
  have hpsi : HasDerivAt (fun t : ℝ => stdPsi (|δ| / Real.sqrt t))
      ((-stdTail (|δ| / Real.sqrt u)) * (-(|δ| * (2 * Real.sqrt u)⁻¹) / (Real.sqrt u) ^ 2)) u := by
    change HasDerivAt (stdPsi ∘ fun t : ℝ => |δ| / Real.sqrt t) _ u
    exact HasDerivAt.comp u (hasDerivAt_stdPsi (|δ| / Real.sqrt u)) hdiv
  have hmul := hsqrt.mul hpsi
  have hadd := (hasDerivAt_const u (|δ| / 2)).add hmul
  convert hadd using 1
  unfold stdPsi
  field_simp [hsq_ne]
  ring

lemma twoArmH_sub_eq_integral (δ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : (0 : ℝ) < (v₁ : ℝ)) (hv₁₂ : v₁ ≤ v₂) :
    twoArmH δ v₂ - twoArmH δ v₁ =
      ∫ u in (v₁ : ℝ)..(v₂ : ℝ), (2 * Real.sqrt u)⁻¹ * stdPhi (|δ| / Real.sqrt u) := by
  have hv₁₂R : (v₁ : ℝ) ≤ (v₂ : ℝ) := hv₁₂
  have hv₂ : (0 : ℝ) < (v₂ : ℝ) := lt_of_lt_of_le hv₁ hv₁₂R
  rw [twoArmH_eq_formula δ hv₁, twoArmH_eq_formula δ hv₂]
  have hderiv : ∀ u ∈ Set.uIcc (v₁ : ℝ) (v₂ : ℝ),
      HasDerivAt (fun t : ℝ => |δ| / 2 + Real.sqrt t * stdPsi (|δ| / Real.sqrt t))
        ((2 * Real.sqrt u)⁻¹ * stdPhi (|δ| / Real.sqrt u)) u := fun u hu => by
    rw [Set.uIcc_of_le hv₁₂R] at hu
    exact hasDerivAt_twoArmH_formula δ (lt_of_lt_of_le hv₁ hu.1)
  have hcont : ContinuousOn (fun u : ℝ => (2 * Real.sqrt u)⁻¹ * stdPhi (|δ| / Real.sqrt u))
      (Set.uIcc (v₁ : ℝ) (v₂ : ℝ)) := by
    rw [Set.uIcc_of_le hv₁₂R]
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hv₁ hu.1
    have hsq_ne : Real.sqrt u ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu_pos)
    have hc1 : ContinuousAt (fun t : ℝ => (2 * Real.sqrt t)⁻¹) u :=
      (continuousAt_const.mul (Real.continuous_sqrt.continuousAt)).inv₀ (by positivity)
    have hc2 : ContinuousAt (fun t : ℝ => stdPhi (|δ| / Real.sqrt t)) u :=
      continuous_stdPhi.continuousAt.comp (continuousAt_const.div Real.continuous_sqrt.continuousAt hsq_ne)
    exact (hc1.mul hc2).continuousWithinAt
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable)).symm

lemma twoArmH_mono (δ : ℝ) : Monotone (twoArmH δ) := by
  intro v₁ v₂ hv
  rcases eq_or_lt_of_le (zero_le v₁) with h0 | hv₁_pos
  · rw [← h0, twoArmH_zero]
    rcases eq_or_lt_of_le (zero_le v₂) with h02 | hv₂_pos
    · rw [← h02, twoArmH_zero]
    · rw [twoArmH_eq_formula δ hv₂_pos]
      have hpos : 0 ≤ Real.sqrt (v₂ : ℝ) * stdPsi (|δ| / Real.sqrt (v₂ : ℝ)) :=
        mul_nonneg (Real.sqrt_nonneg _) (stdPsi_nonneg _)
      linarith
  · have hsub := twoArmH_sub_eq_integral δ hv₁_pos hv
    have hv₁₂R : (v₁ : ℝ) ≤ (v₂ : ℝ) := hv
    have hnonneg : 0 ≤ ∫ u in (v₁ : ℝ)..(v₂ : ℝ),
        (2 * Real.sqrt u)⁻¹ * stdPhi (|δ| / Real.sqrt u) := by
      refine intervalIntegral.integral_nonneg hv₁₂R fun u _ => ?_
      exact mul_nonneg (by positivity) (stdPhi_nonneg _)
    linarith

def optInvSum (nX nZ : ℕ+) (r : ℕ) : ℝ :=
  (Finset.range (r + 1)).inf' (Finset.nonempty_range_add_one)
    (fun kX => (postVar (addNat nX kX) : ℝ) + (postVar (addNat nZ (r - kX)) : ℝ))

lemma postVar_antitone {n₁ n₂ : ℕ+} (h : n₁ ≤ n₂) :
    (postVar n₂ : ℝ) ≤ (postVar n₁ : ℝ) := by
  simp only [postVar_coe]
  have h1 : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr n₁.pos
  have h12 : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr h
  exact one_div_le_one_div_of_le h1 h12

lemma optInvSum_zero (nX nZ : ℕ+) :
    optInvSum nX nZ 0 = (postVar nX : ℝ) + (postVar nZ : ℝ) := by
  simp [optInvSum]

lemma optInvSum_le (nX nZ : ℕ+) (r : ℕ) {kX : ℕ} (hk : kX ≤ r) :
    optInvSum nX nZ r ≤ (postVar (addNat nX kX) : ℝ) + (postVar (addNat nZ (r - kX)) : ℝ) :=
  Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

lemma le_optInvSum {nX nZ : ℕ+} {r : ℕ} {c : ℝ}
    (h : ∀ kX ≤ r, c ≤ (postVar (addNat nX kX) : ℝ) + (postVar (addNat nZ (r - kX)) : ℝ)) :
    c ≤ optInvSum nX nZ r := by
  rw [optInvSum, Finset.le_inf'_iff]
  intro kX hk
  exact h kX (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

lemma optInvSum_le_base (nX nZ : ℕ+) (r : ℕ) :
    optInvSum nX nZ r ≤ (postVar nX : ℝ) + (postVar nZ : ℝ) := by
  have h0 := optInvSum_le nX nZ r (kX := 0) (Nat.zero_le r)
  simp only [addNat_zero, Nat.sub_zero] at h0
  have hZ : (postVar (addNat nZ r) : ℝ) ≤ (postVar nZ : ℝ) :=
    postVar_antitone (by change (nZ : ℕ) ≤ (nZ : ℕ) + r; omega)
  linarith

lemma optInvSum_antitone_r (nX nZ : ℕ+) (r : ℕ) :
    optInvSum nX nZ (r + 1) ≤ optInvSum nX nZ r := by
  refine le_optInvSum fun kX hk => ?_
  have h1 := optInvSum_le nX nZ (r + 1) (kX := kX) (Nat.le_succ_of_le hk)
  have hZ : (postVar (addNat nZ (r + 1 - kX)) : ℝ) ≤ (postVar (addNat nZ (r - kX)) : ℝ) :=
    postVar_antitone (by change (nZ : ℕ) + (r - kX) ≤ (nZ : ℕ) + (r + 1 - kX); omega)
  linarith

lemma optInvSum_succ (nX nZ : ℕ+) (r : ℕ) :
    optInvSum nX nZ (r + 1) =
      min (optInvSum (nX + 1) nZ r) (min (optInvSum nX nZ r) (optInvSum nX (nZ + 1) r)) := by
  apply le_antisymm
  · refine le_min ?_ (le_min (optInvSum_antitone_r nX nZ r) ?_)
    · refine le_optInvSum fun kX hk => ?_
      have h := optInvSum_le nX nZ (r + 1) (kX := kX + 1) (Nat.succ_le_succ hk)
      have h1 : addNat (nX + 1) kX = addNat nX (kX + 1) := addNat_add_one nX kX
      have h2 : r + 1 - (kX + 1) = r - kX := by omega
      rw [h1, ← h2]
      exact h
    · refine le_optInvSum fun kX hk => ?_
      have h := optInvSum_le nX nZ (r + 1) (kX := kX) (Nat.le_succ_of_le hk)
      have h1 : addNat (nZ + 1) (r - kX) = addNat nZ (r + 1 - kX) := by
        apply PNat.eq; simp only [addNat_coe, PNat.add_coe, PNat.val_ofNat]; omega
      rw [h1]
      exact h
  · refine le_optInvSum fun kX hk => ?_
    rcases kX with _ | kX
    · refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
      have h := optInvSum_le nX (nZ + 1) r (kX := 0) (Nat.zero_le r)
      have h1 : addNat (nZ + 1) (r - 0) = addNat nZ (r + 1 - 0) := by
        apply PNat.eq; simp only [addNat_coe, PNat.add_coe, PNat.val_ofNat]; omega
      rw [addNat_zero] at h ⊢
      rwa [h1] at h
    · refine le_trans (min_le_left _ _) ?_
      have h := optInvSum_le (nX + 1) nZ r (kX := kX) (Nat.le_of_succ_le_succ hk)
      have h1 : addNat (nX + 1) kX = addNat nX (kX + 1) := addNat_add_one nX kX
      have h2 : r + 1 - (kX + 1) = r - kX := by omega
      rwa [h1, ← h2] at h

def vStar (nX nZ : ℕ+) (r : ℕ) : ℝ≥0 :=
  ⟨((postVar nX : ℝ) + (postVar nZ : ℝ)) - optInvSum nX nZ r,
    sub_nonneg.mpr (optInvSum_le_base nX nZ r)⟩

def vArmTwo (a : Fin 3) (nX nZ : ℕ+) (r : ℕ) : ℝ≥0 :=
  match a with
  | 0 => vStep nX + vStar (nX + 1) nZ r
  | 1 => vStar nX nZ r
  | 2 => vStep nZ + vStar nX (nZ + 1) r

lemma vArmTwo_zero_coe (nX nZ : ℕ+) (r : ℕ) :
    (vArmTwo 0 nX nZ r : ℝ) =
      ((postVar nX : ℝ) + (postVar nZ : ℝ)) - optInvSum (nX + 1) nZ r := by
  simp only [vArmTwo, NNReal.coe_add, vStar, NNReal.coe_mk]
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (vStep_add_postVar nX)
  simp only [NNReal.coe_add] at h
  linarith

lemma vArmTwo_one_coe (nX nZ : ℕ+) (r : ℕ) :
    (vArmTwo 1 nX nZ r : ℝ) =
      ((postVar nX : ℝ) + (postVar nZ : ℝ)) - optInvSum nX nZ r := rfl

lemma vArmTwo_two_coe (nX nZ : ℕ+) (r : ℕ) :
    (vArmTwo 2 nX nZ r : ℝ) =
      ((postVar nX : ℝ) + (postVar nZ : ℝ)) - optInvSum nX (nZ + 1) r := by
  simp only [vArmTwo, NNReal.coe_add, vStar, NNReal.coe_mk]
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (vStep_add_postVar nZ)
  simp only [NNReal.coe_add] at h
  linarith

lemma vStar_succ (nX nZ : ℕ+) (r : ℕ) :
    vStar nX nZ (r + 1) = max (vArmTwo 0 nX nZ r) (max (vArmTwo 1 nX nZ r) (vArmTwo 2 nX nZ r)) := by
  apply NNReal.eq
  simp only [NNReal.coe_max, vArmTwo_zero_coe, vArmTwo_one_coe, vArmTwo_two_coe]
  change ((postVar nX : ℝ) + (postVar nZ : ℝ)) - optInvSum nX nZ (r + 1) = _
  rw [optInvSum_succ]
  have hsub_min : ∀ a b c : ℝ, a - min b c = max (a - b) (a - c) := fun a b c => by
    rcases le_total b c with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]
  rw [hsub_min, hsub_min]

lemma bellmanWTwoArm_closed_form_step {r : ℕ}
    (ih : ∀ m N, bellmanWTwo r m N = (m 0 + m 2) / 2 + twoArmH (m 0 - m 2) (vStar (N 0) (N 2) r))
    (a : Fin 3) (m : Fin 3 → ℝ) (N : Counts) :
    bellmanWTwoArm r a m N =
      (m 0 + m 2) / 2 + twoArmH (m 0 - m 2) (vArmTwo a (N 0) (N 2) r) := by
  unfold bellmanWTwoArm
  have hint : Integrable (fun δ : ℝ => bellmanWTwo r (nextMean m a δ) (incCount N a))
      (gaussianReal 0 (vStep (N a))) := by
    have hcont : Continuous (fun δ : ℝ => bellmanWTwo r (nextMean m a δ) (incCount N a)) :=
      (continuous_bellmanWTwo r _).comp (by
        refine continuous_pi fun i => ?_
        by_cases h : i = a
        · subst h; simp only [nextMean, Function.update_self]; fun_prop
        · simp only [nextMean, Function.update_of_ne h]; fun_prop)
    refine integrable_of_linear_bound hcont.aestronglyMeasurable
      (|bellmanWTwo r m (incCount N a)|) 1 (fun δ => ?_)
    have hlip := bellmanWTwo_lipschitz r (nextMean m a δ) m (incCount N a)
    rw [supDist_nextMean_left] at hlip
    linarith [abs_sub_abs_le_abs_sub
      (bellmanWTwo r (nextMean m a δ) (incCount N a)) (bellmanWTwo r m (incCount N a))]
  rw [integral_gaussianReal_sqrt (vStep (N a)) hint.aestronglyMeasurable]
  simp_rw [ih]
  have hbound_abs : ∀ z : ℝ, |(|m 0 - m 2 + z|)| ≤ |m 0 - m 2| + 1 * |z| := fun z => by
    rw [abs_abs, one_mul]; exact abs_add_le _ _
  have hprod_int : ∀ v1 v2 : ℝ≥0,
      Integrable (fun p : ℝ × ℝ => |m 0 - m 2 + (p.1 + p.2)|)
        ((gaussianReal 0 v1).prod (gaussianReal 0 v2)) := fun v1 v2 => by
    refine integrable_prod_of_linear_bound
      (continuous_abs.comp (continuous_const.add continuous_add)).aestronglyMeasurable
      (|m 0 - m 2|) 1 1 (fun p => ?_)
    rw [abs_abs, one_mul, one_mul]
    calc |m 0 - m 2 + (p.1 + p.2)| ≤ |m 0 - m 2| + |p.1 + p.2| := abs_add_le _ _
      _ ≤ |m 0 - m 2| + (|p.1| + |p.2|) := by linarith [abs_add_le p.1 p.2]
      _ = |m 0 - m 2| + |p.1| + |p.2| := by ring
  fin_cases a <;> dsimp [vArmTwo]
  · have hrew : (fun δ : ℝ =>
        (nextMean m 0 δ 0 + nextMean m 0 δ 2) / 2 +
          twoArmH (nextMean m 0 δ 0 - nextMean m 0 δ 2)
            (vStar (incCount N 0 0) (incCount N 0 2) r)) =
        fun δ => ((m 0 + m 2) / 2 + δ / 2) +
          (1 / 2 : ℝ) * ∫ y, |m 0 - m 2 + (δ + y)| ∂(gaussianReal 0 (vStar (N 0 + 1) (N 2) r)) := by
      ext δ
      simp only [nextMean, Function.update_self, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
        incCount_same, incCount_ne _ (by decide : (2 : Fin 3) ≠ 0), twoArmH]
      have h1 : (m 0 + δ + m 2) / 2 = (m 0 + m 2) / 2 + δ / 2 := by ring
      have h2 : ∀ y : ℝ, m 0 + δ - m 2 + y = m 0 - m 2 + (δ + y) := fun y => by ring
      rw [h1]; simp_rw [h2]
    rw [hrew]
    have hlin_int : Integrable (fun δ : ℝ => (m 0 + m 2) / 2 + δ / 2)
        (gaussianReal 0 (vStep (N 0))) :=
      (integrable_const _).add ((integrable_id_gaussianReal 0 _).div_const 2)
    have hinner_int := (hprod_int (vStep (N 0)) (vStar (N 0 + 1) (N 2) r)).integral_prod_left.const_mul (1 / 2)
    rw [integral_add hlin_int hinner_int,
      integral_add (integrable_const _) ((integrable_id_gaussianReal 0 _).div_const 2),
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
      integral_div, integral_id_gaussianReal, zero_div, add_zero, integral_const_mul]
    congr 2
    exact (integral_gaussianReal_add (vStep (N 0)) (vStar (N 0 + 1) (N 2) r)
      (f := fun z : ℝ => |m 0 - m 2 + z|)
      (continuous_abs.comp (continuous_const.add continuous_id)).measurable
      (|m 0 - m 2|) 1 hbound_abs).symm
  · have hrew : (fun δ : ℝ =>
        (nextMean m 1 δ 0 + nextMean m 1 δ 2) / 2 +
          twoArmH (nextMean m 1 δ 0 - nextMean m 1 δ 2)
            (vStar (incCount N 1 0) (incCount N 1 2) r)) =
        fun _ => (m 0 + m 2) / 2 + twoArmH (m 0 - m 2) (vStar (N 0) (N 2) r) := by
      ext δ; simp [nextMean, incCount]
    rw [hrew, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  · have hrew : (fun δ : ℝ =>
        (nextMean m 2 δ 0 + nextMean m 2 δ 2) / 2 +
          twoArmH (nextMean m 2 δ 0 - nextMean m 2 δ 2)
            (vStar (incCount N 2 0) (incCount N 2 2) r)) =
        fun δ => ((m 0 + m 2) / 2 + δ / 2) +
          (1 / 2 : ℝ) * ∫ y, |m 0 - m 2 + (-δ + y)| ∂(gaussianReal 0 (vStar (N 0) (N 2 + 1) r)) := by
      ext δ
      simp only [nextMean, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        incCount_same, incCount_ne _ (by decide : (0 : Fin 3) ≠ 2), twoArmH]
      have h1 : (m 0 + (m 2 + δ)) / 2 = (m 0 + m 2) / 2 + δ / 2 := by ring
      have h2 : ∀ y : ℝ, m 0 - (m 2 + δ) + y = m 0 - m 2 + (-δ + y) := fun y => by ring
      rw [h1]; simp_rw [h2]
    rw [hrew]
    have hlin_int : Integrable (fun δ : ℝ => (m 0 + m 2) / 2 + δ / 2)
        (gaussianReal 0 (vStep (N 2))) :=
      (integrable_const _).add ((integrable_id_gaussianReal 0 _).div_const 2)
    have hneg_prod : Integrable (fun p : ℝ × ℝ => |m 0 - m 2 + (-p.1 + p.2)|)
        ((gaussianReal 0 (vStep (N 2))).prod (gaussianReal 0 (vStar (N 0) (N 2 + 1) r))) := by
      refine integrable_prod_of_linear_bound
        (continuous_abs.comp (continuous_const.add (continuous_fst.neg.add continuous_snd))).aestronglyMeasurable
        (|m 0 - m 2|) 1 1 (fun p => ?_)
      rw [abs_abs, one_mul, one_mul]
      calc |m 0 - m 2 + (-p.1 + p.2)| ≤ |m 0 - m 2| + |-p.1 + p.2| := abs_add_le _ _
        _ ≤ |m 0 - m 2| + (|-p.1| + |p.2|) := by linarith [abs_add_le (-p.1) p.2]
        _ = |m 0 - m 2| + |p.1| + |p.2| := by rw [abs_neg]; ring
    have hinner_int := hneg_prod.integral_prod_left.const_mul (1 / 2)
    rw [integral_add hlin_int hinner_int,
      integral_add (integrable_const _) ((integrable_id_gaussianReal 0 _).div_const 2),
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
      integral_div, integral_id_gaussianReal, zero_div, add_zero, integral_const_mul]
    congr 2
    have hneg_eq : ∫ δ, (∫ y, |m 0 - m 2 + (-δ + y)| ∂(gaussianReal 0 (vStar (N 0) (N 2 + 1) r)))
        ∂(gaussianReal 0 (vStep (N 2))) =
        ∫ δ, (∫ y, |m 0 - m 2 + (δ + y)| ∂(gaussianReal 0 (vStar (N 0) (N 2 + 1) r)))
          ∂(gaussianReal 0 (vStep (N 2))) :=
      integral_gaussianReal_neg (vStep (N 2))
        (hprod_int (vStep (N 2)) (vStar (N 0) (N 2 + 1) r)).integral_prod_left.aestronglyMeasurable
    rw [hneg_eq]
    exact (integral_gaussianReal_add (vStep (N 2)) (vStar (N 0) (N 2 + 1) r)
      (f := fun z : ℝ => |m 0 - m 2 + z|)
      (continuous_abs.comp (continuous_const.add continuous_id)).measurable
      (|m 0 - m 2|) 1 hbound_abs).symm

-- Lemma 5.2(2): Exact Closed Form of W_r^{X,Z}
theorem bellmanWTwo_closed_form :
    ∀ (r : ℕ) (m : Fin 3 → ℝ) (N : Counts),
      bellmanWTwo r m N = (m 0 + m 2) / 2 + twoArmH (m 0 - m 2) (vStar (N 0) (N 2) r)
  | 0, m, N => by
      have hv0 : vStar (N 0) (N 2) 0 = 0 := by
        apply NNReal.eq; simp [vStar, optInvSum_zero]
      rw [hv0, twoArmH_zero]
      simp only [bellmanWTwo]
      rcases le_total (m 0) (m 2) with h | h
      · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
  | r + 1, m, N => by
      have harm := fun a => bellmanWTwoArm_closed_form_step (bellmanWTwo_closed_form r) a m N
      rw [bellmanWTwo_succ]
      simp_rw [harm]
      rw [vStar_succ]
      unfold max3
      have hmax_mono : ∀ a b : ℝ≥0,
          max (twoArmH (m 0 - m 2) a) (twoArmH (m 0 - m 2) b) =
            twoArmH (m 0 - m 2) (max a b) := fun a b =>
        ((twoArmH_mono (m 0 - m 2)).map_max).symm
      rw [← add_max, ← add_max, hmax_mono, hmax_mono]

theorem bellmanWTwoArm_closed_form (r : ℕ) (a : Fin 3) (m : Fin 3 → ℝ) (N : Counts) :
    bellmanWTwoArm r a m N =
      (m 0 + m 2) / 2 + twoArmH (m 0 - m 2) (vArmTwo a (N 0) (N 2) r) :=
  bellmanWTwoArm_closed_form_step (bellmanWTwo_closed_form r) a m N

-- Section 16: Lemma 5.3 (Quantitative Two-Arm Margin Lower Bound)

lemma optInvSum_eq_of_le {nX nZ : ℕ+} {k : ℕ} (h : (nZ : ℕ) + k ≤ (nX : ℕ)) :
    optInvSum nX nZ k = (postVar nX : ℝ) + (postVar (addNat nZ k) : ℝ) := by
  apply le_antisymm
  · have h0 := optInvSum_le nX nZ k (kX := 0) (Nat.zero_le k)
    simpa [addNat_zero] using h0
  · refine le_optInvSum fun kX hk => ?_
    simp only [postVar_coe, addNat_coe, Nat.cast_add]
    have hX : (0 : ℝ) < (nX : ℝ) := Nat.cast_pos.mpr nX.pos
    have hZ : (0 : ℝ) < (nZ : ℝ) := Nat.cast_pos.mpr nZ.pos
    have hkX : (0 : ℝ) ≤ (kX : ℝ) := Nat.cast_nonneg kX
    have hdiff : ((nZ : ℕ) + (k - kX) : ℝ) + (kX : ℝ) = (nZ : ℝ) + (k : ℝ) := by
      have : (nZ : ℕ) + (k - kX) + kX = (nZ : ℕ) + k := by omega
      exact_mod_cast this
    have hle1 : (nZ : ℝ) + ((k - kX : ℕ) : ℝ) ≤ (nX : ℝ) := by
      have : (nZ : ℕ) + (k - kX) ≤ (nX : ℕ) := by omega
      exact_mod_cast this
    have hle2 : (nZ : ℝ) + (k : ℝ) ≤ (nX : ℝ) + (kX : ℝ) := by
      have : (nZ : ℕ) + k ≤ (nX : ℕ) + kX := by omega
      exact_mod_cast this
    have hprod : ((nZ : ℝ) + ((k - kX : ℕ) : ℝ)) * ((nZ : ℝ) + (k : ℝ)) ≤
        (nX : ℝ) * ((nX : ℝ) + (kX : ℝ)) :=
      mul_le_mul hle1 hle2 (by positivity) (by positivity)
    have h1 : 1 / ((nZ : ℝ) + ((k - kX : ℕ) : ℝ)) - 1 / ((nZ : ℝ) + (k : ℝ)) =
        (kX : ℝ) / (((nZ : ℝ) + ((k - kX : ℕ) : ℝ)) * ((nZ : ℝ) + (k : ℝ))) := by
      have ha : (nZ : ℝ) + ((k - kX : ℕ) : ℝ) ≠ 0 := by positivity
      have hb : (nZ : ℝ) + (k : ℝ) ≠ 0 := by positivity
      have hcast : ((k - kX : ℕ) : ℝ) = (k : ℝ) - (kX : ℝ) := Nat.cast_sub hk
      rw [hcast] at ha ⊢
      field_simp
      ring
    have h2 : 1 / (nX : ℝ) - 1 / ((nX : ℝ) + (kX : ℝ)) =
        (kX : ℝ) / ((nX : ℝ) * ((nX : ℝ) + (kX : ℝ))) := by
      have ha : (nX : ℝ) ≠ 0 := ne_of_gt hX
      have hb : (nX : ℝ) + (kX : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have h3 : (kX : ℝ) / ((nX : ℝ) * ((nX : ℝ) + (kX : ℝ))) ≤
        (kX : ℝ) / (((nZ : ℝ) + ((k - kX : ℕ) : ℝ)) * ((nZ : ℝ) + (k : ℝ))) :=
      div_le_div_of_nonneg_left hkX (by positivity) hprod
    linarith

lemma two_arm_integral_lower {δ nZ R : ℝ} {vX vZ : ℝ≥0}
    (hnZ_pos : 0 < nZ) (hR_pos : 0 < R) (hR_ge1 : 1 ≤ R)
    (hvX_pos : (0 : ℝ) < (vX : ℝ)) (hvX_lt_vZ : vX < vZ)
    (hvZ_eq : (vZ : ℝ) = R / (nZ * (nZ + R)))
    (hvZ_le_one : (vZ : ℝ) ≤ 1)
    (hgap : 3 / (4 * (nZ + R) ^ 2) < (vZ : ℝ) - (vX : ℝ)) :
    (4 * Real.sqrt (2 * Real.pi) * ((nZ + R) ^ 2))⁻¹ *
        Real.exp (-(δ ^ 2 * nZ * (nZ + R) / R)) ≤
      twoArmH δ vZ - twoArmH δ vX := by
  have hvX_lt_vZR : (vX : ℝ) < (vZ : ℝ) := hvX_lt_vZ
  have hden_pos : 0 < nZ + R := by linarith
  set u0 : ℝ := max (vX : ℝ) ((vZ : ℝ) / 2)
  have hvX_le_u0 : (vX : ℝ) ≤ u0 := le_max_left _ _
  have hhalf_le_u0 : (vZ : ℝ) / 2 ≤ u0 := le_max_right _ _
  have hu0_pos : 0 < u0 := lt_of_lt_of_le hvX_pos hvX_le_u0
  have hu0_le_vZ : u0 ≤ (vZ : ℝ) := max_le (le_of_lt hvX_lt_vZR) (by linarith)
  have hlen : 1 / (2 * (nZ + R) ^ 2) ≤ (vZ : ℝ) - u0 := by
    dsimp [u0]
    rcases le_total ((vZ : ℝ) / 2) (vX : ℝ) with hmax | hmax
    · rw [max_eq_left hmax]
      have h1 : 1 / (2 * (nZ + R) ^ 2) ≤ 3 / (4 * (nZ + R) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hden_pos]
      linarith only [h1, hgap]
    · rw [max_eq_right hmax]
      have hsub : (vZ : ℝ) - (vZ : ℝ) / 2 = R / (2 * nZ * (nZ + R)) := by
        rw [hvZ_eq]
        field_simp [ne_of_gt hnZ_pos, ne_of_gt hden_pos]
        ring
      rw [hsub, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hnZ_pos, hR_ge1]
  have hcont_I : ContinuousOn (fun u : ℝ => (2 * Real.sqrt u)⁻¹ * stdPhi (|δ| / Real.sqrt u))
      (Set.uIcc (vX : ℝ) (vZ : ℝ)) := by
    rw [Set.uIcc_of_le (le_of_lt hvX_lt_vZR)]
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hvX_pos hu.1
    have hsq_ne : Real.sqrt u ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu_pos)
    have hc1 : ContinuousAt (fun t : ℝ => (2 * Real.sqrt t)⁻¹) u :=
      (continuousAt_const.mul Real.continuous_sqrt.continuousAt).inv₀
        (ne_of_gt (mul_pos (by norm_num) (Real.sqrt_pos.mpr hu_pos)))
    have hc2 : ContinuousAt (fun t : ℝ => stdPhi (|δ| / Real.sqrt t)) u :=
      continuous_stdPhi.continuousAt.comp
        (continuousAt_const.div Real.continuous_sqrt.continuousAt hsq_ne)
    exact (hc1.mul hc2).continuousWithinAt
  have hcont_sub : ContinuousOn (fun u : ℝ => (2 * Real.sqrt u)⁻¹ * stdPhi (|δ| / Real.sqrt u))
      (Set.uIcc u0 (vZ : ℝ)) := by
    refine hcont_I.mono ?_
    rw [Set.uIcc_of_le hu0_le_vZ, Set.uIcc_of_le (le_of_lt hvX_lt_vZR)]
    exact Set.Icc_subset_Icc_left hvX_le_u0
  have hsplit_int :
      ∫ u in (vX : ℝ)..(vZ : ℝ), (2 * Real.sqrt u)⁻¹ * stdPhi (|δ| / Real.sqrt u) =
        (∫ u in (vX : ℝ)..u0, (2 * Real.sqrt u)⁻¹ * stdPhi (|δ| / Real.sqrt u)) +
        (∫ u in u0..(vZ : ℝ), (2 * Real.sqrt u)⁻¹ * stdPhi (|δ| / Real.sqrt u)) := by
    have hcont_left : ContinuousOn (fun u : ℝ => (2 * Real.sqrt u)⁻¹ * stdPhi (|δ| / Real.sqrt u))
        (Set.uIcc (vX : ℝ) u0) := by
      refine hcont_I.mono ?_
      rw [Set.uIcc_of_le hvX_le_u0, Set.uIcc_of_le (le_of_lt hvX_lt_vZR)]
      exact Set.Icc_subset_Icc_right hu0_le_vZ
    exact (intervalIntegral.integral_add_adjacent_intervals
      hcont_left.intervalIntegrable hcont_sub.intervalIntegrable).symm
  have hleft_nonneg : 0 ≤ ∫ u in (vX : ℝ)..u0, (2 * Real.sqrt u)⁻¹ * stdPhi (|δ| / Real.sqrt u) :=
    intervalIntegral.integral_nonneg hvX_le_u0 fun u _ =>
      mul_nonneg (by positivity) (stdPhi_nonneg _)
  set C_exp : ℝ := (2 * Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(δ ^ 2 * nZ * (nZ + R) / R))
  have hpt_lower : ∀ u ∈ Set.Icc u0 (vZ : ℝ),
      C_exp ≤ (2 * Real.sqrt u)⁻¹ * stdPhi (|δ| / Real.sqrt u) := fun u hu => by
    have hu_pos : 0 < u := lt_of_lt_of_le hu0_pos hu.1
    have hu_le1 : u ≤ 1 := le_trans hu.2 hvZ_le_one
    have hsq_le1 : Real.sqrt u ≤ 1 := Real.sqrt_le_one.mpr hu_le1
    have hcoef : (1 / 2 : ℝ) ≤ (2 * Real.sqrt u)⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num : (0 : ℝ) < 2)
        (mul_pos (by norm_num) (Real.sqrt_pos.mpr hu_pos))]
      linarith only [hsq_le1]
    have hu_ge_half : R / (2 * nZ * (nZ + R)) ≤ u := by
      have hhalf : (vZ : ℝ) / 2 = R / (2 * nZ * (nZ + R)) := by
        rw [hvZ_eq]
        field_simp [ne_of_gt hnZ_pos, ne_of_gt hden_pos]
      linarith only [hu.1, hhalf_le_u0, hhalf]
    have hexp_arg : -(δ ^ 2 * nZ * (nZ + R) / R) ≤ -(|δ| / Real.sqrt u) ^ 2 / 2 := by
      rw [div_pow, sq_abs, Real.sq_sqrt (le_of_lt hu_pos)]
      have h1 : δ ^ 2 / (2 * u) ≤ δ ^ 2 * nZ * (nZ + R) / R := by
        have hpos1 : 0 < 2 * u := by linarith only [hu_pos]
        have h2u : R / (nZ * (nZ + R)) ≤ 2 * u := by
          have h2eq : 2 * (R / (2 * nZ * (nZ + R))) = R / (nZ * (nZ + R)) := by
            field_simp [ne_of_gt hnZ_pos, ne_of_gt hden_pos]
          linarith only [hu_ge_half, h2eq]
        rw [div_le_div_iff₀ hpos1 hR_pos]
        have hmul := mul_le_mul_of_nonneg_left h2u (sq_nonneg δ)
        have h3 := mul_le_mul_of_nonneg_right hmul (mul_nonneg (le_of_lt hnZ_pos) (le_of_lt hden_pos))
        have hsimp : δ ^ 2 * (R / (nZ * (nZ + R))) * (nZ * (nZ + R)) = δ ^ 2 * R := by
          field_simp [ne_of_gt hnZ_pos, ne_of_gt hden_pos]
        have hmul_eq : δ ^ 2 * (2 * u) * (nZ * (nZ + R)) = δ ^ 2 * nZ * (nZ + R) * (2 * u) := by
          ring
        linarith only [h3, hsimp, hmul_eq]
      have h2eq : δ ^ 2 / u / 2 = δ ^ 2 / (2 * u) := by ring
      linarith only [h1, h2eq]
    have hphi_ge : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(δ ^ 2 * nZ * (nZ + R) / R)) ≤
        stdPhi (|δ| / Real.sqrt u) := by
      unfold stdPhi
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by positivity)
    calc C_exp
        = (1 / 2 : ℝ) * ((Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-(δ ^ 2 * nZ * (nZ + R) / R))) := by
          dsimp [C_exp]; ring
      _ ≤ (2 * Real.sqrt u)⁻¹ * stdPhi (|δ| / Real.sqrt u) :=
          mul_le_mul hcoef hphi_ge (by positivity) (by positivity)
  have hint_lower : ((vZ : ℝ) - u0) * C_exp ≤
      ∫ u in u0..(vZ : ℝ), (2 * Real.sqrt u)⁻¹ * stdPhi (|δ| / Real.sqrt u) := by
    have h := intervalIntegral.integral_mono_on hu0_le_vZ
      (intervalIntegrable_const (μ := volume)) hcont_sub.intervalIntegrable hpt_lower
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h
  have hC_nonneg : 0 ≤ C_exp := by dsimp [C_exp]; positivity
  have hfinal_lower :
      (4 * Real.sqrt (2 * Real.pi) * ((nZ + R) ^ 2))⁻¹ *
        Real.exp (-(δ ^ 2 * nZ * (nZ + R) / R)) ≤ ((vZ : ℝ) - u0) * C_exp := by
    calc (4 * Real.sqrt (2 * Real.pi) * ((nZ + R) ^ 2))⁻¹ *
            Real.exp (-(δ ^ 2 * nZ * (nZ + R) / R))
        = (1 / (2 * (nZ + R) ^ 2)) * C_exp := by
          dsimp [C_exp]
          have hpi : Real.sqrt (2 * Real.pi) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos))
          field_simp [hpi, ne_of_gt hden_pos]
          ring
      _ ≤ ((vZ : ℝ) - u0) * C_exp := mul_le_mul_of_nonneg_right hlen hC_nonneg
  have hdiff_H := twoArmH_sub_eq_integral δ hvX_pos (le_of_lt hvX_lt_vZ)
  linarith only [hdiff_H, hsplit_int, hleft_nonneg, hint_lower, hfinal_lower]

theorem two_arm_margin_lower_bound (r : ℕ) (m : Fin 3 → ℝ) (N : Counts)
    (hcount : 2 * ((N 2 : ℕ) + (r + 1)) ≤ (N 0 : ℕ))
    (a : Fin 3) (ha : a = 0 ∨ a = 1) :
    (4 * Real.sqrt (2 * Real.pi) * (((N 2 : ℝ) + (r + 1 : ℝ)) ^ 2))⁻¹ *
        Real.exp (-((|m 0 - m 2|) ^ 2 * (N 2 : ℝ) * ((N 2 : ℝ) + (r + 1 : ℝ)) / (r + 1 : ℝ))) ≤
      bellmanWTwoArm r 2 m N - bellmanWTwoArm r a m N := by
  rw [bellmanWTwoArm_closed_form, bellmanWTwoArm_closed_form]
  have hsub_eq :
      ((m 0 + m 2) / 2 + twoArmH (m 0 - m 2) (vArmTwo 2 (N 0) (N 2) r)) -
      ((m 0 + m 2) / 2 + twoArmH (m 0 - m 2) (vArmTwo a (N 0) (N 2) r)) =
      twoArmH (m 0 - m 2) (vArmTwo 2 (N 0) (N 2) r) -
      twoArmH (m 0 - m 2) (vArmTwo a (N 0) (N 2) r) := by ring
  rw [hsub_eq]
  set nX : ℝ := (N 0 : ℝ)
  set nZ : ℝ := (N 2 : ℝ)
  set R : ℝ := (r : ℝ) + 1
  have hnX_pos : 0 < nX := Nat.cast_pos.mpr (N 0).pos
  have hnZ_pos : 0 < nZ := Nat.cast_pos.mpr (N 2).pos
  have hnZ_ge1 : (1 : ℝ) ≤ nZ := by dsimp [nZ]; exact_mod_cast (N 2).one_le
  have hR_ge1 : (1 : ℝ) ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hR_pos : 0 < R := by linarith only [hR_ge1]
  have hcountR : 2 * (nZ + R) ≤ nX := by
    have : (2 * ((N 2 : ℕ) + (r + 1)) : ℝ) ≤ (N 0 : ℝ) := by exact_mod_cast hcount
    push_cast at this
    simpa [nX, nZ, R] using this
  have hoptZ : optInvSum (N 0) (N 2 + 1) r =
      (postVar (N 0) : ℝ) + (postVar (addNat (N 2 + 1) r) : ℝ) :=
    optInvSum_eq_of_le (by simp only [PNat.add_coe, PNat.val_ofNat]; omega)
  have hoptX : optInvSum (N 0 + 1) (N 2) r =
      (postVar (N 0 + 1) : ℝ) + (postVar (addNat (N 2) r) : ℝ) :=
    optInvSum_eq_of_le (by simp only [PNat.add_coe, PNat.val_ofNat]; omega)
  have hoptY : optInvSum (N 0) (N 2) r =
      (postVar (N 0) : ℝ) + (postVar (addNat (N 2) r) : ℝ) :=
    optInvSum_eq_of_le (by omega)
  set vZ : ℝ≥0 := vArmTwo 2 (N 0) (N 2) r
  set vX : ℝ≥0 := vArmTwo 0 (N 0) (N 2) r
  set vY : ℝ≥0 := vArmTwo 1 (N 0) (N 2) r
  have hvZ_eq : (vZ : ℝ) = R / (nZ * (nZ + R)) := by
    dsimp [vZ]
    rw [vArmTwo_two_coe, hoptZ]
    simp only [postVar_coe, addNat_coe, PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]
    change (1 / nX + 1 / nZ) - (1 / nX + 1 / (nZ + 1 + (r : ℝ))) = R / (nZ * (nZ + R))
    have h1 : nZ + 1 + (r : ℝ) = nZ + R := by dsimp [R]; ring
    rw [h1]
    field_simp [ne_of_gt hnZ_pos, show nZ + R ≠ 0 by positivity]
    ring
  have hvX_eq : (vX : ℝ) = (1 / nZ - 1 / (nZ + (r : ℝ))) + (1 / nX - 1 / (nX + 1)) := by
    dsimp [vX]
    rw [vArmTwo_zero_coe, hoptX]
    simp only [postVar_coe, addNat_coe, PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]
    change (1 / nX + 1 / nZ) - (1 / (nX + 1) + 1 / (nZ + (r : ℝ))) = _
    ring
  have hvY_eq : (vY : ℝ) = 1 / nZ - 1 / (nZ + (r : ℝ)) := by
    dsimp [vY]
    rw [vArmTwo_one_coe, hoptY]
    simp only [postVar_coe, addNat_coe, Nat.cast_add]
    change (1 / nX + 1 / nZ) - (1 / nX + 1 / (nZ + (r : ℝ))) = _
    ring
  have hvY_le_vX : vY ≤ vX := by
    change (vY : ℝ) ≤ (vX : ℝ)
    rw [hvY_eq, hvX_eq]
    have hstep : 0 < 1 / nX - 1 / (nX + 1) := by
      have : 1 / (nX + 1) < 1 / nX := one_div_lt_one_div_of_lt hnX_pos (by linarith only)
      linarith only [this]
    linarith only [hstep]
  have hvX_pos : (0 : ℝ) < (vX : ℝ) := by
    rw [hvX_eq]
    have h1 : 0 ≤ 1 / nZ - 1 / (nZ + (r : ℝ)) := by
      have : 1 / (nZ + (r : ℝ)) ≤ 1 / nZ :=
        one_div_le_one_div_of_le hnZ_pos (by linarith [Nat.cast_nonneg (α := ℝ) r])
      linarith only [this]
    have h2 : 0 < 1 / nX - 1 / (nX + 1) := by
      have : 1 / (nX + 1) < 1 / nX := one_div_lt_one_div_of_lt hnX_pos (by linarith only)
      linarith only [this]
    linarith only [h1, h2]
  have hvZ_sub_vX : 3 / (4 * (nZ + R) ^ 2) < (vZ : ℝ) - (vX : ℝ) := by
    have hdiff : (vZ : ℝ) - (vX : ℝ) =
        1 / ((nZ + (r : ℝ)) * (nZ + R)) - 1 / (nX * (nX + 1)) := by
      rw [hvZ_eq, hvX_eq]
      have hnr : nZ + (r : ℝ) ≠ 0 := by positivity
      have hnR : nZ + R ≠ 0 := by positivity
      have hnX1 : nX + 1 ≠ 0 := by positivity
      field_simp [ne_of_gt hnZ_pos, ne_of_gt hnX_pos, hnr, hnR, hnX1]
      dsimp [R]; ring
    rw [hdiff]
    have h1 : 1 / (nZ + R) ^ 2 < 1 / ((nZ + (r : ℝ)) * (nZ + R)) := by
      refine one_div_lt_one_div_of_lt (by positivity) ?_
      have hlt : nZ + (r : ℝ) < nZ + R := by dsimp [R]; linarith only
      nlinarith only [hlt, hnZ_pos, hR_pos]
    have h2 : 1 / (nX * (nX + 1)) < 1 / (4 * (nZ + R) ^ 2) := by
      refine one_div_lt_one_div_of_lt (by positivity) ?_
      nlinarith only [hcountR, hnX_pos, hnZ_pos, hR_pos]
    have h3 : 1 / (nZ + R) ^ 2 - 1 / (4 * (nZ + R) ^ 2) = 3 / (4 * (nZ + R) ^ 2) := by
      field_simp [show nZ + R ≠ 0 by positivity]; ring
    linarith only [h1, h2, h3]
  have hvX_lt_vZ : vX < vZ := by
    change (vX : ℝ) < (vZ : ℝ)
    have hpos : (0 : ℝ) < 3 / (4 * (nZ + R) ^ 2) := by positivity
    linarith only [hvZ_sub_vX, hpos]
  have hvZ_le_one : (vZ : ℝ) ≤ 1 := by
    rw [hvZ_eq, div_le_one (by positivity)]
    nlinarith only [hnZ_ge1, hR_pos]
  have ha_le : twoArmH (m 0 - m 2) (vArmTwo a (N 0) (N 2) r) ≤ twoArmH (m 0 - m 2) vX := by
    rcases ha with rfl | rfl
    · exact le_rfl
    · exact twoArmH_mono (m 0 - m 2) hvY_le_vX
  have hmain := two_arm_integral_lower (δ := m 0 - m 2) hnZ_pos hR_pos hR_ge1
    hvX_pos hvX_lt_vZ hvZ_eq hvZ_le_one hvZ_sub_vX
  rw [sq_abs]
  linarith only [ha_le, hmain]

-- Section 17: Instance Parameters and Step 1 Constant Inequalities

def DistinctMeans (μ : Fin 3 → ℝ) : Prop :=
  ∀ i j : Fin 3, i ≠ j → μ i ≠ μ j

def deltaMin (μ : Fin 3 → ℝ) : ℝ :=
  min (|μ 0 - μ 1|) (min (|μ 0 - μ 2|) (|μ 1 - μ 2|))

def deltaMax (μ : Fin 3 → ℝ) : ℝ :=
  max (|μ 0 - μ 1|) (max (|μ 0 - μ 2|) (|μ 1 - μ 2|))

def alphaConst (μ : Fin 3 → ℝ) : ℝ :=
  (deltaMin μ) ^ 2 / (12288 * (deltaMax μ) ^ 2)

def etaConst (μ : Fin 3 → ℝ) : ℝ :=
  (deltaMin μ) ^ 4 / (196608 * (deltaMax μ) ^ 2)

def horizonT0 (μ : Fin 3 → ℝ) : ℕ :=
  max (Nat.ceil (2 / alphaConst μ)) (Nat.ceil (2000000000 / (deltaMin μ) ^ 6))

lemma deltaMin_pos {μ : Fin 3 → ℝ} (hμ : DistinctMeans μ) : 0 < deltaMin μ := by
  unfold deltaMin
  refine lt_min (abs_pos.mpr (sub_ne_zero.mpr (hμ 0 1 (by decide))))
    (lt_min (abs_pos.mpr (sub_ne_zero.mpr (hμ 0 2 (by decide))))
      (abs_pos.mpr (sub_ne_zero.mpr (hμ 1 2 (by decide)))))

lemma deltaMin_le {μ : Fin 3 → ℝ} {i j : Fin 3} (hij : i ≠ j) :
    deltaMin μ ≤ |μ i - μ j| := by
  unfold deltaMin
  fin_cases i <;> fin_cases j <;> dsimp
  · exact absurd rfl hij
  · exact min_le_left _ _
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · rw [abs_sub_comm]; exact min_le_left _ _
  · exact absurd rfl hij
  · exact le_trans (min_le_right _ _) (min_le_right _ _)
  · rw [abs_sub_comm (μ 2)]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  · rw [abs_sub_comm (μ 2)]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  · exact absurd rfl hij

lemma le_deltaMax (μ : Fin 3 → ℝ) (i j : Fin 3) :
    |μ i - μ j| ≤ deltaMax μ := by
  unfold deltaMax
  have hnonneg : 0 ≤ max (|μ 0 - μ 1|) (max (|μ 0 - μ 2|) (|μ 1 - μ 2|)) :=
    le_trans (abs_nonneg _) (le_max_left _ _)
  fin_cases i <;> fin_cases j
  · simp [hnonneg]
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · rw [abs_sub_comm]; exact le_max_left _ _
  · simp [hnonneg]
  · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · rw [abs_sub_comm]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  · rw [abs_sub_comm]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  · simp [hnonneg]

lemma two_mul_deltaMin_le_deltaMax (μ : Fin 3 → ℝ) :
    2 * deltaMin μ ≤ deltaMax μ := by
  have h01_lo : deltaMin μ ≤ |μ 0 - μ 1| := deltaMin_le (by decide)
  have h02_lo : deltaMin μ ≤ |μ 0 - μ 2| := deltaMin_le (by decide)
  have h12_lo : deltaMin μ ≤ |μ 1 - μ 2| := deltaMin_le (by decide)
  have h01_hi : |μ 0 - μ 1| ≤ deltaMax μ := le_deltaMax μ 0 1
  have h02_hi : |μ 0 - μ 2| ≤ deltaMax μ := le_deltaMax μ 0 2
  have h12_hi : |μ 1 - μ 2| ≤ deltaMax μ := le_deltaMax μ 1 2
  rcases le_total (μ 0) (μ 1) with h01 | h10 <;>
  rcases le_total (μ 1) (μ 2) with h12 | h21 <;>
  rcases le_total (μ 0) (μ 2) with h02 | h20
  · rw [abs_of_nonpos (sub_nonpos.mpr h01)] at h01_lo
    rw [abs_of_nonpos (sub_nonpos.mpr h12)] at h12_lo
    rw [abs_of_nonpos (sub_nonpos.mpr h02)] at h02_hi
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h01)] at h01_lo
    rw [abs_of_nonpos (sub_nonpos.mpr h12)] at h12_lo
    rw [abs_of_nonneg (sub_nonneg.mpr h20)] at h02_hi
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h02)] at h02_lo
    rw [abs_of_nonneg (sub_nonneg.mpr h21)] at h12_lo
    rw [abs_of_nonpos (sub_nonpos.mpr h01)] at h01_hi
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h20)] at h02_lo
    rw [abs_of_nonpos (sub_nonpos.mpr h01)] at h01_lo
    rw [abs_of_nonneg (sub_nonneg.mpr h21)] at h12_hi
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h10)] at h01_lo
    rw [abs_of_nonpos (sub_nonpos.mpr h02)] at h02_lo
    rw [abs_of_nonpos (sub_nonpos.mpr h12)] at h12_hi
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h12)] at h12_lo
    rw [abs_of_nonneg (sub_nonneg.mpr h20)] at h02_lo
    rw [abs_of_nonneg (sub_nonneg.mpr h10)] at h01_hi
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h10)] at h01_lo
    rw [abs_of_nonneg (sub_nonneg.mpr h21)] at h12_lo
    rw [abs_of_nonpos (sub_nonpos.mpr h02)] at h02_hi
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h10)] at h01_lo
    rw [abs_of_nonneg (sub_nonneg.mpr h21)] at h12_lo
    rw [abs_of_nonneg (sub_nonneg.mpr h20)] at h02_hi
    linarith

lemma deltaMax_pos {μ : Fin 3 → ℝ} (hμ : DistinctMeans μ) : 0 < deltaMax μ := by
  linarith [deltaMin_pos hμ, two_mul_deltaMin_le_deltaMax μ]

lemma simpleLoss_le_deltaMax (μ : Fin 3 → ℝ) (j : Fin 3) :
    simpleLoss μ j ≤ deltaMax μ := by
  unfold simpleLoss
  have h1 : max3 μ ≤ μ j + deltaMax μ := max3_le fun i => by
    have h := le_deltaMax μ i j
    have habs := (abs_le.mp h).2
    linarith
  linarith

lemma alphaConst_pos {μ : Fin 3 → ℝ} (hμ : DistinctMeans μ) : 0 < alphaConst μ := by
  unfold alphaConst
  have hmin := deltaMin_pos hμ
  have hmax := deltaMax_pos hμ
  positivity

lemma etaConst_pos {μ : Fin 3 → ℝ} (hμ : DistinctMeans μ) : 0 < etaConst μ := by
  unfold etaConst
  have hmin := deltaMin_pos hμ
  have hmax := deltaMax_pos hμ
  positivity

lemma etaConst_eq {μ : Fin 3 → ℝ} :
    etaConst μ = alphaConst μ * (deltaMin μ) ^ 2 / 16 := by
  unfold etaConst alphaConst
  ring

lemma alphaConst_le {μ : Fin 3 → ℝ} (hμ : DistinctMeans μ) :
    alphaConst μ ≤ 1 / 49152 := by
  unfold alphaConst
  have hmin := deltaMin_pos hμ
  have hmax := deltaMax_pos hμ
  have h2 := two_mul_deltaMin_le_deltaMax μ
  have hsq : 4 * (deltaMin μ) ^ 2 ≤ (deltaMax μ) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma alphaConst_lt_one_div_72 {μ : Fin 3 → ℝ} (hμ : DistinctMeans μ) :
    alphaConst μ < 1 / 72 := by
  linarith [alphaConst_le hμ]

lemma sqrt_eta_div_alpha {μ : Fin 3 → ℝ} (hμ : DistinctMeans μ) :
    Real.sqrt (etaConst μ / alphaConst μ) = deltaMin μ / 4 := by
  have hα : alphaConst μ ≠ 0 := ne_of_gt (alphaConst_pos hμ)
  have hdiv : etaConst μ / alphaConst μ = (deltaMin μ / 4) ^ 2 := by
    rw [etaConst_eq]
    field_simp [hα]
    ring
  rw [hdiv, Real.sqrt_sq (by linarith [deltaMin_pos hμ])]

lemma sqrt_eta_div_beta_lt {μ : Fin 3 → ℝ} (hμ : DistinctMeans μ) :
    Real.sqrt (etaConst μ / (1 / 12 : ℝ)) < deltaMin μ / 4 := by
  rw [← sqrt_eta_div_alpha hμ]
  apply Real.sqrt_lt_sqrt (div_nonneg (le_of_lt (etaConst_pos hμ)) (by norm_num))
  have hη := etaConst_pos hμ
  have hα := alphaConst_pos hμ
  have hlt : alphaConst μ < 1 / 12 := by linarith [alphaConst_le hμ]
  exact div_lt_div_of_pos_left hη hα hlt

lemma step1_exponent_bound {μ : Fin 3 → ℝ} (hμ : DistinctMeans μ) :
    16 * alphaConst μ * (deltaMax μ) ^ 2 + 4 * etaConst μ < (deltaMin μ) ^ 2 / 384 := by
  have hmin := deltaMin_pos hμ
  have hmax := deltaMax_pos hμ
  have h2 := two_mul_deltaMin_le_deltaMax μ
  have hsq : 4 * (deltaMin μ) ^ 2 ≤ (deltaMax μ) ^ 2 := by nlinarith
  have h1 : 16 * alphaConst μ * (deltaMax μ) ^ 2 = (deltaMin μ) ^ 2 / 768 := by
    unfold alphaConst
    field_simp [ne_of_gt hmax]
    ring
  have h2' : 4 * etaConst μ ≤ (deltaMin μ) ^ 2 / 196608 := by
    unfold etaConst
    have hrew : 4 * ((deltaMin μ) ^ 4 / (196608 * (deltaMax μ) ^ 2)) =
        (4 * (deltaMin μ) ^ 4) / (196608 * (deltaMax μ) ^ 2) := by ring
    rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h4 : (deltaMin μ) ^ 4 = (deltaMin μ) ^ 2 * (deltaMin μ) ^ 2 := by ring
    nlinarith [sq_pos_of_pos hmin]
  have h3 : (deltaMin μ) ^ 2 / 196608 < (deltaMin μ) ^ 2 / 768 := by
    have hpos : 0 < (deltaMin μ) ^ 2 := sq_pos_of_pos hmin
    linarith
  linarith

lemma step1_horizon_bounds {μ : Fin 3 → ℝ} (hμ : DistinctMeans μ)
    {T : ℕ} (hT : horizonT0 μ ≤ T) :
    2 ≤ alphaConst μ * (T : ℝ) ∧
    98304 ≤ T ∧
    1 < (4 * Real.sqrt 2 * (T : ℝ) ^ 2)⁻¹ *
      Real.exp ((deltaMin μ) ^ 2 / 384 * (T : ℝ)) := by
  have hα := alphaConst_pos hμ
  have hmin := deltaMin_pos hμ
  have hT1 : Nat.ceil (2 / alphaConst μ) ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : Nat.ceil (2000000000 / (deltaMin μ) ^ 6) ≤ T := le_trans (le_max_right _ _) hT
  have h2_div : 2 / alphaConst μ ≤ (T : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hT1)
  have hαT : 2 ≤ alphaConst μ * (T : ℝ) := by
    rwa [div_le_iff₀ hα, mul_comm] at h2_div
  have hT_ge : 98304 ≤ T := by
    have hαle := alphaConst_le hμ
    have hTR : (98304 : ℝ) ≤ (T : ℝ) := by nlinarith
    exact_mod_cast hTR
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT_big : 2000000000 / (deltaMin μ) ^ 6 ≤ (T : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hT2)
  have hT_big' : (2000000000 : ℝ) ≤ (deltaMin μ) ^ 6 * (T : ℝ) := by
    rwa [div_le_iff₀ (by positivity), mul_comm] at hT_big
  set x : ℝ := (deltaMin μ) ^ 2 / 384 * (T : ℝ)
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hexp_gt : x ^ 3 / 6 < Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hx_pos) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at hsum
    have hpos1 : (0 : ℝ) < 1 + x + x ^ 2 / 2 := by positivity
    norm_num at hsum
    linarith
  have hconst_lt : 24 * Real.sqrt 2 * (384 : ℝ) ^ 3 < 2000000000 := by
    have hsq : (24 * Real.sqrt 2 * (384 : ℝ) ^ 3) ^ 2 < (2000000000 : ℝ) ^ 2 := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (24 * Real.sqrt 2 * (384 : ℝ) ^ 3) ^ 2
          = 24 ^ 2 * (Real.sqrt 2) ^ 2 * (384 : ℝ) ^ 6 := by ring
        _ = 24 ^ 2 * 2 * (384 : ℝ) ^ 6 := by rw [h2]
        _ < (2000000000 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hden_pos : 0 < 4 * Real.sqrt 2 * (T : ℝ) ^ 2 := by positivity
  have hstep1 : x ^ 3 / (24 * Real.sqrt 2 * (T : ℝ) ^ 2) <
      (4 * Real.sqrt 2 * (T : ℝ) ^ 2)⁻¹ * Real.exp x := by
    rw [← div_eq_inv_mul, div_lt_div_iff₀ (by positivity) hden_pos]
    have heq : x ^ 3 * (4 * Real.sqrt 2 * (T : ℝ) ^ 2) =
        (x ^ 3 / 6) * (24 * Real.sqrt 2 * (T : ℝ) ^ 2) := by ring
    rw [heq]
    exact mul_lt_mul_of_pos_right hexp_gt (by positivity)
  have hstep2 : 1 < x ^ 3 / (24 * Real.sqrt 2 * (T : ℝ) ^ 2) := by
    have heq : x ^ 3 / (24 * Real.sqrt 2 * (T : ℝ) ^ 2) =
        ((deltaMin μ) ^ 6 * (T : ℝ)) / (24 * Real.sqrt 2 * (384 : ℝ) ^ 3) := by
      dsimp [x]
      have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hsq2, ne_of_gt hT_pos]
    rw [heq, one_lt_div (by positivity)]
    linarith
  exact ⟨hαT, hT_ge, lt_trans hstep2 hstep1⟩

-- Section 18: Step 2 — Sample Mean Law and Concentration Event E_T(η)

lemma pi_gaussian_sum_law (m : ℝ) :
    ∀ n : ℕ,
      (Measure.pi (fun _ : Fin n => gaussianReal m 1)).map
        (fun v : Fin n → ℝ => ∑ k : Fin n, v k) =
        gaussianReal ((n : ℝ) * m) (n : ℝ≥0)
  | 0 => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_mul,
        gaussianReal_zero_var]
      rw [Measure.map_const, measure_univ, one_smul]
  | n + 1 => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hmp := measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) => gaussianReal m 1) 0
      have hcomp : (fun v : Fin (n + 1) → ℝ => ∑ k : Fin (n + 1), v k) =
          (fun p : ℝ × ℝ => p.1 + p.2) ∘
          (Prod.map id (fun w : Fin n → ℝ => ∑ j : Fin n, w j)) ∘ e := by
        ext v
        simp only [Function.comp_apply, e,
          MeasurableEquiv.piFinSuccAbove_apply, Fin.sum_univ_succ]
        rfl
      have hm_sum : Measurable (fun w : Fin n → ℝ => ∑ j : Fin n, w j) :=
        Finset.measurable_sum _ fun j _ => measurable_pi_apply j
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_map (by fun_prop) e.measurable, hmp.map_eq,
        ← Measure.map_prod_map _ _ measurable_id hm_sum, Measure.map_id,
        pi_gaussian_sum_law m n]
      change (gaussianReal m 1) ∗ (gaussianReal ((n : ℝ) * m) (n : ℝ≥0)) =
        gaussianReal (((n + 1 : ℕ) : ℝ) * m) ((n + 1 : ℕ) : ℝ≥0)
      rw [gaussianReal_conv_gaussianReal]
      congr 1
      · push_cast; ring
      · push_cast; ring

lemma streamLaw_map_prefix (μ : Fin 3 → ℝ) (i : Fin 3) (n : ℕ) :
    (streamLaw μ).map (fun ω (k : Fin n) => ω (i, k.val)) =
      Measure.pi (fun _ : Fin n => gaussianReal (μ i) 1) := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hmeas : Measurable (fun ω : StreamSpace => fun k : Fin n => ω (i, k.val)) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply (i, k.val)
  rw [Measure.map_apply hmeas (.univ_pi hs)]
  let I : Finset (Fin 3 × ℕ) := Finset.univ.image (fun k : Fin n => (i, k.val))
  let t : (Fin 3 × ℕ) → Set ℝ := fun p => if h : p.2 < n then s ⟨p.2, h⟩ else Set.univ
  have hpre : (fun ω : StreamSpace => fun k : Fin n => ω (i, k.val)) ⁻¹'
      (Set.univ.pi s) = (I : Set (Fin 3 × ℕ)).pi t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Finset.mem_coe,
      Finset.mem_image, I, t]
    constructor
    · rintro h p ⟨k, -, rfl⟩
      simp only [k.isLt, ↓reduceDIte, Fin.eta]
      exact h k
    · intro h k
      have hk := h (i, k.val) ⟨k, Finset.mem_univ k, rfl⟩
      simpa only [k.isLt, ↓reduceDIte, Fin.eta] using hk
  rw [hpre]
  have ht_meas : ∀ p ∈ I, MeasurableSet (t p) := fun p _ => by
    dsimp [t]
    split_ifs with h
    · exact hs ⟨p.2, h⟩
    · exact MeasurableSet.univ
  unfold streamLaw
  rw [Measure.infinitePi_pi _ ht_meas]
  have hinj : Function.Injective (fun k : Fin n => (i, k.val)) := fun a b hab => by
    exact Fin.ext (Prod.mk.inj hab).2
  rw [Finset.prod_image (fun a _ b _ h => hinj h)]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [t, k.isLt, ↓reduceDIte, Fin.eta]

lemma streamLaw_map_sampleMean_err (μ : Fin 3 → ℝ) (i : Fin 3) {n : ℕ} (hn : 1 ≤ n) :
    (streamLaw μ).map (fun ω : StreamSpace => Real.sqrt (n : ℝ) * (sampleMean ω i n - μ i)) =
      gaussianReal 0 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hcomp : (fun ω : StreamSpace => Real.sqrt (n : ℝ) * (sampleMean ω i n - μ i)) =
      (fun z : ℝ => z + -(Real.sqrt (n : ℝ) * μ i)) ∘
      (fun y : ℝ => (Real.sqrt (n : ℝ))⁻¹ * y) ∘
      (fun v : Fin n → ℝ => ∑ k : Fin n, v k) ∘
      (fun ω : StreamSpace => fun k : Fin n => ω (i, k.val)) := by
    ext ω
    simp only [Function.comp_apply, sampleMean]
    have hsum : ∑ k ∈ Finset.range n, ω (i, k) = ∑ k : Fin n, ω (i, k.val) :=
      (Fin.sum_univ_eq_sum_range (fun k => ω (i, k)) n).symm
    rw [hsum]
    have hsq : Real.sqrt (n : ℝ) / (n : ℝ) = (Real.sqrt (n : ℝ))⁻¹ := by
      have hmul : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hn_pos)
      field_simp [ne_of_gt hsq_pos, ne_of_gt hn_pos]
      linarith
    calc Real.sqrt (n : ℝ) * ((∑ k : Fin n, ω (i, k.val)) / (n : ℝ) - μ i)
        = (Real.sqrt (n : ℝ) / (n : ℝ)) * (∑ k : Fin n, ω (i, k.val)) + -(Real.sqrt (n : ℝ) * μ i) := by
          ring
      _ = (Real.sqrt (n : ℝ))⁻¹ * (∑ k : Fin n, ω (i, k.val)) + -(Real.sqrt (n : ℝ) * μ i) := by
          rw [hsq]
  have hm1 : Measurable (fun ω : StreamSpace => fun k : Fin n => ω (i, k.val)) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply (i, k.val)
  have hm2 : Measurable (fun v : Fin n → ℝ => ∑ k : Fin n, v k) :=
    Finset.measurable_sum _ fun k _ => measurable_pi_apply k
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (hm2.comp hm1),
    ← Measure.map_map hm2 hm1, streamLaw_map_prefix, pi_gaussian_sum_law,
    gaussianReal_map_const_mul, gaussianReal_map_add_const]
  congr 1
  · field_simp [ne_of_gt hsq_pos]
    rw [Real.sq_sqrt (le_of_lt hn_pos)]
    ring
  · apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_natCast, NNReal.coe_one, inv_pow,
      Real.sq_sqrt (le_of_lt hn_pos)]
    exact inv_mul_cancel₀ (ne_of_gt hn_pos)

def goodEvent (μ : Fin 3 → ℝ) (T : ℕ) : Set StreamSpace :=
  {ω | ∀ i : Fin 3, ∀ n ∈ Finset.Icc 1 T,
    (n : ℝ) * (sampleMean ω i n - μ i) ^ 2 ≤ etaConst μ * (T : ℝ)}

lemma measurableSet_goodEvent (μ : Fin 3 → ℝ) (T : ℕ) :
    MeasurableSet (goodEvent μ T) := by
  have heq : goodEvent μ T =
      ⋂ i : Fin 3, ⋂ n ∈ Finset.Icc 1 T,
        {ω : StreamSpace | (n : ℝ) * (sampleMean ω i n - μ i) ^ 2 ≤ etaConst μ * (T : ℝ)} := by
    ext ω
    simp only [goodEvent, Set.mem_setOf_eq, Set.mem_iInter]
  rw [heq]
  refine MeasurableSet.iInter fun i => MeasurableSet.biInter (Finset.countable_toSet _) fun n _ => ?_
  have hm : Measurable (fun ω : StreamSpace => (n : ℝ) * (sampleMean ω i n - μ i) ^ 2) :=
    ((measurable_sampleMean i n).sub measurable_const).pow_const 2 |>.const_mul (n : ℝ)
  exact measurableSet_le hm measurable_const

lemma streamLaw_goodEvent_compl_le {μ : Fin 3 → ℝ} (hμ : DistinctMeans μ) (T : ℕ) :
    streamLaw μ (goodEvent μ T)ᶜ ≤
      ENNReal.ofReal (3 * (T : ℝ) * Real.exp (-(etaConst μ / 2) * (T : ℝ))) := by
  have hcompl : (goodEvent μ T)ᶜ =
      ⋃ i : Fin 3, ⋃ n ∈ Finset.Icc 1 T,
        {ω : StreamSpace | etaConst μ * (T : ℝ) < (n : ℝ) * (sampleMean ω i n - μ i) ^ 2} := by
    ext ω
    simp only [Set.mem_compl_iff, goodEvent, Set.mem_setOf_eq, not_forall, not_le, Set.mem_iUnion,
      exists_prop]
  rw [hcompl]
  have hη : 0 ≤ etaConst μ * (T : ℝ) := mul_nonneg (le_of_lt (etaConst_pos hμ)) (Nat.cast_nonneg T)
  set u : ℝ := Real.sqrt (etaConst μ * (T : ℝ))
  have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = etaConst μ * (T : ℝ) := Real.sq_sqrt hη
  have hpair : ∀ (i : Fin 3) (n : ℕ), n ∈ Finset.Icc 1 T →
      streamLaw μ {ω : StreamSpace | etaConst μ * (T : ℝ) < (n : ℝ) * (sampleMean ω i n - μ i) ^ 2} ≤
        ENNReal.ofReal (Real.exp (-(etaConst μ / 2) * (T : ℝ))) := by
    intro i n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hset : {ω : StreamSpace | etaConst μ * (T : ℝ) < (n : ℝ) * (sampleMean ω i n - μ i) ^ 2} =
        (fun ω : StreamSpace => Real.sqrt (n : ℝ) * (sampleMean ω i n - μ i)) ⁻¹'
          {x : ℝ | u < |x|} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_preimage]
      have hsq_eq : (Real.sqrt (n : ℝ) * (sampleMean ω i n - μ i)) ^ 2 =
          (n : ℝ) * (sampleMean ω i n - μ i) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
      rw [← hu_sq, ← hsq_eq, ← sq_abs (Real.sqrt (n : ℝ) * (sampleMean ω i n - μ i))]
      constructor
      · intro h
        by_contra hle
        push_neg at hle
        have := sq_le_sq' (by linarith [abs_nonneg (Real.sqrt (n : ℝ) * (sampleMean ω i n - μ i))]) hle
        linarith
      · intro h
        exact pow_lt_pow_left₀ h hu_nonneg (by norm_num)
    rw [hset]
    have hm : Measurable (fun ω : StreamSpace => Real.sqrt (n : ℝ) * (sampleMean ω i n - μ i)) :=
      ((measurable_sampleMean i n).sub measurable_const).const_mul _
    have hs : MeasurableSet {x : ℝ | u < |x|} := measurableSet_lt measurable_const measurable_abs
    rw [← Measure.map_apply hm hs, streamLaw_map_sampleMean_err μ i hn1]
    have hexp_eq : -u ^ 2 / 2 = -(etaConst μ / 2) * (T : ℝ) := by rw [hu_sq]; ring
    rw [← hexp_eq]
    exact gaussianReal_abs_gt_le hu_nonneg
  calc streamLaw μ (⋃ i : Fin 3, ⋃ n ∈ Finset.Icc 1 T,
          {ω : StreamSpace | etaConst μ * (T : ℝ) < (n : ℝ) * (sampleMean ω i n - μ i) ^ 2})
      ≤ ∑ i : Fin 3, streamLaw μ (⋃ n ∈ Finset.Icc 1 T,
          {ω : StreamSpace | etaConst μ * (T : ℝ) < (n : ℝ) * (sampleMean ω i n - μ i) ^ 2}) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ i : Fin 3, ∑ n ∈ Finset.Icc 1 T,
          streamLaw μ {ω : StreamSpace | etaConst μ * (T : ℝ) < (n : ℝ) * (sampleMean ω i n - μ i) ^ 2} :=
        Finset.sum_le_sum fun i _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ _i : Fin 3, ∑ _n ∈ Finset.Icc 1 T,
          ENNReal.ofReal (Real.exp (-(etaConst μ / 2) * (T : ℝ))) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun n hn => hpair i n hn
    _ = ENNReal.ofReal (3 * (T : ℝ) * Real.exp (-(etaConst μ / 2) * (T : ℝ))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul]
        have hnonneg : 0 ≤ Real.exp (-(etaConst μ / 2) * (T : ℝ)) := le_of_lt (Real.exp_pos _)
        rw [← ENNReal.ofReal_natCast 3, ← ENNReal.ofReal_natCast T,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast; ring

lemma goodEvent_mean_err {μ : Fin 3 → ℝ} {T : ℕ} (hT : 3 ≤ T) {ω : StreamSpace}
    (hω : ω ∈ goodEvent μ T) {k : ℕ} (hk : k ≤ T - 3) (i : Fin 3) :
    |(runBayes T ω k).1 i - μ i| ≤
      Real.sqrt (etaConst μ * (T : ℝ) / ((runBayes T ω k).2 i : ℝ)) := by
  set n : ℕ := ((runBayes T ω k).2 i : ℕ)
  have hn1 : 1 ≤ n := ((runBayes T ω k).2 i).one_le
  have hn_le : n ≤ T := by
    have hsum := runBayes_sum_counts T ω k
    have hi : n ≤ ∑ j : Fin 3, ((runBayes T ω k).2 j : ℕ) :=
      Finset.single_le_sum (f := fun j : Fin 3 => ((runBayes T ω k).2 j : ℕ))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hmem : n ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hn1, hn_le⟩
  have hbound := hω i n hmem
  rw [runBayes_mean_eq_sampleMean]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq : (sampleMean ω i n - μ i) ^ 2 ≤ etaConst μ * (T : ℝ) / (n : ℝ) := by
    rwa [le_div_iff₀ hn_pos, mul_comm]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

-- Section 19: Step 3 — Late-Window Starvation Exclusion on E_T(η)

lemma runBayes_counts_diff_le (T : ℕ) (ω : StreamSpace) (a : Fin 3) :
    ∀ k m : ℕ, k ≤ m → ((runBayes T ω m).2 a : ℕ) ≤ ((runBayes T ω k).2 a : ℕ) + (m - k)
  | k, 0, hkm => by
      have hk : k = 0 := Nat.eq_zero_of_le_zero hkm
      subst hk; omega
  | k, m + 1, hkm => by
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · omega
      · have ih := runBayes_counts_diff_le T ω a k m (Nat.le_of_lt_succ hlt)
        have hstep : ((runBayes T ω (m + 1)).2 a : ℕ) ≤ ((runBayes T ω m).2 a : ℕ) + 1 := by
          simp only [runBayes, bayesStep]
          by_cases h : a = optimalAction (T - 4 - m) (runBayes T ω m).1 (runBayes T ω m).2
          · rw [h, incCount_same]; simp
          · rw [incCount_ne _ h]; omega
        omega

lemma runBayes_counts_eq_one_add_card (T : ℕ) (ω : StreamSpace) (Z : Fin 3) :
    ∀ m : ℕ,
      ((runBayes T ω m).2 Z : ℕ) =
        1 + ((Finset.range m).filter (fun k =>
          optimalAction (T - 4 - k) (runBayes T ω k).1 (runBayes T ω k).2 = Z)).card
  | 0 => by simp [runBayes, initState]
  | m + 1 => by
      rw [Finset.range_add_one, Finset.filter_insert]
      simp only [runBayes, bayesStep]
      by_cases h : optimalAction (T - 4 - m) (runBayes T ω m).1 (runBayes T ω m).2 = Z
      · rw [if_pos h, Finset.card_insert_of_notMem (by simp), h, incCount_same]
        have ih := runBayes_counts_eq_one_add_card T ω Z m
        simp only [PNat.add_coe, PNat.val_ofNat]
        omega
      · rw [if_neg h, incCount_ne _ (Ne.symm h)]
        exact runBayes_counts_eq_one_add_card T ω Z m

lemma fin3_mem_triple {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) (j : Fin 3) :
    j = X ∨ j = Y ∨ j = Z := by
  fin_cases X <;> fin_cases Y <;> fin_cases Z <;> fin_cases j <;> simp_all

lemma exists_min_count_triple (μ : Fin 3 → ℝ) (hμ : DistinctMeans μ) (N : Counts) :
    ∃ X Y Z : Fin 3,
      X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧
      N Z ≤ N X ∧ N Z ≤ N Y ∧ μ Y < μ X := by
  have hmin : ∃ Z : Fin 3, ∀ i : Fin 3, N Z ≤ N i := by
    rcases le_total (N 0) (N 1) with h01 | h10
    · rcases le_total (N 0) (N 2) with h02 | h20
      · exact ⟨0, fun i => by fin_cases i <;> dsimp <;> first | exact le_rfl | assumption⟩
      · exact ⟨2, fun i => by fin_cases i <;> dsimp <;> [exact h20; exact le_trans h20 h01; exact le_rfl]⟩
    · rcases le_total (N 1) (N 2) with h12 | h21
      · exact ⟨1, fun i => by fin_cases i <;> dsimp <;> first | exact le_rfl | assumption⟩
      · exact ⟨2, fun i => by fin_cases i <;> dsimp <;> [exact le_trans h21 h10; exact h21; exact le_rfl]⟩
  obtain ⟨Z, hZ⟩ := hmin
  obtain ⟨A, B, hZA, hZB, hAB, -⟩ := exists_complement_arms Z
  rcases lt_or_gt_of_ne (hμ A B hAB) with hlt | hgt
  · exact ⟨B, A, Z, hAB.symm, hZB.symm, hZA.symm, hZ B, hZ A, hlt⟩
  · exact ⟨A, B, Z, hAB, hZA.symm, hZB.symm, hZ A, hZ B, hgt⟩

lemma step_pulls_Z_of_bounds {μ : Fin 3 → ℝ} (hμ : DistinctMeans μ)
    {T r : ℕ} (hT : horizonT0 μ ≤ T)
    {m : Fin 3 → ℝ} {N : Counts}
    {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) (hμYX : μ Y < μ X)
    (hNXk_gt : (T : ℝ) / 12 < (N X : ℝ))
    (hNYk_gt : (T : ℝ) / 12 < (N Y : ℝ))
    (hNZk_lt_αT : (N Z : ℝ) < alphaConst μ * (T : ℝ))
    (hNZk_le_R : (N Z : ℕ) ≤ r + 1)
    (hRR_le : ((r + 1 : ℕ) : ℝ) ≤ 2 * alphaConst μ * (T : ℝ))
    (hmX_raw : |m X - μ X| ≤ Real.sqrt (etaConst μ * (T : ℝ) / (N X : ℝ)))
    (hmY_raw : |m Y - μ Y| ≤ Real.sqrt (etaConst μ * (T : ℝ) / (N Y : ℝ)))
    (hmZ_err : |m Z - μ Z| ≤ Real.sqrt (etaConst μ * (T : ℝ) / (N Z : ℝ))) :
    optimalAction r m N = Z := by
  obtain ⟨_, hT_ge, hexp_gt⟩ := step1_horizon_bounds hμ hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hα_pos := alphaConst_pos hμ
  have hα_lt := alphaConst_lt_one_div_72 hμ
  have hmin_pos := deltaMin_pos hμ
  have hmax_pos := deltaMax_pos hμ
  have h2min := two_mul_deltaMin_le_deltaMax μ
  have hNZk_pos : (0 : ℝ) < (N Z : ℝ) := Nat.cast_pos.mpr (N Z).pos
  have hR_real_le : (r : ℝ) + 1 ≤ 2 * alphaConst μ * (T : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using hRR_le
  have hcount_half : 2 * ((N Z : ℕ) + (r + 1)) ≤ (N X : ℕ) := by
    have hlt : 2 * ((N Z : ℝ) + ((r : ℝ) + 1)) < (N X : ℝ) := by
      nlinarith only [hNZk_lt_αT, hR_real_le, hα_lt, hNXk_gt, hT_pos]
    have hlt' : ((2 * ((N Z : ℕ) + (r + 1)) : ℕ) : ℝ) < (N X : ℝ) := by
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hlt
    exact_mod_cast le_of_lt hlt'
  have hNZR_lt_T : (N Z : ℝ) + ((r : ℝ) + 1) < (T : ℝ) := by
    nlinarith only [hNZk_lt_αT, hR_real_le, hα_lt, hT_pos]
  let σ : Equiv.Perm (Fin 3) := permOfTriple X Y Z hXY hXZ hYZ
  have hmX_err : |m X - μ X| < deltaMin μ / 4 := by
    have h2 : etaConst μ * (T : ℝ) / (N X : ℝ) < etaConst μ / (1 / 12 : ℝ) := by
      have hη := etaConst_pos hμ
      have hinv : 1 / (N X : ℝ) < 1 / ((T : ℝ) / 12) :=
        one_div_lt_one_div_of_lt (by positivity) hNXk_gt
      have hmul := mul_lt_mul_of_pos_left hinv (mul_pos hη hT_pos)
      have hl : etaConst μ * (T : ℝ) * (1 / (N X : ℝ)) = etaConst μ * (T : ℝ) / (N X : ℝ) := by ring
      have hr : etaConst μ * (T : ℝ) * (1 / ((T : ℝ) / 12)) = etaConst μ / (1 / 12 : ℝ) := by
        field_simp [ne_of_gt hT_pos]
      linarith only [hmul, hl, hr]
    exact lt_of_le_of_lt hmX_raw (lt_trans
      (Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg (le_of_lt (etaConst_pos hμ)) (le_of_lt hT_pos))
        (Nat.cast_nonneg _)) h2)
      (sqrt_eta_div_beta_lt hμ))
  have hmY_err : |m Y - μ Y| < deltaMin μ / 4 := by
    have h2 : etaConst μ * (T : ℝ) / (N Y : ℝ) < etaConst μ / (1 / 12 : ℝ) := by
      have hη := etaConst_pos hμ
      have hinv : 1 / (N Y : ℝ) < 1 / ((T : ℝ) / 12) :=
        one_div_lt_one_div_of_lt (by positivity) hNYk_gt
      have hmul := mul_lt_mul_of_pos_left hinv (mul_pos hη hT_pos)
      have hl : etaConst μ * (T : ℝ) * (1 / (N Y : ℝ)) = etaConst μ * (T : ℝ) / (N Y : ℝ) := by ring
      have hr : etaConst μ * (T : ℝ) * (1 / ((T : ℝ) / 12)) = etaConst μ / (1 / 12 : ℝ) := by
        field_simp [ne_of_gt hT_pos]
      linarith only [hmul, hl, hr]
    exact lt_of_le_of_lt hmY_raw (lt_trans
      (Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg (le_of_lt (etaConst_pos hμ)) (le_of_lt hT_pos))
        (Nat.cast_nonneg _)) h2)
      (sqrt_eta_div_beta_lt hμ))
  have hμXY_gap : deltaMin μ ≤ μ X - μ Y := by
    have h := deltaMin_le (μ := μ) hXY
    rwa [abs_of_pos (sub_pos.mpr hμYX)] at h
  have hmXY_sep : deltaMin μ / 2 ≤ (m ∘ σ) 0 - (m ∘ σ) 1 := by
    simp only [Function.comp_apply, σ, permOfTriple_zero, permOfTriple_one]
    have hX := abs_lt.mp hmX_err
    have hY := abs_lt.mp hmY_err
    linarith only [hμXY_gap, hX.1, hY.2]
  have hdom_le : domErr (m ∘ σ) (N ∘ σ) ≤
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-((deltaMin μ) ^ 2 / 192) * (T : ℝ)) := by
    have h1 := domErr_le_exp (m := m ∘ σ) (N := N ∘ σ) (d := deltaMin μ / 2)
      (by linarith only [hmin_pos]) hmXY_sep
    refine le_trans h1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have hs2_lt : (postVar ((N ∘ σ) 0) : ℝ) + (postVar ((N ∘ σ) 1) : ℝ) < 24 / (T : ℝ) := by
      simp only [Function.comp_apply, σ, permOfTriple_zero, permOfTriple_one, postVar_coe]
      have hX : 1 / (N X : ℝ) < 12 / (T : ℝ) := by
        rw [div_lt_div_iff₀ (Nat.cast_pos.mpr (N X).pos) hT_pos]; linarith only [hNXk_gt]
      have hY : 1 / (N Y : ℝ) < 12 / (T : ℝ) := by
        rw [div_lt_div_iff₀ (Nat.cast_pos.mpr (N Y).pos) hT_pos]; linarith only [hNYk_gt]
      have h12 : 12 / (T : ℝ) + 12 / (T : ℝ) = 24 / (T : ℝ) := by ring
      linarith only [hX, hY, h12]
    have hs2_pos : 0 < (postVar ((N ∘ σ) 0) : ℝ) + (postVar ((N ∘ σ) 1) : ℝ) :=
      add_pos (postVar_pos _) (postVar_pos _)
    have hdiv_ge : (deltaMin μ / 2) ^ 2 / (2 * (24 / (T : ℝ))) ≤
        (deltaMin μ / 2) ^ 2 / (2 * ((postVar ((N ∘ σ) 0) : ℝ) + (postVar ((N ∘ σ) 1) : ℝ))) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hs2_lt])
    have hsimp : (deltaMin μ / 2) ^ 2 / (2 * (24 / (T : ℝ))) = (deltaMin μ) ^ 2 / 192 * (T : ℝ) := by
      field_simp [ne_of_gt hT_pos]; ring
    have hneg1 : -(deltaMin μ / 2) ^ 2 / (2 * ((postVar ((N ∘ σ) 0) : ℝ) + (postVar ((N ∘ σ) 1) : ℝ))) =
        -((deltaMin μ / 2) ^ 2 / (2 * ((postVar ((N ∘ σ) 0) : ℝ) + (postVar ((N ∘ σ) 1) : ℝ)))) := by
      ring
    have hneg2 : -((deltaMin μ) ^ 2 / 192) * (T : ℝ) = -((deltaMin μ) ^ 2 / 192 * (T : ℝ)) := by ring
    linarith only [hdiv_ge, hsimp, hneg1, hneg2]
  have hδ_le : |(m ∘ σ) 0 - (m ∘ σ) 2| ≤
      2 * deltaMax μ + Real.sqrt (etaConst μ * (T : ℝ) / (N Z : ℝ)) := by
    simp only [Function.comp_apply, σ, permOfTriple_zero, permOfTriple_two]
    have htri : |m X - m Z| ≤ |m X - μ X| + |μ X - μ Z| + |m Z - μ Z| := by
      have h1 : m X - m Z = (m X - μ X) + (μ X - μ Z) + -(m Z - μ Z) := by ring
      rw [h1]
      calc |(m X - μ X) + (μ X - μ Z) + -(m Z - μ Z)|
          ≤ |(m X - μ X) + (μ X - μ Z)| + |-(m Z - μ Z)| := abs_add_le _ _
        _ ≤ (|m X - μ X| + |μ X - μ Z|) + |m Z - μ Z| := by
            rw [abs_neg]; linarith only [abs_add_le (m X - μ X) (μ X - μ Z)]
    have hμXZ := le_deltaMax μ X Z
    linarith only [htri, hmX_err, hμXZ, hmZ_err, h2min, hmin_pos]
  have hexp_two :
      (|(m ∘ σ) 0 - (m ∘ σ) 2|) ^ 2 * ((N ∘ σ) 2 : ℝ) * (((N ∘ σ) 2 : ℝ) + (r + 1 : ℝ)) /
        (r + 1 : ℝ) < (deltaMin μ) ^ 2 / 384 * (T : ℝ) := by
    simp only [Function.comp_apply, σ, permOfTriple_two]
    have hR_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hfrac_le : ((N Z : ℝ) + ((r : ℝ) + 1)) / ((r : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ hR_pos]
      have hNZR : (N Z : ℝ) ≤ (r : ℝ) + 1 := by
        have h1 : ((N Z : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast hNZk_le_R
        simpa [Nat.cast_add, Nat.cast_one] using h1
      linarith only [hNZR]
    have hδ_sq : (|(m ∘ σ) 0 - (m ∘ σ) 2|) ^ 2 ≤
        8 * (deltaMax μ) ^ 2 + 2 * (etaConst μ * (T : ℝ) / (N Z : ℝ)) := by
      set u := 2 * deltaMax μ
      set w := Real.sqrt (etaConst μ * (T : ℝ) / (N Z : ℝ))
      have hsq1 : (|(m ∘ σ) 0 - (m ∘ σ) 2|) ^ 2 ≤ (u + w) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hδ_le 2
      have hsq2 : (u + w) ^ 2 ≤ 2 * u ^ 2 + 2 * w ^ 2 := by nlinarith only [sq_nonneg (u - w)]
      have hw2 : w ^ 2 = etaConst μ * (T : ℝ) / (N Z : ℝ) :=
        Real.sq_sqrt (div_nonneg (mul_nonneg (le_of_lt (etaConst_pos hμ)) (le_of_lt hT_pos))
          (le_of_lt hNZk_pos))
      have hu2 : u ^ 2 = 4 * (deltaMax μ) ^ 2 := by dsimp [u]; ring
      linarith only [hsq1, hsq2, hw2, hu2]
    have hstep1 :
        (|(m ∘ σ) 0 - (m ∘ σ) 2|) ^ 2 * (N Z : ℝ) * ((N Z : ℝ) + ((r : ℝ) + 1)) / ((r : ℝ) + 1) ≤
          2 * (N Z : ℝ) * (|(m ∘ σ) 0 - (m ∘ σ) 2|) ^ 2 := by
      have heq : (|(m ∘ σ) 0 - (m ∘ σ) 2|) ^ 2 * (N Z : ℝ) * ((N Z : ℝ) + ((r : ℝ) + 1)) / ((r : ℝ) + 1) =
          ((|(m ∘ σ) 0 - (m ∘ σ) 2|) ^ 2 * (N Z : ℝ)) * (((N Z : ℝ) + ((r : ℝ) + 1)) / ((r : ℝ) + 1)) := by
        ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left hfrac_le
        (mul_nonneg (sq_nonneg |(m ∘ σ) 0 - (m ∘ σ) 2|) (le_of_lt hNZk_pos))
      linarith only [hmul]
    have hstep2 :
        2 * (N Z : ℝ) * (|(m ∘ σ) 0 - (m ∘ σ) 2|) ^ 2 <
          (16 * alphaConst μ * (deltaMax μ) ^ 2 + 4 * etaConst μ) * (T : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hδ_sq (show 0 ≤ 2 * (N Z : ℝ) by linarith only [hNZk_pos])
      have hsimp : 2 * (N Z : ℝ) * (8 * (deltaMax μ) ^ 2 + 2 * (etaConst μ * (T : ℝ) / (N Z : ℝ))) =
          16 * (N Z : ℝ) * (deltaMax μ) ^ 2 + 4 * etaConst μ * (T : ℝ) := by
        field_simp [ne_of_gt hNZk_pos]; ring
      have hlt_NZ : 16 * (N Z : ℝ) * (deltaMax μ) ^ 2 <
          16 * alphaConst μ * (deltaMax μ) ^ 2 * (T : ℝ) := by
        have h1 := mul_lt_mul_of_pos_right hNZk_lt_αT (show 0 < 16 * (deltaMax μ) ^ 2 by positivity)
        linarith only [h1]
      linarith only [hmul, hsimp, hlt_NZ]
    have hstep3 :
        (16 * alphaConst μ * (deltaMax μ) ^ 2 + 4 * etaConst μ) * (T : ℝ) <
          (deltaMin μ) ^ 2 / 384 * (T : ℝ) :=
      mul_lt_mul_of_pos_right (step1_exponent_bound hμ) hT_pos
    simp only [Function.comp_apply, σ, permOfTriple_zero, permOfTriple_two] at hstep1 hstep2 ⊢
    linarith only [hstep1, hstep2, hstep3]
  have hbeat : ∀ a : Fin 3, a = 0 ∨ a = 1 →
      bellmanWarm r a (m ∘ σ) (N ∘ σ) < bellmanWarm r 2 (m ∘ σ) (N ∘ σ) := by
    intro a ha
    have hm_lo := two_arm_margin_lower_bound r (m ∘ σ) (N ∘ σ)
      (by simpa [σ] using hcount_half) a ha
    have hT_sq : ((N ∘ σ) 2 : ℝ) + ((r : ℝ) + 1) ≤ (T : ℝ) := by
      simpa [σ] using le_of_lt hNZR_lt_T
    have hden_le :
        (4 * Real.sqrt (2 * Real.pi) * (T : ℝ) ^ 2)⁻¹ ≤
          (4 * Real.sqrt (2 * Real.pi) * (((N ∘ σ) 2 : ℝ) + ((r : ℝ) + 1)) ^ 2)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      have hsq : (((N ∘ σ) 2 : ℝ) + ((r : ℝ) + 1)) ^ 2 ≤ (T : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hT_sq 2
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hexp_le :
        Real.exp (-((deltaMin μ) ^ 2 / 384 * (T : ℝ))) ≤
          Real.exp (-((|(m ∘ σ) 0 - (m ∘ σ) 2|) ^ 2 * ((N ∘ σ) 2 : ℝ) *
            (((N ∘ σ) 2 : ℝ) + ((r : ℝ) + 1)) / ((r : ℝ) + 1))) :=
      Real.exp_le_exp.mpr (by linarith only [hexp_two])
    have htwo_ge :
        (4 * Real.sqrt (2 * Real.pi) * (T : ℝ) ^ 2)⁻¹ *
            Real.exp (-((deltaMin μ) ^ 2 / 384 * (T : ℝ))) ≤
          bellmanWTwoArm r 2 (m ∘ σ) (N ∘ σ) - bellmanWTwoArm r a (m ∘ σ) (N ∘ σ) := by
      calc (4 * Real.sqrt (2 * Real.pi) * (T : ℝ) ^ 2)⁻¹ *
              Real.exp (-((deltaMin μ) ^ 2 / 384 * (T : ℝ)))
          ≤ (4 * Real.sqrt (2 * Real.pi) * (((N ∘ σ) 2 : ℝ) + ((r : ℝ) + 1)) ^ 2)⁻¹ *
              Real.exp (-((|(m ∘ σ) 0 - (m ∘ σ) 2|) ^ 2 * ((N ∘ σ) 2 : ℝ) *
                (((N ∘ σ) 2 : ℝ) + ((r : ℝ) + 1)) / ((r : ℝ) + 1))) :=
            mul_le_mul hden_le hexp_le (by positivity) (by positivity)
        _ ≤ bellmanWTwoArm r 2 (m ∘ σ) (N ∘ σ) - bellmanWTwoArm r a (m ∘ σ) (N ∘ σ) := hm_lo
    have hsand2 := two_arm_sandwich_arm r 2 (m ∘ σ) (N ∘ σ)
    have hsanda := two_arm_sandwich_arm r a (m ∘ σ) (N ∘ σ)
    have hgap_pos :
        domErr (m ∘ σ) (N ∘ σ) <
          (4 * Real.sqrt (2 * Real.pi) * (T : ℝ) ^ 2)⁻¹ *
            Real.exp (-((deltaMin μ) ^ 2 / 384 * (T : ℝ))) := by
      refine lt_of_le_of_lt hdom_le ?_
      have hfac :
          (4 * Real.sqrt (2 * Real.pi) * (T : ℝ) ^ 2)⁻¹ *
              Real.exp (-((deltaMin μ) ^ 2 / 384 * (T : ℝ))) =
            ((Real.sqrt Real.pi)⁻¹ * Real.exp (-((deltaMin μ) ^ 2 / 192) * (T : ℝ))) *
              ((4 * Real.sqrt 2 * (T : ℝ) ^ 2)⁻¹ * Real.exp ((deltaMin μ) ^ 2 / 384 * (T : ℝ))) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hexp_split :
            Real.exp (-((deltaMin μ) ^ 2 / 192) * (T : ℝ)) *
              Real.exp ((deltaMin μ) ^ 2 / 384 * (T : ℝ)) =
            Real.exp (-((deltaMin μ) ^ 2 / 384 * (T : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
        have hpi : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
        have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        calc (4 * (Real.sqrt 2 * Real.sqrt Real.pi) * (T : ℝ) ^ 2)⁻¹ *
                Real.exp (-((deltaMin μ) ^ 2 / 384 * (T : ℝ)))
            = ((Real.sqrt Real.pi)⁻¹ * (4 * Real.sqrt 2 * (T : ℝ) ^ 2)⁻¹) *
                (Real.exp (-((deltaMin μ) ^ 2 / 192) * (T : ℝ)) *
                  Real.exp ((deltaMin μ) ^ 2 / 384 * (T : ℝ))) := by
              rw [hexp_split]
              field_simp [hpi, h2, ne_of_gt hT_pos]
          _ = ((Real.sqrt Real.pi)⁻¹ * Real.exp (-((deltaMin μ) ^ 2 / 192) * (T : ℝ))) *
                ((4 * Real.sqrt 2 * (T : ℝ) ^ 2)⁻¹ *
                  Real.exp ((deltaMin μ) ^ 2 / 384 * (T : ℝ))) := by ring
      rw [hfac]
      have hpos_pre : 0 < (Real.sqrt Real.pi)⁻¹ *
          Real.exp (-((deltaMin μ) ^ 2 / 192) * (T : ℝ)) := by positivity
      nlinarith only [hpos_pre, hexp_gt]
    linarith only [hsand2.1, hsanda.2, htwo_ge, hgap_pos]
  have hbeatX : bellmanWarm r X m N < bellmanWarm r Z m N := by
    simpa [σ, bellmanWarm_comp_perm] using hbeat 0 (Or.inl rfl)
  have hbeatY : bellmanWarm r Y m N < bellmanWarm r Z m N := by
    simpa [σ, bellmanWarm_comp_perm] using hbeat 1 (Or.inr rfl)
  rw [optimalAction_eq_argmax3]
  refine argmax3_eq_of_strict fun j hj => ?_
  rcases fin3_mem_triple hXY hXZ hYZ j with rfl | rfl | rfl
  · exact hbeatX
  · exact hbeatY
  · exact absurd rfl hj

theorem no_starvation_on_goodEvent {μ : Fin 3 → ℝ} (hμ : DistinctMeans μ)
    {T : ℕ} (hT : horizonT0 μ ≤ T) {ω : StreamSpace} (hω : ω ∈ goodEvent μ T) (i : Fin 3) :
    alphaConst μ * (T : ℝ) ≤ (finalCounts T ω i : ℝ) := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨hαT, hT_ge, _⟩ := step1_horizon_bounds hμ hT
  have hT3 : 3 ≤ T := by omega
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hα_pos := alphaConst_pos hμ
  have hα_lt := alphaConst_lt_one_div_72 hμ
  obtain ⟨X, Y, Z, hXY, hXZ, hYZ, hZX, hZY, hμYX⟩ := exists_min_count_triple μ hμ (finalCounts T ω)
  have hNZ_lt : (finalCounts T ω Z : ℝ) < alphaConst μ * (T : ℝ) := by
    have hZi : finalCounts T ω Z ≤ finalCounts T ω i := by
      rcases fin3_mem_triple hXY hXZ hYZ i with rfl | rfl | rfl
      · exact hZX
      · exact hZY
      · exact le_rfl
    have hZiR : (finalCounts T ω Z : ℝ) ≤ (finalCounts T ω i : ℝ) := by exact_mod_cast hZi
    linarith only [hZiR, hlt]
  obtain ⟨hNX_gt, hNY_gt⟩ := finalCounts_second_gt_one_sixth hT3 ω hXY hXZ hYZ hZX hZY
  set a1 : ℕ := Nat.floor (alphaConst μ * (T : ℝ))
  set a2 : ℕ := Nat.floor (2 * alphaConst μ * (T : ℝ))
  have ha1_ge2 : 2 ≤ a1 := Nat.le_floor (by norm_cast)
  have ha1_le : (a1 : ℝ) ≤ alphaConst μ * (T : ℝ) := Nat.floor_le (by positivity)
  have ha1_gt : alphaConst μ * (T : ℝ) < (a1 : ℝ) + 1 := Nat.lt_floor_add_one _
  have ha2_le : (a2 : ℝ) ≤ 2 * alphaConst μ * (T : ℝ) := Nat.floor_le (by positivity)
  have ha2_ge : 2 * a1 ≤ a2 := by
    apply Nat.le_floor
    push_cast
    linarith only [ha1_le]
  have ha2_lt_T3 : a2 ≤ T - 3 := by
    have h1 : (a2 : ℝ) < (T : ℝ) / 36 := by nlinarith only [ha2_le, hα_lt, hT_pos]
    have h2 : a2 * 36 < T := by
      have : ((a2 * 36 : ℕ) : ℝ) < (T : ℝ) := by push_cast; linarith only [h1]
      exact_mod_cast this
    omega
  set W_win : Finset ℕ := Finset.Icc (T - 3 - a2) (T - 3 - a1)
  have hW_card : a1 + 1 ≤ W_win.card := by
    rw [Nat.card_Icc]
    omega
  have hpull_Z : ∀ k ∈ W_win,
      optimalAction (T - 4 - k) (runBayes T ω k).1 (runBayes T ω k).2 = Z := by
    intro k hk
    have hk_bounds := Finset.mem_Icc.mp hk
    have hk_lt : k < T - 3 := by omega
    have hR_eq : (T - 4 - k) + 1 = T - 3 - k := by omega
    have hR_ge_a1 : a1 ≤ (T - 4 - k) + 1 := by omega
    have hR_le_a2 : (T - 4 - k) + 1 ≤ a2 := by omega
    have hRR_le : (((T - 4 - k) + 1 : ℕ) : ℝ) ≤ 2 * alphaConst μ * (T : ℝ) :=
      le_trans (by exact_mod_cast hR_le_a2) ha2_le
    have hNXk_gt : (T : ℝ) / 12 < ((runBayes T ω k).2 X : ℝ) := by
      have hdiff := runBayes_counts_diff_le T ω X k (T - 3) (le_of_lt hk_lt)
      have hdiffR : (finalCounts T ω X : ℝ) ≤
          ((runBayes T ω k).2 X : ℝ) + (((T - 4 - k) + 1 : ℕ) : ℝ) := by
        have h1 : (finalCounts T ω X : ℕ) ≤
            ((runBayes T ω k).2 X : ℕ) + ((T - 4 - k) + 1) := by
          dsimp [finalCounts, finalState]; omega
        exact_mod_cast h1
      nlinarith only [hNX_gt, hdiffR, hRR_le, hα_lt, hT_pos]
    have hNYk_gt : (T : ℝ) / 12 < ((runBayes T ω k).2 Y : ℝ) := by
      have hdiff := runBayes_counts_diff_le T ω Y k (T - 3) (le_of_lt hk_lt)
      have hdiffR : (finalCounts T ω Y : ℝ) ≤
          ((runBayes T ω k).2 Y : ℝ) + (((T - 4 - k) + 1 : ℕ) : ℝ) := by
        have h1 : (finalCounts T ω Y : ℕ) ≤
            ((runBayes T ω k).2 Y : ℕ) + ((T - 4 - k) + 1) := by
          dsimp [finalCounts, finalState]; omega
        exact_mod_cast h1
      nlinarith only [hNY_gt, hdiffR, hRR_le, hα_lt, hT_pos]
    have hNZk_le_final : (runBayes T ω k).2 Z ≤ finalCounts T ω Z :=
      runBayes_counts_mono T ω (le_of_lt hk_lt) Z
    have hNZk_lt_αT : ((runBayes T ω k).2 Z : ℝ) < alphaConst μ * (T : ℝ) :=
      lt_of_le_of_lt (by exact_mod_cast hNZk_le_final) hNZ_lt
    have hNZk_le_R : ((runBayes T ω k).2 Z : ℕ) ≤ (T - 4 - k) + 1 :=
      le_trans (Nat.le_floor (le_of_lt hNZk_lt_αT)) hR_ge_a1
    exact step_pulls_Z_of_bounds hμ hT hXY hXZ hYZ hμYX hNXk_gt hNYk_gt hNZk_lt_αT hNZk_le_R hRR_le
      (goodEvent_mean_err hT3 hω (le_of_lt hk_lt) X)
      (goodEvent_mean_err hT3 hω (le_of_lt hk_lt) Y)
      (goodEvent_mean_err hT3 hω (le_of_lt hk_lt) Z)
  have hsub : W_win ⊆ (Finset.range (T - 3)).filter (fun k =>
      optimalAction (T - 4 - k) (runBayes T ω k).1 (runBayes T ω k).2 = Z) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range]
    have hk_bounds := Finset.mem_Icc.mp hk
    exact ⟨by omega, hpull_Z k hk⟩
  have hcard_le : W_win.card ≤ (finalCounts T ω Z : ℕ) := by
    unfold finalCounts finalState
    rw [runBayes_counts_eq_one_add_card]
    have := Finset.card_le_card hsub
    omega
  have hNZ_ge : (a1 : ℝ) + 1 ≤ (finalCounts T ω Z : ℝ) := by
    have h1 : (a1 + 1 : ℕ) ≤ (finalCounts T ω Z : ℕ) := le_trans hW_card hcard_le
    exact_mod_cast h1
  linarith only [ha1_gt, hNZ_ge, hNZ_lt]

-- Section 20: Step 4 — Exponential Simple Regret Bound and Lebesgue-a.e. Conjecture

lemma simpleLoss_eq_zero_on_goodEvent {μ : Fin 3 → ℝ} (hμ : DistinctMeans μ)
    {T : ℕ} (hT : horizonT0 μ ≤ T) {ω : StreamSpace} (hω : ω ∈ goodEvent μ T) :
    simpleLoss μ (recommendedArm T ω) = 0 := by
  obtain ⟨_, hT_ge, _⟩ := step1_horizon_bounds hμ hT
  have hT3 : 3 ≤ T := by omega
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hα_pos := alphaConst_pos hμ
  have hη_pos := etaConst_pos hμ
  have herr : ∀ i : Fin 3, |finalMeans T ω i - μ i| ≤ deltaMin μ / 4 := fun i => by
    have h1 := goodEvent_mean_err hT3 hω le_rfl i
    have hcnt := no_starvation_on_goodEvent hμ hT hω i
    have hdiv : etaConst μ * (T : ℝ) / (finalCounts T ω i : ℝ) ≤ etaConst μ / alphaConst μ := by
      have hinv : 1 / (finalCounts T ω i : ℝ) ≤ 1 / (alphaConst μ * (T : ℝ)) :=
        one_div_le_one_div_of_le (mul_pos hα_pos hT_pos) hcnt
      have hmul := mul_le_mul_of_nonneg_left hinv (mul_nonneg (le_of_lt hη_pos) (le_of_lt hT_pos))
      have hl : etaConst μ * (T : ℝ) * (1 / (finalCounts T ω i : ℝ)) =
          etaConst μ * (T : ℝ) / (finalCounts T ω i : ℝ) := by ring
      have hr : etaConst μ * (T : ℝ) * (1 / (alphaConst μ * (T : ℝ))) =
          etaConst μ / alphaConst μ := by
        field_simp [ne_of_gt hα_pos, ne_of_gt hT_pos]
      linarith
    rw [← sqrt_eta_div_alpha hμ]
    exact le_trans h1 (Real.sqrt_le_sqrt hdiv)
  set iStar : Fin 3 := argmax3 μ
  have hrec : recommendedArm T ω = iStar := by
    unfold recommendedArm
    refine argmax3_eq_of_strict fun j hj => ?_
    have hgap : deltaMin μ ≤ μ iStar - μ j := by
      have hle := (argmax3_spec μ).1 j
      have hmin := deltaMin_le (μ := μ) (Ne.symm hj)
      rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hmin
    have hi := abs_le.mp (herr iStar)
    have hj' := abs_le.mp (herr j)
    linarith [deltaMin_pos hμ]
  rw [hrec]
  unfold simpleLoss
  rw [apply_argmax3 μ, sub_self]

theorem exponential_regret_bound {μ : Fin 3 → ℝ} (hμ : DistinctMeans μ)
    {T : ℕ} (hT : horizonT0 μ ≤ T) :
    simpleRegret μ T ≤
      3 * deltaMax μ * (T : ℝ) *
        Real.exp (-((deltaMin μ) ^ 4 / (393216 * (deltaMax μ) ^ 2)) * (T : ℝ)) := by
  unfold simpleRegret
  have hmeas_E : MeasurableSet (goodEvent μ T) := measurableSet_goodEvent μ T
  have hint := integrable_simpleLoss_recommendedArm μ T
  rw [← integral_add_compl hmeas_E hint]
  have hzero : ∫ ω in goodEvent μ T, simpleLoss μ (recommendedArm T ω) ∂(streamLaw μ) = 0 := by
    have heq : Set.EqOn (fun ω => simpleLoss μ (recommendedArm T ω)) (fun _ => 0) (goodEvent μ T) :=
      fun ω hω => simpleLoss_eq_zero_on_goodEvent hμ hT hω
    rw [setIntegral_congr_fun hmeas_E heq, integral_zero]
  rw [hzero, zero_add]
  have hle_const :
      ∫ ω in (goodEvent μ T)ᶜ, simpleLoss μ (recommendedArm T ω) ∂(streamLaw μ) ≤
        ∫ _ in (goodEvent μ T)ᶜ, deltaMax μ ∂(streamLaw μ) := by
    refine setIntegral_mono_on hint.integrableOn (integrableOn_const (by simp))
      hmeas_E.compl fun ω _ => simpleLoss_le_deltaMax μ _
  have hconst_eq :
      ∫ _ in (goodEvent μ T)ᶜ, deltaMax μ ∂(streamLaw μ) =
        deltaMax μ * (streamLaw μ (goodEvent μ T)ᶜ).toReal := by
    rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
  have hprob := streamLaw_goodEvent_compl_le hμ T
  have hprob_toReal :
      (streamLaw μ (goodEvent μ T)ᶜ).toReal ≤
        3 * (T : ℝ) * Real.exp (-(etaConst μ / 2) * (T : ℝ)) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hrate : -(etaConst μ / 2) * (T : ℝ) =
      -((deltaMin μ) ^ 4 / (393216 * (deltaMax μ) ^ 2)) * (T : ℝ) := by
    unfold etaConst; ring
  calc ∫ ω in (goodEvent μ T)ᶜ, simpleLoss μ (recommendedArm T ω) ∂(streamLaw μ)
      ≤ deltaMax μ * (streamLaw μ (goodEvent μ T)ᶜ).toReal := by linarith
    _ ≤ deltaMax μ * (3 * (T : ℝ) * Real.exp (-(etaConst μ / 2) * (T : ℝ))) :=
        mul_le_mul_of_nonneg_left hprob_toReal (le_of_lt (deltaMax_pos hμ))
    _ = 3 * deltaMax μ * (T : ℝ) *
          Real.exp (-((deltaMin μ) ^ 4 / (393216 * (deltaMax μ) ^ 2)) * (T : ℝ)) := by
        rw [hrate]; ring

theorem liminf_expRate_ge {μ : Fin 3 → ℝ} (hμ : DistinctMeans μ) :
    (((deltaMin μ) ^ 4 / (393216 * (deltaMax μ) ^ 2) : ℝ) : EReal) ≤
      Filter.liminf (fun T : ℕ => expRate μ T) Filter.atTop := by
  set rate : ℝ := (deltaMin μ) ^ 4 / (393216 * (deltaMax μ) ^ 2)
  set C : ℝ := 3 * deltaMax μ
  have hC_pos : 0 < C := mul_pos (by norm_num) (deltaMax_pos hμ)
  -- Show every c < rate is a lower bound on liminf
  have hbelow : ∀ c : ℝ, c < rate →
      (c : EReal) ≤ Filter.liminf (fun T : ℕ => expRate μ T) Filter.atTop := by
    intro c hc
    set ε : ℝ := rate - c
    have hε_pos : 0 < ε := sub_pos.mpr hc
    set T1 : ℕ := max (horizonT0 μ) (Nat.ceil ((2 * Real.sqrt C / ε) ^ 2) + 1)
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_ge_atTop T1] with T hT
    have hT0 : horizonT0 μ ≤ T := le_trans (le_max_left _ _) hT
    have hT_big : Nat.ceil ((2 * Real.sqrt C / ε) ^ 2) + 1 ≤ T :=
      le_trans (le_max_right _ _) hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := by
      have : 1 ≤ T := by omega
      exact_mod_cast (by omega : 0 < T)
    unfold expRate
    by_cases hreg : simpleRegret μ T ≤ 0
    · rw [if_pos hreg]; exact le_top
    · rw [if_neg hreg]
      push_neg at hreg
      rw [EReal.coe_le_coe_iff]
      have hbd := exponential_regret_bound hμ hT0
      have hCT_pos : 0 < C * (T : ℝ) := mul_pos hC_pos hT_pos
      have hlog_le : Real.log (simpleRegret μ T) ≤ Real.log (C * (T : ℝ)) - rate * (T : ℝ) := by
        have h1 : Real.log (simpleRegret μ T) ≤
            Real.log (C * (T : ℝ) * Real.exp (-rate * (T : ℝ))) :=
          Real.log_le_log hreg (by simpa [C, rate, mul_assoc] using hbd)
        rw [Real.log_mul (ne_of_gt hCT_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1
        linarith
      have hlog_sqrt : Real.log (C * (T : ℝ)) ≤ 2 * Real.sqrt (C * (T : ℝ)) := by
        have hsq_pos : 0 < Real.sqrt (C * (T : ℝ)) := Real.sqrt_pos.mpr hCT_pos
        have h1 : Real.log (C * (T : ℝ)) = 2 * Real.log (Real.sqrt (C * (T : ℝ))) := by
          conv_lhs => rw [← Real.sq_sqrt (le_of_lt hCT_pos)]
          rw [Real.log_pow]
          norm_num
        have h2 := Real.log_le_sub_one_of_pos hsq_pos
        linarith
      have hsqrt_T : 2 * Real.sqrt C / ε < Real.sqrt (T : ℝ) := by
        have hsq_lt : (2 * Real.sqrt C / ε) ^ 2 < (T : ℝ) := by
          have h1 : (2 * Real.sqrt C / ε) ^ 2 ≤ (Nat.ceil ((2 * Real.sqrt C / ε) ^ 2) : ℝ) :=
            Nat.le_ceil _
          have h2 : (Nat.ceil ((2 * Real.sqrt C / ε) ^ 2) : ℝ) + 1 ≤ (T : ℝ) := by
            exact_mod_cast hT_big
          linarith
        have hnn : 0 ≤ 2 * Real.sqrt C / ε := by positivity
        rw [← Real.sqrt_sq hnn]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
      have hlog_div : Real.log (C * (T : ℝ)) / (T : ℝ) < ε := by
        have h1 : Real.log (C * (T : ℝ)) / (T : ℝ) ≤
            2 * Real.sqrt C / Real.sqrt (T : ℝ) := by
          have hsq : Real.sqrt (C * (T : ℝ)) = Real.sqrt C * Real.sqrt (T : ℝ) :=
            Real.sqrt_mul (le_of_lt hC_pos) (T : ℝ)
          have hTsq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) :=
            Real.mul_self_sqrt (le_of_lt hT_pos)
          have h2 : 2 * Real.sqrt (C * (T : ℝ)) / (T : ℝ) = 2 * Real.sqrt C / Real.sqrt (T : ℝ) := by
            rw [hsq]
            field_simp [ne_of_gt (Real.sqrt_pos.mpr hT_pos), ne_of_gt hT_pos]
            linarith
          calc Real.log (C * (T : ℝ)) / (T : ℝ)
              ≤ 2 * Real.sqrt (C * (T : ℝ)) / (T : ℝ) :=
                div_le_div_of_nonneg_right hlog_sqrt (le_of_lt hT_pos)
            _ = 2 * Real.sqrt C / Real.sqrt (T : ℝ) := h2
        have h2 : 2 * Real.sqrt C / Real.sqrt (T : ℝ) < ε := by
          rw [div_lt_iff₀ (Real.sqrt_pos.mpr hT_pos)]
          have hmul := mul_lt_mul_of_pos_right hsqrt_T hε_pos
          rw [div_mul_cancel₀ _ (ne_of_gt hε_pos)] at hmul
          linarith
        linarith
      have hneg_div : rate - Real.log (C * (T : ℝ)) / (T : ℝ) ≤
          -(Real.log (simpleRegret μ T)) / (T : ℝ) := by
        have h1 : -(Real.log (C * (T : ℝ)) - rate * (T : ℝ)) / (T : ℝ) ≤
            -(Real.log (simpleRegret μ T)) / (T : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hT_pos)
        have h2 : -(Real.log (C * (T : ℝ)) - rate * (T : ℝ)) / (T : ℝ) =
            rate - Real.log (C * (T : ℝ)) / (T : ℝ) := by
          field_simp [ne_of_gt hT_pos]; ring
        linarith
      linarith
  by_contra hlt
  push_neg at hlt
  obtain ⟨c, hLc, hcrate⟩ := EReal.exists_between_coe_real hlt
  have h := hbelow c (EReal.coe_lt_coe_iff.mp hcrate)
  exact not_lt_of_ge h hLc

theorem liminf_expRate_pos {μ : Fin 3 → ℝ} (hμ : DistinctMeans μ) :
    (0 : EReal) < Filter.liminf (fun T : ℕ => expRate μ T) Filter.atTop := by
  have hrate_pos : 0 < (deltaMin μ) ^ 4 / (393216 * (deltaMax μ) ^ 2) := by
    have hmin := deltaMin_pos hμ
    have hmax := deltaMax_pos hμ
    positivity
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hrate_pos) (liminf_expRate_ge hμ)

lemma volume_eq_hyperplane_zero (i j : Fin 3) (hij : i ≠ j) :
    (volume : Measure (Fin 3 → ℝ)) {μ : Fin 3 → ℝ | μ i = μ j} = 0 := by
  let S : Submodule ℝ (Fin 3 → ℝ) :=
    { carrier := {μ : Fin 3 → ℝ | μ i = μ j}
      add_mem' := fun {a b} ha hb => by change a i + b i = a j + b j; rw [ha, hb]
      zero_mem' := rfl
      smul_mem' := fun c {a} ha => by change c * a i = c * a j; rw [ha] }
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : (fun k : Fin 3 => if k = i then (1 : ℝ) else 0) ∈ S := by
      rw [htop]; trivial
    change (if i = i then (1 : ℝ) else 0) = (if j = i then (1 : ℝ) else 0) at hmem
    simp [Ne.symm hij] at hmem
  exact Measure.addHaar_submodule volume S hne

theorem ae_distinctMeans :
    ∀ᵐ μ ∂(volume : Measure (Fin 3 → ℝ)), DistinctMeans μ := by
  rw [ae_iff]
  have hsub : {μ : Fin 3 → ℝ | ¬ DistinctMeans μ} ⊆
      {μ | μ 0 = μ 1} ∪ ({μ | μ 0 = μ 2} ∪ {μ | μ 1 = μ 2}) := by
    intro μ hμ
    simp only [Set.mem_setOf_eq, DistinctMeans, not_forall, Classical.not_not] at hμ
    obtain ⟨i, j, hij, heq⟩ := hμ
    fin_cases i <;> fin_cases j <;> simp_all
  refine measure_mono_null hsub ?_
  refine measure_union_null (volume_eq_hyperplane_zero 0 1 (by decide)) ?_
  exact measure_union_null (volume_eq_hyperplane_zero 0 2 (by decide))
    (volume_eq_hyperplane_zero 1 2 (by decide))

theorem frl_450_almost_everywhere_exponential_convergence :
    ∀ᵐ μ ∂(volume : Measure (Fin 3 → ℝ)),
      (0 : EReal) < Filter.liminf (fun T : ℕ => expRate μ T) Filter.atTop :=
  ae_distinctMeans.mono fun _ hμ => liminf_expRate_pos hμ

end

end FrontierRL.BayesBAI450

-- Section 21: Certified Public Targets

namespace FrontierRL.BayesBAI450.Certificate

open MeasureTheory ProbabilityTheory Filter

def modelAndBellmanEquivalence : Prop :=
  (∀ (m : ℝ) (n : ℕ+),
    ((gaussianReal m (postVar n)).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ => ((n : ℝ) * m + (p.1 + p.2)) / ((n : ℝ) + 1)) =
      gaussianReal m (vStep n)) ∧
  (∀ (r : ℕ) (m : Fin 3 → ℝ) (N : Counts),
    bellmanV r m N = postMax m N - bellmanW r m N ∧
    max3 m ≤ bellmanW r m N ∧
    bellmanW r m N ≤ postMax m N ∧
    postMax m N ≤ max3 m + 3) ∧
  (∀ (r : ℕ) (a : Fin 3) (m : Fin 3 → ℝ) (N : Counts),
    bellmanQ r a m N = postMax m N - bellmanWarm r a m N) ∧
  (∀ (r : ℕ) (m : Fin 3 → ℝ) (N : Counts),
    optimalAction r m N = argmax3 (fun a => bellmanWarm r a m N)) ∧
  (∀ (r : ℕ) (N : Counts),
    Measurable (fun m : Fin 3 → ℝ => optimalAction r m N))

theorem checkedModelAndBellmanEquivalence : modelAndBellmanEquivalence :=
  ⟨posteriorPredictive_law,
   fun r m N => ⟨bellmanV_eq_postMax_sub_bellmanW r m N,
     max3_le_bellmanW r m N, bellmanW_le_postMax r m N, postMax_le_max3_add_three m N⟩,
   bellmanQ_eq_postMax_sub_bellmanWarm,
   optimalAction_eq_argmax3,
   measurable_optimalAction⟩

def universalCountCap : Prop :=
  (∀ (r : ℕ) (m : Fin 3 → ℝ) (N : Counts)
    (X Y Z : Fin 3), X ≠ Y → X ≠ Z → Y ≠ Z →
    Real.sqrt (((N Y : ℝ) + r) * ((N Y : ℝ) + r + 1)) +
    Real.sqrt (((N Z : ℝ) + r) * ((N Z : ℝ) + r + 1)) <
    Real.sqrt ((N X : ℝ) * ((N X : ℝ) + 1)) →
    min (bellmanQ r Y m N) (bellmanQ r Z m N) < bellmanQ r X m N) ∧
  (∀ (T : ℕ), 3 ≤ T → ∀ (traj : BayesOptimalTraj T) (X : Fin 3),
    3 * (traj.counts (T - 3) X : ℕ) < 2 * T) ∧
  (∀ (T : ℕ), 3 ≤ T → ∀ (ω : StreamSpace) (X : Fin 3),
    (finalCounts T ω X : ℝ) < (2 / 3 : ℝ) * (T : ℝ)) ∧
  (∀ (T : ℕ), 3 ≤ T → ∀ (ω : StreamSpace)
    (X Y Z : Fin 3), X ≠ Y → X ≠ Z → Y ≠ Z →
    finalCounts T ω Z ≤ finalCounts T ω X →
    finalCounts T ω Z ≤ finalCounts T ω Y →
    (T : ℝ) / 6 < (finalCounts T ω X : ℝ) ∧ (T : ℝ) / 6 < (finalCounts T ω Y : ℝ))

theorem checkedUniversalCountCap : universalCountCap :=
  ⟨fun r m N X Y Z hXY hXZ hYZ hcap => universal_count_cap_Q r m N X Y Z hXY hXZ hYZ hcap,
   fun _ hT traj X => traj.count_cap hT X,
   fun _ hT ω X => finalCounts_lt_two_thirds hT ω X,
   fun _ hT ω _ _ _ hXY hXZ hYZ hZX hZY =>
     finalCounts_second_gt_one_sixth hT ω hXY hXZ hYZ hZX hZY⟩

def twoArmReductionAndMargin : Prop :=
  (∀ (r : ℕ) (a : Fin 3) (m : Fin 3 → ℝ) (N : Counts),
    0 ≤ bellmanWarm r a m N - bellmanWTwoArm r a m N ∧
    bellmanWarm r a m N - bellmanWTwoArm r a m N ≤ domErr m N) ∧
  (∀ (m : Fin 3 → ℝ) (N : Counts) (d : ℝ),
    0 < d → d ≤ m 0 - m 1 →
    domErr m N ≤
      (Real.sqrt Real.pi)⁻¹ *
        Real.exp (-d ^ 2 / (2 * ((postVar (N 0) : ℝ) + (postVar (N 1) : ℝ))))) ∧
  (∀ (r : ℕ) (a : Fin 3) (m : Fin 3 → ℝ) (N : Counts),
    bellmanWTwoArm r a m N =
      (m 0 + m 2) / 2 + twoArmH (m 0 - m 2) (vArmTwo a (N 0) (N 2) r)) ∧
  (∀ (r : ℕ) (m : Fin 3 → ℝ) (N : Counts),
    2 * ((N 2 : ℕ) + (r + 1)) ≤ (N 0 : ℕ) →
    ∀ a : Fin 3, a = 0 ∨ a = 1 →
      (4 * Real.sqrt (2 * Real.pi) * (((N 2 : ℝ) + (r + 1 : ℝ)) ^ 2))⁻¹ *
          Real.exp (-((|m 0 - m 2|) ^ 2 * (N 2 : ℝ) * ((N 2 : ℝ) + (r + 1 : ℝ)) / (r + 1 : ℝ))) ≤
        bellmanWTwoArm r 2 m N - bellmanWTwoArm r a m N)

theorem checkedTwoArmReductionAndMargin : twoArmReductionAndMargin :=
  ⟨two_arm_sandwich_arm,
   fun _ _ _ hd hm => domErr_le_exp hd hm,
   bellmanWTwoArm_closed_form,
   two_arm_margin_lower_bound⟩

def exponentialRegretBound : Prop :=
  (∀ (μ : Fin 3 → ℝ), DistinctMeans μ →
    ∀ (T : ℕ), horizonT0 μ ≤ T →
      simpleRegret μ T ≤
        3 * deltaMax μ * (T : ℝ) *
          Real.exp (-((deltaMin μ) ^ 4 / (393216 * (deltaMax μ) ^ 2)) * (T : ℝ))) ∧
  (∀ (μ : Fin 3 → ℝ), DistinctMeans μ →
    (((deltaMin μ) ^ 4 / (393216 * (deltaMax μ) ^ 2) : ℝ) : EReal) ≤
      Filter.liminf (fun T : ℕ => expRate μ T) Filter.atTop)

theorem checkedExponentialRegretBound : exponentialRegretBound :=
  ⟨fun _ hμ _ hT => exponential_regret_bound hμ hT,
   fun _ hμ => liminf_expRate_ge hμ⟩

def mainAlmostEverywhereConjecture : Prop :=
  ∀ᵐ μ ∂(volume : Measure (Fin 3 → ℝ)),
    (0 : EReal) < Filter.liminf (fun T : ℕ => expRate μ T) Filter.atTop

theorem checkedMainAlmostEverywhereConjecture : mainAlmostEverywhereConjecture :=
  frl_450_almost_everywhere_exponential_convergence

end FrontierRL.BayesBAI450.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.BayesBAI450.Certificate.modelAndBellmanEquivalence := FrontierRL.BayesBAI450.Certificate.checkedModelAndBellmanEquivalence
#print axioms FrontierRL.BayesBAI450.Certificate.checkedModelAndBellmanEquivalence
example : FrontierRL.BayesBAI450.Certificate.universalCountCap := FrontierRL.BayesBAI450.Certificate.checkedUniversalCountCap
#print axioms FrontierRL.BayesBAI450.Certificate.checkedUniversalCountCap
example : FrontierRL.BayesBAI450.Certificate.twoArmReductionAndMargin := FrontierRL.BayesBAI450.Certificate.checkedTwoArmReductionAndMargin
#print axioms FrontierRL.BayesBAI450.Certificate.checkedTwoArmReductionAndMargin
example : FrontierRL.BayesBAI450.Certificate.exponentialRegretBound := FrontierRL.BayesBAI450.Certificate.checkedExponentialRegretBound
#print axioms FrontierRL.BayesBAI450.Certificate.checkedExponentialRegretBound
example : FrontierRL.BayesBAI450.Certificate.mainAlmostEverywhereConjecture := FrontierRL.BayesBAI450.Certificate.checkedMainAlmostEverywhereConjecture
#print axioms FrontierRL.BayesBAI450.Certificate.checkedMainAlmostEverywhereConjecture
